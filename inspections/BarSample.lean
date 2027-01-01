import FixAudit
import Mathlib.Topology.Compactness.Compact

namespace Erdos332.Quota.Law.Fixed.Inspection
set_option autoImplicit false

/-! A request (i,t) asks for density (i+2)/(2i+2) at depth t+1.
The budget b bounds both the code and the prefix of the observed set. -/

abbrev Request := ℕ × ℕ
abbrev Batch := List Request
abbrev Plan := Batch → ℕ → Bool
abbrev Sensor := ℕ → List ℕ → Bool

def points (a : Tape) := {i | a i = true}

def snapshot (a : Tape) : ℕ → List ℕ :=
  Nat.rec [] (fun n l => if a n then n :: l else l)

theorem snapshot_mem (a : Tape) (b i : ℕ) :
    i ∈ snapshot a b ↔ i < b ∧ a i = true := by
  induction b with
  | zero => simp [snapshot]
  | succ b ih =>
    change i ∈ (if a b then b :: snapshot a b else snapshot a b) ↔ _
    by_cases h : a b = true
    · simp only [ite_eq_left h,List.mem_cons,ih]
      by_cases hi : i = b
      · simp [hi,h]
      simp only [hi,false_or,show (i < b+1) = (i < b) from propext (by omega)]
    simp only [ite_eq_right h,ih]
    by_cases hi : i = b
    · simp [hi,h]
    rw [show (i < b+1) = (i < b) from propext (by omega)]

theorem snapshot_same {a d : Tape} {b : ℕ} (h : ∀ i < b, a i = d i) :
    snapshot a b = snapshot d b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change (if a b then b :: snapshot a b else snapshot a b) =
      (if d b then b :: snapshot d b else snapshot d b)
    rw [h _ (by omega),ih (fun _ hi => h _ (by omega))]

theorem observed (a : Tape) (b i : ℕ) :
    contains (snapshot a b) i = true ↔ i < b ∧ a i = true :=
  (contains_mem _ _).trans (snapshot_mem ..)

theorem reads_points (a : Tape) : reads a (points a) := fun _ => Iff.rfl

theorem tape_points (a : Tape) : tape (points a) = a :=
  funext fun _ => Bool.eq_iff_iff.mpr (tape_reads _ _)

theorem points_tape (A : Set ℕ) : points (tape A) = A :=
  Set.ext (tape_reads _)

def covers (a : Tape) (q : Request) (c : ℕ) := wins a (q.1+1) (bank (q.2+1) c)

def success (a : Tape) (l : Batch) (b : ℕ) :=
  ∃ q ∈ l, ∃ c ≤ b, covers (contains (snapshot a b)) q c

def passes (T : Plan) (a : Tape) := ∀ l b, T l b = true → success a l b

def fits (f : ℕ → ℕ) (l : Batch) := ∀ q ∈ l, q.2 = f q.1
def stops (T : Plan) := ∀ f, ∃ l b, fits f l ∧ T l b = true

def holds (P : Sensor) (a : Tape) := ∀ n, P n (snapshot a n) = true
def secure (P : Sensor) := ∀ a, holds P a → HasBoundedGaps (D_A (points a))

variable {a d : Tape} {q : Request} {c : ℕ}

theorem covers_more (h : points a ⊆ points d) (hw : covers a q c) : covers d q c := by
  rw [← tape_points a] at hw
  rw [← tape_points d]
  exact fun s hs => le_trans (hw s hs) (Nat.mul_le_mul_left _ (subcount h _))

theorem now {b : ℕ} (h : covers (contains (snapshot a b)) q c) : covers a q c :=
  covers_more (fun i hi => ((observed _ _ i).mp hi).2) h

theorem later {b B : ℕ} (hb : b ≤ B)
    (h : covers (contains (snapshot a b)) q c) : covers (contains (snapshot a B)) q c := by
  refine covers_more (fun i hi => (observed ..).mpr ?_) h
  exact And.imp_left (fun hn => lt_of_lt_of_le hn hb) ((observed ..).mp hi)

theorem by_deadline (h : covers a q c) :
    ∃ b ≥ c, covers (contains (snapshot a b)) q c := by
  let R := bank (q.2+1) c
  let b := after 0 R.flatten + c
  refine ⟨b,by unfold b;omega,?_⟩
  apply (test_iff _ _ _).mp
  rw [test_same (b := a) _ _ ?_]
  · exact (test_iff ..).mpr h
  intro i hi
  have hh : i < b := lt_of_lt_of_le (after_gt hi 0) (Nat.le_add_right _ _)
  exact Bool.eq_iff_iff.mpr ((observed ..).trans (and_iff_right hh))

end Erdos332.Quota.Law.Fixed.Inspection
