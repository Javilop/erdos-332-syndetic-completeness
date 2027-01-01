import BarRank

namespace Erdos332.Quota.Law.Fixed.Inspection
set_option autoImplicit false

/-! A tree records the increasing times of promotions, newest first.
A rejected history falls back to gap sequence 1,1,2,... as indexed by gap. -/

abbrev Shape := Node → Bool
def tree (W : Shape) :=
  W [] = true ∧ ∀ x s, W (x :: s) = true → W s = true ∧ ∀ i ∈ s, i < x

def levelAt (W : Shape) (b : Tape) (i : ℕ) :=
  if W (snapshot b i) then (snapshot b i).length else 0
def distance (W : Shape) (b : Tape) (i : ℕ) := (levelAt W b i + 1)*gap i
noncomputable def paths (W : Shape) (b : Tape) := tape (imageOf (distance W) b)
def testTree (W : Shape) : Sensor := monitor (distance W)
def shapeTree (W : Shape) (s : Node) := W s = true

variable {W : Shape} {b : Tape} {j n : ℕ}

theorem causal_distance (W : Shape) : causal (distance W) := by
  intro b d i h
  simp only [distance,levelAt,snapshot_same (a := b) (d := d) (b := i)
    (fun j hj => h j (by omega))]

theorem snapshot_size (b : Tape) (n : ℕ) : (snapshot b n).length = height b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tick]
    change (if b n then n :: snapshot b n else snapshot b n).length = _
    split <;> simp [ih]

theorem distance_small (W : Shape) : small (distance W) := by
  intro b n
  have hh : levelAt W b n ≤ n := by
    unfold levelAt
    rw [snapshot_size]
    split
    · exact hle b n
    omega
  rw [distance,sq]
  exact Nat.mul_le_mul (by omega) (by unfold gap; have := left_small n;omega)

theorem pTree (hw : Primrec W) : Primrec₂ (testTree W) := by
  have h : Primrec₂ (fun l n => levelAt W (contains l) n) := by
    open Primrec in
      exact to₂ <| ite (Primrec.eq.comp (hw.comp (psnapshot.comp fst snd)) (const true))
        (list_length.comp (psnapshot.comp fst snd)) (const 0)
  open Primrec in
    exact pmonitor (to₂ <| nat_mul.comp (succ.comp (h.comp fst snd)) (pgap.comp snd))

theorem input_iff (W : Shape) (a : Tape) :
    holds (testTree W) a ↔ ∃ b, imageOf (distance W) b ⊆ points a := by
  rw [testTree,monitor_ok (causal_distance W)]
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨b,?_⟩
    rintro _ ⟨i,rfl|rfl⟩
    · exact (hb i).1
    exact (hb i).2
  rintro ⟨b,hb⟩
  exact ⟨b,fun i => ⟨hb ⟨i,Or.inl rfl⟩,hb ⟨i,Or.inr rfl⟩⟩⟩

theorem floor_iff (W : Shape) (s : Node) :
    pending (table (testTree W)) s ↔ ∃ b, fails (paths W b) s := by
  rw [least_tree]
  constructor
  · rintro ⟨a,ha,hf⟩
    obtain ⟨b,hb⟩ := (input_iff _ _).mp ha
    exact ⟨b,lower_fails (by rwa [paths,points_tape]) hf⟩
  rintro ⟨b,hb⟩
  exact ⟨_,(input_iff _ _).mpr ⟨b,by rw [paths,points_tape]⟩,hb⟩

theorem snapshot_step (b : Tape) (i : ℕ) :
    snapshot b (i+1) = if b i then i :: snapshot b i else snapshot b i := rfl

theorem previous (hw : tree W) (h : j ≤ n) (hv : W (snapshot b n) = true) :
    W (snapshot b j) = true := by
  induction n, h using Nat.le_induction with
  | base => exact hv
  | succ n _ ih =>
    rw [snapshot_step] at hv
    split at hv
    · exact ih (hw.2 _ _ hv).1
    exact ih hv

theorem path_limit (W : Shape) (b : Tape) {k v : ℕ}
    (h : ∀ i ≥ k, levelAt W b i = v) :
    exactWidth (points (paths W b)) (v+1) := by
  rw [paths,points_tape]
  apply lattice (Nat.succ_pos _)
  intro j
  refine ⟨j+k,by omega,fun d hd => ⟨⟨d,Or.inl rfl⟩,⟨d,Or.inr ?_⟩⟩⟩
  rw [distance,h d (by omega)]

end Erdos332.Quota.Law.Fixed.Inspection
