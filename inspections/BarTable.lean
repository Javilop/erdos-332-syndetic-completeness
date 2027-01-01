import BarCompact

namespace Erdos332.Quota.Law.Fixed.Inspection
set_option autoImplicit false

/-! The compiler is a bounded truth table with no oracle for infinite sets. -/
open Primrec

def allInputs : ℕ → List (List ℕ) :=
  Nat.rec [[]] (fun n L => L ++ L.map (List.cons n))

theorem listed (a : Tape) (b : ℕ) : snapshot a b ∈ allInputs b := by
  induction b with
  | zero => simp [snapshot,allInputs]
  | succ b ih =>
    change (if a b then b :: snapshot a b else snapshot a b) ∈
      allInputs b ++ (allInputs b).map (List.cons b)
    split
    · exact List.mem_append.mpr <| Or.inr (List.mem_map.mpr ⟨_,ih,rfl⟩)
    exact List.mem_append.mpr <| Or.inl ih

theorem palInputs : Primrec allInputs := by
  let f (_ : ℕ) (p : ℕ × List (List ℕ)) := p.2 ++ p.2.map (List.cons p.1)
  have hf : Primrec₂ f :=
    to₂ <| list_append.comp (snd.comp snd) (list_map (snd.comp snd)
      (to₂ <| list_cons.comp (fst.comp (snd.comp fst)) snd))
  exact (nat_rec (const [[]]) hf).comp Primrec.id Primrec.id

theorem psnapshot : Primrec₂ (fun l n => snapshot (contains l) n) := by
  let f (l : List ℕ) (p : ℕ × List ℕ) := if contains l p.1 then p.1 :: p.2 else p.2
  have hf : Primrec₂ f :=
    to₂ <| ite (Primrec.eq.comp (pcontains.comp fst (fst.comp snd)) (const true))
      (list_cons.comp (fst.comp snd) (snd.comp snd)) (snd.comp snd)
  exact nat_rec (const []) hf

def trial (u : List ℕ) (q : Request) (c : ℕ) :=
  test (contains u) (q.1+1) (bank (q.2+1) c)

def inspect (u : List ℕ) (l : Batch) (b : ℕ) :=
  l.any (fun q => (List.range (b+1)).any (trial u q))

theorem inspection (a : Tape) (l : Batch) (b : ℕ) :
    inspect (snapshot a b) l b = true ↔ success a l b := by
  simp only [inspect,List.any_eq_true,List.mem_range,trial,test_iff,
    success,covers,Nat.lt_succ_iff]

def table (P : Sensor) (l : Batch) (b : ℕ) :=
  (allInputs b).all fun u =>
    (!((List.range (b+1)).all fun i => P i (snapshot (contains u) i))) ||
    inspect (snapshot (contains u) b) l b

theorem subtape (a : Tape) {n b : ℕ} (h : n ≤ b) :
    snapshot (contains (snapshot a b)) n = snapshot a n :=
  snapshot_same fun _ hi => Bool.eq_iff_iff.mpr ((observed ..).trans
    (and_iff_right (lt_of_lt_of_le hi h)))

theorem negated (b : Bool) : (!b) = true ↔ ¬ b = true := by cases b <;> decide

theorem computes (P : Sensor) : compiles P (table P) := by
  intro l b
  simp only [table,List.all_eq_true,List.mem_range,Nat.lt_succ_iff,
    Bool.or_eq_true,negated,inspection]
  constructor
  · intro ht a ha
    have hu := ht _ (listed a b)
    rcases hu with hn|hs
    · exact False.elim (hn (fun n hh => by rw [subtape a hh]; exact ha n hh))
    simpa only [success,subtape a (le_refl b)] using hs
  intro h u _
  exact or_iff_not_imp_left.mpr fun hn => h _ (not_not.mp hn)

end Erdos332.Quota.Law.Fixed.Inspection
