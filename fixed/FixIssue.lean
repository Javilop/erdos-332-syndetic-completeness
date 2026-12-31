import FixAlmost

/-! Explicit bounded witnesses for the envelope. Each integer triple
encodes a program, a ticket and a clock reading. -/
namespace Erdos332.Quota.Law.Fixed
open Primrec
open Nat.Partrec (Code)
open Nat.Partrec.Code
set_option autoImplicit false

abbrev Job := ℕ × ℕ × ℕ
def pay (v : Job) : ℕ :=
  let t := v.1
  let e := left v.2.2
  let j := left (right v.2.2)
  let s := right (right v.2.2)
  (evaln s (Denumerable.ofNat Code e) (Nat.pair t j)).getD 0

def receipt (v : Job) : Bool :=
  let t := v.1
  let c := v.2.1
  let e := left v.2.2
  let j := left (right v.2.2)
  let s := right (right v.2.2)
  decide (c = 0) || (decide (e ≤ t) &&
    ((ping e s && decide (c ≤ s)) || (decide (j ≤ tickets t) && decide (c ≤ pay v))))

theorem ptickets : Primrec tickets := by
  have h : Primrec (fun t : ℕ => (fun x : ℕ => x * 2)^[t] 1) :=
    nat_iterate Primrec.id (const 1) ((nat_mul.comp snd (const 2)).to₂)
  apply h.of_eq
  intro t
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply',ih];exact (pow_succ 2 t).symm

theorem ppay : Primrec pay :=
  option_getD.comp (primrec_evaln.comp <| pair
    (pair (pright.comp (pright.comp (snd.comp snd)))
      ((Primrec.ofNat Code).comp (pleft.comp (snd.comp snd))))
    (Primrec₂.natPair.comp fst (pleft.comp (pright.comp (snd.comp snd))))) (const 0)

theorem preceipt : Primrec receipt := by
  have he : Primrec (fun v : Job => left v.2.2) := pleft.comp (snd.comp snd)
  have hj : Primrec (fun v : Job => left (right v.2.2)) := pleft.comp (pright.comp (snd.comp snd))
  have hs : Primrec (fun v : Job => right (right v.2.2)) := pright.comp (pright.comp (snd.comp snd))
  exact Primrec.or.comp (Primrec.eq.decide.comp (fst.comp snd) (const 0))
    (Primrec.and.comp (nat_le.decide.comp he fst)
      (Primrec.or.comp (Primrec.and.comp (pping.comp he hs)
        (nat_le.decide.comp (fst.comp snd) hs)) (Primrec.and.comp
          (nat_le.decide.comp hj (ptickets.comp fst)) (nat_le.decide.comp (fst.comp snd) ppay))))

theorem receipt_exact (t c : ℕ) : issued t c ↔ ∃ r, receipt (t,c,r) = true := by
  constructor
  · rintro (rfl|⟨e,he,s,hs,hc⟩|⟨e,he,j,hj,y,hy,hc⟩)
    · exact ⟨0,by simp [receipt]⟩
    · refine ⟨Nat.pair e (Nat.pair 0 s),?_⟩
      simp only [receipt,(digits ..).1,(digits ..).2]
      simp [he,hs,hc]
    obtain ⟨s,hs⟩ := evaln_complete.mp hy
    refine ⟨Nat.pair e (Nat.pair j s),?_⟩
    change evaln s _ _ = some y at hs
    simp only [receipt,pay,(digits ..).1,(digits ..).2,hs]
    simp [he,hj,hc]
  rintro ⟨r,hr⟩
  simp only [receipt,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hr
  rcases hr with h|⟨he,⟨hs,hc⟩|⟨hj,hc⟩⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨_,he,_,hs,hc⟩)
  unfold pay at hc
  dsimp only at hc
  cases h : evaln (right (right r)) (Denumerable.ofNat Code (left r))
      (Nat.pair t (left (right r))) with
  | none =>
    rw [h] at hc
    exact Or.inl (Nat.eq_zero_of_le_zero hc)
  | some y =>
    rw [h] at hc
    exact Or.inr (Or.inr ⟨_,he,_,hj,y,evaln_sound h,hc⟩)

end Erdos332.Quota.Law.Fixed
