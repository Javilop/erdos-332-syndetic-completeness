import PatchHalf

/-! No regularity or restriction on the schedule f or p is used here. -/
namespace Erdos332.Patch
open Set
open scoped Classical
noncomputable section
set_option autoImplicit false

theorem one_hit (f : ℕ → Prop) (p : ℕ → ℕ) {H : ℕ} (hh : 1 ≤ H) :
    ∃ A : Set ℕ, samples A f p H 1 ∧ ¬ HasBoundedGaps (D_A A) := by
  let g : ℕ → Prop := fun _ => True
  let u : ℕ → ℕ := fun d => d
  refine ⟨stack g u,?_,?_⟩
  · intro d _ F hf he
    have hfin := (fan_finite _ _).subset hf
    obtain ⟨x,hx⟩ := (ncard_pos hfin).mp (by omega)
    have hl := Nat.lt_pow_self (n := x) (by decide : 1 < 3)
    have hf' : (hits (stack g u) F (3^x-x)).Finite := hfin.subset fun _ h => h.1
    refine ⟨3^x-x,(ncard_pos hf').mpr ⟨x,hx,?_⟩⟩
    exact ⟨x,trivial,0,startFan _ _,by omega⟩
  rw [criterion]
  rintro ⟨q,hq⟩
  obtain ⟨d,hd,_,he⟩ := hq (q+1)
  unfold u at he
  omega

theorem quota (f : ℕ → Prop) (p : ℕ → ℕ) {H J : ℕ} (hj : 0 < J) (hh : J ≤ H) :
    (∀ A, samples A f p H J → HasBoundedGaps (D_A A)) ↔
      2 ≤ J ∧ ∃ q, returns f p q := by
  constructor
  · intro hall
    refine ⟨?_,(criterion _ _).mp (hall _ (sample_full (self_contains _ _) hh))⟩
    by_contra! h
    obtain ⟨A,ha,hb⟩ := one_hit f p (by omega : 1 ≤ H)
    exact hb (hall _ (by rwa [show J = 1 by omega]))
  rintro ⟨hj',q,hr⟩ A ha
  exact force (flip A) (sample_bound (sample_late ha hr) hj')

theorem quota_gap (f : ℕ → Prop) (p : ℕ → ℕ) {H J : ℕ} (hh : J ≤ H) (M : ℕ) :
    (∀ A, samples A f p H J → gap A M) ↔
      (H+1)/2 < J ∧ ∃ q, returns f p q ∧ 3^q ≤ M := by
  constructor
  · intro hall
    obtain ⟨z,hz,h1,h2⟩ := hall _ (sample_full (self_contains _ _) hh) 1
    obtain ⟨q,hq,hd⟩ := (spectrum _ _ (by omega : z ≠ 0)).mp hz
    have hq' := Nat.le_of_dvd (Int.natAbs_pos.mpr (by omega : z ≠ 0))
      (Int.natAbs_dvd_natAbs.mpr hd)
    have hg : (3:ℕ)^q ≤ z.natAbs := by simpa [Int.natAbs_pow] using hq'
    refine ⟨?_,q,hq,by omega⟩
    by_contra! hb
    apply pin_misses M
    intro w
    obtain ⟨v,hv,hv',hv''⟩ := hall _ (pin_half M f p hb) w
    have := Nat.lt_pow_self (n := M) (by decide : 1 < 3)
    exact ⟨v,hv,hv',by omega⟩
  rintro ⟨hi,q,hq,hm⟩ A ha
  have hh' := majority (sample_late ha hq) hi
  refine grid_gap hm fun z hz => ?_
  by_cases hn : z = 0
  · subst z
    have hp : (0:ℤ) < 3^q := by exact_mod_cast (Nat.pow_pos (by decide : 0 < 3) (n := q))
    exact zero_mem (hh' _ (dvd_refl _) hp.ne')
  exact hh' z hz hn

theorem quota_joint {ι : Type} [Finite ι] (A : ι → Set ℕ)
    (h : ∀ i, ∃ (f : ℕ → Prop) (p : ℕ → ℕ) (H J : ℕ), 2 ≤ J ∧
        samples (A i) f p H J ∧ ∃ q, returns f p q) :
    HasBoundedGaps {z | ∀ i, z ∈ D_A (A i)} := by
  apply simultaneous
  intro i
  obtain ⟨f,p,H,J,hj,hs,q,hq⟩ := h i
  refine ⟨q,H,?_⟩
  intro m F hf he N
  obtain ⟨t,ht,hh⟩ := sample_late hs hq m F hf he N
  exact ⟨t,ht,hj.trans hh⟩

end
end Erdos332.Patch
