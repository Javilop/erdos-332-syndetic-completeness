import Reference332

/-! The two alternatives in the independent progression criterion both
force a progression with number of steps comparable to its step size. -/

namespace Erdos332.Rise.Separation

open Filter Reference
open scoped Classical

theorem short_int (C K : ℤ) (hc : 0 ≤ C) (hk : 0 < K) :
    ∃ M : ℤ, ∀ (d L z : ℤ), M ≤ d → 0 ≤ L →
      (∀ i : ℤ, 0 ≤ i → i ≤ L → ∃ a : ℕ, a ∈ exampleSet ∧ |(a : ℤ)-(z+d*i)| ≤ C) →
      K*L < d := by
  obtain ⟨M,hM⟩ := short_ap C.toNat K.toNat (by omega)
  refine ⟨M, fun d L z hd hL h => ?_⟩
  have hd' : 0 ≤ d := by omega
  have hp := hM d.toNat (by omega) L.toNat z (by
    intro i hi
    rw [Int.toNat_of_nonneg hd', Int.toNat_of_nonneg hc, mul_comm (i:ℤ)]
    exact h i (Int.natCast_nonneg _) (by omega))
  have hr : (K.toNat:ℤ)*(L.toNat:ℤ) < (d.toNat:ℤ) := by exact_mod_cast hp
  rwa [Int.toNat_of_nonneg hk.le,Int.toNat_of_nonneg hL,Int.toNat_of_nonneg hd'] at hr

lemma circular_lower {H : ℕ} (hH : 0 < H) (v q : ℤ) (hq : 0 < q) :
    1 / (H : ℝ) ≤ circularGap v q H := by
  have hex : ∃ G : ℕ, gapCertificate v q H G := by
    refine ⟨q.toNat,by omega,fun t => ⟨0,hH,-((-t)/q),?_⟩⟩
    have hu := Int.emod_lt_of_pos (-t) hq
    have hl := Int.emod_nonneg (-t) hq.ne'
    have h := Int.emod_add_mul_ediv (-t) q
    rw [Nat.cast_zero,mul_zero,zero_add,mul_neg]
    omega
  have hcert : gapCertificate v q H (maxGapNumerator v q H) := by
    unfold maxGapNumerator
    rw [dite_eq_left hex]
    exact Nat.find_spec hex
  have hc := certificate_lower hq hcert.2
  unfold circularGap
  rw [div_le_div_iff₀ (by exact_mod_cast hH) (by exact_mod_cast hq),one_mul,mul_comm]
  exact_mod_cast hc

private lemma lengths {g : ℤ} {B : Block} {δ : ℝ} {r : ℤ}
    (hg : 0 < g) (hp : 0 < B.p) (hq : 0 < B.q) (hl : 0 ≤ B.L) (hr : 0 ≤ B.R)
    (h : δ ≤ hullOverlap g B r / ((g:ℝ)*B.p*B.q)) :
    δ*B.q ≤ B.L ∧ δ*B.p ≤ B.R := by
  have hgp : 0 < (g:ℝ)*B.p := by exact_mod_cast mul_pos hg hp
  have hgq : 0 < (g:ℝ)*B.q := by exact_mod_cast mul_pos hg hq
  have h₀ := (le_div_iff₀ (mul_pos hgp (by exact_mod_cast hq))).mp h
  have hmax := le_max_left (B.a:ℝ) (B.b+r)
  have hmax' := le_max_right (B.a:ℝ) (B.b+r)
  have hmin := min_le_left ((B.a:ℝ)+g*B.p*B.L) ((B.b:ℝ)+r+g*B.q*B.R)
  have hmin' := min_le_right ((B.a:ℝ)+g*B.p*B.L) ((B.b:ℝ)+r+g*B.q*B.R)
  have h₁ : hullOverlap g B r ≤ (g:ℝ)*B.p*B.L := by
    unfold hullOverlap
    exact max_le (mul_nonneg hgp.le (by exact_mod_cast hl)) (by linarith only [hmax,hmin])
  have h₂ : hullOverlap g B r ≤ (g:ℝ)*B.q*B.R := by
    unfold hullOverlap
    exact max_le (mul_nonneg hgq.le (by exact_mod_cast hr)) (by linarith only [hmax',hmin'])
  constructor
  · apply (mul_le_mul_iff_right₀ hgp).mp
    linarith only [h₀,h₁]
  · apply (mul_le_mul_iff_right₀ hgq).mp
    linarith only [h₀,h₂]

private lemma width {g K p L : ℤ} {δ : ℝ} (hk : 0 < K) (hp : 0 < p)
    (hs : (g : ℝ) ≤ K * δ) (hw : δ*p ≤ L) : g*p ≤ K*L := by
  have h₁ := mul_le_mul_of_nonneg_right hs (by exact_mod_cast hp.le : (0:ℝ) ≤ p)
  have h₂ := mul_le_mul_of_nonneg_left hw (by exact_mod_cast hk.le : (0:ℝ) ≤ K)
  rw [mul_assoc] at h₁
  exact_mod_cast h₁.trans h₂

/-- No sequence of long approximate progressions with lengths at least a
fixed fraction of their step can occur as the step tends to infinity. -/
def Short (A : Set ℕ) : Prop :=
  ∀ C K : ℤ, 0 ≤ C → 0 < K →
    ∃ M : ℤ, ∀ (d L z : ℤ), M ≤ d → 0 ≤ L →
      (∀ i : ℤ, 0 ≤ i → i ≤ L → ∃ a : ℕ, a ∈ A ∧ |(a : ℤ)-(z+d*i)| ≤ C) →
      K*L < d

lemma no_overlap_of_short {A : Set ℕ} (hA : Short A) {g C : ℤ} {B : ℕ → Block} (h : regularModels A g C B)
    {δ : ℝ} (hδ : 0 < δ) (r : ℕ → ℤ) :
    ¬ ∃ᶠ n in atTop, δ ≤ hullOverlap g (B n) (r n) / ((g : ℝ) * (B n).p * (B n).q) := by
  obtain ⟨hg,hc,hp,hq,_,hl,hr,htp,htq,_,ha⟩ := h
  obtain ⟨K,hK⟩ := exists_nat_gt ((g:ℝ)/δ)
  have hks : (g:ℝ) < (K:ℝ)*δ := (div_lt_iff₀ hδ).mp hK
  have hk : (0:ℤ) < K := by
    by_contra hb
    have : K = 0 := by omega
    rw [this, Nat.cast_zero,zero_mul] at hks
    exact (by exact_mod_cast hg : (0:ℝ) < g).asymm hks
  obtain ⟨M,hM⟩ := hA C K hc hk
  intro hf
  obtain ⟨n,h₀,h₁,h₂⟩ := (hf.and_eventually
    ((htp.eventually (eventually_ge_atTop M)).and (htq.eventually (eventually_ge_atTop M)))).exists
  obtain ⟨hL,hR⟩ := lengths hg (hp n) (hq n) (hl n) (hr n) h₀
  rcases le_total (B n).p (B n).q with h|h
  · have hs : M ≤ g*(B n).p := by
      have hh := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ g by omega) (hp n).le
      rw [one_mul] at hh
      exact h₁.trans hh
    have ht := hM _ _ (B n).a hs (hl n)
      (fun i hi hj => ha n _ (Or.inl ⟨i,hi,hj,rfl⟩))
    exact (not_le_of_gt ht) (width hk (hp n) (by exact_mod_cast hks.le)
      ((mul_le_mul_of_nonneg_left (by exact_mod_cast h : ((B n).p:ℝ) ≤ (B n).q) hδ.le).trans hL))
  · have hs : M ≤ g*(B n).q := by
      have hh := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ g by omega) (hq n).le
      rw [one_mul] at hh
      exact h₂.trans hh
    have ht := hM _ _ (B n).b hs (hr n)
      (fun i hi hj => ha n _ (Or.inr ⟨i,hi,hj,rfl⟩))
    exact (not_le_of_gt ht) (width hk (hq n) (by exact_mod_cast hks.le)
      ((mul_le_mul_of_nonneg_left (by exact_mod_cast h : ((B n).q:ℝ) ≤ (B n).p) hδ.le).trans hR))

theorem excluded_of_short {A : Set ℕ} (hA : Short A) : ¬ sufficientCondition A := by
  rintro ⟨g,C,B,hm,(⟨_,δ,hδ,h⟩|⟨H,hH,h⟩)⟩
  · exact no_overlap_of_short hA hm hδ (fun _ => 0) (h.mono fun _ hi => hi.1)
  · apply no_overlap_of_short hA hm (one_div_pos.mpr (by exact_mod_cast hH : (0:ℝ)<H))
      (fun i => residue g (B i))
    apply h.mono
    rintro n ⟨v,_,hv⟩
    exact (circular_lower hH v _ (hm.2.2.2.1 n)).trans hv

lemma no_overlap {g C : ℤ} {B : ℕ → Block} (h : regularModels exampleSet g C B)
    {δ : ℝ} (hδ : 0 < δ) (r : ℕ → ℤ) :
    ¬ ∃ᶠ n in atTop, δ ≤ hullOverlap g (B n) (r n) / ((g : ℝ) * (B n).p * (B n).q) :=
  no_overlap_of_short short_int h hδ r

theorem excluded : ¬ sufficientCondition exampleSet :=
  excluded_of_short short_int

end Erdos332.Rise.Separation
