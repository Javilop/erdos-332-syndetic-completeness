import Copies332

/-!
# The copied ramps have zero upper Banach density

Among any 4t consecutive gaps far enough along there are 2t successive
terms of one ramp. Its final t terms each have size at least t.
-/

namespace Erdos332.Rise

open Set
open scoped Classical

private lemma walk_expand {u : ℕ → ℕ} (hu : StrictMono u) {i t : ℕ}
    (h : t ≤ i) (m : ℕ) : walk u i + t*m ≤ walk u (i+m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_succ i m, show walk u (i+m+1) = walk u (i+m) + u (i+m) from rfl, Nat.mul_succ]
    have ht : t ≤ u (i+m) := (by omega : t ≤ i+m).trans (hu.id_le _)
    omega

private lemma copy_expand {u : ℕ → ℕ} (hu : StrictMono u) (k s t : ℕ)
    (h : s+2*t ≤ k+1) :
    copies u (tri k + s) + t*t ≤ copies u (tri k + (s+2*t)) := by
  rw [copies_block _ k s (by omega), copies_block _ _ _ h]
  have hw := walk_expand hu (show t ≤ s+t by omega) t
  rw [show s + t + t = s + 2*t by omega] at hw
  have := walk_le u (Nat.le_add_right s t)
  omega

lemma late_growth {u : ℕ → ℕ} (hu : StrictMono u) (hp : ∀ i, 0 < u i)
    (t i : ℕ) (hi : tri (4*t) ≤ i) :
    copies u i + t*t ≤ copies u (i+4*t) := by
  obtain ⟨k,s,hs,he⟩ := block_exists i
  have hk := block_le hs (hi.trans he.le)
  have hc := (copies_mono hp).monotone
  by_cases h : s + 2*t ≤ k+1
  · have hb := copy_expand hu k s t h
    rw [← he] at hb
    exact hb.trans (hc (by omega))
  · have hb := copy_expand hu (k+1) 0 t (by omega)
    have h1 : i ≤ tri (k+1) + 0 := by rw [tri]; omega
    have h2 : tri (k+1) + (0+2*t) ≤ i + 4*t := by rw [tri]; omega
    exact (Nat.add_le_add_right (hc h1) _).trans (hb.trans (hc h2))

private lemma count_image (a : ℕ → ℕ) (n : ℕ) : (a '' Iio n).ncard ≤ n := by
  have h := Set.ncard_image_le (f := a) (finite_Iio n)
  exact h.trans (by rw [← Finset.coe_Iio, ncard_coe_finset, Nat.card_Iio])

lemma interval_bound {a : ℕ → ℕ} (ha : StrictMono a) {P B J : ℕ} (hb : 0 < B)
    (h : ∀ i ≥ J, a i + B ≤ a (i+P)) (z N : ℕ) :
    (range a ∩ Ico z (z+N)).ncard ≤ J + P*(N/B+1) := by
  have hex : ∃ i, J ≤ i ∧ z ≤ a i :=
    ⟨J+z, Nat.le_add_right _ _, (Nat.le_add_left _ _).trans (ha.id_le _)⟩
  let r := Nat.find hex
  have hr : J ≤ r ∧ z ≤ a r := Nat.find_spec hex
  have he : ∀ m : ℕ, z + B*m ≤ a (r+P*m) := by
    intro m
    induction m with
    | zero => simpa using hr.2
    | succ m ih =>
      rw [Nat.mul_succ, Nat.mul_succ, ← Nat.add_assoc, ← Nat.add_assoc]
      exact (Nat.add_le_add_right ih B).trans (h _ (hr.1.trans (Nat.le_add_right _ _)))
  let M := P*(N/B+1)
  have hu : z+N < a (r+M) := (Nat.add_lt_add_left (Nat.lt_mul_div_succ N hb) z).trans_le (he _)
  let b := fun k => a (r+k)
  have hsub : range a ∩ Ico z (z+N) ⊆ a '' Iio J ∪ b '' Iio M := by
    rintro _ ⟨⟨i,rfl⟩,hzi⟩
    obtain ⟨hi,hj⟩ := mem_Ico.mp hzi
    by_cases hsmall : i < J
    · exact Or.inl ⟨i, hsmall, rfl⟩
    · have hri : r ≤ i := le_of_not_gt fun hlt =>
        Nat.find_min hex hlt ⟨le_of_not_gt hsmall,hi⟩
      have hbig := ha.lt_iff_lt.mp (hj.trans hu)
      exact Or.inr ⟨i-r, mem_Iio.mpr (by omega), congrArg a (by omega : r+(i-r)=i)⟩
  exact (Set.ncard_le_ncard hsub
    (((finite_Iio _).image _).union ((finite_Iio _).image _))).trans
      ((Set.ncard_union_le _ _).trans (Nat.add_le_add (count_image _ _) (count_image _ _)))

theorem copies_sparse {u : ℕ → ℕ} (hu : StrictMono u) (hp : ∀ i, 0 < u i) :
    BanachZero (range (copies u)) := by
  intro K
  by_cases hk : K = 0
  · exact ⟨0, fun _ _ _ => by simp [hk]⟩
  let t := 8*K
  let P := 4*t
  let J := tri P
  have ht : 0 < t := by unfold t; omega
  refine ⟨2*(K*(J+P)), fun N hN z => ?_⟩
  apply (Nat.mul_le_mul_left K
    (interval_bound (copies_mono hp) (Nat.mul_pos ht ht) (late_growth hu hp t) z N)).trans
  change K*(J+P*(N/(t*t)+1)) ≤ N
  have hmul := Nat.mul_div_le N (t*t)
  have hid : 2*(K*(J+P*(N/(t*t)+1))) =
      2*(K*(J+P)) + t*t*(N/(t*t)) := by
    unfold P t
    ring
  omega

end Erdos332.Rise
