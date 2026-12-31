import PatchBoundary

/-! No look-ahead or exceptions in the aligned block count.
The growth boundary is the same in this standard presentation. -/
namespace Erdos332.Patch
open Set
open scoped Classical
noncomputable section
set_option autoImplicit false

def word (A : Set ℕ) (n j : ℕ) := {u | u < B n ∧ B n*j + u ∈ A}

def words (A : Set ℕ) (n : ℕ) := (Set.range (word A n)).ncard

theorem finite_words (A : Set ℕ) (n : ℕ) : (Set.range (word A n)).Finite := by
  refine (finite_Iio (B n)).powerset.subset ?_
  rintro _ ⟨j,rfl⟩ u hu
  exact hu.1

def stitch (n : ℕ) (s : Set ℕ × Set ℕ) : Set ℕ :=
  {u | u ∈ s.1 ∨ (B n ≤ u ∧ u - B n ∈ s.2 ∧ ∃ a ∈ s.1, u ≤ a + L n)}

theorem reading (A : Set ℕ) (n j : ℕ) :
    stitch n (word A n j,word A n (j+1)) = patch A n j := by
  ext u
  change u ∈ word A n j ∨ (B n ≤ u ∧ u-B n ∈ word A n (j+1) ∧
    ∃ a ∈ word A n j, u ≤ a+L n) ↔ _
  constructor
  · rintro (⟨h,hh⟩|⟨h,⟨_,hh⟩,a,⟨ha,hb⟩,hl⟩)
    · exact ⟨hh,Or.inl h⟩
    · have he : B n*(j+1)+(u-B n) = B n*j+u := by rw [Nat.mul_succ]; omega
      exact ⟨he ▸ hh,Or.inr ⟨a,ha,hb,hl⟩⟩
  · rintro ⟨h,hu⟩
    by_cases ht : u < B n
    · exact Or.inl ⟨ht,h⟩
    obtain ⟨a,ha,hb,hl⟩ := hu.resolve_left ht
    have := size n
    have he : B n*(j+1)+(u-B n) = B n*j+u := by rw [Nat.mul_succ]; omega
    exact Or.inr ⟨by omega,⟨by omega,he.symm ▸ h⟩,a,⟨ha,hb⟩,hl⟩

theorem word_bound (A : Set ℕ) (n : ℕ) : width A n ≤ (words A n)^2 := by
  let S := Set.range (word A n)
  have hs : S.Finite := finite_words _ _
  have sub : deck A n ⊆ stitch n '' (S ×ˢ S) := by
    rintro W ⟨_,j,_,rfl⟩
    exact ⟨_,⟨⟨j,rfl⟩,⟨j+1,rfl⟩⟩,reading A n j⟩
  have hh := (ncard_le_ncard sub ((hs.prod hs).image _)).trans (ncard_image_le (hs.prod hs))
  rw [ncard_prod] at hh
  rw [pow_two]
  exact hh

theorem stack_bound (f : ℕ → Prop) (p : ℕ → ℕ) (n : ℕ) :
    words (stack f p) n ≤ width (stack f p) n + 3 := by
  let A := stack f p
  let T := deck A n
  let S := insert (word A n 0) (insert (∅ : Set ℕ) (insert ({0} : Set ℕ) T))
  have sub : Set.range (word A n) ⊆ S := by
    rintro _ ⟨j,rfl⟩
    by_cases hz : j = 0
    · subst j
      exact Or.inl rfl
    have hj : 0 < j := by omega
    apply Or.inr
    by_cases hn : (word A n j).Nonempty
    · obtain ⟨a,ha⟩ := hn
      have hzero : 0 ∈ word A n j := by
        obtain ⟨d,hf,hd⟩ := ha.2
        exact ⟨pos n,d,hf,(slice hj ha.1 hd).2 _ (startFan _ _)⟩
      apply Or.inr
      by_cases he : word A n j = {0}
      · exact Or.inl he
      apply Or.inr
      have hr : rich (word A n j) := by
        by_contra hh
        apply he
        ext u
        exact ⟨fun hu => show u = 0 from Nat.eq_zero_of_not_pos
            (fun ht => hh ⟨0,hzero,u,hu,ht⟩),fun h => (show u = 0 from h).symm ▸ hzero⟩
      refine ⟨hr,j,hj,?_⟩
      ext t
      exact ⟨fun h => ⟨interior hj h,h.1⟩,fun h => ⟨h.2,Or.inl h.1⟩⟩
    · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hn)
  have ht : T.Finite := finite_deck _ _
  have hh := ncard_le_ncard sub (((ht.insert _).insert _).insert _)
  have h1 := ncard_insert_le ({0} : Set ℕ) T
  have h2 := ncard_insert_le (∅ : Set ℕ) (insert ({0} : Set ℕ) T)
  have h3 := ncard_insert_le (word A n 0) (insert (∅ : Set ℕ) (insert ({0} : Set ℕ) T))
  change (Set.range (word A n)).ncard ≤ T.ncard + 3
  unfold S at hh
  omega

theorem aligned_test {A : Set ℕ} {k : ℕ} (h : ∀ n, words A n ≤ k) :
    HasBoundedGaps (D_A A) ↔ passes A (k^2) :=
  classified ⟨0,fun n _ => (word_bound A n).trans (Nat.pow_le_pow_left (h n) _)⟩

end
end Erdos332.Patch
