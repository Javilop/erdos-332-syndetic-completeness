import Results

/-! Uniform slot counts adapted from Sparse.lean in the same project.
Slots no longer need to run in spatial order, and may be absent. -/

namespace Erdos332.SlotBounds

open Set
open scoped Classical
set_option autoImplicit false

variable {P : ℕ → ℕ → Prop} (two : ∀ i, ∃ x y, ∀ n, P i n → n=x ∨ n=y)
  (separated : ∀ {i j a b}, i < j → P j b → P i a → a+i < b ∨ b+i < a)

include two in
theorem count {X : Set ℕ} (hX : ∀ a ∈ X, ∃ i, P i a)
    (code : ℕ → ℕ → ℕ) (B : ℕ)
    (hB : ∀ a ∈ X, ∀ i, P i a → 2 * code i a + 1 < B)
    (hc : ∀ a ∈ X, ∀ b ∈ X, ∀ i j, P i a → P j b →
      code i a = code j b → i = j) :
    X.ncard ≤ B := by
  choose! idx hi using hX
  choose left right hh using two
  let f (a : ℕ) := 2 * code (idx a) a + if a = left (idx a) then 0 else 1
  have hf : ∀ a ∈ X, f a ∈ Iio B := by
    intro a ha
    have := hB a ha (idx a) (hi a ha)
    simp only [mem_Iio,f]
    split <;> omega
  have hinj : InjOn f X := by
    intro a ha b hb he
    have sa := hi a ha
    have sb := hi b hb
    simp only [f] at he
    have heq : code (idx a) a = code (idx b) b := by split_ifs at he <;> omega
    have hij := hc a ha b hb (idx a) (idx b) sa sb heq
    rw [hij] at sa
    have := hh _ _ sa
    have := hh _ _ sb
    rw [heq,hij] at he
    split_ifs at he <;> omega
  have h' := ncard_le_ncard_of_injOn f hf hinj (finite_Iio B)
  rwa [← Finset.coe_Iio,ncard_coe_finset,Nat.card_Iio] at h'

private def bin (t z i a : ℕ) : ℕ :=
  if i < t then i else t + (a - z) / t

include two separated in
theorem interval_bound {X : Set ℕ} (hX : ∀ a ∈ X, ∃ i, P i a) (t z N : ℕ) (ht : 0 < t) :
    (X ∩ Ico z (z+N)).ncard ≤ 2*(t+N/t+1) := by
  apply count (X := X ∩ Ico z (z+N)) two (fun x hx => hX x hx.1) (bin t z)
  · intro a ha i _
    have hz := mem_Ico.mp ha.2
    have hd := Nat.div_le_div_right (c := t) (show a-z ≤ N by omega)
    have := Nat.zero_le (N/t)
    unfold bin
    split <;> omega
  · intro a ha b hb i j hi hj he
    have h₁ := (mem_Ico.mp ha.2).1
    have h₂ := (mem_Ico.mp hb.2).1
    have := Nat.zero_le ((a-z)/t)
    have := Nat.zero_le ((b-z)/t)
    unfold bin at he
    split_ifs at he with h h' h'
    · exact he
    · omega
    · omega
    · have eq := Nat.add_left_cancel he
      have a₁ := Nat.div_mul_le_self (a-z) t
      have a₂ := Nat.lt_div_mul_add (a := a-z) ht
      have b₁ := Nat.div_mul_le_self (b-z) t
      have b₂ := Nat.lt_div_mul_add (a := b-z) ht
      rw [eq] at a₁ a₂
      rcases lt_trichotomy i j with hij|hij|hij
      · have := separated hij hj hi; omega
      · exact hij
      · have := separated hij hi hj; omega

include two separated in
theorem zero_density {X : Set ℕ} (hX : ∀ a ∈ X, ∃ i, P i a) : BanachZero X := by
  intro K
  let t := 4*K+1
  have ht : 0 < t := by unfold t; omega
  refine ⟨4*K*(t+1),fun N hN z => ?_⟩
  apply le_trans (Nat.mul_le_mul_left K (interval_bound two separated hX t z N ht))
  have hd : 4*K*(N/t) ≤ N :=
    (Nat.mul_le_mul_right _ (show 4*K ≤ t by unfold t; omega)).trans (Nat.mul_div_le N t)
  rw [Nat.mul_assoc 4 K] at hN hd
  rw [Nat.mul_left_comm K 2,show t+N/t+1=t+1+N/t by omega,Nat.mul_add K]
  omega

end Erdos332.SlotBounds
