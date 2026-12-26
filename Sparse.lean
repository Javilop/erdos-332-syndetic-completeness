import Pairs

/-! Uniform interval estimates and arbitrarily slow counting functions
for the two-point coding in Pairs. -/

namespace Erdos332
open Set
open scoped Classical

/-- Reciprocal tolerances suffice for zero upper Banach density. -/
def BanachZero (A : Set ℕ) : Prop :=
  ∀ K : ℕ, ∃ L : ℕ, ∀ N ≥ L, ∀ z : ℕ, K * (A ∩ Ico z (z + N)).ncard ≤ N

/-- One slot code plus a bit identifying the endpoint gives an injection. -/
private theorem count_slots {A : Set ℕ} (p : ℕ → ℕ) (B : ℕ) (code : ℕ → ℕ → ℕ)
    (hs : ∀ a ∈ A, ∃ i, slot p i a)
    (hb : ∀ a ∈ A, ∀ i, slot p i a → 2 * code i a + 1 < B)
    (hc : ∀ a ∈ A, ∀ b ∈ A, ∀ i j, slot p i a → slot p j b →
      code i a = code j b → i = j) :
    A.ncard ≤ B := by
  choose! idx hi using hs
  let f (a : ℕ) := 2 * code (idx a) a + if a = start p (idx a) then 0 else 1
  have hf : ∀ a ∈ A, f a ∈ Iio B := by
    intro a ha
    have := hb a ha (idx a) (hi a ha)
    simp only [mem_Iio, f]
    split <;> omega
  have hinj : InjOn f A := by
    intro a ha b hb' he
    have sa := hi a ha
    have sb := hi b hb'
    simp only [f] at he
    have hcode : code (idx a) a = code (idx b) b := by
      split_ifs at he <;> omega
    have hij := hc a ha b hb' (idx a) (idx b) sa sb hcode
    rw [hcode, hij] at he
    rw [hij] at sa
    unfold slot at sa sb
    split_ifs at he <;> omega
  have h := ncard_le_ncard_of_injOn f hf hinj (finite_Iio B)
  rwa [← Finset.coe_Iio, ncard_coe_finset, Nat.card_Iio] at h

/-- Small indices are recorded exactly. For indices at least t, an interval
of length t can meet only one slot, so the interval number suffices. -/
private def blockCode (t z i a : ℕ) : ℕ :=
  if i < t then i else t + (a - z) / t

private theorem blockCode_unique {p : ℕ → ℕ} {a b i j t z : ℕ}
    (ht : 0 < t) (ha : z ≤ a) (hb : z ≤ b)
    (sa : slot p i a) (sb : slot p j b)
    (he : blockCode t z i a = blockCode t z j b) : i = j := by
  unfold blockCode at he
  split_ifs at he with hi hj hj
  · exact he
  · have : t ≤ i := he.symm ▸ Nat.le_add_right _ _
    omega
  · have : t ≤ j := he ▸ Nat.le_add_right _ _
    omega
  · have eq := Nat.add_left_cancel he
    have a₁ := Nat.div_mul_le_self (a - z) t
    have a₂ := Nat.lt_div_mul_add (a := a - z) ht
    have b₁ := Nat.div_mul_le_self (b - z) t
    have b₂ := Nat.lt_div_mul_add (a := b - z) ht
    rw [eq] at a₁ a₂
    rcases lt_trichotomy i j with hij | hij | hij
    · have := separate hij sa sb
      omega
    · exact hij
    · have := separate hij sb sa
      omega

theorem output_interval_bound (p : ℕ → ℕ) (x : MatrixBits) (t z N : ℕ) (ht : 0 < t) :
    (ones (output p x) ∩ Ico z (z + N)).ncard ≤ 2 * (t + N / t + 1) := by
  apply count_slots p _ (blockCode t z)
  · intro a ha
    obtain ⟨i,hi,_⟩ := mem_out.mp ha.1
    exact ⟨i,hi⟩
  · intro a ha i _
    have hz := mem_Ico.mp ha.2
    have hd := Nat.div_le_div_right (c := t) (show a - z ≤ N by omega)
    have := Nat.zero_le (N / t)
    unfold blockCode
    split <;> omega
  · intro a ha b hb i j sa sb he
    exact blockCode_unique ht (mem_Ico.mp ha.2).1 (mem_Ico.mp hb.2).1 sa sb he

/-- The same interval bound works simultaneously for every input and padding. -/
theorem output_banachZero (p : ℕ → ℕ) (x : MatrixBits) :
    BanachZero (ones (output p x)) := by
  intro K
  let t := 4 * K + 1
  have ht : 0 < t := by unfold t; omega
  refine ⟨4 * K * (t + 1), ?_⟩
  intro N hN z
  apply le_trans (Nat.mul_le_mul_left K (output_interval_bound p x t z N ht))
  have hd : 4 * K * (N / t) ≤ N :=
    (Nat.mul_le_mul_right _ (show 4 * K ≤ t by unfold t; omega)).trans (Nat.mul_div_le N t)
  rw [Nat.mul_assoc 4 K] at hN hd
  rw [Nat.mul_left_comm K 2, show t + N / t + 1 = t + 1 + N / t by omega, Nat.mul_add K]
  omega

/-- A single padding works for every input, including at the first few values of N. -/
theorem exists_sparse_padding (g : ℕ → ℕ) (hg : Monotone g)
    (hu : ∀ M : ℕ, ∃ n, M ≤ g n) :
    ∃ p : ℕ → ℕ, ∀ (x : MatrixBits) (N : ℕ),
      (ones (output p x) ∩ Iic N).ncard ≤ g N := by
  choose u hu' using hu
  let p (i : ℕ) := u (2 * i + 2)
  refine ⟨p, ?_⟩
  intro x N
  apply count_slots p _ (fun i _ => i)
  · intro a ha
    obtain ⟨i,hi,_⟩ := mem_out.mp ha.1
    exact ⟨i,hi⟩
  · intro a ha i hi
    have h₁ := (start_ge p i).2
    have h₂ := mem_Iic.mp ha.2
    have h₃ : p i ≤ N := by unfold slot at hi; omega
    exact (hu' (2 * i + 2)).trans (hg h₃)
  · intro _ _ _ _ _ _ _ _ he
    exact he

end Erdos332

