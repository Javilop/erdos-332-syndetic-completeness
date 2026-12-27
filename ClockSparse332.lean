import ClockPlan332

/-! # Arithmetic of the paired streams

The padded block counts adapt the slot-count argument in Sparse. Each
block contributes at most two points. Separation grows uniformly with
its index and the all-delayed version has divergence also inside blocks.
-/

noncomputable section
namespace Erdos332.Clock
open Set
open scoped Classical
set_option autoImplicit false

namespace Plan
variable (L : Plan) (U : Set ℕ)

theorem separate {i j a b : ℕ} (h : i < j)
    (ha : a = L.x i ∨ a = L.second U i) (hb : b = L.x j ∨ b = L.second U j) :
    a + j < b := by
  have := L.strict.monotone (show i+1 ≤ j from h)
  have := L.bounds U ha
  have := L.bounds U hb
  omega

theorem cofinite {R : ℕ} (h : ∀ d ≥ R, Often (fun j => j ∈ U ∧ L.y j = L.x j + d))
    (d : ℤ) (hd : R ≤ d.natAbs) : d ∈ D_A (ones (L.word U)) := by
  apply (mem_iff _ _).mpr
  intro N
  obtain ⟨j,hj,hU,hy⟩ := h d.natAbs hd N
  have hx : L.x j ∈ ones (L.word U) := (L.mem U _).mpr ⟨j,Or.inl rfl⟩
  have hz : L.y j ∈ ones (L.word U) :=
    (L.mem U _).mpr ⟨j,Or.inr (by simp [second,hU])⟩
  have := L.room j
  by_cases hp : 0 ≤ d
  · exact ⟨_,_,hz,hx,by omega,by omega,by omega⟩
  · exact ⟨_,_,hx,hz,by omega,by omega,by omega⟩

theorem delayed : D_A (ones (L.word ∅)) = {0} := by
  ext d
  constructor
  · intro hd
    change d = 0
    obtain ⟨a,b,ha,hb,ha',hb',he⟩ := (mem_iff _ _).mp hd (L.p (d.natAbs+1))
    obtain ⟨i,hi⟩ := (L.mem ∅ a).mp ha
    obtain ⟨j,hj⟩ := (L.mem ∅ b).mp hb
    have big {n k : ℕ} (hn : L.p (d.natAbs+1) ≤ n)
        (hk : n = L.x k ∨ n = L.second ∅ k) : d.natAbs < k := by
      have hh := hn.trans_lt (L.bounds ∅ hk).2
      have := L.strict.lt_iff_lt.mp hh
      omega
    have := big ha' hi
    have := big hb' hj
    rcases lt_trichotomy i j with hij|rfl|hji
    · have := L.separate ∅ hij hi hj
      omega
    · simp [second] at hi hj
      have := L.rise i
      have := L.delay i
      omega
    · have := L.separate ∅ hji hj hi
      omega
  · rintro (rfl : d = 0)
    apply (mem_iff _ _).mpr
    intro N
    have hx : L.x N ∈ ones (L.word ∅) := (L.mem ∅ _).mpr ⟨N,Or.inl rfl⟩
    have := L.room N
    exact ⟨_,_,hx,hx,by omega,by omega,sub_self _⟩

private theorem count {A : Set ℕ} (hs : A ⊆ ones (L.word U)) (B : ℕ) (g : ℕ → ℕ → ℕ)
    (hb : ∀ a ∈ A, ∀ i, (a = L.x i ∨ a = L.second U i) → 2 * g i a + 1 < B)
    (hc : ∀ a ∈ A, ∀ b ∈ A, ∀ i j,
      (a = L.x i ∨ a = L.second U i) → (b = L.x j ∨ b = L.second U j) →
      g i a = g j b → i = j) :
    A.ncard ≤ B := by
  have hidx : ∀ a ∈ A, ∃ i, a = L.x i ∨ a = L.second U i :=
    fun a ha => (L.mem U a).mp (hs ha)
  choose! idx hi using hidx
  let f (a : ℕ) := 2 * g (idx a) a + if a = L.x (idx a) then 0 else 1
  have hf : ∀ a ∈ A, f a ∈ Iio B := by
    intro a ha
    have := hb a ha (idx a) (hi a ha)
    simp only [mem_Iio,f]
    split <;> omega
  have hinj : InjOn f A := by
    intro a ha b hb' he
    have sa := hi a ha
    have sb := hi b hb'
    simp only [f] at he
    have hcode : g (idx a) a = g (idx b) b := by
      split_ifs at he <;> omega
    have hij := hc a ha b hb' (idx a) (idx b) sa sb hcode
    rw [hcode,hij] at he
    rw [hij] at sa
    split_ifs at he <;> omega
  have h := ncard_le_ncard_of_injOn f hf hinj (finite_Iio B)
  rwa [← Finset.coe_Iio,ncard_coe_finset,Nat.card_Iio] at h

theorem budget_bound {g : ℕ → ℕ} (hg : Monotone g)
    (hp : ∀ j, 2*j+2 ≤ g (L.x j)) : L.word U ∈ budget g := by
  intro N
  apply L.count U inter_subset_left _ (fun i _ => i)
  · intro a ha i hi
    have hx : L.x i ≤ a := by have := L.second_bounds U i; omega
    exact (hp i).trans (hg (hx.trans (mem_Iic.mp ha.2)))
  · exact fun _ _ _ _ _ _ _ _ h => h

private def bin (t z i a : ℕ) := if i < t then i else t + (a-z)/t

theorem interval_count (t z N : ℕ) (ht : 0 < t) :
    (ones (L.word U) ∩ Ico z (z+N)).ncard ≤ 2 * (t + N/t + 1) := by
  apply L.count U inter_subset_left _ (bin t z)
  · intro a ha i _
    have h := mem_Ico.mp ha.2
    have hd := Nat.div_le_div_right (c := t) (show a-z ≤ N by omega)
    have := Nat.zero_le (N/t)
    unfold bin
    split <;> omega
  · intro a ha b hb i j sa sb he
    have haz := (mem_Ico.mp ha.2).1
    have hbz := (mem_Ico.mp hb.2).1
    unfold bin at he
    split_ifs at he with hi hj hj
    · exact he
    · have : t ≤ i := he.symm ▸ Nat.le_add_right _ _
      omega
    · have : t ≤ j := he ▸ Nat.le_add_right _ _
      omega
    · have eq := Nat.add_left_cancel he
      have a₁ := Nat.div_mul_le_self (a-z) t
      have a₂ := Nat.lt_div_mul_add (a := a-z) ht
      have b₁ := Nat.div_mul_le_self (b-z) t
      have b₂ := Nat.lt_div_mul_add (a := b-z) ht
      rw [eq] at a₁ a₂
      rcases lt_trichotomy i j with hij|hij|hij
      · have := L.separate U hij sa sb
        omega
      · exact hij
      · have := L.separate U hij sb sa
        omega

theorem banach : BanachZero (ones (L.word U)) := by
  intro K
  let t := 4*K+1
  have ht : 0 < t := by unfold t; omega
  refine ⟨4*K*(t+1),?_⟩
  intro N hN z
  apply le_trans (Nat.mul_le_mul_left K (L.interval_count U t z N ht))
  have hd : 4*K*(N/t) ≤ N :=
    (Nat.mul_le_mul_right _ (show 4*K ≤ t by unfold t; omega)).trans (Nat.mul_div_le N t)
  rw [Nat.mul_assoc 4 K] at hN hd
  rw [Nat.mul_left_comm K 2,show t+N/t+1 = t+1+N/t by omega,Nat.mul_add K]
  omega

end Plan

end Erdos332.Clock
