import EraseStream

/-! Uniform estimates on all intervals, not only on prefixes. -/
namespace Erdos332.Quota.Erase
open Finset
open scoped Classical
set_option autoImplicit false

def squares (X : Set ℕ) : Prop :=
  ∀ r : ℕ, 0 < r → ∃ N, ∀ z ≥ N, ((Ico z (z+r*r)).filter (· ∈ X)).card ≤ r

def zeroBanach (X : Set ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → ∃ L, ∀ l ≥ L, ∀ z, k * ((Ico z (z+l)).filter (· ∈ X)).card ≤ l

variable {A : Set ℕ} {r i j z x y : ℕ} {g : ℕ → ℕ}

theorem beyond_gate (ha : cofinal A) (hx : x ∈ block g A i)
    (hz : gate g A r ≤ x) : r ≤ i := by
  by_contra hn
  have hh : x ≤ (block g A i).sup id := le_sup (f := id) hx
  have hl := le_trans ((gate_mono ha g).monotone (show i+1 ≤ r by omega)) hz
  change (block g A i).sup id + (i+1)*(i+1) + 1 + floorAt g (i+1) ≤ x at hl
  omega

theorem same_block (ha : cofinal A) (hx : x ∈ block g A i) (hy : y ∈ block g A j)
    (hz : gate g A r ≤ z) (h1 : z ≤ x ∧ x < z+r*r) (h2 : z ≤ y ∧ y < z+r*r) :
    i = j := by
  rcases lt_trichotomy i j with h|h|h
  · have := separated ha g h _ hx _ hy
    have hr : r ≤ i+1 := Nat.le_succ_of_le (beyond_gate ha hx (le_trans hz h1.1))
    have := Nat.mul_le_mul hr hr
    omega
  · exact h
  have := separated ha g h _ hy _ hx
  have hr : r ≤ j+1 := Nat.le_succ_of_le (beyond_gate ha hy (le_trans hz h2.1))
  have := Nat.mul_le_mul hr hr
  omega

theorem sample_squares (ha : cofinal A) (g : ℕ → ℕ) : squares (Set.range (sample g A)) := by
  intro r hr
  refine ⟨gate g A r,fun z hz => ?_⟩
  let Y := (Ico z (z+r*r)).filter (· ∈ Set.range (sample g A))
  change Y.card ≤ r
  by_cases hn : Y.Nonempty
  · obtain ⟨x,hx⟩ := hn
    obtain ⟨h1,i,rfl⟩ := mem_filter.mp hx
    have hi := inside_block ha g i
    have hri := beyond_gate ha hi (le_trans hz (mem_Ico.mp h1).1)
    apply (block_spec ha g (clock i)).2.2 r hr (by omega) z Y _
      (fun _ h => mem_Ico.mp (mem_filter.mp h).1)
    intro y hy
    obtain ⟨h2,j,rfl⟩ := mem_filter.mp hy
    have hj := inside_block ha g j
    rw [same_block ha hi hj hz (mem_Ico.mp h1) (mem_Ico.mp h2)]
    exact hj
  rw [not_nonempty_iff_eq_empty.mp hn,card_empty]
  exact Nat.zero_le _

theorem square_count {X : Set ℕ} {N : ℕ}
    (h : ∀ z ≥ N, ((Ico z (z+r*r)).filter (· ∈ X)).card ≤ r)
    (hz : N ≤ z) (m : ℕ) :
    hits X (z + m*(r*r)) ≤ hits X z + m*r := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul,Nat.succ_mul,← Nat.add_assoc,
      hits_split X (Nat.le_add_right (z + m*(r*r)) (r*r))]
    have := h (z+m*(r*r)) (by omega)
    omega

theorem zero_of_squares {X : Set ℕ} (h : squares X) : zeroBanach X := by
  intro k hk
  let r := 2*k
  have hr : 0 < r := by unfold r; omega
  obtain ⟨N,hN⟩ := h r hr
  refine ⟨2*k*(N+r),fun l hl z => ?_⟩
  let m := l/(r*r)
  have hlo : m*(r*r) ≤ l := by rw [Nat.mul_comm]; exact Nat.mul_div_le _ _
  have hhi : l < (m+1)*(r*r) := by
    rw [Nat.mul_comm]
    exact Nat.lt_mul_div_succ l (Nat.mul_pos hr hr)
  have h1 := square_count hN (Nat.le_add_left N z) (m+1)
  have h2 := hits_loss X (Nat.le_add_right z N)
  have h3 := hits_mono X (show z+l ≤ z+N+(m+1)*(r*r) by omega)
  rw [hits_split X (Nat.le_add_right z l)] at h3
  have hc : ((Ico z (z+l)).filter (· ∈ X)).card ≤ N + (m+1)*r := by omega
  have hm : 2*k*(m*r) ≤ l := by
    calc
      _ = m*(r*r) := by unfold r; ring
      _ ≤ l := hlo
  nlinarith only [hl,hm,Nat.mul_le_mul_left k hc]

theorem sample_sparse (ha : cofinal A) (g : ℕ → ℕ) :
    zeroBanach (Set.range (sample g A)) := zero_of_squares (sample_squares ha g)

end Erdos332.Quota.Erase
