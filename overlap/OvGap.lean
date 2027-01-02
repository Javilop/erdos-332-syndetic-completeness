import OvBound

/-! Align a missing interval with a block length. Only tail pairs are used. -/
namespace Erdos332.Overlap
open Finset
noncomputable section
set_option autoImplicit false

def emptyBand (A : Set ℕ) (k a N : ℕ) : Prop :=
  ∀ x y, x ∈ A → y ∈ A → N ≤ x → N ≤ y →
    y+a < x+k → x < y+a+k → False

def holes (A : Set ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → ∃ a N : ℕ, k ≤ a ∧ k ∣ a ∧ emptyBand A k a N

theorem positive_void {A : Set ℕ} (h : ¬ HasBoundedGaps (D_A A))
    (k : ℕ) (hk : 0 < k) : ∃ N b : ℕ, ¬ window A (4*k) N (b:ℤ) := by
  rw [← tails_iff] at h
  have ex : ∃ N z, ¬ window A (8*k) N z := by
    by_contra! h'
    exact h ⟨8*k, by omega, h'⟩
  obtain ⟨N,z,hz⟩ := ex
  by_cases z0 : z + (4:ℤ)*k ≤ 0
  · refine ⟨N,(-z - (4:ℤ)*k + 1).toNat, ?_⟩
    rintro ⟨x,y,hx,hy,hx',hy',lo,hi⟩
    apply hz
    exact ⟨y,x,hy,hx,hy',hx',by omega,by omega⟩
  · refine ⟨N,z.toNat,?_⟩
    rintro ⟨x,y,hx,hy,hx',hy',lo,hi⟩
    exact hz ⟨x,y,hx,hy,hx',hy',by omega,by omega⟩

theorem get_holes {A : Set ℕ} (h : ¬ HasBoundedGaps (D_A A)) : holes A := by
  intro k hk
  obtain ⟨N,b,hb⟩ := positive_void h k hk
  let a := k*(b/k+2)
  have he : a = k*(b/k)+2*k := by unfold a; ring
  have h₁ := Nat.mod_add_div b k
  have h₂ := Nat.mod_lt b hk
  refine ⟨a,N,by omega, dvd_mul_right _ _, ?_⟩
  intro x y hx hy hx' hy' lo hi
  exact hb ⟨x,y,hx,hy,hx',hy',by omega,by omega⟩

def hits (F : Finset ℕ) (d : ℕ) : ℕ :=
  (F.filter fun x => x+d ∈ F).card

def sample (A : Set ℕ) (H : ℕ) (F : Finset ℕ) : Prop :=
  ∀ t ∈ F, t ∈ A ∧ H ≤ t

theorem zero_hits {A : Set ℕ} {k a N H s i j : ℕ} {F : Finset ℕ}
    (hf : sample A H F) (hN : N ≤ H) (hz : emptyBand A k a N) (ha : k ≤ a)
    (hi : i < k) (hj : j < k) :
    hits F (s+a+j-(s+i)) = 0 := by
  rw [hits,card_eq_zero,eq_empty_iff_forall_notMem]
  intro y hy
  obtain ⟨hy,hx⟩ := mem_filter.mp hy
  exact hz _ _ (hf _ hx).1 (hf _ hy).1
    (hN.trans (hf _ hx).2) (hN.trans (hf _ hy).2) (by omega) (by omega)

end
end Erdos332.Overlap
