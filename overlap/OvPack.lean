import OvCost

/-! A packing is a list of shifts for which no nontrivial overlap persists. -/
namespace Erdos332.Overlap
open Finset
noncomputable section
set_option autoImplicit false

def packing (A : Set ℕ) (p : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ i j, i < j → j < n → p i < p j ∧ (↑(p j) - ↑(p i) : ℤ) ∉ D_A A

def clear (A : Set ℕ) (p : ℕ → ℕ) (n N : ℕ) : Prop :=
  ∀ i j, i < j → j < n → ∀ x y, x ∈ A → y ∈ A →
    N ≤ x → N ≤ y → (x:ℤ)-y ≠ (p j:ℤ)-p i

theorem clear_at {A : Set ℕ} {p : ℕ → ℕ} {n : ℕ}
    (hp : packing A p n) : ∃ N, clear A p n N := by
  let X := (range n ×ˢ range n).filter fun z => z.1 < z.2
  have hh : ∀ z ∈ X, ∃ N : ℕ, ∀ x y : ℕ, x ∈ A → y ∈ A →
      N ≤ x → N ≤ y → (x:ℤ)-y ≠ (p z.2:ℤ)-p z.1 := by
    intro z hz
    obtain ⟨hb,hl⟩ := mem_filter.mp hz
    have hh := (hp _ _ hl (mem_range.mp (mem_product.mp hb).2)).2
    rw [mem_iff] at hh
    push Not at hh
    exact hh
  choose! f hf using hh
  refine ⟨(X.image f).sup id, ?_⟩
  intro i j hi hj x y hx hy hx' hy'
  have hz : (i,j) ∈ X := mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_range.mpr (hi.trans hj),mem_range.mpr hj⟩,hi⟩
  have hl : f (i,j) ≤ (X.image f).sup id := le_sup (f:=id) (mem_image_of_mem f hz)
  exact hf _ hz _ _ hx hy (hl.trans hx') (hl.trans hy')

theorem frame.orthogonal {A : Set ℕ} {p : ℕ → ℕ} {n N H m : ℕ} {u v : Row}
    (hp : packing A p n) (hc : clear A p n N) (hn : N ≤ H)
    (hf : frame A H m u v) (t : ℕ) (ht : ∀ j < n, t+p j < H)
    (i j : ℕ) (hi : i < j) (hj : j < n) :
    dot m (u (t+p i)) (u (t+p j)) = dot m (v (t+p i)) (v (t+p j)) := by
  obtain ⟨_,F,hs,r,s,_,_,he⟩ := hf
  have h₀ := (hp i j hi hj).1
  have hz : hits F (t+p j-(t+p i)) = 0 := by
    rw [hits,card_eq_zero,eq_empty_iff_forall_notMem]
    intro y hy
    obtain ⟨hy,hx⟩ := mem_filter.mp hy
    exact hc i j hi hj _ _ (hs _ hx).1 (hs _ hy).1
      (hn.trans (hs _ hx).2) (hn.trans (hs _ hy).2) (by omega)
  have he' := he (t+p i) (t+p j) (by omega) (ht j hj)
  rw [ite_eq_right (by omega),hz,Nat.cast_zero,mul_zero] at he'
  exact sub_eq_zero.mp he'

def comb (p : ℕ → ℕ) (n : ℕ) (u : Row) (t : ℕ) : Vec :=
  seg (fun i => u (t+p i)) 0 n

theorem frame.packed {A : Set ℕ} {p : ℕ → ℕ} {n N H m : ℕ} {u v : Row} {b : ℝ}
    (hp : packing A p n) (hc : clear A p n N) (hn : N ≤ H)
    (hf : frame A H m u v) (he : ∀ i < H, en m (u i) ≤ b)
    (t : ℕ) (ht : ∀ j < n, t+p j < H) :
    en m (comb p n u t) ≤ (n:ℝ)^2*(b-1)+n := by
  have unit : ∀ i < n, en m (v (t+p i)) ≤ b-1 := by
    intro i hi
    have h := hf.1 (t+p i) 1 (by decide) (ht i hi)
    simp only [seg_one,Nat.cast_one,one_pow] at h
    linarith only [h,he _ (ht i hi)]
  have row : ∀ i < n, ∀ j < n, dot m (u (t+p i)) (u (t+p j)) ≤
      b-1 + (if i=j then 1 else 0) := by
    intro i hi j hj
    rcases lt_trichotomy i j with hij|rfl|hji
    · rw [hf.orthogonal hp hc hn t ht i j hij hj,ite_eq_right hij.ne]
      linarith only [unit i hi,unit j hj,pair_bound m (v (t+p i)) (v (t+p j))]
    · simpa only [ite_true,sub_add_cancel] using (show dot m (u (t+p i)) (u (t+p i)) ≤ b from he _ (ht i hi))
    · rw [flipDot,hf.orthogonal hp hc hn t ht j i hji hi,ite_eq_right hji.ne']
      linarith only [unit i hi,unit j hj,pair_bound m (v (t+p j)) (v (t+p i))]
  simp only [en,comb,seg_dot,zero_add]
  calc
    _ ≤ ∑ _i ∈ range n, ((n:ℝ)*(b-1)+1) := by
      apply sum_le_sum
      intro i hi
      apply le_trans (sum_le_sum (s:=range n)
        (fun j hj => row i (mem_range.mp hi) j (mem_range.mp hj)))
      simp [sum_add_distrib,hi]
      linarith
    _ = _ := by simp; ring

end
end Erdos332.Overlap
