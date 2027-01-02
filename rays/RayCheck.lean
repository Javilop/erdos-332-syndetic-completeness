import RayStep

/-! A finite inspection of two quadratically sampled columns in a fixed table. -/
noncomputable section
namespace Erdos332.Rays
open Set
open scoped Classical
set_option autoImplicit false

abbrev Table := ℕ → ℕ → ℕ

/-- Each column is inspected separately. The common base is at least t. -/
def mark (B : Table) (r : ℕ) (u : ℝ) (t : ℕ) : ℕ :=
  (B r t + t) + ⌈u * (t:ℝ)^2⌉₊

def present (A : Set ℕ) (B : Table) (r : ℕ) (u : ℝ) (l : ℕ) (E : Finset ℕ) : Prop :=
  ∀ t : ℕ, 1 ≤ t → t ≤ l → t ∉ E → mark B r u t ∈ A

def check (A : Set ℕ) (B : Table) (h : ℕ) : Prop :=
  ∃ (r m : ℕ) (u v : ℝ) (E F : Finset ℕ),
    0 ≤ u ∧ u ≤ v ∧ 1 ≤ (v-u)*(m:ℝ)^2 ∧ (v-u)*(m:ℝ)^2 ≤ 4 ∧
    32*h*(E.card+F.card+1) ≤ m ∧
    present A B r u (h*m) E ∧ present A B r v (h*m) F

def passes (A : Set ℕ) (B : Table) : Prop := ∀ h : ℕ, 0 < h → check A B h

theorem rounding {u v : ℝ} {j t : ℕ} (hu : 0 ≤ u) (hv : u ≤ v)
    (lo : (j:ℝ) < (v-u)*(t:ℝ)^2) (hi : (v-u)*(t:ℝ)^2 < (j:ℝ)+1) :
    ⌈u * (t:ℝ)^2⌉₊ + j ≤ ⌈v * (t:ℝ)^2⌉₊ ∧
    ⌈v * (t:ℝ)^2⌉₊ ≤ ⌈u * (t:ℝ)^2⌉₊ + j + 1 := by
  have hv0 := hu.trans hv
  have a := Nat.ceil_lt_add_one (show 0 ≤ u*(t:ℝ)^2 by positivity)
  have b := Nat.ceil_lt_add_one (show 0 ≤ v*(t:ℝ)^2 by positivity)
  have c := Nat.le_ceil (u*(t:ℝ)^2)
  have d := Nat.le_ceil (v*(t:ℝ)^2)
  have low : ⌈u*(t:ℝ)^2⌉₊ + j < ⌈v*(t:ℝ)^2⌉₊ + 1 := by
    have z : (⌈u*(t:ℝ)^2⌉₊:ℝ) + j < (⌈v*(t:ℝ)^2⌉₊:ℝ)+1 := by
      linarith only [lo,a,d]
    exact_mod_cast z
  have high : ⌈v*(t:ℝ)^2⌉₊ < ⌈u*(t:ℝ)^2⌉₊ + j + 1 + 1 := by
    have z : (⌈v*(t:ℝ)^2⌉₊:ℝ) < (⌈u*(t:ℝ)^2⌉₊:ℝ)+j+1+1 := by
      linarith only [hi,b,c]
    exact_mod_cast z
  omega

theorem positive {A : Set ℕ} {B : Table} {h j : ℕ} (hj : j < h)
    (hc : check A B h) : window A 2 h (j:ℤ) := by
  obtain ⟨r,m,u,v,E,F,hu,hv,hl,hr,hs,pa,pb⟩ := hc
  have sz : 32*h*((E ∪ F).card+1) ≤ m :=
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Finset.card_union_le E F) 1)).trans hs
  obtain ⟨t,ht,ht',out,lo,hi⟩ := survives hj (E ∪ F) sz hl hr
  rw [Finset.mem_union,not_or] at out
  have p := pa t (by omega) ht' out.1
  have q := pb t (by omega) ht' out.2
  obtain ⟨h₁,h₂⟩ := rounding hu hv lo hi
  refine ⟨_,_,q,p,?_,?_,?_,?_⟩ <;> unfold mark <;> omega

theorem every_window {A : Set ℕ} {B : Table} (hp : passes A B)
    (N : ℕ) (z : ℤ) : window A 2 N z := by
  let h := N + z.natAbs + 2
  have hN : N ≤ h := by unfold h; omega
  have ok := hp h (by omega)
  by_cases hz : 0 ≤ z
  · obtain ⟨a,b,ha,hb,h₁,h₂,hl,hu⟩ := positive (show z.toNat < h by unfold h; omega) ok
    exact ⟨a,b,ha,hb,by omega,by omega,by omega,by omega⟩
  · obtain ⟨a,b,ha,hb,h₁,h₂,hl,hu⟩ := positive (show (-z-1).toNat < h by unfold h; omega) ok
    exact ⟨b,a,hb,ha,by omega,by omega,by omega,by omega⟩

theorem bounded {A : Set ℕ} {B : Table} (hp : passes A B) : HasBoundedGaps (D_A A) :=
  (tails_iff A).mp ⟨2,by decide,every_window hp⟩

end Erdos332.Rays
