import RayOpen

/-! The two possible rounding outcomes, with an exact answer at an integral slope. -/
noncomputable section
namespace Erdos332.Rays
open Set
open scoped Classical
set_option autoImplicit false

theorem two {A : Set ℕ} {B : Table} (hp : passes A B)
    (z : ℤ) : ∃ d ∈ D_A A, z ≤ d ∧ d < z+2 := by
  by_contra hn
  have small : ∀ d ∈ Ico z (z+2), (witnesses A d).Finite := by
    intro d hd
    by_contra hi
    exact hn ⟨d,hi,hd.1,hd.2⟩
  obtain ⟨b,hb⟩ := (((finite_Ico z (z+2)).biUnion small).image Prod.fst).bddAbove
  obtain ⟨a,c,ha,hc,ha',_,hl,hu⟩ := every_window hp (b+1) z
  have bound : a ≤ b := by
    apply hb
    exact ⟨(a,c),mem_biUnion (show (a:ℤ)-c ∈ Ico z (z+2) from ⟨hl,by omega⟩) ⟨ha,hc,rfl⟩,rfl⟩
  omega

/-- At each scale, at least one of the two slopes must be a nonnegative integer.
It need not be the same column at different scales. -/
def anchored (A : Set ℕ) (B : Table) : Prop :=
  ∀ h : ℕ, 0 < h → ∃ (r m : ℕ) (u v : ℝ) (E F : Finset ℕ),
      0 ≤ u ∧ u ≤ v ∧ 1 ≤ (v-u)*(m:ℝ)^2 ∧ (v-u)*(m:ℝ)^2 ≤ 4 ∧
      32*h*(E.card+F.card+1) ≤ m ∧
      present A B r u (h*m) E ∧ present A B r v (h*m) F ∧
      ((∃ a : ℕ, u = a) ∨ ∃ a : ℕ, v = a)

theorem anchored.passes {A : Set ℕ} {B : Table} (hp : anchored A B) : Rays.passes A B := by
  intro h hh
  obtain ⟨r,m,u,v,E,F,hu,hv,hl,hr,hs,pa,pb,_⟩ := hp h hh
  exact ⟨r,m,u,v,E,F,hu,hv,hl,hr,hs,pa,pb⟩

theorem lower_anchor {u v : ℝ} {j t : ℕ} (hu : 0 ≤ u) (hv : u ≤ v)
    (lo : (j:ℝ) < (v-u)*(t:ℝ)^2) (hi : (v-u)*(t:ℝ)^2 < (j:ℝ)+1)
    (h : ∃ a : ℕ, u = a) :
    ⌈v*(t:ℝ)^2⌉₊ = ⌈u*(t:ℝ)^2⌉₊ + j + 1 := by
  obtain ⟨a,rfl⟩ := h
  have hc : (⌈(a:ℝ)*(t:ℝ)^2⌉₊:ℝ) = (a:ℝ)*(t:ℝ)^2 := by
    rw [← Nat.cast_pow, ← Nat.cast_mul, Nat.ceil_natCast]
  have lt : ⌈(a:ℝ)*(t:ℝ)^2⌉₊ + j < ⌈v*(t:ℝ)^2⌉₊ := by
    have e : (⌈(a:ℝ)*(t:ℝ)^2⌉₊:ℝ) + j < (⌈v*(t:ℝ)^2⌉₊:ℝ) := by
      linarith only [hc,lo,Nat.le_ceil (v*(t:ℝ)^2)]
    exact_mod_cast e
  have := (rounding hu hv lo hi).2
  omega

theorem upper_anchor {u v : ℝ} {j t : ℕ} (hu : 0 ≤ u) (hv : u ≤ v)
    (lo : (j:ℝ) < (v-u)*(t:ℝ)^2) (hi : (v-u)*(t:ℝ)^2 < (j:ℝ)+1)
    (h : ∃ a : ℕ, v = a) :
    ⌈v*(t:ℝ)^2⌉₊ = ⌈u*(t:ℝ)^2⌉₊ + j := by
  obtain ⟨a,rfl⟩ := h
  have hc : (⌈(a:ℝ)*(t:ℝ)^2⌉₊:ℝ) = (a:ℝ)*(t:ℝ)^2 := by
    rw [← Nat.cast_pow, ← Nat.cast_mul, Nat.ceil_natCast]
  have lt : ⌈(a:ℝ)*(t:ℝ)^2⌉₊ < ⌈u*(t:ℝ)^2⌉₊ + j + 1 := by
    have e : (⌈(a:ℝ)*(t:ℝ)^2⌉₊:ℝ) < (⌈u*(t:ℝ)^2⌉₊:ℝ) + j + 1 := by
      linarith only [hc,hi,Nat.le_ceil (u*(t:ℝ)^2)]
    exact_mod_cast e
  have := (rounding hu hv lo hi).1
  omega

theorem anchored.pair {A : Set ℕ} {B : Table} (hp : anchored A B) (d N : ℕ) (hd : 0 < d) :
    ∃ a b : ℕ, a ∈ A ∧ b ∈ A ∧ N ≤ a ∧ N ≤ b ∧ a = b+d := by
  let h := N+d+1
  have hn : N ≤ h ∧ d < h := by unfold h; omega
  obtain ⟨r,m,u,v,E,F,hu,hv,hl,hr,hs,pa,pb,alt⟩ := hp h (by omega)
  have sz : 32*h*((E ∪ F).card+1) ≤ m :=
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Finset.card_union_le E F) 1)).trans hs
  have prep : ∀ j : ℕ, j < h → ∃ t : ℕ, N ≤ t ∧ mark B r u t ∈ A ∧ mark B r v t ∈ A ∧
      (j:ℝ) < (v-u)*(t:ℝ)^2 ∧ (v-u)*(t:ℝ)^2 < (j:ℝ)+1 := by
    intro j hj
    obtain ⟨t,ht,ht',out,lo,hi⟩ := survives hj (E ∪ F) sz hl hr
    rw [Finset.mem_union,not_or] at out
    exact ⟨t,by omega,pa t (by omega) ht' out.1,pb t (by omega) ht' out.2,lo,hi⟩
  rcases alt with a|a
  · obtain ⟨t,ht,p,q,lo,hi⟩ := prep (d-1) (by omega)
    have := lower_anchor hu hv lo hi a
    refine ⟨_,_,q,p,?_,?_,?_⟩ <;> unfold mark <;> omega
  · obtain ⟨t,ht,p,q,lo,hi⟩ := prep d (by omega)
    have := upper_anchor hu hv lo hi a
    refine ⟨_,_,q,p,?_,?_,?_⟩ <;> unfold mark <;> omega

theorem all {A : Set ℕ} {B : Table} (hp : anchored A B) : D_A A = univ := by
  apply eq_univ_of_forall
  intro z
  apply (mem_iff A z).mpr
  intro N
  by_cases hz : z = 0
  · obtain ⟨a,b,ha,_,hn,_,_⟩ := hp.pair 1 N (by decide)
    exact ⟨a,a,ha,ha,hn,hn,by omega⟩
  obtain ⟨a,b,ha,hb,hn,hN,e⟩ := hp.pair z.natAbs N (by omega)
  rcases lt_or_ge z 0 with h|h
  · exact ⟨b,a,hb,ha,hN,hn,by omega⟩
  · exact ⟨a,b,ha,hb,hn,hN,by omega⟩

end Erdos332.Rays
