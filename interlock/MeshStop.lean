import MeshReach

/-! If growth stops, overlapping a new translate with any earlier
one forbids a whole range of backwards steps. -/
namespace Erdos332.Interlock
set_option autoImplicit false
open Set
variable {A : Set ℕ} {C N r L x y t : ℕ}

def Stopped (A : Set ℕ) (C N r : ℕ) : Prop :=
  ∀ s : ℕ, Step A C N r s → s ≤ r

theorem stuck (h : ¬ Test A) (C : ℕ) (hc : 0 < C) :
    ∃ N r, Stopped A C N r := by
  have no : ¬ Grow A C := fun g => h ⟨C,hc,g⟩
  unfold Grow at no
  obtain ⟨N,hn⟩ := not_forall.mp no
  let T := {s | Reach A C N s}
  have sub : T ⊆ Iic N := by
    intro s hs
    exact le_of_not_gt (fun k => hn ⟨s,k.le,hs⟩)
  obtain ⟨_,r,_,top⟩ := ends ((finite_Iic _).subset sub) ⟨0,.start⟩
  exact ⟨N,r,fun s w => top.2 (Reach.push top.1 w)⟩

theorem small_mesh (a b c : ℕ) (lt : b < c) (size : c ≤ b+C) :
    Mesh {a} {b,c} C := by
  intro i j k l x y has
  obtain ⟨hi,hj,_⟩ := x
  obtain ⟨hk,hl,kl⟩ := y
  have out : Out {b,c} k l := by
    apply has.resolve_left
    rintro ⟨t,ht,side⟩
    simp only [mem_singleton_iff] at hi hj ht
    omega
  obtain ⟨t,ht,side⟩ := out
  refine Or.inr ⟨t,ht,?_⟩
  simp only [mem_insert_iff,mem_singleton_iff] at hk hl ht
  omega

theorem Stopped.forbid (h : Stopped A C N r) (hx : x ∈ A) (hy : y ∈ A)
    (xn : N ≤ x) (eq : x+t = y+r) (ht : t ≤ L) :
    ∀ a ∈ A, N ≤ a → a < y → y ≤ a+L ∨ a+C < y := by
  intro a ha an lt
  by_contra! w
  have m := small_mesh x a y lt w.2
  have e : Step A C N r (r+1) := by
    have single : {x} ⊆ A := singleton_subset_iff.mpr hx
    have two : {a,y} ⊆ A := insert_subset ha (singleton_subset_iff.mpr hy)
    refine ⟨_,_,finite_singleton _,(finite_singleton y).insert a,single,two,?_,?_,m,
      ⟨x,rfl,y,by simp,by omega⟩,⟨x,rfl,a,by simp,by omega⟩⟩
    · simpa only [Set.forall_mem_singleton]
    · simp only [Set.forall_mem_insert,Set.forall_mem_singleton]
      omega
  have := h _ e
  omega

end Erdos332.Interlock
