import MeshRun

/-! The finite theorem needs no maximal-gap order or recursive split. -/
namespace Erdos332.Interlock
set_option autoImplicit false
open Set
variable {X Y : Set ℕ} {a b c d C p q : ℕ} {z : ℤ}

theorem proper (h : Miss X Y z C) (fx : X.Finite) (best : Best X Y z C a b)
    (hp : p ∈ X) (hq : q ∈ X) (e : Bracket Y z C p q) : Out X a b := by
  obtain ⟨y,hy,l,r⟩ := e
  let L := {x ∈ X | (x : ℤ) < y+z}
  have sub : L ⊆ X := fun _ h => h.1
  obtain ⟨u,v,mu,mv⟩ := ends (fx.subset sub) ⟨p,hp,l⟩
  obtain ⟨hu,lu⟩ := mu.1
  obtain ⟨hv,lv⟩ := mv.1
  have uv := mu.2 mv.1
  have run : Run X Y z C u v := by
    refine ⟨⟨hu,hv,uv⟩,?_,?_⟩
    · intro x hx low
      exact False.elim (low.not_ge (mu.2 ⟨hx,by omega⟩))
    · intro x hx high
      have n : ¬ (x : ℤ) < y+z := fun xt => high.not_ge (mv.2 ⟨hx,xt⟩)
      have := h x hx y hy
      exact ⟨y,hy,lv,by omega⟩
  have := best.2 u v run
  by_cases k : u < a
  · exact ⟨u,hu,Or.inl k⟩
  exact ⟨q,hq,Or.inr (by omega)⟩

/-- All half-open integer windows meeting the difference of the two
hulls are hit. The hypothesis only sees the internal jumps of each list. -/
theorem Mesh.finite_hit (h : Mesh X Y C) (fx : X.Finite) (fy : Y.Finite)
    {r s : ℕ} (hp : p ∈ X) (hq : q ∈ X) (hr : r ∈ Y) (hs : s ∈ Y)
    (left : (p : ℤ) < r+z+C) (right : (s : ℤ)+z ≤ q) :
    ∃ x ∈ X, ∃ y ∈ Y, z ≤ (x : ℤ)-y ∧ (x : ℤ)-y < z+C := by
  by_contra denial
  have miss : Miss X Y z C := by
    intro x hx y hy
    have : ¬ (z ≤ (x : ℤ)-y ∧ (x : ℤ)-y < z+C) := fun hit => denial ⟨x,hx,y,hy,hit⟩
    omega
  obtain ⟨a,b,bx⟩ := best_exists fx ⟨p,hp⟩ Y z C
  obtain ⟨c,d,by'⟩ := best_exists fy ⟨r,hr⟩ X (1-z-C) C
  have out : Out X a b ∨ Out Y c d := by
    have := miss p hp r hr
    have := miss q hq s hs
    rcases miss p hp s hs with l | r'
    · exact Or.inl (proper miss fx bx hp hq ⟨s,hs,l,by omega⟩)
    · exact Or.inr (proper miss.rev fy by' hs hr ⟨p,hp,by omega,by omega⟩)
  rcases h a b c d bx.1.1 by'.1.1 out with k | k
  · exact no_next miss fy bx.1 by' k
  · have eq : 1-(1-z-(C:ℤ))-C = z := by omega
    exact no_next miss.rev fx by'.1 (by rwa [eq]) k

end Erdos332.Interlock
