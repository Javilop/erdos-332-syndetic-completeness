import Interlock

/-! In a failed window, the shortest monochromatic runs yield two
parts whose exterior jumps are both too large. -/
namespace Erdos332.Interlock
set_option autoImplicit false
open Set
variable {X Y : Set ℕ} {a b c d C p q : ℕ} {z : ℤ}

theorem between (h : Miss X Y z C) (fy : Y.Finite) (hp : p ∈ X) (hq : q ∈ X)
    (e : Bracket Y z C p q) :
    ∃ u v, Run Y X (1-z-C) C u v ∧ p+(v-u)+C < q := by
  let S := {y ∈ Y | (p : ℤ) < y+z ∧ (y : ℤ)+z+C ≤ q}
  have sub : S ⊆ Y := fun _ h => h.1
  have ne : S.Nonempty := by
    obtain ⟨y,hy,l,r⟩ := e
    exact ⟨y,hy,l,r⟩
  obtain ⟨u,v,mu,mv⟩ := ends (fy.subset sub) ne
  obtain ⟨hu,lu,ru⟩ := mu.1
  obtain ⟨hv,lv,rv⟩ := mv.1
  have uv := mu.2 mv.1
  refine ⟨u,v,⟨⟨hu,hv,uv⟩,?_,?_⟩,by omega⟩
  · intro y hy low
    have no : y ∉ S := fun hs => low.not_ge (mu.2 hs)
    have sep := h p hp y hy
    have : ¬ ((p : ℤ) < y+z ∧ (y : ℤ)+z+C ≤ q) := fun hh => no ⟨hy,hh⟩
    exact ⟨p,hp,by omega,by omega⟩
  · intro y hy high
    have no : y ∉ S := fun hs => high.not_ge (mv.2 hs)
    have sep := h q hq y hy
    have : ¬ ((p : ℤ) < y+z ∧ (y : ℤ)+z+C ≤ q) := fun hh => no ⟨hy,hh⟩
    exact ⟨q,hq,by omega,by omega⟩

theorem no_next (h : Miss X Y z C) (fy : Y.Finite) (hx : Run X Y z C a b)
    (hy : Best Y X (1-z-C) C c d) : ¬ NextTo X a b (d-c+C) := by
  rintro ⟨x,hx',w⟩
  rcases w with ⟨l,r⟩ | ⟨l,r⟩
  · obtain ⟨u,v,k,s⟩ := between h fy hx' hx.1.1 (hx.2.1 x hx' l)
    have := hy.2 u v k
    omega
  · obtain ⟨u,v,k,s⟩ := between h fy hx.1.2.1 hx' (hx.2.2 x hx' l)
    have := hy.2 u v k
    omega

end Erdos332.Interlock
