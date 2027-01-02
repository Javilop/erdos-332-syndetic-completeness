import MeshExample

/-! The property is not determined by the recurrent differences.
The obstruction below is a geometric necessary condition on triples. -/
namespace Erdos332.Interlock
set_option autoImplicit false
open Set

variable {X Y A : Set ℕ} {a b c d u v C N : ℕ}

theorem tighten (fx : X.Finite) (h : Meet X a b) :
    ∃ l r, Part X l r ∧ a ≤ l ∧ r ≤ b ∧
      (∀ x ∈ X, a ≤ x → x ≤ b → l ≤ x ∧ x ≤ r) := by
  let T := {x ∈ X | a ≤ x ∧ x ≤ b}
  have sub : T ⊆ X := fun _ h => h.1
  obtain ⟨x,hx,lo,hi⟩ := h
  obtain ⟨l,r,ml,mr⟩ := ends (fx.subset sub) ⟨x,hx,lo,hi⟩
  exact ⟨l,r,⟨ml.1.1,mr.1.1,ml.2 mr.1⟩,ml.1.2.1,mr.1.2.2,fun y hy s t =>
    ⟨ml.2 ⟨hy,s,t⟩,mr.2 ⟨hy,s,t⟩⟩⟩

theorem Mesh.room (h : Mesh X Y C) (fx : X.Finite) (fy : Y.Finite) : Room X Y C := by
  intro i j k l x y has
  obtain ⟨a,b,px,la,rb,box⟩ := tighten fx x
  obtain ⟨c,d,py,lc,rd,boy⟩ := tighten fy y
  have small : Out X a b ∨ Out Y c d := by
    rcases has with ⟨t,ht,g⟩ | ⟨t,ht,g⟩
    · exact Or.inl ⟨t,ht,by omega⟩
    · exact Or.inr ⟨t,ht,by omega⟩
  rcases h a b c d px py small with ⟨t,ht,g⟩ | ⟨t,ht,g⟩
  · have far : t < i ∨ j < t := by
      by_contra! h
      have := box t ht h.1 h.2
      omega
    have := px.2.2
    exact Or.inl ⟨t,ht,by omega⟩
  · have far : t < k ∨ l < t := by
      by_contra! h
      have := boy t ht h.1 h.2
      omega
    have := py.2.2
    exact Or.inr ⟨t,ht,by omega⟩

/-- Two marks close together have no other marks in the two outer strips.
Sets of increasingly isolated pairs have this property in suitable tails. -/
def Isolated (A : Set ℕ) (C N : ℕ) : Prop :=
  ∀ p ∈ A, ∀ q ∈ A, N ≤ p → p < q → q ≤ p+C → ∀ t ∈ A, N ≤ t →
    (t < p → t+2*C < p) ∧ (q < t → q+2*C < t)

theorem Isolated.stuck (h : Isolated A C N) (e : Step A C N u v)
    (hu : u ≤ C) : v ≤ C := by
  by_contra! hv
  obtain ⟨X,Y,fx,fy,sx,sy,l,r,m,⟨i,hi,j,hj,low⟩,⟨k,hk,w,hw,high⟩⟩ := e
  obtain ⟨q,hq,p,hp,lo,top⟩ := m.finite_hit (z:=1) fx fy hi hk hj hw
    (by omega) (by omega)
  have no := h p (sy hp) q (sx hq) (r p hp) (by omega) (by omega)
  have out : Out X p q ∨ Out Y p q := by
    by_cases a : q < k
    · exact Or.inl ⟨k,hk,Or.inr a⟩
    exact Or.inr ⟨w,hw,Or.inl (by omega)⟩
  rcases m.room fx fy p q p q ⟨q,hq,by omega,le_rfl⟩ ⟨p,hp,le_rfl,by omega⟩ out
    with ⟨t,ht,g⟩ | ⟨t,ht,g⟩
  · have := no t (sx ht) (l t ht)
    omega
  · have := no t (sy ht) (r t ht)
    omega

theorem Isolated.block (h : Isolated A C N) : ¬ Grow A C := by
  intro g
  obtain ⟨s,hs,r⟩ := g (N+C+1)
  have k := r.restrict (Subset.refl _) (by omega : N ≤ N+C+1)
  have bound : ∀ t, Reach A C N t → t ≤ C := by
    intro t ht
    induction ht with
    | start => omega
    | push _ e ih => exact h.stuck e ih
  have := bound s k
  omega

theorem isolated_failure (h : ∀ C, ∃ N, Isolated A C N) : ¬ Test A := by
  rintro ⟨C,_,g⟩
  obtain ⟨N,k⟩ := h C
  exact k.block g

end Erdos332.Interlock
