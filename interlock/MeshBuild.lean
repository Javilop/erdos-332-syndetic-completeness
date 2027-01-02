import MeshReach

/-! A recursive way to build interlocking lists, allowing every node
its own choice of sizes and internal positions. -/
namespace Erdos332.Interlock
set_option autoImplicit false
open Set

def Bounds (X : Set ℕ) (u v : ℕ) : Prop :=
  Part X u v ∧ ∀ x ∈ X, u ≤ x ∧ x ≤ v

def Meet (X : Set ℕ) (u v : ℕ) : Prop := ∃ x ∈ X, u ≤ x ∧ x ≤ v

def Room (X Y : Set ℕ) (C : ℕ) : Prop :=
  ∀ a b c d, Meet X a b → Meet Y c d →
    Out X a b ∨ Out Y c d →
    NextTo X a b (d-c+C) ∨ NextTo Y c d (b-a+C)

variable {X Y Z : Set ℕ} {a b c d u v C : ℕ}

theorem Part.meet (h : Part X a b) : Meet X a b := ⟨a,h.1,le_rfl,h.2.2⟩

theorem Room.mesh (h : Room X Y C) : Mesh X Y C :=
  fun i j k l x y => h i j k l x.meet y.meet

theorem Room.symm (h : Room X Y C) : Room Y X C :=
  fun i j k l x y w => (h k l i j y x w.symm).symm

theorem Room.single (a b C : ℕ) : Room {a} {b} C := by
  rintro l r s t ⟨x,hx,_,_⟩ ⟨y,hy,_,_⟩ (⟨z,hz,_⟩ | ⟨z,hz,_⟩) <;>
    simp only [mem_singleton_iff] at hx hy hz <;> omega

theorem Room.join (h : Room X Z C) (k : Room Y Z C)
    (hx : Bounds X a b) (hy : Bounds Y c d) (hz : Bounds Z u v)
    (ord : b < c) (gap : c ≤ b + (v-u) + C) : Room (X ∪ Y) Z C := by
  intro l r i j hit m out
  by_contra denial
  have inside {W : Set ℕ} (ok : Room W Z C) (sub : W ⊆ X ∪ Y) (has : Meet W l r) :
      (∀ z ∈ W, l ≤ z ∧ z ≤ r) ∧ (∀ z ∈ Z, i ≤ z ∧ z ≤ j) := by
    have no : ¬ (Out W l r ∨ Out Z i j) := by
      intro o
      rcases ok l r i j has m o with ⟨t,ht,span⟩ | yes
      · exact denial (Or.inl ⟨t,sub ht,span⟩)
      · exact denial (Or.inr yes)
    constructor
    · intro z hz'
      by_contra bad
      exact no (Or.inl ⟨z,hz',by omega⟩)
    · intro z hz'
      by_contra bad
      exact no (Or.inr ⟨z,hz',by omega⟩)
  have both (ex : Meet X l r) (ey : Meet Y l r) : False := by
    obtain ⟨x,z⟩ := inside h subset_union_left ex
    obtain ⟨y,_⟩ := inside k subset_union_right ey
    rcases out with ⟨t,ht,edge⟩ | ⟨t,ht,edge⟩
    · rcases ht with e | e
      · have := x t e
        omega
      · have := y t e
        omega
    · have := z t ht
      omega
  obtain ⟨t,ht,lo,hi⟩ := hit
  rcases ht with ht | ht
  · have ex : Meet X l r := ⟨t,ht,lo,hi⟩
    obtain ⟨x,z⟩ := inside h subset_union_left ex
    have := x b hx.1.2.1
    have := z u hz.1.1
    have := z v hz.1.2.1
    by_cases w : r < c
    · exact denial (Or.inl ⟨c,Or.inr hy.1.1,Or.inr ⟨w,by omega⟩⟩)
    exact both ex ⟨c,hy.1.1,by omega,by omega⟩
  · have ey : Meet Y l r := ⟨t,ht,lo,hi⟩
    obtain ⟨y,z⟩ := inside k subset_union_right ey
    have := y c hy.1.1
    have := z u hz.1.1
    have := z v hz.1.2.1
    by_cases w : b < l
    · exact denial (Or.inl ⟨b,Or.inl hx.1.2.1,Or.inl ⟨w,by omega⟩⟩)
    exact both ⟨b,hx.1.2.1,by omega,by omega⟩ ey

theorem Bounds.single (u : ℕ) : Bounds {u} u u := by simp [Bounds, Part]

theorem Bounds.join (h : Bounds X a b) (k : Bounds Y c d) (ord : b < c) :
    Bounds (X ∪ Y) a d := by
  have := h.1.2.2
  have := k.1.2.2
  refine ⟨⟨Or.inl h.1.1,Or.inr k.1.2.1,by omega⟩,?_⟩
  rintro x (e | e)
  · have := h.2 x e
    omega
  · have := k.2 x e
    omega

end Erdos332.Interlock
