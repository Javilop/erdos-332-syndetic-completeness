import Criterion

/-! A two-list condition on points, using only the two exterior jumps
of contiguous parts and the span of the part in the other list. -/
namespace Erdos332.Interlock
set_option autoImplicit false
open Set

def Part (X : Set ℕ) (u v : ℕ) : Prop := u ∈ X ∧ v ∈ X ∧ u ≤ v

def Out (X : Set ℕ) (u v : ℕ) : Prop := ∃ x ∈ X, x < u ∨ v < x

def NextTo (X : Set ℕ) (u v R : ℕ) : Prop :=
  ∃ x ∈ X, (x < u ∧ u ≤ x+R) ∨ (v < x ∧ x ≤ v+R)

def Mesh (X Y : Set ℕ) (C : ℕ) : Prop :=
  ∀ a b c d, Part X a b → Part Y c d →
    Out X a b ∨ Out Y c d →
    NextTo X a b (d-c+C) ∨ NextTo Y c d (b-a+C)

def Anchored (A : Set ℕ) (C : ℕ) : Prop :=
  ∀ n : ℕ, ∃ X Y : Set ℕ, X.Finite ∧ Y.Finite ∧ X ⊆ A ∧ Y ⊆ A ∧
    (∀ x ∈ X, n ≤ x) ∧ (∀ y ∈ Y, n ≤ y) ∧ (∃ o ∈ X, o ∈ Y) ∧
    (∃ x ∈ X, ∃ y ∈ Y, y+n ≤ x) ∧ Mesh X Y C

def Miss (X Y : Set ℕ) (z : ℤ) (C : ℕ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, (x : ℤ) < y+z ∨ (y : ℤ)+z+C ≤ x

def Bracket (Y : Set ℕ) (z : ℤ) (C p q : ℕ) : Prop :=
  ∃ y ∈ Y, (p : ℤ) < y+z ∧ (y : ℤ)+z+C ≤ q

def Run (X Y : Set ℕ) (z : ℤ) (C a b : ℕ) : Prop :=
  Part X a b ∧ (∀ x ∈ X, x < a → Bracket Y z C x a) ∧
    (∀ x ∈ X, b < x → Bracket Y z C b x)

def Best (X Y : Set ℕ) (z : ℤ) (C a b : ℕ) : Prop :=
  Run X Y z C a b ∧ ∀ u v, Run X Y z C u v → b-a ≤ v-u

variable {X Y : Set ℕ} {a b C p q : ℕ} {z : ℤ}

theorem Mesh.symm (h : Mesh X Y C) : Mesh Y X C :=
  fun a b c d i j ho => (h c d a b j i ho.symm).symm

theorem Miss.rev (h : Miss X Y z C) : Miss Y X (1-z-C) C := by
  intro y hy x hx
  have := h x hx y hy
  omega

theorem ends (fx : X.Finite) (ne : X.Nonempty) :
    ∃ a b, IsLeast X a ∧ IsGreatest X b := by
  classical
  have hn : fx.toFinset.Nonempty := by
    obtain ⟨x,hx⟩ := ne
    exact ⟨x,fx.mem_toFinset.mpr hx⟩
  refine ⟨_,_,⟨fx.mem_toFinset.mp (Finset.min'_mem _ hn),?_⟩,
    ⟨fx.mem_toFinset.mp (Finset.max'_mem _ hn),?_⟩⟩
  · exact fun x hx => Finset.min'_le _ _ (fx.mem_toFinset.mpr hx)
  · exact fun x hx => Finset.le_max' _ _ (fx.mem_toFinset.mpr hx)

theorem best_exists (fx : X.Finite) (ne : X.Nonempty) (Y : Set ℕ) (z : ℤ) (C : ℕ) :
    ∃ a b, Best X Y z C a b := by
  classical
  have ex : ∃ n : ℕ, ∃ a b, Run X Y z C a b ∧ b-a=n := by
    obtain ⟨a,b,ma,mb⟩ := ends fx ne
    refine ⟨b-a,a,b,⟨⟨ma.1,mb.1,ma.2 mb.1⟩,?_,?_⟩,rfl⟩
    · exact fun x hx lt => False.elim (lt.not_ge (ma.2 hx))
    · exact fun x hx lt => False.elim (lt.not_ge (mb.2 hx))
  obtain ⟨a,b,run,eq⟩ := Nat.find_spec ex
  exact ⟨a,b,run,fun u v hr => eq.le.trans (Nat.find_min' ex ⟨u,v,hr,rfl⟩)⟩

end Erdos332.Interlock
