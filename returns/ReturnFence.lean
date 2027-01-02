import ReturnChannel

/-! A cut far from zero can be crossed only by the two different
channels. Large external jumps trap the two lists in their own parts. -/
namespace Erdos332.Returns
open Interlock Set Filter
set_option autoImplicit false

def UniqueAt (S : Set ℕ) (N L : ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, N ≤ a → N ≤ b → a ≤ b+L → b ≤ a+L → a=b

def Fence (A : Set ℕ) (N a b R : ℕ) : Prop :=
  ∀ x ∈ A, N ≤ x → a ≤ x+R → x ≤ b+R → a ≤ x ∧ x ≤ b

variable {S T X Y A : Set ℕ} {a b c d h C N L r p t : ℕ}

theorem Far.at_scale (s : Far S) (L : ℕ) : ∀ᶠ N in atTop, UniqueAt S N L := by
  obtain ⟨k,g⟩ := s L
  filter_upwards [eventually_ge_atTop k] with n l
  intro i hi j hj ni nj ij ji
  rcases lt_trichotomy i j with u|u|u
  · have := g i hi j hj (by omega) u
    omega
  · exact u
  · have := g j hj i hi (by omega) u
    omega

theorem trapped (m : Mesh X Y C) (fx : X.Finite) (fy : Y.Finite)
    (sx : X ⊆ A) (sy : Y ⊆ A) (tx : ∀ x ∈ X, N ≤ x) (ty : ∀ y ∈ Y, N ≤ y)
    (u : Meet X a b) (v : Meet Y c d)
    (lf : Fence A N a b (d-c+C)) (rt : Fence A N c d (b-a+C)) :
    (∀ x ∈ X, a ≤ x ∧ x ≤ b) ∧ (∀ y ∈ Y, c ≤ y ∧ y ≤ d) := by
  have ab : a ≤ b := by obtain ⟨_,_,u,v⟩ := u; exact u.trans v
  have cd : c ≤ d := by obtain ⟨_,_,u,v⟩ := v; exact u.trans v
  have no : ¬(Out X a b ∨ Out Y c d) := by
    intro w
    rcases m.room fx fy a b c d u v w with ⟨x,hx,z⟩ | ⟨x,hx,z⟩
    · have := lf x (sx hx) (tx x hx) (by omega) (by omega)
      omega
    · have := rt x (sy hx) (ty x hx) (by omega) (by omega)
      omega
  constructor
  · intro x hx
    by_contra! h'
    exact no (Or.inl ⟨x,hx,by omega⟩)
  · intro x hx
    by_contra! h'
    exact no (Or.inr ⟨x,hx,by omega⟩)

theorem fences (s : UniqueAt S N L) (u : UniqueAt T N L)
    (hp : p ∈ S) (ht : t ∈ T) (pn : N ≤ p) (tn : N ≤ t)
    (far : p+2*h+C < t ∨ t+2*h+C < p)
    (near : p+2*h+C ≤ t+L ∧ t+2*h+C ≤ p+L) :
    Fence (Overlay S T h) (N+h) p (p+h) (t-t+C) ∧
    Fence (Overlay S T h) (N+h) t t (p+h-p+C) := by
  constructor
  · rintro x (⟨a,ma,e⟩|mt) nx l g
    · have := s p hp a ma pn (by omega) (by omega) (by omega)
      omega
    · have := u t ht x mt tn (by omega) (by omega) (by omega)
      omega
  · rintro x (⟨a,ma,e⟩|mt) nx l g
    · have := s p hp a ma pn (by omega) (by omega) (by omega)
      omega
    · have := u t ht x mt tn (by omega) (by omega) (by omega)
      omega

end Erdos332.Returns
