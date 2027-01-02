import MeshRows

/-! Any schedule of independently shaped row pairs with affordable
openings. Occurrences need not translate a fixed pair of sets. -/
namespace Erdos332.Interlock
set_option autoImplicit false
open Set

def Visit (bgt : ℕ) (A : Set ℕ) (N i g : ℕ) : Prop :=
  ∃ (X Y : Set ℕ) (a b c d : ℕ), Row bgt i X a b ∧ Row bgt (i+1) Y c d ∧
    X ⊆ A ∧ Y ⊆ A ∧ N ≤ c ∧ a = d+g

def Series (bgt : ℕ) (A : Set ℕ) (i g : ℕ → ℕ) : Prop :=
  g 0 = 0 ∧ (∀ k, g k < g (k+1)) ∧
  (∀ k, g (k+1) ≤ g k + baseline bgt (i k) + baseline bgt (i k+1)) ∧
  (∀ N k, Visit bgt A N (i k) (g k))

variable {A : Set ℕ} {bgt N j r s : ℕ} {i g : ℕ → ℕ}

theorem Visit.step (h : Visit bgt A N j r) (next : s ≤ r + baseline bgt j + baseline bgt (j+1)) :
    Step A (bgt+2) N r s := by
  obtain ⟨X,Y,a,b,c,d,x,y,sx,sy,cn,eq⟩ := h
  obtain ⟨fx,⟨⟨ha,hb,_⟩,ix⟩,lo,_⟩ := x.spec
  obtain ⟨fy,⟨⟨hc,hd,_⟩,iy⟩,lo',_⟩ := y.spec
  refine ⟨X,Y,fx,fy,sx,sy,?_,?_,(paired x y).mesh,⟨a,ha,d,hd,eq.le⟩,
    ⟨b,hb,c,hc,by omega⟩⟩
  · intro p hp
    have := ix p hp
    omega
  · intro p hp
    have := iy p hp
    omega

theorem Series.grow (h : Series bgt A i g) : Grow A (bgt+2) := by
  obtain ⟨start,inc,budget,visits⟩ := h
  intro n
  refine ⟨g n,?_,?_⟩
  · induction n with
    | zero => omega
    | succ k ih =>
      have := inc k
      omega
  · suffices ∀ k, Reach A (bgt+2) n (g k) from this n
    intro k
    induction k with
    | zero =>
      rw [start]
      exact .start
    | succ k ih => exact .push ih ((visits n k).step (budget k))

theorem Series.width (h : Series bgt A i g) : Width A (bgt+2) :=
  h.grow.width (by omega)

end Erdos332.Interlock
