import MeshFinite

/-! No common point or overlap between the two lists is needed.
A previous extent pays for the opening between a new pair of lists. -/
namespace Erdos332.Interlock
set_option autoImplicit false
open Set

def Width (A : Set ℕ) (C : ℕ) : Prop :=
  ∀ z : ℤ, ∃ d ∈ D_A A, z ≤ d ∧ d < z+C

def Step (A : Set ℕ) (C N r s : ℕ) : Prop :=
  ∃ X Y : Set ℕ, X.Finite ∧ Y.Finite ∧ X ⊆ A ∧ Y ⊆ A ∧
    (∀ x ∈ X, N ≤ x) ∧ (∀ y ∈ Y, N ≤ y) ∧ Mesh X Y C ∧
    (∃ x ∈ X, ∃ y ∈ Y, x ≤ y+r) ∧ (∃ x ∈ X, ∃ y ∈ Y, y+s ≤ x)

inductive Reach (A : Set ℕ) (C N : ℕ) : ℕ → Prop
  | start : Reach A C N 0
  | push {r s : ℕ} : Reach A C N r → Step A C N r s → Reach A C N s

def Grow (A : Set ℕ) (C : ℕ) : Prop :=
  ∀ n : ℕ, ∃ s ≥ n, Reach A C n s

def Test (A : Set ℕ) : Prop := ∃ C : ℕ, 0 < C ∧ Grow A C

variable {A B : Set ℕ} {C N r s : ℕ}

theorem Step.restrict (h : Step A C N r s) (sub : A ⊆ B)
    {M u v : ℕ} (hm : M ≤ N) (hu : r ≤ u) (hv : v ≤ s) : Step B C M u v := by
  obtain ⟨X,Y,fx,fy,sx,sy,l,k,hg,⟨p,hp,q,hq,lo⟩,⟨x,hx,y,hy,hi⟩⟩ := h
  exact ⟨X,Y,fx,fy,sx.trans sub,sy.trans sub,fun a ha => hm.trans (l a ha),
    fun b hb => hm.trans (k b hb),hg,⟨p,hp,q,hq,by omega⟩,⟨x,hx,y,hy,by omega⟩⟩

theorem Reach.restrict (h : Reach A C N r) (sub : A ⊆ B)
    {M : ℕ} (hm : M ≤ N) : Reach B C M r := by
  induction h with
  | start => exact .start
  | push _ k ih => exact .push ih (k.restrict sub hm le_rfl le_rfl)

theorem Grow.mono (h : Grow A C) (sub : A ⊆ B) : Grow B C := by
  intro n
  obtain ⟨s,hs,r⟩ := h n
  exact ⟨s,hs,r.restrict sub le_rfl⟩

theorem Anchored.grow (h : Anchored A C) : Grow A C := by
  intro n
  obtain ⟨X,Y,fx,fy,s,t,l,u,⟨o,ox,oy⟩,high,mesh⟩ := h n
  exact ⟨n,le_rfl,.push .start ⟨X,Y,fx,fy,s,t,l,u,mesh,⟨o,ox,o,oy,le_rfl⟩,high⟩⟩

theorem Reach.hit (h : Reach A C N s) (hc : 0 < C) {z : ℕ}
    (hz : 0 < z) (le : z ≤ s) : Erdos332.window A C N z := by
  induction h with
  | start => omega
  | @push r s _ k ih =>
    by_cases hr : z ≤ r
    · exact ih hr
    obtain ⟨X,Y,fx,fy,sx,sy,l,t,mesh,⟨p,hp,q,hq,lo⟩,⟨u,hu,v,hv,hi⟩⟩ := k
    obtain ⟨x,hx,y,hy,w⟩ := mesh.finite_hit (z:=z) fx fy hp hu hq hv
      (by omega) (by omega)
    exact ⟨x,y,sx hx,sy hy,l x hx,t y hy,w⟩

theorem Grow.positive (h : Grow A C) (hc : 0 < C) (N z : ℕ) (hz : 0 < z) :
    Erdos332.window A C N z := by
  obtain ⟨s,hs,r⟩ := h (N+z)
  exact (r.restrict (Subset.refl _) (by omega : N ≤ N+z)).hit hc hz (by omega)

theorem Grow.window (h : Grow A C) (hc : 0 < C) (N : ℕ) (z : ℤ) :
    Erdos332.window A C N z := by
  by_cases hz : 0 < z
  · have := h.positive hc N z.toNat (by omega)
    rwa [Int.toNat_of_nonneg hz.le] at this
  by_cases cross : z+C > 0
  · obtain ⟨x,_,hx,_,xn,_⟩ := h.positive hc N 1 (by omega)
    exact ⟨x,x,hx,hx,xn,xn,by omega,by omega⟩
  obtain ⟨x,y,hx,hy,xn,yn,_,_⟩ := h.positive hc N (1-z-C).toNat (by omega)
  exact ⟨y,x,hy,hx,yn,xn,by omega,by omega⟩

theorem Grow.width (h : Grow A C) (hc : 0 < C) : Width A C := by
  intro z
  by_contra denial
  have small : ∀ d ∈ Ico z (z+(C : ℤ)), (witnesses A d).Finite := by
    intro d hd
    by_contra hi
    exact denial ⟨d,hi,hd.1,hd.2⟩
  obtain ⟨B,hB⟩ := (((finite_Ico z (z+(C : ℤ))).biUnion small).image Prod.fst).bddAbove
  obtain ⟨x,y,hx,hy,xn,_,lo,hi⟩ := h.window hc (B+1) z
  have : x ≤ B := hB ⟨(x,y),mem_biUnion ⟨lo,hi⟩ ⟨hx,hy,rfl⟩,rfl⟩
  omega

theorem Test.sufficient (h : Test A) : HasBoundedGaps (D_A A) := by
  obtain ⟨C,hc,h⟩ := h
  exact ⟨C,hc,h.width hc⟩

end Erdos332.Interlock
