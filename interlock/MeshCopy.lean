import MeshLimits

/-! Any realized recurrent spectrum containing zero admits an isospectral
set that fails the geometric test at all budgets. -/
namespace Erdos332.Interlock
set_option autoImplicit false
open Set
open scoped Classical
noncomputable section

def base (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => base g n + g n + n+1

def AtPair (g : ℕ → ℕ) (n x : ℕ) : Prop := x=base g n ∨ x=base g n + g n

def islands (g : ℕ → ℕ) : Set ℕ := {x | ∃ n, AtPair g n x}

variable {A : Set ℕ} {g : ℕ → ℕ} {x y i j : ℕ}

theorem base_high (g : ℕ → ℕ) (n : ℕ) : n ≤ base g n := by
  cases n <;> rw [base]
  omega

theorem base_increasing (g : ℕ → ℕ) : StrictMono (base g) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [base]
  omega

theorem distant (hx : AtPair g i x) (hy : AtPair g j y) (lt : i < j) : x+i < y := by
  have z := (base_increasing g).monotone (show i+1 ≤ j from lt)
  rw [base] at z
  unfold AtPair at *
  omega

theorem index_le (hx : AtPair g i x) (n : ℕ) (hn : base g n ≤ x) : n ≤ i := by
  by_contra! h
  have := distant hx (show AtPair g n (base g n) from Or.inl rfl) h
  omega

theorem islands_fail (g : ℕ → ℕ) : ¬ Test (islands g) := by
  apply isolated_failure
  intro C
  refine ⟨base g (2*C),?_⟩
  rintro p ⟨i,hi⟩ q ⟨j,hj⟩ np pq l t ⟨k,hk⟩ nt
  have ii := index_le hi (2*C) np
  have kk := index_le hk (2*C) nt
  have eq : i = j := by
    rcases lt_trichotomy i j with h|h|h
    · have := distant hi hj h
      omega
    · exact h
    · have := distant hj hi h
      omega
  subst j
  rcases lt_trichotomy k i with h|h|h
  · have := distant hk hi h
    omega
  · subst k
    unfold AtPair at *
    omega
  · have := distant hj hk h
    omega

def strideOf (A : Set ℕ) (i : ℕ) : ℕ :=
  if ((Nat.unpair i).1 : ℤ) ∈ D_A A then (Nat.unpair i).1 else 0

theorem reflect_d {z : ℤ} (hz : z ∈ D_A A) : -z ∈ D_A A := by
  apply (mem_iff _ _).mpr
  intro N
  obtain ⟨u,v,hu,hv,un,vn,eq⟩ := (mem_iff _ _).mp hz N
  exact ⟨v,u,hv,hu,vn,un,by omega⟩

theorem same_D (zero : 0 ∈ D_A A) : D_A (islands (strideOf A)) = D_A A := by
  let g := strideOf A
  ext d
  constructor
  · intro hd
    obtain ⟨p,q,⟨i,hp⟩,⟨j,hq⟩,lp,lq,eq⟩ :=
      (mem_iff _ _).mp hd (base g d.natAbs)
    have ii := index_le hp d.natAbs lp
    have jj := index_le hq d.natAbs lq
    have same : i = j := by
      rcases lt_trichotomy i j with h|h|h
      · have := distant hp hq h
        omega
      · exact h
      · have := distant hq hp h
        omega
    subst j
    have hgood : (strideOf A i : ℤ) ∈ D_A A := by
      unfold strideOf
      split
      · assumption
      · simpa only [Nat.cast_zero] using zero
    have alt : d=0 ∨ d=(strideOf A i : ℤ) ∨ d= -(strideOf A i : ℤ) := by
      unfold AtPair at hp hq
      omega
    rcases alt with e|e|e
    · rwa [e]
    · rwa [e]
    · rw [e]
      exact reflect_d hgood
  · intro hd
    have pos : (d.natAbs : ℤ) ∈ D_A A := by
      by_cases h : d < 0
      · rw [show (d.natAbs : ℤ) = -d by omega]
        exact reflect_d hd
      rwa [show (d.natAbs : ℤ) = d by omega]
    apply (mem_iff _ _).mpr
    intro N
    let i := Nat.pair d.natAbs N
    have lg : N ≤ i := Nat.right_le_pair _ _
    have far := base_high g i
    have val : g i = d.natAbs := by simp [g,i,strideOf,pos]
    have lo : base g i ∈ islands g := ⟨i,Or.inl rfl⟩
    have hi : base g i + g i ∈ islands g := ⟨i,Or.inr rfl⟩
    by_cases h : 0 ≤ d
    · exact ⟨_,_,hi,lo,by omega,by omega,by omega⟩
    exact ⟨_,_,lo,hi,by omega,by omega,by omega⟩

theorem beyond_D (h : Test A) :
    ∃ B, D_A B = D_A A ∧ ¬ Test B := by
  have zero : 0 ∈ D_A A := by
    apply (mem_iff _ _).mpr
    obtain ⟨C,hc,g⟩ := h
    intro N
    obtain ⟨x,_,hx,_,xn,_⟩ := g.positive hc N 1 (by decide)
    exact ⟨x,x,hx,hx,xn,xn,by omega⟩
  exact ⟨_,same_D zero,islands_fail _⟩

end
end Erdos332.Interlock
