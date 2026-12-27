import Criterion

/-! A finite pattern test at the exact signed constant, with no promise on the input.
The tuples are written as nested existential quantifiers. Each new pair uses only
its own coordinates, those of the previous pair and the strict order of the list.
The auxiliary argument `l` is the minimum allowed left endpoint. The end argument
is one plus the last right endpoint, or `l` if the list is empty. -/

namespace Erdos332.Staircase

open Set
set_option autoImplicit false

/-- A row of n ordered pairs, starting after the virtual pair (p,q). -/
def Row (A : Set ℕ) (C : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Prop
  | 0, l, _, _, e => l = e
  | n+1, l, p, q, e => ∃ x y : ℕ, x ∈ A ∧ y ∈ A ∧ l ≤ x ∧ x < y ∧
      x + q < y + p ∧ y + p ≤ x + q + C ∧ Row A C n (y+1) x y e

/-- Ordered rows of common length r. Restart each one with (p,q) = (0,0). -/
def Rows (A : Set ℕ) (C r : ℕ) : ℕ → ℕ → ℕ → Prop
  | 0, l, e => l = e
  | n+1, l, e => ∃ m : ℕ, Row A C r l 0 0 m ∧ Rows A C r n m e

def Square (A : Set ℕ) (C r : ℕ) : Prop := ∃ e, Rows A C r r 0 e

/-- The hypothesis only asks for finite ordered tuples with local inequalities. -/
def Squares (A : Set ℕ) (C : ℕ) : Prop := ∀ r, Square A C r

/-- The target uses exactly the signed, half-open convention of HasBoundedGaps. -/
def Bound (A : Set ℕ) (C : ℕ) : Prop :=
  0 < C ∧ ∀ z : ℤ, ∃ d ∈ D_A A, z ≤ d ∧ d < z + (C : ℤ)

variable {A : Set ℕ} {C : ℕ}

/-- An accidental width w can be followed by a legal pair after any finite delay. -/
theorem extend (h : Bound A C) (w l : ℕ) :
    ∃ x y : ℕ, x ∈ A ∧ y ∈ A ∧ l ≤ x ∧ x + w < y ∧ y ≤ x + w + C := by
  obtain ⟨d,hd,h₁,h₂⟩ := h.2 ((w:ℤ)+1)
  obtain ⟨y,x,hy,hx,_,hl,he⟩ := (mem_iff A d).mp hd l
  exact ⟨x,y,hx,hy,hl,by omega,by omega⟩

/-- Signed reflection and a finite pigeonhole argument, with no loss in C. -/
theorem bound_of_extend (h : ∀ w l : ℕ,
    ∃ x y : ℕ, x ∈ A ∧ y ∈ A ∧ l ≤ x ∧ x + w < y ∧ y ≤ x + w + C) :
    Bound A C := by
  have hp : 0 < C := by
    obtain ⟨_,_,_,_,_,h₁,h₂⟩ := h 0 0
    omega
  have hit (z : ℤ) (l : ℕ) : window A C l z := by
    by_cases hz : 0 < z
    · obtain ⟨x,y,hx,hy,hl,h₁,h₂⟩ := h (z-1).toNat l
      exact ⟨y,x,hy,hx,by omega,hl,by omega,by omega⟩
    by_cases hu : z + C ≤ 0
    · obtain ⟨x,y,hx,hy,hl,h₁,h₂⟩ := h (-z-C).toNat l
      exact ⟨x,y,hx,hy,hl,by omega,by omega,by omega⟩
    obtain ⟨x,_,hx,_,hl,_,_⟩ := h 0 l
    exact ⟨x,x,hx,hx,hl,hl,by omega,by omega⟩
  refine ⟨hp, fun z => ?_⟩
  by_contra hn
  have small : ∀ d ∈ Ico z (z+(C : ℤ)), (witnesses A d).Finite := by
    intro d hd
    by_contra hi
    exact hn ⟨d,hi,hd.1,hd.2⟩
  obtain ⟨b,hb⟩ := (((finite_Ico z (z+(C : ℤ))).biUnion small).image Prod.fst).bddAbove
  obtain ⟨x,y,hx,hy,hl,_,hi,hj⟩ := hit z (b+1)
  have : x ≤ b := hb ⟨(x,y),mem_biUnion ⟨hi,hj⟩ ⟨hx,hy,rfl⟩,rfl⟩
  omega

theorem row_of_bound (h : Bound A C) (n l p q : ℕ) (hp : p ≤ q) :
    ∃ e, Row A C n l p q e := by
  induction n generalizing l p q with
  | zero => exact ⟨l,rfl⟩
  | succ n ih =>
    obtain ⟨x,y,hx,hy,hl,h₁,h₂⟩ := extend h (q-p) l
    obtain ⟨e,he⟩ := ih (y+1) x y (by omega)
    exact ⟨e,x,y,hx,hy,hl,by omega,by omega,by omega,he⟩

theorem rows_of_bound (h : Bound A C) (r n l : ℕ) :
    ∃ e, Rows A C r n l e := by
  induction n generalizing l with
  | zero => exact ⟨l,rfl⟩
  | succ n ih =>
    obtain ⟨m,hm⟩ := row_of_bound h r l 0 0 le_rfl
    obtain ⟨e,he⟩ := ih m
    exact ⟨e,m,hm,he⟩

private theorem row_finish {n l p q e : ℕ} (h : Row A C n l p q e) : l + n ≤ e := by
  induction n generalizing l p q with
  | zero => rw [Row] at h; omega
  | succ n ih =>
    rw [Row] at h
    obtain ⟨x,y,_,_,hl,hxy,_,_,he⟩ := h
    have := ih he
    omega

private theorem cross {n l p q e w : ℕ} (h : Row A C n l p q e)
    (hu : p ≤ q) (hl : q ≤ p + w) (hn : w < n + (q-p)) :
    ∃ x y : ℕ, x ∈ A ∧ y ∈ A ∧ l ≤ x ∧ x + w < y ∧ y ≤ x + w + C := by
  induction n generalizing l p q with
  | zero => omega
  | succ n ih =>
    rw [Row] at h
    obtain ⟨x,y,hx,hy,hx',hxy,h₁,h₂,he⟩ := h
    by_cases hh : x + w < y
    · exact ⟨x,y,hx,hy,hx',hh,by omega⟩
    obtain ⟨a,b,ha,hb,h₃,h₄,h₅⟩ := ih he hxy.le (by omega) (by omega)
    exact ⟨a,b,ha,hb,by omega,h₄,h₅⟩

/-- Discard k rows. At least k new endpoints have already been passed. -/
private theorem late_row {r n l e : ℕ} (hr : 0 < r)
    (h : Rows A C r n l e) (k : ℕ) (hk : k < n) :
    ∃ i j : ℕ, l + k ≤ i ∧ Row A C r i 0 0 j := by
  induction k generalizing n l with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Rows] at h
      obtain ⟨m,hm,_⟩ := h
      exact ⟨l,m,le_rfl,hm⟩
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Rows] at h
      obtain ⟨m,hm,h'⟩ := h
      obtain ⟨i,j,hi,hj⟩ := ih h' (by omega)
      have := row_finish hm
      exact ⟨i,j,by omega,hj⟩

/-- Arbitrarily large orders suffice, even when the orders are not prescribed. -/
theorem bound_of_unbounded (h : ∀ b : ℕ, ∃ r > b, Square A C r) : Bound A C := by
  apply bound_of_extend
  intro w l
  obtain ⟨r,hr,e,he⟩ := h (w+l)
  obtain ⟨i,j,hi,hj⟩ := late_row (by omega) he l (by omega)
  obtain ⟨x,y,hx,hy,h₁,h₂,h₃⟩ := cross (w := w) hj le_rfl (by omega) (by omega)
  exact ⟨x,y,hx,hy,by omega,h₂,h₃⟩

theorem squares_iff (A : Set ℕ) (C : ℕ) : Squares A C ↔ Bound A C :=
  ⟨fun h => bound_of_unbounded (fun b => ⟨b+1,Nat.lt_succ_self _,h (b+1)⟩),
   fun h r => rows_of_bound h r r 0⟩

theorem erdos_332_iff (A : Set ℕ) :
    (∃ C, Squares A C) ↔ HasBoundedGaps (D_A A) :=
  exists_congr (squares_iff A)

end Erdos332.Staircase
