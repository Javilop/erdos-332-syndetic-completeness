import MeshSeries

/-! The budget of the variable-span application can be attained.
The obstruction is already visible at the first positive distance. -/
namespace Erdos332.Interlock
set_option autoImplicit false
open Set

def Spaced (A : Set ℕ) (d : ℕ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x < y → x+d ≤ y

variable {X Y A : Set ℕ} {bgt a b c d k j C : ℕ} {i g : ℕ → ℕ}

theorem Spaced.lower (h : Spaced A k) (w : Width A C) : k ≤ C := by
  obtain ⟨z,hz,lo,hi⟩ := w 1
  obtain ⟨x,y,hx,hy,_,_,_⟩ := (mem_iff _ _).mp hz 0
  have := h y hy x hx (by omega)
  omega

theorem power_bound (n : ℕ) : 6*n + 8 ≤ 2^(n+3) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show n+1+3=n+3+1 by omega,Nat.pow_succ]
    omega

theorem nominal_lb (k n : ℕ) :
    2*slack (n-2) + slack n ≤ baseline k (n+1) := by
  cases n with
  | zero => simp [slack]
  | succ n =>
    rw [baseline.eq_3]
    cases n with
    | zero => simp [slack]
    | succ n =>
      rw [stride.eq_2,Nat.succ_mul k (2^(n+1))]
      unfold slack
      cases n with
      | zero => omega
      | succ n =>
        cases n with
        | zero => omega
        | succ n =>
          have h := power_bound n
          rw [Nat.pow_add, show 2^3=(8:ℕ) by decide] at h
          omega

theorem separation (x : Row bgt j X a b) (y : Row bgt j Y c d)
    (lo : a+baseline bgt (j+2) ≤ d) : b+(bgt+2) ≤ c := by
  have := x.spec.2.2.2
  have := y.spec.2.2.2
  have := nominal bgt j
  have := nominal_lb bgt j
  rw [baseline.eq_3] at lo
  omega

theorem Row.spaced (x : Row bgt j X a b) : Spaced X (bgt+2) := by
  induction x with
  | first _ => simp [Spaced]
  | second _ => simp [Spaced]
  | node l r _ lo _ ih jh =>
    have gap := separation l r lo
    rintro u (hu | hu) v (hv | hv) lt
    · exact ih u hu v hv lt
    · have := l.spec.2.1.2 u hu
      have := r.spec.2.1.2 v hv
      omega
    · have := r.spec.2.1.2 u hu
      have := l.spec.2.1.2 v hv
      omega
    · exact jh u hu v hv lt

theorem Row.packet (x : Row bgt j X a b) (y : Row bgt (j+1) Y c d)
    (safe : a=d ∨ d+(bgt+2) ≤ a) : Spaced (X ∪ Y) (bgt+2) := by
  rintro u (hu | hu) v (hv | hv) lt
  · exact x.spaced u hu v hv lt
  · have := x.spec.2.1.2 u hu
    have := y.spec.2.1.2 v hv
    omega
  · have := y.spec.2.1.2 u hu
    have := x.spec.2.1.2 v hv
    by_cases h : u < d
    · have := y.spaced u hu d y.spec.2.1.1.2.1 h
      omega
    by_cases h' : a < v
    · have := x.spaced a x.spec.2.1.1.1 v hv h'
      omega
    omega
  · exact y.spaced u hu v hv lt

theorem Series.exact_width (h : Series bgt A i g) (space : Spaced A (bgt+2)) :
    Width A C ↔ (bgt+2) ≤ C := by
  refine ⟨space.lower,fun le z => ?_⟩
  obtain ⟨d,hd,l,r⟩ := h.width z
  exact ⟨d,hd,l,by omega⟩

end Erdos332.Interlock
