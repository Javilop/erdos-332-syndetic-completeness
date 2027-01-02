import MeshBuild

/-! Independent binary subdivisions. At every vertex the new span
can use any integer surplus in the stated range. -/
namespace Erdos332.Interlock
set_option autoImplicit false
open Set

def slack (n : ℕ) := 2*(n-1)

def stride (k : ℕ) : ℕ → ℕ
  | 0 => k+2
  | i+1 => (k+1)*2^(i+1) + 2

def baseline (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | n+2 => baseline k n + stride k n

theorem stride_next (k i : ℕ) :
    stride k (i+1) + slack (i+1) = 2*stride k i + slack i := by
  cases i with
  | zero =>
    simp [stride,slack]
    omega
  | succ i =>
    rw [stride.eq_2,stride.eq_2,Nat.pow_succ 2 (i+1),← Nat.mul_assoc]
    unfold slack
    omega

theorem nominal (k n : ℕ) :
    baseline k n + baseline k (n+1) + (k+2) = stride k n + slack n := by
  induction n with
  | zero => simp [baseline, stride, slack]
  | succ n ih =>
    rw [baseline.eq_3 k n, stride_next k n]
    omega

inductive Row (k : ℕ) : ℕ → Set ℕ → ℕ → ℕ → Prop
  | first (u : ℕ) : Row k 0 {u} u u
  | second (u : ℕ) : Row k 1 {u} u u
  | node {n : ℕ} {X Y : Set ℕ} {a b c d : ℕ} :
      Row k n X a b → Row k n Y c d → b < c →
      a + baseline k (n+2) ≤ d → d ≤ a + baseline k (n+2) + slack n →
      Row k (n+2) (X ∪ Y) a d

variable {X Y : Set ℕ} {i a b c d k : ℕ}

theorem Row.spec (h : Row k i X a b) :
    X.Finite ∧ Bounds X a b ∧ a+baseline k i ≤ b ∧ b ≤ a+baseline k i+slack (i-2) := by
  induction h with
  | first x => exact ⟨finite_singleton _,Bounds.single _,le_rfl,le_rfl⟩
  | second x => exact ⟨finite_singleton _,Bounds.single _,le_rfl,le_rfl⟩
  | node _ _ gap l r ih jh =>
    exact ⟨ih.1.union jh.1,ih.2.1.join jh.2.1 gap,l,by simpa only [Nat.add_sub_cancel] using r⟩

theorem paired (x : Row k i X a b) (y : Row k (i+1) Y c d) : Room X Y (k+2) := by
  induction i generalizing X Y a b c d with
  | zero =>
    cases x
    cases y
    exact Room.single _ _ _
  | succ i ih =>
    cases y with
    | @node i' L R l p q r y₁ y₂ gap _ hi =>
      apply Room.symm
      have l1 := y₁.spec
      have l2 := y₂.spec
      have x1 := x.spec
      apply Room.join (ih y₁ x) (ih y₂ x) l1.2.1 l2.2.1 x1.2.1 gap
      have := nominal k i
      rw [baseline.eq_3 k i] at hi
      have := l1.2.2.1
      have := l2.2.2.1
      have := x1.2.2.1
      omega

end Erdos332.Interlock
