import Criterion

/-!
# Exact recurrent gap bounds for finite subsums

Finite subsums include the empty sum. The upper bound uses only positivity
and a bound on the defects. Doubling ensures that a gap detected at one
level cannot be filled by a difference involving a later weight.
-/

namespace Erdos332.Brown

/-- Subsets of the first `n` indices, evaluated by summing their weights. -/
def «prefix» (w : ℕ → ℕ) : ℕ → Set ℕ
  | 0 => {0}
  | n + 1 => «prefix» w n ∪ ((w n + ·) '' «prefix» w n)

/-- All finite subsums, including zero. -/
def FS (w : ℕ → ℕ) : Set ℕ := {x | ∃ n, x ∈ «prefix» w n}

/-- Total mass of the first `n` weights. -/
def S (w : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, w i

variable {w : ℕ → ℕ} {M n : ℕ}

theorem S_zero (w : ℕ → ℕ) : S w 0 = 0 := by
  simp [S]

theorem S_succ (w : ℕ → ℕ) (n : ℕ) : S w (n+1) = S w n + w n :=
  Finset.sum_range_succ w n

theorem prefix_mono (w : ℕ → ℕ) : Monotone («prefix» w) := by
  apply monotone_nat_of_le_succ
  intro i x hx
  rw [«prefix»]
  exact Or.inl hx

theorem shift_mem {x : ℕ} (hx : x ∈ «prefix» w n) :
    w n + x ∈ «prefix» w (n+1) := by
  rw [«prefix»]
  exact Or.inr ⟨x, hx, rfl⟩

private theorem prefix_cases {x : ℕ} :
    x ∈ «prefix» w (n+1) ↔ x ∈ «prefix» w n ∨ ∃ a ∈ «prefix» w n, w n + a = x := by
  rw [«prefix»]
  rfl

theorem prefix_le {x : ℕ} (hx : x ∈ «prefix» w n) : x ≤ S w n := by
  induction n generalizing x with
  | zero => simp [«prefix»] at hx; omega
  | succ i ih =>
    rw [prefix_cases] at hx
    rw [S_succ]
    rcases hx with hx | ⟨a, ha, rfl⟩
    · have := ih hx
      omega
    · have := ih ha
      omega

/-- Adding the same fresh weights to both witnesses puts them arbitrarily
far out while preserving the difference. -/
theorem prefix_recurrent (hp : ∀ i, 0 < w i) {x y : ℕ}
    (hx : x ∈ «prefix» w n) (hy : y ∈ «prefix» w n) :
    (x : ℤ) - y ∈ D_A (FS w) := by
  have far (N : ℕ) : ∃ t a b : ℕ, a ∈ «prefix» w t ∧ b ∈ «prefix» w t ∧
      N ≤ a ∧ N ≤ b ∧ (a : ℤ) - b = (x : ℤ) - y := by
    induction N with
    | zero => exact ⟨n, x, y, hx, hy, Nat.zero_le _, Nat.zero_le _, rfl⟩
    | succ i ih =>
      obtain ⟨t,a,b,ha,hb,ia,ib,e⟩ := ih
      have := hp t
      exact ⟨t+1,w t+a,w t+b,shift_mem ha,shift_mem hb,by omega,by omega,by omega⟩
  apply (mem_iff _ _).mpr
  intro N
  obtain ⟨t,a,b,ha,hb,ia,ib,e⟩ := far N
  exact ⟨a,b,⟨t,ha⟩,⟨t,hb⟩,ia,ib,e⟩

/-- Every length-`M` integer window intersecting the closed interval
`[-S w n, S w n]` contains a difference at level `n`. The three copies
are centred at `-w i`, `0` and `w i`. -/
theorem prefix_window (h : ∀ i, w i ≤ 2 * S w i + M)
    (n : ℕ) (z : ℤ) (lo : -(S w n : ℤ) < z + M) (hi : z ≤ S w n) :
    ∃ a b : ℕ, a ∈ «prefix» w n ∧ b ∈ «prefix» w n ∧
      z ≤ (a : ℤ) - b ∧ (a : ℤ) - b < z + M := by
  induction n generalizing z with
  | zero =>
    rw [S_zero] at lo hi
    exact ⟨0,0,by simp [«prefix»],by simp [«prefix»],by omega,by omega⟩
  | succ i ih =>
    rw [S_succ] at lo hi
    have gap := h i
    have keep := prefix_mono w (Nat.le_succ i)
    by_cases hz : z ≤ S w i
    · by_cases hl : -(S w i : ℤ) < z + M
      · obtain ⟨a,b,ha,hb,left,right⟩ := ih z hl hz
        exact ⟨a,b,keep ha,keep hb,left,right⟩
      · obtain ⟨a,b,ha,hb,left,right⟩ := ih (z + w i) (by omega) (by omega)
        exact ⟨a,w i+b,keep ha,shift_mem hb,by omega,by omega⟩
    · obtain ⟨a,b,ha,hb,left,right⟩ := ih (z - w i) (by omega) (by omega)
      exact ⟨w i+a,b,shift_mem ha,keep hb,by omega,by omega⟩

/-- Sufficiency requires no growth hypothesis on successive weights. -/
theorem windows_of_bound (hp : ∀ i, 0 < w i) (hM : 0 < M)
    (h : ∀ i, w i ≤ 2 * S w i + M) :
    ∀ z : ℤ, ∃ d ∈ D_A (FS w), z ≤ d ∧ d < z + M := by
  have mass (i : ℕ) : i ≤ S w i := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      rw [S_succ]
      have := hp i
      omega
  intro z
  have := mass z.natAbs
  obtain ⟨a,b,ha,hb,left,right⟩ :=
    prefix_window h z.natAbs z (by omega) (by omega)
  exact ⟨_,prefix_recurrent hp ha hb,left,right⟩

/-- Later leading digits retain at least as much separation from the sum of
all preceding weights. The subtraction is in the integers. -/
theorem separation_mono (hd : ∀ i, 2 * w i ≤ w (i+1)) :
    Monotone (fun i => (w i : ℤ) - S w i) := by
  apply monotone_nat_of_le_succ
  intro i
  change (w i : ℤ) - S w i ≤ (w (i+1) : ℤ) - S w (i+1)
  rw [S_succ]
  have := hd i
  omega

/-- A difference either uses only the low digits after cancellation, or
its leading unequal digit forces it outside the open gap. -/
theorem prefix_separation (hd : ∀ i, 2 * w i ≤ w (i+1)) (n : ℕ)
    {t x y : ℕ} (ht : n ≤ t) (hx : x ∈ «prefix» w t) (hy : y ∈ «prefix» w t) :
    (x : ℤ) - y ≤ S w n ∨ (w n : ℤ) - S w n ≤ (x : ℤ) - y := by
  induction t, ht using Nat.le_induction generalizing x y with
  | base =>
    have := prefix_le hx
    omega
  | succ i hi ih =>
    have sep : (w n : ℤ) - S w n ≤ (w i : ℤ) - S w i := separation_mono hd hi
    have nonneg : (w 0 : ℤ) - S w 0 ≤ (w i : ℤ) - S w i :=
      separation_mono hd (Nat.zero_le i)
    rw [S_zero] at nonneg
    rw [prefix_cases] at hx hy
    rcases hx with hx | ⟨a,ha,rfl⟩ <;> rcases hy with hy | ⟨b,hb,rfl⟩
    · exact ih hx hy
    · have := prefix_le hx
      left
      omega
    · right
      have := prefix_le hy
      omega
    · have := ih ha hb
      omega

/-- The gap persists for every actual difference, even before imposing
infinitely many representations. -/
theorem separation (hd : ∀ i, 2 * w i ≤ w (i+1)) (n : ℕ)
    {x y : ℕ} (hx : x ∈ FS w) (hy : y ∈ FS w) :
    (x : ℤ) - y ≤ S w n ∨ (w n : ℤ) - S w n ≤ (x : ℤ) - y := by
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  exact prefix_separation hd n (t := n+i+j) (by omega)
    (prefix_mono w (by omega : i ≤ n+i+j) hi)
    (prefix_mono w (by omega : j ≤ n+i+j) hj)

/-- Testing the first window strictly to the right of each partial sum
gives the necessary defect bound. -/
theorem bound_of_windows (hd : ∀ i, 2 * w i ≤ w (i+1))
    (h : ∀ z : ℤ, ∃ d ∈ D_A (FS w), z ≤ d ∧ d < z + M) :
    ∀ n, w n ≤ 2 * S w n + M := by
  intro n
  obtain ⟨d,hdiff,lo,hi⟩ := h (S w n + 1)
  obtain ⟨x,y,hx,hy,_,_,e⟩ := (mem_iff _ _).mp hdiff 0
  have := separation hd n hx hy
  omega

/-- An exact criterion at each prescribed positive width. -/
theorem exact_criterion (hp : ∀ i, 0 < w i) (hd : ∀ i, 2 * w i ≤ w (i+1))
    (hM : 0 < M) :
    (∀ z : ℤ, ∃ d ∈ D_A (FS w), z ≤ d ∧ d < z + M) ↔
      (∀ n, w n ≤ 2 * S w n + M) :=
  ⟨bound_of_windows hd, windows_of_bound hp hM⟩

#print axioms prefix_recurrent
#print axioms prefix_window
#print axioms windows_of_bound
#print axioms separation
#print axioms bound_of_windows
#print axioms exact_criterion

end Erdos332.Brown
