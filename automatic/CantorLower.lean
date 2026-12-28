import CantorDigits

/-!
# Periodic thinning of the ternary list

Cells have length 2^r in the index. We trim k-1 entries from each end
of cells whose index is 2 or 5 modulo 8. The missing window is open
between two consecutive possible clusters of differences.
-/

namespace Erdos332.Cantor

def trimmed (i : ℕ) : Prop := i % 8 = 2 ∨ i % 8 = 5

def selection (r k : ℕ) : Set ℕ :=
  {z | ∃ i j : ℕ, j < 2^r ∧ (trimmed i → k-1 ≤ j ∧ j+k ≤ 2^r) ∧
        z = e (2^r*i + j)}

variable {k r : ℕ}

theorem selection_subset (r k : ℕ) : selection r k ⊆ Set.range e := by
  rintro z ⟨i,j,_,_,rfl⟩
  exact ⟨_,rfl⟩

theorem selection_runs (hk : 0 < k) (hr : 2*k ≤ 2^r) (n : ℕ) :
    ∃ j : ℕ, n ≤ j ∧ j < n + k ∧ e j ∈ selection r k := by
  let i := n / 2^r
  let a := n % 2^r
  have ha : a < 2^r := Nat.mod_lt _ (by omega)
  have he : a + 2^r*i = n := Nat.mod_add_div n (2^r)
  by_cases ht : trimmed i
  · by_cases lo : a < k-1
    · exact ⟨2^r*i+(k-1),by omega,by omega,i,k-1,by omega,fun _ => by omega,rfl⟩
    by_cases hi : 2^r < a+k
    · have hnext : ¬trimmed (i+1) := by
        unfold trimmed at *
        omega
      refine ⟨2^r*i+2^r,by omega,by omega,i+1,0,by omega,
        fun h => (hnext h).elim,?_⟩
      rw [Nat.mul_succ, Nat.add_zero]
    exact ⟨n,by omega,by omega,i,a,ha,fun _ => by omega,congrArg e (by omega)⟩
  exact ⟨n,by omega,by omega,i,a,ha,fun h => (ht h).elim,congrArg e (by omega)⟩

theorem selection_hits (hk : 0 < k) (hr : 2*k ≤ 2^r) : Hits (selection r k) k := by
  intro L
  refine ⟨0,fun n _ => ?_⟩
  obtain ⟨j,hj,hj',hp⟩ := selection_runs hk hr n
  exact ⟨j,hj,hj',by simpa only [zero_add] using hp⟩

private theorem residue (m : ℕ) :
    e m = 27 * e (m / 8) + e (m % 8) := by
  have t := e_block 3 (m / 8) (m % 8) (by omega)
  change e (8*(m/8) + m%8) = 27 * e (m / 8) + e (m % 8) at t
  rwa [Nat.add_comm (8 * (m / 8)), Nat.mod_add_div] at t

private theorem low_digits (i : ℕ) (h : i < 8) :
    (i=0 ∧ e i=0) ∨ (i=1 ∧ e i=1) ∨ (i=2 ∧ e i=3) ∨ (i=3 ∧ e i=4) ∨
    (i=4 ∧ e i=9) ∨ (i=5 ∧ e i=10) ∨ (i=6 ∧ e i=12) ∨ (i=7 ∧ e i=13) := by
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- At offset six one cell is trimmed. At offset seven both are. -/
theorem six_seven (i j : ℕ) :
    (e i = e j + 6 → trimmed i ∨ trimmed j) ∧
    (e i = e j + 7 → trimmed i ∧ trimmed j) := by
  have hi := residue i
  have hj := residue j
  have ai := low_digits (i % 8) (by omega)
  have aj := low_digits (j % 8) (by omega)
  unfold trimmed
  omega

private theorem point_bounds (r k i j : ℕ)
    (hj : j < 2^r) (ht : trimmed i → k-1 ≤ j ∧ j+k ≤ 2^r) :
    e j ≤ e (2^r-1) ∧ (trimmed i →
      e (k-1) ≤ e j ∧ e j + e (k-1) ≤ e (2^r-1)) := by
  refine ⟨e_mono (by omega), fun h => ?_⟩
  have b := ht h
  have v := e_mirror r j hj
  have m : e (k-1) ≤ e (2^r-1-j) := e_mono (by omega)
  exact ⟨e_mono b.1,by omega⟩

/-- There are 3*e(k-1) consecutive integers which are absent
even from the ordinary difference set. -/
theorem missing (hr : 2*k ≤ 2^r) {x y : ℕ} (hx : x ∈ selection r k) (hy : y ∈ selection r k) :
    let t : ℤ := 6 * (3^r : ℕ) + (e (2^r-1) : ℤ) - e (k-1) + 1
    ¬ (t ≤ (x : ℤ) - y ∧ (x : ℤ) - y < t + 3 * e (k-1)) := by
  obtain ⟨i,a,ha,ht,rfl⟩ := hx
  obtain ⟨j,b,hb,hu,rfl⟩ := hy
  have p := point_bounds r k i a ha ht
  have q := point_bounds r k j b hb hu
  have s := e_whole r
  have hc : e (k-1) ≤ e (2^r-1) := e_mono (by omega)
  have code := six_seven i j
  simp only [e_block r i a ha,e_block r j b hb]
  intro bad
  by_cases lo : e i ≤ e j + 5
  · have u := Nat.mul_le_mul_left (3^r) lo
    rw [Nat.mul_add, Nat.mul_comm _ 5] at u
    omega
  by_cases hi : e j + 8 ≤ e i
  · have u := Nat.mul_le_mul_left (3^r) hi
    rw [Nat.mul_add, Nat.mul_comm _ 8] at u
    omega
  have d : e i = e j + 6 ∨ e i = e j + 7 := by omega
  rcases d with d|d
  · have mul : 3^r * e i = 3^r * e j + 6 * 3^r := by
      rw [d, Nat.mul_add, Nat.mul_comm _ 6]
    rcases code.1 d with h|h
    · have := p.2 h
      omega
    · have := q.2 h
      omega
  · have mul : 3^r * e i = 3^r * e j + 7 * 3^r := by
      rw [d, Nat.mul_add, Nat.mul_comm _ 7]
    obtain ⟨h,h'⟩ := code.2 d
    have := p.2 h
    have q' := q.2 h'
    omega

theorem lower (hk : 0 < k) (hr : 2*k ≤ 2^r) :
    Hits (selection r k) k ∧ ¬ Width (selection r k) (3 * e (k-1)) := by
  refine ⟨selection_hits hk hr,?_⟩
  intro h
  let t : ℤ := 6 * (3^r : ℕ) + (e (2^r-1) : ℤ) - e (k-1) + 1
  obtain ⟨d,hd,hl,hu⟩ := h t
  obtain ⟨x,y,hx,hy,_,_,hxy⟩ := (mem_iff _ _).mp hd 0
  have H := missing hr hx hy
  change ¬ (t ≤ (x : ℤ) - y ∧ (x : ℤ) - y < t + 3 * e (k-1)) at H
  exact H (by omega)

#print axioms selection_subset
#print axioms selection_runs
#print axioms selection_hits
#print axioms six_seven
#print axioms missing
#print axioms lower

end Erdos332.Cantor
