import Copies332

/-!
For a triangular sequence with independent binary displacements, construct
an infinite family of disjoint translates. At the n-th step, among
all previous indices and all pairs of translation indices at most one
triple of indices can forbid a bit.
-/

namespace Erdos332.Rise.Packing

set_option autoImplicit false

/-- The gap after the N-th triangular number has length N+1.
For the previous translate d, leave room for both the d earlier
units on one side and all the first d+3 triangular numbers on the other. -/
def thresholdIndex (d : ℕ) := tri (d+3) + d + 5

def shifts : ℕ → ℕ
  | 0 => 0
  | j+1 => tri (thresholdIndex (shifts j)) + shifts j + 2

lemma shifts_step (j : ℕ) : shifts j + 3 ≤ shifts (j+1) := by
  have ht : thresholdIndex (shifts j) ≤ tri (thresholdIndex (shifts j)) :=
    tri_mono.id_le _
  have hn : 5 ≤ thresholdIndex (shifts j) := by unfold thresholdIndex; omega
  rw [shifts]
  omega

theorem shifts_mono : StrictMono shifts :=
  strictMono_nat_of_lt_succ fun j => by have := shifts_step j; omega

lemma shifts_sep {i j : ℕ} (h : i < j) : shifts i + 3 ≤ shifts j :=
  (shifts_step i).trans (shifts_mono.monotone h)

/-- A possible collision before the two bits are specified. The
right translation index here is j+1. -/
structure Near (n m i j : ℕ) : Prop where
  left : m < n
  right : i ≤ j
  lo : tri m + shifts (j+1) ≤ tri n + shifts i + 1
  hi : tri n + shifts i ≤ tri m + shifts (j+1) + 1

variable {n m i j m' i' j' : ℕ}

lemma Near.range (h : Near n m i j) :
    shifts j + 3 < m ∧ n ≤ shifts (j+1) + 1 := by
  let d := shifts j
  let N := thresholdIndex d
  have hval : shifts (j+1) = tri N + d + 2 := rfl
  have hi : shifts i ≤ d := shifts_mono.monotone h.right
  have hN : tri N < tri n := by
    have := h.lo
    omega
  have hn : N+1 ≤ n := tri_mono.lt_iff_lt.mp hN
  have hstep := tri_mono.monotone hn
  rw [tri] at hstep
  have he : N = tri (d+3) + d + 5 := rfl
  have hu := h.hi
  constructor
  · apply tri_mono.lt_iff_lt.mp
    change tri (d+3) < tri m
    omega
  · have hmn := h.left
    have hpred := tri_mono.monotone (show m ≤ n-1 by omega)
    have hrec : tri n = tri (n-1) + n := by
      cases n with
      | zero => omega
      | succ k => rw [Nat.succ_sub_one, tri]; omega
    omega

lemma Near.indices (h : Near n m i j) : j + 1 < n := by
  have hs : j ≤ shifts j := shifts_mono.id_le _
  have := h.range.1
  have := h.left
  omega

lemma Near.compare (h : Near n m i j) (h' : Near n m' i' j') : j' ≤ j := by
  by_contra hb
  have hl := shifts_mono.monotone (show j+1 ≤ j' by omega)
  have := h.range.2
  have := h'.range.1
  have := h'.left
  omega

lemma Near.previous (h : Near n m i j) (h' : Near n m' i' j) : m' ≤ m := by
  by_contra hb
  have hs := tri_mono.monotone (show m+1 ≤ m' by omega)
  rw [tri] at hs
  have := h.range.1
  have := h.hi
  have := h'.lo
  have := shifts_mono.monotone h'.right
  omega

lemma Near.first (h : Near n m i j) (h' : Near n m i' j) : i' ≤ i := by
  by_contra hb
  have := shifts_sep (show i < i' by omega)
  have := h.lo
  have := h'.hi
  omega

theorem Near.unique (h : Near n m i j) (h' : Near n m' i' j') :
    m = m' ∧ i = i' ∧ j = j' := by
  obtain rfl := le_antisymm (h'.compare h) (h.compare h')
  obtain rfl := le_antisymm (h'.previous h) (h.previous h')
  exact ⟨rfl,le_antisymm (h'.first h) (h.first h'),rfl⟩

/-- Bounded search. The preceding range calculation guarantees j+1 < n
whenever the translation with index j+1 can cause a collision. -/
def chooseBit (n : ℕ) (previous : ∀ m : ℕ, m < n → ℕ) : ℕ :=
  if ∃ m i j : Fin n, i.val ≤ j.val ∧
    tri n + shifts i = tri m + previous m m.isLt + shifts (j.val+1)
  then 1 else 0

def bits : ℕ → ℕ := Nat.strongRec (motive := fun _ => ℕ) chooseBit

lemma bits_eq (n : ℕ) : bits n = chooseBit n (fun m _ => bits m) :=
  Nat.strongRec_eq chooseBit n

theorem bits_le (n : ℕ) : bits n ≤ 1 := by
  rw [bits_eq, chooseBit]
  split <;> omega

theorem bits_zero : bits 0 = 0 := by
  rw [bits_eq,chooseBit]
  simp

lemma Near.hit_zero (h : Near n m i j)
    (he : tri n + shifts i = tri m + bits m + shifts (j+1)) :
    bits n = 1 := by
  rw [bits_eq, chooseBit]
  have hi := h.right
  have hj := h.indices
  exact ite_eq_left ⟨⟨m,h.left⟩,⟨i,by omega⟩,⟨j,by omega⟩,hi,he⟩

lemma one_witness (h : bits n = 1) :
    ∃ m i j, Near n m i j ∧ tri n + shifts i = tri m + bits m + shifts (j+1) := by
  rw [bits_eq, chooseBit] at h
  split at h
  · rename_i hex
    obtain ⟨m,i,j,hi,he⟩ := hex
    have := bits_le m
    exact ⟨m,i,j,⟨m.isLt,hi,by omega,by omega⟩,he⟩
  · omega

theorem shifts_avoid (m n : ℕ) (hm : m < n) (i j : ℕ) (hi : i < j) :
    tri n + bits n + shifts i ≠ tri m + bits m + shifts j := by
  cases j with
  | zero => omega
  | succ j =>
    intro he
    have := bits_le n
    have := bits_le m
    have h : Near n m i j := ⟨hm,Nat.le_of_lt_succ hi,by omega,by omega⟩
    have hb : bits n = 1 := by
      by_cases hh : bits n = 0
      · exact h.hit_zero (by omega)
      · omega
    obtain ⟨m',i',j',h',he'⟩ := one_witness hb
    obtain ⟨rfl,rfl,rfl⟩ := h.unique h'
    omega

theorem lacunary :
    ∃ F : ℕ → ℕ, StrictMono F ∧ ∃ e : ℕ → ℕ, e 0 = 0 ∧ (∀ i, e i ≤ 1) ∧
      (∀ m n, m < n → ∀ i j, i < j → tri n + e n + F i ≠ tri m + e m + F j) :=
  ⟨shifts,shifts_mono,bits,bits_zero,bits_le,shifts_avoid⟩

end Erdos332.Rise.Packing
