import BarTree

namespace Erdos332.Quota.Law.Fixed.Inspection
set_option autoImplicit false

/-! A common exclusion threshold is needed for all continuations,
not a separate one for each branch. -/

variable {r : Pattern} {b : Tape} {W : Shape}

theorem apart (hs : small r) {m k : ℕ} (ht : ∀ i ≥ k, m < r b i) :
    dry (tape (imageOf r b)) 1 m (anchor (k+m)) := by
  intro y hy d hl hr
  unfold bit
  by_cases H : tape (imageOf r b) y = true ∧ tape (imageOf r b) (y+d) = true
  · obtain ⟨i,hi⟩ := (tape_reads _ _).mp H.2
    obtain ⟨j,hj⟩ := (tape_reads _ _).mp H.1
    have hx : anchor (k+m) ≤ y+d := by omega
    have hi' : k+m ≤ i := by
      by_contra! h
      have := distinct_slots (b := b) hs h
      omega
    have hj' : k+m ≤ j := by
      by_contra! h
      have := distinct_slots (b := b) hs h
      omega
    rcases lt_trichotomy i j with h|h|h
    · have := distinct_slots (b := b) hs h
      omega
    · subst j
      have := ht i (by omega)
      omega
    have := distinct_slots (b := b) hs h
    omega
  split <;> split <;> first | omega | exact (H ⟨by assumption,by assumption⟩).elim

def validHistory (W : Shape) (b : Tape) := ∀ n, W (snapshot b n) = true
def challenge (k i : ℕ) := anchor (k+(i+1)) + Nat.pair 0 i

theorem excluded {i k : ℕ} (hv : validHistory W b) (hh : i < height b k)
    (c : ℕ) : ¬ covers (paths W b) (i,challenge k i) c := by
  have hf (n : ℕ) (hn : k ≤ n) : i+1 < distance W b n := by
    have hg := hmono b hn
    rw [distance,levelAt,ite_eq_left (hv n),snapshot_size]
    exact lt_of_lt_of_le (by omega)
      (Nat.le_mul_of_pos_right (height b n+1) (show 0 < gap n from Nat.succ_pos _))
  have hd := apart (distance_small W) hf
  let t := challenge k i + 1
  have ht : Nat.pair (1-1) (i+1-1) < t := by simp [t,challenge]
  obtain ⟨u,hu,d,hs⟩ := bank_entry (by decide : 0 < 1) (Nat.succ_pos i) ht c
  have hc : anchor (k+(i+1)) ≤ u := by unfold t challenge at hu;omega
  intro hw
  have hl := (bank_shape t c).2.2 _ hs
  have hb := level_strict (Nat.succ_pos i) (by unfold t at *;omega) (hw _ hs)
  have he := cell_bound (by decide : 0 < 1) (dry_move hd hc 0) t d
  change count (paths W b) (cell 1 (i+1) t u d) ≤ t*(i+1+2) at he
  unfold beats price at hb
  rw [(cell_shape ..).2,max_eq_right (by omega : 1 ≤ i+1+1)] at hb
  apply not_lt_of_ge _ hb
  exact le_trans (Nat.mul_le_mul_left _ he) (le_of_eq (by simp only [Nat.succ_eq_add_one];ring))

end Erdos332.Quota.Law.Fixed.Inspection
