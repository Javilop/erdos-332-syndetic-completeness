import BarShell

namespace Erdos332.Quota.Law.Fixed.Inspection
set_option autoImplicit false

/-! The slow-promotion alternative. In every window there is a
complete batch of square shells in which the state is constant. -/

variable {b : Tape} {H R z : ℕ}

theorem flat_run (f : ℕ → ℕ) {H : ℕ} (h : f H < H) :
    ∃ j < H, f (j+1) ≤ f j := by
  by_contra! hh
  have he (j : ℕ) (hj : j ≤ H) : j ≤ f j := by
    induction j with
    | zero => omega
    | succ j ih =>
      have := ih (by omega)
      have := hh j hj
      omega
  exact not_lt_of_ge (he H le_rfl) h

theorem quiet (hl : height b (spanTime R) < H) (hz : z + H*(H+1) ≤ R) :
    ∃ u ≥ z, u+(H+1) ≤ z+H*(H+1) ∧
      height b (base R (u+(H+1))) < H ∧
      height b (base R (u+(H+1))) ≤ height b (base R u) := by
  let f (j : ℕ) := height b (base R (z + j*(H+1)))
  have he : f H < H := by
    have hu := hmono b (base_mono R hz)
    rw [base_end] at hu
    exact lt_of_le_of_lt hu hl
  obtain ⟨j,hj,hf⟩ := flat_run f he
  let u := z + j*(H+1)
  have heq : z + (j+1)*(H+1) = u+(H+1) := by
    unfold u
    rw [Nat.add_mul,Nat.one_mul,Nat.add_assoc]
  have hu : u+(H+1) ≤ z+H*(H+1) := by
    rw [← heq]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _
  refine ⟨u,Nat.le_add_right _ _,hu,lt_of_le_of_lt (hmono b (base_mono R hu)) he,?_⟩
  rw [← heq]
  exact hf

def selector (b : Tape) (R i : ℕ) :=
  (i+1)/(height b (base R i)+2) - 1

def address (b : Tape) (R i : ℕ) := slot R i (selector b R i)

theorem index_le (b : Tape) (R i : ℕ) : selector b R i ≤ i := by
  unfold selector
  have := Nat.div_le_self (i+1) (height b (base R i)+2)
  omega

theorem multiple {m j u : ℕ} (hj : 0 < j) (hm : j ≤ m) :
    ∃ i ≥ u, i < u+m ∧ j ∣ i+1 := by
  let q := u / j
  have he : u < j*(q+1) ∧ j*(q+1) ≤ u+m := by
    have := Nat.div_add_mod u j
    have := Nat.mod_lt u hj
    unfold q
    rw [Nat.mul_add,Nat.mul_one]
    omega
  refine ⟨j*(q+1)-1,by omega,by omega,?_⟩
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j*(q+1))]
  exact Nat.dvd_mul_right _ _

theorem quiet_gain (hl : height b (spanTime R) < H)
    (hz : z+H*(H+1) ≤ R) :
    ∃ i ≥ z, i < z+H*(H+1) ∧ reach b (address b R i) = i+1 := by
  obtain ⟨u,hz',hu,hh,hq⟩ := quiet hl hz
  let j := height b (base R (u+(H+1)))
  have hj : j < H := hh
  obtain ⟨i,hi,hi',hv⟩ := multiple (u := u) (m := H+1)
    (by omega : 0 < j+2) (by omega)
  have hr : 0 < R := by omega
  obtain ⟨ha,hb⟩ := slot_band hr (index_le b R i)
  let n := address b R i
  have ht (w : ℕ) (hw : base R u ≤ w) (hw' : w ≤ base R (u+(H+1))) :
      height b w = j :=
    le_antisymm (hmono b hw') (hq.trans (hmono b hw))
  have h1 := (base_mono R hi).trans ha
  have h2 := lt_of_lt_of_le hb (base_mono R hi')
  have hn : height b n = j := ht _ h1 h2.le
  have hn' : height b (n+1) = j := ht _ (le_trans h1 (Nat.le_succ _)) h2
  have hbase : height b (base R i) = j :=
    ht _ (base_mono R hi) (base_mono R hi'.le)
  have he : b n = false := by
    rw [tick,hn] at hn'
    split at hn'
    · omega
    exact Bool.eq_false_iff.mpr (by assumption)
  have hpos : 1 ≤ (i+1)/(j+2) :=
    Nat.div_pos (Nat.le_of_dvd (by omega) hv) (by omega)
  refine ⟨i,by omega,by omega,?_⟩
  change reach b n = i+1
  rw [reach,ite_eq_right (by rw [he];decide),space,hn,gap]
  change (j+2) * (left (Nat.pair (selector b R i) (R+i)) + 1) = _
  rw [(digits ..).1,selector,hbase,Nat.sub_add_cancel hpos]
  exact Nat.mul_div_cancel' hv

end Erdos332.Quota.Law.Fixed.Inspection
