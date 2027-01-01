import BarSpacing
import Mathlib.Topology.Baire.LocallyCompactRegular

namespace Erdos332.Quota.Law.Fixed.Inspection
set_option autoImplicit false

/-! In every cylinder there are inputs whose least possible width
is arbitrarily large. They already arise from eventually constant bits. -/

def finish (a : Tape) (s k : ℕ) : Tape :=
  fun i => if i < s then a i else decide (i < s+k)

theorem finish_agrees (a : Tape) (s k : ℕ) (i : ℕ) (hi : i < s) :
    finish a s k i = a i := by rw [finish,ite_eq_left hi]

theorem finish_height (a : Tape) (s k : ℕ) : k ≤ height (finish a s k) (s+k) := by
  suffices hh : ∀ i ≤ k, i ≤ height (finish a s k) (s+i) from hh k le_rfl
  intro i
  induction i with
  | zero => intro;omega
  | succ i ih =>
    intro h
    have hu := ih (by omega)
    have he : finish a s k (s+i) = true := by
      rw [finish,ite_eq_right (by omega),decide_eq_true (by omega)]
    rw [← Nat.add_assoc,tick,he]
    simp
    omega

theorem finish_misses (a : Tape) (s : ℕ) {k : ℕ} (hk : 0 < k) :
    ¬ exactWidth (traceSet (finish a s k)) k := by
  apply locked_gap (r := reach) (b := finish a s k) reach_small hk (k := s+k)
  intro i hi
  have hh : k ≤ height (finish a s k) i :=
    le_trans (finish_height a s k) (hmono _ hi)
  have he : finish a s k i = false := by simp [finish,not_lt.mpr hi,show ¬i<s by omega]
  rw [reach,ite_eq_right (by rw [he];decide),space]
  have hx := Nat.le_mul_of_pos_right (height (finish a s k) i + 2)
    (show 0 < gap i from Nat.succ_pos _)
  omega

theorem extend_dense {S : Set Tape} (he : ∀ (a : Tape) s, ∃ d ∈ S, ∀ i < s, d i = a i) :
    Dense S := by
  rw [dense_iff_inter_open]
  rintro U ho ⟨a,ha⟩
  rw [isOpen_pi_iff] at ho
  obtain ⟨I,u,hu,hs⟩ := ho a ha
  obtain ⟨d,hd,hh⟩ := he a (I.sup id + 1)
  refine ⟨d,hs ?_,hd⟩
  intro i hi
  have hj : i ≤ I.sup id := Finset.le_sup (f := id) (show i ∈ I from hi)
  rw [hh i (by omega)]
  exact (hu i hi).2

def avoidsAt (K : Set Tape) (i : ℕ) : Set Tape :=
  {b | tape (traceSet b) ∉ K ∧ ∃ n, i < height b n}

theorem avoids_open {K : Set Tape} (hc : IsClosed K) (i : ℕ) : IsOpen (avoidsAt K i) := by
  have he : avoidsAt K i =
      (fun b => tape (traceSet b)) ⁻¹' Kᶜ ∩ ⋃ n, {b | i < height b n} := by
    ext b
    simp [avoidsAt]
  rw [he]
  refine (hc.isOpen_compl.preimage (tape_cont causal_reach)).inter (isOpen_iUnion fun n => ?_)
  exact open_local n (fun _ _ h hl => (height_eq h) ▸ hl)

theorem avoids_dense {K : Set Tape} {m : ℕ} (hm : 0 < m)
    (hw : ∀ a ∈ K, exactWidth (points a) m) (i : ℕ) : Dense (avoidsAt K i) := by
  apply extend_dense
  intro a s
  let k := m+i+1
  refine ⟨finish a s k,⟨?_,s+k,lt_of_lt_of_le (by unfold k;omega) (finish_height a s k)⟩,
    finish_agrees a s k⟩
  intro hk
  have h := hw _ hk
  rw [points_tape] at h
  apply finish_misses a s (show 0 < k by unfold k;omega)
  intro z
  obtain ⟨d,hd,hl,hr⟩ := h z
  exact ⟨d,hd,hl,by unfold k;omega⟩

end Erdos332.Quota.Law.Fixed.Inspection
