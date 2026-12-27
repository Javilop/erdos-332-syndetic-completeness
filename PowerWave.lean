import PowerComplete
import Excursions332

/-! A direct calculation on two polynomial branches. Only an upper increment
is needed for the sufficient direction, and the pairs are explicit. -/
noncomputable section
namespace Erdos332.Power
open Set Staircase
set_option autoImplicit false

variable {k : ℕ} {d : ℕ → ℕ}

def basePoint (k : ℕ) (d : ℕ → ℕ) (i : ℕ) : ℕ := (state k d i).p ^ k

theorem endpoints (hk : 3 ≤ k) (hd : admissible d) (i : ℕ) :
    basePoint k d i ∈ family k (beta k d) ∧
    basePoint k d i + d i ∈ family k (beta k d) ∧
    basePoint k d i < basePoint k d i + d i ∧
    basePoint k d i + d i < basePoint k d (i+1) := by
  refine ⟨Or.inl ⟨(state k d i).p,rfl⟩,Or.inr ⟨(state k d i).q,?_⟩,
    by have := (hd i).1; omega,?_⟩
  · simpa only [basePoint,mul_one,one_pow,one_mul] using
      rounded hk hd i 1 (by decide) (by simp)
  have hc := Node.cost (state_good hk hd i) (hd i) hk
  have hp : 2 * (state k d i).p ≤ (state k d (i+1)).p := by
    rw [state]
    exact (Nat.mul_le_mul_right _ hc.weight_ge).trans (Nat.le_add_right _ _)
  have hl := (hd i).2.trans ((state_big hk hd i).trans (state_good hk hd i).lo)
  have ht := hl.trans (Nat.le_self_pow (by omega : k ≠ 0) _)
  have h4 : 4 ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide : 2 > 0) (by omega : 2 ≤ k)
  have hw := (Nat.mul_le_mul_right ((state k d i).p^k) h4)
  have he := Nat.pow_le_pow_left hp k
  rw [mul_pow] at he
  unfold basePoint
  have := (hd i).1
  omega

theorem via_endpoints (hk : 3 ≤ k) (hd : admissible d) {C : ℕ}
    (hs : ∀ i, d (i+1) ≤ d i + C) (hr : ∀ N, ∃ i ≥ N, d i ≤ C)
    (hu : ∀ B, ∃ i, B < d i) : Bound (family k (beta k d)) C := by
  apply of_rising_pairs (basePoint k d) (fun i => basePoint k d i + d i) (endpoints hk hd)
  · intro i
    have := hs i
    omega
  · intro N
    obtain ⟨i,hi,he⟩ := hr N
    exact ⟨i,hi,Nat.add_le_add_left he _⟩
  · intro B
    obtain ⟨i,hi⟩ := hu B
    exact ⟨i,Nat.add_lt_add_left hi _⟩

def wave (i : ℕ) := 2 * tent (i/2) + 1

lemma wave_ok : admissible wave := by
  intro i
  unfold wave tent
  omega

theorem wave_bound (hk : 3 ≤ k) : Bound (family k (beta k wave)) 2 := by
  apply via_endpoints hk wave_ok
  · intro i
    unfold wave
    rcases show (i+1)/2 = i/2 ∨ (i+1)/2 = i/2+1 by omega with h|h
    · rw [h]; omega
    · rw [h]
      have := (tent_step (i/2)).2
      omega
  · intro N
    refine ⟨2*(N*N),by have := Nat.le_mul_self N; omega,?_⟩
    simp [wave,tent_zero]
  · intro B
    let n := B+1
    refine ⟨2*(n*n+n),?_⟩
    unfold wave
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2),tent_peak]
    omega

lemma odd_hull (hk : 3 ≤ k) :
    D_A (family k (beta k wave)) ⊆ hull k (stream k (fun _ => true)) := by
  rw [(realize hk wave wave_ok).2.2]
  rintro z (e | ⟨t,a,ht,hr,he⟩)
  · exact Or.inl e
  obtain ⟨i,_,rfl⟩ := hr 0
  have hx : frequent (fun _ => true) 0 := fun N => ⟨N,le_rfl,rfl⟩
  exact Or.inr ⟨t,wave i,ht,by simpa [wave,oddLabel] using stream_odd k hx (tent (i/2)),he⟩

lemma wave_avoids (hk : 3 ≤ k) {i j : ℕ} (h : i < j) :
    (↑(spread k j) - ↑(spread k i) : ℤ) ∉ D_A (family k (beta k wave)) :=
  fun hz => spread_avoids (by omega) h (odd_hull hk hz)

theorem wave_sharp (hk : 3 ≤ k) :
    Bound (family k (beta k wave)) 2 ∧ ¬ Bound (family k (beta k wave)) 1 := by
  refine ⟨wave_bound hk,fun h => ?_⟩
  obtain ⟨z,hz,h₁,h₂⟩ := h.2 2
  have he : z = 2 := by omega
  subst z
  exact stream_forbidden (by omega : 2 ≤ k) odd_one (i := 0) (by simp) (odd_hull hk hz)

end Erdos332.Power
