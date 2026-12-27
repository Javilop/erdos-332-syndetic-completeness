import Ramp332

/-!
# Copy successively longer prefixes of a positive, strictly increasing ramp

A recurrent distance cannot cross infinitely many boundaries since the
last steps in the prefixes tend to infinity. Every distance inside the
ramp recurs in all sufficiently long copies.
-/

namespace Erdos332.Rise

open Set
open scoped Classical

def tri : ℕ → ℕ
  | 0 => 0
  | k+1 => tri k + k + 1

theorem tri_mono : StrictMono tri := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [tri]
  omega

lemma block_exists (i : ℕ) : ∃ k t : ℕ, t ≤ k ∧ i = tri k + t := by
  induction i with
  | zero => exact ⟨0, 0, le_rfl, rfl⟩
  | succ i ih =>
    obtain ⟨k,t,h,rfl⟩ := ih
    by_cases ht : t < k
    · exact ⟨k,t+1,ht,by omega⟩
    · exact ⟨k+1,0,Nat.zero_le _,by rw [tri]; omega⟩

lemma block_le {i k t : ℕ} (ht : t ≤ k) (hi : tri i ≤ tri k + t) : i ≤ k := by
  have hh : tri i < tri (k+1) := by rw [tri]; omega
  exact Nat.le_of_lt_succ (tri_mono.lt_iff_lt.mp hh)

def resets : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | n+1 =>
      let (k,t) := resets n
      if t < k then (k,t+1) else (k+1,0)

private lemma resets_offset {l k : ℕ} (h : resets l = (k,0)) (t : ℕ)
    (ht : t ≤ k) : resets (l+t) = (k,t) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [Nat.add_succ, resets, ih (by omega)]
    simp [show t < k from ht]

lemma resets_tri (k : ℕ) : resets (tri k) = (k,0) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [tri, resets, resets_offset ih k le_rfl]
    simp

lemma resets_block {k t : ℕ} (h : t ≤ k) : resets (tri k+t) = (k,t) :=
  resets_offset (resets_tri k) t h

def copies (u : ℕ → ℕ) := walk (fun i => u (resets i).2)

lemma copy_step (u : ℕ → ℕ) (i : ℕ) :
    copies u (i+1) = copies u i + u (resets i).2 := rfl

lemma copies_gap (u : ℕ → ℕ) (i : ℕ) :
    gap (copies u) i = u (resets i).2 :=
  walk_gap _ i

theorem copies_mono {u : ℕ → ℕ} (h : ∀ i, 0 < u i) : StrictMono (copies u) :=
  walk_mono fun _ => h _

theorem copies_returns (u : ℕ → ℕ) : returns (copies u) := by
  refine ⟨u 0, fun N => ⟨tri N, tri_mono.id_le _, ?_⟩⟩
  rw [copies_gap, resets_tri]

theorem copies_control {u f : ℕ → ℕ} (hu : StrictMono u)
    (hl : ∀ i, u (i+1) ≤ u i + f (u i)) : control f (copies u) := by
  intro i
  rw [copies_gap, copies_gap, resets]
  generalize resets i = x
  rcases x with ⟨k,t⟩
  by_cases ht : t < k
  · simpa [ht] using hl t
  · simp [ht]
    exact (hu.monotone (Nat.zero_le t)).trans (Nat.le_add_right _ _)

lemma copies_block (u : ℕ → ℕ) (k t : ℕ) (h : t ≤ k+1) :
    copies u (tri k + t) = copies u (tri k) + walk u t := by
  induction t with
  | zero => simp [walk]
  | succ t ih =>
    rw [Nat.add_succ, copy_step, ih (by omega),
      resets_block (show t ≤ k by omega), walk]
    exact Nat.add_assoc _ _ _

/-- A forbidden interval for the full ramp stays forbidden on a tail
of the sequence of copies. -/
theorem holes_persist {u : ℕ → ℕ} (hu : StrictMono u) (hp : ∀ i, 0 < u i)
    (hH : ∀ M : ℕ, ∃ d : ℕ, ∀ i j : ℕ, i < j → d ≤ walk u j - walk u i →
      d + M < walk u j - walk u i) : ¬ HasBoundedGaps (D_A (range (copies u))) := by
  intro hs
  obtain ⟨M, hM⟩ := (natural_iff _).mpr hs
  obtain ⟨d,hd⟩ := hH M
  let I := d+M+1
  obtain ⟨_,_,⟨i,rfl⟩,⟨j,rfl⟩,hlo,hlt,h1,h2⟩ := hM (copies u (tri I)) d
  have hc := copies_mono hp
  have hi := hc.le_iff_le.mp hlo
  have hij := hc.lt_iff_lt.mp hlt
  obtain ⟨k,t,ht,he⟩ := block_exists i
  have hk := block_le ht (hi.trans he.le)
  by_cases hj : tri k + k + 1 ≤ j
  · have hb := hc.monotone hj
    rw [copy_step, resets_block (le_refl k)] at hb
    change copies u (tri k + k) + u k ≤ copies u j at hb
    have := hc.monotone (show i ≤ tri k+k by omega)
    have hbig : d+M+1 ≤ u k := hk.trans (hu.id_le k)
    omega
  · let s := j - tri k
    have hs' : j = tri k + s := by unfold s; omega
    rw [he, copies_block u k t (by omega), hs', copies_block u k s (by omega)] at h1 h2
    have hbad := hd t s (by omega) (by omega)
    omega

end Erdos332.Rise
