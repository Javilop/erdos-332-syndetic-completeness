import Threshold332

/-!
# Copy prefixes according to a schedule

This generalizes the argument of Copies332 and Thin332. Block k consists
of gaps u 0 through u (w k), where the last index w k need only tend to
infinity. This allows arbitrarily slow progress through the ramp.
-/

namespace Erdos332.Rise.Scheduled

open Set
open scoped Classical

variable (w : ℕ → ℕ)

def start : ℕ → ℕ
  | 0 => 0
  | k+1 => start k + w k + 1

theorem start_mono : StrictMono (start w) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [start]
  omega

lemma locate (i : ℕ) : ∃ k t : ℕ, t ≤ w k ∧ i = start w k + t := by
  induction i with
  | zero => exact ⟨0, 0, Nat.zero_le _, rfl⟩
  | succ i ih =>
    obtain ⟨k,t,h,rfl⟩ := ih
    by_cases ht : t < w k
    · exact ⟨k,t+1,ht,by omega⟩
    · exact ⟨k+1,0,Nat.zero_le _,by rw [start]; omega⟩

lemma starts_before {i k t : ℕ} (ht : t ≤ w k) (hi : start w i ≤ start w k + t) : i ≤ k := by
  have hh : start w i < start w (k+1) := by rw [start]; omega
  exact Nat.le_of_lt_succ ((start_mono w).lt_iff_lt.mp hh)

def clock : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | n+1 =>
      let (k,t) := clock n
      if t < w k then (k,t+1) else (k+1,0)

private lemma advance {l k : ℕ} (h : clock w l = (k,0)) (t : ℕ)
    (ht : t ≤ w k) : clock w (l+t) = (k,t) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [Nat.add_succ, clock, ih (by omega)]
    simp [show t < w k from ht]

lemma clock_start (k : ℕ) : clock w (start w k) = (k,0) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [start, clock, advance w ih (w k) le_rfl]
    simp

lemma offset {k t : ℕ} (h : t ≤ w k) : clock w (start w k+t) = (k,t) :=
  advance w (clock_start w k) t h

def sequence (u : ℕ → ℕ) := walk (fun i => u (clock w i).2)

lemma step (u : ℕ → ℕ) (i : ℕ) :
    sequence w u (i+1) = sequence w u i + u (clock w i).2 := rfl

lemma gap_eq (u : ℕ → ℕ) (i : ℕ) :
    gap (sequence w u) i = u (clock w i).2 := walk_gap _ i

theorem increasing {u : ℕ → ℕ} (h : ∀ i, 0 < u i) : StrictMono (sequence w u) :=
  walk_mono fun _ => h _

theorem returning (u : ℕ → ℕ) : returns (sequence w u) := by
  refine ⟨u 0, fun N => ⟨start w N, (start_mono w).id_le _, ?_⟩⟩
  rw [gap_eq, clock_start]

theorem controlled {u f : ℕ → ℕ} (hu : StrictMono u)
    (hl : ∀ i, u (i+1) ≤ u i + f (u i)) : control f (sequence w u) := by
  intro i
  rw [gap_eq, gap_eq, clock]
  generalize clock w i = x
  rcases x with ⟨k,t⟩
  by_cases ht : t < w k
  · simpa [ht] using hl t
  · simp [ht]
    exact (hu.monotone (Nat.zero_le t)).trans (Nat.le_add_right _ _)

lemma in_block (u : ℕ → ℕ) (k t : ℕ) (h : t ≤ w k+1) :
    sequence w u (start w k + t) = sequence w u (start w k) + walk u t := by
  induction t with
  | zero => simp [walk]
  | succ t ih =>
    rw [Nat.add_succ, step, ih (by omega),
      offset w (show t ≤ w k by omega), walk]
    exact Nat.add_assoc _ _ _

def grows : Prop := ∀ M : ℕ, ∃ K : ℕ, ∀ k ≥ K, M ≤ w k

theorem holes (hw : grows w) {u : ℕ → ℕ} (hu : StrictMono u) (hp : ∀ i, 0 < u i)
    (hH : ∀ M : ℕ, ∃ d : ℕ, ∀ i j : ℕ, i < j → d ≤ walk u j - walk u i →
      d + M < walk u j - walk u i) : ¬ HasBoundedGaps (D_A (range (sequence w u))) := by
  intro hs
  obtain ⟨M, hM⟩ := (natural_iff _).mpr hs
  obtain ⟨d,hd⟩ := hH M
  obtain ⟨I,hI⟩ := hw (d+M+1)
  obtain ⟨_,_,⟨i,rfl⟩,⟨j,rfl⟩,hlo,hlt,h1,h2⟩ := hM (sequence w u (start w I)) d
  have hc := increasing w hp
  have hi := hc.le_iff_le.mp hlo
  have hij := hc.lt_iff_lt.mp hlt
  obtain ⟨k,t,ht,he⟩ := locate w i
  have hk := starts_before w ht (hi.trans he.le)
  by_cases hj : start w k + w k + 1 ≤ j
  · have hb := hc.monotone hj
    rw [step, offset w (le_refl (w k))] at hb
    change sequence w u (start w k + w k) + u (w k) ≤ sequence w u j at hb
    have := hc.monotone (show i ≤ start w k+w k by omega)
    have hbig : d+M+1 ≤ u (w k) := (hI k hk).trans (hu.id_le _)
    omega
  · let s := j - start w k
    have hs' : j = start w k + s := by unfold s; omega
    rw [he, in_block w u k t (by omega), hs', in_block w u k s (by omega)] at h1 h2
    have hbad := hd t s (by omega) (by omega)
    omega

private lemma walk_expand {u : ℕ → ℕ} (hu : StrictMono u) {i t : ℕ}
    (h : t ≤ i) (m : ℕ) : walk u i + t*m ≤ walk u (i+m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_succ i m, show walk u (i+m+1) = walk u (i+m) + u (i+m) from rfl, Nat.mul_succ]
    have ht : t ≤ u (i+m) := (by omega : t ≤ i+m).trans (hu.id_le _)
    omega

private lemma expand {u : ℕ → ℕ} (hu : StrictMono u) (k s t : ℕ)
    (h : s+2*t ≤ w k+1) :
    sequence w u (start w k + s) + t*t ≤ sequence w u (start w k + (s+2*t)) := by
  rw [in_block w _ k s (by omega), in_block w _ _ _ h]
  have hw := walk_expand hu (show t ≤ s+t by omega) t
  rw [show s + t + t = s + 2*t by omega] at hw
  have := walk_le u (Nat.le_add_right s t)
  omega

lemma gain {u : ℕ → ℕ} (hu : StrictMono u) (hp : ∀ i, 0 < u i)
    (t K : ℕ) (hk : ∀ k ≥ K, 4*t ≤ w k) (i : ℕ) (hi : start w K ≤ i) :
    sequence w u i + t*t ≤ sequence w u (i+4*t) := by
  obtain ⟨k,s,hs,he⟩ := locate w i
  have hK := starts_before w hs (hi.trans he.le)
  have hc := (increasing w hp).monotone
  by_cases h : s + 2*t ≤ w k+1
  · have hb := expand w hu k s t h
    rw [← he] at hb
    exact hb.trans (hc (by omega))
  · have := hk (k+1) (by omega)
    have hb := expand w hu (k+1) 0 t (by omega)
    have h1 : i ≤ start w (k+1) + 0 := by rw [start]; omega
    have h2 : start w (k+1) + (0+2*t) ≤ i + 4*t := by rw [start]; omega
    exact (Nat.add_le_add_right (hc h1) _).trans (hb.trans (hc h2))

theorem sparse (hw : grows w) {u : ℕ → ℕ} (hu : StrictMono u) (hp : ∀ i, 0 < u i) :
    BanachZero (range (sequence w u)) := by
  intro K
  by_cases hk : K = 0
  · exact ⟨0, fun _ _ _ => by simp [hk]⟩
  let t := 8*K
  let P := 4*t
  obtain ⟨B,hB⟩ := hw P
  let J := start w B
  have ht : 0 < t := by unfold t; omega
  refine ⟨2*(K*(J+P)), fun N hN z => ?_⟩
  apply (Nat.mul_le_mul_left K
    (interval_bound (increasing w hp) (Nat.mul_pos ht ht) (gain w hu hp t B hB) z N)).trans
  change K*(J+P*(N/(t*t)+1)) ≤ N
  have hmul := Nat.mul_div_le N (t*t)
  have hid : 2*(K*(J+P*(N/(t*t)+1))) =
      2*(K*(J+P)) + t*t*(N/(t*t)) := by
    unfold P t
    ring
  omega

end Erdos332.Rise.Scheduled
