import Scheduled332

/-!
# A counterexample with an arbitrarily high eventual counting lower bound

Given any nondecreasing unbounded gauge g, use the longest affordable
prefix of u in block k. Its last gap is at most the maximum of the
first gap and min (g k / 2) (log₂ k). This bounds the number of positive
terms up to N from below. The dyadic bound will give harmonic divergence.
-/

namespace Erdos332.Rise.Scheduled

open Set
open scoped Classical

def budget (u g : ℕ → ℕ) (k : ℕ) := max (u 0) (min (g k / 2) (Nat.log 2 k))

lemma budget_mono (u : ℕ → ℕ) {g : ℕ → ℕ} (hg : Monotone g) : Monotone (budget u g) := by
  intro i j hij
  exact max_le_max le_rfl (min_le_min (Nat.div_le_div_right (hg hij)) (Nat.log_mono_right hij))

def schedule (u g : ℕ → ℕ) (k : ℕ) :=
  Nat.findGreatest (fun t => u t ≤ budget u g k) k

lemma affordable (u g : ℕ → ℕ) (k : ℕ) : u (schedule u g k) ≤ budget u g k :=
  Nat.findGreatest_spec (P := fun t => u t ≤ budget u g k) (Nat.zero_le k) (le_max_left _ _)

lemma grows_schedule (u : ℕ → ℕ) {g : ℕ → ℕ} (hg : Monotone g) (hG : Unbounded g) :
    grows (schedule u g) := by
  intro M
  obtain ⟨j,hj⟩ := hG (2 * u M)
  refine ⟨max M (max j (2^u M)), fun k hk => ?_⟩
  apply Nat.le_findGreatest (P := fun t => u t ≤ budget u g k) (by omega : M ≤ k)
  apply le_max_of_le_right
  have hd := hj.trans (hg (show j ≤ k by omega))
  exact le_min (by omega) (Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega))

lemma safe {u g : ℕ → ℕ} (hu : StrictMono u) (hg : Monotone g) (i : ℕ) :
    gap (sequence (schedule u g) u) i ≤ budget u g i := by
  obtain ⟨k,t,ht,rfl⟩ := locate (schedule u g) i
  have hk := ((start_mono (schedule u g)).id_le k).trans (Nat.le_add_right _ t)
  rw [gap_eq, offset _ ht]
  exact ((hu.monotone ht).trans (affordable u g k)).trans (budget_mono u hg hk)

lemma total {a b : ℕ → ℕ} (h0 : a 0 = 0) (hb : Monotone b) (h : ∀ i, gap a i ≤ b i)
    (n N : ℕ) (hn : n ≤ N+1) : a n ≤ n * b N := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    have h₁ := ih (by omega)
    have h₂ := (h n).trans (hb (show n ≤ N by omega))
    unfold gap at h₂
    rw [Nat.succ_mul]
    omega

/-- Count positive entries only. Even after excluding the initial zero
the strict inequality holds at every sufficiently large N. -/
theorem frequent {u g a : ℕ → ℕ} (hg : Monotone g) (hG : Unbounded g)
    (ha : StrictMono a) (h0 : a 0 = 0) (h : ∀ i, gap a i ≤ budget u g i) :
    ∃ B, ∀ N ≥ B, N < (range a ∩ Icc 1 N).ncard * g N := by
  obtain ⟨j,hj⟩ := hG (2 * u 0)
  refine ⟨max j (a 1), fun N hN => ?_⟩
  have hex : ∃ n : ℕ, N < a (n+1) := ⟨N, ha.id_le _⟩
  let n := Nat.find hex
  have hhi : N < a (n+1) := Nat.find_spec hex
  have hn : 1 ≤ n := by
    by_contra hn
    rw [show n = 0 by omega] at hhi
    exact (not_lt_of_ge ((le_max_right _ _).trans hN)) hhi
  have hlo : a n ≤ N := by
    have := Nat.find_min hex (show n-1 < n by omega)
    rwa [Nat.sub_add_cancel hn, not_lt] at this
  have hcount : n ≤ (range a ∩ Icc 1 N).ncard := by
    have hs : a '' Icc 1 n ⊆ range a ∩ Icc 1 N := by
      rintro _ ⟨i,hi,rfl⟩
      exact ⟨mem_range_self _, (hi.1.trans (ha.id_le i)), (ha.monotone hi.2).trans hlo⟩
    have hc := Set.ncard_le_ncard hs ((finite_Icc _ _).inter_of_right _)
    rw [Set.ncard_image_of_injective _ ha.injective, ← Finset.coe_Icc, ncard_coe_finset,
      Nat.card_Icc, Nat.add_sub_cancel] at hc
    exact hc
  have hd := hj.trans (hg (show j ≤ N by omega))
  have hb : 2 * budget u g N ≤ g N := by unfold budget; omega
  have hi : n ≤ N := (ha.id_le _).trans hlo
  calc N < a (n+1) := hhi
       _ ≤ (n+1) * budget u g N := total h0 (budget_mono u hg) h _ _ (by omega)
       _ ≤ n*2 * budget u g N := Nat.mul_le_mul_right _ (by omega)
       _ = n * (2 * budget u g N) := Nat.mul_assoc _ _ _
       _ ≤ _ := Nat.mul_le_mul hcount hb

theorem dyadic {u g a : ℕ → ℕ} (hg : Monotone g)
    (h0 : a 0 = 0) (h : ∀ i, gap a i ≤ budget u g i) :
    ∀ k ≥ u 0, a (2^k) ≤ 2^k * k := by
  intro k hk
  apply (total h0 (budget_mono u hg) h (2^k) (2^k) (Nat.le_succ _)).trans
  apply Nat.mul_le_mul_left
  unfold budget
  rw [Nat.log_pow (by decide : 1 < 2)]
  exact max_le hk (min_le_right _ _)

/-- Arithmetic version, with the dyadic bound exposed. -/
theorem counterexample {f g : ℕ → ℕ} (hf : Monotone f) (hu : Unbounded f)
    (hg : Monotone g) (hG : Unbounded g) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ a 0 = 0 ∧ control f a ∧ returns a ∧
      BanachZero (range a) ∧ ¬ HasBoundedGaps (D_A (range a)) ∧
      (∃ B, ∀ N ≥ B, N < (range a ∩ Icc 1 N).ncard * g N) ∧
      (∃ J, ∀ k ≥ J, a (2^k) ≤ 2^k * k) := by
  obtain ⟨j,hj⟩ := hu 1
  let c := j+1
  have hc : 0 < c := Nat.succ_pos _
  have hf' : 0 < f c := hj.trans (hf (Nat.le_succ j))
  let u := ramp f c
  have hm : StrictMono u := ramp_mono _ _
  have hp : ∀ i, 0 < u i := fun i => hc.trans_le (hm.monotone (Nat.zero_le i))
  let w := schedule u g
  have hw : grows w := grows_schedule u hg hG
  exact ⟨sequence w u, increasing w hp, rfl, controlled w hm (ramp_law hf hf'), returning w _,
    sparse w hw hm hp, holes w hw hm hp (ramp_holes hf hu hc),
    frequent hg hG (increasing w hp) rfl (safe hm hg), u 0, dyadic hg rfl (safe hm hg)⟩

end Erdos332.Rise.Scheduled
