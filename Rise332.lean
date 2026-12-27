import Results
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-!
# An exact criterion under a bound on upward jumps of successive gaps

If g i = a(i+1) - a(i) for a strictly increasing sequence, a bounded
upward jump size makes recurrence of small gaps both necessary and
sufficient. No lower bound on the downward jumps is required.
-/

namespace Erdos332.Rise

open Set
open scoped Classical

def gap (a : ℕ → ℕ) (i : ℕ) := a (i + 1) - a i

def returns (a : ℕ → ℕ) : Prop :=
  ∃ K : ℕ, ∀ N : ℕ, ∃ i ≥ N, gap a i ≤ K

def control (f a : ℕ → ℕ) : Prop :=
  ∀ i, gap a (i + 1) ≤ gap a i + f (gap a i)

theorem necessary {a : ℕ → ℕ} (ha : StrictMono a)
    (h : HasBoundedGaps (D_A (range a))) : returns a := by
  obtain ⟨K, hK⟩ := (natural_iff _).mpr h
  refine ⟨K, fun N => ?_⟩
  obtain ⟨_, _, ⟨i, rfl⟩, ⟨j, rfl⟩, hi, hij, _, hlim⟩ := hK (a N) 0
  have he := ha.lt_iff_lt.mp hij
  have hu := ha.monotone (show i + 1 ≤ j by omega)
  exact ⟨i, ha.le_iff_le.mp hi, by unfold gap; omega⟩

private lemma first_cross (g : ℕ → ℕ) (idx target : ℕ)
    (h : ∃ t, idx ≤ t ∧ target ≤ g t) :
    ∃ i, idx ≤ i ∧ target ≤ g i ∧ (i = idx ∨ ∃ j, idx ≤ j ∧ i = j+1 ∧ g j < target) := by
  have h₀ := Nat.find_spec h
  refine ⟨Nat.find h, h₀.1, h₀.2, ?_⟩
  by_cases he : Nat.find h = idx
  · exact Or.inl he
  · have hj : idx ≤ Nat.find h - 1 := by omega
    exact Or.inr ⟨_, hj, by omega, lt_of_not_ge fun hge =>
      Nat.find_min h (show Nat.find h - 1 < Nat.find h by omega) ⟨hj, hge⟩⟩

theorem sufficient {a : ℕ → ℕ} (ha : StrictMono a)
    (hr : returns a) {C : ℕ} (hc : ∀ i, gap a (i+1) ≤ gap a i + C) :
    HasBoundedGaps (D_A (range a)) := by
  apply (natural_iff _).mp
  by_cases hb : ∃ L, ∀ i, gap a i ≤ L
  · obtain ⟨L, hL⟩ := hb
    refine ⟨L, fun N n => ?_⟩
    have hex : ∃ t, N+1 ≤ t ∧ a N + n ≤ a t := by
      refine ⟨N+1+a N+n, by omega, ?_⟩
      exact le_trans (by omega : a N + n ≤ N+1+a N+n) (ha.id_le _)
    obtain ⟨i, hi, hit, hprev⟩ := first_cross a (N+1) (a N+n) hex
    refine ⟨a N, a i, mem_range_self _, mem_range_self _, ha.id_le _,
      ha (show N < i from hi), by omega, ?_⟩
    rcases hprev with rfl | ⟨j, _, rfl, hj⟩
    · have h := hL N
      unfold gap at h
      omega
    · have h := hL j
      unfold gap at h
      omega
  · obtain ⟨K, hK⟩ := hr
    refine ⟨K+C, fun N n => ?_⟩
    obtain ⟨k, hk, hlow⟩ := hK N
    have hex : ∃ t, k ≤ t ∧ n ≤ gap a t := by
      by_contra hn
      apply hb
      refine ⟨a k + n, fun t => ?_⟩
      by_cases h : k ≤ t
      · have : ¬ n ≤ gap a t := fun ht => hn ⟨t, h, ht⟩
        omega
      · have : a (t+1) ≤ a k := ha.monotone (by omega)
        unfold gap
        omega
    obtain ⟨i, hi, hit, hprev⟩ := first_cross (gap a) k n hex
    refine ⟨a i, a (i+1), mem_range_self _, mem_range_self _,
      (hk.trans hi).trans (ha.id_le _), ha (Nat.lt_succ_self _), hit, ?_⟩
    change gap a i ≤ n+(K+C)
    rcases hprev with rfl | ⟨j, _, rfl, hj⟩
    · omega
    · have h := hc j
      omega

theorem iff_returns {a : ℕ → ℕ} (ha : StrictMono a) {C : ℕ}
    (hc : ∀ i, gap a (i+1) ≤ gap a i + C) :
    HasBoundedGaps (D_A (range a)) ↔ returns a :=
  ⟨necessary ha, fun hr => sufficient ha hr hc⟩

end Erdos332.Rise
