# The same threshold with divergent reciprocal sum and large counting function

Fix **any** nondecreasing unbounded function g from the naturals to the naturals. Call a strictly increasing sequence a, with a₀ = 0 and range A, admissible here if

* A has upper Banach density zero,
* for every sufficiently large N one has N < g(N) · |A ∩ [1,N]|,
* the partial sums of 1/aᵢ over i ≥ 1 tend to positive infinity.

The count and series both exclude zero. The initial zero is immaterial for recurrent differences. Each sequence is allowed to depend on g.

**Theorem.** For a nondecreasing function f from the naturals to the naturals, the following are equivalent.

1. The function f is bounded.
2. For every admissible a whose gaps hᵢ satisfy hᵢ₊₁ ≤ hᵢ + f(hᵢ), the recurrent differences D(A) have bounded gaps if and only if hᵢ ≤ K for infinitely many i, for some K.

Moreover for every g there is an admissible a with f constant 1, unbounded gaps and D(A) = ℤ.

## Proof

The forward implication follows from the first-passage argument in [RISE.md](RISE.md). For the converse use the strictly increasing positive steps u of its counterexample for the given unbounded f. They satisfy the desired upward-jump bound and their partial sums have arbitrarily long intervals without any positive differences.

Write block k as the list of gaps u₀,…,uᵣ, where r = r(k) is the largest integer at most k such that uᵣ ≤ b(k), with

> b(k) = max(u₀, min(⌊g(k)/2⌋, ⌊log₂ k⌋)).

Use log₂ 0 = 0 in this formula. The first step always qualifies. Each fixed index eventually qualifies in every block, so r(k) tends to infinity. Concatenate the blocks as the gaps of a. A return to u₀ never increases the gap. A distance starting in block k and crossing into the next block of starting positions includes uᵣ, which tends to infinity. Thus only within-block differences can recur, and the forbidden intervals persist. Every block contains u₀, so small gaps return.

For each fixed t ≥ 1 there is an index J beyond which all blocks have at least 4t gaps. Any 4t consecutive gaps there contain 2t successive terms in a single block. These contribute at least t² in total. Exactly as in [RISE.md](RISE.md), any interval of length N therefore contains at most J + 4t(⌊N/t²⌋+1) points. This proves zero upper Banach density even though a single finite block length may be used arbitrarily many times.

Block k starts no earlier than gap index k. Since b is nondecreasing, hᵢ ≤ b(i). Given sufficiently large N with 2u₀ ≤ g(N), let aₙ ≤ N < aₙ₊₁, n ≥ 1. We have n ≤ N, and thus

> N < aₙ₊₁ ≤ (n+1)b(N) ≤ n g(N).

Exactly n positive terms are at most N. Also, for k ≥ u₀,

> a(2ᵏ) ≤ 2ᵏ b(2ᵏ) ≤ 2ᵏ k.

Cauchy condensation gives divergence since 2ᵏ/a(2ᵏ) ≥ 1/k for those k. This proves the converse.

For the positive example run the identical schedule with uᵢ = i+1. Every positive integer now occurs as a single gap in all sufficiently late blocks. The density, counting and divergence proofs are unchanged. This gives both sides of the comparison under the same prescribed g.

## Lean map

The three new proof modules use the namespace Erdos332.Rise.Scheduled.

* [Scheduled332.lean](Scheduled332.lean) generalizes the copied-prefix walk to any schedule tending to infinity.
* [Frequency332.lean](Frequency332.lean) proves the counting and dyadic estimates in natural numbers.
* [Harmonic332.lean](Harmonic332.lean) uses Mathlib's real Cauchy condensation theorem. The statements are frequent_counterexample, frequent_threshold and frequent_positive.
* [Audit332.lean](Audit332.lean) expands the hypotheses, states the divergence as convergence to positive infinity and prints the axiom lists.
