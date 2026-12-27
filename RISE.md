# A sharp threshold for increases in successive gaps

Let A be the range of a strictly increasing sequence a of natural numbers. Write
gᵢ = aᵢ₊₁ − aᵢ and let D(A) be the set of signed differences with infinitely many representations.
Say that small gaps return if some K satisfies gᵢ ≤ K for arbitrarily large i.

[Stewart and Tijdeman, *On Infinite-Difference Sets* (1979), p. 897, opening paragraph](https://doi.org/10.4153/CJM-1979-085-6)
observed that this return condition is equivalent to D(A) containing at least
one positive integer. See also [the Erdős Problem a Day report, §4, (18)](https://erdosproblemaday.com/report/332),
which uses positive differences. We ask when the same condition implies bounded
gaps throughout D(A).

## Result

Let f be a nondecreasing function from the natural numbers to the natural numbers.
Consider all strictly increasing a satisfying the local bound

> gᵢ₊₁ ≤ gᵢ + f(gᵢ) for every i.

The following assertions are equivalent.

1. The function f is bounded.
2. For every such a, D(A) has bounded gaps if and only if small gaps return.
3. The same equivalence holds for every such a whose range has upper Banach density zero.

In particular, bounded upward jumps and returning small gaps form a sufficient
condition involving consecutive entries of A alone. Downward jumps can be arbitrary.
The equivalence is a uniform statement about all a controlled by f. When f is
unbounded, it supplies a counterexample for that particular f.

The condition applies to sets of zero upper Banach density with unbounded gaps.
For example, concatenate gap lists (1), (1,2), (1,2,3), and so on. Here f can be
constant 1, every positive integer recurs as a single gap, and D(A) is all of ℤ.
The density estimate below applies to this example as well.

## Why a constant bound suffices

If D(A) has bounded gaps it contains a positive d. Every pair at distance d
begins with a gap at most d, so small gaps return.

Conversely, suppose gᵢ₊₁ ≤ gᵢ + C and small gaps return with bound K.
If g is bounded by L, for any starting index i and target n ≥ 0 take the
first j > i with aⱼ ≥ aᵢ + n. Its distance from aᵢ belongs to [n,n+L].
For each fixed n some distance in this finite interval occurs infinitely often.

If g is unbounded, start at any sufficiently late i with gᵢ ≤ K. Take the
first j ≥ i with gⱼ ≥ n. Either j = i or gⱼ₋₁ < n. Thus gⱼ lies in
[n,n+K+C]. This works arbitrarily late. For every n a single gap value
in that interval therefore recurs infinitely often. Symmetry gives bounded
gaps for the signed difference set. This proves 1 implies 2, and 2 implies 3
by restriction.

## Counterexample for every unbounded f

Assume f is unbounded and nondecreasing. Choose c ≥ 1 with f(c) ≥ 1. Start a strictly
increasing list of positive steps u at u₀ = c. Given y = uᵢ, take R to be the
largest power of two at most f(y), and set

> uᵢ₊₁ = R (⌊y/R⌋ + 1).

This is the next multiple of R above y, so the increase is at most f(y).
For each fixed power of two H, every sufficiently late step is divisible
by H. Indeed f(uᵢ) eventually stays at least H, hence H divides every later R.

Let w₀ = 0 and wᵢ₊₁ = wᵢ + uᵢ. We first find arbitrarily long intervals
avoided by **every** positive difference wⱼ − wᵢ. Fix M ≥ 0 and choose
H = 2^(M+1) > M+1. Pick L such that H divides every uᵢ for i ≥ L.
Choose J so large that uⱼ at j = J is at least w_L + H + M + 2.
Let b be the least multiple of H strictly above w_J. The interval

> [b+1,b+1+M]

contains no multiple of H. Differences with i ≥ L are excluded.
For i < L and j ≤ J, the difference is at most w_J. For i < L and j > J,
the difference is at least w_J + u_J − w_L ≥ w_J + H + M + 2 > b+1+M.
This treats the finite initial segment as well as the divisible tail.

Define a by a₀ = 0 and concatenate the following lists as its gaps.

> (u₀), (u₀,u₁), (u₀,u₁,u₂), …

The jumps within a list obey the required bound. The jumps between lists
are downward or zero. The first step u₀ occurs infinitely often.
Every distance within a list is a difference of two w's. A distance starting
in list k and extending into the next list of starting positions includes
the last step uₖ of list k. Once k > b+1+M this step alone exceeds the
entire forbidden interval. Thus that interval has no recurrent differences.
Since M was arbitrary, D(A) has unbounded gaps.

## Uniform sparsity

The following argument applies to the copied lists for any strictly increasing
positive steps u. Fix an integer t ≥ 1. After the first J = (4t)(4t+1)/2
gap indices, any 4t consecutive gaps include 2t successive terms in a single
list. Either 2t terms remain in the current list or there is room for 2t
terms from the next one. Among these 2t terms the last t are at least t
each. Consequently aᵢ₊₄ₜ ≥ aᵢ + t² for every i ≥ J.

For an interval [z,z+N), begin at the first index r ≥ J with aᵣ ≥ z.
After 4t(⌊N/t²⌋+1) more indices the sequence has passed z+N.
The count in the interval is therefore at most

> J + 4t(⌊N/t²⌋+1).

The limsup of the maximum interval density is at most 4/t for each t,
hence zero. This disproves 3 for every unbounded f and proves the result.

## A stronger restriction on both sides

The same threshold survives two further requirements imposed at once.
The reciprocal sum of the positive elements must diverge, and the count
through N must eventually exceed N/g(N) for a prescribed nondecreasing
unbounded function g. See [the proof](FREQUENCY.md) and
[the Lean statements](Harmonic332.lean).

## Lean statement map

The Lean namespace is Erdos332.Rise. The source definitions of D_A and
HasBoundedGaps are those in [Criterion.lean](Criterion.lean).

* [Rise332.lean](Rise332.lean) proves necessity and sufficiency with a constant jump bound.
* [Ramp332.lean](Ramp332.lean) gives the divisible steps and holes in the full difference set.
* [Copies332.lean](Copies332.lean) proves control, return and persistence of holes.
* [Thin332.lean](Thin332.lean) gives the interval estimate and zero upper Banach density.
* [Threshold332.lean](Threshold332.lean) contains erdos_332_rise, unbounded_counterexample,
  threshold and positive_example. The statement of threshold is 1 iff 3.
  The implication from 1 to 2 uses iff_returns in Rise332.lean.
* [Audit332.lean](Audit332.lean) checks expanded statements and lists the axiom reports.

This result concerns a family defined by a bound on consecutive gaps.
It makes no claim to a classification of all sets by such a bound.
