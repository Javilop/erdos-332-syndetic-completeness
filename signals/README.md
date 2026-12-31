# Count statistics and the recurring difference problem

Proposed answer to the main question of [Erdős 332](https://www.erdosproblems.com/332). Mathematical acceptance of an answer to this open-ended question is a matter of judgment.

- [Main manuscript](SIGNALS.pdf) with [source](SIGNALS.tex). Theorem 2 is the unit-step formal result with a written extension to other step sizes. Corollary 7 on page 6 gives a short alternative using only single point exchanges. The example on pages 10–11 has effective, choice-independent observations even when its recurring set is undecidable.
- [Local synthesis by unweighted powers](WAVES.pdf) with [source](WAVES.tex). A separate analytic proof. A single enumeration of the elements as frequencies can reproduce every local target in the real Wiener unit ball at a fixed contrast if and only if the recurring differences have bounded gaps.
- [Public Lean statements](SignalAudit.lean#L10-L53) and [GitHub Actions](https://github.com/Javilop/erdos-332-syndetic-completeness/actions/workflows/signals.yml).

## What the graph reads

For a sample of size L use the sum E(h) of the squared counts in all sliding windows of length h. The input is E(L), E(L+1), and the sum of E(h) over h from 1 to L. The resulting height U and cost V are given on page 1. Samples must satisfy E(L+1) − E(L) ≤ 2L.

Given a positive M, ask whether for every N there is a finite path of samples of size greater than N, from height zero to height at least N, increasing by at most one per step, with 1 + V ≤ M² throughout. The least such M is exactly the least width of a signed half-open interval guaranteed to hit the recurring set. The test never requests a particular pair or a particular difference in a sample. Its proof reconstructs the first two moments of a short-distance distribution. The quantifiers over sample floors and witnesses remain essential. There is no general finite decision procedure here.

## Formal scope

| Claim | File |
| --- | --- |
| Signed recurring set and bounded gaps, copied from the pinned Formal Conjectures declaration | [Criterion](../Criterion.lean#L18-L24) |
| Sliding window counts, square sum and boundary identities | [SignalWindows](SignalWindows.lean) and [SignalEnergies](SignalEnergies.lean) |
| Graph vertices, increasing steps and reachability | [SignalPaths](SignalPaths.lean#L9-L32) |
| Exact width, sufficient direction and path length bound | [SignalSharp](SignalSharp.lean) |
| All rational thresholds for 1 + V and exact optimality at the least width | [SignalValue](SignalValue.lean) |
| Deduction of width four from the uniform observations and spacing | [SignalBlind](SignalBlind.lean) |

Theorems 1 and 6, Corollaries 7 and 8, the extension of Theorem 2 to arbitrary step sizes, the coding construction of Proposition 9 and the analytic note are written proofs. The Lean proof of Theorem 2 covers all inputs at step one, including sets with no finite bound. All divisions in that statement are cleared using positivity of the sample size and denominator.

## Replay

From the repository root with the pinned Lean 4.36.0 on PATH and Python 3.10 or later, run

```sh
python3 -IBS signals/independent.py
python3 -uIBS signals/replay.py
```

The second command fetches the pinned reference and Mathlib dependencies in an isolated temporary directory. It builds 14 modules from source, including Criterion, checks 64 new axiom reports, rejects 19 altered statements with the proofs left intact and runs a fresh kernel replay. The first command uses only the Python standard library. It checks 24,479 count identities, 4,095 finite patterns, 762 path optimizations, 63,426 single point exchanges, 22,311 admissible edges and 273 examples of the hidden-tail certificates. These are finite checks.

The smaller command `python3 -IBS signals/replay.py --checks-only` checks the manifests and declarations offline. The root verifier alone does not compile this directory.

Javi Lopez coordinated this project with support from Magnific. Astra (OpenAI Codex) developed the mathematical arguments, Lean proofs, software and exposition. Both articles and their LaTeX sources are [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
