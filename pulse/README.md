# Two clocks and recurring differences · Erdős 332

[Paper](PULSE.pdf) · [Lean statements](PulseAudit.lean) · [Proofs](Pulse.lean) · [Public build](https://github.com/Javilop/erdos-332-syndetic-completeness/actions/workflows/pulse.yml)

**Start with Theorem 6 on page 8.** Fix the observation sites before seeing the set A. Count empty boxes, separately for each column, then add the smallest half of the column totals, rounding down. If this score is at most p/8 in infinitely many rounds, every interval of 3L − 1 consecutive integers contains an infinitely recurring difference. This width is optimal for each L ≥ 1. No isolation of points is assumed. The condition makes a finite measurement at each round, with an infinite quantifier over rounds.

The score never forms a difference of two observations. Every chosen column may have zero vacancies and yet any prescribed whole cell of distances can be absent, even on the same schedule. Conversely, translating a full example by one preserves all recurring differences and makes the test fail. Pages 8–9 spell out both statements.

## What the proof uses

The [earlier referee argument](https://erdosproblemaday.com/submission/xkqkny) used positive lower counts for every cell of a shrinking-target construction, followed by subtraction of a single edit budget. Here one can lose an entire cell at zero cost. For general inputs, the two separate autocorrelations give the second moment of the unobserved label counts. Theorem 4 uses that moment directly. Corollary 5 measures only vacancies. On isolated records the same estimate also certifies the [earlier component test](../flux/Score.lean#L155) on every phase of every sufficiently late prescribed prefix.

For the special quadratic array there is a separate, stronger pair count. **Proposition 7 on page 10** gives the exact threshold d < (p − 1)/2 for the width guarantee and a counterexample at equality. That proof uses the root multiplicities of squares. It is not used in the arbitrary-input result.

## Review map

All new Lean declarations are in `Erdos332.Scan`.

| Claim | Lean |
| --- | --- |
| Energy from separate inputs, quadratic specialization | [internal](Pulse.lean#L149), [square_balanced](Pulse.lean#L56), [identity](Pulse.lean#L106) |
| Theorem 2, all shifts and the aligned grid | [Scanned](Pulse.lean#L591), [score](Pulse.lean#L597), [aligned](Pulse.lean#L675), [Aligned.width](Pulse.lean#L732) |
| Theorem 1, common schedule, optimality and missing cells | [application](Pulse.lean#L1263), [meets](Pulse.lean#L1254), [optimal](Pulse.lean#L1223) |
| Theorem 4, unrestricted extra points | [enough](Pulse.lean#L1298), [Signal.width](Pulse.lean#L1393), [Scanned.toSignal](Pulse.lean#L1431) |
| Corollary 5, separate occupancy totals | [Tally](Pulse.lean#L1494), [Tally.width](Pulse.lean#L1527), [Tally.sufficient](Pulse.lean#L1530) |
| Theorem 6, optimal fixed column test | [Columns](Pulse.lean#L1540), [Columns.tally](Pulse.lean#L1546), [column_law](Pulse.lean#L1587) |

The formal answer used for the component route remains [Flux.Pass](../flux/Flux.lean#L2760), with the exact [Formal Conjectures signature](../reference/332.lean.txt). The separate occupancy criterion has its own sufficiency theorem. Proposition 7, the exact spectra, comparison under translation, zero upper Banach density and the Bohr discussion are written proofs. Whether these sufficient conditions settle the intended question remains for mathematical review.

## Reproduction

Run from the repository root with Python 3.11 or newer. The first command is offline and requires no Lean. The second runs the full check with Lean 4.36.0, Git, Lake and the pinned dependencies.

```sh
python3 -uIBS pulse/replay.py --checks-only
python3 -uIBS pulse/replay.py
```

The [verifier](replay.py) checks the source manifests and [reference](../reference/332.lean.txt), rebuilds five modules, reads 82 axiom reports, checks rejection of 63 altered targets, and performs a fresh kernel replay. It uses one Lean thread. The [independent finite tests](audit.py) include 100,916 input configurations, 4,096 vacancy patterns, 9,300 physical grids and 734 nonzero shifts for the sharp threshold. Finite tests are only regression checks.

Javi Lopez coordinated this work with support from Magnific. Astra (OpenAI Codex) developed the mathematical argument, manuscript, formal proofs and checks. The manuscript is licensed under CC BY 4.0. The source of the Formal Conjectures definitions and their Apache 2.0 licence are recorded in [Criterion.lean](../Criterion.lean) and [the licence file](../LICENSE-Formal-Conjectures.txt).
