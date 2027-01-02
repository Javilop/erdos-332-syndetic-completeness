# Recurring differences on a common curve

[Paper](CURVES.pdf) · [Lean proof](Curves.lean) · [Expanded statements](CurvesAudit.lean) · [Reproduction](replay.py) · [CI workflow](../.github/workflows/curves.yml)

**Start with page 1.** Take the union of the ceilings of tᶜ at positive integers t and at t = β + αn ≥ 1 for integer n. For every 1 < c < 2 and every phase β the recurring differences have bounded gaps **if and only if** the positive step α is irrational. In the irrational case every two consecutive integers meet the recurring differences. Both conclusions include the entire parameter range.

The sufficient condition on an arbitrary set asks for one curve with derivative tending to infinity and second derivative tending to zero. Sample on the two grids at irrational relative step. Require a mark of the set in each interval [F(t), F(t)+B] at all late sample times. Any additional points are allowed. The guaranteed width is 2B. Page 2 gives the more general finite test used in the proof. Page 3 derives it from the curve without checking a single target lag.

| Statement | Formal proof |
| --- | --- |
| General finite test and the catalogue signature | [Fits](Curves.lean#L95), [signed width](Curves.lean#L158), [erdos_332](Curves.lean#L172) |
| Theorem 1 on page 1 | [derivatives](Curves.lean#L622), [one-sided observations](Curves.lean#L629), [fit](Curves.lean#L663), [width](Curves.lean#L667) and [converse](Curves.lean#L671) |
| Corollary 2 on page 1 | [set](Curves.lean#L492), [if and only if](Curves.lean#L529) and [width two](Curves.lean#L535) |
| Arbitrary bounded errors and changes of scale | [classification](Curves.lean#L483), [multiples](Curves.lean#L582) and [no fixed width](Curves.lean#L604) |

Theorem 1 and Corollary 2 are the principal claims. Their proofs do not use the subsequent comparisons. The rational obstruction in Lean bounds all positive recurring differences by B. The observation about a single output at coinciding times on page 3, the LP interpretation, sparsity, the endpoint example and pages 5–7 are written arguments. In particular page 5 excludes the two-progression test of [Formal Conjectures](../reference/332.lean.txt) for 4/3 < c < 2, and page 6 proves optimality. The assessment of what counts as an answer to [Erdős 332](https://erdosproblemaday.com/problem/332) remains open.

## Reproduce from the repository root

For the finite checks use Python 3.11 or later. For the full run use the pinned Lean 4.36.0 toolchain.

```sh
python3 -uIBS curves/replay.py --checks-only
python3 -uIBS curves/replay.py
```

The first command checks source hashes and runs exact arithmetic regressions, including a finite comparison of steps √2 and 7/5 for exponent 3/2 at phase 1/3. The second builds the three modules with one Lean thread, checks 43 axiom reports, rejects 57 edits of 15 expanded statements and runs a fresh kernel replay. The deliberately altered statements test the interface, not mathematical necessity. The only imported modules outside Mathlib are the local source files.

Javi Lopez coordinated the work with computational support from Magnific. Astra (OpenAI Codex) developed the mathematical argument, manuscript, formal proofs and checks. The paper is licensed under CC BY 4.0. The source of the Formal Conjectures definitions and Apache 2.0 licence are in [Criterion.lean](../Criterion.lean) and [the licence file](../LICENSE-Formal-Conjectures.txt).
