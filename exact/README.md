# All differences from two power sequences

[Paper](EXACT.pdf) · [Lean proof](Exact.lean) · [Expanded checks](ExactAudit.lean) · [Reproduction](replay.py) · [Formal Conjectures question](../reference/332.lean.txt) · [CI workflow](../.github/workflows/exact.yml)

Take the ceilings of $t^c$ for $t≥1$ on the integers and on $β+αℤ$, with $1<c<2$, $α>0$ and arbitrary real $β$. The integers occurring infinitely often as differences are **all of ℤ for irrational α** and **only zero for rational α**. In the first case every signed lag is realized arbitrarily late in the same orientation, first grid minus second grid.

## What to check

| Claim | Scope | Where |
| --- | --- | --- |
| Theorem 1 | All exponents, steps and phases in the stated ranges | [Dichotomy](Exact.lean#L630), [rational proof](Exact.lean#L577), [irrational proof](Exact.lean#L563) |
| Cross pairs | Both times larger than any prescribed real cutoff | [Late pairs](Exact.lean#L494), [selection](Exact.lean#L398) |
| Sufficient condition for arbitrary sets | Containing the two tails forces every signed lag, even with arbitrary extra points | [All lags](Exact.lean#L543), [catalogue signature](Exact.lean#L645) |
| Main step | A failed rounding forces proximity to the integers. A finite difference with a nonintegral limit rules out simultaneous failures. | [Rounding test](Exact.lean#L155), [tuning](Exact.lean#L446), [limit](Exact.lean#L465) |
| Theorems 2 and 3 | Written estimates for incomplete data, with the growth threshold, an asymptotic count and an example removing infinitely many cubes | [Pages 3–9](EXACT.pdf#page=3) |

Page 2 proves the formalized result without the quantitative estimates. [Curves](../curves/README.md) gives width two for the unperturbed powers and a general theorem for curves with bounded errors. The exact conclusion here uses the ceiling rule. The examples on page 6 of the earlier paper explain why the same change would be invalid for arbitrary curves.

The omission criterion counts the values missing from each sampling separately. At step $√2$ and exponent $3/2$, missing at most a constant times $√X$ on arbitrarily large dyadic shells suffices for cofinitely many recurring differences. The same implication fails if the permitted number of omissions is multiplied by any factor tending to infinity. See pages 3 and 7 for the exact windows and quantifiers.

## Reproduce from the repository root

```sh
python3 -IBS exact/replay.py --checks-only
python3 -IBS exact/replay.py
```

The first command checks source inventories and finite examples without a Lean build. The second uses Lean 4.36.0, the pinned dependencies and the [reference definitions](../reference/332.lean.txt). It rebuilds Criterion, Curves, Exact and ExactAudit, checks the 28 axiom reports for the new theorems, requires type mismatches for 36 altered targets and runs fresh kernel replay, including imports. As a local alternative pass `--local-cache PATH` as described in the [root instructions](../README.md).

The written count and deletion threshold are separate from the formalized classification. The mathematical community determines whether the sufficient condition answers Erdős 332. Javi Lopez coordinated the work with computational support from Magnific. Astra (OpenAI Codex) developed the mathematical argument, manuscript, formal proofs and checks.
