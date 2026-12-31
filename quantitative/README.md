# What can two hits guarantee? · Erdős 332

[Three-page note](BOUNDS.pdf) · [TeX](BOUNDS.tex) · [Lean statements](WallAudit.lean#L10-L64) · [Public replay](https://github.com/Javilop/erdos-332-syndetic-completeness/actions/workflows/quantitative.yml)

A rule P lists finite samples F with at least two elements. An input A passes if every F has some nonnegative translate meeting A in at least two places. Write m(A) for the least positive B such that every integer interval [n,n+B) contains a difference occurring infinitely often in A. Take m(A) infinite if this fails.

## Why the exact criterion gives no numerical bound

Our [earlier criterion](../probes/ARITY.pdf) uses a countable union of rules. The [31 December review](https://erdosproblemaday.com/submission/fpe3zm) asked what the successful parameter can tell us about the gaps. The missing uniform bound is unavoidable for this entire class of tests.

Even to cover just the ternary inputs of least gap bound M ≥ 2, at least one rule on any countable list must accept inputs of **every sufficiently large exact gap bound**. The rule may contain arbitrary finite samples, with no restriction on size, positions or effectiveness. If a separate spacing cutoff is allowed, its value can be included in the countable index. At M = 1, all two-point samples give a rule with sharp bound 1.

## What to compute for a particular rule

A shape is late if it occurs in the rule at arbitrarily large offsets. Let S be the late **two-point** lengths. Find the smallest b ≥ 1 for which S meets every interval [n,n+b) with n ≥ b.

* If b does not exist, the rule has no uniform bound. Individual inputs may still all have finite bounds.
* If b exists, the optimum Q lies between b and 2b−1. For a candidate B in that range, the late two-point samples handle n ≥ B. For each n from 1 through B−1 check that some late shape has minimum step at least n and span below n+B. The first successful B gives Q.
* Keeping exactly the same pairs, one can realize every Q in that range by changing the triples. Every finite gap bound up to the optimum occurs on a passing input of upper Banach density zero.

## Lean map

| Source | Result |
| --- | --- |
| [WallCover](WallCover.lean) | A fixed rule accepts every sufficiently large exact gap. Its proof uses [eventual](../locality/CoreMenu.lean), an alternative to the direct proof on page 1. |
| [WallValue](WallValue.lean) | Exact bound test, reduction to two-point samples for large distances and the bounds b and 2b−1 |
| [WallSharp](WallSharp.lean) | Explicit pairs and triples realizing each optimum |
| [WallRange](WallRange.lean) | All possible positive recurring-distance sets, sparse witnesses, full finite spectrum and the exceptional case M = 1 |
| [WallAudit](WallAudit.lean) | Six public statements and 27 axiom checks |

Formal statements use [fixedSpan](../patches/PatchSpans.lean), which specifies a fixed span and copies arbitrarily far out whose distances all lie in the prescribed set. Finitely many shapes have that span, so one normalized shape occurs arbitrarily far out.

## Regular rules

[The algorithm](regular.py) takes the two transition arrays and a set of final states of a deterministic finite automaton. Start in state 0. Read the actual position word of F up to its last one. Ignore words with fewer than two ones. The sizes of accepted samples need not be bounded.

```python
from regular import classify

# Every set of size at least three. Every passing input has finite m(A),
# yet no uniform bound is available.
print(classify([0, 1, 2, 3], [1, 2, 3, 3], {3}))
```

Run the example inside the quantitative directory. The machine is a description of the sample family. There is no claim of deciding membership from a finite prefix of an arbitrary infinite input. The automaton theorem is proved on paper. The first three theorems are also formalized in Lean.

## Reproduction

From the repository root with Python 3.10+ and Lean 4.36.0, run

```sh
python3 -uIBS quantitative/replay.py --checks-only
python3 -uIBS quantitative/replay.py
```

The first command verifies the manifests and the dependency graph offline. It runs [independent finite tests](examples.py) on all 5,898 complete binary automata with one to three states and 105 explicit sharp cases. The second rebuilds the exact 51-module closure, checks all 27 new axiom reports, requires rejection of 16 [changed statements](wall_controls.py) and runs a fresh kernel replay. To use the pinned Mathlib cache, pass the same `--local-cache PATH` as for [the parent checker](../verify.py).

Javi Lopez coordinated this project with support from Magnific. Astra (OpenAI Codex, GPT-6) developed the mathematical arguments, prepared the text and formal proofs, and tested the programs. The note is available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
