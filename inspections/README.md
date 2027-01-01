# Finite inspections for recurring differences

[Paper](INSPECTIONS.pdf) · [Lean statements](BarAudit.lean#L10-L97) · [Numerical criterion](BarDirect.lean#L53-L61) · [General criterion](BarSound.lean#L34-L50) · [Finite scanner](scanner.py) · [Public replay](https://github.com/Javilop/erdos-332-syndetic-completeness/actions/workflows/inspections.yml)

A proposed answer to the [main question of Erdős 332](../reference/332.lean.txt#L43-L57), subject to mathematical assessment. The first four pages stand on their own. The later progression variant is a separate question.

## One comparison on the given set

For each positive integer R, read the occupied sites below (4R²+2)³. For length t choose ordered disjoint pairs with gaps 1 through t, all left sites occupied and at least t. A full strip has all right sites occupied. Tolerance m means at least one right site in each run of m consecutive pairs is occupied.

* j is the first length up to R lacking a full strip.
* δ is the least tolerance up to R attainable by a strip of length R.
* Use R+1 for an empty search. Require **δ ≤ 4j²(4j²+1)** for every R.

This sufficient condition is upward closed. A failure is witnessed on a finite prefix. It uses no preselected set, program or width. The infinite condition cannot be established from one finite success.

If a full strip of length r is permanently missing, the comparison guarantees width 4r²(4r²+1). For every r there is a passing set with that exact least width. This optimality concerns the stated test. When all lengths occur, every integer recurs. The test is sufficient only. For instance, the multiples of 21 fail at R = 20.

A family of sets of upper Banach density zero passes for **every** binary switching sequence. No countable union of closed classes with a common width per class can cover the passing sets. This includes the classes in the [fixed-list test](../fixed/FIXED.pdf). The two tests are incomparable.

## General form

Every effectively closed sufficient hypothesis is covered by a single stopping table of positive, finite density tests. This also handles an effective Fσ hypothesis one row at a time. The table property depends only on the table. Checking arbitrary tables is Π¹₁-complete. The elementary comparison on page 1 requires no such check.

| Result | Main sources |
| --- | --- |
| Strips, comparison and finite dependence | [BarFinite](BarFinite.lean), [BarNumbers](BarNumbers.lean), [BarDirect](BarDirect.lean) |
| Attainment at every missing length | [BarLengthBound](BarLengthBound.lean), [BarExtreme](BarExtreme.lean), [BarOptimal](BarOptimal.lean) |
| All switches and absence of countable closed width covers | [BarLanes](BarLanes.lean), [BarEscape](BarEscape.lean), [BarQuiet](BarQuiet.lean), [BarStrong](BarStrong.lean) |
| Tests by positive counts, soundness and construction | [BarSample](BarSample.lean), [BarSound](BarSound.lean), [BarCompact](BarCompact.lean), [BarTable](BarTable.lean), [BarPrimitive](BarPrimitive.lean) |
| Effective hypotheses, computably enumerable inputs and common budgets | [BarClosed](BarClosed.lean), [BarExact](BarExact.lean), [BarDominance](BarDominance.lean), [BarPositive](BarPositive.lean) |
| Least pending tree and realization of exact ranks | [BarPending](BarPending.lean), [BarRank](BarRank.lean), [BarLower](BarLower.lean), [BarPool](BarPool.lean), [BarEquality](BarEquality.lean), [BarLength](BarLength.lean) |

`exactWidth A m` means width m works. Minimality also requires failure at all smaller positive widths. The lattice descriptions, the Banach density calculation, the rank ω example and the descriptive complexity consequences are written arguments. The Python scanner is an independent implementation. It is checked against exhaustive enumeration, without claiming verified extraction.

## Reproduction

From the repository root with Python 3.10+ and Lean 4.36.0, run

```sh
python3 -IBS inspections/scanner.py --test
python3 -IBS inspections/replay.py --checks-only
python3 -uIBS inspections/replay.py
```

The first command compares the dynamic program with literal enumeration in 122,865 small instances and 900 larger instances and checks the boundary examples. To reproduce the first equality on page 2, pass the occupied sites as JSON. Removing 8420 makes this radius fail.

```sh
echo '{"radius":20,"sites":[420,840,1260,1680,2100,2520,2940,3360,3780,4200,4620,5040,5460,5880,6300,6720,7140,7560,7980,8400,8420]}' | python3 -IBS inspections/scanner.py
```

The second command checks manifests, the two signatures and the scanner. The last rebuilds 87 local modules, including 36 new modules, audits 223 new theorem dependencies, requires rejection of 23 altered targets and runs fresh kernel replay. The optional `--local-cache PATH` reuses a compatible pinned Mathlib library cache while rebuilding all project sources. The public workflow fetches its own dependencies. [TeX source](INSPECTIONS.tex) builds with Tectonic.

Javi Lopez coordinated the project with support from Magnific. Mathematical development, proofs, writing and code by Astra (OpenAI Codex). [Article license CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
