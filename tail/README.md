# A density threshold for recurring differences

[Paper](TAIL.pdf) · [LaTeX](TAIL.tex) · [Lean statements](TailAudit.lean#L9-L87) · [Scanner](scanner.py) · [Public replay](https://github.com/Javilop/erdos-332-syndetic-completeness/actions/workflows/tail.yml)

The [review of fpe3zm](https://erdosproblemaday.com/submission/fpe3zm) asked what happens to [finite inspections](../inspections/INSPECTIONS.pdf) under finite changes and which positive-density sets pass. This paper addresses both questions. Whether this answers the [main question](../reference/332.lean.txt#L45-L60) remains open to assessment.

## Main result

At radius R, discard the first R sites in an interval of length N = (4R²+2)³. The scanner asks about ordered pairs at distances 1 through R, allowing some unoccupied right endpoints. Each failed round determines the tolerance in the next round. See page 1 for the rule.

* [Condition (1)](TailAnswer.lean#L14-L22) requires a fixed number of rounds to suffice for some translate at every sufficiently large radius. It implies bounded gaps, survives any finite edits and includes every set of positive upper Banach density as well as examples of density zero.
* For every k ≥ 2, at least N/2ᵏ points in the **whole interval** suffice for success there within k rounds, including equality. The threshold is sharp even on periodic sets. At depth two it is 1/4.
* The anchored version and the translated version have different costs. The anchored test is Σ⁰₂-complete. The translated test is Σ⁰₃-complete, a lower bound for any sufficient condition covering all sets of positive upper Banach density.
* Page 6 decides the original and modified two-round comparisons on ultimately periodic inputs. Page 9 separates sufficiency from necessity. With an arbitrary endpoint chosen for each radius, the same scanner gives an equivalence.

## Lean map

* [Moving start](TailTest.lean#L11-L16) · [Depth](TailDepth.lean#L34-L42) · [Greedy rule](TailGreedy.lean) · [Pinned signature](TailAnswer.lean#L14-L22)
* [Stability and complexity, including the reviewer's example](TailAudit.lean#L9-L27). Both 21ℕ and 21ℕ ∪ {1000,1001} fail at depth two and pass at depth three for every R ≥ 1002 with the moving start.
* [Finite thresholds and sharpness at one quarter](TailAudit.lean#L29-L55) · [Sufficiency, sparse example and strict inclusions](TailAudit.lean#L57-L70) · [Lower bound, obstruction and equivalence](TailAudit.lean#L72-L87).

Lean covers the finite density implication at every depth k ≥ 2. Sharpness beyond depth two, Propositions 2 and 4 and the Python implementation are separate from the formal proof.

## Reproduction

From the repository root, using the pinned toolchain for the last command, run

```sh
python3 -IBS tail/scanner.py --test
python3 -IBS tail/replay.py --checks-only
python3 -uIBS tail/replay.py
```

The replay checks 115 modules from source including 24 Tail modules, reports axioms for 169 declarations, tests 21 deliberately altered statements and runs a fresh kernel replay. Use `--local-cache PATH` with a matching Mathlib checkout and cache to avoid the fetch. The Python scanner is never used as a proof oracle.

Here is the reviewer's periodic example. The bits specify an initial word followed by a cycle repeated indefinitely, starting at index zero.

```sh
echo '{"prefix":"","cycle":"100000000000000000000"}' | python3 -IBS tail/scanner.py
```

For one finite calculation, supply `radius`, a list of occupied `sites` and optionally an `offset` and an exclusive `end`. Unlisted sites in that window are treated as empty.
