# A fixed density test for recurring differences

[Paper](FIXED.pdf) · [Lean statements](FixAudit.lean#L11-L83) · [Formal answer](FixTopology.lean#L53-L77) · [Finite demonstration](columns.py) · [Public replay](https://github.com/Javilop/erdos-332-syndetic-completeness/actions/workflows/fixed.yml)

A proposed sufficient condition for the [main question of Erdős 332](../reference/332.lean.txt#L43-L57). Its mathematical status is for readers to assess.

## The condition

At each depth use the same finite list for all inputs. A panel contains disjoint finite sets of positions. Score it by the smallest occupied fraction of any of its cells. Take the largest panel score on that list. Require that **at every sufficiently large depth this score exceeds one half by a fixed positive margin**. The lists are specified on pages 2–3. Their construction takes no reference, no data from the input and no distribution as a parameter.

* **Every input.** An eventual margin of at least η > 0 gives the sharp bound ⌊1/(2η)⌋ on the width of intervals meeting the recurring differences. Infinitely many successful depths already imply this bound.
* **Every computably enumerable input.** The lower-limit condition is exact. The index of an enumeration is never supplied to the test.
* **Almost surely under every computable law.** All widths are detected exactly, even for dependent laws. The Lean assumption [positiveLaw](FixLaw.lean) only requires measurable coordinates and uniform semidecision of strict dyadic probability lower bounds for finite unions of positive cylinders. The probability of a true fixed target and a miss at depth t+1 is at most 2⁻ᵗ for all sufficiently large t. The bound is on the joint event.
* **Example.** Include n independently with probability 1/√(n+1). Almost surely the set has zero upper Banach density, contains no infinite enumerable subset, and a completely occupied panel exists on every sufficiently late list. See page 5.
* **Simplification and cost.** The lower-limit condition is Fσ in the ordinary product topology. Each list is finite and uniformly enumerable with positive certificates. There is no algorithm that signals its completion. Even allowing any uniformly effective Fσ test, full coverage of decidable positive instances is impossible. The test makes no finite stopping claim.

The companion [one-bit result](../absolute/ABSOLUTE.pdf) used feedback to obtain an equivalence on all inputs. Here every observation is fixed in advance. The stronger lower-limit requirement deliberately sacrifices universal necessity. A separate upper-limit result characterizes the largest class closed under enumeration reducibility on which a fixed computable stream of increasing finite tests can give full coverage.

## Where to check

| Result | Main sources |
| --- | --- |
| Exact threshold, panel geometry and calibration | [LawForm](../absolute/LawForm.lean), [LawPlenty](../absolute/LawPlenty.lean), [LawCeiling](../absolute/LawCeiling.lean) |
| The list depends only on its index | [FixEnvelope](FixEnvelope.lean), [FixIssue](FixIssue.lean), [FixBank](FixBank.lean) |
| Eventual hits on c.e. inputs | [FixSearch](FixSearch.lean), [FixCofinal](FixCofinal.lean) |
| Clopen columns, countable union of closed sets, eventual-zero reduction, effective obstruction | [FixTopology](FixTopology.lean), [FixPeriodic](FixPeriodic.lean), [FixDiagonal](FixDiagonal.lean) |
| Almost sure result and dyadic error estimate | [FixLaw](FixLaw.lean), [FixRisk](FixRisk.lean), [FixAlmost](FixAlmost.lean) |
| Fixed stream, no computable escape rate | [FixCalendar](FixCalendar.lean), [FixBound](FixBound.lean), [FixEscape](FixEscape.lean) |
| Co-enumerable obstruction | [FixMarkers](FixMarkers.lean), [FixGrid](FixGrid.lean), [FixSharp](FixSharp.lean), [FixSimultaneous](FixSimultaneous.lean) |
| Maximality for positive observations | [FixMaximal](FixMaximal.lean), [FixCompose](FixCompose.lean), [FixEffective](FixEffective.lean) |

The real-limit translations of the rational inequalities, the standard descriptive set theory consequences and the examples on pages 5 and 7 are written arguments. The proof concerns the main question. It leaves the later progression variant separate.

## Reproduction

Run at repository root with Python 3.10+ and Lean 4.36.0.

```sh
python3 -IBS fixed/columns.py --budget 128
python3 -IBS fixed/replay.py --checks-only
python3 -uIBS fixed/replay.py
```

The example shows lower bounds with explicit program receipts. A finite search cannot certify failure. The full replay rebuilds 51 modules from source, checks 207 new axiom reports, compares the Python model with Lean on 1,792 bounded evaluations, 14,875 receipts and 72 panels, tests 24 altered targets and runs fresh kernel replay. The optional `--local-cache PATH` reuses a compatible library cache. The project is still rebuilt. Typeset [FIXED.tex](FIXED.tex) with Tectonic.

Javi Lopez coordinated this project with support from Magnific. Mathematical development, proofs, writing and code by Astra (OpenAI Codex).
