# Two circles for integer Cantor sets

[10-page paper](RADIX.pdf) · [Lean targets](RadAudit.lean) · [Decision code](cantor.py) · [Public replay](https://github.com/Javilop/erdos-332-syndetic-completeness/actions/workflows/radix.yml)

Application of [ORBIT](../orbit/ORBIT.pdf) to [Erdős 332](https://erdosproblemaday.com/problem/332). The [review of sx98i4](https://erdosproblemaday.com/submission/sx98i4) confirmed the general graph equivalence and left the main question open. This supplement concerns what the graph can decide from independent input. Acceptance of a sufficient condition as a general answer requires mathematical judgment.

## Short review route

1. **Read pages 1–5.** The data are the radices and allowed digits. The classification uses no input about recurring differences. Both obstructions and positive certificates come from the scale costs of ordinary blocks. Page 5 applies the result to all fractional initial segments in factorial base. The sharp widths are 8 at 3/5 and 128 at 59/100, with infinite width at 1/2.
2. **Check the interfaces.** [RadBridge](RadBridge.lean) proves equality between finite expansions and ordinary digit constraints. [RadAudit](RadAudit.lean) restates the main result with infinite sets of ordered pairs and the integer interval endpoints from Formal Conjectures. The project pins [the exact FC file](../reference/332.lean.txt) and reuses its definitions in [Criterion](../Criterion.lean). No new answer constant is assumed.
3. **Run locally** from the repository root with Python 3.10+ and Lean 4.36.0. The light check needs only Python and no network. The full check is sequential. To use the offline cache described in the parent README add `--local-cache /path/to/cache`. For the Lean portion alone add `--lean-only`. The `--quick` flag compiles all 41 modules and checks 132 axiom reports, omitting the 21 negative controls and fresh kernel replay. CI runs all checks.

```sh
python3 -uIBS radix/replay.py --checks-only
python3 -uIBS radix/replay.py
```

## Proof map

| Result | Lean entry points |
| --- | --- |
| Ordinary block graph, pair of circles | [OrbScale.sharp and remove_cap](../orbit/OrbScale.lean), [RadTiles.squeeze](RadTiles.lean#L47), [RadTrace](RadTrace.lean), [RadPanel](RadPanel.lean) |
| Exact update (3) | [RadStep](RadStep.lean), [RadGap](RadGap.lean#L87). A Peak supplies the largest gap via an upper bound and a matching interval. The test is stated at every proposed width. |
| Mixed radix products and carries | [RadCantor](RadCantor.lean), [RadCarry](RadCarry.lean), [RadDigits](RadDigits.lean) |
| Theorem 1 and sharp widths | [RadDecision](RadDecision.lean), [RadExact](RadExact.lean), [RadCode](RadCode.lean#L49) |
| Executable periodic test | [RadCode.accepts_iff](RadCode.lean), [RadBridge.finite_certificate](RadBridge.lean#L46) |
| Factorial base | [RadInterval](RadInterval.lean), [RadRange](RadRange.lean), [RadFactorial.threshold](RadFactorial.lean#L28), [last failure](RadFactorial.lean#L57), [three explicit checks](RadFactorial.lean#L83) |
| Sufficient condition for arbitrary sets and exact transfer | [RadBridge](RadBridge.lean#L51), [RadLocal](RadLocal.lean) |
| Safe cuts, uniform bounds, decimal example | [RadUniform](RadUniform.lean), [RadDecimal](RadDecimal.lean) |

The general product and local transfer results allow arbitrary schedules. There is no finite decision algorithm on arbitrary infinite oracles. The periodic test is executable and certified in Lean. In the factorial family Lean proves the threshold for rational parameters and the exact recursive width given the two numerical inequalities selecting the last failure. The closed form in factorial notation and the real parameter extension are in the paper. The directed graph algorithm, density, descriptive complexity, implementation and timing are outside Lean.

## Reproducing numerical examples

Run `python3 -IBS radix/cantor.py` or use `periodic(prefix, period)` with masks of the form `(base, digits)`, lowest place first. A return value of `None` means unbounded. The routine `paths(masks, edges, start=0)` tests all infinite paths. Edges are adjacency lists in vertex order. A common width is the least one that works for every path. The width zero convention is used only for the empty family.

The finite checks compare both recurrences with direct circular differences on 32,258 extensions. They also cover 8,190 constant masks, 1,953 comparisons with the independent [ordinary-word scanner](../orbit/scanner.py), 576 two-state labelled graphs using test paths with short loops, and 1,560 factorial fractions (including unreduced pairs). These are regression tests. The mathematical proofs do not rely on sampling.

The code, mathematical development, proofs and writing are by Astra (OpenAI Codex). Javi Lopez coordinated the project with support from Magnific. The paper is CC BY 4.0. The reference definitions retain the upstream attribution and Apache 2.0 license.
