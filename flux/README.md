# Component losses and recurring differences · Erdős 332

[Paper](FLUX.pdf) · [Expanded Lean targets](FluxAudit.lean) · [Rebuild](https://github.com/Javilop/erdos-332-syndetic-completeness/actions/workflows/flux.yml)

Fix a schedule before observing a subset of the natural numbers. On a prefix, draw an interval to the right of every mark and count how many connected components disappear at each enlargement. Cap these numbers at the ceiling of their maximum divided by L + 2m. One inequality compares the clipped sum and clipped sum of squares. Successful tests force bounded gaps in the recurring differences. The schedule can be fixed for a whole rectangle of shrinking targets before drawing either angle or making any edits.

## What changes at zero delay

The sample on page 3 is precisely the old [shrinking-target sample](../returns/RETURNS.pdf) at delay zero. The earlier two-list test fails on it. The new test works for **every divergent series of cubes** under the stated clock and monotonicity hypotheses, almost surely. The quantifiers matter. It does not work for every pair of angles. In particular the irrational diagonal has no positive recurring difference.

The unedited width 47 already has a direct proof. The main additional application allows arbitrary changes, even changes made after seeing the entire sample. For each positive integer m, cost below 16m still gives width 47m. In a compact deletion family at cost at most 24, every admissible finite record can be continued to erase any prescribed positive return. One fixed countable union of closed sets still certifies width 94 throughout. No countable cover by relatively closed pieces, each naming one common positive return, exists. As the [EPAD reviewer](https://erdosproblemaday.com/submission/xkqkny) observed, the width under edits also follows directly by combining the lower counts of Lemma 8 over a whole window and subtracting the single edit budget of Lemma 5. Page 20 spells this out. The obstruction in Theorem 10 concerns naming individual returns.

These results are offered for assessment of the sufficient-conditions question. They do not claim a community change of status or address the two-progression variant.

## Lean map

All declarations below are in the namespace `Erdos332`. The top-level question and its two definitions are compared with [the pinned Formal Conjectures source](../reference/332.lean.txt) by [verify.py](../verify.py).

| Result | Location |
| --- | --- |
| Page 1 in Lean, single inequality and canonical cap | [Good](Score.lean#L91), [Fixed](Score.lean#L155), [equivalent](Score.lean#L159) |
| One prescribed prefix per stage, no cap or radius inputs | [sufficient](Score.lean#L195), [f_sigma](Score.lean#L215), [subword](Score.lean#L227), [apply_plan](Score.lean#L272) |
| Finite statistics and arbitrary input | [Stage and Test](Flux.lean#L527), [width](Flux.lean#L580) |
| One charge per late edit | [sparse_change](Flux.lean#L708), [transfer](Flux.lean#L756) |
| Arbitrary primary times, arbitrary carriers, no delay | [all_weights](Flux.lean#L2381), [every_series](Flux.lean#L2394), [undelayed](Flux.lean#L2408) |
| Unscheduled application and pointwise limitation | [flux_application](Flux.lean#L2767), [diagonal](Flux.lean#L2493) |
| Sharp universal width for general carriers | [optimal_series](Flux.lean#L3304) |
| Cost-zero separation, countable union of closed tests, same differences | [contrast](Flux.lean#L3415), [f_sigma](Flux.lean#L3774), [subword](Flux.lean#L3806) |
| Scheduled target, robust product law, removing prescribed differences | [Schedule](Flux.lean#L3845), [apply_plan](Flux.lean#L3850), [moving_holes](Flux.lean#L3881) |
| Extending a prefix, Baire obstruction and compact-family application | [extension](Obstruction.lean#L103), [no_cover](Obstruction.lean#L173), [obstruction](Obstruction.lean#L196) |

The three proof modules reuse [Criterion.lean](../Criterion.lean) and pinned Mathlib. The original observation definitions and interval certificate from RETURNS are included in the first module. Membership in the sample, interval endpoints, costs, test and application are also checked in expanded form. The analytic proofs in Lean include the divergent direction. The convergent direction, effective search argument, comparison with an angle producing exactly the same recurring differences, and simultaneous separation from earlier tests on pages 14–19 are written arguments.

## Reproduction

Run from the root of this repository with Python 3, Git, the pinned Lean and Lake on PATH.

```sh
python3 -uIBS flux/replay.py --checks-only
python3 -uIBS flux/replay.py
```

The first command checks source hashes, statements and finite controls without network access. The second additionally checks the online reference, fetches the pinned dependencies, builds five modules in a fresh directory, checks 253 theorem axiom reports, requires all 54 deliberately altered targets to fail by type mismatch and uses leanchecker --fresh on the audit module, including the transitive closure of all proof imports. Use `--lean-only` to skip the finite controls. For an existing library cache in the format of the root verification script, add `--local-cache /path/to/cache`. No project object files are imported from the working tree.

Javi Lopez coordinated the project with support from Magnific. Astra (OpenAI Codex) developed the mathematics, proofs, writing and code. Manuscript CC BY 4.0.
