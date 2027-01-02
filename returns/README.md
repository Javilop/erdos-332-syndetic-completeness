# Recurring differences from shrinking targets

[Paper](RETURNS.pdf) · [Lean statement](ReturnAnswer.lean#L69) · [Independent target checks](ReturnAudit.lean) · [Public replay](https://github.com/Javilop/erdos-332-syndetic-completeness/actions/workflows/returns.yml)

This applies the [existing two-list condition](../interlock/MeshAnswer.lean) to a family defined by rotations. The answer predicate, merge rule, notion of recurring difference and signed width are unchanged. The question asks for sufficient conditions. Assessment of scope remains a matter for the mathematical community.

## A concrete case

Take the times 2, 9, 730, … by cubing and adding one. At those times retain simultaneous returns of the linear and quadratic phases of α to zero. At ordinary times retain returns of the β rotation to zero when the quadratic phase of α is in (7/16, 9/16). Use radius 1/(8∛((j+2)log(j+2))) at stage j, from 0, throughout that sampling interval. Also record each retained sampled return after h steps. See [the definitions](ReturnModel.lean) or page 1.

For almost every pair with 1/500 < α < 1/499 and 0 < β < 1, every fixed-length interval sufficiently far out contains at most three marks. For the same parameters all delays have recurring differences of width at most 47.

| Delay h | Original two-list condition | What the proof guarantees |
| --- | --- | --- |
| 0 | Fails at every budget | Exact least width 47 |
| 1 through 23 | Fails at every budget | Width at most 47 |
| 24 and above | Passes exactly at budgets C ≥ h | Width at most min(47, h) |

These are different thresholds. The delay of 24 is sharp **for the rule**. It is not claimed to be the least width of the delayed spectrum.

## What is checked

* [The direct proof](ReturnDirect.lean) uses phase sweeps and the [47-position bound](ReturnWindows.lean). It constructs the actual two lists at each step. [The shorter proof for h ≥ 300](ReturnTransfer.lean) avoids the large certificate.
* [The structural converse](ReturnCuts.lean) and [the budget obstruction](ReturnBudget.lean) apply to any two channels whose gaps grow without bound. [Signed offsets](ReturnJoint.lean) and [the spectrum](ReturnSpectrum.lean) enter the separate exact computation.
* [Integer upper proof](ReturnCycle.lean), [49 interval certificates](ReturnUpper.lean), [46 misses](ReturnLower.lean) and [two orders of addition](ReturnShear.lean) give the sharp phase constants. The [grid](ReturnGrid.lean) and [box visit](ReturnVisits.lean) need no quadratic equidistribution assumption.
* The theorem [family](ReturnAnswer.lean#L69) gives the conclusions on a dense Gδ set for **any** strictly increasing integer sampling times with gaps tending to infinity and **any** nonincreasing positive radii tending to zero. See [the Baire proof](ReturnGeneric.lean). The parameter band is part of the statement.
* The almost-sure series threshold, sweeps for the power law, distance counts and comparison with previous sufficient conditions are written proofs on pp. 7–13. Lean checks the deterministic implications from the specified phase events and proves the category version. No claim is made that Lean verifies these measure arguments.
* Stefan Creadore's [Cross differences lemma](https://github.com/Eldergenix/erdos-332/blob/main/paper/main.tex) already allows different blocks. It applies to each single step here. The succession of steps works with bounded lists even though his single-block sufficient condition fails at every bounded allowance. See [the corrected discussion](../interlock/INTERLOCK.pdf#page=12) and p. 10. Exact characterizations of syndeticity detect all positive examples by definition.

## Reproduction

Run in the repository root with Python 3.10+ and the pinned Lean toolchain.

```sh
python3 -uIBS returns/replay.py --checks-only
python3 -uIBS returns/replay.py
```

The first command verifies the manifests and [finite checks](audit.py). The rational collision-slope calculation does not use the Lean paths. It checks 16,215 and 17,296 slopes with multiplicity. The independent enumeration of 2,240 finite configurations uses the old greedy merge rule in both orientations. The graph generator [circles.py](circles.py) writes cycles.json in its working directory. Running [mk_cycles.py](mk_cycles.py) prints the corresponding Lean module. Both outputs are reproduced and checked byte for byte.

The full [workflow](../.github/workflows/returns.yml) builds 46 modules from source, including Criterion, 20 two-list modules and 25 here. It checks 184 named axiom reports, rejects 65 altered targets by type mismatch, and runs fresh kernel replay on ReturnAnswer and ReturnAudit. Mutation failures check that the statement bridge distinguishes the changes. They do not prove the changed assertions false. For an existing pinned dependency cache use `--local-cache /path/to/cache`. The [manuscript](RETURNS.tex) builds with Tectonic.

Javi Lopez coordinated the work with support from Magnific. Astra (OpenAI Codex, GPT-6) developed the mathematics, proof, manuscript and code. The manuscript is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The [Formal Conjectures definitions](../reference/332.lean.txt) are used under [Apache 2.0](../LICENSE-Formal-Conjectures.txt).
