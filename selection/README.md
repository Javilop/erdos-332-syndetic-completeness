# Selecting a sufficient condition from finite prefixes · Erdős 332

[Formal statements](SelectAudit.lean#L8-L66) · [Written argument](../quotas/SELECT.pdf) · [Classification](../quotas/QUOTAS.pdf) · [Public replay](https://github.com/Javilop/erdos-332-syndetic-completeness/actions/workflows/selection.yml)

For a set A of natural numbers let D(A) contain the signed integers with infinitely many representations as differences in A. Call A good if D(A) has bounded gaps. How much information does it take to select a sufficient sampling rule for A? We give a sharp answer in the model below. The interpretation of the original open-ended question remains a matter for review.

## The positive result

One algorithm reads finite prefixes of the membership bits of any infinite A. It makes guesses for an increasing list e. Every coordinate eventually stabilizes, and the limiting list lies in A. There is no prescribed time at which a guess is known to be final. The algorithm takes no proposed width and no information about which differences recur.

Every set B occupying a strict lower majority of the list has **D(A) ⊆ D(B)**. This still holds if each prefix is translated independently before measuring. With position errors in [0,b], a width bound m for A gives m+2b for B. See [theorems 1–7 in the audit](SelectAudit.lean#L8-L37).

A single quota, for example 3n/4 up to sublinear loss on prefixes of the list, therefore suffices for all B exactly when A is good. Its soundness is given separately by [the capacity test](../quotas/QuotaBase.lean) on the list. The [width test and simultaneous version](SelectAudit.lean#L39-L56) also work for the same selection algorithm. For an application on a reference list fixed before any input is given, see [pages 6–7 of the main paper](../quotas/QUOTAS.pdf).

## The obstruction

Allow a countable family of methods for choosing lists. Assume only that on good inputs, each entry of each list is fixed by some finite initial segment of the input. Its length may depend on the input, method and entry. For any such family there are B ⊆ A with

- D(A) equal to all the integers,
- D(B) equal to {0},
- the deletion of A ∖ B invisible up to sublinear error on every selected list, uniformly in the shift for any fixed tolerance.

The choices are made on A and frozen. B meets every lower quota of this kind that A meets, even if the quota, the allowed shifts at each length and the tolerance are chosen with full knowledge of A. This is a one-way implication. Thus no such family covers the good domain. One pointwise limit does. See [the counterexample and the selection theorem](SelectAudit.lean#L58-L66).

This result concerns lower quotas **with sublinear slack**. Requiring every sampled site to be occupied with no slack would allow simply listing A. The result also leaves open a finite decision of membership in restricted classes. It supplies no finite decision on arbitrary sets.

## Correspondence with the paper

The formal algorithm is a variant of the sparse construction on page 7 of SELECT. It takes one pair at a time. The pairing function schedules each positive distance infinitely often in phases that dominate the preceding sample. Each trial looks for the earliest match in the remaining input. On failure it tries the next two available sites. The finite code uses temporary default coordinates if it runs out of input. The first coordinates can change as a longer prefix arrives, as checked by [revision_example](SelectAudit.lean#L16-L18). The limit specification uses classical existence only to state which choice ultimately wins.

For the counterexample, the formal construction completes temporary prefixes by arithmetic progressions of increasing step, then deletes only the second point of each marked pair. The temporary inputs stay good. The retained set has gaps tending to infinity. This gives the conclusion of page 4 with a different construction.

| Files | Scope |
|---|---|
| [Scan](SelectScan.lean), [Slot](SelectSlot.lean), [Stream](SelectStream.lean) | Finite probes, locality, convergence, increasing spacing and any prescribed growth floor |
| [Force](SelectForce.lean), [Width](SelectWidth.lean) | Signed inclusion, shifts, width, the proposed answer and arbitrary monotone goals |
| [Fence](SelectFence.lean), [Fusion](SelectFusion.lean), [Limit](SelectLimit.lean) | Good extensions and the two limiting inputs |
| [Loss](SelectLoss.lean), [Barrier](SelectBarrier.lean) | Uniform bound on the invisible sites and the continuity obstruction |

The assertions about general shapes, arbitrarily slow revision budgets, the construction given a known bound, upper Banach density as a limit and the sharp numerical examples in SELECT are written results. The [Python program](../quotas/sampler.py) implements the paper's passes. Its output is separate from the Lean code.

## Reproduction

From the repository root with Lean 4.36.0 on PATH and Python 3.10 or later, run

```sh
python3 -IBS selection/replay.py --checks-only
python3 -uIBS selection/replay.py
```

The first command checks source inventories and the pinned question. The second rebuilds 31 modules from source, checks 91 new theorem axiom reports, tries 21 changed targets with proofs held fixed, and runs `leanchecker --fresh` on SelectAudit. The previous quota suite has its own [replay](../quotas/README.md). Offline builds use `--local-cache` as in the repository guide.

Javi Lopez coordinated this project with support from Magnific. Astra (OpenAI Codex) developed the mathematical arguments, Lean proofs, text and programs. Manuscripts and their TeX sources are CC BY 4.0.
