# Sharp lower fractions on a single list · Erdős 332

[Entry points](EraseAudit.lean#L9-L69) · [Written proof for general weights](../erasure/ERASURE.pdf) · [Rebuild with GitHub Actions](https://github.com/Javilop/erdos-332-syndetic-completeness/actions/workflows/thresholds.yml)

**Which hypothesis is weakened?** Positive upper Banach density of an input B can be replaced by a strict lower fraction on a list selected from a separate reference set A. The list itself can have zero upper Banach density and grow arbitrarily fast. All the tests on B count single sites. The threshold is sharp among **all** increasing lists in A.

For example, take the three-site reference below. Use its one prescribed list. Every B occupying a lower fraction of this list strictly above one third has syndetic recurring differences. For any proposed smaller fraction and any increasing list in that reference, there is a failing B drawn entirely from the list that exceeds the proposed fraction. The conclusion persists if each tested prefix is shifted separately and each requested site can be matched anywhere in a fixed forward interval. Arbitrarily long intervals in B let us align every finite prefix, so every thick B passes the moving test. To include every set of positive upper Banach density, use the zero-threshold reference and a shift for each prefix, as explained below.

## Reading the statements

Write D(B) for the signed integers with infinitely many representations as differences in B. Call B good if D(B) has bounded gaps. Fix any infinite reference A. For integers p ≥ 0 and q > 0, [above](EraseLower.lean) means that for some positive integer c, for every sufficiently long prefix of length n,

    (cp + 1)n ≤ cq · number of occupied sites in the prefix.

This is exactly liminf strictly above p/q. In [attainable](EraseLower.lean) we choose an increasing list from A before quantifying over B. There is no assumption that B lies in A.

* [Classification](EraseAudit.lean#L9-L19). For every integer k ≥ 0 with kp < q and every thick set T of positive distances, A must contain arbitrarily late (k+1)-point configurations of bounded diameter whose positive pair distances all lie in T. The diameter bound may depend on k and T. This condition is also sufficient. For fixed diameter only finitely many normalized shapes are possible, so this is the bounded-diameter formulation of the paper's rank. The formal proof works directly with bounded diameters.
* [The sampler](EraseAudit.lean#L21-L31). One list works simultaneously for every threshold and can exceed any prescribed growth floor. Each coordinate stabilizes from finite input prefixes. This is a pointwise convergence theorem with no stopping signal. The Lean definition uses classical minimization. A mobile test allows an arbitrary nonnegative shift per prefix and a fixed nonnegative matching tolerance. Its sharp threshold is identical.
* [Converse](EraseAudit.lean#L33-L36). Below threshold every increasing list admits a bad input contained in the list. This proof includes the geometric loss estimate and the construction of one infinite counterexample meeting all sufficiently late prefix inequalities.
* [Uniform width](EraseAudit.lean#L38-L45). For p/q < 1 and m positive, there is a list guaranteeing that every interval of m consecutive integers meets D(B) exactly when p/q ≥ 1/2 and A already has this width. This is a separate optimization for fixed positions.
* [Sharp examples](EraseAudit.lean#L47-L58). For each k ≥ 2 an explicit reference of zero upper Banach density has D equal to all integers and threshold 1/k. Parameter zero gives the same D and threshold zero. Parameter one gives threshold one. Even the whole set D cannot determine the threshold.
* [Question and converse](EraseMove.lean). One sufficient condition on B is to exceed 1/k on the selected list for a reference of rank at least k, allowing shifts and tolerance. Every good B also admits such a certificate with k = 2. That last specialization alone recovers the original difficulty. The independently prescribed references above give the tests that require only counts on B.

**About density.** For any fixed n and list, let a long interval of length L contain at least δL elements of B. For this n we can discard an initial segment so its start exceeds the last of the first n sites, reducing the density constant if needed. Each occupied point gives one allowable shift for each list site. At most L plus the last site many shifts arise, so one shift hits at least a fraction δL divided by that total. For positive upper Banach density one can fix δ > 0 and take L arbitrarily large, for each n. Thus the mobile zero-threshold test contains the classical class, and it also contains its own zero-Banach-density list. [One fixed test](EraseAudit.lean#L64-L69) formalizes this strict extension. The averaging argument and the idea of a sparse reference with the positive lower fraction property have precedents in Sections 2–3 of the [anonymous 25 December note](https://erdos-332-recurrent-differences.sublimesesame10.chatgpt.site/RecurrentDifferences.pdf). Our main claim is the optimal threshold for each reference, including its converse over all increasing lists.

## Proof map

| Modules | Argument |
|---|---|
| [Band](EraseBand.lean), [Average](EraseAverage.lean), [Clique](EraseClique.lean), [Paint](ErasePaint.lean) | Shift a grid and remove one left strip per cell. Every short edge is internal. Each candidate long edge joins cells separated by q indices. Opposite palette ends fit by the clique bound. |
| [Tower](EraseTower.lean), [Trim](EraseTrim.lean), [Pull](ErasePull.lean), [Lower](EraseLower.lean) | Choose a thick union of narrow bands. The geometric loss budget is uniform in the finite cutoff. Pull back a color class, then apply [the quota realization theorem](../quotas/QuotaTrack.lean). |
| [Local](EraseLocal.lean), [Pack](ErasePack.lean), [Choose](EraseChoose.lean), [Clock](EraseClock.lean), [Stream](EraseStream.lean) | At each stage seek a finite block whose independent subsets for a prescribed mask have at most a 1/k fraction. Prefer the least code with this property, otherwise take the least eligible block of the same size. This implements the upper bound with a variation of the paper's schedule. |
| [Sparse](EraseSparse.lean), [Force](EraseForce.lean), [Rank](EraseRank.lean) | Far out, every interval of length r² has at most r sites. A successful stage dominates its prefix. Comparing the strict margin with these stages proves sufficiency. |
| [Shapes](EraseShapes.lean), [Isolate](EraseIsolate.lean), [Spectrum](EraseSpectrum.lean) | Repeat every allowed configuration, separated by growing gaps. Configurations with at least three points have minimum separation at least their size. One family realizes every level. |
| [Window](EraseWindow.lean), [Uniform](EraseUniform.lean), [Move](EraseMove.lean), [Density](EraseDensity.lean) | A single band gives the uniform obstruction. A strict majority preserves every positive recurring distance. The quota transfer theorem treats moving tests. Double counting embeds the positive upper Banach density class. |

## Reproduce

Use Python 3.10+ and the pinned Lean 4.36.0, from the repository root.

    python3 -IBS thresholds/replay.py --checks-only
    python3 -uIBS thresholds/replay.py

The second command fetches only the pinned dependency closure and runs single-threaded Lean. For an existing pinned library cache add the option `--local-cache PATH` as in [the main instructions](../README.md). It rebuilds 44 modules from source, including the 24 new modules, verifies 154 axiom reports, rejects 24 altered statements with the proof terms held fixed, and invokes `leanchecker --fresh`. These alterations test sensitivity of the proofs to the targets. They need not all be false mathematical statements. No new axiom or omitted proof is used.

**Scope.** This replay covers uniform prefix counts on increasing lists, including the moving extension. The converse for arbitrary overlapping small-atom weights and the logarithmic boundary example are written arguments in [ERASURE](../erasure/ERASURE.pdf). The mathematical answer to the open-ended question remains subject to human judgment.

Javi Lopez coordinated the work. Astra (OpenAI Codex) developed the mathematical argument, formalization, documentation and tests. The background and prior work, including the independent 25 December preprint, are credited on page 9 of the paper.
