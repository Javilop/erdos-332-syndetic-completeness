# Two lists and recurring differences

[Paper](INTERLOCK.pdf) · [Lean answer](MeshAnswer.lean) · [Expanded statements](MeshAudit.lean) · [Public check](https://github.com/Javilop/erdos-332-syndetic-completeness/actions/workflows/interlock.yml) · [Question and review](https://erdosproblemaday.com/submission/sx98i4)

The proposed sufficient condition for the main question of Erdős 332 uses the positions of marks of A. It needs no base, digits, frequency estimates or information about which differences recur. The conclusion concerns **all signed integer windows**. Whether this sufficient condition answers the open-ended question is for mathematical review.

## The rule

Fix an integer C ≥ 1. In any tail start with reach r = 0. Take two nonempty finite lists X and Y from the tail, in strictly increasing order. The lists may intersect. Each mark begins in its own group.

* On either list, join two neighbouring groups if the jump between their nearest ends is at most C plus the **shortest** current group span on the other list. Span means last mark minus first. Any legal order works.
* If each list now has one group and min X ≤ max Y + r, extend r to max X − min Y whenever that increases it. Repeat with new choices.

If reach can get arbitrarily large in every tail at the same C, every interval of C consecutive integers contains a recurring difference. Both "shortest" and the placement check matter. With X = {0,3}, Y = {0,1,6} and C = 2, using the longest span permits an unsafe join. With A = {0,11,13}, skipping the opening check would allow reach 13 despite the empty window [3,5) in A − A.

## Relation to Creadore

Stefan Creadore's [Cross differences lemma](https://github.com/Eldergenix/erdos-332/blob/main/paper/main.tex) already allows **two different blocks**. For two recursive blocks whose peak jumps are bounded by the other span plus C, it gives the same window conclusion. His block criterion applies it to two copies of one block.

Here the shortest *current* group of the opposite list can pay for a join even if neither list qualifies as a block. At C = 2, take Y = {0,4} and X = {11,13,19,21}. In isolation the gaps 4 and 6 are too large for their respective children of span 0 and 2. Together, first form both pairs in X, then join Y across 4 and X across 6. The differences are 7, 9, …, 21, so this pair can carry reach from 7 to 21. Page 12 proves the inclusion for arbitrary compatible blocks. This attribution was clarified on 2 January after the EPAD review. The compared Lean statements and proofs are unchanged.

## Where to check the claims

| Paper | Result | Proof |
| --- | --- | --- |
| pp. 1–2 | The finite rule and the implication for every A | [Definitions](Interlock.lean), [finite lemma](MeshFinite.lean) and [recurrence](MeshReach.lean). Page 2 proves the equivalence with greedy joins. Page 12 explains the alternative Lean argument. |
| p. 3 | Every set of positive upper Banach density passes | [Obstruction](MeshStop.lean), [packing](MeshPacking.lean), [expansion](MeshMass.lean) and [density](MeshDensity.lean). |
| p. 4 | qℕ passes with sharp width q, including 3ℕ. Every passing A has a failing copy with exactly the same D(A). | [Lattices](MeshLattice.lean) and [copies](MeshCopy.lean). Isolated pairs can defeat this test even at width one. The earlier [spectral test](../overlap/OVERLAP.pdf) covers the all-offset islands. |
| pp. 5–6 | Two rows with choices at each node, arbitrary schedules satisfying the opening condition, sharp width C ≥ 2 under spacing | [Rows](MeshRows.lean), [schedules](MeshSeries.lean), [sharpness](MeshSharp.lean) and [realization](MeshRealize.lean). Page 6 gives a particular schedule on paper. |
| pp. 7–10 | The separated examples have zero upper Banach density. In any polynomial window only o(R) distinct distances up to R occur. With even C and even surpluses there is no Bohr subset in D(A), and every spectral budget fails. | Written proofs. The comparisons are with the **specified sufficient hypotheses**, including the block criterion of Creadore, the two-progression variant and the earlier moving grids. Exact characterizations still apply. |
| p. 11 | Open stages at fixed width and the obstruction to countable coverage by Fσ sufficient conditions | [Open stages](MeshLocal.lean) and the Baire category argument on paper. |

## Reproduce from the repository root

Use Python 3.10+ and the pinned Lean 4.36.0 toolchain. The first command only needs Python. It checks the source manifests and [independent finite tests](audit.py), including all orders of joins on 4,096 pairs of normalized samples with budgets, 189 reach calculations and 560 row packets. The second runs the full check.

```sh
python3 -uIBS interlock/replay.py --checks-only
python3 -uIBS interlock/replay.py
```

The [workflow](../.github/workflows/interlock.yml) fetches pinned dependencies, checks the [Formal Conjectures definitions and signature](../reference/332.lean.txt), rebuilds the 20 modules here and the shared [Criterion](../Criterion.lean) from source in a fresh directory, checks 82 named axiom reports, rejects 35 altered targets by type mismatch and runs `leanchecker --fresh`. A compatible dependency cache may be supplied with `--local-cache /path/to/cache`. For a Lean-only repeat add `--lean-only`.

[SHA256SUMS](SHA256SUMS) covers all 27 companion files. The [manuscript](INTERLOCK.tex) includes the [vector diagram](mergers.pdf) directly. To regenerate the diagram use [drawing.py](drawing.py) with ReportLab 4.4.9. The paper builds with Tectonic.

Javi Lopez coordinated this work with support from Magnific. Astra (OpenAI Codex) developed the mathematical arguments, manuscript, Lean proofs and checks. See the [repository](../README.md) for licensing and prior work.
