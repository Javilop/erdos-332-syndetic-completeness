# Sharp density thresholds for common recurring differences

[Paper](INTERSECTIONS.pdf) · [Lean audit](HallAudit.lean#L9-L92) · [Public replay](https://github.com/Javilop/erdos-332-syndetic-completeness/actions/workflows/intersections.yml) · [Source](INTERSECTIONS.tex)

Erdős and Graham asked on page 50 of *Old and New Problems and Results in Combinatorial Number Theory* how much one can weaken the density hypothesis for finitely many sets. The catalogue [#332](https://erdosproblemaday.com/problem/332) asks for sufficient conditions on a single input. We study these questions in specified classes of tests. Decisions about the status of the open-ended question belong to the reviewers.

## Main results

1. **One list for every finite family.** If a reference admits a list on which a positive lower fraction suffices for one input, it admits a single list that works simultaneously for every finite family. Each input may shift each prefix separately and use its own bounded error at the sampled sites. The [fixed version](HallAudit.lean#L9-L21) accepts every input of positive upper Banach density as well as examples of zero upper Banach density. This condition is sufficient. There is no claim that every good input passes that fixed test.
2. **Optimal thresholds for common differences.** On recurring finite patterns, put edges at the forbidden distances. For one increasing list the relevant quantity is the reciprocal Hall ratio. For uniform disjoint tests it is the reciprocal fractional chromatic number. Arbitrary overlapping weights with maximum atom times log(n+2) tending to zero give the same answer as disjoint tests. The thresholds are strict lower limits of occupancy fractions.
3. **Five versus six.** For two inputs, each keeping more than one third in lower fraction, rank six suffices. At rank five there is a reference of zero upper Banach density in which every integer is a recurring difference, yet any two proposed lists admit passing inputs with no common positive recurring difference. At two fifths the analogous boundary is five versus four. The general finite obstruction is a coloring of a complete graph. See pages 17–19.
4. **Full separation.** With one fixed second reference and sparse first references, every pair of optimal thresholds 0 ≤ f ≤ h ≤ 1/2 is possible. Here f is for disjoint samples and h for increasing lists. The elementary example gives 2/7 versus 1/3. The full triangle uses [Davies, Hatzel and Yepremyan, Theorem 1](https://arxiv.org/abs/2612.18967) as an external graph-theoretic input.

The [25 December anonymous paper](https://erdos-332-recurrent-differences.sublimesesame10.chatgpt.site/RecurrentDifferences.pdf) already gives a sparse repetition construction and simultaneous sufficient conditions by pattern capture. Its Theorems 2.1, 3.1 and 3.2 are relevant prior work. The one-input threshold theorem is in [ERASURE](../erasure/ERASURE.pdf).

## What Lean checks

* [HallCore](HallCore.lean) encodes the reciprocal Hall threshold at a rational p/q. Fixed size and bounded diameter leave finitely many shapes up to translation. The formula requires arbitrarily late shapes of relative independence number at most (cp+1)/(cq) for every positive integer c. The strict input inequality uses one positive c for all long prefixes.
* [HallStream](HallStream.lean) and [HallUpper](HallUpper.lean) select one increasing list for all forbidden sets, all thresholds and any prescribed growth floor. The selection stabilizes coordinatewise from finite data without a stopping certificate.
* [HallCells](HallCells.lean) and [HallLower](HallLower.lean) construct a defeating input inside each proposed list below threshold. [HallGoals](HallGoals.lean) treats every upward closed objective. [HallJoint](HallJoint.lean) and [HallWidth](HallWidth.lean) specialize to signed common differences and optimal uniform width. [HallSingle](HallSingle.lean) identifies the one-input rank criterion.
* [HallCover](HallCover.lean) through [HallSharp](HallSharp.lean) prove the optimal finite rank test. Lean represents a cover by distances on k integer labels. The equivalence with the edge-coloring presentation is explained on page 20. [HallThird](HallThird.lean) and [HallPentagon](HallPentagon.lean) prove the two numerical transitions. [HallProduct](HallProduct.lean), [HallPositive](HallPositive.lean) and [HallBoundary](HallBoundary.lean) give the simultaneous positive-fraction theorem.
* [HallBoundary](HallBoundary.lean) supplies a fixed one-input sufficient condition at the pinned Formal Conjectures signature. The more general threshold statements in this directory are for lists and rational strict thresholds. The proofs of exact boundary attainment for a fixed forbidden set, the weighted and disjoint cases, and the triangle theorem are written. No external graph result enters Lean.

## Reproduction

Run from the root with Lean 4.36.0, Python 3.10+ and Git. The first command is offline and checks the inventories, question signature and finite examples. The second uses the same pinned dependencies as the other replays and a fresh project directory.

```sh
python3 -IBS intersections/replay.py --checks-only
python3 -uIBS intersections/replay.py
```

The full replay compiles 62 modules, checks the axiom reports for all 106 new theorems, rejects 26 one-at-a-time statement changes and runs `leanchecker --fresh` on HallAudit. Failure of an altered proof term tests sensitivity and does not by itself disprove the altered statement. [graphs.py](graphs.py) checks explicit independent-set distributions and dual weights and tests the encoding of distances. [rank.py](rank.py) enumerates all labelled two-colorings through six vertices. None of the Lean proofs invokes these programs.

To typeset the article, compile `INTERSECTIONS.tex` beside the four included figure PDFs. [figures.py](figures.py) regenerates them with ReportLab. Javi Lopez directed the work with support from Magnific. Mathematical development, proofs, writing and code by Astra (OpenAI Codex). The article, TeX and figures are under CC BY 4.0.
