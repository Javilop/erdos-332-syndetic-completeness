# Periodic models for recurring differences

[Paper](ORBIT.pdf) · [LaTeX](ORBIT.tex) · [Proposed answer](OrbAnswer.lean#L14-L32) · [Expanded row test](OrbBridge.lean#L8-L36) · [Public replay](https://github.com/Javilop/erdos-332-syndetic-completeness/actions/workflows/orbit.yml)

This proposes an answer to the **main** question in [Formal Conjectures](../reference/332.lean.txt#L43-L57), independently of the two-progression variant. Whether the criterion counts as a resolution requires mathematical judgment. The earlier [verified partial result](https://erdosproblemaday.com/submission/fpe3zm) concerns [TAIL](../tail/TAIL.pdf). Its verdict does not extend to this paper.

## The input test

Take the ordinary length-k blocks of the indicator of A, ignoring their locations and counts. Look for a nonempty binary circle using only those blocks, including every window through the seam. For each rotation, smear its ones left by up to m−1 positions. Require that the first row meets every such broadened row. The length cap is 2^(25+20k). The same m must work at all k.

* The sharp least m equals the exact interval width of the infinitely repeated differences of A, also when the width is infinite. One finite prefix witnesses each successful scale. The full criterion has no prescribed horizon for the prefix.
* The optimum at each scale equals the least width possible for **any infinite sequence** respecting the local restrictions. A periodic sequence attains any finite optimum. The [finite graph theorem](OrbOrbit.lean#L33-L65) works for every marking of its vertices simultaneously.
* [The thin example](OrbExample.lean) covers the sites in the EPAD review with **any** offsets g(n) ≤ n+1 taking every positive value arbitrarily late. We supply our own explicit schedule. The general width identity needs no hypothesis on sparsity.
* The main test is still Σ⁰₃ in the full tape space. Supplying the whole finite dictionary at one scale is different from supplying a prefix. A partial dictionary can only upper-bound the optimum at that scale.

## Nearby statements

[Stewart and Tijdeman](https://doi.org/10.4153/CJM-1979-085-6) give a positive-density route. The [EPAD report](https://erdosproblemaday.com/report/332) also discusses separated pairs realizing prescribed distances. Credit for such examples predates this note. [Yi Yu's progression criterion](https://aixiv.online/abs/2612.00804) involves two arithmetic blocks. The [two-colour proposal in #12720](https://github.com/google-deepmind/formal-conjectures/pull/12720) quantifies over colourings of the integers and eventually monochromatic translates. Here the colouring lemma only arranges a finite list of walks. The condition on the input uses its ordinary finite block dictionaries.

See [Beckus, Bellissard and De Nittis](https://arxiv.org/abs/1803.03099) for periodic approximation via graphs. The issue here is simultaneous length realization and exact optimal width. We make no priority claim for the general idea of using periodic words or for having a characterization.

## Review map

Paper | Lean
--- | ---
1–2. Row condition and transfer of a single occurrence | [Finite formula](OrbFinite.lean) · [late pair and pigeonhole](OrbLift.lean) · [exact statement](OrbBridge.lean)
3–5. Simultaneous realization | [Columns](OrbColumns.lean) · [colouring](OrbInk.lean) · [shortening](OrbShort.lean) · [phase choice](OrbPhase.lean) · [requests](OrbPool.lean) · [walk](OrbOrbit.lean) · [rotation bound](OrbArc.lean)
6. Extraction, both directions, cap and optimum | [Extraction](OrbExtract.lean) · [cap](OrbScale.lean) · [graph criterion](OrbGraph.lean) · [extremal theorem](OrbBridge.lean#L38-L54)
7. Finite path test | [Onset, scan and loop bound](OrbScan.lean)
8. Finite instance and growth lower bound | Written proof and [finite check](scanner.py)
9. Two-mark language and islands | [Two counters](OrbPairs.lean) · [islands](OrbIslands.lean) · [example](OrbExample.lean)

Lean uses h = k−1. It checks the graph theorems and their application to arbitrary A. The Python program, complexity estimate, period lower bound and comparison of point counts with TAIL are outside Lean. The answer uses the same name as earlier alternatives and is built in a separate import graph. The proof uses only the shared [Criterion](../Criterion.lean), the 24 files here, and pinned dependencies.

## Run from the repository root

```sh
python3 -uIBS orbit/replay.py --checks-only
python3 -uIBS orbit/replay.py
python3 -IBS orbit/scanner.py 0010 0011 0100 0101 0110 1001 1010 1100
```

The example outputs 1. The checks compare all 276 dictionaries at lengths 1 to 3 with all 65,534 nonempty words through period 15, with labelled positions. They check the first optimum at period 9 on page 8, test four instances of the colouring lemma and compare single-mark and two-mark dictionaries up to block length 12.

The full run checks the pinned question signature and definitions, builds 25 files sequentially on Lean 4.36.0, checks 109 axiom reports, requires rejection of 17 modified targets and runs `leanchecker --fresh`. To use an existing matching Mathlib cache, append `--local-cache DIR` as in the [root instructions](../README.md#reproduction). Modified targets detect statement drift. They do not prove the mathematical negation of the modified propositions.

Javi Lopez coordinated the project with support from Magnific. Mathematical development, proofs, writing and code by Astra (OpenAI Codex). [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) for this manuscript. See the [credits](../README.md#credit-and-scope) for the shared definitions and licences.
