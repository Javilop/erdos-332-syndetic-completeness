# A spectral test for recurring differences · Erdős 332

[Paper](OVERLAP.pdf) · [LaTeX](OVERLAP.tex) · [FC-shaped theorem](OvAnswer.lean) · [Fixed diagonal](OvGrid.lean) · [Expanded targets](OvAudit.lean) · [Public replay](https://github.com/Javilop/erdos-332-syndetic-completeness/actions/workflows/overlap.yml)

**Proposed sufficient condition for the main question.** At height h take a finite sample F of elements of A at least h. Form the overlap matrix of its first h translates and replace the diagonal by a common positive number. Let m be the minimum mean entry of its leading squares, of sizes 1 through h. Ask for the sum of its positive eigenvalues to be at most 2 h m. One witness at each height suffices.

**Integer version, page 13.** Fix the diagonal at h, allow at most 6 h² marks and require successes at arbitrarily large heights. This also suffices. Both versions take arbitrary inputs, cover every two-point island example with recurring positive offsets, and admit inputs of arbitrarily large minimum gap width. No classification of the recurring differences is part of the input. The paper exhibits a width-two set that fails for every finite budget. The main question in [Formal Conjectures](../reference/332.lean.txt) leaves the significance of a condition to human judgment.

**New elementary supplement.** [WIDE](WIDE.md) proves in Lean that both tests admit arbitrarily large minimum width even on isolated pairs. The [full quantified statement](OvWide6.lean) requires at most two points in each fixed-length interval sufficiently far out. This supplements the analytic examples in the unchanged PDF.

## Short review path

1. Pages 1–3 give the test, the elementary spectral-to-Gram equivalence and the proof by paired block averages. [OvAudit](OvAudit.lean) expands the Gram criterion and the signed conclusion into coordinate sums and infinite ordered-pair sets. [Criterion](../Criterion.lean) carries the two pinned definitions. The local answer in [OvAnswer](OvAnswer.lean) fixes the budget at two.
2. [OvTrace](OvTrace.lean) reduces the trace bound to a bound at every position by averaging. [OvCost](OvCost.lean), [OvGap](OvGap.lean), [OvBound](OvBound.lean) and [OvFinite](OvFinite.lean) implement the loss of one half per hole. [OvStack](OvStack.lean) implements the direct sum.
3. [OvSample](OvSample.lean) builds any allowed finite histogram, with a bound on the number of marks. [OvIslands](OvIslands.lean) proves coverage from arbitrary centers s(n) ≥ n and offsets j(n) taking each positive value arbitrarily late. Centers tending to infinity suffice by reindexing suitable occurrences. [OvOdd](OvOdd.lean) allows every nonzero even offset to be absent.
4. [OvThreshold](OvThreshold.lean) gives n (2 − b) ≤ 1 for a packing of size n and trace budget b. The proof uses [OvPack](OvPack.lean), [OvMean](OvMean.lean) and [OvSharp](OvSharp.lean). [OvEndpoints](OvEndpoints.lean) covers the budget-one equivalence and even offsets. [OvGrid](OvGrid.lean) proves the bounded-sample version with fixed diagonal, including coverage and the open stages.
5. [OvOpen](OvOpen.lean) gives the topological form of the test. [OvDiagonal](OvDiagonal.lean) proves the **general** criterion on families in Theorem 11, using [OvReach](OvReach.lean), [OvEnvelope](OvEnvelope.lean) and [OvSplice](OvSplice.lean).

The conversion between positive eigenvalue sum and the Gram majorant uses elementary finite-dimensional linear algebra on paper. Lean starts with the Gram form. The other written results include the Fourier criterion, exact boundary at 3/2, rational extremizers, aperiodic examples with arbitrarily long holes, the density and lattice results, and the approximation estimate on page 13. The checks in [audit.py](audit.py) are independent finite examples.

## Reproduction from the repository root

Use Python 3.10 or later and the Lean 4.36.0 toolchain pinned in this repository. The quick path needs only Python. The full command retrieves pinned library dependencies, builds all project modules from source in a fresh directory, checks 126 named axiom reports, rejects 38 changed targets by type mismatch and replays the kernel with `leanchecker --fresh`. It compiles 32 modules, including four shared files at the root.

```sh
python3 -uIBS overlap/replay.py --checks-only
python3 -uIBS overlap/replay.py
```

With a matching dependency cache from the repository verifier, use `--local-cache /path/to/cache`. For a Lean-only repeat add `--lean-only`. The [workflow](../.github/workflows/overlap.yml) uses the full command. [SHA256SUMS](SHA256SUMS) covers the 34 files in this release apart from the manifest.

Javi Lopez coordinated this work with support from Magnific. Astra (OpenAI Codex) developed the mathematical arguments, manuscript, Lean proofs and checks. See the [repository](../README.md) for licensing and prior work.
