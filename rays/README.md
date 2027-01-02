# Two counts suffice for recurring differences

[Paper](RAYS.pdf) · [TeX](RAYS.tex) · [Lean answer](RayAnswer.lean) · [Expanded statements](RayAudit.lean#L11-L68) · [CI](https://github.com/Javilop/erdos-332-syndetic-completeness/actions/workflows/rays.yml)

We propose a sufficient condition for [Erdős 332](../reference/332.lean.txt) in response to the question about simpler tests and widely separated pairs in the [review of sx98i4](https://erdosproblemaday.com/submission/sx98i4). The judgment on the original question remains with the reader.

## What to check first

* **Every input set.** At each height h, use two counts of missed sites along quadratic columns with a common, preassigned row. Each count can be obtained separately. Page 1 gives the full test. It forces the recurring differences to meet every interval of two integers. An integral slope on one side at every scale forces all of ℤ.
* **Strictly simpler form.** The count test is a countable intersection of open sets. Bounded gaps with unspecified width is not. Fixing a width ahead of time also lowers the logical complexity. The extra content is that the counts never have to test a requested difference. Page 9 exhibits two sets of geometric pairs with the same recurring differences ℤ, only one of which passes.
* **A two-site application.** For the family on page 4 and each H, look for k ≥ H and n ≥ Hk such that the sites one above the n-th and (n+k)-th centers are occupied. Two membership queries per proposed witness suffice, even when the centers are factorially spaced. No restriction on the digits of a point is involved. The two queries alone require the stated family hypothesis.
* **Ordinary quadratic sequences.** Page 7 needs only the row t². For the union of squares and the rounded squares of αn, the test succeeds for almost every α ≥ 1 and fails for every rational and quadratic irrational α. The latter sets have arbitrarily long gaps in their recurring differences.

## Map of the verification

| Claim | Lean |
| --- | --- |
| Surviving time, rounding and width two | [RayStep](RayStep.lean), [RayCheck](RayCheck.lean) |
| Integral slope and all integer differences | [RayExact](RayExact.lean) |
| Strict drop in complexity | [RayOpen](RayOpen.lean), [RayStrict](RayStrict.lean), [earlier lower bound](../Diagonal.lean) |
| Scale choice and positive applications | [RayScale](RayScale.lean), [RayIslands](RayIslands.lean), [RaySquares](RaySquares.lean) |
| Two occupied sites and small positive approximation errors | [RayShort](RayShort.lean), [RayBurst](RayBurst.lean), [RaySites](RaySites.lean) |
| Fixed table and proposed answer to the pinned signature | [RayMenu](RayMenu.lean), [RayAnswer](RayAnswer.lean) |
| Consequence for the periodic graph | [RayRows](RayRows.lean) |

The real slopes in Lean can be rationalized on every finite inspection by page 3. This step, the lower bound for the complexity of the count test itself, the variable exponent extension, the metric and negative arithmetic results, the rank criterion, sharpness and comparisons are written proofs. We make no classification claim for all badly approximable nonquadratic parameters.

## Run from the repository root

```sh
python3 -uIBS rays/replay.py
```

With Lean 4.36.0 available, this checks the source manifests and pinned FC signature, runs [exact finite checks](audit.py), fetches pinned dependencies and rebuilds all 36 modules in a clean directory, one at a time. It checks 57 axiom reports, rejects 24 modified statements by type mismatch and runs `leanchecker --fresh` on RayAudit. Those mutations test the links to the statements, not the mathematical falsity of every variant.

Use `--checks-only` for the offline manifest and arithmetic checks without Lean, or `--lean-only` to skip the arithmetic examples. The replay starts from source for this project. A pre-existing dependency cache in the format of [verify.py](../verify.py) can be supplied with `--local-cache PATH`.

Javi Lopez coordinated this work with support from Magnific. Mathematical development, proofs, writing and code by Astra (OpenAI Codex). [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The pinned upstream reference retains its own [license](../LICENSE-Formal-Conjectures.txt).
