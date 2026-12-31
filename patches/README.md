# Two hits suffice for recurring differences · Erdős 332

[Main paper](BLOCKS.pdf) · [TeX](BLOCKS.tex) · [Lean targets](PatchAudit.lean) · [Complexity note](NOTES.pdf) · [TeX](NOTES.tex) · [Public workflow](https://github.com/Javilop/erdos-332-syndetic-completeness/actions/workflows/patches.yml)

Choose a fixed sample size H ≥ 2. From the integers with no digit two in base three, choose *any* H. Some nonnegative translate must hit the given set in at least two places. The shift and the two successful positions may change at each test. This condition strictly weakens positive upper Banach density. It gives syndetic recurring differences, even in common for finitely many inputs with their own sample sizes. It is sufficient and can miss sets with syndetic recurring differences.

## What is new in this submission

* [Theorems 1–3](BLOCKS.pdf) give the entry condition and an exact classification of **all** families of finite samples for the two-hit rule. The question is whether every passing input has syndetic recurring differences. Repetitions matter. Requiring a single successful translate can be weaker than requiring arbitrarily late ones.
* [Page 4](BLOCKS.pdf#page=4) gives an explicit example passing at H = 3 with an infinite packing obstruction. It admits a partition into two pieces losing every nonzero recurring difference. The comparison with AfwAllah and the anonymous structural note appears there.
* [Pages 5–7](BLOCKS.pdf#page=5) show why unrestricted families of triples are hard and give a finite decision for automatic families of bounded sample size. The input A need not be automatic. [cones.py](cones.py) takes automata on the forbidden tuples of distances, as constructed on page 7.
* [Pages 8–9](BLOCKS.pdf#page=8) treat varying digit lists. At two hits individual bounds can exist with no uniform bound. Requiring **more than the rounded-up half** gives a sharp common bound. [controllers.py](controllers.py) returns individual success and the best uniform bound in the full-list regime. Its numerical answer also applies above that threshold.
* [Aligned blocks and recurring differences](NOTES.pdf) gives a simpler test under bounded aligned block counts, a sharp hierarchy for short extensions and a lower bound for every divergent allowance.

The open-ended question asks for sufficient conditions. Whether these answer it is an editorial judgment. No claim is made to solve the separate optimization in terms of classical densities. Earlier work and comparisons are cited in the papers.

### Clarifications, 31 December 2026

Thanks to the reviewer at Erdős Problem a Day for two points of precision.
[Page 4](BLOCKS.pdf#page=4) spaces consecutive pairs by more than ten
from the outset, so the two-point sample {0, 10} has no translate in A.
[Page 8](BLOCKS.pdf#page=8) shifts the even sample by two fresh ternary
digits. All Lean files are unchanged from the [reviewed revision](https://github.com/Javilop/erdos-332-syndetic-completeness/tree/70ea42ced850dceda8397a54a5ed082d70677005/patches).
The [standalone comparison](https://github.com/Javilop/erdos-332-two-hits/tree/13c6b823f2b17ba087d7320bf0890d96d3a33c65)
covers Theorems 1 and 3 and the strict density comparison, with
[a public Linux replay](https://github.com/Javilop/erdos-332-two-hits/actions/runs/52970605141).
The two example arguments on pages 4 and 8 remain written proofs.

## How to verify

The [pinned Formal Conjectures file](../reference/332.lean.txt) and [Criterion.lean](../Criterion.lean) supply the reference and the verbatim definitions. [PatchAudit.lean](PatchAudit.lean#L13-L58) supplies a new answer with the stated signature and the joint and universal theorems. In the formal classification a shape occurring arbitrarily far is expressed using a fixed span. There are finitely many normalized shapes of that span. [PatchIslands.lean](PatchIslands.lean) and [PatchUniversal.lean](PatchUniversal.lean) include the counterexample construction.

From the repository root with Python 3.10+ and Lean 4.36.0 on PATH, run

```sh
python3 -uIBS patches/replay.py --checks-only
python3 -uIBS patches/replay.py
```

The first command verifies the source manifests and runs deterministic finite comparisons without network access. The second also fetches the pinned reference and Mathlib dependencies using the parent verifier, builds 7 parent modules and 26 new ones in an isolated directory with one Lean thread, checks 155 axiom reports, rejects 21 altered targets and runs `leanchecker --fresh -v PatchAudit`. To reuse a local library cache, pass `--local-cache PATH` with the format checked by [verify.py](../verify.py). No project oleans are reused.

The triple graph equivalence and quota thresholds are in Lean. The descriptive consequences of the graph equivalence, arbitrary summand version, example on page 4, synchronized digit algorithm, finite graph algorithms and joint hierarchy in the companion are written proofs. Finite tests exercise the algorithms and do not replace the proofs.

Javi Lopez coordinated this work. Astra (OpenAI Codex, GPT-6) developed the mathematical arguments, prepared the papers, wrote the Lean modules and tested the programs under his direction, with support from Magnific.
