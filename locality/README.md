# Which two-hit tests are forced? · Erdős 332

[Three-page supplement](LOCALITY.pdf) · [TeX](LOCALITY.tex) · [Six Lean statements](CoreAudit.lean#L10-L92) · [Public replay](https://github.com/Javilop/erdos-332-syndetic-completeness/actions/workflows/locality.yml)

This note clarifies the role of the sample filter in [the exact criterion](../probes/ARITY.pdf). The criterion and the proofs of its equivalence and sharp size bound are unchanged. They do not depend on this note.

For a finite F, ask if some nonnegative translate has two distinct positions in the input A. Let D(A) be the integers with infinitely many representations as differences from A. Write m(A) for the least M ≥ 1 such that every integer interval [z,z+M) meets D(A). Let C consist of the finite sums of distinct powers of three.

## What the filter captures

* **One sample.** For any finite F the observation must succeed for every A ⊆ C with m(A) = M exactly when the positive differences of F include M consecutive integers. The same observations are forced on all A ⊆ ℕ with m(A) ≤ M. See [single_sample](CoreAudit.lean#L10-L26).
* **One rule for all inputs.** Give each A its own choice of a rule from a countable list and allow each to discard samples with a distance below its own spacing threshold. If that covers all ternary inputs of exact bound M, one rule and one spacing cutoff work for all inputs of bound at most M. No soundness assumption or sample size bound is needed. See [quantifier_swap](CoreAudit.lean#L27-L47).
* **Sharpness.** If the rules are sound and each sample has at least two points, the common rule remains sound after the cutoff. Samples of size 2M remain necessary, even on C. See [forced_filter and cost_with_cutoffs](CoreAudit.lean#L49-L66).

## How local is an observation?

Two positive entries certify success. The search for them can take an unbounded shift. There is a precise obstruction to asking every test to be decided in a finite window. Any countable list of sufficient conditions whose failures on finite sets have finite certificates misses some A ⊆ C with D(A) = ℤ. [finite_obstruction](CoreAudit.lean#L85-L92) and [proof](CoreLimit.lean).

A sample can succeed even when **none** of the consecutive distances qualifying it ever occurs in A. Take F = {0, 4, 9} at M = 2. There is a sparse A that passes every eligible sample, yet no distance from 4 through 7 occurs in A even once. A hit on F must use its outside pair, at distance 9. [only_outer_pair](CoreAudit.lean#L68-L83) proves this with arbitrarily large missed intervals. The least successful parameter is two while the true gap bound can be arbitrarily large.

## Proof map

| Module | Content |
| --- | --- |
| [CoreSlots](CoreSlots.lean) | Prescribed omissions with no accidental occurrences, inside C |
| [CoreForce](CoreForce.lean) | Characterization of all forced single samples |
| [CoreMenu](CoreMenu.lean) | Diagonal choice of forbidden lengths with protected intervals around powers of three |
| [CoreTail](CoreTail.lean) | Uniform choice of rule and spacing cutoff, preserving soundness |
| [CoreEscape](CoreEscape.lean) | Tests at M = 2 whose only successful pair lies outside the run |
| [CoreCost](CoreCost.lean) | Sharp size for countably many rules with individual cutoffs |
| [CoreLimit](CoreLimit.lean) | Obstruction to detecting all failures in finite windows |
| [CoreAudit](CoreAudit.lean) | Public statements and 36 axiom reports |

## Reproduce

From the repository root with Python 3.10+ and Lean 4.36.0, run

```sh
python3 -uIBS locality/replay.py --checks-only
python3 -uIBS locality/replay.py
```

The first command verifies the manifests and the dependency graph offline. It also checks 2,560 sample and width pairs, 685 finite witness prefixes, 24 exterior cases and the explicit sample {0, 4, 9}. These are finite controls. [The second command](replay.py) rebuilds the exact 46-module dependency closure in isolation, checks 36 new axiom reports, requires rejection of 19 [altered statements](core_controls.py) and runs `leanchecker --fresh -v CoreAudit`. To reuse a pinned Mathlib cache, pass `--local-cache PATH` as in [the parent checker](../verify.py).

The [31 December review](https://erdosproblemaday.com/submission/fpe3zm) prompted this analysis. The status of the open-ended question remains for mathematical review. Javi Lopez coordinated the work with support from Magnific. Astra (OpenAI Codex, GPT-6) developed the mathematical arguments, prepared the text and formal proofs, and tested the programs. The note is available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
