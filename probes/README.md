# An exact two-hit test for recurring differences · Erdős 332

[Paper](ARITY.pdf) · [TeX](ARITY.tex) · [Lean statements](ProbeAudit.lean#L10-L75) · [Public workflow](https://github.com/Javilop/erdos-332-syndetic-completeness/actions/workflows/patches.yml) · [Earlier sufficient condition](../patches/README.md)

Let C be all finite sums of distinct powers of three, including zero. For each integer M ≥ 1, use this rule.

1. Take every finite sample F from C of size at most 2M whose positive differences contain a run of M consecutive integers. Eligibility is a finite calculation on F alone.
2. Require a single nonnegative translate t + F containing two distinct members of A. The pair may be any pair in F, including one whose distance is outside that run.

For arbitrary A ⊆ ℕ this works for **some M if and only if D(A) has bounded gaps**, where D(A) comprises the integers with infinitely many representations as a difference from A. In the test itself the only queries to A are two positive entry checks. The integer M is chosen before all samples. There is no promised decision procedure on an arbitrary infinite sequence.

## Why this covers the earlier counterexample

A fixed family defines a countable intersection of open conditions. Our [earlier separation result](https://erdosproblemaday.com/submission/lvhk4u) rules out a single sound family covering every input with syndetic recurring differences. Here we use a **countable union** over M, with one explicit family for each M. If just the odd positive lengths recur, the test succeeds already at M = 2. Every eligible sample has a pair at odd distance. The gluing lemma on page 2 proves the difficult implication and also covers shared pairs for infinitely many inputs.

## What is sharp

Write m(A) for the least M ≥ 1 such that every integer interval [z,z+M) meets D(A). Every A with m(A) ≤ M passes the rule at M. Conversely, passing at M = 2 is compatible with arbitrarily large finite m(A). The rule parameter is not a gap estimate.

If samples use fewer than 2M positions, even **countably many** sound two-hit rules together miss some single A of zero upper Banach density with m(A) = M. Each rule may use its own arbitrary family of finite samples, unrestricted in location. Soundness requires all inputs passing a rule to have syndetic recurring differences. This lower bound concerns this precise class of rules, not arbitrary mathematical criteria.

## Formal audit

| File | Result |
| --- | --- |
| [ProbeAudit](ProbeAudit.lean) | The exact entry condition, sufficiency in the style of [Formal Conjectures](../reference/332.lean.txt#L35-L58), arbitrary collections, sharp cost, coverage and limitations |
| [ProbeExact](ProbeExact.lean) | Unrestricted samples and the gluing argument |
| [ProbeTernary](ProbeTernary.lean) | Joining configurations by two disjoint high-digit shifts inside C |
| [ProbeJoint](ProbeJoint.lean) | A common pair with separate shifts for each input, and the absence of a uniform gap estimate |
| [ProbeBands](ProbeBands.lean) | A thick set in which close lengths force disjoint edges |
| [ProbeSparse](ProbeSparse.lean) | Sparse realizations with a uniform cutoff for every missing length |
| [ProbeDiagonal](ProbeDiagonal.lean) | One sparse input defeating a countable list of smaller sound rules |
| [ProbePublic](ProbePublic.lean) | Finite sums of powers of three, eligible samples and sharpness |

The earlier [sound-family criterion](../patches/PatchSpans.lean) supplies the forced sample in the lower bound. The [signed definitions](../Criterion.lean) are checked against the pinned reference. The note treats the main sufficient-conditions question. It does not settle the separate density optimization or assert a community verdict.

## Reproduce

From the repository root with Python 3.10+ and Lean 4.36.0, run

```sh
python3 -uIBS probes/replay.py --checks-only
python3 -uIBS probes/replay.py
```

The first command checks source inventories and runs deterministic finite controls offline. The second fetches the pinned reference and Mathlib dependencies, builds 7 parent, 26 earlier and 8 new modules from source, checks 155 + 44 axiom reports, tests 21 + 15 changes of statement and runs `leanchecker --fresh` on a joint import of the two audits. To reuse a local Mathlib cache, pass `--local-cache PATH` as in [the parent checker](../verify.py). The proof modules are always rebuilt in an empty directory.

[Examples](examples.py) independently enumerate 7,881 eligible samples and 1,630,748 periodic checks, and exercise the odd and interval examples, ternary gluing and separated bands. [Sensitivity checks](sensitivity.py) require the original proof terms to fail against altered targets. These controls supplement the proofs.

Javi Lopez coordinated this work with support from Magnific. Astra (OpenAI Codex, GPT-6) developed the mathematical arguments, prepared the paper, wrote the Lean modules and tested the programs under his direction. Thanks to the [EPAD reviewer](https://erdosproblemaday.com/submission/fpe3zm) for pointing out the gap in coverage by a single fixed rule. The paper is available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The upstream Formal Conjectures material retains its [Apache 2.0 license](../LICENSE-Formal-Conjectures.txt).
