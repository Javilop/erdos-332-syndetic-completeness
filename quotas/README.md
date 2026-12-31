# Which sampling rules force bounded gaps in recurring differences?

A proposed response to the main question of [Erdős 332](https://erdosproblemaday.com/problem/332), 31 December 2026. A decision about the scope of the open-ended question belongs to its reviewers.

**[Main paper](QUOTAS.pdf)** · [Source](QUOTAS.tex) · [Lean declarations](QuotaAudit.lean#L8-L108) · [Public replay](https://github.com/Javilop/erdos-332-syndetic-completeness/actions/workflows/quotas.yml)

## One rule you can use without determining recurring differences

Take the one computable sparse list on pages 6–7. In each successive group of four sites, choose any three. Every resulting set has bounded gaps in its recurring differences. Any superset also works. The optimal width can be any positive integer even with identical counts at every quartet boundary. The formal result is [one_absolute_rule](QuotaAudit.lean#L77-L82).

The weaker hypothesis on page 1 allows a different shift at each prefix, bounded location error and only a strict lower majority. It includes every set of positive upper Banach density. Keeping just the first point of each pair shows why equality at one half fails in general.

**A finite decision on an input specification.** For a nondeterministic Büchi automaton restricting the membership bits, or restricting just the masks at the sites of that one list, [machines.py](machines.py) decides whether every accepted input has the desired property. Bits outside the list are free in the mask reading. For instance these calls, made in this directory with Python 3.10 or later, give True and False respectively.

```python
from machines import forces

print(forces(1, [(0, 0b1100, 0), (0, 0b0011, 0)], [0]))
print(forces(2, [(0, 0b1010, 0), (0, 0b1100, 1), (1, 0b0011, 0)], [1]))
```

Even in the first machine, with exactly half of each quartet, every finite width occurs. The second machine illustrates an accepting excursion from a bad cycle. Theorem 7 on page 10 is a written proof.

## Selecting a list from the input

[Seven-page supplement](SELECT.pdf) · [TeX](SELECT.tex) · [Finite passes](sampler.py)

The coverage proof on page 5 of the main paper chooses the list using the recurring differences. For any infinite input the supplement gives a uniform alternative. Recompute from finite prefixes. Each site of the list stabilizes. Any strict lower majority on the resulting list preserves every recurring difference of the original set. The selector can respect any computable nondecreasing unbounded budget for the number of revisions per site. Even a countable menu of continuous selectors cannot always produce sound lower quotas up to sublinear loss on the full domain. There is no finite stopping rule here.

The supplement is a **written proof**. Its program checks finite passes against exhaustive search, delayed trials, sparse selection and sharpness examples. It has no role in the Lean replay.

## What is classified

Choose any increasing list e and lower target L(n) for the number of hits in the first n positions, up to sublinear loss. Draw distance graphs on finite prefixes of **the reference list only**. Theorem 1 specifies exactly which (e,L) are sound for every input A, without prescribing a common width. A finite optimum at each scale does not give a single witness for an infinite sequence of scales for free. Theorem 2 builds that witness. The same soundness test works when positions can move as on page 1.

The rules cover every good input. The coverage proof uses witnesses from the input. Applying a given sound rule needs only the occupation data. A universal decision algorithm for rule validity is impossible even at a fixed lower relative density of 3/4. The finite tests in this directory have explicitly specified domains.

| Result | Lean or written scope |
| --- | --- |
| Realization of any lower profile, including equality, against a prescribed set of forbidden distances | [QuotaTrack](QuotaTrack.lean), [QuotaFinite](QuotaFinite.lean) |
| Classification with or without a common width | [QuotaTheorem](QuotaTheorem.lean) |
| Sharp half-capacity criterion, coverage and original signature | [QuotaMajority](QuotaMajority.lean), [QuotaCover](QuotaCover.lean) |
| Edge test, exact range of missing sets and one list with no common width | [QuotaRange](QuotaRange.lean), [QuotaSeparation](QuotaSeparation.lean) |
| Free translations, fixed tolerance, upper bound on the resulting width | [QuotaMove](QuotaMove.lean), [QuotaRule](QuotaRule.lean) |
| Any upward closed objective on the positive recurring sets of a family of inputs | [QuotaUniversal](QuotaUniversal.lean), [QuotaSlots](QuotaSlots.lean) |
| Infinite clique reduction | [QuotaReduction](QuotaReduction.lean) and [QuotaRule](QuotaRule.lean). The continuous choice and coanalytic completeness are written on page 11. |
| Positive Banach density, undecidability example, common differences for the palette, packing example and automaton test | Written, pages 8–10. |

**[Weighted companion](PRICES.pdf)** · [Source](PRICES.tex). An independent written proof for countably many overlapping constraints on one set. This includes local word scores, upper and lower targets and different time scales. The test in [pricing.py](pricing.py) evaluates individual finite price objectives. It does not check the infinite theorem.

## Verification

Run the following from the repository root with the pinned Lean 4.36.0 on PATH.

```sh
python3 -IBS quotas/independent.py
python3 -IBS quotas/machines.py
python3 -IBS quotas/pricing.py
python3 -IBS quotas/sampler.py
python3 -IBS quotas/replay.py --checks-only
python3 -uIBS quotas/replay.py
```

The first four programs use only the standard library. The replay uses the existing pinned reference and Mathlib bootstrap. It checks the answer signature against the pinned question, builds 21 modules including Criterion from source, checks 127 new theorem axiom reports, rejects 27 altered targets and runs leanchecker --fresh on QuotaAudit. For offline use add --local-cache with the prebuilt library layout in the root guide. The weighted and automaton programs are finite checks separate from the kernel replay.

Javi Lopez coordinated this project with support from Magnific. Astra (OpenAI Codex) developed the mathematical arguments, Lean proofs, text and programs. Manuscripts and their TeX sources are [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See the main paper for prior work, particularly the anonymous December 25 paper on sparse sets and upper relative density.
