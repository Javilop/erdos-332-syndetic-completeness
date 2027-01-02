# Hamming profiles of consecutive gaps

[Paper](PROFILES.pdf) · [Lean proof](Profiles.lean) · [Expanded targets](ProfilesAudit.lean) · [Finite checks](audit.py) · [Public workflow](../.github/workflows/profiles.yml)

**Start with Theorems 3 and 4 on page 3.** A row count alone decides exactly when a family with prescribed Hamming distances forces bounded gaps. At low growth the very same distance matrices can give the two extremes, only zero or all the integers. At the sharp numerical threshold, one extra row per successful scale changes the guaranteed width. See the six rows and the seventh on page 7.

At scale `p`, take the consecutive gaps in `[Lp⁵, L(p+1)⁵)`, remove those above `pL`, and write the remaining symbols `floor((g−1)/L)` in chronological rows of length `p`. The table must fit exactly. For general sets the only statistic used after recording the shape is the total number of agreements between rows in the same column, including the diagonal. Independent permutations of the alphabet in each column preserve all the data used by the test.

The forward estimate is the classical Plotkin bound. The extremizers use Denniston arcs and the correspondence between equidistant codes and resolvable designs. The references and the separate contribution to recurring differences are on pages 8–9. The classification is universal over sets realizing those data. It does not characterize each individual set with bounded gaps.

## Review map

| Claim | Lean |
| --- | --- |
| All short consecutive gaps, in order | [Entry](Profiles.lean#L136), [Read](Profiles.lean#L141) |
| Theorem 2, one global inequality and signed width | [Pass](Profiles.lean#L148), [column](Profiles.lean#L39), [hits](Profiles.lean#L65), [Pass.wide](Profiles.lean#L210) |
| Theorem 1 and sharpness by one row | [from_bound](Profiles.lean#L101), [one_row](Profiles.lean#L1118) |
| Finite field construction and exact threshold | [Arc.size](Profiles.lean#L704), [Arc.table](Profiles.lean#L771), [exact_threshold](Profiles.lean#L864) |
| Realizing the data and excluding unintended late differences | [Layout.read](Profiles.lean#L362), [Layout.late_pair](Profiles.lean#L372) |
| Theorem 3, nonvacuity, growth criterion and opposite spectra | [Rate](Profiles.lean#L403), [classification](Profiles.lean#L921), [extremes](Profiles.lean#L1211) |
| Theorem 4, every dyadic level and one simultaneous obstruction | [witness](Profiles.lean#L962), [sharp_rate](Profiles.lean#L1030) |
| Answer predicate with the catalogue signature | [erdos_332](Profiles.lean#L1134), [failure on the full set](Profiles.lean#L1219) |

This is a standalone candidate answer to the [main question](../reference/332.lean.txt). Its only local import is [Criterion](../Criterion.lean). Build it separately from the other candidates defining the same answer name. The extra integrality bound of Proposition 5, the comparison keeping only row counts and the density remarks have written proofs. Whether the scope answers the intended question is for readers to assess.

## Reproduction

From the repository root with Python 3.11 or newer, run the offline consistency tests or the full Lean 4.36.0 replay.

```sh
python3 -uIBS profiles/replay.py --checks-only
python3 -uIBS profiles/replay.py
```

The [verifier](replay.py) checks file hashes and the pinned definitions, builds three modules, checks 70 axiom reports, tests 59 alterations of 17 expanded statements and runs a fresh kernel replay. It uses one Lean thread. The finite Python experiments reconstruct the examples for fields of orders 2 through 64 in powers of two. They are regression tests.

Javi Lopez coordinated this work with support from Magnific. Astra (OpenAI Codex) developed the mathematical argument, manuscript, formal proofs and checks. The manuscript is licensed under CC BY 4.0. The source of the Formal Conjectures definitions and their Apache 2.0 licence are recorded in [Criterion.lean](../Criterion.lean) and [the licence file](../LICENSE-Formal-Conjectures.txt).
