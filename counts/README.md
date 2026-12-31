# Exact gaps from ternary digit counts · Erdős 332

[Paper](COUNTS.pdf) · [Lean targets](CountAudit.lean#L15-L65) · [Width algorithm](counts.py) · [Independent check](independent.py) · [GitHub Actions](https://github.com/Javilop/erdos-332-syndetic-completeness/actions/workflows/counts.yml)

For a set A, m(A) is the smallest positive M such that every M consecutive signed integers contain a difference represented infinitely often in A. Take m = ∞ if no M works.

Keep only ternary integers with digits 0 and 1. Count the ones in each residue class of positions modulo r, starting at the units digit. Choose any Presburger predicate on those r counts. This gives a sparse class with both outcomes. It includes examples in which neither A nor its positive recurrent differences are automatic in any integer base.

**Result.** The count vectors that support arbitrarily deep pairs decide syndeticity and give the exact optimal width. The same calculation works for common differences. The [automata theorem on sample families](../patches/BLOCKS.pdf) concerned a different quantifier, a guarantee on every input. Here the input is specified by the user. For another approach to arbitrary sets using colourings see [kgwdonkey's proposed characterization](https://github.com/google-deepmind/formal-conjectures/pull/12720). This supplement gives a partial result for Erdős 332.

## Run the exact width calculation

From this directory, in a new virtual environment, use Python 3.12 or 3.13 on x86-64 Linux, or Python 3.13 on Apple silicon. The hash list pins the three corresponding binary wheels of islpy.

```sh
python3.13 -m venv /tmp/ep332-venv
PY=/tmp/ep332-venv/bin/python
"$PY" -Im pip install --no-deps --only-binary=:all: --require-hashes -r requirements.txt
"$PY" -IB counts.py '{[x,y,z]: (x=y and x%6=0) or (x=z and x%6=1)}'
"$PY" -IB counts.py '{[x,y,z]: (x=y and x%6=0) or (x=y+1 and x%6=1)}'
"$PY" -IB counts.py '{[x,y,z]: (x=y and x<=z and x%4=0) or (x=z and x<=y and x%4=1) or (y=z and y<=x and y%4=2)}'
```

Expected values of `m` in order are **59**, **null** (infinite), **523**. The first two commands differ in one equality. The third is more expensive. In the first example, the least working two-hit parameter is 3. It remains 3 when adding unused colours, even though the width grows exponentially.

* Supply a nonempty list of filters as separate command-line arguments for simultaneous recurrence. Each argument uses [isl integer set syntax](https://libisl.sourceforge.io/user.html) with the same positive number of coordinates, no free parameters and no nested spaces. Nonnegativity of the counts is imposed automatically. An empty set is allowed.
* `radius` is the least covering radius of the tail set in the count lattice with the maximum norm. `depth` is the first low block size in digits that guarantees a hit at every offset. `cells` counts distinct summary values there. Only `m` is the optimal one-dimensional width.
* `tail` eliminates the common depth, `radius` decides finiteness, `overlay` joins block summaries, and `adjacent` handles unbounded carries. The solver is exact integer set arithmetic. For complicated formulas the partitions can grow substantially. A computation that runs out of resources provides no verdict.

## Verification

```sh
"$PY" -IBu examples.py
python3 -IBS independent.py
```

The first command compares the calculation with literal balanced words and a finite carry graph for 372 periodic filters and 372 masks. It checks both branches separately, finite changes, simultaneous recurrence, the infinite and finite families for r from 3 to 8, and the three-face example for moduli 1 through 4. The second runs the independent three-face calculation and explicit witnesses alone with the Python standard library. The three-face scan tests all orderings, small coordinate separations and residue representatives for large separations as justified in Section 7 of the paper. Its 523 is witnessed at a boundary of two length-729 blocks.

### Lean 4.36

From the repository root, with the [pinned Lean toolchain](../lean-toolchain) and Python 3.10+ available, run

```sh
python3 -IBS counts/replay.py --checks-only
python3 -IBS counts/replay.py
```

The second command fetches the pinned dependencies. For offline use append `--local-cache DIR` with the [root cache layout](../README.md). The Lean check is independent of islpy. It compiles the 45 modules in the dependency closure from source, checks 47 axiom reports, tests 16 changes of statements with the proofs left in place, and runs `leanchecker --fresh` on CountAudit. The mutation checks test sensitivity of the proofs to their statements. They do not prove that the modified statements are false.

| Claim | Where to check |
|---|---|
| Input and signed words | [CountWords](CountWords.lean), [CountForce](CountForce.lean) |
| Padding and transfer of finite missing patterns | [CountPad](CountPad.lean), [CountWindow](CountWindow.lean), [finite_transfer](CountAudit.lean#L15) |
| Every width, including intersections | [all_widths](CountAudit.lean#L21) |
| Relative density in the count lattice | [CountLattice](CountLattice.lean), [CountBlocks](CountBlocks.lean), [CountNet](CountNet.lean), [lattice_test](CountAudit.lean#L29) |
| Same-pair two-hit test for a family | [two_hit_family](CountAudit.lean#L37) |
| Cyclic positions, zero upper Banach density and progression avoidance | [cyclic_test, cyclic_width, cyclic_sparse](CountAudit.lean#L52-L65) |

In Lean, `deep` is the tail condition in padding coordinates. [deep_iff](CountLattice.lean) relates it to `tail` in signed coordinates. The Lean proof applies to any arrangement in which each colour occurs arbitrarily far out, with arbitrary filters. The written algorithm uses periodic colours and finitely many Presburger filters. The computation of m, cone criterion, explicit examples, proof of nonautomaticity and decision argument for the two-hit parameter are written mathematics. The general algorithm for the latter parameter is not implemented. See [Section 7](COUNTS.pdf) for scope and sources.

Javi Lopez coordinated this project with support from Magnific. Astra (OpenAI Codex) developed the mathematical arguments, Lean proofs, software and exposition. The article and its LaTeX source are [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
