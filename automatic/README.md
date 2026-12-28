# When do recurring differences have bounded gaps? · Erdős 332

A recurring difference has infinitely many representations as a difference from the set. We give sufficient conditions stated in terms of **which individual entries occur**, and finite tests for two universal questions on automatic sets. Positive upper Banach density is enough for the first condition below, but it is unnecessary.

## A condition on arbitrary sets

Write P₀ for the positive integers whose base-15 words have the form

```text
1  [U block]  1  2  [V block]
U = {0, 2, 4, 11, 14}       V = {0, 2, 6, 9, 14}
```

Each block has length divisible by eight, possibly zero. Keep a word if its count of the digit 14 is divisible by three.

For each input A, suppose there is a constant K such that for every nonempty finite F in P₀ some translate t + F, with t ≥ 0, has at least |F| / K points in A. Different inputs can use different K and t.

**Conclusion.** Any finite family of such inputs has syndetic common recurring differences. Even if each input is split into finitely many pieces, one can pick one piece per input so that the common recurring differences contain every positive difference from some infinite sequence inside any prescribed thick set. The choices of pieces precede the thick set. The sequence may depend on it. A thick set contains arbitrarily long intervals.

* [Thinning, p. 2 and Theorem 10 in §8](THINNING.pdf) proves this via finite covers and synchronized components. Averaging proves the hypothesis at positive upper Banach density. P₀ itself passes with K = 1 yet has zero upper Banach density and infinitely many pairwise disjoint translates. The comparison with earlier extensible patterns is in §8.
* [Theorem 1 and §§2–7](THINNING.pdf) decide whether **all** automatic subsets of positive relative density of a given automatic set have syndetic recurring differences. There is no bound on the number of states of those subsets. The same test applies with upper or lower relative density, using the same base. Arbitrary thinnings behave differently. At zero upper density one can keep at least 1−ε of every prefix and still lose arbitrarily long intervals even against the original set.
* [TeX](THINNING.tex) · [Finite test](thinning.py). Call `classify(base, graph, final)` on an infinite language of canonical digit words. Each row of the partial deterministic graph is a dictionary from digits to next states, starting at state zero. The result gives the decision and the individual tests on marked tuples. Section 7 explains how one connector digit can reverse the decision.

## A finite witness for common differences

[Paper](MATCH.pdf) · [TeX](MATCH.tex) · [Verifier](match.py)

Fix any finite family of uniformly recurrent binary sequences. For the two-list test with k = l = 2, **one common match for every pair of masks on a single finite prefix** is necessary and sufficient for all passing inputs A to have syndetic common recurring differences with the family. For instance, it suffices to find the spacings 3, 6 and 9 in each partner, even at unrelated positions. A counterexample on page 4 explains why infinitely many repetitions alone are insufficient.

From this directory use `from match import witness` and `witness(3,[0,3,9],[7,13,16])`. Pass the mask length followed by lists of positions occupied in the partners. A positive answer certifies the conclusion assuming uniform recurrence. A negative answer only concerns the finite search given. The script compares the implication graph with exhaustive enumeration for all 66,064 sets of allowed cross sums at lengths 2, 3 and 4.

For arbitrary partners, weight a spacing by the minimum upper Banach density of its starting points across the partners. If η is the best single-match threshold forced by finite prefixes and ρ the supremum of thresholds forced with bounded gaps uniformly over passing A, Theorem 2 gives **η² ≤ ρ ≤ η**. Every point in the region occurs even for one uniformly recurrent partner. These are written proofs using the rotation theorem below.

## Rotation conditions and arithmetic progressions

[Paper](FILTERS.pdf) · [TeX](FILTERS.tex) · [Lean statement](SplitAudit.lean) · [Periodic witness](periodic_check.py) · [Finite tests](filters.py) · [Window certificates](intervals.json)

For k = l = 2 in the two-list condition below, which extra conditions on a positive recurring difference d preserve bounded gaps **for every passing input**?

* For any fixed residue r modulo m, the condition d ≡ r mod m works exactly when m is odd. For example, every 127 consecutive positive integers then suffice for any prescribed residue modulo three.
* For an open rotation condition, Theorem 2 gives a finite criterion. Its input consists only of a power of two q and the cosets S touched by the open set, as defined in §3. Given this data, run `from filters import works` in this directory and call `works(q,S)` for the positive half-line. Also check the negative of S for the two-sided question. No inference of connected components from approximate real numbers is assumed. The verifier compares the criterion with direct enumeration for all 278 choices of S at q = 1, 2, 4 and 8.
* Section 7 covers common differences with any finite collection of open rotation sets. Theorem 4 gives the exact maximum cyclic gaps for both positive and signed differences occurring in infinitely many distinct values. The finite upper certificates use 4,678 endpoint choices across 704 windows. The checker also rejects two corrupted rows.

The rotation and residue laws are written proofs. For the unfiltered problem Lean proves the **optimal width six** in [SplitAudit.main](SplitAudit.lean), with the hypothesis and conclusion expanded. The periodic witness in [SplitLower](SplitLower.lean) uses 34 residues modulo 1,024 and omits 110 through 114 in its differences. [SplitUpper](SplitUpper.lean) proves sufficiency without any periodicity assumption. [Definitions](SplitDefs.lean).

## Two lists with independent deletions

[Proof in four pages](SPLIT.pdf) · [TeX](SPLIT.tex) · [Examples and finite checks](sharp.py)

Read the binary digits of i in base four to get x(i) = 0, 1, 4, 5, 16, … and put y(i) = 2x(i). Use positive integers k and l. In each finite prefix of the lists

```text
t + x(i)     and     t − y(i)
```

ask for a common centre t ≥ 0 such that A hits every k consecutive entries on the right and every l on the left. The centre may change with the prefix. This test on individual entries gives the following **best possible** width for a window guaranteed to hit the recurring differences.

> 1 + c + d + max(c, d), where c = x(k−1) and d = y(l−1).

For k = l = 2 the width is six. Even the extremal examples can have zero upper Banach density and a partition into two colours **neither** of which has syndetic recurring differences. Thus this sufficient condition can apply beyond any hypothesis forcing a successful colour in every finite colouring, including the extensible-pattern theorem cited in §4. Requiring bounded gaps even after intersection with 4ℤ gives an exact boundary. Only k = l = 1 guarantees it. The proof for arbitrary k and l is written. The case k = l = 2 now has a Lean proof above.

## A sharp formula in Lean for a single list

[Paper](SHARP.pdf) · [TeX](SHARP.tex) · [Expanded Lean statements](CantorAudit.lean) · [Exact width](CantorExact.lean)

Read the binary digits of i in base three to get e(i) = 0, 1, 3, 4, 9, … . For each finite prefix suppose one translate meets A at least once in every k consecutive list positions. Again the translate and choices may change with the prefix. For all k ≥ 1 the best universal width is **1 + 3e(k−1)**. At k = 3 it is ten. The condition makes sense for arbitrary A, without assuming that A is automatic.

* Lean proves both directions of this universal width formula, with an extremal subset of the list. See `Erdos332.CantorAudit.main`, `extremal` and the proofs for [digits](CantorDigits.lean), [upper](CantorUpper.lean) and [lower](CantorLower.lean) bounds.
* [Brown332](Brown332.lean) proves the full-list criterion under doubling. [Carry332](Carry332.lean) proves the conditional transfer across centres. The general deletion theorem for variable weights, the sharp boundary for the converse and the examples in §§5–7 are written proofs. Section 8 identifies prior qualitative implications and the quantitative advance.

## Allowing bounded runs of deletions

[Paper](RUNS.pdf) · [TeX](RUNS.tex) · [Lean transfer lemma](CellWindow.lean) · [Calculate a bound](runs.py)

List the nonnegative integers having at most one 2 in base three. Suppose for each finite prefix, one translate of it contains an entry of A in every 100 consecutive list positions. Then every **727 consecutive integers** contain a recurring difference of A. The translate and the choices may change with the prefix. This test on A uses no differences.

Theorem 1 computes the order of the worst gap for any automatic generator whose recurring differences have bounded gaps. The selections may be arbitrary. Theorem 5 proves a sharp distinction for automatic generators of zero upper Banach density. As soon as the permitted run length tends to infinity, gaps can become unbounded even with 99.9% retention in every prefix. These are paper proofs. Lean proves the upper bound in Lemma 2 for arbitrary translated cells.

Run from this directory, with the input format below.

```sh
python3 -B runs.py one-two.json 100
python3 -B runs.py parity.json 25
```

The first command returns scale 5, cell size 243, capacity 112, index width 1 and bound 727. The second returns 12,286 as an upper bound. Each input machine is treated separately. The program finds the first successful scale by counting continuations and testing recurring gaps of the corresponding sets of prefixes. It returns `null` for the bound if the full set already has unbounded gaps. The asymptotic exponents in Section 4 are derived in the paper. The program computes the bound for a specified positive integer k.

## Two sufficient conditions checked in Lean

[Occupancy and successive refinements](ODD.pdf) · [TeX](ODD.tex) · [Eight statements](DigitAudit.lean) · [First proof](Odd.lean) · [Second proof](Canopy.lean)

1. Use the base-four strings of zeroes and ones with an odd number of ones. Ask for arbitrarily late translates of each finite prefix of those numbers together with their doubles. Every five consecutive integers then contain a recurring difference. A seven-state example has no nonconstant three-term arithmetic progressions and misses 433 through 436, so five is best possible. Proposition 2 shows that **both** its recurring differences and their complement have a Ramsey property under every translate.
2. Use two families of occupied cells of length c with complementary lifting conditions. The gap bound is 3c−2. Proposition 4 gives equality for every c ≥ 1.

Lean covers the first occupancy implication, its sharpness, the explicit example and its progression exclusion. For the second test Lean proves the implication and bound. The sharpness of the second bound, Ramsey and Bohr results, all asymptotic statements and the general automaton theorems have written proofs. Finite tests supplement those proofs.

## A finite test for adjoining dense sets to automatic sets

[Read the paper](AUTOMATIC.pdf) · [TeX source](AUTOMATIC.tex) · [Python implementation](automatic332.py)

For a set of nonnegative integers, a recurring difference has infinitely many representations as a difference from that set. Given a finite list of sets recognized by digit automata in one base, this algorithm answers two questions.

1. Do their common recurring differences have bounded gaps? If so, what is the least gap bound?
2. Will bounded gaps persist after adding **any finite list** of sets of positive upper Banach density? The added sets can be arbitrary and the resulting bound can depend on them.

The first decision is an instance of standard automatic arithmetic. The main result addresses the second one. A finite list of residue graphs suffices. Failure produces one explicit periodic obstruction. Acceptance also gives a sufficient hypothesis for unrestricted inputs containing translates of arbitrarily long initial segments of the automatic models.

The [historical question](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=46) on printed p. 50 of Erdős and Graham asks for weaker hypotheses on finite families. This paper gives an exact answer to the extension question above for automatic common spectra. It makes no claim to a finite test for unrestricted sets or to a classification of every weaker conclusion.

### Run the examples

Use Python 3.11 or later in this directory. The programs use only the standard library.

```sh
python3 -BI automatic332.py parity.json
python3 -BI automatic332.py mod3.json
```

Both examples have ordinary optimal bound 2 and counting function of order √x. The first passes the universal test. The second fails even after adjoining the multiples of three.

Each file contains a nonempty JSON list of deterministic digit automata in a common base. In each object, `rows` has one row per state and one entry per digit from 0 to b−1. Its entries are the target state numbers starting at 0. Read from the most significant digit. State 0 is initial and digit 0 must fix it. The list `final` contains the accepting state numbers. For example, the following input specifies the nonnegative multiples of two in base two.

```json
[{"rows": [[0, 1], [0, 1]], "final": [0]}]
```

The result contains the following fields.

- `spectrum_states` counts states of the minimized automaton for the common **positive** recurring differences.
- `ordinary_syndetic` and `ordinary_gap` concern the signed question before adding any new input. The gap is the greatest distance between consecutive hits of the signed set or `null` if there is no bound.
- `universal` answers question 2. Each pair in `tests` records a modulus coprime to the base and the number of reachable vertices examined for it.
- On failure, `failure.d` and `failure.zero_digits` give a single failing partner consisting of all multiples of `d * base ** zero_digits`. The remaining fields locate a terminal component and a missing cyclic class in the program's graph enumeration. A smaller period can also fail.

Building the spectrum automaton may involve an exponential subset construction. Once the spectrum has N states, the universal test uses at most N graphs of at most N² vertices each. This size bound concerns the universal test after building the spectrum.

## Verification from the repository root

```sh
python3 -uIB automatic/replay.py --checks-only
python3 -uIB automatic/replay.py
```

The first command runs the Python checks without downloads. The second includes them and rebuilds seventeen Lean modules (including the shared Criterion) in a fresh directory, using the pinned toolchain and dependencies in the [root instructions](../README.md). With an existing pinned cache, append `--local-cache /path/to/cache`. The two commands are alternatives. The separate `digit-notes` job runs the second command on GitHub.

* [Replay](replay.py) checks the inventory, the same base definitions used in the original repository, 129 axiom reports, 30 deliberately corrupted or missing reports and 24 changes of theorem targets. It finishes with `leanchecker --fresh` on DigitAudit, CellWindow, CantorAudit and SplitAudit.
* [Exact examples](sharp.py) checks 1,224 periodic constructions, 39,648 selections, 65,536 bit decompositions, 1,405 legal masks and 64 sharp two-list examples.
* [Runs](runs.py) tests 297 capacity values against the formulae in Section 6, five failing single branches and 2,343,432 translated-window inequalities.
* [Residues](check332.py) compares tests on 1,053 machines and 16,848 residue cases. [Density](density332.py) checks rational multipliers, periodic sets, partner pairs and valuation windows.
* [Carry tests](cross_check.py) and [independent component tests](independent.py) compare implementations, including 3,072 small automata. [Obstructions](obstruction.py) checks the order and packing example in §8 of the thinning paper.
* [Odd example](check_odd.py) compares 65,536 positive differences, checks seven pairs of close cells in the sharpness construction and samples the translated-difference argument.

For the PDFs, run `tectonic --untrusted` on each source in this directory. The [checksums](SHA256SUMS) identify the distributed copies. Rebuilding can change PDF metadata.

## Credit and limits

Javi Lopez coordinated this work. OpenAI Codex (Astra) developed the arguments, drafted the papers and wrote and tested the programs and formal proofs. Additional Codex sessions checked selected arguments. Earlier results and the methods used from them are cited in the papers. These are proposed results for the [question](https://erdosproblemaday.com/problem/332). Acceptance is a matter of mathematical judgment.

The eight papers and their TeX sources are released under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The [Formal Conjectures reference material](../LICENSE-Formal-Conjectures.txt) retains its own terms.
