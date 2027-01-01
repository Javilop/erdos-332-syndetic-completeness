# When digital differences recur

[Seven-page paper](UNIONS.pdf) · [Lean targets](MixAudit.lean) · [Independent test](audit.py) · [GitHub Actions](https://github.com/Javilop/erdos-332-syndetic-completeness/actions/workflows/unions.yml)

This note addresses the recurrence question in the [review of sx98i4](https://erdosproblemaday.com/submission/sx98i4). It gives an exact digit criterion on a class of unions and a separate sufficient condition on arbitrary subsets of the naturals. Whether this and [the general graph theorem](../orbit/ORBIT.pdf) answer the original open-ended question remains a matter of mathematical judgement.

## A quick distinction

Start from an arbitrary binary directive. At each octal position use {0,1,3} in X for a zero and {0,2,3} for a one. Y always uses {0,2,4,6}. Put A = X ∪ Y.

* Each of X − X, Y − Y, X − Y and Y − X **stays fixed** as the directive changes. Both mixed spectra equal ℤ.
* If ones occur arbitrarily late, D(A) = ℤ. Otherwise D(A) has zero upper Banach density and periodically repeated holes of every length. With the constant zero directive, 29 = 65 − 36 in decimal is the first missing positive recurrent difference.
* Even after an arbitrary bounded displacement in both directions in the Hausdorff sense, the same yes/no test determines bounded gaps. The exact equality with ℤ is claimed only for the unperturbed example in the positive case.

For an arbitrary finite family, each digit mask must contain zero. All pieces share place values. Each piece must omit the top digit infinitely often, possibly at different indices. Check for **one fixed pair** (diagonal allowed) with both a shared positive digit infinitely often and full subtraction modulo the base at every sufficiently late position. For a finite cycle the comparison bits alone suffice. If the omission test fails, the rule does not apply. See the counterexample in base nine on page 4.

## Reproduce

From the repository root with Python 3 and the pinned Lean version:

```sh
python3 -IBS unions/unions.py
python3 -uIBS unions/replay.py --checks-only
python3 -uIBS unions/replay.py
```

The first command prints four small examples. The second checks the manifests and the independent Python tests without installing Lean. The third uses [the pinned dependencies](../revisions.txt), compiles 53 modules from source sequentially with one Lean thread, checks 68 new axiom reports, rejects 22 altered statements and runs `leanchecker --fresh` on MixAudit. No network is needed with a prepared cache as described in the root README. Supply `--local-cache /path/to/cache`. Option `--quick` omits the altered targets and fresh replay. Option `--lean-only` skips the automaton tests.

The build uses [the pinned FC reference](../reference/332.lean.txt) for definitions. The omitted conjecture from the upstream text is never used as a proof. Dependencies are the 17 modules through OrbScale and 18 RADIX modules through RadBridge. The 18 new modules include MixAudit. Only propext, Classical.choice and Quot.sound are allowed in the reports. The negative controls run in distinct namespace scopes in one Lean process. The script requires the expected mismatch in the lines of each altered statement.

## Review map

| Claim | Lean entry points |
| --- | --- |
| Place values, masks, separation of high quotients | [MixFamily](MixFamily.lean), [MixMargin](MixMargin.lean), [MixDead](MixDead.lean) |
| Exact decomposition into live pairs | [MixSplit](MixSplit.lean) · `Family.decomposition` |
| Ordinary block graph at every resolution | [MixLift](MixLift.lean), [MixSeam](MixSeam.lean), [MixPositive](MixPositive.lean) · `Family.scale`, `positive` |
| Combining periodic holes | [MixMissing](MixMissing.lean), [MixHoles](MixHoles.lean), [MixMain](MixMain.lean) · `repeated_holes` |
| Theorem 1 and ordinary versus recurrent multiples | [MixMain](MixMain.lean) · `decide_union`, `ordinary`, `subgroup`, `sufficient` |
| Exact width at every threshold | [MixWidth](MixWidth.lean) · `exact_width` |
| Mask code, representation by digits and cycle algorithm | [MixCode](MixCode.lean), [MixPeriod](MixPeriod.lean) · `by_digits`, `digit_test`, `cycle_test` |
| Octal example, arbitrary directive | [MixOctal](MixOctal.lean), [MixEqual](MixEqual.lean) · `ordinary`, `dichotomy`, `all_or_holes`, `same_pure`, `finite_switches` |
| Moving grids and bounded perturbations | [MixMoving](MixMoving.lean), [MixStable](MixStable.lean) · `moving_width`, `moving_sufficient`, `grids`, `perturbed` |
| Expanded signature and 68 axiom reports | [MixAudit](MixAudit.lean) |

Theorem 4 uses a sequence of masks only through position n. Any finite pair extends by arbitrary legal masks, for instance {0} in base 2. The hypothesis contains no constraint on the extension. The proof of the positive graph implication calls the actual ORBIT theorem. The independent subgroup proof also shows exactly what goes wrong when a pair is dead.

The upper Banach density estimates, topological observation, first missing value and base-nine boundary example are written arguments. They are outside the Lean claims. The test scripts do not supply axioms.

## Independent subtraction test

The implementation in [audit.py](audit.py) constructs a finite-state machine directly from ordered representations for a transient followed by a repeating list of levels.

1. Choose two pieces once. Read an output digit d from the least significant end. Subtract two allowed digits with incoming borrow c. The outgoing borrow c′ is determined by x − y − c = d − b c′. Keep the two piece indices and the phase.
2. On the infinite zero suffix, an ordinary word can finish exactly if a path of output zeros reaches borrow zero. Mark each zero step with a nonzero input digit that can still finish. Take its backward reachable set, then repeatedly remove states with no zero successor in that set. The remainder is precisely the set from which a marked step can be delayed arbitrarily long and still finish. This tests infinitely many **distinct** pairs, excluding mere zero padding.
3. Forget the first n output digits. Test whether every finite high word is then accepted for some low completion. This means that each aligned block of size Pₙ on the nonnegative axis meets D. Such a size exists exactly for bounded gaps, since every interval of length 2Pₙ there contains a whole block, and D is symmetric. The sequence of reachable subsets after forgetting digits is finite and deterministic, so repetition ends the search.
4. To check all high words, keep inclusion-minimal reachable subsets. An unaccepted suffix from a superset is also unaccepted from any subset at the same phase. The empty subset fails at once.

Checks comprise 7,728 constant systems with zero to three pieces up to base 7 (up to permuting pieces), 3,969 admissible ordered two-level systems with two pieces and bases 2 through 4, 700 deterministic varying systems and 254 octal words. These are 12,651 comparisons, with possible repetition. Additional tests include the first 4,096 nonnegative integers for several octal inputs and the top-omission guard. The independent machine establishes no general theorem about nonperiodic inputs.

## Credits

Javi Lopez coordinated the work with support from Magnific. Astra (OpenAI Codex) developed the mathematics, proof, manuscript, implementation and checks. The paper is [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See the [root repository](../README.md) for code and third-party notices.
