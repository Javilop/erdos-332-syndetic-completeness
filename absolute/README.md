# One bit of feedback for recurring differences

[Paper](ABSOLUTE.pdf) · [Lean statements](LawAudit.lean#L9-L92) · [Formal answer](LawDirect.lean#L8-L27) · [Finite algorithm](observer.py) · [Public replay](https://github.com/Javilop/erdos-332-syndetic-completeness/actions/workflows/absolute.yml)

This is a proposed answer to the [main question](../reference/332.lean.txt) for arbitrary subsets of the natural numbers. The proof uses no reference set. The mathematical assessment of a sufficient condition remains open to review.

## The test

Each date has two predetermined panels. A panel contains several disjoint finite sets of sites, called cells. Compute the fraction of occupied sites in each cell of the proposal. Send a single bit to the switch indicating whether all those fractions reach the threshold assigned to the date. This can take many membership queries.

Keep the proposal if its bit is positive and its depth sets a strict record among positive replies at the same level. Otherwise keep the reserve. Decisions depend on a finite prefix and are final. See pages 3–4 of the paper for the sites, thresholds and scheduling.

Require a fixed margin above one half in **every cell of the retained panel on infinitely many dates**. This criterion is necessary and sufficient. It gives no stopping test on a finite word.

* For a positive integer `m`, `scores` asks for a fraction at least `(m+1)/(2m)` infinitely often. On truthful feedback this is equivalent to every interval of `m` consecutive integers meeting the set of infinitely represented differences. Level zero uses one half and detects infinite sets.
* Even on **any** stream of replies, `clears` suffices for that same bound. It requires fractions strictly above `(m+2)/(2m+2)` infinitely often and permits each cell its own forward translate. The set being counted need not have supplied the replies. Allowing a hit up to `q` places to the right costs at most `2q` in the width.
* A bounded number of simultaneous counts can certify exactly the sets of positive upper Banach density. Any unbounded allowance suffices if the observation dates may be chosen in advance. Even a countable menu of fixed sound tests by increasing local events misses a set with every difference recurring. A switch sound for all advice needs a growing number of persistent states. Arbitrarily slow growth suffices.

## Proof map

| Modules (prefix `Law`) | What is checked |
| --- | --- |
| [Site](LawSite.lean), [Form](LawForm.lean) | Decode the first `t` requests using `Nat.pair`. Each has `t` blocks with a free pair and a pair for each requested distance. Sites increase strictly. |
| [Earn](LawEarn.lean), [Plenty](LawPlenty.lean), [Ceiling](LawCeiling.lean) | Existence of high scores at every depth and the eventual upper bound even under separate forward shifts. |
| [Switch](LawSwitch.lean), [Clock](LawClock.lean), [Width](LawWidth.lean), [Direct](LawDirect.lean) | Record rule, finite prefix, exact comparison levels, robustness and the main `erdos_332` signature with the proposed answer. |
| [Pairs](LawPairs.lean), [Blind](LawBlind.lean), [Choice](LawChoice.lean) | Sparse diagonal obstruction to countable families of fixed sound increasing tests. |
| [Ramsey](LawRamsey.lean), [Paths](LawPaths.lean), [Bridge](LawBridge.lean), [Memory](LawMemory.lean) | A finite set of checkpoint labels with local increasing flags reduces to fixed tests by Ramsey and concatenation of paths. |
| [Menu](LawMenu.lean), [Cut](LawCut.lean), [Thin](LawThin.lean), [Dense](LawDense.lean), [Budget](LawBudget.lean) | Simultaneous deletion, positive density and the exact classification `fitsBudget` for finite lists. The deletion argument adapts [Anonymous, Theorem 4.1](https://erdos-332-recurrent-differences.sublimesesame10.chatgpt.site/RecurrentDifferences.pdf). |
| [Resources](LawResources.lean), [Audit](LawAudit.lean) | Delayed observation under slow resource growth and public theorem statements. |

The paper gives the real limsup formulation of the rational bounds, the passage from a physical switch to checkpoint paths, arbitrary probability weights, sharp examples and the finite optimization proof. These parts are written arguments. The Python program is a companion implementation. The later progression variant of the formal question is outside this package.

## Reproduction

Run from the repository root with Python 3.10+ and Lean 4.36.0 for the full check.

```sh
python3 -IBS absolute/replay.py --checks-only
python3 -uIBS absolute/replay.py
python3 -IBS absolute/observer.py --test
python3 -IBS absolute/observer.py --bits 010110 --depth 1 --level 2
```

The example finds sites 1, 2, 3 and 4 with three hits. The finite optimizer may choose sites after looking at the input. Only the literal schedule has the one-bit communication guarantee.

The full replay checks the manifests and the pinned question signature, runs the finite tests, rebuilds 28 modules including five shared dependencies, checks 151 axiom reports, verifies rejection of 23 altered targets and runs fresh kernel replay. The optional `--local-cache PATH` reuses a compatible library cache. The project modules are rebuilt.

The paper can be typeset from [ABSOLUTE.tex](ABSOLUTE.tex) with the two included PDF figures using Tectonic. [Figure source](figures.py) uses ReportLab.

Javi Lopez coordinated this project with support from Magnific. Mathematical development, proofs, writing and code by Astra (OpenAI Codex).
