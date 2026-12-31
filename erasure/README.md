# Optimal lower density thresholds · Erdős 332

[Nine-page paper](ERASURE.pdf) · [TeX](ERASURE.tex) · [Finite checks](https://github.com/Javilop/erdos-332-syndetic-completeness/actions/workflows/erasure.yml) · [Separate Lean selection result](../selection/SelectAudit.lean#L8-L66)

Let A be any infinite reference set. Choose a sequence of weighted tests of individual sites in A. Test n has total weight one and the largest weight times log(n+2) tends to zero. The tests may overlap and need no common ordering of sites. Find the smallest p such that a strict lower fraction above p forces bounded gaps in the recurring differences of every input B.

The answer is **1/κ(A)**, including zero for infinite κ. For each thick set T of positive distances, look at the largest size of a finite shape occurring arbitrarily far out in A with all its positive differences in T. Take the minimum of these suprema over T. This is κ. At value one for the threshold there is no nonvacuous guarantee. The result uses a strict inequality throughout.

* A single increasing list with uniform prefix weights attains the optimum. Page 4 gives a computable example at each threshold 1/k for k ≥ 2. Once the list is fixed, checking B requires only occupancy counts.
* Holding both the entire recurring difference set and upper Banach density fixed, the optimal threshold can still be 1/2, 1/3, 1/4, … or 0.
* A common finite width for all passing inputs requires a threshold of at least 1/2. With a good reference set this is sufficient and the best width at 1/2 is exactly the reference width.
* Replacing the small-weight limit by a bounded product can change the answer from 1/2 to 0.

The difficult direction is the converse for arbitrary tests. Pages 5–7 construct a thinner thick set of distances, interpolate the two distance graphs using random cuts and a coloring, then round the finite laws to one set meeting the asymptotic lower bound across the entire sequence while avoiding recurrence on the thinner set.

## Verification and scope

The paper is self-contained and **written**. The [Lean proof in selection](../selection/README.md) is for selecting a majority list by stabilization and the obstruction to continuous selection. It does not certify the weighted lower bound or the full spectrum. The case κ ≥ 2 alone restates syndeticity. The new proposal is the entire threshold classification, subject to review of its scope and priority. The December 25 paper on sparse sets and upper relative density is credited on page 9.

Run the following from the repository root using Python 3.10 or later.

```sh
python3 -IBS erasure/levels.py
python3 -IBS erasure/fractions332.py
```

[levels.py](levels.py) checks a constructive finite version of the interpolation. It outputs colors for the narrow bands and a matching-size clique for the broad bands on a retained set. A separate checker validates both certificates. [fractions332.py](fractions332.py) integrates over all offsets and colors on small examples, checks the guard calculation, generates the explicit tests on page 4 and exhausts small boundary examples. These computations are checks on the arguments and examples.

Javi Lopez coordinated this project with support from Magnific. Astra (OpenAI Codex) developed the mathematical arguments, paper and programs. Manuscript and TeX under CC BY 4.0.
