# A bounded-rise example outside two sufficient conditions

Let D(A) denote the signed differences with infinitely many representations
in A. On infinite sets this is exactly the symmetric set in the
[Erdős Problem a Day working report, §4, (16)](https://erdosproblemaday.com/report/332).
The report obtains bounded gaps if finite sets of integers whose pairwise
nonzero differences avoid D(A) have bounded size. Its equation (17) is the
avoidance condition. Equivalently, one asks how many translates A−f can be
chosen with pairwise finite intersections.

**Result.** There is a strictly increasing sequence of natural numbers with
range A of zero upper Banach density. Its consecutive gaps are unbounded,
return to values at most two and increase by at most three at each step.
For this same A the following assertions hold.

* Every three consecutive integers meet D(A).
* There is a strictly increasing sequence of translations F with
  Fᵢ−Fⱼ outside D(A) for all i ≠ j. The first difference F₁−F₀ equals 68.
* Neither alternative of the [Formal Conjectures progression test](https://github.com/google-deepmind/formal-conjectures/blob/dcfa7ca3db5d975578c930a07ceb4fe03eaa857f/FormalConjectures/ErdosProblems/332.lean#L63-L150) holds.

Thus [bounded rises with returning small gaps](RISE.md) give the conclusion
even when neither of the other two hypotheses applies. Both
implications remain valid. This example leaves open whether every pair of
consecutive integers already meets D(A).

## Choose the displacements

Write $T_n=n(n+1)/2$. Set $F_0=0$. Given $d=F_j$, put
$N=T_{d+3}+d+5$ and $F_{j+1}=T_N+d+2$. Successive translations are at
least three apart. Choose bits $e_n$ in order to avoid every equality

$$T_n+e_n+F_i=T_m+e_m+F_{j+1}\qquad(m<n,\ i\le j).$$

A possible equality requires $|T_n+F_i-T_m-F_{j+1}|\le1$.
As $F_i\le d$, we have $T_n\ge T_N+1$, hence $n\ge N+1$ and

$$T_m\ge T_{N+1}-F_{j+1}-1=N-d-2=T_{d+3}+3.$$

In particular $m>d+3$. Also $T_n-T_m\ge n$ gives $n\le F_{j+1}+1$.
The disjoint intervals $F_j+3<n\le F_{j+1}+1$ determine j uniquely
whenever a collision is possible. For this j the candidate values of
$T_m$ lie in an interval of width at most $d+2$. Consecutive triangular
numbers in the permitted range are farther apart. With m fixed, $F_i$
lies in an interval of width two. This determines i as well.

At most one triple $(m,i,j)$ can therefore obstruct the choice at n,
and the already fixed $e_m$ rules out at most one bit. Set $e_n=1$
exactly when zero would collide. The search uses only $m,i,j<n$ by the
range estimate and $j\le F_j$. In particular $e_0=0$.

## Repeat the same displacements in every block

Put $s_k=k(k+1)(k+2)/6$, $u_t=T_t+e_t$ and

$$a_{T_k+t}=s_k+u_t\qquad(0\le t\le k).$$

The next block begins at $s_k+T_{k+1}$. In the original sequence with
all bits zero the gaps in block k are $1,2,\ldots,k+1$, including
the crossing gap. Each changes by at most one. A gap initially equal
to one starts with displacement zero, so the sequence stays strictly
increasing. Upward jumps are at most three, the initial gaps are at most
two and the crossing gap out of block k is at least k.

The range A lies in the union of the original set and its translate
by one. Both have zero upper Banach density by [the block count](RISE.md).
Any model passing either progression test with error C for A would give the same model for
the original set with error C+1, since only the approximation bound changes.
[The progression estimate](SEPARATION.md) rules this out.

## Identify the differences and the missing shifts

For every positive d,

$$d\in D(A)\quad\Longleftrightarrow\quad d=u_n-u_m\text{ for some }m<n.$$

For the forward direction choose a witness whose smaller member is in a
block $k\ge d+1$. The crossing gap exceeds d, so both points are in that
block. Conversely, every block of index at least n repeats both positions.
In particular $u_{n+1}-u_n\in[n,n+2]$ for every $n\ge0$. Reflection
and the recurring difference zero handle all signed windows.

The avoided equalities exclude every positive translation difference.
Symmetry treats the other sign. A common point z of $A-F_i$ and $A-F_j$
would give the pair $(z+F_i,z+F_j)$ of difference $F_i-F_j$. There
are only finitely many such pairs for each $i\ne j$. Thus every finite
initial segment of F satisfies (17). For $j=0$ the formula gives $N=11$
and $F_1-F_0=68$, so the single-integer window starting at 68 fails.

## Lean map

* [Lacunary332.lean](Lacunary332.lean) proves `Near.unique` and `shifts_avoid` by bounded search and strong recursion.
* [Transfer332.lean](Transfer332.lean) proves `excluded_near` and `sparse_near` for every subset of the two translates of the original set.
* [Double332.lean](Double332.lean) defines `moved`, proves `recurring_iff`, gives packings of any size in `arbitrary_packing` and assembles `double_separation`.
* [Window332.lean](Window332.lean) proves `finite_intersection`, `window_three`, `missing_68` and `no_unit_window` for this explicit `moved`.
* [Audit332.lean](Audit332.lean#L93-L130) expands the main claims. The verifier also tries changing three to one and asserting recurrence of 68. Lean proves the negations of both changed conclusions.
