# A witness outside the overlapping-progression criterion

Consider the concrete set A from positive_example in [Threshold332.lean](Threshold332.lean).
Starting at zero, concatenate exactly one copy of each list (1,…,k+1), indexed by k ≥ 0,
as the gaps of the sequence. Its upper Banach density is zero, the increases in its gaps
are at most one, the gaps are unbounded and D(A) = ℤ.

**Separation theorem.** For every integer error allowance C ≥ 0, the maximum number
of steps L in a progression of positive integer step d whose terms all lie within C of A
is o(d) as d tends to infinity, uniformly in the initial term. In particular A fails both
alternatives of the [two-progression criterion in the pinned Formal Conjectures file](reference/332.lean.txt#L63-L136).
See also [Howe, Huffman, Kohlmeyer and Kruer, Theorem 1.1](https://hexagonmath.org/pdf/2611.00782v1).
This gives a witness covered by the gap condition and outside that criterion. It makes
no assertion about the converse, other criteria or the slower schedules of FREQUENCY.md.

[PACKING.md](PACKING.md) applies this estimate to a second example.
The proof below follows the Lean files. The theorem on progressions as a sufficient
condition is not needed. [Reference332.lean](Reference332.lean) copies the definitions
in their own namespace. The verifier compares them directly to the pinned source.

## Why both progression tests fail

The two steps are gp and gq, where g is fixed and positive and p,q tend to infinity.
Both tests force a hull overlap of at least δgpq on infinitely many blocks for some
fixed δ > 0. This is explicit in the bounded-contact test. For the finite circular-gap
test take δ = 1/H. Indeed, length q always works because j=0 supplies all multiples
of q. For a minimal certificate of length G, each of the q possible starting residues
is determined by a choice of one of H residues and an offset in [0,G). Thus q ≤ HG.
This proves the claimed lower bound G/q ≥ 1/H even when some residues coincide.

The overlap, even after shifting a hull, is no larger than either hull length. Therefore
L ≥ δq and R ≥ δp, where L and R count the steps of the respective progressions. If
p ≤ q then L ≥ (δ/g)gp. If q ≤ p then R ≥ (δ/g)gq. In either case one obtains
arbitrarily large steps with a number of steps at least a fixed proportion of the step
size, contradicting the theorem on a single progression. The latter is uniform in the starting point,
so no relation between successive starting points is needed.

## Tracking a progression by squares

Here is the quantitative local estimate. Let n ≥ 1, E ≥ 0 and D ≥ n be integers with
1000E ≤ n and 10⁶D ≤ n⁵. No positive integers x₀,…,x₆ₙ satisfy

> |xᵢ² − (r+iD)| ≤ E for every 0 ≤ i ≤ 6n.

The roots increase strictly since D > 2E. For i ≥ 2n we have xᵢ² ≥ nD by comparison
with the first term. Write x for xᵢ and a,b,c for the three successive increments
starting there, whenever available. For any one of these increments a we have ax ≤ D
by differencing the squares. Hence na ≤ x and na² ≤ D, so 1000a ≤ n². These bounds
hold also for b,c.

The second difference of the squares has absolute value at most 4E. It equals
2(x+a)(b−a)+a²+b². Each squared increment is at most xn/1000, and x ≥ n ≥ 1000E.
Consequently 100|b−a| ≤ n. The same calculation gives 100|c−b| ≤ n.
Subtracting the second differences, we obtain

> |2(x+a)(a−2b+c) + 2b(c−b) + (c+a)(c−a)| ≤ 8E.

The last two terms have total absolute value at most 6x/100. Thus |a−2b+c| < 1,
forcing this integer to vanish. All the third differences of the final 4n+1 roots
are zero.

Renumber those roots as y₀,…,y₄ₙ. By the recurrence 2yⱼ = U + Vj + Wj² with
integer coefficients and V+W > 0. The square of this polynomial differs from an
affine function by at most 4E. Take fourth differences at 0,n,2n,3n,4n. This gives
24n⁴W² ≤ 64E, hence W = 0. Second differences at 0,n,2n now give 2n²V² ≤ 16E,
also impossible.

## Counting the blocks

Write Tⱼ = j(j+1)/2 and sₖ = k(k+1)(k+2)/6. The points of A in the half-open
block [sₖ,sₖ₊₁) are sₖ+Tⱼ for 0 ≤ j ≤ k. For each such point x, the integer
8(x−sₖ)+1 is a square.

Fix a positive integer K and suppose d ≤ KL. Choose n maximal with 12Kn⁴ ≤ d.
For d sufficiently large this gives

> n ≥ 2·10⁹(K+C+1),  12Kn⁴ ≤ d ≤ 192Kn⁴.

For each integer i in [0,L] choose xᵢ in A with |xᵢ−(z+id)| ≤ C. These points are strictly
increasing. They cannot spend 6n+1 consecutive terms within any one block. Otherwise
the preceding estimate applies there with D = 8d and E = 8C, using the squares
8(xᵢ−sₖ)+1. All inequalities in that estimate follow from the displayed bounds.

Sample the progression every 6n indices up through index j = 6n(n³+1) ≤ 12n⁴ ≤ L.
The block index increases strictly between samples, so at least n³ whole blocks lie
between the first and last chosen points. Their combined length is at least s_(n³)
because the block lengths increase. Hence

> n⁹ < 6(jd+2C) ≤ 13824Kn⁸ + 12C,

contrary to the choice of n. Thus KL < d for all sufficiently large d, for every positive integer K.

## Lean map

All theorems below are in Erdos332.Rise.Separation.

* [Local332.lean](Local332.lean) and [Newton332.lean](Newton332.lean) prove local_third and near_square.
* [Blocks332.lean](Blocks332.lean) and [Separation332.lean](Separation332.lean) give the block estimate and short_ap.
* [Certificate332.lean](Certificate332.lean) proves certificate_lower and concrete_witness.
* [Reference332.lean](Reference332.lean) and [Exclusion332.lean](Exclusion332.lean) supply the reference definitions, circular_lower and excluded.
* [Witness332.lean](Witness332.lean) combines all properties in separated, expanded in [Audit332.lean](Audit332.lean).
