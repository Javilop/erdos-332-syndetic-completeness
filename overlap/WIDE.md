# Arbitrarily long gaps on isolated pairs

**Supplement to Theorem 1 and Corollary 12 of [OVERLAP](OVERLAP.pdf).**
The same two tests at constant two admit arbitrarily large minimum syndeticity widths, even on sets of isolated pairs. Here is an elementary construction. Its full statement is [Cycle.thin_unbounded](OvWide6.lean), expanded in [OvAudit](OvAudit.lean).

For every natural number $w$ there are $A\subseteq\mathbb N$ and $z\in\mathbb Z$ such that

* for every $R$ all sufficiently late intervals $[b,b+R]$ contain at most two members of $A$,
* $A$ passes both the trace test at budget two and the fixed-diagonal test with the $6h^2$ cap,
* $D(A)$ has bounded gaps and misses $[z,z+w)$.

This gives zero upper Banach density by partition into intervals of any fixed length, then letting that length grow. The construction below proves the width separation independently of the Fourier proof in the paper. The latter also treats budgets strictly between $3/2$ and $2$ and examples whose spectra contain no infinite arithmetic progression.

## 1. The input

Fix $N=w+1$. Colour position $i$ by $c(i)=\lfloor i/N\rfloor\bmod129$. Start with the periodic set $B$ of colours $0,\ldots,63$. No two marks can differ by any integer from $64N$ through $65N$ inclusive. Such a difference would advance the colour by 64 or 65.

Call two colours opposite if their difference modulo 129 is 64 or 65. For $d\ge0$ put

$$m_d=\#\{0\le t<N:c(t),c(t+d)\text{ are not opposite}\}.$$

Whenever $m_d>0$ the offset $d$ recurs in $B$. Indeed, a contributing pair of colours starts at 0 and ends at $r\in[0,63]\cup[66,128]$. Translate both positions by a multiple of $N$. Use zero extra cells in the first case, or $129-r$ cells in the second, and any number of full periods. Both positions now lie in $B$.

## 2. A finite Gram calculation

For a colour $x$ use the unit vector $a_x=e_x$ and put $b_x=e_{x+64}+e_{x+65}$ with subscripts modulo 129. With one extra orthogonal coordinate use

$$u_x=\sqrt{2/7}\,(2,a_x-b_x),\qquad v_x=\sqrt{2/7}\,(0,a_x+b_x).$$

Then $\|u_x\|^2=2$. The difference of the two inner products for $x,y$ is zero for opposite colours and $8/7$ otherwise.

In any block of $k$ consecutive positions, at most $k/8$ positions have colour opposite to the colour of any fixed position in the block. For $k\le32N$ there are none. Otherwise shift the opposite positions by $0,2N,\ldots,30N$. The sixteen copies are disjoint because each uses a different pair of colours. They all fit in an interval of length $k+32N\le2k$. This proves the bound. The mean entry of every consecutive square of the Gram difference is therefore at least one.

Average these Gram matrices over the $N$ possible starting phases. This preserves the trace and square bounds. Translating by $N$ changes both colours by one and preserves opposition, so the resulting matrix is Toeplitz with entries $8m_{|i-j|}/(7N)$.

## 3. Sample size and thinning

For the trace test realize the $m_d$ by disjoint pairs, taking them sufficiently far apart to avoid all unintended short offsets. For height $h=lN$ in the fixed-diagonal test realize $l m_d$ copies of offset $d$ for each $1\le d<h$. This uses at most $2h(h-1)$ marks. The diagonal is $h$ and scaling by $8/(7h)$ gives the same Gram difference. These heights are unbounded.

Finally thin $B$ to a subset $A$ as follows. List all recurring nonnegative offsets of $B$ with infinite repetition. For each requested offset take one witnessing pair starting more than the stage number beyond the preceding pair's last endpoint. This preserves those offsets and cannot introduce new ones. For each fixed $R$, sufficiently late intervals of length $R+1$ can touch only one pair. This proves all assertions with $z=64N$.

## Proof files

* [OvWide1](OvWide1.lean) and [OvWide2](OvWide2.lean) prove the sixteen-copy estimate and the finite Gram calculation.
* [OvWide3](OvWide3.lean) and [OvWide4](OvWide4.lean) handle the cyclic average, the input, both sample tests and the forbidden interval.
* [OvWide5](OvWide5.lean) and [OvWide6](OvWide6.lean) give the thinning lemma and combine the results.

The original 15-page PDF is unchanged. For reproduction see the [review map](README.md). Javi Lopez directed the project with support from Magnific. Astra (OpenAI Codex) developed the proof, code and text.
