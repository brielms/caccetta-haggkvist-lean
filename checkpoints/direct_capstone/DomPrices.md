# Two prices for the fractional nonedge bound

The new unconditional results concern $A^\top x\ge\mathbf1$ and $x\ge0$.

* On **every nonempty 4-free digraph**, $x^\top E x>3$. The proof uses the existing 4-free one-vector estimate twice, once on each orientation.
* On the **prime 3-free graph `dan27_rev`**, $x^\top E x\ge3$ for every such $x$. The proof includes zero coordinates and all possible tight sets. It works even though a degree-two relaxation of the clipped problem on the same graph has [an exact obstruction](SeymourCap.md).
* For arbitrary $q\ge3$, a remaining sufficient condition is a linear program on a strongly connected maximal $q$-free graph with a strict quadratic restriction described below. The universal LP assertion is open. In particular the proof does not yet cover every 3-free graph with a directed square.

## The remaining graph test

Let $J$ be the set of heads with inclusion-minimal incoming neighborhoods. Retain ties. Write $C=q(q-2)$. Find a **signed** vertex price $y$ and a **nonnegative** head price $v$ satisfying
\[
  (A^\top y)_j\le 1\quad(j\in J),\qquad
  E y\ge A v,\qquad
  \sum_j v_j\ge C. \tag{1}
\]
This is `DomPrices.Full` in [DomPrices.lean](DirectCH/DomPrices.lean). The two prices may have different supports and different masses. At $q=3$, requiring $y=v=3\sigma$ would impose a pointwise cap and the Seymour inequality simultaneously. The new test allows the two roles to be assigned separately.

By ordinary LP duality, failure of (1) is equivalent to the existence of
\[
  x,h\ge0,\quad A^\top x\ge\mathbf1,\quad Ex=Ah,\quad
  h_j=0\ (j\notin J),\quad \sum_j h_j<C. \tag{2}
\]
The equality in (2) comes from the unrestricted sign of $y$. A solution of (2) need not be a KKT pair, since the positive $h$ need not be on tight heads. In particular, finding one would refute this proposed certificate without settling the scalar bound.

### Why only certain graphs matter

[DomPriceKernel.lean](DirectCH/DomPriceKernel.lean) proves `literal_CH_of_residualPrices`. At each cutoff we can restrict (1) to graphs with all of the following properties.

1. No more arcs can be added while preserving $q$-freeness.
2. Every nonempty proper vertex set has an entering arc.
3. Every nonzero signed $z$ satisfying $(A^\top z)_J=0$ obeys $z^\top E z>0$.
4. At $q=3$ there is a directed square.

Complete the graph first. Extra arcs raise in-loads and lower the nonedge cost. A set with no entering arc inherits the whole floor and can be handled by induction. Minimize the cost on the resulting graph. A zero coordinate can be deleted, so assume a positive minimum with multiplier $\mu$. Then $Ex=A\mu$ and $\mu$ vanishes off $J$, since an incoming set strictly containing another one must have load greater than one.

If property 3 fails, choose the sign of $z$ to have a positive entry and set $t=\min_{z_i>0}x_i/z_i$. The vector $x-tz$ is nonnegative and has a zero coordinate. Every incoming set contains an inclusion-minimal one, so preserving the loads on $J$ preserves feasibility. The KKT equation gives
\[
 z^\top Ex=\mu^\top A^\top z=0,\qquad
 (x-tz)^\top E(x-tz)=x^\top Ex+t^2z^\top Ez\le x^\top Ex.
\]
Delete a zero and apply the lower-order theorem. For example, two identical rows on the columns $J$ give such a direction by subtracting the corresponding coordinate vectors, even if the rows differ on other columns.

For the remaining graph, (1) yields
\[
 C\le v^\top A^\top x\le x^\top Ey=y^\top A\mu
    \le\sum_j\mu_j=x^\top Ex .
\]
The 4-free theorem below supplies property 4 in this reduction. For a graph containing no directed square one should apply that theorem before adding arcs.

## A fixed graph including boundary minima

For a single graph one needs to allow $x_i=0$. [SeymourMinimum.lean](DirectCH/SeymourMinimum.lean) now proves the boundary KKT statement `fdnMinimum_kkt` as well. Put $P=\operatorname{supp}x$. Then $Ex\ge A\mu$ with equality on $P$, and $A^\top x=1$ on $\operatorname{supp}\mu$.

One certificate can cover all feasible supports with $T\subseteq P\subseteq S$. Require $y_i\le0$ off $T$ and $Ey\ge Av$ on $S$. Impose the cap $(A^\top y)_j\le1$ except when there is a head $k$ with
\[
 I_k\cap S\subseteq I_j,\qquad T\cap(I_j\setminus I_k)\ne\varnothing .
\]
Then $j$ has strictly larger load than $k$ and $\mu_j=0$. The previous chain still works with $y^\top Ex\le y^\top A\mu$ because positive $y_i$ occur only where the multiplier equation holds. This proves `DomPrices.Covers.fdn`.

[The checker](check_dom_prices.py) verifies covers of all supports for both orientations of the 27-vertex graph, `dan10`, `mixed13` and the ten-vertex [pointwise obstruction](SeymourCap.md). It rejects a support missing every parent of a head. Otherwise it checks a pair using integers or partitions the support possibilities and repeats. Floating-point LP output is used only to propose prices. All 400 seeded graph tests at $q=3,4,5,6$ check the full-support condition only.

## Six exterior choices and one inner choice

[DomPriceLists.lean](DirectCH/DomPriceLists.lean) turns two lists into prices by counting occurrences. [DomPriceExterior.lean](DirectCH/DomPriceExterior.lean) proves an order-independent result from local incidence conditions. [DomPriceDan27.lean](DirectCH/DomPriceDan27.lean) checks them and proves `DomPrices.Dan27Rev.fdn` and the one-vector corollary.

Use the construction in [the checker](check_dom_prices.py), with $n=3k+1$ inner vertices labeled $0,\ldots,3k$. Write $a,b,c,d,e,f,g,h$ for the eight exterior vertices in order after the inner block. The distinguished inner vertex is 0. In this orientation $I_a=\{b,c\}$, $I_b=\{c,d\}$, $I_c=\{d,e\}$, $I_d=\{e,f,g\}$, and $I_f$ consists of $a$ and the nonzero inner labels. A plus denotes a positive price in the minimizing $x$, and a minus denotes zero. Letters in the price columns below carry unit price per occurrence.

| Support conditions | Vertex list $y$ | Head list $v$ | Overloaded heads |
|---|---|---|---|
| $c+,e-,a-$ | $c,d$ | $d,f,f$ | $b$ |
| $c+,e-,a+$ | $a,c,d$ | $c,e,f$ | $b$ |
| $c-,f+$ | $b,d,f$ | $a,d,f$ | none |
| $c-,f-,e+$ | $b,d,e$ | $a,d,g$ | $c$ |
| $c-,f-,e-$ | $b,d,g$ | $a,d,g$ | $0,h$ |
| $c+,e+$ and every inner label except 0 has zero price | $a,c,e$ | $c,e,f$ | none |
| $c+,e+$ and some inner $j\ne0$ has positive price | $j,c,e$ | $(j+k)\bmod n,b,e$ | none |

For example, in the first two rows $x_d\ge1$ by the floor at $c$, so $b$ with parents $c,d$ has slack. In the fifth row $x_b\ge1$ and $x_g\ge1$, and both are parents of 0 and $h$. In the sixth row $x_a\ge1$ by the floor at $f$. The last row uses the inner interval: the parents of $(j+k)\bmod n$ within the block are exactly the inner nonneighbors of $j$. In the exterior comparison, if $1\le j\le2k$ the chosen head is in $[k+1,3k]$. If $2k<j\le3k$ the vertex $j$ misses both auxiliary vertices. These facts give the two remaining exterior inequalities. Thus the same table works for all $k\ge1$. The arbitrary-order incidence theorem and its $k=6$ instance are checked in Lean. The interval-family verification here is mathematical, with integer regression tests at eight values of $k$.

## Why the 4-free case passes three

[SquareFreeFDN.lean](DirectCH/SquareFreeFDN.lean) proves `SquareFreeFDN.strict` for arbitrary nonempty finite vertex types. Write
\[
 M=\sum x_i,\quad G=x^\top Ex,\quad D=x^\top A x,\quad X=\sum x_i^2.
\]
Take a global minimum. Remove zero coordinates by induction. If $g_i=(Ex)_i=0$, all parents of parents of $i$ are themselves parents of $i$, so restrict to the nonempty proper set $I_i$ and apply induction there. Hence we can take $x>0$, $g>0$ and $g=A\mu$ with $\sum\mu_i=G$. Set $B=\mu^\top A\mu$.

The homogeneous form of the 4-free one-vector estimate is
\[
 6c\sum w_i \le (\sum w_i)^2+2 w^\top E w
 \quad\text{if }A^\top w\ge c\text{ on }\operatorname{supp} w .
\]
The first application gives $6M\le M^2+2G$. At each tight head $j$ the parents have total $x$-mass one. The reverse weighted 4-free bound inside $I_j$ gives a parent with internal in-load at most $1/3$. Its remaining incoming mass lies in the nonneighbors of $j$, so $g_j\ge2/3$ on $\operatorname{supp}\mu$. Now apply the homogeneous estimate to $\mu$ on the reverse graph. Since $\mu^\top E\mu\le G^2-2B$, this yields
\[
                  4G+4B\le3G^2 .
\]

For each $i$, restrict to its positive-$\mu$ successors. Their total $\mu$-mass is $g_i>0$. Choose $j$ among them with internal outgoing $\mu$-mass at most $g_i/3$. On the arc $i\to j$ we have
\[
 x_i+(A^\top x)_i\le 1+g_j\le 1+g_i/3+(E\mu)_i .
\]
The first inequality uses $I_i\cup\{i\}\subseteq I_j\cup Z_j$ and tightness at $j$. The second uses $O_j\subseteq O_i\cup Z_i$. Multiply by $x_i$ and sum. Since $x^\top E\mu=B$,
\[
 X+D\le M+G/3+B,\qquad M^2=X+2D+G\le2M+5G/3+2B.
\]
If $G\le3$ then $B\le15/4$ and $M<4.7$. But $D\ge M$ and $G>0$ give $M>2$, so $6M\le M^2+6$ forces $M\ge3+\sqrt3>4.7$. This contradiction proves the strict bound.

The proof uses the absence of directed squares in both applications of the homogeneous estimate. With a square, the two opposite length-two paths can use the same unordered nonedge, so the disjointness step fails.

## Verification

Run `python checkpoints/direct_capstone/check_dom_prices.py` with assertions enabled. The hub [DirectCHCapstone.lean](DirectCHCapstone.lean) includes the new imports and axiom guards. The test code is external to the Lean proofs.
