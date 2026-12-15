# Fractional discounts and a fourth-root bound for disjoint rims

**Update.** [Averaging parent covers](RimSquare.md) increases the
asymptotic lower bound on the number of disjoint rims in a
counterexample to $\Omega(\sqrt n/\log^2 n)$.

A rim is a directed cycle all of whose vertices are successors of
one vertex. The center need not be different from the centers of
other rims and may belong to another rim. Only the cycle vertices
are counted in a packing.

**Theorem.** Let $n,r>0$, $n\le3r$, and let a loopless digraph have
order $n$ and minimum outdegree at least $r$. If
$$
 k>0,\qquad b\ge16,\qquad nk<2^b,\qquad
                  57\,600\, k^4 b^4\le n,                 \tag{1}
$$
then it has a cycle of length at most $\lceil n/r\rceil$ or it has
at least $k$ vertex-disjoint rims. This is
**literal_CH3_of_rim_packing_bound** in [RimLiteral](DirectCH/RimLiteral.lean).

For instance, choose $b=\max(16,\lceil 2\log_2(n+1)\rceil)$ and
$k=\lfloor n^{1/4}/(\sqrt{240}\, b)\rfloor$ when this is positive.
Then $k\le n$ so $nk<2^b$. The required packing in a counterexample grows
as $\Omega(n^{1/4}/\log n)$, improving the earlier
[$\Omega(n^{1/8}/\sqrt{\log n})$ bound](WheelPack.md).
The constants in (1) are large. The [two-rim result](WheelThree.md)
is more useful at small orders. **Full CH(3) remains open.**

## Choosing the discounts

Write $O_i,I_i,Z_i$ for the successors, predecessors and distinct
nonneighbors of $i$. For $T\subseteq O_i$, let $B_i(T)$ be the union
of the successors of $T$ in $Z_i$. Define
$$
 f_i(T)=r+|T|-|O_i|-|B_i(T)|.
$$
A positive $f_i(T)$ is a shortfall. In a 3-free graph every vertex
of $T$ has at least $f_i(T)$ successors in $T$. Indeed, all its other
successors belong to $(O_i\setminus T)\cup B_i(T)$.

Choose $0\le x_j\le1$ as a function of the graph. The same $x_j$
applies in every row. Require $x(T)=\sum_{j\in T}x_j\ge f_i(T)$ for
all $i,T$. Thus the choice can be made by a linear program minimizing
$X=\sum_j x_j$. The theorem **literal_CH3_of_fractional_shortfalls**
gives the literal conclusion if even one such schedule has
$$
                           X^2\le n+X.                       \tag{2}
$$
This test has no size condition (1). Each row can also be checked by
flow, connecting its successors with demand $1-x_j$ to their reachable
nonneighbors of unit capacity, with an extra shared capacity $|O_i|-r$.
The [overlap construction](RimOverlap.md) shows that forcing all
prices to be zero or one can increase the minimum total by an
unbounded factor on strongly connected out-regular 3-free graphs.

For a direct construction it suffices to assign any nonnegative
tentative prices $z$. Clip at one. When checking a cut $T$, remove
all fully discounted vertices. The remaining set $S$ has the same
retained demand and $B_i(S)\subseteq B_i(T)$. It therefore suffices
to check $z(S)\ge f_i(S)$ only on sets with every $z_j<1$.
See [RimCost](DirectCH/RimCost.lean).

## Why the square of the price occurs

Let $A$ be adjacency and $E$ the matrix of ordered distinct
nonadjacent pairs. More generally let $0\le x\le w$, and take any
allowances $a_i$ with
$$
         (w-x)(T)\le w(B_i(T))+a_i \qquad (T\subseteq O_i).
$$
Write $D_i=w_i+3w(O_i)-\sum_j w_j$ and
$s_i=w(Z_i)+a_i-(w-x)(O_i)$. The full cut gives $s_i\ge0$.
[LocalRebates](DirectCH/LocalRebates.lean) proves
$$
 \sum_i\big((w_i+x_i)D_i-(w_i+2x_i)a_i+2x_i s_i+x_i^2\big)
       +\tfrac12 x^\top E x \ \le\ X^2 .                    \tag{3}
$$
To see it, expand the [two-price path inequality](PathCubic.md)
at endpoints $w$ and intermediate prices $w-x$. At vertex $i$ the
linear cost is
$$
 w(I_i)-w(Z_i)=2x(O_i)-D_i+2a_i-2s_i.
$$
Use $2x^\top A x+x^\top E x+\sum_i x_i^2=X^2$.
At $w_i=1$, $a_i=|O_i|-r$, the first two terms of each summand in
(3) are $(1+x_i)(1+3r-n)+(2+x_i)a_i$. Thus in a counterexample
$X^2\ge n+X+\sum_i x_i^2$, with strict inequality over $n+X$
since $n>0$. This proves (2).

## Charging one deficient set to several rims

Assume no packing of $k$ rims exists and put $d=kb$.
[The coloring argument](WheelPack.md) bounds every shortfall by $d$.
We also need the **local** bound
$$
                     f_i(T)\le 2b\,\nu(T)                     \tag{4}
$$
when $f_i(T)>0$, where $\nu(T)$ is the largest number of disjoint
rims contained in $T$.

To prove (4) keep exactly the arcs whose heads belong to $T$. The
center $i$ still sees all of $T$ and every rim is now contained in
$T$. Put $m=\nu(T)+1\le k$. Since $nm<2^b$, the coloring argument
with $m$ colors gives a vertex of $T$ having at most $mb$ successors
in $T$. Otherwise every color class could be made nonempty with no
sink, giving $m$ disjoint rims. As $\nu(T)\ge1$, this proves (4).
See [RimPrices](DirectCH/RimPrices.lean).

Two applications follow.

* If $y\ge0$ meets every rim with mass at least one and
  $Y=\sum_i y_i<k$, the disjoint rims of (4) cost at most $y(T)$
  in number. The prices $z_i=2b y_i$ therefore suffice.
  **literal_CH3_of_fractional_rim_hits** gives the cycle conclusion
  when $nk<2^b$ and $(2bY)^2\le n$. Neither $b\ge16$ nor the last
  inequality of (1) is needed for this test.
* Fix an integer $p>0$. Choose a largest $H$ admitting a packing of
  $m$ rims within $H$ with $|H|\le2pbm$. If a cut $T$ disjoint from
  $H$ has $p f_i(T)>|T|$, adjoining $T$ and its packing from (4)
  preserves the bound. Hence $|H|\le2pbk$ and every remaining
  shortfall is at most $|T|/p$. The charge for taking the whole of
  $T$ is paid by the actual number of cycles it supplies.

## Paying the remaining shortfalls at successive sizes

Put $s=\lfloor\sqrt n\rfloor$, $p=16d$. By (1), $s\ge240d^2$.
Use the set $H$ just constructed, of size at most $32d^2$.

The [region bound](DirectCH/WheelRegion.lean) supplies, for each
positive $L$, one set $U_L$ containing every deficient set of size
at most $L$, with
$$
                   |U_L|\le k(60L+2d)+nd/L .
$$
Use the sum of the following charges, clipped at one.

* Charge one on $H$.
* Charge $1/p$ on $U_s$. This pays every remaining shortfall
  on sets of size at most $s$.
* For $L=s,2s,\ldots,2^{b-1}s$, charge $d/L$ on $U_{2L}$.
  A deficient set with $L<|T|\le2L$ receives at least $d$ on this
  band alone. All sizes occur since $n\le2^b s$.

The second charge costs at most $5s/16$, using $b\ge16$ and
$n\le1.1s^2$. Each doubling costs at most
$122kd+nd^2/(2L^2)$. Summing the geometric remainder gives at most
$122kdb+nd^2/s^2\le124d^2$ over all bands.
Thus $X\le156d^2+5s/16\le s$. This contradicts (2) and proves (1).
The estimates are in [RimScale](DirectCH/RimScale.lean) and the
construction in [RimGrowth](DirectCH/RimGrowth.lean).

## Exact controls

[check_rim_growth.py](check_rim_growth.py) ran on Colab. It checks
the expanded identity, enumerates all row cuts and tests the scalar
bounds at several sizes. Tight circulants have zero shortfall.
For a test with overlap, take a center, a circle $C_{10}(1,2,3)$ and
a bottom circle $C_{37}(1,\ldots,12)$. Every middle vertex also
points to the first nine bottom vertices. The center points to all
middle vertices and the first two bottom vertices. Among 56 positive
cuts the cut on the entire middle circle needs three units. Assigning
$3/10$ just there pays all 56, achieving the minimum three. A common
price on all 48 vertices needs at least $72/5$ in total. This control
has $n>3r$ and tests the choice of prices only.
