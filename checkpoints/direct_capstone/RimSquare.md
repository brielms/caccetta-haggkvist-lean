# A square-root bound up to logarithms for disjoint rims

**Theorem.** Suppose $n,r>0$, $n\le3r$ and a loopless digraph on
$n$ vertices has minimum outdegree at least $r$. For positive
integers $k,b$ satisfying
$$
              nk<2^b,\qquad ((30+488b)kb)^2\le n,              \tag{1}
$$
there is a directed cycle of length at most $\lceil n/r\rceil$
or there are $k$ vertex-disjoint directed cycles each contained
in one outgoing neighborhood. The latter cycles are called rims.
Their centers may coincide and may belong to other rims.

See **literal_CH3_of_square_root_packing** in
[RimSquare](DirectCH/RimSquare.lean). For example, set
$b=\lceil2\log_2(n+1)\rceil$ and take
$k=\lfloor\sqrt n/((30+488b)b)\rfloor$ once this is positive.
Thus a sequence of growing counterexamples would have packing
number $\Omega(\sqrt n/\log^2 n)$. This improves the growth rate
of the [fourth-root theorem](RimGrowth.md). The finite thresholds
are large. For $k=10$ and $b=51$, (1) first applies at
$n=161\,497\,838\,912\,400$. **Full CH(3) remains open.**

## A common cost for all rows

Assume 3-freeness and no packing of $k$ rims. Put $d=kb$. Write
$O_i,I_i,Z_i$ for successors, predecessors and distinct nonneighbors.
For $T\subseteq O_i$ the row shortfall is
$$
 f_i(T)=r+|T|-|O_i|-|B_i(T)|,\qquad
 B_i(T)=Z_i\cap\bigcup_{j\in T}O_j .
$$
Call $T$ deficient if some such shortfall is positive. We will
construct a single function $z_j\ge0$ with
$$
          z(T)\ge f_i(T)\ \text{for every cut},\qquad
          \sum_j z_j\le (30+488b)d .                          \tag{2}
$$
Clip the prices at one. [RimCost](DirectCH/RimCost.lean) proves
that a counterexample requires total clipped price $X$ satisfying
$X^2>n+X$, contradicting (1) and (2).

For a nonempty set write
$$
 \Gamma(T)=T\cup\bigcup_{j\in T}O_j,\qquad
 h(T)=\max(0,r+|T|-|\Gamma(T)|).
$$
Absence of short cycles gives $\Gamma(T)\subseteq O_i\cup B_i(T)$
for $T\subseteq O_i$. Thus $f_i(T)\le h(T)$. This change removes
the dependence on the center. Every vertex in $T$ has at least
$h(T)$ successors in $T$.

For **every disjoint family** of nonempty sets $T$, each in
some outgoing neighborhood,
$$
                          \sum_T h(T)\le 2d.                  \tag{3}
$$
Indeed if $h(T)>0$, the [local coloring argument](RimGrowth.md)
gives at least $h(T)/(2b)$ disjoint rims in $T$. Pack them together.
Also every nonempty subset of a row has a vertex of internal
outdegree at most $d$ by the same coloring argument with $k$ colors.
See [RimDebt](DirectCH/RimDebt.lean).

## A cover on each parent row

For each parent $a$ choose an inclusion-minimal $M_a\subseteq O_a$
such that $|M_a\cap U|\ge h(U)$ for every nonempty $U\subseteq O_a$.
The full row works as an initial choice. Then
$$
                              |M_a|\le2d.                     \tag{4}
$$
In fact each selected vertex belongs to a set with
$r+|U|=|\Gamma(U)|+|M_a\cap U|$. Two intersecting tight sets have
tight union by submodularity of $|\Gamma|$. Thus the maximal
tight sets are disjoint, cover $M_a$, and pay its cost by (3).
This uses the [neighborhood matroid argument](CyclicOverlap.md)
on individual rows. The constraints over **different** centers
can have an [unbounded integrality gap](RimOverlap.md).
See [RimMerge](DirectCH/RimMerge.lean).

## Transferring between parents

Set $\ell_j=r+d-|I_j|$. Applying the internal degree estimate to
a full row gives $|Z_j|\ge r-d$, hence $\ell_j\ge0$.
The degree sum gives $\sum_j\ell_j\le nd$.
For a deficient $T$ of size $s$ and $v,j\in T$,
[RimParents](DirectCH/RimParents.lean) proves
$$
                         |I_v\setminus I_j|\le\ell_j+2s.        \tag{5}
$$
All the exits of vertices in $T$ lie in a set of size below $r+s$,
so $|O_j\setminus O_v|\le s$. Take $U=O_j\cap O_v$.
The internal degree estimate gives
$r+|U|\le d+|O_j|+|B_j(U)|$. The parents of $v$ avoid
$B_j(U)$ by triangle-freeness. At most $s$ of them lie in $O_j$.
The disjoint sets $I_j,O_j,B_j(U),(I_v\setminus I_j)\setminus O_j$
now give (5) using $n\le3r$.

Let $c_j$ count the sets $M_a$ containing $j$. Choose $v\in T$
minimizing $\ell_v$. For every $a\in I_v$,
$$
                  h(T)\le |M_a\cap T|+|T\setminus O_a|.
$$
Apply the cover to $T\cap O_a$ and use monotonicity of $\Gamma$.
If the intersection is empty use $h(T)\le s$.
Summing over the parents, using (5), then paying for the difference
between $|I_v|$ and $r$ by $\ell_v h(T)\le\ell(T)$, gives
$$
                     r h(T)\le c(T)+2\ell(T)+2s^2.             \tag{6}
$$
Call $j\in T$ high when $\ell_j\le s$. Give each vertex the base price
$$
                           (c_j+6\ell_j+2d)/r.
$$
By (6) this covers every deficient set with $s\le d$ or with
at most half its vertices high. In the second case $4\ell(T)\ge2s^2$.
By (4) the total base price is at most $10nd/r\le30d$.
See [RimAverage](DirectCH/RimAverage.lean).

## One price per size range

It remains to cover $L<s\le2L$ with at least half the vertices high,
for $L=d,2d,\ldots,2^{b-1}d$. This reaches every size since
$n\le d2^b$. At each size choose a disjoint family $\mathcal A$
of deficient sets of size at most $2L$ maximizing $\sum_{S\in\mathcal A}h(S)$.
Replacing all members meeting $T$ by $T$ proves
$$
               h(T)\le\sum_{S\in\mathcal A:S\cap T\ne\varnothing}h(S).
$$
For each $S\in\mathcal A$, gather all the high vertices from
deficient sets of size at most $2L$ meeting $S$. For two gathered
vertices, a chain of three comparisons through $S$ bounds the
difference of outgoing sets by $6L$. Each gathered vertex has
indegree at least $r-2L$. The [cluster bound](DirectCH/WheelBall.lean)
limits this region to $120L+2d\le122L$ vertices.

Charge $2h(S)/L$ to each vertex of this region. Every high vertex
of $T$ receives at least $2h(T)/L$, sufficient because at least $s/2$
are high. By (3) the price over the whole graph for this range is
at most $244\sum_{S\in\mathcal A} h(S)\le488d$.
[RimRegion](DirectCH/RimRegion.lean) proves the regional estimate.
[RimSquare](DirectCH/RimSquare.lean) sums it and the base price to give (2).

[The exact checker](check_rim_square.py) uses [the overlapping
examples](check_rim_overlap.py) on Colab. It checks minimal parent
covers against maximum disjoint families, the price transfers, and
the exchange inequalities. Those examples have $n>3r$, so the
checker includes the additional $n-3r$ in the local indegree deficit.
A triangle control breaks the initial comparison $f_i(T)\le h(T)$.
The numerical checks are separate from the Lean proof.

The [alternating family](RimAlternating.md) shows a limit of using
only total price. Even at $n=3r+4$ the minimum total can be $n/5$
on prime graphs. Arc prices and shared prices with explicit gap
reserves both remove the quadratic cost in this example.
