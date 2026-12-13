# Sharing an independent triple among its three pairs

**Theorem.** In a loopless graph of constant outdegree $r>0$ on
$0<n\le3r$ vertices, suppose no two distinct independent four-sets
share three vertices. Then there is a directed cycle of length at most
$\lceil n/r\rceil$. The four-sets can share pairs. There is no
acyclicity hypothesis on common nonneighbors.

[QuarterThree](DirectCH/QuarterThree.lean) proves the literal
statement as `literal_CH3_of_unique_extension`. This strengthens
the [previous count](ForkLiteral.md). CH(3) in general remains open.
The new argument locates a necessary overlap among triples competing
for the same common successors.

## Quantitative statement

Write $Z_x$ for the distinct nonneighbors of $x$, $O_x$ for its
successors and $U_{xy}=Z_x\cap Z_y$. Count ordered pairs and triples.
For each nonadjacent pair let $h_{xy}=|O_x\cap O_y|$. Define

* $J$ as the number of nonadjacent pairs with $h_{xy}>0$,
* $R_2$ as the number of independent triples $x,y,z$ with at least
  two distinct vertices in $Z_x\cap Z_y\cap Z_z$,
* $B=n(3r-n+1)(3r-n+2)$.

[QuarterOverlap](DirectCH/QuarterOverlap.lean) proves that a 3-free
counterexample with constant outdegree satisfies
$$
                  \boxed{4R_2\ \ge\ 4B+3J.}
$$
At $n=3r$ this requires at least $n/3+J/8$ **unordered** triples
with two extensions. Each triple counts once, regardless of how many
extensions it has. The two extending vertices may be adjacent.

For variable outdegrees $d_x\ge r$ and indegrees $e_x$ the bound is
$4R_2+12L\ge4B+3J$ with
$$
 L=\sum_x(d_x-r)(2n-3r-d_x-3-2e_x)_+ .
$$
Alternatively take any $r$-out-regular spanning subgraph and evaluate
both $J$ and $R_2$ on that subgraph. Trimming can create independent
sets, so the original graph's $R_2$ cannot be used in that test.

## Four quarters per triple

In the common pool $U=U_{xy}$, let $z\in U$. Write
$b=|U\setminus O_z|$, $g=|U\cap Z_z|$ and $h=h_{xy}$.
The three cyclic versions have the same $g$. Set
$$
 q=h+g+1-b,\qquad d=g+3 .
$$
Thus $q$ is $h$ minus the indegree of $z$ within $U$. The covering
inequality in [ForkFourth](DirectCH/ForkFourth.lean) gives
$\sum_{\rm cyc} q\ge d$ when $n\le3r$.

[QuarterPay](DirectCH/QuarterPay.lean) assigns the following number
of quarters to the pair. Use the first applicable row.

| Condition | Quarters |
| --- | ---: |
| $q\le0$ | 0 |
| $3q<d$ | 1 |
| $3q<2d$ | 2 |
| $q<d$ | 3 |
| $q\ge d$ | 4 |

The three payments sum to at least four. For example, if there
are two positive payments and one is only a quarter, the other
must pay at least three quarters. This part works for every $g$.

## The saving at a pair

Suppose $h>0$. Take any subset $S$ of positive payments in the pool
such that each member misses at most one other member in $S$.
[QuarterSpace](DirectCH/QuarterSpace.lean) proves their total is at
most $4h-1$. This holds even if some members miss many vertices of
$U\setminus S$.

Here is the argument. Let $k=|S|$ and let $d_z$ be the number of
successors of $z$ in $S$. We have $b\ge k-d_z$. Also
$b\ge k-d_z+g-1$, since all but at most one of the $g$ nonneighbors
are outside $S$. If $w_z$ is four minus the payment, the table yields
$$
             k\le h+d_z+1,\qquad w_z\ge k-h+2-d_z .
$$

When $S$ is nonempty, weighted Seymour with unit weights gives
a vertex with $d_z\le1$, so $k\le h+2$. If $k\le h$, this vertex
alone saves at least one quarter. The empty case is immediate.
The two remaining cases use [QuarterLow](DirectCH/QuarterLow.lean).

* If there is no sink, every vertex of degree one points to another
  of degree one. Indeed the successor can only point to a nonneighbor
  of the first vertex. These vertices contain a cycle and hence
  number at least four. Together they save at least eight quarters
  for $k=h+1$ and twelve for $k=h+2$.
* A sink forces $k=h+1$ and saves at least three quarters. Remove it.
  Among the remaining vertices one has degree at most one in the
  remainder. If it has an exit there, its successor also has degree
  at most one there. Thus either one vertex saves another two quarters
  or two vertices save at least one each.

In both cases the saving exceeds $4(k-h)$.

## Applying the bound simultaneously

[QuarterCut](DirectCH/QuarterCut.lean) keeps all payments at a pair
whose total already fits the bound. Otherwise keep only payments
from vertices with at most one nonneighbor among all positive
payments there. A pair with $h=0$ never receives a positive payment.

Every triple with $g\le1$ keeps all its payments. The sum $D$ of
unpaid quarters over ordered independent triples is therefore at
most $4R_2$. Let $T$ be the number of ordered independent triples and
$F=\sum h_{xy}$ over ordered nonadjacent pairs. Summing the capacities
in [QuarterLedger](DirectCH/QuarterLedger.lean) gives
$$
                 4T+3J\le D+12F .
$$
The exact identity $T-3F=B$ for constant outdegree and its general
bound $T-3F\ge B-3L$ give the claimed inequalities.

The sharper test uses $D$ itself. It suffices to prove
$D+12L<4B+3J$ using any admissible payments. Establishing such a
bound for all remaining graphs is open.
