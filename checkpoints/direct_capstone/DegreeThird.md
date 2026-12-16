# An exact degree inequality one order lower

**CH(3) remains open.** [DegreeThird](DirectCH/DegreeThird.lean) proves
a recurrence for the weighted degree bound. [DegreeThirdExit](DirectCH/DegreeThirdExit.lean)
proves equivalence at the threshold one to literal CH(3) over all
orders. [DegreeReserve](DirectCH/DegreeReserve.lean) applies the
recurrence to simultaneous deletions and the [vertex replacement](VertexPivot.md)
test. The unproved step is establishing the inequality below on
arbitrary 3-free graphs.

## What has to be proved

For a 3-free digraph, take nonnegative weights $z$ of total $Z$.
Give row $i$ load $c_i=z_i+3z(O_i)$. For a nonempty set $X$ put
$$
 H=X\cup\bigcup_{i\in X}O_i,\qquad
 b=\min_i c_i,\qquad h=\min_{i\in H} c_i.
$$

The theorem `literal_CH3_iff_third` says that the following universal
statement is equivalent to `CaccettaHaggkvistFixedQ 3`.
$$
             3z(X)>Z\quad\Longrightarrow\quad b+2h\le3Z.
$$
The stronger conclusion
$$
             b+2h\le \max\{3Z,\tfrac92(Z-z(X))\}
$$
on **every** nonempty $X$ is equivalent too, by
`literal_CH3_iff_two_levels`. This includes the case $3z(X)=Z$.
The Lean definitions allow any pair of lower bounds $b\le h$.
Using the two minima gives the strongest test.

For example, with unit weights, if $|X|\ge m/3$ on $m$ vertices,
the minimum outdegree $d$ and the minimum outdegree $e$ among
vertices in $H$ would have to satisfy $d+2e\le m-1$.
A proof of the weighted strict-third test for order $m$ alone gives
literal CH(3) on $m+1$ vertices by `literal_third`.

## Exact dependence on the order

Say `Sharp(n,C)` holds if every 3-free graph of order $n$ and every
nonnegative weighting of row loads at least $h$ has total at least $Ch$.
For $0\le C\le1$, `sharp_succ_iff` proves that `Sharp(m+1,C)` holds
exactly when every choice of $X,z,b,h$ at order $m$ satisfies at least
one of
$$
 b+(3C-1)h\le3Z,\qquad
 2b+(9C-5)h\le9(Z-z(X)).
$$

**Insert one vertex.** Give it mass $t=(h-b)/3$, successors $X$ and
parents all vertices outside $H$. No edge goes from $X$ to a parent,
which excludes new directed triangles. All old loads reach $h$.
The new load starts at $t+3z(X)$. Increase the weight of a single
successor by
$$
          a=\max\{0,(2h+b)/9-z(X)\}.
$$
This raises the new load by $3a$ and preserves all old lower bounds.
Now $Ch\le Z+t+a$ gives the two alternatives according to which
term attains the maximum.

**Delete any vertex.** Suppose a weighting with all loads at least
$h$ has total $T<Ch$. Delete a vertex of mass $t$ and take $X$ to be
its original successors. The remaining total is $Z=T-t$. Every old
parent loses $3t$ of load. Neither a successor nor a successor of a
successor can be an old parent. Thus the two lower bounds are $h-3t$
and $h$. Also $3z(X)\ge h-t>T-t=Z$. Each of the two alternatives
would force $Ch\le T$. At $C=1$ this proves that the strict-third
test by itself suffices. The argument does not need saturated graphs,
positive inverse matrices or a choice of special vertex.

In particular the extension direction handles all weights at the
smaller order but uses a bound **at the larger order**. Closing the
induction still requires deriving the smaller graph's two-level
inequality from hypotheses available at that order.

## How to use more than one deletion

At a first shifted failure of order $n$, minimize inverse mass at that
order. Write $u>0$ for the solution of $(I+3A)u=\mathbf1$ and
$W=\sum u_i<1$. The theorem `global_floor` proves `Sharp(n,W)`.
Every smaller positive order satisfies `Sharp(m,1)` by minimality.
Consequently the two-level test on a graph of order $s<n$ holds with
$$
 C=W\quad(s=n-1),\qquad C=1\quad(s\le n-2).
$$
This applies to arbitrary 3-free graphs at those orders. It does not
require that all deleted vertices have the same weight.

Take any subset $L$, solve $(I+3A)d=3\mathbf1_L$, and use any $t>0$
after at least one coordinate reaches zero. Put
$y_i=\max(0,u_i-td_i)$ and keep only the $s$ positive coordinates.
The remaining loads are at least $1-3t$ because increasing negative
coordinates to zero only increases loads. Take $X$ to contain the
surviving vertices whose own load and all their surviving successors'
loads are at least one. If $X$ is nonempty then
`clipped_floor` and `all_smaller` give
$$
             C\le y(V)+t+\max\{0,(1-t)/3-y(X)\}.
$$
A strict violation eliminates the first failure. This allows a
shortfall on the new row, paid out of the decrease in total mass.
It also allows following the response past the first zero. The theorem
`literal_CH3_of_sweep` retains the earlier replacement and shared
payment options in either orientation.

## Exact controls

[check_degree_third.py](check_degree_third.py) runs in Colab with
SymPy. At coefficient three both controls below lie on the safe
side of one.

* On $C_{11}(1,2,4)$, where the earlier subset test failed for every
  choice, mask 15 leaves a first-zero deficit $258529/2929743$.
  Putting $258529/8789229$ on a successor gives total
  $9665677/8789229<11/10$ with every load at least one.
* On $C_{17}(1,2,3,4,6)$, mask 106788 at its third zero gives a
  15-vertex graph with total $61578877411/58045405098<17/16$.
  That total still exceeds one, so this does not beat the bound for
  a smaller graph in the genuine obstruction.

A separate diagnostic uses the coefficient $128953/40000>3$ on the
first 12-vertex transport control. Both equalizers and the shifted
inverse are positive, the total is below one, and mask 580 at its
second zero gives an 11-vertex graph still below one. At this modified
coefficient even a directed square has cost $4/(1+128953/40000)<1$.
This diagnostic tests the arithmetic outside the hypotheses at three.
