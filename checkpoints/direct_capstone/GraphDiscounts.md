# Discounts computed from the graph

**The test works at any order. Whether it always succeeds at cutoff three is open.**
[HeadExit](DirectCH/HeadExit.lean) gives two Lean theorems.

* Take any spanning subgraph $D$ of a loopless graph on $n>0$ vertices
  with exactly $r>0$ outgoing arcs per vertex in $D$. With all weights
  equal to one, `literal_CH3_of_priced_subgraph` gives a cycle of length
  at most $\lceil n/r\rceil$ in the original graph if
  $ \operatorname{charge}(D,\mathbf1,\mathbf1)<2n(1+3r-n)$.
  This uses one number computed on the chosen subgraph.
* `literal_CH3_of_automatic_discounts` gives a sufficient condition for
  literal CH(3) on all graphs. The remaining inequality on a first
  shifted failure is specified below. The test does not assume that
  the uniform rule works on all spanning subgraphs.

## Two price calculations

Write $A$ for adjacency, $E$ for the indicator of ordered nonedges
between distinct vertices and $F\le E$ for those with two-step paths
in both directions. For $T\subseteq O_i$ put
$B_i(T)=Z_i\cap\bigcup_{j\in T}O_j$ where $Z_i$ is the row of $E$.
Use positive endpoint weights $u$ and intermediate weights $w$.

For each row compute [coverage prices](DirectCH/SquareRate.lean)
$h_{ij}$ using demand $w_j$ on $O_i$ and cost $c_i(T)=u(B_i(T))$.
One procedure repeatedly takes a nonempty set minimizing the ratio of
new endpoint mass to demand. Give all its members that price and
remove those members and the endpoints already covered. In the reverse
order this is the maximum marginal cost construction in `SquareRate`.
The prices on the row are unique. Indeed the heads priced strictly
below $a$ give the smallest minimizer of $c_i(T)-a w(T)$ by
[domination and tightness](DirectCH/CrossSuffix.lean). Every
minimizer has to contain them, since omitting a strictly negative term
in $\sum_{j\in T}w_j(h_{ij}-a)$ raises the lower bound.

[HeadPrices](DirectCH/HeadPrices.lean) uses
$$
 m_j=\min\big(\{1\}\cup\{h_{ij}: i\to j\}\big),\qquad
 v_j=m_j w_j,\qquad x_j=w_j-v_j .
$$
Hold $x$ fixed for every row and every subset in the rest of the
proof. For every $T\subseteq O_i$,
$$
               v(T)\le\sum_{j\in T}w_j h_{ij}\le c_i(T).
$$
Assume the initial prices are positive on arcs. Lean proves this
under the 3-free assumption for regular rows and for a first shifted
failure with the weights below. On an input containing a short cycle
a zero price can make the numerical procedure inapplicable.

Compute prices $h'_{ij}$ again with demand $v$, keeping $u$ fixed.
For $ik\in E$ take
$$
 p_{ik}=\max(\{0\}\cup\{1/h'_{ij}:i\to j\to k\}),\qquad s_{ik}=1-p_{ik}.
$$
The cuts for $v$ give $h'_{ij}\ge1$. Every $s_{ik}$ lies in $[0,1]$.

## Why local reserves matter

A reserve at $k$ can ignore heads that consume disjoint capacity.
More generally, [PathDiscount](DirectCH/PathDiscount.lean) allows a
different $P\subseteq O_i$ at each $ik\in E$, with $k\notin B_i(P)$.
For every $T\subseteq O_i$ reaching $k$ require
$$
 v(T\setminus P)\le (1-s_{ik})(c_i(T)-c_i(T\cap P)).
$$
Taking $P=\varnothing$ suffices for a simpler test.
[LocalDiscount](DirectCH/LocalDiscount.lean) proves that the formula
above gives **simultaneously the largest possible reserves** under
these constraints. The upper bound follows by removing $T\setminus P$
from a marginal price witness for a head reaching $k$. To attain the
bound, take $P$ to be the heads priced strictly below the cheapest
one reaching $k$. Use tightness on $P$, domination on $T\cup P$ and
submodularity. If no head reaches $k$, set $s_{ik}=1$.

## Cost and the open inequality

The more general test permits two independent discounts $x,y$ with
positive retained weights $v=w-x$, $a=w-y$ and reserves $s,t$.
Let
$$
 g=A^\top u-Ew,\qquad R=\sum_{ik\in E}u_i u_k s_{ik}t_{ki}.
$$
The [independent price comparison](EchoMixed.md) on a 3-free graph
gives $R+u^\top A(v+a)\le u^\top Eu+v^\top Fa$.
[DiscountBill](DirectCH/DiscountBill.lean) expands it to
$$
 2u^\top Aw-u^\top Eu-w^\top Ew
 \le \underbrace{g^\top(x+y)+x^\top Ey-R-v^\top(E-F)a}_{\text{bill}}.
$$
The automatic charge uses $x=y$ and $s=t$ from the two calculations.
For unit weights the left side is at least $2n(1+3r-n)$ when every
row has at least $r$ arcs. [DiscountExit](DirectCH/DiscountExit.lean)
also works directly with any pair of admissible plans.

On a completed first shifted failure put $H=I+3A-J$,
$w=H^{-1}\mathbf1$, $b=H^{-\top}\mathbf1$ and $W=\sum_j w_j$.
All these weights are positive. It suffices in **either** orientation
to prove at least one of
$$
 \operatorname{charge}(D,w,w)<2W,\qquad
 \operatorname{charge}(D,b,w)<2W+\tfrac13\|b-w\|^2 .
$$
Here $w,b$ are recomputed for the orientation in use. The right sides
equal the corresponding left sides of the bill bound. The strict
inequality must therefore use additional structure of a first failure.

For $u=w$, minimality already gives $0\le x_j<w_j/3$ for every $j$.
Indeed a nonempty $T\subseteq O_i$ has a vertex $k$ with
$w_k+3w(O_k\cap T)\le w(T)$. Every remaining successor of $k$ is in
$O_i\setminus T$ or $B_i(T)$. Subtract the equalized rows at $k,i$
to get $3w(B_i(T))\ge 2w(T)+w_i$. Applying this to the price witness
gives $h_{ij}>2/3$. This part needs no completion assumption.
The individual bounds alone do not supply the required total cost.

## A check at arbitrary square depth

The following calculation is on paper. Start with positive weights
on a 3-free graph with positive prices and $w_i+3w(O_i)=C$.
Set $W=\sum_i w_i$, $\delta=W-C\ge0$ and $u=w$. Replace one vertex
of a directed square by this graph, keeping the original weights
and putting the following weights on the next three singleton blocks
in cyclic order.
$$
 b=W+7\delta/20,\qquad c=W-\delta/10,\qquad d=W+\delta/20.
$$
The new row constant is $4W+\delta/20$, the total is
$W'=4W+3\delta/10$, and $\delta'=\delta/4$.

The internal heads and the next block in any row have disjoint
gap targets. Thus their prices can be computed independently.
Each external group reaches the entire opposite block, so its common
price is the opposite block mass divided by its demand. The extra
incoming rate on the old vertices is $b/W\ge1$. The retained weights
on the three new vertices are $c,c,W$. The internal reserves from the
second calculation are unchanged.

Write $U_i,V_i$ for the endpoint and retained masses of the four
blocks. The external reserve from block $i$ to block $i+2$ is
$1-V_{i+1}/U_{i+2}$. All external gaps lie in $F$. The external
contribution to the difference between the bill and its lower bound is
$$
 \sum_{i\bmod 4}\left[
 U_i U_{i+2}+V_i V_{i+2}-2U_i V_{i+1}
 -(U_{i+2}-V_{i+1})(U_i-V_{i+3})\right]=0 .
$$
The lower bound changes by $-2W'\delta'+2W\delta$. Hence
$$
        \operatorname{charge}'=\operatorname{charge}-3\delta^2/20.
$$
This proves preservation of a nonpositive charge at every depth in
this family. The calculation uses the same scale on the old vertices.
It does not cover arbitrary prime graphs.

## Exact checks on Colab

[check_graph_discounts.py](check_graph_discounts.py) computes the
prices by integer min cuts and checks the retained masses and reserves
using fractions. Run it with its sibling imports on Colab, with assertions
enabled. By default it checks ten base graphs and three successive
square extensions of each, including the displayed cost recurrence.
On four of the 40 inputs the cost is positive before reserves and
negative after them. For the nine-vertex base with one square extension
the cost divided by squared total mass changes from about
$+0.00003092$ to $-0.00050288$.

Use `--draws 4800` to run three seeds of the existing prime graph
generator. It yielded 530 positive forward equalizers across the
seeds, with 361 nonconstant discount vectors and 169 zero vectors.
All 530 had nonpositive charge. These are sampled controls, with
possible repetitions across seeds and isomorphisms. None was a strict
shifted failure. Use `--rows '[78,148,136,208,288,69,130,272,33]'`
for one example, with optional `--mode unit` or `--mode reverse`.
