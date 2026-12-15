# Choosing certificates after the support is known

For each oriented graph $D$, [HingeCritical](DirectCH/HingeCritical.lean)
proves an exact test for failure of [QuadHinge 3](QuadHinge.md).
The test involves two vectors and one scalar. Each choice of their
supports leaves only linear constraints. Excluding all failures for
3-free graphs would imply CH(3). The universal exclusion is open.

## Linear system

Write $A$ for the adjacency matrix with tails indexing rows. Let
$E=J-I-A-A^\top$ count distinct nonneighbors. Set
$$
 M=\begin{pmatrix}
 -4E&3A^\top-E\\
 3A-E&-E
 \end{pmatrix},\qquad
 \binom L U=M\binom x y.
$$
By **HingePair.iff_obstruction**, QuadHinge 3 fails if and only if
there are $x,y\ge 0$ of combined mass one and $c>0$ satisfying
$$
 x_i>0\implies L_i=c\le U_i,\qquad
 y_i>0\implies U_i=c\le L_i .
$$
Both copies may be positive. A vertex with both zero has no constraint.

Put $w=x+y$, $t=\sum_i x_i$, and $I=A^\top w$. The identity
$L_i-U_i=3(I_i+x_i-t)$ recovers the threshold split
$x_i=\min(w_i,(t-I_i)_+)$ from the inequalities. For this split set
$$
 P_i=3(Ax)_i-(Ew)_i-3(t-I_i-w_i)_+ .
$$
[HingePair](DirectCH/HingePair.lean) shows
$L_i=P_i+3(I_i-t)_+$ and $U_i=P_i+3(t-I_i-w_i)_+$.
[HingeValue](DirectCH/HingeValue.lean) gives the conservation identity
$$
 \sum_i w_iP_i=-\operatorname{quadHingeObj}(3,D,w,t).
$$
Thus an obstruction attains objective $-c$. Conversely at a negative
global minimum the existing KKT inequality gives $P_i\ge c$ for
every $w_i>0$ with $c$ the negative of the objective. Conservation
forces equality at each such vertex.

## Two levels of choice

Delete doubly zero vertices first. Let $S,T$ be the positive supports
of $x,y$. Their union is the whole remaining graph. A certificate
$d=(p,q)$ can depend on $S,T$. It must have positive total sum, with
$$
 p_i\ge0\quad(i\notin S),\quad q_i\ge0\quad(i\notin T),\qquad
 (Md)_{\rm lower}\le0\text{ on }S,\quad
 (Md)_{\rm upper}\le0\text{ on }T .
$$
The entries on the occupied coordinates may have either sign. Writing
$z=(x,y)$, symmetry gives the contradiction
$$
 0\ge z^\top Md=d^\top Mz\ge c\sum_j d_j>0 .
$$
This is **Obstruction.conflict** in [HingeSigned](DirectCH/HingeSigned.lean).
The same certificate works for all weight magnitudes on those supports.

[HingeCover](DirectCH/HingeCover.lean) proves
**literal_CH3_of_signed_hinge_covers**. It suffices to give certificates
for every covering pair of supports on each strongly connected,
short-return-complete 3-free graph of order at least two. The proof
completes the graph, splits along one-way cuts and handles doubly
zero vertices by induction.

## An exact separation at 13 vertices

Use zero-based row masks
`6386, 6388, 6392, 7409, 4128, 4160, 7296, 7184, 6399, 2359, 2560, 16, 1024`.
The graph is 3-free, strongly connected and short-return-complete.
One certificate working for **all** covers would have $d\ge0$ and
$Md\le0$ everywhere. This is impossible. The vector
$$
 z=(0,0,0,0,3,0,0,0,0,0,5,3,7\mid0,0,0,4,0,0,2,0,4,11,12,0,0)
$$
has $Mz\ge\mathbf 1$. It witnesses the failure of this fixed rule only.
For a support-dependent rule, take the first vector when $7\in S$,
the second when $7\in T$.
$$
\begin{aligned}
 d_1&=(0,0,0,66,0,0,44,-73,47,57,48,0,0\mid0,0,0,0,36,88,0,0,0,0,64,144,104),\\
 d_2&=(0,0,0,0,0,0,0,0,0,0,0,0,0\mid0,0,0,0,0,0,0,-1,0,0,0,1,1).
\end{aligned}
$$
Their sums are 625 and 1. Both images are nonpositive everywhere.
This is exactly the hypothesis of **signedCover_of_pivot**.

[check_hinge_pair.py](check_hinge_pair.py) checks the vectors and
constructs decision trees. Branching on a coordinate either allows
a signed coefficient there, or drops the constraint on its image
and allows a signed coefficient on the opposite copy. A floating-point
LP guides the choice. The verifier checks both branches and all leaf
inequalities using Python integers.

The Colab run found 717 one-leaf, 173 two-leaf and 35 three-leaf
trees among the 925 strongly connected induced subgraphs of order
at least four of this example. These finite checks are separate
from the Lean proofs of the general implications.

## Reversal on a fixed graph

[HingeReverse](DirectCH/HingeReverse.lean) proves **HingePair.reversal**.
On every oriented graph, QuadHinge 3 holds if and only if it holds on
the reverse graph. This uses no assumption on directed triangles.

Write $Q_D(w,t)$ for the quadratic hinge objective, and $X=\sum_i x_i$,
$Y=\sum_i y_i$. Whenever $w=x+y$ and
$x_i=\min(w_i,(t-(A^\top w)_i)_+)$, the [split value
identity](DirectCH/HingeExchange.lean) gives
$$
 Q_D(w,t)=-\binom{x}{y}^{\!\top} M \binom{x}{y}-3(t-X)^2 .
$$
In a normalized obstruction, $X+Y=1$ and $Q_D(w,X)=-c<0$.
Reverse all arcs and use
$$
 x'=y/2,\quad y'=2x,\quad w'=x'+y',\quad t'=(Y+c)/2 .
$$
The two prices become $L'=2U$ and $U'=L/2$. Thus
$L'-U'\le 3c/2$ on positive $x'$, and $L'-U'\ge 3c/2$
on positive $y'$. By the price difference identity the actual
threshold cut at $t'$ is exactly $x'$. The shift by $c/2$ is important.
The quadratic term in the split identity is unchanged, so
$$
 Q_{D^\top}(w',t')=-c-3c^2/4 .
$$
The new threshold is admissible since $0<c\le3X$. Applying this
construction in both directions proves equivalence.

## The worst direction

Minimize $Q$ with total weight one over both orientations of the
same graph. If the minimum is $-c<0$, reverse a minimizing split
and divide the new weights and threshold by $W'=(1+3X)/2$.
The new normalized value is at least $-c$. Therefore
$$
 1+3c/4\le (W')^2,\qquad
 c\le (3X-1)(1+X),\qquad
 2X-Y=3X-1>c/2 .
$$
For the strict inequality $Y>0$ follows from $L_i=c$ wherever
$x_i>0$. Hence $X<1$. [HingeOrientation](DirectCH/HingeOrientation.lean)
proves **heavy_iff**. Failure is equivalent to an obstruction with this
last strict linear inequality in one of the two orientations.

## A relaxed signed certificate

Keep the sign restrictions on $d=(p,q)$ from the ordinary certificate.
For a scalar $k\ge0$ it now suffices to have
$$
 2\sum_j d_j+k>0,\qquad (Md)_{\rm lower}\le-2k \text{ on }S,\qquad
 (Md)_{\rm upper}\le k\text{ on }T.
$$
Indeed $c\sum_jd_j\le z^\top Md\le k(Y-2X)\le-kc/2$ contradicts
the first inequality. Ordinary certificates take $k=0$.

**literal_CH3_of_prime_hinge_strategy** in [HingeTilt](DirectCH/HingeTilt.lean)
requires these certificates only on **prime**, strongly connected,
short-return-complete 3-free graphs, assuming the hinge inequality
on every proper induced subgraph. [HingePrime](DirectCH/HingePrime.lean)
uses substitution to handle a nontrivial module via the graph on
the module and the graph retaining just one representative.
At a prime step one can use ordinary certificates in either orientation
or relaxed certificates in **both** orientations. The latter must
handle both since the minimizing direction is unknown. The universal
construction remains open.

### Exact separation on a partial support

On the prime graph G21B in the checker, suppose that the upper copies of
vertices $1,2,20$ are occupied. An ordinary leaf for this information
alone would need $Md\le0$ everywhere, with negative entries of $d$
allowed only at the three specified coordinates. The checker gives
an integer $z\ge0$ with $Mz\ge\mathbf1$ and equality on those three
coordinates. Hence $0\ge z^\top Md\ge\sum_jd_j$, ruling out that leaf.
A relaxed leaf with $k=6581$ works under the very same sign constraints.
This separator concerns a partial support test only.

The Colab run returned the following leaf counts, checking all leaf
inequalities with integers. These are search results, with no claim
of minimality. The cost to compare is the smaller ordinary tree
against the sum of the two relaxed trees.

| Graph | Ordinary forward | Ordinary reverse | Relaxed forward | Relaxed reverse |
|---|---:|---:|---:|---:|
| G13 | 3 | 3 | 3 | 3 |
| G17 | 6 | 6 | 6 | 4 |
| G21 | 9 | 8 | 7 | 7 |
| G21B | 9 | 8 | 4 | 2 |
| G26 | 20 | 9 | 10 | 5 |
