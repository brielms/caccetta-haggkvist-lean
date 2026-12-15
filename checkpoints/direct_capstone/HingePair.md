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
at least four of this example. The three larger examples in the
script needed 6, 9 and 20 leaves at full support. These counts depend
on the search heuristic. Those finite checks are separate from the
Lean proofs of the general implications.
