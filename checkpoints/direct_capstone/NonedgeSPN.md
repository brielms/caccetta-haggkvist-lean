# An exact obstruction and repair for the minimized shifted form

[NonedgeSPN.lean](DirectCH/NonedgeSPN.lean) checks the graph, both separating vectors and the repair using the repository's `mSubMatForm`. The [standalone checker](check_nonedge_spn.py) also reproduces the integer factorization used in the proof.

Number vertices from zero. Row $i$ of $A$ has a one in column $j$ if bit $j$ of its mask is set. Use
$$
(254,508,8,16,32,68,140,284,572,125).
$$
This graph is 3-free, maximal, strongly connected and prime. Let $d=A^{\mathsf T}\mathbf1$. At $n=10$ and $q=3$ the reduced matrix is
$$
M=9A^{\mathsf T}A-dd^{\mathsf T}+J-I .
$$
We seek an entrywise nonnegative correction $N$ such that $M-N$ is positive semidefinite.

## Why arcs are required

Put $w=(2,2,-1,-1,-1,-1,0,0,2,2)$. Then
$$
Aw=(-2,-2,-1,-1,-1,-1,-2,-1,-2,-2).
$$
We have $\sum w_i=4$, $\|w\|^2=20$, $\|Aw\|^2=25$ and $\sum (Aw)_i=-15$. The minimizing shift is $-5$ and
$$
w^{\mathsf T}Mw=9\cdot25-15^2+4^2-20=-4.
$$

Every positive coordinate points to every negative coordinate. Thus $ww^{\mathsf T}$ is positive semidefinite and nonnegative on nonedges. Any correction vanishing on adjacent pairs gives $w^{\mathsf T}Nw\ge0$, which is impossible. The witness has negative entries on arcs, so it does not disprove ordinary SPN or scalar copositivity.

## Three arc pairs are optimal under the unit cap

Now impose $0\le N\le J-I$. A unit symmetric entry on one opposite-sign pair gives $w^{\mathsf T}Nw=-4$, enough for this particular vector. To test the entire matrix, take
$$
v=(12,9,-6,-6,-6,-5,0,3,9,12).
$$
Its reduced value is $-322$. The only negative product on a nonedge comes from vertices 5 and 7, giving at most 30 units of relief across both orders. Each ordered adjacent entry contributes at most 72 times its coefficient. Thus
$$
72\sum_{i,j:\ A_{ij}+A_{ji}=1}N_{ij}\ \ge\ 292.
$$
A correction on at most two unordered adjacent pairs could supply only 288.

Put ones in both orders of the three arc pairs $\{0,2\},\{0,3\},\{0,4\}$ and the two nonedges $\{4,6\},\{5,7\}$, with zeros everywhere else. The leading principal minors of $M-N$ are
$$
8,\ 64,\ 792,\ 8576,\ 124432,\ 1621984,\ 8730238,\ 60821053,\ 224153044,\ 137587947.
$$
Lean checks a sum of ten squares with positive coefficients after clearing denominators. The proof establishes the unit-capped decomposition for this example. Universal validity of the cap at $q\ge3$ remains open.

## One cut per orthant

[UnitCap.lean](DirectCH/UnitCap.lean) gives an exact result on all signed rank-one tests. Write $F_q(B,x)$ for the reduced form with adjacency replaced by $B$, and $L(x)=(\sum x_i)^2-\sum x_i^2$. Fix any nonnegative matrix $A$. The following statements are equivalent.

1. For every $0\le B\le A$ and $w\ge0$, we have $F_q(B,w)\ge0$.
2. For every partition of the vertices into two parts, put $N_{ij}=1$ across the partition and zero elsewhere. Then $F_q(B,x)\ge x^\top N x$ for every $0\le B\le A$ and every $x$ nonnegative on the first part and nonpositive on the second.
3. For each $0\le B\le A$ and signed $x$, there exists some symmetric $0\le N\le J-I$ with $F_q(B,x)\ge x^\top N x$.

For the forward implication replace $x$ by $-x$ if necessary so that $\sum_i (Bx)_i\ge0$. Swapping the parts leaves $N$ unchanged. Write $x=u-v$ for its disjoint positive and negative parts. The cut cancels precisely the crossing terms, leaving $L(u)+L(v)$ as the pair contribution. Scale row $i$ of $B$ by
$$
\frac{\max((Bx)_i,0)}{(Bu)_i}
$$
with ratio zero when the denominator vanishes. The resulting $C$ satisfies $0\le C\le B$. The vector $Cu=(Bx)_+$ has smaller or equal sum of squares and larger or equal squared sum. Thus
$$
F_q(B,x)-x^\top N x\ \ge\ F_q(C,u)+L(v).
$$
This proves the second statement, and the third follows directly. A nonnegative vector gives the converse since its charge against any admissible $N$ is nonnegative.

For $q$-free digraphs the three tests hold unconditionally through order $2q+2$. On every initial segment of orders starting at two, and every $q\ge3$, they are also equivalent to checking only $F_q(A,w)\ge0$ for binary adjacency matrices and strictly positive $w$. At a first failure the critical core gives $F_{q_0}(A,w)\le0$ with $2\le q_0<q$ and $L(w)>0$. The coefficient of $q_0^2$ is then strictly negative, so $F_q(A,w)<0$.

The quantifier on $N$ matters. In the second statement one cut works for a whole orthant and every thinning. A unit-capped SPN decomposition of a fixed matrix requires one correction that works for **all** orthants at once. [An eight-vertex example](SliceNonedgeSPN.md) refutes that simultaneous choice at $q=2$. [Signed tests at proportional shifts](AlignedShifts.md) address the nonedge restriction at $q\ge3$.

## Finite square lists can miss a binary repair

A separate [integer checker](check_sparse_squares.py) tests a simultaneous construction on a maximal, strongly connected, prime 3-free graph with 27 vertices. The rows form an antichain under inclusion, as do the columns. This example limits a possible way of choosing one correction on all orthants.

Start with the circulant on seven labels with steps one and two. Replace label zero by the circulant on 19 vertices with steps one through six. Delete the arc from outer label six to inner label zero. Two additional vertices restore maximality. The function `graph()` specifies their arcs and checks the resulting bit masks against the supplied list.

Write $A_i$ for row $i$, $e_i$ for a coordinate vector, $d_{ij}=A_i-A_j$ and $f_{ij}=e_i-e_j$. Consider the proposal to write the reduced matrix as $N+\sum_v c_v vv^\top$ with $N$ entrywise nonnegative, $c_v\ge0$, and $v$ in the following list over all indices, taking distinct $i,j$ for differences.

$$
e_i,\quad A_i,\quad 3A_i\pm e_k,\quad
d_{ij},\quad f_{ij},\quad 3d_{ij}+f_{ij},\quad 3d_{ij}\pm e_k.
$$

The checker uses an entrywise nonnegative symmetric integer matrix $G$. The minimum of $v^\top G v$ over this list is one, but the entrywise pairing of $G$ with $26\widetilde M$ is $-80593$. This rules out the entire list even without any upper bound on $N$. A negative principal minor of order two shows why $G$ cannot separate the full PSD cone.

On the same graph, put ones on the following pairs in both orders, with all other entries zero.

$$
(0,20),\ (0,22),\ (0,24),\ (20,25),\ (20,26),\ (22,26),\ (24,26).
$$

Fraction-free elimination verifies that all leading principal minors of $26(\widetilde M-N)$ are strictly positive. Thus a binary repair exists. This example is checked in Python with integer arithmetic and has no role in the Lean axiom audit.
