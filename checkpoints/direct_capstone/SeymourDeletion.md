# Two distinct degree witnesses from weighted Seymour

Let $D$ be a finite digraph with no directed cycle of length at most three and $n\ge2$. There are **distinct** vertices $v,w$ satisfying

$$
1+2d^+(v)+d^-(v)\le n,\qquad 1+d^+(w)+2d^-(w)\le n.
$$

Consequently, if $\delta^+(D)\ge r$ and at most one vertex has indegree below $r$, then $n\ge3r+1$. Equivalently, every counterexample to literal $\mathrm{CH}(3)$ has at least two vertices of indegree below $r$, regardless of the size of the indegree deficit. The result applies directly to the original graph.

## Proof

Use the adjacency convention $A_{ij}=1$ for $i\to j$, and put $F=I+2A+A^\top-J$, with $J$ the all-ones matrix. Off the diagonal, $F_{ij}$ is $1$ for $i\to j$, $0$ for $j\to i$, and $-1$ for a nonedge. The diagonal is zero.

Weighted Seymour on a 3-free graph gives, for every nonnegative price $x$, some $v$ with $(Fx)_v\le0$. Indeed, the vertex, its in-neighbors, out-neighbors and exact second out-neighbors are pairwise disjoint. The same statement on the reverse graph and finite minimax give a probability vector $z$ satisfying $Fz\le0$. Both facts apply to every nonempty induced subgraph.

Apply the two witness statements to the uniform price. If distinct witnesses cannot be chosen, the forward and reverse sets of witnesses must both be the same singleton $\{u\}$. Put $H=V\setminus\{u\}$. Every row and column sum of $F$ indexed by $H$ is a positive integer. For $j\in H$,

$$
\sum_{i\in H}F_{ij}=\sum_{i\in V}F_{ij}-F_{uj}\ \ge\ 1-F_{uj}\ \ge\ 0.
$$

Take a reverse-Seymour dual $z$ on $H$, so $F_Hz\le0$. Summing its coordinates gives

$$
0\ \ge\ \sum_{i\in H}(F_Hz)_i
=\sum_{j\in H}z_j\sum_{i\in H}F_{ij}
\ \ge\ \sum_{j\in H}z_j(1-F_{uj})\ \ge\ 0.
$$

All inequalities are equalities. Each row of $F_Hz$ is zero, and every positive coordinate of $z$ is an out-neighbor of $u$. Extend $z$ by zero at $u$. Then $Fz=e_u$ exactly. The price $x=\mathbf1+(1+|(F\mathbf1)_u|)z$ has $Fx>0$ on every vertex, contradicting forward weighted Seymour. This proves the distinct-witness theorem.

If $n\le3r$ and $d^+\ge r$ everywhere, each of the two displayed degree bounds forces its witness to have indegree below $r$. This proves the consequence. The case $n=1$ and $r\ge1$ cannot occur in a loopless graph.

## Deleting a set with an arbitrary reverse price

Let $K\subsetneq V$, put $H=V\setminus K$, and take any strictly positive reverse price $b$. Suppose

$$
(F^\top b)_j\ge b(K) \quad\text{for every }j\in H.
$$

Then there is a probability $z$ supported on $H$ such that **$Fz=\mathbf1_K$**. In fact every reverse-Seymour dual on $H$ works. Extend such a dual by zero. It satisfies $(Fz)_i\le0$ on $H$ and $(Fz)_i\le1$ on $K$ since $F_{ij}\le1$. Consequently

$$
b(K)\le \sum_{j\in H}z_j(F^\top b)_j=b^\top Fz\le b(K).
$$

Every coordinate must attain its upper bound because $b>0$. In particular each deleted vertex points to every vertex of $\operatorname{supp}z$. For **any** positive forward price $x$, adding a sufficiently large multiple of $z$ forces a forward witness for $x$ in $H$. Taking $K=\{u\}$ and $b=\mathbf1$ gives the single-deletion result above. The formal statements are `SeymourDeletion.subset_deletion_direction` and `SeymourDeletion.weighted_witness_in_retained`.

The coefficient of $b(K)$ is sharp. In the transitive triple $a\to h\to c$ with $a\to c$, take $K=\{a,c\}$, $b_a=b_h=1$, and $b_c=\varepsilon>0$. The sole retained column has margin $1$, so the ratio to $b(K)$ is $1/(1+\varepsilon)$. The only supported probability is $e_h$, whose load at $c$ is zero. Thus every proposed universal factor below one fails on this triple.

For multiple low-indegree vertices of a hypothetical counterexample, the remaining question on this route is to produce a positive $b$ meeting the displayed bound on $H$. At uniform prices every high vertex has margin at least one, while $b(K)=|K|$.

There is also a shorter route to the one-exception corollary. The repository's two-Seymour-vertices theorem supplies two distinct vertices with $d^{++}\ge d^+$ in every sinkless oriented graph. Three-freeness gives $1+2d^++d^-\le n$ at **both**. Positive minimum outdegree supplies sinklessness. This proves `SeymourDeletion.order_of_at_most_one_low_indegree` directly. [Two-Seymour-vertices theorem](../shen_extension/TwoSeymourVertices.lean)

## A necessary condition when the minimum indegree is one short

Suppose $n=3r$, every outdegree is $r$, and the minimum indegree is $r-1$. Let $L$ be the vertices of indegree $r-1$ and $H=V\setminus L$. Then $F\mathbf1$ vanishes on $L$ and is positive on $H$. The forward Seymour dual $p^\top F\le0$ consequently satisfies $p^\top F=0$ and is supported on $L$, by evaluating at $\mathbf1$.

If $|L|<r$, **two distinct heads** $h\in H$ must each satisfy the following restrictions. Write $P_h=L\cap N^-(h)$, let $Z_h$ be the vertices of $L$ nonadjacent to $h$, and put $\eta_h=d^-(h)-r$. Then

$$
p(P_h)=p(Z_h),\qquad |P_h|-|Z_h|\ge 1+2\eta_h,\qquad
N^-_L(P_h)\setminus P_h\subseteq Z_h.
$$

Indeed, every $h\in H$ has at least $r-|L|>0$ predecessors in $H$. Apply the two-Seymour-vertices theorem to the reverse of $D[H]$. Both resulting heads have $(F_H^\top\mathbf1_H)_h\le0$. Their full column sums are $1+2\eta_h$, and deleting $L$ subtracts exactly $|P_h|-|Z_h|$. The identity $p^\top F=0$ gives the mass equality. The containment follows because $h\to a\to b\to h$ is forbidden when $b\in P_h$.

In particular the **same two heads** work for every forward dual $p$ and every real $c$:

$$
1+2\eta_h \le \sum_{i\in L}(1-cp_i)F_{ih}
\le \sum_{i\in L}|1-cp_i|.
$$

This excludes a dual uniform on all of $L$, and also any dual whose scalar multiple lies at $\ell^1$ distance less than one from $\mathbf1_L$, for arbitrary $|L|<r$. It leaves the case of unequal-mass coordinates on $L$ with the displayed equal subset sums.

## Sharp and nonregular controls

On $C_{3r+1}(1,\ldots,r)$ both degree inequalities are equalities at every vertex. The same holds on the lexicographic product $C_4[C_4]$ ($n=16$, $r=5$). In a transitive tournament the sink meets the forward bound and the source meets the reverse bound. For a strongly connected nonregular control with one deficient vertex, start with $C_{3r+2}(1,\ldots,r)$ for $r\ge2$ and replace $0\to r$ by $0\to r+1$. Its minimum outdegree is $r$, and only vertex $r$ has indegree $r-1$. The unit steps preserve strong connectivity. A putative simple directed cycle of at most three edges advances at most $3r+1$, less than the order.

Adjoin a source $u$ pointing to every vertex of $C_{3r+1}(1,\ldots,r)$. Every retained column has margin one. Here $Fz=e_u$ forces $z$ to be uniform on the entire circulant. Indeed, the equation on each retained row equates two consecutive blocks of $r$ coordinates. Their block sums have period $r$ on $3r+1$ positions, so they are constant. Subtract adjacent block sums to obtain $z_i=z_{i+r}$, which again forces constancy. This example requires arbitrarily large support even for a single deletion.

Exact enumeration on all labeled 3-free digraphs of orders two through five checked both degree witnesses on 31,112 graphs. Of these, 998 had a unique reverse witness. With each labeling tested at $b_i=1$ and $b_i=i+1$ (labels $0,\ldots,n-1$), 10,624 proper nonempty retained-set and price combinations met the hypothesis. Solving the child equations over the rationals gave $Fz=\mathbf1_K$ in all 10,624, including 8,664 with at least two deleted vertices. [Reproduce the exact checks](check_seymour_deletion.py)
