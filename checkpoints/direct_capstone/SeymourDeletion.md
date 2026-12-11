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

## Total indegree deficit and common successors

Suppose \(D\) is 3-free, \(n\le 3r\), \(r>0\), and \(d^+(v)\ge r\) for every vertex. Set \(L=\{v:d^-(v)<r\}\) and \(\Delta=\sum_v \max(0,r-d^-(v))\). All degrees here refer to the same graph. The proofs allow surplus outgoing arcs.

### Equality on the low vertices

The [support lemmas](DirectCH/SeymourSupport.lean) start with a positive price \(w\) and \(Fw\ge0\). Weighted Seymour on the reverse graph and minimax give a probability \(p\) with \(p^\top F\le0\). Pairing with \(w\) shows that \(p^\top F=0\) and \(p\) vanishes wherever \(Fw>0\). At each column \(j\) we therefore have

\[
p_j+2p(N^-(j))+p(N^+(j))=1.
\]

If all indegrees are at least \(r-1\), take \(w=\mathbf1\). The row sums are nonnegative and are positive off \(L\), so \(p\) is supported in \(L\). The complement of \(L\) is nonempty by summing the degrees. On that complement, reverse Seymour gives a column whose internal sum is nonpositive. Its full sum is positive. The rows of \(L\) must therefore make a strictly positive contribution to that column, ruling out a constant \(p\) on \(L\).

Suppose every low vertex has at most one low successor. The column equation forces every low vertex to have a low predecessor. Indeed, if \(j\in L\) has none then either \(p_j=1\) or \(p_j+p_k=1\) for its unique low successor \(k\). Every arc \(u\to v\) gives \(2p_u+p_v\le1\), so the latter case forces \(p_k=1\) as well. Sinklessness excludes an atom of mass one. Consequently each low vertex has exactly one predecessor and one successor in \(L\). On these cycles the equation becomes \(2p_{\rm prev}+p_j+p_{\rm next}=1\). Applying it just after a maximum and a minimum gives \(2\max p+2\min p=1\) on \(L\). Both entries following a maximum are minima and both entries following a minimum are maxima. Hence all entries are \(1/4\), a contradiction.

There is thus a low vertex with two distinct low successors. The [tied-cycle theorem](../shen_extension/TiedDual.lean) also gives a nonempty subset \(T\subseteq L\) with internal predecessors and zero row sums. Summing the degree constraints at a zero row gives \(n=3r\), \(d^+=r\), and \(d^-=r-1\) there. If the vertex with two low successors is in \(T\), its two predecessors along a chain and its two successors give five distinct vertices with it. Otherwise four consecutive vertices of \(T\) and the vertex outside \(T\) suffice. This proves `near_regular_structure`.

### Growing every set containing the low vertices

Let \(K\supseteq L\) be proper and write \(H=V\setminus K\). We already know \(|K|\ge2\). The [expansion theorem](DirectCH/SeymourExpansion.lean) gives \(j\in H\) with two distinct parents in \(K\) and \(\sum_{i\in H}F_{ij}\le0\) simultaneously.

For a contradiction suppose every column with nonpositive internal sum has at most one parent in \(K\). Its full sum is at least one, and \(K\) can contribute at most one. Equality forces its internal sum to be zero, its outdegree to be \(r\), and the vertex to point to every member of \(K\) except its unique parent. Thus all internal column sums are nonnegative. Apply the equality argument on the reversed graph induced on \(H\) to get \(z\ge0\), \(\sum z=1\), \(F_Hz=0\), supported on those zero columns.

Two positive vertices with different parents cannot be adjacent, since an arc between them closes a directed triangle through one of the parents. Yet the support cannot split into two nonempty parts with no arcs across. For one positive vertex from each part the sum of their two score rows is nonpositive on the support and strictly negative at the first vertex. This contradicts \(F_Hz=0\). Hence there is one common parent \(a\).

Fix \(b\in K\setminus\{a\}\). Every positive vertex \(x\) points to \(b\). Each successor \(u\) of \(b\) in \(H\) has no arc into the support, since \(x\to b\to u\to x\) is forbidden. The zero row at \(u\) now forces every positive vertex to point to \(u\). Inside \(K\), the only possible exception is \(a\), and \(b\to a\) would close a triangle. Thus \(\{b\}\cup N^+(b)\subseteq N^+(x)\), impossible because \(d^+(x)=r\le d^+(b)\).

### The total deficit bound

Let \(d=1+3r-n\). The two forward degree witnesses each have indegree shortfall at least \(d\). The [total deficit bound](DirectCH/SeymourExpansion.lean) proves
\[
\Delta\ \ge\ 2d+2\ =\ 4+2(3r-n).
\]

Suppose instead that \(\Delta\le2d+1\). At most one unit remains outside the two witnesses, so \(|L|\le3\). If no vertex is short by more than \(d\), every row sum is nonnegative. The same predecessor and fork arguments then force \(|L|\ge5\). Hence some \(a\) is short by at least \(d+1\). Pair it with a distinct forward witness \(b\). The entire budget is consumed, with losses exactly \(d+1\) and \(d\), and \(L=\{a,b\}\).

Taking \(K=L\) gives a common successor \(y\). Doubling the price at \(y\) makes every row nonnegative. The resulting left-kernel probability can only charge \(a\) and vertices nonadjacent to \(y\). Its equation at \(y\) forces \(p_a=1/2\).

At any other positive coordinate \(j\), the entry \(F_{aj}\) must vanish. Otherwise its contribution has magnitude \(1/2\), while all other rows together can offset at most \(1/2-p_j\) because \(F_{jj}=0\). Hence all other positive vertices point to \(a\), contradicting the equation at \(a\). The literal Lean statement is [`literal_CH3_of_total_deficit`](DirectCH/SeymourReach.lean).

### What carries to larger cutoffs

[`isQFree_of_walk_projection`](DirectCH/SeymourReach.lean) allows an auxiliary edge \(x\to y\) to represent a walk of length \(d\) with \(md+p(x)\le q+p(y)\). Zero-length steps must strictly increase the potential. On a closed walk the potentials cancel, so any nonempty closed walk of length at most \(m\) projects to one of length between one and \(q\). In particular, for \(3k\le q\), a \(q\)-free graph whose positive-radius \(k\)-balls all have size at least \(s>0\) with \(n\le3s\) must have total deficit at least \(4+2(3s-n)\) among its incoming \(k\)-balls.

For a least literal counterexample, reverse induction on \(V\setminus K\) yields a vertex \(j\notin K\) satisfying
\[
|K|+q\,d^-(j)<n+q\,|N^-(j)\cap K|.
\]
Thus [`two_parent_induction`](DirectCH/SeymourReach.lean) propagates a property from \(K\supseteq L\) if any two distinct vertices with the property pass it to every common successor. At cutoff three there is no additional size hypothesis. At higher cutoffs the proof requires \(|K|\ge n-q(r-1)\).

The general case remains open. Even for \(q=3\), the argument leaves configurations with \(\Delta\ge4\) that satisfy the expansion condition. At larger cutoffs the existence of a walk representation meeting the required degree and deficit hypotheses is also open.

## Sharp and nonregular controls

On $C_{3r+1}(1,\ldots,r)$ both degree inequalities are equalities at every vertex. The same holds on the lexicographic product $C_4[C_4]$ ($n=16$, $r=5$). In a transitive tournament the sink meets the forward bound and the source meets the reverse bound. For a strongly connected nonregular control with one deficient vertex, start with $C_{3r+2}(1,\ldots,r)$ for $r\ge2$ and replace $0\to r$ by $0\to r+1$. Its minimum outdegree is $r$, and only vertex $r$ has indegree $r-1$. The unit steps preserve strong connectivity. A putative simple directed cycle of at most three edges advances at most $3r+1$, less than the order.

Adjoin a source $u$ pointing to every vertex of $C_{3r+1}(1,\ldots,r)$. Every retained column has margin one. Here $Fz=e_u$ forces $z$ to be uniform on the entire circulant. Indeed, the equation on each retained row equates two consecutive blocks of $r$ coordinates. Their block sums have period $r$ on $3r+1$ positions, so they are constant. Subtract adjacent block sums to obtain $z_i=z_{i+r}$, which again forces constancy. This example requires arbitrarily large support even for a single deletion.

Exact enumeration on all labeled 3-free digraphs of orders two through five checked both degree witnesses on 31,112 graphs. Of these, 998 had a unique reverse witness. With each labeling tested at $b_i=1$ and $b_i=i+1$ (labels $0,\ldots,n-1$), 10,624 proper nonempty retained-set and price combinations met the hypothesis. Solving the child equations over the rationals gave $Fz=\mathbf1_K$ in all 10,624, including 8,664 with at least two deleted vertices. [Reproduce the exact checks](check_seymour_deletion.py)
