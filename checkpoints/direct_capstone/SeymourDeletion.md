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

## What the argument uses

The forward price can be any positive $x$: if the reverse uniform price has a unique witness $u$, some forward witness for $x$ must lie outside $u$. Otherwise add a sufficiently large multiple of the same $z$ to $x$. Only the reverse uniform column margins need the integer lower bound of one.

On $C_{3r+1}(1,\ldots,r)$ both degree inequalities are equalities at every vertex. The same holds on the lexicographic product $C_4[C_4]$ ($n=16$, $r=5$). Transitive tournaments also allow distinct witnesses: the sink meets the forward bound and the source meets the reverse bound. For a strongly connected nonregular control with one deficient vertex, start with $C_{3r+2}(1,\ldots,r)$ for $r\ge2$ and replace $0\to r$ by $0\to r+1$. Its minimum outdegree is $r$, and only vertex $r$ has indegree $r-1$. The unit steps preserve strong connectivity. Every simple directed walk of at most three edges around a putative cycle advances at most $3r+1$, less than the order.

For multiple exceptional vertices $K$, the same deletion would require controlling $\sum_{u\in K}F_{uj}$. A common out-neighbor of two deleted vertices already receives a contribution of two. A parent column with margin one can then have a negative child column sum. This is the point where the single-deletion proof stops.
