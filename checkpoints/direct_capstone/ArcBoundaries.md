# Growth from both endpoints of an arc

**Triangle bound.** For each arc $i\to j$ let $T_{ij}=O_i\cap O_j$ be the set of common successors. Let $c_{ij}$ be the minimum outdegree in the digraph induced by $T_{ij}$, taken to be zero when $T_{ij}$ is empty. In a nonempty digraph of minimum outdegree at least $r>0$, if these numbers average at most one over the arcs, then the digraph has a directed cycle of length at most three whenever $n\le 3r$. There is no lower bound on the indegrees. [ArcBoundary.lean](DirectCH/ArcBoundary.lean) proves the literal ceiling version and a stronger threshold.

## The count at arbitrary cutoff

Write $O_i,I_i$ for the out- and in-neighborhoods, $e$ for the number of arcs, and $L=\sum_i(r-|I_i|)_+$. Start from
$$
R_{ij}=\{j\}\cup T_{ij}.
$$
Let $g_k(i,j)$ count the vertices **outside** $R_{ij}$ reached from it in at most $k$ steps, and $G_k=\sum_{i\to j}g_k(i,j)$. If the digraph is $(k+2)$-free, then [ArcBalls.lean](DirectCH/ArcBalls.lean) proves
$$
(2r+1)e + G_k + 2L \le ne.
$$

Indeed the entire reachable set, including the seed, misses $I_i\cup I_j$. A walk to a parent would close via the corresponding endpoint in at most two more steps. Hence
$$
1+|T_{ij}|+g_k(i,j)+|I_i|+|I_j|\le n+|I_i\cap I_j|.
$$
When summed, the two intersection terms cancel. Every transitive triple is counted by its first arc on the left and its last arc on the right. Put $b_v=|I_v|$. The sum of the two endpoint indegrees is at least $re+\sum_v b_v^2$. Since $(b_v-r)^2\ge |b_v-r|$ and $e\ge nr$, it is at least $2re+2L$.

Thus $G_k\ge kre$ suffices for the literal bound at $k=\lceil n/r\rceil-2$. A loss of $e$ in this test is affordable when $L>0$. This is `literal_CH_of_arc_growth`.

## Collision with the indegree deficit at three

Suppose $n\le3r$ and there is no cycle of length at most three. Set $h=3r-n$. The [Seymour deficit theorem](DirectCH/SeymourExpansion.lean) gives $L\ge4+2h$. Consequently
$$
G_1+(1+h)e+8+4h\le re.
$$
If $T_{ij}$ is nonempty, a vertex realizing $c_{ij}$ cannot point to $j$. It sends at least $r-c_{ij}$ arcs outside the seed. When $T_{ij}$ is empty use $j$ itself. Thus
$$
\boxed{\sum_{i\to j} c_{ij}\ge (1+h)e+8+4h.}
$$
The two bounds give separate tests in `literal_CH3_of_arc_boundaries`. In particular it suffices for the one-step boundary of the seeds to average at least $r-1$. The simpler `literal_CH3_of_common_exits` uses only the induced minimum outdegrees. The boundary test can also handle common successors containing dense cyclic blocks.

## Why the weighted sign does not finish the argument

Take positive integer weights $a$ with all outgoing loads equal to $d$, and put $W=\sum a_i$, $\beta_i=a(I_i)$. Define
$$
S=\sum_{i\to j}a_i a_j \big(a(O(T_{ij})\setminus O_j)-a(T_{ij})\big),\qquad
V=\sum_i a_i(\beta_i-d)^2 .
$$
Here $O(T)$ is the union of the outgoing neighborhoods of $T$. For each arc put
$$
U_{ij}=V(D)\setminus (I_i\cup I_j\cup\{j\}\cup O_j\cup O(T_{ij})),\qquad
U=\sum_{i\to j}a_i a_j a(U_{ij}).
$$
The same triple cancellation with product weights gives the exact identity
$$
Wd(W-3d)=S+V+U+\sum_i a_i^2\beta_i .
$$
The [integer checker](check_arc_boundaries.py) verifies this identity, both positive load equations $Aa=A^\top b=d\mathbf1$, maximality, strong connectivity, both neighborhood antichains and the indicated module tests. It uses only the Python standard library.

* Replacing vertices $0,3$ of $C_{10}(1,2,3)$ by directed four-cycles gives $S=-44$ at $d=34$. Replacing $0,10$ in $C_{31}(1,\ldots,10)$ gives $S+V+U=-84$ at $d=97$.
* The modified three-block example at host parameter 25 is prime and has 94 vertices. It has $d=3093$, $W=9398$, $S=-3692832$, $V=2850694$, $U=74350$. Even $S+V+U$ is strictly negative.

These examples rule out extending the argument by asserting those signs on all such supports. They have $W>3d$ and leave the unrestricted conjecture open.
