# Opposite corners on completed prime supports

Write $M=I+qA$. A probability vector $p$ pays a head $h$ if
$(M^\top p)_h\le1$. A fair pair gives mass $1/2$ to each end of a nonedge.
All graph labels below start at zero.

The all-cutoff deletion theorem extends the complete-cut argument to
arbitrary separators and identifies the arcs that survive in a minimal
obstruction. [Separator distances and shortest cycles](SeparatorTransport.md)

A nine-vertex prime separates pooling all outgoing children from adding a
single second-neighborhood child. The same analysis supplies a capacitated
matching at each cheapest pivot and a finite-path bound for all cutoffs.
[Pivot routing and exact certificates](PivotRouting.md)

## A complete cut gives a pair certificate

**Theorem.** Every strongly connected prime maximal 3-free digraph whose
nonedge graph is disconnected has a mixture of fair pairs paying every head.
Arcs inside either side of the cut are allowed. At cutoff $q\ge4$, the
nonedge graph of every strongly connected $q$-free digraph of order at least
two has vertex connectivity at least $q-2$. This bound is sharp.

**Proof for three.** Split the components of the nonedge graph into two
nonempty parts $K,L$. Every cross pair is adjacent. Put $R_{ij}=1$ when
$i\in K$ points to $j\in L$. Identify a row or column with its set of ones.
An arc $i\to h$ inside $K$ implies $R_h\subseteq R_i$, since a column in
the difference would complete a directed triangle. Conversely, if
$R_h\subsetneq R_i$, the arc $i\to h$ is present. A reverse two-step path
inside $K$ would require $R_i\subseteq R_h$, and a reverse two-step path
through $L$ would require a column in $R_h\setminus R_i$. Maximality therefore
forces the arc. Incomparable rows are nonadjacent. Inside $L$ the same argument
orders arcs from smaller columns to larger columns.

Equal rows form a module. Their relations to $L$ agree by definition, and
the preceding comparisons decide their relations to every unequal row.
Primeness thus makes all rows distinct and all columns distinct. Let $U$ be
the inclusion-minimal rows and $V$ the inclusion-maximal columns. Both are
independent. A root in $U$ has no outgoing arc inside $K$, and a root in
$V$ has none inside $L$.

Every vertex of the bipartite tournament on $U,V$ has an outgoing cross
arc. Indeed a zero minimal row would be a sink in the original graph.
A column witnessing a one can be enlarged to a maximal column. Dually a
maximal column has a zero, which persists on passing to a smaller row.
Choose a sink strongly connected component of this bipartite tournament.
It has more than one vertex and inherits the [bipartite game certificate](SquareRoots.md#the-bipartite-case-at-all-orders).
Extend the certificate by zero across the rest of $U\cup V$, which receives
no arcs from that component.

For any remaining $h\in K$, choose $i\in U$ with $R_i\subseteq R_h$.
Every supported column pointing to $h$ also points to $i$, and no supported
row points to $h$. The head load at $h$ is bounded by the one at $i$.
For $h\in L$, take a maximal column containing its column and apply the
same comparison. The pairs used on the core remain nonedges in the full graph.

**Proof for larger cutoffs.** Suppose deleting $T$ disconnects the nonedge
graph. Split the remaining vertices into nonempty sides $K,L$ with every
cross pair adjacent. Any cross arc belongs to a directed cycle by strong
connectivity. On a shortest directed cycle meeting both sides, every pair
with one vertex in $K$ and one in $L$ is consecutive. A cross chord in
either direction would give a shorter cycle still meeting both sides.
Consequently at most two cycle vertices lie on each side. If there are two
on both sides, those four vertices already use both cyclic neighbors of
each other across the cut, and the cycle has length four. Otherwise at
most three cycle vertices lie outside $T$. The cycle has length at least
$q+1\ge5$, so $|T|\ge q-2$. On the directed $(q+1)$-cycle, deleting the
$q-2$ nonneighbors of any vertex isolates it in the nonedge graph.

For a nonbipartite prime example, take cross rows $001,010,101$, add all
strict row and column comparisons in the directions above, and use uniform
mass on the two minimal rows and the two maximal columns. The maximum head
load is exactly one.

## Induction on the intermediates of a nonedge

Fix a nonedge $s,v$ in a maximal 3-free graph and put

$$
X=N^+(s)\cap N^-(v),\qquad Y=N^+(v)\cap N^-(s).
$$

Both sets are nonempty. An arc $X\to Y$ would make a triangle through $s$,
and an arc $Y\to X$ would make one through $v$. Let $a,b$ be ordinary
one-sided certificates on the proper induced graphs on $X,Y$, respectively.
They are supplied by induction in a smallest ordinary counterexample. The
distribution

$$
p=\tfrac14(e_s+a+e_v+b)
$$

is a mixture of fair pairs. Give probability $1/2$ to $\{s,v\}$, and
otherwise sample one endpoint from each of $a,b$.

**Head bounds.** The load at $s,v$ equals one. On $X$ the incoming
contribution from $s$ is $3/4$, and the local load from $a$ is at most
$1/4$. The same bounds apply on $Y$. An additional head $h\to s$
receives no arc from $X$. It receives none from $v$, since that would put
it in $Y$. Only $b$ can charge it, giving load at most $3/4$.
Similarly an additional $h\to v$ has load at most $3/4$. Hence $p$
pays all heads in $N^-[s]\cup N^-[v]$. In particular this proves the pair
bound if every vertex outside the diagonal points to at least one endpoint.
It also proves the price test for every price supported on this union. A
price supported on a transitive clique qualifies by taking its sink as $s$
and any nonneighbor as $v$. Such a vertex exists in every nontrivial strong
3-free graph. Otherwise no successor of $s$ could reach a predecessor of
$s$ or return to $s$.

For these clique-supported prices the argument is unconditional. The set
$X$ contains no priced head. If $Y$ contains any priced vertices, use a
point mass at the last of them in the clique order for $b$. Its internal
load is at most one on every priced head in $Y$. If $Y$ has no priced
vertices, any point mass there works. Every other priced head already has
the bound above. This also works whenever the positive support lies in
$N^-[s]$ and its intersection with $Y$ induces an acyclic graph.

For a remaining head $h$ the exact load is

$$
\frac34\left(A_{sh}+A_{vh}+a(N^-(h))+b(N^-(h))\right).
$$

Equal mass on the two diagonals can overcharge these heads. On the bipartite
graph with outgoing masks $(2,20,8,17,32,5)$, price the three even vertices
equally. Their costs are $1/3$ and the odd vertices have cost two. Every
four-block distribution above has half its mass on each part and costs $7/6$.

Allow the distribution $(a+b)/2$ from each diagonal to enter the mixture
independently. It still consists entirely of fair pairs, and different
diagonals can now put different total mass on the two bipartite parts. Write
$g_w(S)=\min_{a\in\mathcal C(D[S])}\sum_{i\in S}a_i(w_i+3(Aw)_i)$.
This would give a certificate whenever

$$
\min_{s\not\sim v,\ s\ne v}
  \left[g_w\big(N^+(s)\cap N^-(v)\big)
       +g_w\big(N^+(v)\cap N^-(s)\big)\right]\le2
\qquad(w\in\Delta).
$$

**A nine-vertex obstruction and a repair.** The displayed inequality fails
on the strong prime maximal graph with outgoing masks
$(26,28,264,48,96,192,132,263,25)$. Use prices
$(0,0,1039,882,528,588,646,568,594)$ of total 4845. The minimum sum of the
two child prices is 9697, above the budget 9690. The only affordable
pairs are $\{0,5\}$ and $\{5,8\}$. On the diagonal $\{3,7\}$ the two return
sets are $\{5\}$ and the tight directed cycle $0\to1\to2\to8\to0$.
The cycle forces uniform conditional mass, so the two expensive partners
must also receive weight. For the other diagonals, every child except the
three-vertex path $8\to0\to1$ has a universal sink. On that path the child
simplex has vertices $(0,0,1),(1/3,0,2/3),(2/7,1/7,4/7)$ in path order.
These facts give the stated minimum by exact enumeration.

Keep the local certificate on either one of $X,Y$ and allow a free endpoint
in the other. The two endpoints are still nonadjacent. For a normalized price
write $m_w(S)=\min_{j\in S}c_j$. The repaired sufficient inequality is

$$
\min_{s\not\sim v,\ s\ne v}
  \min\{g_w(X)+m_w(Y),\ m_w(X)+g_w(Y)\}\le2.
$$

There is an especially simple admissible pair when one chosen endpoint is
a sink of its own return set. Its point mass is then an internal certificate.
On the nine-vertex example, mix the following seven pairs equally.

$$
\{0,5\},\quad \{2,4\},\quad \{2,5\},\quad \{3,6\},\quad
\{3,7\},\quad \{4,7\},\quad \{6,8\}.
$$

Each pair has a witnessing square with a sink on at least one side. The
maximum head load of the mixture is exactly one. In a separate graph
mutation search this same restriction sufficed on 1,745 prime completions.
On 892 of those graphs it excluded at least one nonedge. The inequality
above remains open in general.

**The complete-cut proof supplies these pairs.** Within the binary game on
the independent sets $U,V$ from the first theorem, successively remove
dominated or duplicate pure strategies. A minimizing row contained in another
row can replace the larger one; a maximizing column containing another
column can replace the smaller one. Optimal strategies extend by zero in
reverse elimination order, since each removed strategy has a retained
dominator when it is removed. The game value stays strictly between zero
and one. The bipartite game and its atom-capping argument on the remaining
matrix therefore give optimal strategies with atoms at most $1/2$ and the
same bounds at removed opponent strategies.

Any two remaining rows are now distinguished in both directions by remaining
columns. They occur on opposite corners with these two columns as the other
diagonal. Those columns have no outgoing arcs in $L$, so both return sets
lie in $K$. The two rows have no outgoing arcs in $K$, making each a sink
of its respective return set, even in the full graph. The column argument is
the same. Thus the fair pairs used by the bipartite construction are
admissible even with the sink restriction.

**A connected case.** If the nonedge graph is bipartite, the original graph
is the union of two transitive cliques $K,L$. In a strong 3-free graph their
sinks $s,v$ are nonadjacent. For example, $s\to v$ would make any outgoing
arc of $v$ return through $K$ to $s$ in a triangle. Every successor of $s$
lies in $L$ and points to $v$. Choose the last such successor $x$ in $L$.
Choose $y$ similarly among the successors of $v$ in $K$. No successor of
$x$ lies in $K$, since it would point to $s$ and make a triangle. Likewise
every successor of $y$ lies in $K$. The square $s\to x\to v\to y\to s$
satisfies the orbit lemma below. Its uniform distribution pays all heads.
Both of its diagonals have a witnessing square with sink endpoints.

## Fixed pivots and an all-cutoff repair

On $C_{qr+1}(1,\ldots,r)$, averaging the head constraints forces equality
at every head. The integer determinant of $I+qA^\top$ is one modulo $q$,
so the unique root certificate is uniform. Restrict it to a pivot's $r$
successors and normalize. Their transitive tournament has a sink of load
$(1+q(r-1))/r>1$ for $r\ge2$. Every fixed four-part pivot fails.
The restriction to $X,Z$ already fails on $C_{q+1}$ because it omits
the pivot.

**Orbit lemma.** In a $q$-free digraph, $q\ge3$, suppose a directed cycle
has the following property. At every consecutive step $u\to j$, every other
successor of $u$ points to $j$. Uniform mass on the cycle pays all heads
and is a mixture of fair pairs.

Indeed, the out-neighborhoods of any $q$ consecutive cycle roots are
pairwise disjoint. If a head $h$ is hit at times $i$ and $i+t$,
$1\le t<q$, then $h\to v_{i+1}$ closes a walk of length $t+1$.
If $h=v_{i+1}$, the later hit itself gives a closed walk of length $t$.
Also $v_i$ is outside all $q$ neighborhoods starting at time $i$.
Count each head in these disjoint sets and average over starting positions.
The resulting inequalities are exactly the head bounds. Vertices $v_i$
and $v_{i+2}$ are nonadjacent. A forward shortcut contradicts the step
property at $i$ and a reverse shortcut makes a triangle. The uniform law
is the average of the fair pairs $\{v_i,v_{i+2}\}$.

On the tight circulant take steps $i\mapsto i+r$. They visit every vertex.
Each out-neighborhood certificate is forced onto its sink $i+r$, since that
sink receives from every other child vertex. Mixing these certificates over
*all* pivots reaches the unique uniform law. In particular a fixed number of
out-neighborhood pivots cannot suffice even on this family.

## Why the two arc inequalities separate

The outgoing bitmasks

$$
(2,508,536,560,608,704,896,772,1548,1,573)
$$

give a strong prime maximal 3-free graph. Use integer prices
$(16,16,2,2,2,2,2,2,2,17,1)$ of total 64. The costs $w_i+3d_i$ are
$(64,58,65,65,65,65,65,65,68,65,124)$. Only roots 0 and 1 can possibly
meet both inequalities. At 0 the allowed interval
$[2d_0-b_0,e_0]=[18,18]$, but the sole successor gives $d_0^2/d_j=128/7$.
At 1 the interval is $[10,16]$, but every successor gives either $196/21$
or $196/22$, both below ten. Even a convex average of successor reciprocals
misses the interval at both roots. The maximum over all arcs of the smaller
of the two integer margins, after multiplying by $d_j$, is $-4$.

The only affordable fair pair for these prices is $\{1,9\}$, of cost
$(58+65)/2<64$. A single distribution pays every head for *all* prices.
Give each $\{0,k\}$, $2\le k\le8$, probability $1/14$, and give
$\{1,9\}$ probability $1/2$. Its maximum head load is exactly one.

Simply inserting child distributions into the harmonic identity also changes
its value. In $C_7(1,2)$ the child at $i$ must select $i+2$.
With prices $(1,1,1,1,1,2,2)$,
$\sum_i w_i e_i/d_i=10$ while $\sum_i w_i d_i/d_{i+2}=61/6$.
On the whole tight family at cutoff three there is a replacement proof for
every positive price. One has $b_i=d_{i+r}$ and $e_i=d_{i-r-1}$.
Consequently $\prod_i e_i d_{i+r}=\prod_i d_i^2$, so some step pays
the first arc inequality. Its second follows from
$(d_{i+r}-d_i)^2\ge0$.

## Exact controls and seeded searches

On the seven-vertex prime with outgoing masks $(22,36,40,112,34,64,1)$,
the ordinary minimax load is $321/326$ and the pair minimax load is one.
Ordinary root and price numerators are respectively
$(87,0,60,0,20,81,78)$ and $(81,20,60,0,0,87,78)$, both over 326.
For pairs, mix $\{0,5\},\{2,6\}$ equally. The matching lower bound comes
from pricing vertices 5 and 6 equally. Thus enforcing all the nonedge-graph
matching inequalities can consume all the ordinary slack.

The individual feasible distributions also distinguish the two polytopes at
larger cutoffs. On a 13-vertex prime at cutoff four there is an ordinary
certificate with mass $1/5$ at vertex 7 and zero on all its
nonneighbors together. On a 14-vertex prime at cutoff five the corresponding
masses at vertex 6 and its nonneighbors are $1/29$ and zero. Every fair-pair
mixture must put at least as much mass on a vertex's possible partners as on
that vertex. The exact matrices and root numerators are in
`check_hall_deficits`. Both graphs also admit pair certificates. The search
below measures the cost of imposing the restriction at the optimum.

Run `python checkpoints/direct_capstone/check_completed_pivots.py --stress`
from the repository root. The direct examples, graph hypotheses and rational
margins are checked with integer or rational arithmetic. The seeded searches
use floating-point LPs with comparison tolerance $10^{-7}$. The first table counts distinct labelled adjacency matrices.

| Cutoff | Prime completions in the mutation search | Pair optimum strictly higher | Pair optimum above one |
|---|---:|---:|---:|
| 3 | 1,707 | 683 | 0 |
| 4 | 685 | 0 | 0 |
| 5 | 563 | 0 | 0 |

Of 134 prime completions, five failed every fixed four-part pivot and 52
failed every $X,Z$-only pivot. Pooling out-neighborhood children across all
pivots succeeded on all 540 prime completions tested for that variant. In a
separate sample, 11 of 116 prime completions failed the equal four-block
return-path mixtures. Keeping both child laws succeeded on all 488 prime
completions in that sample before the targeted mutation found the exact
nine-vertex witness above. The named controls include
tight circulants, the Fano orientation, the completed eight-vertex prime,
and the seed-219 completions of CE13 through CE16. Those four CE completions
have proper modules.

The optional flag `--arc-search` reruns the continuous price search. There were
985 Nelder–Mead starts on 492 prime completions in the random search without a
negative margin below the threshold. Starting from a four-cycle with one
vertex replaced by $C_7(1,2)$ and testing prime extensions instead found an
integer witness on the seventh accepted prime, after 19 starts. The smaller
integer prices above certify the result directly.
