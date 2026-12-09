# Routing successor mass through exact second neighbors

Let $D$ be $q$-free with $q\ge3$ and $w\ge0$. Write $W=w(V)$,
$d_i=w(N^+(i))$, $c_i=w_i+q d_i$, and $t=\min_i c_i$.
A child certificate on a nonempty induced set $K$
is a probability law $a$ satisfying $a+qA_K^\top a\le\mathbf1$.
Every proper child has such a law in an order-minimal ordinary CH
obstruction. Local arguments only require the children explicitly used.

## A branching pivot has a reserve at every successor

**Theorem.** Fix a pivot $u$ with nonempty successor set $X$ and
$c_u\le c_j$ for every $j\in X$. For each nonempty $K\subseteq X$ put

$$
R(K)=N^+(K)\setminus (X\cup\{u\}),\qquad
D(K)=X\setminus(K\cup N^+(K)).
$$

If each such $K$ has a child certificate, then

$$
q w(R(K))\ \ge\ (q-1)w(K)+w_u+q w(D(K)).
\tag{1}
$$

In particular, let each successor $j$ supply $(q-1)w_j$. Distribute an
additional mass $w_u$ arbitrarily over those successors, and give each
exact second neighbor $h$ capacity $q w_h$.
All the supply can be routed along actual arcs $j\to h$.
The transport is integral for integral supplies and capacities.

**Proof.** Price a child certificate with $w|_K$. Its mean full cost
is at most $w(K)+q w(N^+(K)\setminus K)$. Each of its roots costs at
least $c_u$. No successor points back to $u$. The external heads
inside $X$ have mass $d_u-w(K)-w(D(K))$, and all remaining external
heads lie in $R(K)$. Substitute $c_u=w_u+q d_u$ and cancel.
For each nonempty source set $K$, its extra supply is at most $w_u$.
Inequality (1) gives exactly the capacitated Hall cut needed for that
set. Max-flow/min-cut supplies one simultaneous routing for all sources.

There is a separate reserve $w_u$ in each connected component of
the bipartite graph from successors to their exact second neighbors.
Apply (1) within each component and add the routings on their disjoint
head sets. At a positive equalizer $c_i=t$ the theorem applies at
every pivot in both orientations, using the respective equalizers.

## An exact kernel with both marginals at the first critical coefficient

**Theorem.** Suppose a smallest ordinary counterexample exists at cutoff
$q$. On its strong support there is a coefficient $1<s<q$ and a positive
probability price $w$ with $w+sAw=\mathbf1$. For **every** pivot $u$
there is a stochastic kernel $K_u$ from $V\setminus\{u\}$ to
$T_u=V\setminus N^+[u]$. Its positive entries are exactly the incidences
$h\in N^+[i]\cap T_u$. For any function $f$ on the heads,

$$
(s-1)\sum_{i\ne u}w_i\sum_h K_u(i,h)f(h)
   =s\sum_{h\in T_u}w_h f(h).
\tag{4}
$$

In particular $f(h)=1/d_h$ gives an exact harmonic identity. Every
successor of $u$ moves along an arc into the exact second neighborhood
of $u$. At the other sources the kernel may also remain at its
current vertex. The bipartite graph of these allowed incidences must be
connected at **every** pivot. The same statements hold in reverse with
the positive equal-head law.

**Proof.** The ordinary game value of $I+sA$ is continuous and
nondecreasing in $s$. It is below one at $s=1$ because uniform roots
give load $(1+d^-(h))/n<1$ on a strong oriented graph. At $q$ it exceeds
one. Take the first coefficient with value one. Every optimal price at
this coefficient has full support. Indeed, if its support were a proper
set $C$ of size at least two, price a child law $a$ valid at $q$ on $C$.
Its local loads at $s$ are at most one and at least one is strictly below
one. Equality everywhere would force $A_C^\top a=0$ and $a_k=1$ for
every $k\in C$. Positive prices on $C$ make the average strictly less
than one, contradicting the optimal price. A singleton optimal price
would force every other vertex to point to it, contradicting strong
connectivity. For an optimal root law $p$, positivity of $w$ and
complementary slackness give $p+sA^\top p=\mathbf1$. Thus $p$ is a
price attaining one at every reverse row. The proper reverse children
at $q$ give the same support argument for $p$. Now $p>0$ forces
$w+sAw=\mathbf1$ at every root.

For every proper $C$ of size at least two, the same strict child
estimate with $w|_C$ gives

$$
s\,w(N^+[C])>1+(s-1)w(C).
$$

For a singleton it is equality by the equalizer equation. Subtract the
singleton equality at $u$ from the inequality at $C=\{u\}\cup B$.
Every nonempty proper subset $B$ of the source side satisfies

$$
s\, w(N^+[B]\cap T_u)>(s-1)w(B).
$$

For the full source side the two totals are equal, since
$s\,w(T_u)=(s-1)(1-w_u)$. These are the transportation cut conditions.
All nontrivial cuts have strict slack. Reserve a common sufficiently
small positive amount on every allowed incidence, then apply max-flow
to the remaining margins. Dividing each row by $(s-1)w_i$ gives (4).
Two distinct components would each require strictly more head capacity
than source mass, contrary to the equality of the totals.

## A finite path can discharge the obstruction

**Theorem.** Take any directed path $v_0,\ldots,v_\ell$ with
$\ell=q-2$ in a $q$-free digraph. Suppose its last successor set
$S=N^+(v_\ell)$ is nonempty and has a child certificate. For each
step let

$$
P_i=N^+(v_i)\cap N^-[v_{i+1}],\qquad
L_i=w(N^+(v_i)\setminus P_i).
$$

The following bound holds at arbitrary nonnegative prices, with no
equalizer or maximality assumption.

$$
q^2(W-t)\ \ge\ q(q-1)w_{v_0}
  -q\sum_{i=1}^{q-3}w_{v_i}-(q-1)w_{v_\ell}-t
  -q^2\sum_{i<\ell} L_i .
\tag{2}
$$

Indeed the sets $P_i$, the singleton $v_0$, and $S$ are disjoint.
A later arc into an earlier $h\in P_i$ closes a short walk through
$v_{i+1}$, since $h=v_{i+1}$ or $h\to v_{i+1}$.
This also shows that no vertex of $S$ points into any $P_i$.
An arc from $S$ into $v_0$ closes a walk of length $\ell+2=q$.
Thus $F=\{v_0\}\cup\bigcup_{i<\ell}P_i$ receives no charge from the
terminal child. Its internal charge is at most $w(S)$, and its external
charge at most $q(W-w(F)-w(S))$. Every root costs at least $t$, giving

$$
W\ \ge\ w_{v_0}+\sum_{i<\ell}(d_{v_i}-L_i)
       +t/q+(1-1/q)d_{v_\ell}.
$$

Use $q d_j\ge t-w_j$ at each labelled root to obtain (2).
In particular, a path beginning at a heaviest atom of mass at least
$t/(q+1)$ discharges $t\le W$ whenever every step takes a universal
sink in the current successor set. More generally the right side of
(2) specifies exactly how much missed successor mass this bound can pay.

At three a single arc $i\to j$ gives

$$
9(W-t)\ \ge\ 6w_i-2w_j-t-9w(N^+(i)\setminus N^-[j]).
\tag{3}
$$

Consequently, in any smallest obstruction with positive equalizer
$w+3Aw=t\mathbf1$, **every** successor $j$ of a heavy vertex $i$
with $w_i>t/4$ must miss more than $20(w_i-t/4)/27$ of the successor
mass in (3). This follows from $w_j\le d_i=(t-w_i)/3$ and $W<t$.
It also restricts the actual sink of any deficient fair-pair clique.
Apply (3) to that sink in the reversed digraph with its equal-head law.
The sink then has a positive missed-mass requirement at every predecessor.
[Clique Hall cuts and the heavy sink](SeparatorTransport.md)

## One extra second-neighborhood child repairs the nine-vertex prime

Use the nine-vertex support with outgoing bitmasks
$(26,28,264,48,96,192,132,263,25)$, numbered from zero.
Even pooling *all* certificates from *every* outgoing child has optimum
$6553/6510>1$. For a lower bound, price the heads by
$(0,0,925,940,832,1039,868,970,936)/6510$.
In these numerator units the full row costs are
$(5316,8091,6553,6553,6553,6553,6553,6553,6252)$.
Seven outgoing children have a universal sink of cost 6553. The path on
$2,3,4$ consists entirely of such priced rows. The remaining child is
a directed square on $0,1,2,8$. Summing its four head constraints
forces equality in each, and hence the uniform law. Its cost is 6553.
The checker contains the matching primal certificate.

Add just the exact second-neighborhood child of vertex 1, on $5,6,8$.
Its sink 8 supplies the missing point mass. In units of $1/28$, put
the vector $(2,1,4)$ on the outgoing child $2,3,4$. Put another
2 at vertex 2, 3 at vertex 3, and 4 each at vertices 5, 6 and 7, using
outgoing children where each of those vertices is a sink. Put the final
4 at vertex 8 from the added child. The resulting law is uniform on
$2,\ldots,8$ and pays all nine heads. The induced graph there is
$C_7(1,2)$ in the cyclic order $2,8,3,4,5,6,7$.

The two earlier seed runs were repeated with the enlarged pools.
Counts are of distinct labelled strong prime maximal 3-free digraphs
with connected nonbipartite nonedge graph within each run. Each restricted
optimum optimizes over the whole price simplex. A feasible outgoing pool
also certifies each larger pool.

| Seed | Graphs | Pair optimum above ordinary | Pair above 1 | Outgoing pool above 1 | Outgoing + second above 1 | Outgoing + incoming above 1 |
|---|---:|---:|---:|---:|---:|---:|
| 92663 | 1,882 | 809 | 0 | 14 | 0 | 0 |
| 95359 | 2,646 | 1,205 | 0 | 11 | 0 | 0 |

In every outgoing-pool failure in either run, adding just **one**
suitably chosen second-neighborhood child already achieved load at most
one. The search tried the individual added children separately.

## The eleven-vertex harmonic obstruction can share its two charges

For an arc $i\to j$ define $P=e_i-d_i^2/d_j$ and
$Q=b_i-2d_i+d_i^2/d_j$. Use the integer prices and graph of the
eleven-vertex witness. At tail 0 the sole successor gives
$(P,Q)=(-2/7,2/7)$. At tail 1 the uniform child law on its seven
successors gives $(74/11,-8/11)$. This is a valid child law since
that induced graph is two-in- and two-out-regular. Mixing these choices
in the ratio $4:1$ gives **both** margins positive,
$(86/77,32/385)$. Same-tail randomization fails on these very prices.
[Original exact arc obstruction](CompletedPivots.md)

The Hall routing in (1) and the load bound in (2) are proved at arbitrary
order. To close the parent at three, a mixture of outgoing and
second-neighborhood children must give at most one unit
of load at **every head**. The local transports in (1) each have
capacity $3w_h$ at a second neighbor and depend on their pivot.
Combining them under a single head budget requires another argument.
The data above establishes feasibility on the tested matrices.

Run `python checkpoints/direct_capstone/check_pivot_routing.py` for the
exact witnesses and path controls, and append `--stress` to repeat the
two mutation runs at LP comparison tolerance $10^{-7}$.
