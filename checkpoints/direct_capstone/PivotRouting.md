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

## A common law for the two endpoint transitions

The forward and reverse kernels from (4) can be joined exactly. Draw an
ordered distinct pair $(u,i)$ with probability proportional to $p_u w_i$.
Hold $u$ fixed and use $K_u$ to move $i$ to $h$. The resulting pair
$(u,h)$ has the original product law conditioned further on $u\nrightarrow h$.
Indeed its unnormalized mass is $s p_u w_h/(s-1)$ at each such pair.
Starting with $(j,h)$ from the original law and applying the reverse-graph
kernel at $h$ to $j$ gives **the same intermediate law**. Use the conditional
reverse of this second transition to move $u$ to $j$. The final pair
$(j,h)$ has exactly the starting distribution. Each endpoint stays or
moves along an arc of the original graph. In particular this constructs
one stationary chain on ordered distinct pairs. Its forward-arc frequency
is $1/s$, since $s\sum_{u\to i}p_u w_i=1-\sum_u p_u w_u$.

## The remaining Hall cuts on marked squares at three

There is a finite matching problem at the positive critical price that
would suffice to complete the proof. Use $w$ on **both** endpoints.
Give each arc $i\to j$ supply $w_i w_j$ and each unordered nonedge
$\{u,h\}$ capacity $2w_u w_h$. Allow an arc to use either diagonal
of any directed square containing it. On a maximal 3-free support a
two-step path with nonadjacent endpoints always extends to such a square.

Write $U=\sum_i w_i^2$ and $E=\sum_{i\to j}w_iw_j$. By the equalizer
equation $sE=1-U$. The total capacity of the nonedges is
$1-U-2E=(s-2)E$. Thus a feasible matching forces $s\ge3$. Proving it
at the critical price on a smallest obstruction would contradict $s<3$.
In particular $s>2$ at such an obstruction, since strong triangle-free
supports have a nonedge of positive capacity.

**Cut theorem.** Fix any family $L$ of arcs. Put
$K_i=\{j:(i,j)\in L\}$, let $R_i=R(K_i)$ and $D_i=D(K_i)$ at pivot $i$
for the nonempty $K_i$, and let $\Gamma(L)$ be its allowed diagonals.
Use the sums

$$
M_L=\sum_i w_i w(K_i),\quad B_L=\sum_{i:K_i\ne\varnothing} w_i w(R_i),
\quad C_L=2\sum_{\{u,h\}\in\Gamma(L)}w_u w_h .
$$

Every Hall cut with $C_L<M_L$ must satisfy

$$
\sum_{i:K_i\ne\varnothing}\bigl(w_i^2+s w_i w(D_i)\bigr)
           +s(C_L-B_L)<M_L. \tag{5}
$$

Indeed (1) also holds at the real coefficient $s$, since all proper
children pay at $q>s$. Multiply it by $w_i$ and sum.
This gives $s B_L\ge(s-1)M_L+\sum_i(w_i^2+s w_iw(D_i))$, with the
sum restricted to active tails. Each term counted in $B_L$ uses an
allowed diagonal, and each diagonal has just two ends, so $C_L\ge B_L$.
Substitution proves (5).

In particular, if no diagonal in the forward routing is reached from
**both** ends, $C_L\ge2B_L$ and the cut is paid since $s>2$. This
discharges every cut whose tails form a clique, including all one-pivot
cuts. A remaining deficient cut must use an actual square from *each*
end of some diagonal and must exhaust the explicit credits in (5).
The open inequality is $C_L\ge M_L$ on these overlapping families.

Keeping only the ordered diagonal reached from the tail would fail even
at a positive flat price. On the seven-vertex support with masks
$(18,4,88,17,32,66,9)$, the integer prices $(85,70,109,40,34,121,22)$
give $w+3Aw=397\mathbf1$. At pivot 4 the successor mass is 121 and
the entire second neighborhood weighs only 92. Allowing both ends and
both diagonals routes every arc at these same prices by integral flow.
The exact checker also tests the eight-vertex prime. On the tight
circulant $C_{3r+1}(1,\ldots,r)$ with uniform prices the arc
$i\to i+k$ can take the ordered diagonal $(i,i+k+r)$. This is a
bijection onto the ordered nonedges, so every unordered capacity is met
exactly at every degree.

## All squares through one diagonal admit an exact scalar test

Fix a nonedge $\{u,h\}$ and write $X=N^+(u)\cap N^-(h)$,
$Y=N^+(h)\cap N^-(u)$. Both sides are nonempty. Every $x\in X$ and
$y\in Y$ gives a square $u\to x\to h\to y\to u$, so all of $X\times Y$
consists of nonedges. Set $a=w_u$, $b=w_h$, $x=w(X)$ and $y=w(Y)$.

**Theorem.** All arcs of these squares can be paid using just their
central diagonal and the diagonals in $X\times Y$ **if and only if**

$$
2(ab+xy)\ \ge\ (a+b)(x+y). \tag{6}
$$

Necessity is total capacity. For sufficiency, take any nonempty subset
of the arcs, and mark a vertex of $X$ or $Y$ if either of its two arcs
is selected. Write $r,z$ for the marked masses in $X,Y$. The selected
arcs cost at most $(a+b)(r+z)$. Their available diagonals have capacity
exactly $2(ab+ry+xz-rz)$ within this family. The difference is bilinear
on $[0,x]\times[0,y]$, so its minimum is at a corner. The empty corner
gives $2ab$. At either corner with only one side marked the capacity is
the full $2(ab+xy)$ and the demand is at most the full demand. At the
last corner the difference is (6). This pays every Hall cut.

At unit weights the surplus in (6) is $2(|X|-1)(|Y|-1)$, so even
arbitrarily many overlapping squares through the **same** diagonal are
covered. At nonuniform weights the same test reads
$(x-(a+b)/2)(y-(a+b)/2)\ge (a-b)^2/4$.
On the eight-vertex flat-price control the diagonal $\{0,6\}$ has
$X=\{5\},Y=\{1\}$. Its square carries demand 12,504,190 against local
capacity 9,120,154. The global integer flow pays these arcs using
diagonals from other squares. A proof that combines the local tests
must permit this transfer.

An exact search at coefficient three also checked 677 distinct labelled
prime maximal completions with connected nonbipartite nonedge graph.
Of these, 228 had a strictly positive solution of $(I+3A)w=\mathbf1$.
Every one of the 228 admitted the global square matching. The search
solves for the prices over the rationals and clears denominators before
computing the integer maximum flow. These are finite controls at three.
The critical coefficient in a hypothetical counterexample is below three.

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

The enlarged child pool paid every parent head in the reported searches.
The proof still needs a common capacity bound across pivots. For the
square matching above that obligation is precisely $C_L\ge M_L$ for the
families left by (5). Establishing it rules out the critical coefficient
$s<3$ regardless of the degree or order.

Run `python checkpoints/direct_capstone/check_pivot_routing.py` for the
exact witnesses and path controls, and append `--stress` to repeat the
two mutation runs at LP comparison tolerance $10^{-7}$.
The separate flag `--square-stress` repeats the exact square-matching
search using SymPy and NetworkX.

[Two equalizers at a square diagonal](DiagonalCuts.md) gives the exact
ordered obstruction, a capacity using both equalizers whose total controls
the cutoff without a sign assumption, and the all-cutoff circulant matching.
