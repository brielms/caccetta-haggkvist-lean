# Both sides of the nonneighbors at a pivot

## Three blocks determined by two forward relations

Fix a pivot $i$ in a 3-free oriented graph. Put $A=N^+(i)$, $B=N^-(i)$ and $Z=V\setminus(\{i\}\cup A\cup B)$. No arc goes from $A$ to $B$. Write $D_A,D_Z,D_B$ for the three internal adjacency matrices and $F=A\to Z$, $G=Z\to B$ for the two forward incidence matrices. In this section products and unions are Boolean, and a bar complements the entire rectangular matrix.

**Completion theorem.** The largest permissible reverse blocks are
$$
(Z\to A)^\top=\overline{F\cup D_AF\cup FD_Z},\qquad
(B\to Z)^\top=\overline{G\cup D_ZG\cup GD_B},\qquad
(B\to A)^\top=\overline{FG}. \tag{1}
$$
They can all be filled simultaneously. On a maximal 3-free graph all three are already equalities.

Indeed the paths blocking $z\to a$ are $a\to z$, $a\to a'\to z$ and $a\to z'\to z$. A path through $i$ or $B$ is impossible. The paths blocking $b\to z$ likewise have an intermediate in $Z$ or $B$. The pivot forbids $a\to b$, and every path $a\to v\to b$ has $v\in Z$. A triangle meeting all three banks would use $F,G$ and $B\to A$. A triangle meeting two banks would contain a forward and a reverse arc across that same pair. These observations prove simultaneous sufficiency for arbitrary triangle-free internal matrices and arbitrary $F,G$. In particular the additional exclusion at a cyclic successor $a$ is
$$
N_Z^-(a)\cap N_Z^+[N_Z^+(a)]=\varnothing . \tag{R5}
$$

**Exact literal reduction.** Take $|A|=r$, $|B|\ge r$ and $1+|A|+|Z|+|B|\le3r$. Write $X_z=\{a:F_{az}=1\}$ and $P_b=\{z:G_{zb}=1\}$. Define
$$
K_z=N_A^-[X_z]\ \cup\!\!\bigcup_{u\to z,\ u\in Z}X_u,\qquad
\ell_z=\max(0,|K_z|-d_Z^+(z)).
$$
A counterexample exists if and only if some such three internal graphs and $F,G$ satisfy
$$
\begin{aligned}
d_A^+(a)+|F_a|&=r &&(a\in A),\\
|\{b:z\in P_b\}|&=\ell_z &&(z\in Z),\\
\left|\bigcup_{z\in P_b}X_z\right|
+\left|N_Z^-[P_b]\ \cup\!\!\bigcup_{c\to b,\ c\in B}P_c\right|
&\le 1+|Z|+d_B^+(b) &&(b\in B). \tag{2}
\end{aligned}
$$
For necessity, trim to outdegree $r$ and choose $i$ of indegree at least $r$. Fill (1). The row at $z$ now has $d_Z^+(z)+|G_z|+r-|K_z|$ successors. Delete entries of $G$ until $|G_z|=\ell_z$, refilling the reverse blocks. Deletion only relaxes the last inequality. The converse follows by filling (1) in a solution of (2). Vertices in $A$ and the pivot have exactly $r$ successors and all other rows have at least $r$. This argument keeps out-regular trimming and completion as distinct operations.

## A cut that prices common targets in the incoming bank

For $\varnothing\ne T\subseteq Z$ put
$$
f(T)=\left|\bigcup_{z\in T}X_z\right|+|N_Z^-[T]|,\qquad
k_T=\sum_{z\in T}\ell_z-(|T|-1)|B|.
$$
**Common-target cut.** In a least-order counterexample, whenever $k_T>0$,
$$
 f(T)+k_T-\left\lfloor (k_T-1)/3\right\rfloor\ \le\ n-r. \tag{3}
$$
At least $k_T$ vertices $b$ receive arcs from all of $T$, by counting the complements of the chosen targets in $B$. Write $U$ for these common targets. The last line of (2) gives $f(T)\le1+|Z|+d_B^+(b)$ for every $b\in U$. By CH on the proper induced graph $D[U]$ some such $b$ has $d_B^+(b)\le |B|-|U|+\lfloor(|U|-1)/3\rfloor$. The function $u-\lfloor(u-1)/3\rfloor$ is nondecreasing. Substitution gives (3). The same proof works if only induced subgraphs of the incoming bank are known to satisfy literal CH.

For arbitrary nonnegative prices $v_z$ there is also the necessary inequality
$$
\sum_z v_z\ell_z\ \le \sum_{b\in B}
\max_{T\subseteq Z:\ f(T)\le 1+|Z|+d_B^+(b)}\ \sum_{z\in T}v_z .
$$
It follows by pricing the actual $P_b$. Separation of the convex downsets gives sufficiency for the fractional assignment with independent columns and these per-column limits. The last line of (2) additionally charges the columns belonging to predecessors of $b$.

At a positive normalized equalizer $w+sAw=\mathbf1$ on a maximal support, use weighted masses in $f$ and put
$$
y_z=w(K_z)-w(N_Z^+(z))+(w_i-w_z)/s,\qquad
k_T=\sum_{z\in T}y_z-(|T|-1)w(B).
$$
In fact $y_z=w(Y_z)$ by the row equation at $z$. For $U=\bigcap_{z\in T}Y_z\ne\varnothing$, assume $U$ has a proper child law $a$ at coefficient three and $2<s\le3$. Then
$$
s f_w(T)+(s-1)w(U)\le s-1. \tag{4}
$$
Indeed for every $b\in U$, (1) and the equalizer at $b$ give $s f_w(T)\le s w(Z)+(s-1)w_i+w_b+s w(N_B^+(b))$. Price $b$ by $a$. Its mean internal cost on $U$ is at most $w(U)$ and its exterior $B$ cost at most $s(w(B)-w(U))$. Finally $s(w(B)+w(Z))+(s-1)w_i=s-1$ by the pivot equation and normalization. In particular (4) holds with $k_T$ in place of $w(U)$ when $k_T>0$.

## All common-target cuts can hold while total column capacity fails

Take $Z$ to be a lexicographic power of $C_4$ of depth at least two, with $|Z|=3d+1$ and internal indegree and outdegree $d\ge5$. Take $|A|=|B|=r=3d+2$ and $A=C_r(1,2)$. Give each $a$ all of $Z$ except one head, cycling the single omissions through $Z$. Thus each $z$ is missed at most twice, each row of $A$ has total degree $r$, and $K_z=A$: a missed vertex and both of its successors cannot all miss $z$. The cyclic child $A$ has distinguishable exterior rows. It satisfies (9), as do all its terminal subchildren by the circle degree bound.

Here $\ell_z=2d+2$, so $k_T=r-|T|d$. For $|T|=1,2$, use $|N_Z^-[T]|\le |T|(d+1)$ in (3). The respective upper bounds on the left are $2r+1-\lfloor(2d+1)/3\rfloor$ and $2r+2-\lfloor(d+1)/3\rfloor$, each at most $2r=n-r$. For three roots $k_T=2$ and $|N_Z^-[T]|\le |Z|-1$. To see the latter, three occupied outer $C_4$ fibers leave one empty fiber, whose predecessor has only one selected vertex to cover itself internally. No single vertex covers its fiber. Two opposite occupied fibers would each need two selected vertices, and adjacent occupied fibers leave consecutive empty ones. Thus three roots also pass (3). Larger $T$ have $k_T\le0$.

**Collective column cut.** Put $l_b=[f(P_b)-|Z|-1]_+$. For every $V'\subseteq B$ orientability alone requires
$$
\sum_{b\in V'}l_b\le {|B|\choose2}-{|B|-|V'|\choose2}. \tag{5}
$$
Each required outgoing arc consumes a distinct unordered pair incident with $V'$. Conversely these are exactly the integral Hall cuts for choosing an orientation that provides the lower degrees $l_b$, before imposing triangle-freeness and the predecessor terms of (2).

This cut excludes **every** assignment of $G$ in the example. If $|P_b|\ge2$ then $\bigcup_{z\in P_b}X_z=A$ and $l_b\ge |P_b|$. For a singleton column, $|X_z|\ge r-2$ and $|N_Z^-[z]|=d+1$ give $l_b\ge d-1\ge1$. Therefore (5) on all of $B$ would require $(r-1)(2d+2)=\sum_z\ell_z\le {r\choose2}$, whereas $2d+2>r/2$. This distinguishes pricing all overlaps together from checking even every nonempty common intersection in (3).

## An exact prime obstruction to R1–R4 at one high-indegree pivot

[The predecessor cuts](PredecessorCuts.md) retain the full incoming-column term in (2), including hereditary peeling, and apply the same calculation to a complete exterior.

For every integer $t\ge1$ the construction below has $n=326t+1$ vertices, constant outdegree $r=109t$, and a pivot with indegree $r$. At $t=1$ this is exactly $n=3r$. At uniform probability prices $w+sAw=\mathbf1$ with **$s=326/109<3$ and $\sum w=1$** for every $t$. Its limiting outdegree density is $109/326>1/3$. It satisfies the rectangle equality $A\setminus N^+(b)=\bigcup_{z\to b}X_z$, the exclusions R2–R4, and the terminal-child bound (9) in [ChildSlack](ChildSlack.md). The three banks and all their induced subgraphs satisfy literal CH(3). Every triangle in the whole graph has **one vertex in $A$ and two in $Z$**. Thus it is a countermodel to the specified local premises. The distinguished pivot has average indegree; the construction does not preclude a selection rule using maximum indegree.

Use seven fibers, indexed $0,\ldots,6$, with outgoing fiber lists
$$
(56,\ 0245,\ 46,\ 12,\ 06,\ 26,\ 3).
$$
Digits here denote individual indices. The skeleton is prime and its unique directed triangle is $2\to6\to3\to2$. Use sizes
$$
(18t+1,\ 78t,\ 20t,\ 82t,\ 25t,\ 20t,\ 83t)
$$
and internal clockwise steps $1,\ldots,k_j$ with
$$
(k_0,\ldots,k_6)=(6t,\ 26t-1,\ t,\ 11t,\ 8t-1,\ 6t,\ 27t).
$$
Use complete joins on the indicated arcs. Fix $i$ at position zero in fiber 0. For each $j=1,\ldots,6$, change one arc out of position zero in fiber $j$ to the internal step $k_j+1$. Its old head was in fiber $4,4,1,0,2,3$, respectively, at position zero except in fiber 0 where it was at its last position. This exchanges one neighbor in each changed row. Summing the original internal and external degrees gives $109t$ in every row. Both exterior degrees of the pivot are $103t$.

The outer $A$ fibers are 5 and 6, the outer $Z$ fibers are 2 and 3, and the outer $B$ fibers are 1 and 4. Each bank also contains the corresponding part of fiber 0. The skeleton has a two-step path in each missing direction. Between the $A,B$ banks, a needed intermediate outer fiber has at least $20t$ choices. The six edge changes remove no $B\to A$ arc. Within fiber 0 the tight circle supplies the two-step witnesses. The rectangle identity follows. Triangles cannot use exactly two fibers because each join has at most one orientation. Within any modified fiber of size $m$ one has $m\ge3k+2$, so even a walk using the exceptional step and two ordinary steps cannot wrap around in three steps. This leaves exactly $20t(82t\cdot83t-1)$ triangles through fibers 2, 6, and 3. This proves the three stated local lockouts.

Internally, every induced set $S$ in a modified fiber has minimum outdegree $d$ satisfying $d\,m\le k|S|+1$: sum the clockwise advances to the $d$-th subsequent member of $S$ over all its vertices. Only one advance can exceed $k$, by at most one. It follows that $3d<|S|$ for every nonempty $S$. In fiber 0 the ordinary bound is $dm\le k|S|$ with $m=3k+1$. Each bank has acyclic joins between its fiber parts, so taking a terminal part proves hereditary CH there. In particular every terminal component of every successor cut satisfies (9) by its exact internal-degree identity.

**Primeness and exterior distinction.** Each fiber is internally prime. A nontrivial proper module in a strong fiber would have an exterior outgoing head, placing it in that head's interval of at most $k+1$ predecessors. If $u,v$ are its first and last members in this interval, the exterior vertices $u-k$ and $v+k$ distinguish them in the ordinary circle. One added arc can erase at most one distinction. A module meeting two fibers must meet every fiber, by primeness of the seven-vertex skeleton: every untouched representative of a distinguishing third fiber distinguishes the first two representatives. All ordinary representatives of the other five fibers must therefore be in the module. For each of the first two fiber labels, the other five labels exhibit at least two different incidence relations to it, by the displayed lists. This forces all their vertices into the module. The ordinary representatives now force every remaining vertex. Finally each whole fiber has a partial exterior join. This proves primeness at every scale.

Every nontrivial cyclic terminal child in $A$ is inside fiber 5 or 6. If it is the whole fiber, its deleted exterior edge gives an outgoing distinguisher. Otherwise some edge leaves the child inside its strongly connected fiber. Its head cannot receive from the entire cyclic child, since the head's preceding interval induces an acyclic graph. Thus the outgoing distinction used in the prime-child argument holds on all these children.

**Repair, allowing the entire incoming bank to change.** Take an ordinary $z$ in fiber 2 and $u$ in fiber 3 away from the edited endpoints. All of fiber 5 reaches $z$, all of fiber 6 reaches $u$, and all of fiber 3 reaches $z$. Formula (1) forbids $z$ from reaching any member of the terminal child $C=$ fiber 6. Before (R5), the degree count required at least $|C|-d_Z^+(z)-|G_z|=57t$ such neighbors at each of the $20t$ vertices in fiber 2.

Even erasing $G$, both return blocks incident to $B$, and the internal orientation of $B$ cannot repair the configuration while keeping hereditary CH in $B$. The fixed $D_A,D_Z,F$ give $K_z=K_u=A$, hence $\ell_z=108t$ and $\ell_u=78t$. For $T=\{z,u\}$ we get $k_T=77t$ and $f(T)\ge103t+82t=185t$. The left side of (3) is at least $262t-\lfloor(77t-1)/3\rfloor$, strictly above $n-r=217t+1$. This is a single-pivot contradiction for the entire class of these proposed repairs.

The three identities in (1) attain their actual row counts on both equality models. Tight finite circles are maximal. Substitution of maximal 3-free fibers into a maximal 3-free skeleton preserves both triangle-freeness and maximality, by lifting a two-step witness inside a fiber or from the skeleton. Thus (1) gives zero row error on finite circles, on every power of $C_4$, and on their regular hybrids. In the circle limit the two-step witnesses occupy intervals of positive length away from the null endpoints. In the Cantor limit the first differing digit supplies the witness cylinder, and the same reasoning works at the first differing level of a hybrid. There is no uniform positive row error available at $s=3$.

## A Hall bound for partial parents with no common child vertex

[Simultaneous representatives for cyclic children](CyclicOverlap.md) proves a global allocation across these overlaps in the literal out-regular problem. The estimates below retain arbitrary positive root and head prices.

Let $w>0$ and $b(S)=w(N^+[S])-w(S)$. Within a nonempty cyclic terminal child choose a nonempty $C$ minimizing $b$, breaking ties by minimum size. Every terminal SCC of $C$ has exterior boundary contained in the boundary of $C$, so this choice is strongly connected. In an $r$-out-regular counterexample a child of a high-indegree pivot has boundary less than $r$, whereas a singleton has boundary $r$. The extremal subset in that case is cyclic. This minimizes the mass of exterior heads that the child must share, while retaining its actual parent.

Set $H=N^+[C]$, $\kappa=w(H)-w(C)$ and, for $|C|>1$, $\eta=\min_{\varnothing\ne S\subsetneq C}(b(S)-\kappa)>0$. For $h\in H$ let $F_h=C\cap N^-[h]$. If $\varnothing\ne M\subsetneq C$, then
$$
w\{h\in H:F_h\subseteq M\}
=w(H)-w(N^+[C\setminus M])\le w(M)-\eta. \tag{6}
$$
Consequently **any** head capacities $0\le v_h\le w_h$ on $H$ totalling $w(C)$ can be matched to the root masses $w_x$ on $C$ along $x\in F_h$. Removing capacity $\kappa$ leaves at least $w(S)+\eta$ on the neighbors of each proper nonempty $S$ and the exact total on $C$. These are the transport cuts. With unit weights any $|C|$ heads can be matched bijectively, and any $j<|C|$ heads have at least $j+1$ possible representatives.

Consider any set of partial parents $P$ in a 3-free graph. Define the two sets of parent labels
$$
I_h=\{p\in P:h\in N^-[p]\},\qquad M_x=\{p\in P:p\nrightarrow x\}.
$$
For every matching incidence $x\in F_h$, $I_h\subseteq M_x$ by the loop, digon and triangle exclusions. For **any** nonnegative inclusion-increasing function $\Phi$ of parent labels put $v(h)=\Phi(I_h)$ and $u(x)=\Phi(M_x)$. Then
$$
\sum_{h\in H}w_hv(h)\le
\sum_{x\in C}w_xu(x)+\kappa\min_Cu-\eta(\max_Cu-\min_Cu). \tag{7}
$$
For levels between $\min u$ and $\max u$, every head above the level has all its child representatives in the nonempty proper set of roots above that level. Apply (6). Below $\min u$ the extra head mass is at most $\kappa$; above $\max u$ it is zero. Integration proves (7).

This extends the shared-parent inequality (10) of [ChildSlack](ChildSlack.md) **on the same labelled partial parents**, including those with empty common intersection in $C$. Order $p_j$ by decreasing $e_{p_j}-d_{p_j}$, let $P_j$ be the first $j$ and take $\Phi(S)=\sum_{j:S\cap P_j\ne\varnothing}w_{p_j}$. The new term on the right of that inequality before taking a bound is exactly $s\sum_{h\in H}w_hv(h)$: inclusion-exclusion counts $N^-[P_j]\cap H$ once in each prefix. Formula (7) prices it from the first parent missing each child vertex. When all parents are complete both profiles vanish. In the Cantor model, every external parent of an intact fiber either reaches all of it or misses all of it, so $u$ is constant and the strict-cut term vanishes.

Crossing extremal subsets also descend in the same boundary. If two such subsets $C,D$ intersect and neither contains the other, then
$$
b(C\cup D)\le \min(b(C),b(D))-\min(\eta_C,\eta_D)
-w\big((N^+[C]\cap N^+[D])\setminus N^+[C\cap D]\big). \tag{8}
$$
Expand $b(C)+b(D)-b(C\cap D)-b(C\cup D)$ to get exactly the last mass with positive sign. The intersection is proper in both sets. In the literal integral problem the drop is at least one. An inclusion-minimal minimizer inside the union meets both differences, since no subset of either old atom has so small a boundary. Its labels remain in the union of the original successor sets; it need not be contained in either individual successor set.

There is still a protected exterior after such a merge. In the literal problem let $C\subseteq N^+(i)$, $D\subseteq N^+(j)$ intersect, and put $\delta_v=e_v-r$. Both closed predecessor sets avoid $\Gamma(C\cap D)$, and their common part avoids $\Gamma(C\cup D)$. Thus at $n\le3r$,
$$
|V\setminus\Gamma(C\cup D)|\ge |N^-[i]\cap N^-[j]|
\ge 3+\delta_i+\delta_j+(3r-n),
$$
since $\Gamma(C\cap D)$ contains the $r+1$ closed successors of any common vertex.

In particular choose a global minimizer $C$ of the cardinal exterior boundary over nonempty sets with $\Gamma(C)\ne V$, taking minimum order at a tie. The high-pivot child supplies an admissible set of boundary less than $r$, so $C$ is cyclic and has (6). If a local atom $D\subseteq N^+(j)$ crosses $C$, (8) forces $\Gamma(C\cup D)=V$. Since $N^-[j]$ avoids $\Gamma(D)$, all $e_j+1$ of its vertices lie in $\Gamma(C)$. Each one's child representatives miss $N^+(j)\cap C$, by triangle-freeness. This intersection is nonempty and proper. Formula (6) gives $e_j+1\le |C|-|N^+(j)\cap C|-\eta$. Hence a global atom of order at most $r+2$ cannot cross any local atom of a high pivot. If the global atom itself is contained in a high pivot's successors, the protected exterior already rules out such a crossing regardless of its order.

There is a complementary way to price the same partial overlaps using the SCC quadratic bound supplied in the director's addendum. For a child law $a$ write $c_h=a(N^-(h)\cap C)$ at $h\in H\setminus C$. The exterior amount discarded by retaining $c_h(1-c_h)$ is exactly $(1-c_h)^2$. At any exterior head $h$,
$$
(1-c_h)^2\ \ge\
a\!\left(\bigcup_{p\in I_h}(N^+(p)\cap C)\right)^2. \tag{9}
$$
Every root in this union misses $h$ by the same triangle exclusion. Thus in the partial-parent version of (10) a prefix whose parents each see at least $\theta$ of the child law can charge $\theta^2$ of its external overlap to the quadratic remainder. Allocate the remainder to the prefixes in proportion to their coefficients $w_{p_j}/w(P)$, since the child term in (10) carries total coefficient $w(P)$. This pays the contributions without reusing the residual. The unresolved case includes partially overlapping parents with small mass under the chosen child law; (7) and (9) charge different measured features of these overlaps.

## A quadratic credit from the return row of each exterior head

Work at $\sum w=1$, $w+sAw=\mathbf1$, $2<s<3$. Let $C\subseteq A$ be cyclic and strongly connected, with a proper-child law at coefficient three. Write $U=N^+(C)\setminus C$, $O_C(z)=N^+(z)\cap C$ and $Y_z=N^+(z)\cap B$. Put
$$
\varepsilon=2(3-s)/9,\qquad \theta=\frac{\varepsilon}{2(s-1+\varepsilon)}.
$$
There is one law $a$ on $C$ for which all the following credits hold simultaneously. Write $c_h=a(N^-(h)\cap C)$, and for $u\in U\cap Z$ put $J_u=\bigcup_{z\in N_Z^+[u]}O_C(z)$. Then
$$
g_1(C)\ \ge\ \frac{\varepsilon}{2}w(C)
+ s\sum_{h\in U}w_hc_h(1-c_h)
+\frac{s\theta^2}{w(C)^2}\sum_{u\in U\cap Z} w_u w(J_u)^2. \tag{10}
$$
Start with a coefficient-three child law and mix into it proportion $\theta$ of the entire normalized restriction $w|_C/w(C)$. The original law has every atom at most $1/3$, by its head constraint at a successor in $C$. Its loads at $s$ are at most $1-\varepsilon$. Every probability has loads at most $s$, so the mixed law has loads at most $1-\varepsilon/2$. Averaging the exact equalizer over this law gives
$$
g_1(C)=w(C)-\sum_{x\in C}a_x\,[w_x+s\,w(N^+(x)\cap C)]
+s\sum_{h\in U} w_h(1-c_h).
$$
For $x\in O_C(z)$ and $z=u$ or $u\to z$, the arc $x\to u$ would close a digon or triangle. Hence $1-c_u\ge a(J_u)\ge\theta w(J_u)/w(C)$. Split $1-c_u$ as $c_u(1-c_u)+(1-c_u)^2$ to obtain (10). At a head shared with (9), the union of its two sets of missed roots may be used inside the square. Each head still pays only once.

All quantities except the already retained quadratic can also be bounded from the pivot banks. In particular
$$
w(O_C(z))\ge\left[w(C)+(w_i-w_z)/s-w(N_Z^+(z))-w(Y_z)\right]_+ .
$$
This is the row equation at $z$ after allowing it every successor in $A\setminus C$. Every additional credit displayed in (10) vanishes at $s=3$. No excess total mass is used.

## Orbit children in the nonneighbor bank

The director's $\alpha\le2$ argument yields a concrete choice of $T$ in (4). Its precise pair version is for **sinkless** graphs. Briefly, if $\alpha\le2$ the nonneighbors of any vertex $u$ induce a transitive tournament. Whenever $a\to v$ and $N^+(a)\cap N^+(v)=\varnothing$, all successors of $v$ lie in this tournament for $u=a$. In a sinkless graph $v$ therefore has a universal sink among its successors. Sending any vertex with this property to its universal sink preserves the property.

To start the iteration, choose $u$ of minimum positive outdegree and a terminal component $S$ of its successor graph. Every $x\in S$ has a successor among the nonneighbors of $u$, since otherwise its degree would be at most $|S|-1$. Take the last vertex $z$ of the transitive tournament on these exterior successors, and $a\in S$ with $a\to z$. Each internal successor of $a$ points to $z$ or to an exterior vertex pointing to $z$. Every exterior successor of $a$ equals $z$ or points to $z$. Thus $N^+(a)\cap N^+(z)=\varnothing$, as required. Iterating produces the universal-sink orbit of [CompletedPivots](CompletedPivots.md). Its uniform law satisfies the coefficient-$q$ head bounds. It is a mixture of fair nonedge pairs by pairing each orbit vertex with the vertex two steps later. A sink gives the ordinary root certificate on its own. For the fair-pair qualification take two nonadjacent sources pointing to a single sink. Their sole nonedge pair puts load $q$ at the sink.

For $\alpha(D)\le3$, each $D[Z]$ has independence number at most two. If $D[Z]$ has a sink $z$, its row gives $y_z=w(K_z)+(w_i-w_z)/s$. Otherwise choose $q$ consecutive vertices $T=(z_0,\ldots,z_{q-1})$ on its universal-sink orbit in a $q$-free graph. Their internal successor sets are disjoint and avoid $z_0$. A common successor of $z_a,z_b$, $a<b$, equals $z_{a+1}$ or points to it, closing a walk of length at most $q$. Returning to $z_0$ is excluded by the same length bound. At $q=3$ the exact bank rows consequently imply
$$
k_T\ge\sum_{z\in T}w(K_z)-w(Z)+w_{z_0}+
\frac{3w_i-w(T)}s-2w(B). \tag{11}
$$
A positive right side can be inserted directly into (4). The remaining difficulty is a collective lower bound for the required targets when such a single intersection is small. Example (5) shows why several target columns can be essential.

Run the companion checker for the two finite obstruction sizes, primeness, the common-target and collective cuts, the partial-parent Hall bound, and both equality controls.
