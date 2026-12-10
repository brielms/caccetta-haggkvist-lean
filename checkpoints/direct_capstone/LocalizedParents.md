# Localizing the cyclic family at a common predecessor

Write $I_v=N^-[v]$, $\Gamma(S)=N^+[S]$, $b(S)=|\Gamma(S)\setminus S|$ and $h(S)=r-b(S)$. All child-induction statements below assume CH on proper induced subgraphs of the least-order counterexample. The cutoff is three unless specified.

## Completion makes the entire exterior a complete join

**The neighborhood matroid survives completion.** Outdegree at least $r$ suffices for the matroid in [CyclicOverlap](CyclicOverlap.md). Use $f(S)=|\Gamma(S)|-r$ for $|S|\ge2$, $f(\{v\})=1$, $f(\varnothing)=0$. Decreasing singleton values to one preserves intersecting submodularity: a singleton on the left is contained in the other intersecting set, and otherwise the only changed term can be on the right. Monotonicity follows from the minimum outdegree. The tight-set proof of the rank formula applies verbatim. In particular
$$
\nu(S)=\max_{\mathcal T}\sum_{T\in\mathcal T} h(T), \tag{1}
$$
where $\mathcal T$ ranges over disjoint nonempty subsets of $S$, with unused vertices allowed. For every nonempty proper $S$, $q\nu(S)\le |S|-1$ by applying proper-child CH to each profitable part. For $n\le qr$, $\nu(V)=r$. At $n=qr$ the simultaneous partition and linkages still follow. A root of degree $d_x>r$ in (8) of CyclicOverlap contributes its actual $d_x+1$ closed heads.

Start with a least-order counterexample, trim to $r$ arcs per row and greedily complete this graph on the same vertices. In the completed graph $D$ retain the original parameter $r$. For every parent $i$ take the **full** child $S_i=N^+(i)$. Maximality gives every nonneighbor a two-step return, so
$$
\Gamma(S_i)=V\setminus I_i,\qquad h(S_i)=r+d_i^++e_i+1-n.
$$
In particular every originally high vertex $e_i^{\rm old}\ge r$ still funds its original quota $e_i^{\rm old}-r+1$ when $n\le3r$. Both degrees can only increase during completion. There is no need to transfer a rank or an independent set from the trimmed graph.

For **every** nonempty parent family $P$, put $U=\bigcup_{i\in P} S_i$, $H_U=\Gamma(U)$, $T=H_U\setminus U$. Then
$$
W=V\setminus H_U=\bigcap_{i\in P}I_i,\qquad W\setminus P\ \longrightarrow\ P\quad\text{completely}. \tag{2}
$$
There is at most one vertex of $W\cap P$, and it points to all the other parents. Thus every exterior vertex outside $P$ is a strict common predecessor, including the entire component in $D[W]$ containing a strict anchor unless that component meets the exceptional parent. The latter cannot happen: all other members of $W$ point to the exceptional parent. No arcs go from $U$ to $W$ or from $P$ to $T$. In particular $\partial^-W\subseteq T$ and $\partial^+U=T$. The parents outside $U$ are the sources of $D[P]$ and form an independent set.

**Localization with an indegree correction.** In the trimmed graph put $a_v=(e_v-r)_+$, $l_v=(r-e_v)_+$, $k_v=(e_v-r+1)_+$, $K=\sum k_v$ and $D_v=\sum_{v\to i} k_i$. Write $L$ for the low vertices. Since $K=n+\sum_{v\in L}(l_v-1)$ and $\sum a_v=\sum l_v$, double counting gives
$$
\sum_v(D_v-2l_v-r)=r(K-n)+\sum_v a_v(a_v-1)\ge0 . \tag{3}
$$
Choose $v$ with $D_v\ge r+2l_v$. In the completion all of its originally selected parents remain successors. Their children avoid $I_v$, and $v$ belongs to $W$. Their joint nullity is at most $\lfloor(n-e_v-2)/3\rfloor$, using even the old indegree. For $n=3r$ the full family overload is at least $\lceil(r+5l_v+2)/3\rceil$ when $v$ is low, and at least $\lceil(e_v+2)/3\rceil$ when it is high. Passing to a minimal failing subfamily preserves the anchor and (2). For a high anchor, the same family is localized at every high vertex of $W\setminus P$. In general, if no strict high anchor exists for any failure, $W\cap\{e^{\rm old}\ge r\}$ has at most one member for any overloaded family of original high parents. Such a member must be a parent, and its quota must be at least the full overload: deleting its own label lets it anchor the other parents. Here a strict anchor is allowed to use the arcs and ranks of the completion.

**Head budget on the complete join.** For a minimal failing family with quotas $k_j$, set $K_P=\sum k_j$, $d=\nu(U)>0$, $\Delta=K_P-d$ and take any dual basis $R$ of the restriction to $U$. Price $H_U$ in the head inequality of CyclicOverlap. It gives
$$
\sum_j k_j |I_{i_j}\cap H_U|+\sum_{x\in R}(d_x^+-r)
\ \le\ d\,[\,|U|-h(U)-1\,]. \tag{4}
$$
Now (2) gives $|I_{i_j}\cap H_U|=e_{i_j}+1-|W|$ for **every** parent. In particular (4) is an explicit lower bound on $|W|$ with no unpriced nonedges. The coefficient on the right is the nullity $d$. Substituting $h(U)$ for $d$ requires a rank-connected union or a separate equality proof. Keeping the full children ensures the complete join but need not give that equality.

For comparison, retain the actual terminal children in the trimmed graph at $n=3r$. For a parent $i$ let $a_i=h(S_i)-(e_i-r+1)+t_i$, where $t_i=|N^+(S_i)\cap(N^+(i)\setminus S_i)|$. Exactly $a_i$ nonneighbors of $i$ lie outside $\Gamma(S_i)$. For $v\to P$, $Q=I_v\cap W$ therefore misses at most $a_i$ arcs into each $i$. Indeed $i$ cannot point to any member of $Q$, and no such member equals $i$. All $a_i=0$ parents receive from all of $Q$. Since $U$ avoids $I_v$, $|Q|\ge e_v+1-r+h(U)$. More globally let $C$ be the strict common predecessors of $P$. They all lie in $W$. Every exterior predecessor of $C$ outside $T$ that is not already in $C$ misses some parent and receives from none of them, by triangle-freeness. Consequently $|\partial^-C|\le |T|+\sum_i a_i$. With full children after completion (2) removes those defects altogether, including for parents with large original slack.

**Both sides of the separator.** Put $s_0=|P\setminus(U\cup W)|$. Each of these $s_0$ parents lies in $T$ and sends all its arcs to $U$, so $|\partial^-W|\le r-h(U)-s_0$. If the indegrees of $W$ in decreasing order are $e_{(1)},\ldots,e_{(w)}$, proper-child CH in reverse on its highest $j$ vertices gives
$$
 e_{(j)}-r+h(U)+s_0+j-\lfloor(j-1)/3\rfloor\ \le\ |W|. \tag{5}
$$
In particular this prices every quantile, including a single anchor and the entire high part of $W$. More generally, take nonempty $Q\subseteq W$, $J\subseteq P$ and $g(j)=j-\lfloor(j-1)/3\rfloor$. The two sets $\Gamma(J)$ and $N^-[Q]$ meet only at a possible common vertex of $J,Q$, by the exclusions for closed walks of lengths at most three. Apply proper-child CH on $J$ and in reverse on $Q$. The shared-parent cut (11) yields its two-sided degree form
$$
\min_{i\in J}d_i^+ +g(|J|)+\min_{y\in Q} e_y +g(|Q|)
\ \le\ n+|J\cap Q|. \tag{6}
$$
These bounds keep $P$ and $W$ from the same localization. In particular (5), $|U|+|W|=n-r+h(U)$, and $3\nu(U)\le |U|-1$ imply $3\nu(U)+1+s_0+e_{(j)}-r+g(j)\le n-r$.

## An exact equality control for the rank correction

Use $C_4[C_{3t+1}(1,\ldots,t)]$ with $t\ge1$, $m=3t+1$, $r=m+t$, $n=3r+1$. Let $v$ belong to fiber 0 and choose $t+1$ consecutive parents in fiber 1, each with quota one. Their full neighborhoods all contain fiber 2, of deficiency $t$, so each quota is funded. Their union is fiber 2 together with an interval of $2t$ vertices in fiber 1. Its nullity is exactly $t$: a subset meeting the interval alone has at least $t$ additional neighbors within its fiber and reaches all of fiber 2. A mixed subset reaches fibers 2 and 3 in full and has at least $t$ additional interval-fiber neighbors, so its deficiency is nonpositive. The maximum total deficiency of disjoint subsets inside fiber 2 is $t$ by the circle boundary formula. Every proper parent subfamily passes as it still contains fiber 2. The entire family fails by one.

Here $h(U)=0$ because its exterior consists of fiber 3 and $t$ more positions in fiber 1. Its common exterior $W$ is fiber 0 together with the first parent. Thus the full join, a high anchor, the proper-child bounds, and a minimal rank failure coexist on genuine maximal 3-free graphs one vertex above the conjectured boundary. The original displayed quota formula at $n=3r+1$ supplies zero on a full row by its boundary alone. In this example the explicitly exhibited internal fiber supplies the quota one. Transferring the entire argument to $n=3r$ still requires using that one vertex of difference.

## Why the high-anchor question uses the exact order

For every $k\ge3$ put $d=4k+1$, $m=3d+1$, $r=4d$. Start with the tight substitution $C_4[F]$ where $F=C_4[C_{3k+1}(1,\ldots,k)]$ has order $m$ and degree $d$. Mark alternate outer fibers high and low. In every high row delete the arc to the same position of its next outer fiber. In every low row delete the first internal clockwise step in its innermost circle. Every row now has outdegree $r$, every high vertex has indegree $r+1$, and every low vertex has indegree $r-1$. The graph is strongly connected and 3-free, of order $3r+4$. The complete or one-edge-deleted joins between successive outer fibers give strong connectivity, since successive low-to-high joins are complete.

At a high vertex the total successor quota is $2d$. Its closed predecessors miss both of the next two outer fibers and a full next inner fiber inside its own outer fiber. These three disjoint sets have deficiencies $d-1,d-1,k-1$, respectively. Therefore $\nu(V\setminus I_v)\ge2d+k-3\ge2d$. **Every high vertex fails the strict localization test.** Each high parent's own quota two is genuinely funded: its successors contain its entire next outer fiber except one position, of deficiency at least $d-2$. At a low vertex the total successor quota is $2m$. The proper rank bound applies on this control. Indeed induced subgraphs of the innermost circle satisfy CH by counting clockwise advances, and substitution into $C_4$ preserves this hereditary bound: if all four blocks are occupied, average $|S_i|+3|S_{i+1}|$ over the four blocks; otherwise choose a terminal occupied block. Edge deletions preserve the result. This example separates the proposed high-anchor strengthening from degree averaging arbitrarily close to density $1/3$. It leaves the exact-order $n=3r$ question open.

The companion checker verifies (2) on all 68,220 nonempty labelled parent families of four maximal controls. In the $n=160,r=52$ low-anchor construction it computes $\nu(V\setminus I_v)=28$ at both vertex types. The deleted matchings preserve transitivity within each type: rotate the outer cycle by two, and apply the same inner fiber rotations and innermost cyclic shifts in every outer fiber. Thus the proposed score-to-nullity ratio is exactly $13/14$ at every high vertex and $20/7$ at every low vertex. Every maximizer is low in this genuine $3$-free control four vertices above the critical order.

[The remaining cut across a complete exterior](PredecessorCuts.md) matches the separator into the child union off any dual basis, retains all inherited predecessors, and gives an exact-order control with a triangle-free high anchor.

## What localizes at every cutoff

Let $q\ge3$, $n=qr$, and again complete a least-order counterexample while retaining $r$. For a vertex $i$, let $L_t$ be its exact forward distance-$t$ layer and $B_t=L_1\cup\cdots\cup L_t$. Strong connectivity gives all the layers through $q-1$: a predecessor of $i$ must be at distance at least $q$. Maximality gives $B_{q-1}=V\setminus I_i$ and $\Gamma(B_t)=B_{t+1}$ for $1\le t\le q-2$. Consequently
$$
 \sum_{t=1}^{q-2} h(B_t)=(q-2)r-\sum_{t=2}^{q-1}|L_t|
 =(q-2)r+d_i^++e_i+1-n=:\kappa_i.                                    \tag{7}
$$
At $n=qr$, $\kappa_i$ funds at least the original high quota $k_i=e_i^{\rm old}-r+1$. Assign that quota in integer pieces to the radius labels, each piece at most $[h(B_t)]_+$. Each piece is individually funded by the nullity. For every such label enlarge its set to $S_i=B_{q-2}$, preserving its individual rank bound. Use (3), which is degree counting independent of $q$, to choose an anchor $v$ with high-successor quota at least $r$. The enlarged union avoids $I_v$ because $v\to i$ followed by at most $q-2$ steps cannot reach $v$ or a predecessor of $v$. Thus its nullity is at most $\lfloor(n-e_v-2)/q\rfloor<r$. A minimal failing family exists, now allowing several radius labels at the same parent. Its exterior satisfies exactly
$$
 V\setminus\Gamma\!\left(\bigcup_i S_i\right)=\bigcap_i I_i .
$$
Every exterior vertex distinct from the parents points completely to them. Merging the positive pieces of the same parent as one individually funded demand requires $k_i\le\nu(S_i)$. At cutoff three there is just one radius. At higher cutoffs the same matroid dependence can pay several cumulative radii separately.

The head-price inequality (8) of [CyclicOverlap](CyclicOverlap.md) also holds for these radius labels at every $q\ge3$. If $h\in I_i$ and $x\in S_i$, the path from $i$ to $x$ has length at most $q-2$. Either $x=h$ or $x\to h$ would close a walk of length at most $q$, using $h=i$ or $h\to i$. Thus the same proper subfamily avoids $U\cap N^-[h]$, and the dual-basis count is unchanged, including for repeated parent labels. The separator matching off a dual basis in [PredecessorCuts](PredecessorCuts.md) uses only the matroid bounds and $|U|\ge r$, so it lifts as well.

The loss can also be read from actual backward arcs. For $1\le t\le q-2$ let $z_t=|N^+(L_t)\cap B_{t-1}|$, taking $B_0=\varnothing$. The exterior of $L_t$ consists precisely of $L_{t+1}$ and these earlier heads. The root cannot be one of them. Since the layers are disjoint, the rank bonus $J=\nu(S_i)-\sum_t h(L_t)$ is nonnegative, and
$$
 \kappa_i-\nu(S_i)=\sum_{t=1}^{q-2}z_t-J.                              \tag{8}
$$
In particular, if no such backward arc occurs, all pieces can be merged.

**An exact obstruction to merging the radii.** For every $q\ge4,r\ge2$ there is a strongly connected maximal $q$-free graph with minimum outdegree at least $r$ and a high parent $i$ satisfying
$$
 e_i-r+1=\kappa_i=(q-2)(r-1),\qquad \nu(B_{q-2})=r-1.                 \tag{9}
$$
Start with a core $C=C_{qr+1}(1,\ldots,r)$, the vertex $i$, single vertices $z_1,\ldots,z_{q-2}$, and a bank $B$ of $(q-1)(r-1)$ vertices. Use $i\to C$, $0\to z_1\to\cdots\to z_{q-2}$, $z_{q-2}\to B$, $B\to i$, with complete joins where indicated. Give each $b\in B$ and each $z_j$ before the last $r-1$ additional successors in $\{1,\ldots,r\}\subset C$. Every row has at least $r$ successors. A cycle leaving the core through its unique exit 0 must either traverse the chain, a bank vertex and $i$ before returning, or reenter the core at a vertex whose distance to 0 is at least $q$. The outside graph is acyclic and the core has girth $q+1$.

Take any maximal completion. The distance from $i$ to $z_j$ remains exactly $j+1$: there is an original return from $z_j$ to $i$ of length $q-j$, so any shorter forward path would close a walk of length at most $q$. Adding $z_j\to i$ is also impossible by the original forward path. Thus $O(i)=C$, $N^-(i)=B$, $L_{j+1}=\{z_j\}$, and the only exterior head of $C$ is $z_1$. In particular $h(C)=r-1$, giving the lower bound in (9).

Remove any $r-1$ vertices $R\subset C\setminus\{0\}$ from $B_{q-2}$. Every nonempty subset $Y$ of what remains has at least $r$ exterior heads. If $Y\cap C$ is nonempty and misses at least $r$ core vertices, the clockwise circle boundary already gives $r$. If exactly $r-1$ are missing, $0\in Y$, and the chain from 0 to $z_{q-2}\notin B_{q-2}$ gives one additional head outside $C$. If $Y$ contains only middle vertices, its last one has $r-1$ core successors and a successor farther along the chain outside $Y$. Thus $B_{q-2}\setminus R$ is independent and (9) follows. Each cumulative radius has deficiency $r-1$ on exactly these graphs.

These controls have order $qr+q+(q-1)(r-1)$, above the conjectured boundary. The localization and complete exterior hold at $n=qr$ for every $q\ge3$. The example shows exactly why merging the radius quotas, or deducing closure from that localization, needs additional information at the critical order. The checker replays (7)–(9) on maximal completions, the tight circles, and a substitution with backward arcs.
