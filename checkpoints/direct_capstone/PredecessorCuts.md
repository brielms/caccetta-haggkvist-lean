# The remaining cut across a complete exterior

## Three banks on the localized family itself

Use the full-child localization at cutoff three in [LocalizedParents](LocalizedParents.md). Write $U_0$ for the union of the selected successor sets, $W=V\setminus N^+[U_0]$, and take the **actual incoming boundary** $T=N^-(W)\setminus W$. Set $U=V\setminus(T\cup W)$. This absorbs into $U_0$ all members of its old outgoing boundary that send nothing to $W$. No arc goes from $U$ to $W$, $N^+[U]=V\setminus W$, and every vertex of $T$ receives from $U_0$ and sends to $W$. Every selected parent outside $W$ lies in $U$, since all its successors lie in $U_0$.

Fix the internal graphs and put $F=U\to T, G=T\to W$. At maximality the reverse blocks are the Boolean complements
$$
(T\to U)^\top=\overline{F\cup D_UF\cup FD_T},\qquad
(W\to T)^\top=\overline{G\cup D_TG\cup GD_W},\qquad
(W\to U)^\top=\overline{FG}.                                             \tag{1}
$$
For example, a missing arc $w\to x$ with $w\in W,x\in U$ must have a return $x\to t\to w$. Its middle vertex lies in $T$, since $U\not\to W$. The other two identities follow by listing the possible middle vertices. Conversely, if the three internal graphs are triangle-free and oriented, filling precisely these reverse entries simultaneously leaves the graph triangle-free and oriented. The only triangle with one vertex in each bank would use an entry of $FG$ and its complementary reverse. This is the three-bank calculation of [CyclicPivots](CyclicPivots.md) on the actual failing family, with no distinguished pivot contributing an extra outgoing edge.

Write $P_w=\{t:t\to w\}$, $X_t=\{x\in U:x\to t\}$, $M_w=N^-_T[P_w]$. Set $c=|U|+|T|-r$ and
$$
f_w=\left|\bigcup_{t\in P_w}X_t\right|+|M_w|-c .
$$
The minimum-outdegree requirement on **every** exterior row now reads
$$
 f_w+\left|\left(\bigcup_{v\to w,\ v\in W}P_v\right)\setminus M_w\right|
 \ \le\ d_W^+(w).                                                        \tag{2}
$$
This also applies without maximality as a necessary inequality. At a single original pivot, replace $(U,T,W)$ by $(A,Z,B)$ and $c$ by $1+|Z|$ when $|A|=r$. The extra unit there is the arc from $b\in B$ to the pivot.

The matroid and the forbidden triangles constrain the **same** $F$. For $t\in T$ let $J_t$ be the parent labels whose closed predecessor set contains $t$, and put $X_t^0=U_0\cap N^-(t)$. For a minimal failing family of total quota $K$, $d=\nu(U_0)$, $\Delta=K-d$,
$$
 \sum_{j\notin J_t} k_j\ \ge\ \Delta+\rho^*_{M|U_0}(X_t^0).           \tag{3}
$$
Indeed the parents in $J_t$ avoid $X_t^0$, and $X_t^0\ne\varnothing$ so their subfamily is proper. Its demand is at most $\nu(U_0\setminus X_t^0)=d-\rho^*_{M|U_0}(X_t^0)$. A parent $i\notin J_t$ is nonadjacent to $t$, since no parent sends to $T$. Maximality supplies $i\to x\to t$ with $x\in U_0$. For every strict common predecessor $w\in W\setminus P$ receiving from $t$, the four vertices $w,i,x,t$ form an induced directed square. Both diagonals are forced nonedges. Thus even a completely priced join leaves a separate demand on the allowable pairs inside $W$.

## Exact Hall cuts with every inherited predecessor

Use $B$ for the last bank and $Z$ for the middle one in either version of (2). For each $b\in B$ choose a set $Y_b\subseteq Z\setminus M_b$ of additional heads it can afford. Put $l_b=[f_b+|Y_b|]_+$. A prospective arc $b\to c$ is eligible precisely when $P_b\subseteq M_c\cup Y_c$. Let $E_b$ consist of the unordered pairs $\{b,c\}$ eligible in this direction.

**Orientation theorem.** For fixed first two internal graphs and forward blocks, some orientation on $B$ satisfies (2) if and only if some allowances satisfy
$$
 \sum_{b\in D}l_b\ \le\ \left|\bigcup_{b\in D}E_b\right|
 \qquad(D\subseteq B).                                                    \tag{4}
$$
Take the actual newly inherited heads for necessity. For sufficiency, match $l_b$ copies of each tail to distinct eligible unordered pairs, by integral Hall. Use exactly those arcs. Each head inherits at most its allowance, and the assigned outdegree covers its charge. Negative $f_b$ gives a genuine free allowance of up to $-f_b$ new heads. This theorem concerns oriented graphs; excluding directed triangles within $B$ is an additional condition.

**Hereditary refinement.** In a least-order counterexample, successively peel a vertex of outdegree at most $\lfloor(s-1)/3\rfloor$ from each remaining $s$-vertex suffix of $B$, using proper-child CH. Fix such a prospective order and call the cap at $b$ in its suffix $u_b$. Split the eligible pairs at $b$ into $E_b^-$ going to earlier vertices and $E_b^+$ going to later ones. For this order and these allowances, (2) and every suffix cap are simultaneously feasible exactly when
$$
 \sum_{b\in D}l_b\ \le\ \sum_{b\in J}u_b+
 \left|\bigcup_{b\in D}E_b^-\ \cup\!\!\bigcup_{b\in D\setminus J}E_b^+\right|
 \qquad(J\subseteq D\subseteq B).                                        \tag{5}
$$
In the matching network put a gate of capacity $u_b$ from each tail to its later options. In a cut with the tails $D$ on the source side, pay for the gates of $J$; all other accessible pair nodes must be paid at unit capacity. Integral max-flow gives the converse. A genuine $B$ therefore passes (5) for some order. One order of suffix caps alone does not establish hereditary CH on arbitrary subsets or exclude every internal triangle.

There is also a test without searching over simultaneous allowances. Put $m=|B|$, $s_b=[-f_b]_+$, and $R=\binom m2-\sum_b[f_b]_+$. Every extra head above $s_b$, and every missing unordered pair, consumes a distinct unit of this total budget. In a remaining set $S$, let $v=\lfloor(|S|-1)/3\rfloor, k=|S|-1-v$. For a possible first vertex $b\in S$, minimize
$$
 \gamma_b(S)=\min_Y\left\{[|Y|-s_b]_++
 [k-|\{c\in S\setminus\{b\}:P_c\subseteq M_b\cup Y\}|]_+\right\}       \tag{6}
$$
over $Y\subseteq Z\setminus M_b$ such that $f_b+|Y|\le m-|S|+v$, with empty minimum $+\infty$. At least $k$ other vertices of the suffix must point to $b$ or be nonadjacent. Each missing pair is charged at its earlier endpoint, so $R\ge D(B)$, where
$$
 D(\varnothing)=0,\qquad D(S)=\min_{b\in S}\{\gamma_b(S)+D(S\setminus\{b\})\}. \tag{7}
$$
The actual newly inherited heads and the actual peel order witness this lower bound. On a subset $J\subseteq B$, the identical proof gives $D(J)\le\binom m2-\binom{m-|J|}2-\sum_{b\in J}[f_b]_+$. Missing pairs charged within $J$ and actual arcs sent from $J$ use distinct incident pairs. Equations (4)–(7) keep the entire predecessor union in the original bank inequality.

## A single matching pays the middle predecessors in every exterior row

Retain the original $U_0$ when pricing the matroid, set $d=\nu(U_0)$ and $\zeta=d-h(U_0)\ge0$, and fix **any** dual basis $R$ of $M|_{U_0}$. At most $\zeta$ heads of $T$ have to be omitted to match all other heads to distinct predecessors in $U_0\setminus R$. The omitted set $D_0$ is chosen once for the entire exterior.

Indeed, for $J\subseteq T$ let $X=U_0\cap N^-(J)$ and $Y=U_0\setminus X$. If $Y\ne\varnothing$, then $\Gamma(Y)\subseteq\Gamma(U_0)\setminus J$, whereas $|\Gamma(Y)|\ge |Y|+r-\nu(Y)$. Subtraction gives
$$
 |X|\ \ge\ |J|+\rho^*_{M|U_0}(X)-\zeta.
$$
Independence of $R$ prices $|R\cap X|$ by the dual rank. If $Y=\varnothing$, use $|U_0|\ge r$ and $|J|\le r-h(U_0)$ to get $|U_0|-d\ge |J|-\zeta$ as well. Hall with $\zeta$ extra universal predecessor slots gives the claimed matching. This is exact for every rank-connected full union, where $\zeta=0$.

For $w\in W$, let $P_w=T\cap N^-(w)$, and let $a_w$ count the members of $R$ sending into $P_w$. Let $b_w$ count the heads of $M_w\setminus P_w$ plus the newly inherited heads in (2). Write $m_w$ for the number of nonneighbors of $w$ within $W$, excluding $w$. Then at $n=3r$ the following **internal indegree bound** holds simultaneously:
$$
 d_W^-(w)\ \ge\ 1+2(e_w-r)+m_w+a_w+b_w-|P_w\cap D_0|.                  \tag{8}
$$
Each matched member of $P_w$ excludes its own distinct predecessor in $U_0\setminus R$ from the successors of $w$ by triangle-freeness. The $a_w$ roots exclude additional distinct heads of the same row. Thus the two union terms of (2) cost at least $2|P_w|+a_w+b_w-|P_w\cap D_0|$. Substitute $|P_w|=e_w-d_W^-(w)$, $c=2r-|W|$ and $d_W^+(w)+d_W^-(w)=|W|-1-m_w$. At $n<3r$ the right side increases by $3r-n$.

In particular, when $\zeta=0$, every exterior source has indegree at most $r-1$ in the whole graph. If all exterior vertices are high, every source component is cyclic. In a source component of size $k$, proper-child CH in reverse gives a member for which the entire right side of (8) is at most $\lfloor(k-1)/3\rfloor$. Fragmentation costs the actual incidences of the single exceptional set $D_0$, which can be much less than charging $\zeta$ at every exterior vertex. These restrictions leave open the possibility of a cyclic exterior component or low exterior predecessors.

**Maximizing the anchor score can collapse the exterior to two vertices.** Give the vertices their fixed nonnegative original quotas, take a maximum-score anchor $v$ in the completion, and among ties take an inclusion-maximal successor row $O(v)$. Its score is at least $r$ by [the localization count](LocalizedParents.md). Start with *all* of $P=O(v)$, permitting zero quotas in this initial family. It still has a proper overloaded union. Every strict exterior vertex $w$ has $O(v)\subseteq O(w)$ by the complete join. Strict inclusion would contradict the choice of $v$, since the score is monotone. Equal rows at distinct vertices are impossible: they would be nonadjacent, and a required return $v\to x\to w$ would give a digon at $x,w$. Thus the strict exterior is exactly $\{v\}$. Its only possible other member is a parent $p$ pointing to all of $O(v)\setminus\{p\}$. Conversely, such a parent receives from no successor of a parent: a two-step return from another parent to $p$ would give a triangle. So it belongs to $W$.

Here the exact cost of the collapse can be computed. Let $S$ be the sources of $D[O(v)]$, $Z_v$ the vertices nonadjacent to $v$ other than $v$, and $\epsilon=|W|-1$. Then
$$
 U_0=Z_v\cup(O(v)\setminus S),\quad T=N^-(v),\quad
 h(U_0)=r-e_v-|S|+\epsilon.
$$
The first equality uses all the two-step returns from $v$ to its nonneighbors. For the second, a source in $S$ cannot send to $v$ or to the exceptional parent. Conversely every predecessor of $v$ lies in $T$. All of $Z_v$ sends into $T$ by the returns to $v$, and $O(v)$ sends nothing there. In the anchor row of (8) one now has $d_W^-(v)=m_v=b_v=0$, $P_v=T$ and $a_v=|R\cap Z_v|$. Bounding $|D_0|\le\zeta$ and maximizing this last dual-basis count cancels $d$ and gives, at $n=3r$,
$$
 \nu(O(v)\setminus S)\ \ge\ 1+(e_v-r)-|S|+\epsilon.                    \tag{9}
$$
In fact deleting the sources preserves $\nu(O(v))$: deleting sources from a profitable part cannot increase its exterior, and a set of sources alone cannot be profitable. The ordinary full-child bound is already $\nu(O(v))\ge1+(e_v-r)+(d_v^+-r)$. Thus applying just the size bound on the omitted separator heads in this maximizing anchor row recovers at most the original child quota. A stronger argument must use which heads are omitted, another exterior row, or a subfamily. Passing to a minimal failing subfamily can enlarge $W$; the one- or two-vertex conclusion applies to the initial all-successor family.

## Exact controls

**Five incoming columns distinguish the two cuts.** Take $|A|=|B|=r=5, |Z|=6$. In local zero-based row-mask notation use
$$
 D_A=(2,20,8,1,8),\quad D_Z=(0,24,2,48,1,20),\quad
 F=(43,42,46,58,46),\quad G=(17,7,15,7,27,7).
$$
The first two lines of the rooted reduction (2) in CyclicPivots hold. The columns $P_b$ are $(63,62,46,20,17)$, the mandatory masks $M_b$ are $(63,62,46,62,59)$, and $f=(4,3,2,1,0)$. Dropping the inherited heads permits the transitive tournament with this score sequence, including all its hereditary degree bounds. All ten pairs are already spent, so it is the unique eligible orientation before inheritance. In it $0\to1$ forces head 0 of the middle bank into column 1, whose mask 62 omits it. There is no spare pair. The hereditary bound gives $D(B)=4>R=0$. This example has order $3r+2$; it separates the cuts on valid forward data, independently of a conjectured counterexample at $3r$.

On $C_{13}(1,\ldots,4)$, $C_4[C_4]$, $C_4[C_4[C_4]]$, and $C_7(1,2)[C_4]$, the full (2) is equality in every incoming row at every pivot. The counts of genuinely additional inherited heads, summed over all these rows, are respectively $0,64,5376,224$. The inherited component is active even at equality.

**The complete join can hold at exactly $n=3r$, even at a high anchor with no triangle.** The row masks in [the checker](check_predecessor_cuts.py) define a prime strongly connected oriented graph of order 27 and constant outdegree 9. Its banks are $W=0,\ldots,8$, $U_0=U=9,\ldots,18$, $T=19,\ldots,26$. The anchor 0 and parents 8 and 9 all have indegree 9. The anchor sends to both parents and its total high-successor quota is 12, against $\nu(V\setminus I_0)=1$. No directed triangle contains any of these three vertices. At each of them every nonedge has two-step returns in both directions.

The full child rows are $\{9,\ldots,17\}$ and $\{10,\ldots,18\}$. Each row, their intersection, and their union have deficiency one. All positive-deficiency subsets of $U_0$ contain vertex 10 and have deficiency one, so $\nu(U_0)=h(U_0)=1$. Two individually funded quotas of one form a minimal failure. The nine exterior vertices form exactly the common closed predecessor set of the parents, with 8 the exceptional parent. The strict join holds in full. Thus the rank denominator, exterior tightness, primeness and the anchor's own triangle exclusion all hold simultaneously.

Every nonempty proper vertex set satisfies $3h(S)\le |S|-1$. To check all $2^{27}-2$ sets, minimize $3|\Gamma(S)|-2|S|$ by a bipartite cut: give each root source capacity 2, every closed root-to-head incidence capacity $10n$, and each head sink capacity 3. A cut selecting the roots $S$ costs at least $2n+3|\Gamma(S)|-2|S|$, with equality by selecting exactly their heads. Force 0 in and another vertex out, or vice versa. The 52 integer minima cover all nontrivial sets, and the least value after subtracting $2n$ is 28. Direct enumeration also verifies hereditary CH in both directions on **every** induced subgraph of any two of the three banks.

All 191 triangles use one vertex in each of $U,T,W$. With the forward relations fixed, excluding just the three-bank triangles and respecting the two-bank exclusions gives signed demands $(0,8,8,8,8,8,8,8,-1)$ in (2). The positive parts need 56 outgoing pairs inside $W$, which has only 36. Changing the internal orientation of $W$ cannot repair these forward relations. The control is an obstruction to deducing closure from the complete join and proper boundary inequalities alone. The remaining general step is to force a violation of (2), (4), (5), or (8) for some localized family using the actual three-bank incidences. The control exhibits such a violation; a proof for every putative counterexample is open.
