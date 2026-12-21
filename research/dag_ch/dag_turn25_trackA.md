# Turn 25 · Track A · Overlapping terminal components, reverse covers and paired laws

**PROVED.** At three and four an intersection of terminal components can be paid for with cross-fiber gap pairs that neither of the two fiber bounds uses. Theorem 1 allows arbitrary overlap multiplicity. It proves the radius-one inequality on strong examples for which no disjoint choice is possible. Theorem 2 gives a weighted incidence test for a whole terminal subgraph at three. In particular the cycle need not be the entire outgoing neighborhood, the predecessors can contain cycles, and consecutive cycle labels can have common exits.

**PROVED.** There is an explicit two-price certificate for both stationary columns, including an unbounded family without double packing. For the covering problem there is an exact transitive-clique minimization for a single slack, a restriction on exceptional predecessors, and a boundary copositivity test. For paired laws the weighted arc identity has strict two-orientation versions. A linear test certifies entire boxes of fractional matrices at once.

**KILLED / BARRIER.** The suggested ball contradiction is identically unavailable on paired laws. At three the correction $r=s$ always gives a strictly positive numerator at a hypothetical least failure. The same holds at every cutoff for independent slacks. The inverse correction also goes in the wrong direction.

**OPEN.** I do not prove unrestricted CH, $V$, $Q$ or either unrestricted radius-one assertion. There is no legal false moment, stalled cone, fractional paired solution or functional counterexample in this work. I cannot exclude any of these universally. The single-slack case remains open. All finite claims below use [the offline lab](dag_turn25_trackA_lab.py). Symbols and numbering here are local unless a turn is named.

## 1. The two charges with overlapping targets

Write $A$ for the adjacency matrix of a nonempty oriented graph of directed girth greater than $q\ge3$. Put
\[
 h=q-2,\quad F=J-I-A-A^T,\quad B=I+qA,\quad L=I+(q/h)F,\quad
 \kappa=2/(qh).
\]
Use $O_i,I_i,F_i$ for successors, predecessors and gaps. For mass-one $x\ge0$ and any $v\ge0$ set
\[
 l_i=\min_{k\in\{i\}\cup O_i}(Ax+v)_k,\quad W=\sum x_i l_i,\quad
 T(H)=\tfrac12 x_H^TF[H,H]x_H,\quad T=T(V).
\]
The radius-one assertion is $W^2\le\|v\|^2+\kappa T$. For mass $N$ multiply the right side by $N^2$. With $v=(b\mathbf1-qAx)_+/q$ it implies the threshold assertion
$V(x;b)=\|(b\mathbf1-qAx)_+\|^2+(q/h)x^TFx\ge b^2$.
This in turn implies $Q(z)=z^TLz\ge1$ on $z\ge0,\ Bz\ge\mathbf1$. In fact the clipped residual is at most $z$. Finally $hL=qJ-B-B^T$ gives $hQ(z)\le qZ^2-2Z$ on a cover of mass $Z$. Thus $Z<1$ is impossible under the covering assertion, which gives CH by the constant cover at minimum outdegree.

### Theorem 1 · PROVED · Weighted and graph-theoretic overlap tests at three and four

Use a list of distinct nonempty targets $C_j$. Assign each vertex $i$ to one target $g(i)=j$, writing $S_j=g^{-1}(j)$. Require $C_j\subset O_i$ (inclusion may be equality) and no arc from $C_j$ to $O_i\setminus C_j$. An actual sink may hold its singleton instead. Each nonempty proper fiber and each target must satisfy radius one. These can be induction hypotheses. A single occupied fiber in the combinatorial assignment forces a held singleton and gives $W\le v_j$ for its sink label $j$.

Otherwise put
\[
\begin{split}
 p_j&=x(S_j),\quad m^2=\sum p_j^2,\quad K=(1-m^2)/2,\quad
 T_S=\sum T(S_j),\quad \Delta=T-T_S,\\
 U_i&=\bigcup_{k\in(\{i\}\cup O_i)\cap S_{g(i)}}(O_k\setminus S_{g(i)}),
 \qquad X_j=\bigcup_{k\in C_j}O_k\setminus C_j,\\
 M&=\sum_i x_i x(U_i),\qquad R=\sum_j p_jx(X_j),\qquad \sigma=5-q .
\end{split}                                                     \tag{1}
\]
For each $p_j>0$ choose $\theta_j>0$ with $\sum_{j:k\in C_j}\theta_j\le1$ at every vertex. Put $\theta_j=0$ for $p_j=0$ and omit those divisions. Define
\[
 J_0=\max\left(0,\frac{\sum p_j^2/\theta_j-m^2}{2},
                         \sum\theta_jT(C_j)-T_S\right).
\]
A sufficient test at $x$, uniform over all prices, is
\[
 J_0\le\min\left(\Delta-R/\sigma,\
                 [K+(\sigma-1)\Delta-M-R]/\sigma\right).            \tag{2}
\]
For fixed $x$ this is a convex feasibility problem in the capacities.

**Proof.** The two bounds from [Turn 23, §2](dag_turn23_trackA.md) still apply before summing target costs. Within $S_j$ the internal minimum, plus $x(U_i)$, bounds $l_i$ above. On the target every row is available and its external cost is at most $x(X_j)$. The least internal row price is at most the square root of the internal radius-one budget by averaging the local minima there. At zero mass use the least coordinate price. Thus
\[
\begin{split}
 W&\le m\sqrt{\|v\|^2+\kappa T_S}+M,\\
 W&\le\sum_j p_j\sqrt{\|v_{C_j}\|^2+\kappa T(C_j)}+R\\
  &\le\sqrt{\sum p_j^2/\theta_j}\sqrt{\|v\|^2+\kappa\sum\theta_jT(C_j)}+R .
\end{split}
\]
The last step is weighted Cauchy and the vertex capacities. Both leading terms are bounded by $\sqrt{m^2+2J_0}\sqrt{\|v\|^2+\kappa(T_S+J_0)}$. Set $K'=K-J_0,\ \Delta'=\Delta-J_0$. Now $0\le\Delta'\le K'$ and (2) says
\[
 R\le\sigma\Delta',\qquad M+R\le K'+(\sigma-1)\Delta'.
\]
At four, $\min(M,R)^2\le K'\Delta'/2$. At three take the lesser of $2\Delta'$ and $(K'+\Delta')/2$. Its square is at most $4K'\Delta'/3$, by splitting at $\Delta'=K'/3$ and using $(3\Delta'-K')(\Delta'-3K')\le0$ above the split. In both cases the error is at most $\sqrt{2K'}\sqrt{\kappa\Delta'}$. Cauchy on the two terms proves the assertion. $\square$

**A criterion for every weight.** A cross-fiber unordered pair $\{i,k\}$ is unused if $k\notin U_i\cup X_{g(i)}$ and $i\notin U_k\cup X_{g(k)}$. Require the following two conditions.

1. If distinct targets intersect, every pair between their source fibers is unused.
2. Every gap internal to any target is internal to a source fiber or unused.

Then radius one holds for all weights. No multiplicity bound is required.

**Proof.** For $i\in S_j$, $X_j$ is disjoint from $S_j$ by orientation and from $U_i$ by terminality at every internal candidate. It consists of gaps of $i$ by terminality and triangle exclusion. The hold case has $X_j=\varnothing$. Every charge follows a walk of length at most two. An adjacent pair is charged at most once and is never unused across fibers. A gap can be charged in both directions only at three. If $J_*$ is the sum of $x_ix_k$ over unused pairs, deleting them from the count gives
\[
 R\le\sigma(\Delta-J_*),\qquad M+R\le K-J_*+(\sigma-1)(\Delta-J_*).
\]
Write $j\sim l$ for nonempty target intersection, including the diagonal. Choose
$\theta_j=p_j/\sum_{l\sim j}p_l$ for positive masses. Targets containing a given label form a clique in this relation, which proves capacity. Moreover
\[
 \sum p_j^2/\theta_j=m^2+2\sum_{j<l,\ j\sim l}p_jp_l\le m^2+2J_* .
\]
Each gap in the weighted target sum receives coefficient at most one by capacity at either endpoint. The second condition gives $\sum\theta_jT(C_j)\le T_S+J_*$. Therefore $J_0\le J_*$ and (2) applies. $\square$

### Forced intersections and an infinite family

For $k\ge q+1$ form the three directed $k$-cycles
\[
 C_1=(a_0,a_1,\ldots,a_{k-1}),\quad
 C_2=(a_0,b_1,\ldots,b_{k-1}),\quad
 C_3=(b_1,c_1,\ldots,c_{k-1}).
\]
Add $a_1\to c_1$ and roots with $O_{r_1}=C_1\cup\{r_3\}$, $O_{r_2}=C_2$, $O_{r_3}=C_3\cup\{a_1\}$. Every cycle label sends to the first of a chain of $q-1$ new singleton labels. The last sends to all three roots. There are no other arcs.

This graph is strong. Cycles through the chain have length at least $q+1$. In the cycle union the original cycles meet in cut vertices. The new arc needs a return of length $2k-1$ from $c_1$ through $b_1,a_0$ to $a_1$. Each root has a unique terminal SCC $C_j$ since its extra label, if present, sends into that component with no return inside the neighborhood. Every nonempty terminal subset contains that SCC. Disjoint choices are impossible.

Choose the indicated cycles, the first chain label for the entire cycle union, the next chain label for each nonfinal chain label, and **$r_2$** for the final label. The intersecting root pairs $12,23$ are unused. Pair $13$ is an arc. All internal cycle gaps lie in the cycle-union fiber. Its internal outdegrees are at most two, so its outgoing neighborhoods are acyclic. Every other fiber is a singleton. The targets have acyclic outgoing neighborhoods as induced graphs. [Turn 23, Theorem 1](dag_turn23_trackA.md) and Theorem 1 above give $D_{q,1}\ge0$ for the entire family. Arbitrary substitutions of certified factors are allowed by Turn 23's substitution proof. The lab independently checks primeness, strength, target structure and the charges for nine lengths at each cutoff. The general proof does not need primeness.

**PROVED · Primeness at every length.** Partition the vertices into the root layer, the cycle union and the individual chain labels. A module containing a root and a cycle label must contain the first chain label, since that label distinguishes them. A module containing two chain labels contains an endpoint of the chain, whose incident outer layer distinguishes those two labels. In either case we reach a module containing a chain label and a member of an outer layer. Comparing with that same outer member forces the next chain neighbor in either direction, until the whole chain is included. Indeed a neighbor inside the chain is either nonadjacent to the outer member or has the opposite incidence to it. Comparing the chain endpoints then forces every root and every cycle label.

Thus a proper nontrivial module would be contained in one outer layer. Distinct roots have different exits to the cycle union. Within the union, two labels with identical root incidences belong to a common displayed cycle, as is seen directly from the three root rows. The intersection of the module with that cycle would be a module of the induced cycle. A proper subset of size at least two there receives an arc from outside it, and the tail has only one cycle exit. Hence the entire cycle would be in the module, impossible since its labels have different root incidences. This proves primeness.

### Exact terminal profiles

The first three numerical columns are histograms, with $a^b$ meaning $b$ objects of size or multiplicity $a$. Targets here are **distinct** terminal SCCs across all rows, before selecting one per row. The last columns give the sum of internal unordered gap counts, the number of unordered intersecting target pairs, and the largest pairwise intersection.

| Graph | Choices per row | Target sizes | Memberships per vertex | Gaps | Pairs | Max |
|---|---|---|---|---:|---:|---:|
| Mirror14 | $1^{14}$ | $1^4,6^2,9^1$ | $1^5,2^7,3^2$ | 27 | 6 | 6 |
| Best14 | $1^{14}$ | $1^{14}$ | $1^{14}$ | 0 | 0 | 0 |
| Z31 | $1^{31}$ | $8^{31}$ | $8^{31}$ | 310 | 403 | 5 |
| Z31edit | $1^{31}$ | $7^2,8^{28},9^1$ | $7^2,8^{28},9^1$ | 304 | 404 | 6 |
| SplitCrown18 | $1^4,2^{12},3^2$ | $1^6,6^2$ | $1^{18}$ | 12 | 0 | 0 |
| $C_4[C_4^4]$ | $1^{16}$ | $4^4$ | $1^{16}$ | 8 | 0 | 0 |
| Paley-43 at three | $2^{43}$ | $1^{43}$ | $1^{43}$ | 0 | 0 | 0 |
| Paley-43 at four | $1^{43}$ | $1^{43}$ | $1^{43}$ | 0 | 0 | 0 |
| Z31binary at four | $1^{31}$ | $5^{31}$ | $5^{31}$ | 155 | 310 | 1 |
| Z63extra at four | $1^{63}$ | $9^{63}$ | $9^{63}$ | 1,071 | 1,323 | 5 |

**PROVED.** Best14, both Paley cutoffs, the product and SplitCrown18 pass the disjoint theorem directly. For Paley translate any one sink by the cyclic group. For SplitCrown18 use the zero-based targets $\{6,7,8,12,13,14\}$ and $\{9,10,11,15,16,17\}$ for rows 0 and 1. Rows 2 through 5 choose $4,5,0,1$ respectively. All remaining rows choose 2. Both large targets lie in that last fiber. The lab checks acyclic outgoing neighborhoods in every target and fiber.

**BARRIER.** With the forced SCCs, the numbers of charged cross-fiber vertex pairs whose targets meet are 10 on Mirror14, 403 on Z31, 404 on Z31edit, 310 on Z31binary and 1,323 on Z63extra. This defeats the weight-independent unused-pair condition for these choices. It does not disprove (2) with optimized capacities, nor the underlying inequalities.

## 2. Stationary columns and conditioning

For $V$ use $t=qx$ and residual $y$. For $Q$ use $t=z,\ y=\mu$. The homogeneous equations are
\[
\begin{array}{c|cc}
 &s& f\\ \hline
 V&At+y-b\mathbf1&Ft-qhA^Ty\\
 Q&Bt-b\mathbf1&hLt-hB^Ty .
\end{array}
\]
Put $Y=\sum y_i,\ d=b-Y$. A least-order failure, at a minimum normalized by $b=1$, has positive input, $f=0,\ s,y\ge0,\ y_is_i=0,\ d>0$ and may be taken with $t\le\mathbf1$. For $V$ truncate at $x_i=1/q$ before differentiating on the original orthant. For $Q$ use $Q\ge\|z\|^2$ on the orthant. See [Turn 23, §§4–5](dag_turn23_trackA.md). The bare column uses only $t,y,s\ge0,\ f=0,\ b=1$. A certificate at a single graph excludes a positive stationary failure there. To infer all-weight validity one must also handle smaller supports.

### Theorem 2 · PROVED · A terminal-subgraph price at three

Let $a$ be a probability supported on a set $C$ and put $D=A^Ta,\ H=Aa$. For any signed vector $w$ it suffices for the bare $V$ column that
\[
 4D+H+a-\mathbf1\le Fw,\qquad a+H+Aw\le\mathbf1 .                 \tag{3}
\]
Indeed $Fx=A^Ty$ and coverage imply
\[
 1\le 3D^Tx+a^Ty+a^T(A^Ty-Fx)
   =(4D+H+a-\mathbf1)^Tx+(a+H)^Ty\le Y.
\]
This argument does not use complementarity or positivity of every input coordinate.

For a local version, let $C$ be **any** nonempty terminal set inside $O_i$, including a terminal SCC with internal chords. For some $0\le\theta\le1$ suppose
\[
\begin{array}{ll}
 4D_j+H_j+a_j\le1 &j\in C,\\
 4D_j+H_j\le1+\theta &j\in F_i,\\
 H_j\le1-\theta &j\in I_i .
\end{array}                                                       \tag{4}
\]
Then $w=\theta e_i$ works. Indeed $D$ vanishes at the root, its predecessors and the upstream part of $O_i$ by orientation, triangle exclusion and terminality. Also $a+H\le1$ by the missing diagonal. Uniform $a$ uses only counts of incidences with $C$. In particular, on $C$ the test is $4d^-_C+d^+_C+1\le |C|$. It allows internal branching.

For a chordless cycle of length $\ell\ge6$, the internal count is six. If consecutive members have disjoint exits, then $D_j\le1/2$ and $H_j\le1-2D_j$ externally. Each member sending to $j$ excludes itself and its cyclic predecessor as a recipient from $j$, and these excluded pairs are disjoint. Hence $\theta=1$ works if $I_i$ sends nothing to $C$. There is no acyclicity or second-predecessor condition. More generally choose any
\[
 \max\big(\{0\}\cup\{4D_j+H_j-1:j\in F_i\}\big)
 \le\theta\le 1-\max\big(\{0\}\cup\{H_j:j\in I_i\}\big).
\]
This counts the actual exits, allowing consecutive overlap.

At lengths four and five the same disjoint-exit argument works with
$w=e_i+\gamma e_r,\ \gamma=6/\ell-1$, provided $I_i$ sends nothing to $C$, $r$ is a source in $I_i$ and $H_j\le1-\gamma$ on $I_r$. In fact $C\subseteq F_r$, $I_r\subseteq F_i$ by girth and the source choice, and the extra term pays exactly the internal deficit. Only the existence of this one source is needed. At five the cap on hits is four. The upstream part of $O_i$ is still unrestricted subject to terminality.

**All-weight consequence.** If every strongly connected induced subgraph having a sinkless nonempty outgoing neighborhood has at least one witness (3), the whole graph satisfies $V$ and hence $Q$ at three. Take a smallest failing induced subgraph. Restriction to a terminal component cannot raise the threshold cost. A positive minimum exists by truncation and deletion. [Turn 20, Theorem 1](dag_turn20_trackA.md) forces a sinkless nonempty neighborhood, giving a contradiction. A directly checkable hereditary special case allows each cyclic $O_i$ to have a unique directed cycle, terminal as a set, with (4) on that cycle. Deleting an element of the cycle destroys the only cycle there. If the cycle survives, its incidences with every remaining label are unchanged.

**Example removing all three old restrictions together.** Take $k\ge4$, a directed $2k$-cycle $C=(c_0,\ldots,c_{2k-1})$, vertices $g_0,\ldots,g_{k-1}$, a directed four-cycle $P=(p_0,p_1,p_2,p_3)$ and labels $r,u,t,w$. The additional arcs are given by the following rows.
\[
\begin{array}{ll}
 O_r=C\cup\{u\},&O_t=C\cup\{p_0\},\quad O_u=\{c_0\},\\
 c_{2j},c_{2j+1}\to g_j,&g_j\to p_2,\qquad g_0\to w\to t,\\
 P\to r,&p_0\to c_0 .
\end{array}
\]
All labels reach $r$ and are reachable from it. Any return through a $g$ takes at least four steps, and after removing the $g$'s the only cycles are $P,C$. Only $r,t$ have cyclic neighborhoods, both with the one terminal cycle $C$. Predecessors of $r$ contain $P$ and send to $C$. Consecutive exits coincide in pairs. The predecessor $p_0$ of $r$ has incoming $t\in F_r$ hitting the entire cycle. Nevertheless uniform $a$ on $C$ works with $w=0$ in (3), since $4D+H+a$ is $6/(2k)$ internally, $8/(2k)$ on each $g_j$ and at most one elsewhere. Here the vertex named $w$ is unrelated to the zero price. The hereditary consequence proves all-weight validity.

### Two prices instead of double packing

**PROVED.** Choose nonnegative tokens $X,Y'$ with $\sum Y'=N>0$. Both columns are certified if the local counts satisfy
\[
 X+qAX\le N\mathbf1,\quad Y'+qAX\le N\mathbf1,\quad
 FX\ge hA^TY',\qquad hX+qFX\ge h(Y'+qA^TY').                     \tag{5}
\]
Indeed in the dual of [Turn 23, (18)](dag_turn23_trackA.md) use $\alpha=-X/(hN),\ \beta=Y'/N$. For $Q$ only the first and last tests are needed, equivalent to $Bw\le1,\ B^T(w+h\beta)\le q(\sum w)\mathbf1-Bw$ with $w=X/N$. One combinatorial rule is to mark two sets with unit tokens, $|Y'|=q+1$ in indicator notation. Require at most one exit to an $X$-label and at least $h$ gap tokens per incoming $Y'$-label, plus one more at each $Y'$-only label. These counts imply (5). The tests survive arbitrary arc deletion. They also survive arbitrary legal substitutions at labels bearing neither token, by repeating zeros and copying the old rows' external counts.

Here are exact prices in the ordering of [the controls](dag_controls.py).

* SplitCrown18 has $N=4$, $X$ on $\{2,4,5\}$ and $Y'$ on $\{0,1,2,3\}$.
* Mirror14 has $N=16$ and
\[
 X=(4,1,0,1,1,0,2,1,0,1,0,0,1,4),\qquad
 Y'=(4,1,0,0,1,1,0,1,0,1,1,1,1,4).
\]

Double packing fails on Mirror14 by the exact primal and dual comparison in the lab. Substitute $C_{3d+1}^{1,\ldots,d}$ at each of labels 2 and 8, allowing independent positive widths. The displayed simultaneous prices persist. Double packing still fails, since averaging the two row inequalities inside each substituted regular block gives precisely its total mass as the contribution from that block, in both orientations. Aggregation would give forbidden double packing on Mirror14. These are bare-column conclusions. They also hold with sinkless rows and unbounded degrees.

**An alternative explicit price from one probability.** For $Q$ take $\eta\ge0,\ \sum\eta=1$, put $U=B^{-1}$ and define
\[
 \xi=UB^T\eta,\quad r=(L-B)\xi,\quad u=(L-B^T)\eta,\quad
 w=((q-1)\xi+\eta)/q .
\]
Then $1-Bw=hu/q$ and $Lw-B^T\eta=((q-1)r+u)/q$ by $hL=qJ-B-B^T$. Hence $u\ge0,\ (q-1)r+u\ge0$ suffice with $\beta=\eta$ and signed $w$. At three the first test is $3(F-A^T)\eta\ge0$. For an actual stationary column the exact identity is
\[
 q(Y-1)=((q-1)r+u)^Tz+h u^T\mu+q\eta^Ts.
\]
Thus with known slack set $S$ only $\eta_S\ge0$ and $u_{\bar S}\ge0$ are required in addition to the combined margin and unit sum. This construction makes no claim that such an $\eta$ always exists.

### What would constitute a stall?

**PROVED.** Work in the homogeneous cone $L_+=(b,t,y,s,b\mathbf1-t,d)\ge0,\ f=0$. A nonzero column has $b>0$ by the caps and deficit sign. At each stage impose the already forced zero forms as equalities. If a face $s_i=0$ is trivial, the $y_i$-conditioned column vanishes by product signs and $[s_i y_i]=0$. Hence $y_i=0$ can be imposed in every column. Interchange $s_i,y_i$ freely. No square positivity beyond the indicated entrywise products is used.

A precise certificate for stalling this rule is a choice of zero sides on some pairs, a normalized point with $d>0$ satisfying these zeros, and for each other pair **two possibly different** normalized points with those same zeros witnessing the two respective faces. Such a subcone survives every pivot by induction. A forced equation on an assigned pair can only enforce its assigned zero or a form already zero throughout the subcone. Conversely the terminal cone of any exhaustive stalled run provides exactly this certificate. A collection of separate strict failures of the bare column does not suffice.

There are two structural restrictions on this construction.

* Any two normalized stationary columns obey $Y+y^Ts'=Y'+(y')^Ts$. For $V$ expand $y^T(At'+y')$ with $A^Ty=Ft/(qh)$. For $Q$ use $\mu^TBz'=z^TLz'$. Thus a jointly tight column with $Y'\ge1$ excludes a deficient column. For a deficient column and any other column the slack-weighted prices have a prescribed difference.
* In $V$, if $j,k$ have disjoint outgoing sets contained in $O_i$, the face $s_i=0$ implies $1-y_i=t(O_i)\ge2-y_j-y_k$. For distinct $i,j,k$ this forces $d=y_i=0$. Three such distinct rows make that face trivial. In $Q$, two disjoint **closed** outgoing sets inside $O_i$ already exclude $s_i=0$. Each takes at least $1/q$ of the input, whereas $z(O_i)\le1/q$ on that face.

**BARRIER.** Even a stalled cone would require a separate moment test. For example, on adjacent transitive twins $i\to j$ with identical external incidence, $Q$ has
\[
 z_j-z_i=(q-1)\mu_i+\mu_j,\qquad s_i-s_j=z_i+(q-1)z_j.
\]
Thus $s_i\ge(q-1)^2\mu_i$ by a nonnegative linear combination of sign rows modulo stationarity. At degree two, $[\mu_i s_i]=0$ forces $[\mu_i^2]=0$, and PSD then kills its whole column even if $s_i=0$ itself admits points. For $V$ subtracting the identical gap rows already gives $y_i=0$. This illustrates a difficulty with transitive cloning. The experiments in §5 needed no PSD step.

## 3. The covering minimum, reverse repair and deletion

Choose a failure of least order, then minimize its value over all legal graphs of that order and their covers. Write
\[
 s=Bz-\mathbf1,\quad Lz=B^T\mu,\quad z>0,\quad
 \mu,s\ge0,\quad\mu^Ts=0,\quad m=\sum\mu_i=Q(z)<1,\quad\delta=1-m.
\]
The graph is strong by restriction to a terminal component. All proper induced graphs in **both** orientations satisfy $Q$ and therefore the weighted CH bound
$\min_j(B_H x)_j\le\sum_H x_j$ on nonnegative masses. Indeed a strict reverse of that inequality scales to a cover of mass below one. The same applies with $B_H^T$.

Recall $U=B^{-1},\ T_B=U^TLU,\ p=U\mathbf1,\ \lambda=U^T\mathbf1,\ P=\sum p,\ v=T_B\mathbf1,\ m_0=Q(p)$. Let $S=\{i:s_i>0\}$. By [Turn 23, Theorems 5–6](dag_turn23_trackA.md), $T_B[S,S]$ is positive definite and $\mu=v+T_Bs$ with precisely the zeros $S$. This uses $T_B\equiv I\bmod q/\gcd(q,h)$ and free second variations on the slack face. Curvature requires the minimum hypothesis. Put
\[
 \gamma=q\sum z_i-1,\quad a=z+h\mu,\quad c=La=qm\mathbf1-B\mu .
\]
Then $B^Ta=\gamma\mathbf1-s$, $\gamma^2=1+qhm+2q z^Ts$, $Q(a)=m(1+qhm)$. In particular $\gamma>(q-1)m$ since $1+qhm-(q-1)^2m^2=(1-m)(1+(q-1)^2m)>0$. The reverse numerator for $a+r\ge0,\ B^Tr\ge s$ is
\[
 N(r)=Q(r)+2c^Tr-2qm z^Ts=Q(a+r)-m\gamma^2\ge0 .               \tag{6}
\]
The inequality uses the choice over orientations. Each slack $i$ has a tight predecessor since $q\mu(I_i)=(Lz)_i>0$. In particular $qz_i<1$ by that predecessor's tight row and positive diagonal.

### Theorem 3 · PROVED / BARRIER · Which corrections cannot help

At three $N(s)>0$ for every nonempty $S$. At all cutoffs the same conclusion holds if $S$ is independent, and then $N(r)>0$ for every nonnegative feasible repair supported in $S$.

**Proof.** At three, apply proper weighted CH on $O_i$ to $z$ for $i\in S$. Some internal score is at most $z(O_i)$. External exits of that label are gaps of $i$ by triangle exclusion. Therefore
\[
 q(Fz)_i\ge1-z(O_i)=(q-1-s_i+z_i)/q.
\]
As $a\ge z$, we have $c_i\ge z_i+3(Fz)_i$. Consequently
\[
 s_i+2c_i-6mz_i\ge s_i/3+4/3-10z_i/3>s_i/3+2/9 .
\]
Sum against $s_i$ and retain the nonnegative gap contribution in $Q(s)$.

For independent slacks, every label of $I_i$ has reverse score $\gamma$. Apply the reverse proper bound on $I_i$ to $a$. External reverse exits are gaps of $i$. Thus
\[
 q(Fa)_i\ge\gamma-a(I_i)=((q-1)\gamma+s_i+z_i)/q,\qquad
 c_i\ge z_i+((q-1)\gamma+s_i+z_i)/(qh)>m>qm z_i.
\]
Independence forces $r_i\ge s_i$ for a nonnegative repair confined to $S$. The linear term already suffices. $\square$

**Signed equalizer correction.** When $\lambda\ge0$, $r=U^Ts$ is feasible and $a+r=\gamma\lambda$. Since $Q(\lambda)=m_0$, its numerator is exactly
$\gamma^2(m_0-m)=\gamma^2s^TT_Bs>0$ for nonempty $S$. More generally write $r=U^T(s+w)$ with $w\ge0$ and $\gamma\lambda+U^Tw\ge0$. Then
\[
 N(r)=\gamma^2(m_0-m)+2\gamma (UL\lambda)^Tw+w^TULU^Tw .
\]
For $w=\tau e_j$ minimize this scalar quadratic on the interval cut out by the displayed signs. For instance, if $\lambda>0$ and $m_0\le1$, a negative $(UL\lambda)_j$ forces positive $(ULU^T)_{jj}$ and
$(UL\lambda)_j^2\le (m_0-m)(ULU^T)_{jj}$. Indeed a finite boundary with a vanished coordinate has normalized cost at least one by proper validity. A strictly decreasing ray cannot terminate there, and on an infinite feasible ray the norm cost tends to infinity. This also explains why signed rays require both feasibility and a comparison of the two decreases.

### Theorem 4 · PROVED · Exact one-slack tests

With $S=\varnothing$ the two positive equalizers obey $2/q<P<1,\ (qP-1)\lambda>p,\ (qP-1)p>\lambda$ by Turn 23. With $S=\{i\}$, the only possible values are
\[
 t=s_i=-v_i/(T_B)_{ii}>0,\qquad
 z=p+tUe_i,\quad \mu=v+tT_Be_i,\qquad
 m=m_0-v_i^2/(T_B)_{ii}\equiv n-1\pmod{q/\gcd(q,h)}.             \tag{7}
\]
The signs, $(T_B)_{ii}>0$ and $m<1$ are already an exact finite candidate test. At a least failure the following further tests hold.

**Exact nonnegative optimum.** Put $J_i=\{i\}\cup I_i$, $b_i=1,\ b_j=q$ on $I_i$. For each nonempty underlying clique $C\subseteq J_i$ put
\[
 \theta_C=\frac{t+\sum_C b_jc_j}{\sum_C b_j^2},\qquad
 r_j=\theta_C b_j-c_j\quad(j\in C),\quad r_{\bar C}=0 .
\]
Retain nonnegative candidates. Then
\[
 \min_{r\ge0,\ B^Tr\ge s}N(r)=
 \min_C\left(\frac{(t+\sum_C b_j c_j)^2}{\sum_C b_j^2}-\sum_C c_j^2\right)
 -2qm z_i t .                                                     \tag{8}
\]
In particular $c_j+t/(2q)\ge q^2m z_i$ for each predecessor $j$. Formula (8) includes every nonnegative mixture of a multiple of $s$ and external repairs.

**Proof.** The objective is strictly increasing coordinatewise on the nonnegative orthant because $c>0$ and $L$ is entrywise nonnegative. Remove all labels outside $J_i$ and reduce to $b^Tr=t$. Two occupied gap labels lie in $I_i$ and have the same coefficient. Varying their masses at fixed sum gives second derivative $4(1-q/h)<0$, impossible at a minimum. A clique is transitive by triangle exclusion. On it $L$ restricts to the identity and the equality-constrained minimum on the occupied support has the displayed price. Boundary optima are included as smaller supports. $\square$

**Light slacks.** Let $k=1-(1-1/q)^{q-2}$. If
\[
 z_i\le k(q-1)\gamma/(q^2hm),
\]
all nonnegative corrections have strictly positive numerator. Indeed for $j\in J_i$ the reverse punctured balls of depths $1$ through $q-1$ avoid label $i$ by girth, since $j=i$ or $j\to i$. Write $P_\ell$ for such a ball around $j$. All its rows have reverse score $\gamma$. Proper reverse CH gives
$q\,a(P_{\ell+1}\setminus P_\ell)\ge\gamma-a(P_\ell)$ for $\ell\le q-2$, since an exit to the center would form a short return. The new layers are gaps of $j$. Iteration from $P_1=I_j$ gives
\[
 c_j\ge a_j+(qk/h)(\gamma-a(I_j))
 \ge a_j+(k/h)((q-1)\gamma+a_j)>q^2m z_i .
\]
Now $\sum r_j\ge t/q$ for a feasible nonnegative repair. The same conclusion follows under $z_i\le k(q-1)^2/(q^2h)$.

**At most one exception to the tight-predecessor condition.** More generally if $qz(S)\le1$ there is at most one label with no tight predecessor. Such a label $j$ is tight, has $\mu_j=(Lz)_j\ge z_j$ and
\[
 (q-1)\mu_j\ge a_j=\gamma-qz(I_j)\ge\gamma-1.
\]
Two would give $(q-1)m\ge2(\gamma-1)$, impossible since
$1+qhm>(1+(q-1)m/2)^2$ for $0<m<1$. To check this last inequality use $4qh-4(q-1)-(q-1)^2=(q-3)(3q-1)\ge0$. In the one-slack case the exceptional label can only have $I_j=\{i\}$ by strength.

**Control.** On the three-free graph with row masks $(14,28,16,16,32,1)$ and slack at label 1, Turn 23's strict local minimum has $m=64/59>1$. The lab obtains $N(s)=48269120/34709051$, $N(U^Ts)=155269353800/129152378771$ as an algebraic evaluation, and the optimum in (8) is $97253600/312381459$ on $\{0\}$. This is a check of the formulas outside the failure regime.

### Exact singleton deletion and boundary copositivity

**PROVED.** For any label $v$ put $H=V\setminus\{v\}$. Extend signed $w_H$ by $w_v=0$. Whenever $z_H+w_H\ge0$ and $B_Hw_H\ge qz_v\mathbf1_{I_v}-s_H$,
\[
 0\le\Delta_v^Q=-\delta+z_v^2-2z_v(B^T\mu)_v+
    2\mu^TBw-\frac{2q}{h}z_v w(F_v)+Q(w).                        \tag{9}
\]
Expand $Q(z-z_ve_v+w)-1$ and use stationarity. The stated signs are precisely feasibility after deletion. With no repair the same expansion at threshold $(1-qz_v)_+$ gives
\[
 m+z_v^2-2z_v(Lz)_v\ge (1-qz_v)_+^2 .
\]
If all labels have tight predecessors, summation gives $(n-2)\delta+(q^2-1)\|z\|^2\le2\gamma$. With a single exception $j$ add $(qz_j-1)_+^2$ to the right side. The one-slack result above allows at most this one correction.

There is also a simultaneous test. For signed $w$ in **row-score coordinates**, put $\alpha=\max(0,\max_j[-(Uw)_j/z_j])$. If $w+\alpha s\ge0$, then
\[
 w^TT_Bw+2\alpha\mu^Tw-\delta\alpha^2\ge0.                       \tag{10}
\]
For $\alpha>0$ the cover $z+Uw/\alpha$ has a zero coordinate. Drop its zeros and apply proper validity. For $\alpha=0$, $Uw\ge0$ suffices. Completing the square proves copositivity of $T_B+\mu\mu^T/\delta$ on the full nonnegative orthant. With $H=\bar S$, choose $w_H=d\ge0$ and $w_S=-T_B[S,S]^{-1}T_B[S,H]d$ whenever this is nonnegative. Thus the Schur complement plus $\mu_H\mu_H^T/\delta$ is nonnegative on those directions. With one slack, every $j\ne i$ with $(T_B)_{ij}\le0$ satisfies
\[
 \mu_j^2\ge\delta\left((T_B)_{ij}^2/(T_B)_{ii}-(T_B)_{jj}\right).
\]
These are necessary conditions. No contradiction to every candidate (7) is claimed.

## 4. Paired laws, support boxes and arc variance

Let $D$ now denote a fractional adjacency matrix, $0\le D\le A$ entrywise with $A$ binary, and put $F_D=J-I-D-D^T$. Use probabilities $p,p'$ and positive $b_1,b_2$ with
\[
 0<c<1,\quad \epsilon=1-c,\quad b_1b_2=1+qhc,\quad
 u=p+b_1p',\quad v=p'+b_2p,\quad
 Du+cp=\mathbf1,\qquad D^Tv+cp'=\mathbf1 .                        \tag{11}
\]
There is no simplicity or spectral ordering assumption here. Since $b_1v=u+qhcp$, substitution gives
$(F_D+\epsilon I)u=qhD^T(cp)$ and its reverse. Pairing against $u$ proves
\[
 V_D(u/q;1)=c-\epsilon\|u\|^2/(qh)<1 .                          \tag{12}
\]
**PROVED.** Filling the arcs only decreases both terms of $V$ at this input. Thus an admissible fractional solution would already refute the binary threshold assertion on its support. No compactness argument or limiting blow-up is needed.

### Theorem 5 · PROVED · One certificate for an entire fractional box

Set $E=A-D,\ y=cp,\ s=Au+y-\mathbf1=Eu,\ s'=A^Tv+cp'-\mathbf1=E^Tv$ and $f=Fu-qhA^Ty$. The exact extra information is
\[
 \boxed{f+s=-\epsilon u-b_1s'.}                                  \tag{13}
\]
Indeed the two missing transpose terms combine into $-E^T(u+qhcp)$. Also
$b_1\sum s'=\mathbf1^TE^T(u+qhcp)$, whereas $\sum s=\mathbf1^TEu$. These two sums need not be ordered by componentwise dominance of $u+qhcp$ over $u$ since the transpose switches the row and column totals.

Choose the smaller scalar orientation, so $b_1\le\sqrt{1+qhc}$. A solution must satisfy
\[
 u\ge y\ge0,\quad \epsilon=1-\sum y>0,\quad s\ge0,\quad -f-s\ge0,\qquad
 2(q-1)(q-\mathbf1^Tu)\ge qh\epsilon.                            \tag{14}
\]
The last bound follows by rationalizing the square root. These signs refer only to the binary support. Thus excluding them in both orientations by linear alternatives excludes every $D$ in the box. These arguments are valid with missing arcs of arbitrary real sizes.


One further linear consequence used in the lab is
$\mathbf1^T(-f-s)\ge\epsilon$ because $\sum u=1+b_1>1$. No comparison of $\sum s$ with $b_1\sum s'$ is used. The previously available binary filter [Turn 23, (25)](dag_turn23_trackA.md) has $s=0$ and additional coordinate bounds. The support version allows $s>0$ and does not assume $u_i\le1$ for fractional entries.

**PROVED, finite supports.** This eliminates all real fractional submatrices on the 97 named inputs of Turn 23 and 648 further seeded inputs. It includes Mirror14, Z31, Best14 and Relax14. Each conclusion is an integer separation of (14) with the extra sum inequality in both orientations, also when a strict cone certificate is unavailable and the objective requires a weak certificate. See §5 for the counts.

**Control on forbidden support.** On the directed triangle at three take $D=(37/44)A,\ t=7/4,\ c=11/16,\ b_1=b_2=t,\ p=p'=\mathbf1/3$. Then $t^2=1+3c$ and $(37/44)(1+t)+c=3$. Both paired equations hold, (12) is strict, and the support filter allows this point. This example tests detection and has a forbidden directed triangle.

### KILLED · The direct ball contradiction

Write $R=1+b_1,\ x=u/R,\ \rho=\|x\|^2,\ a=\|p\|^2,\ G=x^TF_Dx$. Directly
\[
 \frac{R^2G}{qh}=c(1-ca)-\epsilon\|u\|^2/(qh),\qquad
 R\Phi_0=1-c\max_{\nu\ge0,\ \sum\nu=1,\ \|\nu\|^2\le\rho}p^T\nu .
\]
For every such $\nu$,
\[
\begin{split}
 R^2\left[(\nu^TDx)^2-G(1-\rho)/(qh)\right]
 &=(1-cp^T\nu)^2-(1-\rho)(1-c^2a)\\
 &\quad+\epsilon(1-\rho)(1+\|u\|^2/(qh)).
\end{split}                                                       \tag{15}
\]
The first line is nonnegative by Cauchy on $(cp,\sqrt{1-c^2a})$ and $(\nu,\sqrt{1-\|\nu\|^2})$. The second is positive since a one-label $u$ cannot give $Du=\mathbf1-cp>0$ at its occupied label. This works even with $\rho$ replaced on both sides by $\|\nu\|^2<1$. Thus the ball obstruction is automatic at the paired point. The binary support can only raise the left side of (15). A contradiction would need further graph information.

### Theorem 6 · PROVED · Two strict joint arc tests

Here $X$ denotes any nonnegative input for the fractional graph, $o=DX,\ i=D^TX,\ d=i-o,\ m=qo+X-(\sum X)\mathbf1$. On an arc $a\to b$ put
\[
 U_{ab}=\sum_j D_{aj}D_{bj}X_j,\qquad
 E_{ab}=\sum_j (F_D)_{bj}(1-D_{ja})X_j,\qquad
 s_{ab}=o_a+(q-4)o_b+U_{ab}-E_{ab}.
\]
Let $\mathcal S_D(X)$ be the sum of $D_{ab}X_aX_b s_{ab}$ and $\mathcal S_D^*(X)$ the corresponding sum with $s_{ab}+m_a-m_b$ in place of $s_{ab}$. Then
\[
 \mathcal S_D(X)=\sum X_j(d_j^2+i_jm_j),\qquad
 \mathcal S_D^*(X)=\sum X_j(d_j^2+o_jm_j).                         \tag{16}
\]
Indeed $E_{ab}=(F_DX)_b-i_a+\sum_jD_{ja}D_{jb}X_j$ by exclusion of a reverse arc and a directed triangle. The last sum and $U_{ab}$ count the same weighted transitive triples after summing on the arcs. Substitute $F_DX=(q-2)o-d-m$ and collect terms. This generalizes the equalizer specialization of [Turn 19, (2)](dag_turn19_uhp_datg.md).

Orient (11) so $b_1\ge b_2$. For this proof let
\[
\begin{gathered}
 t=\sqrt{1+qhc},\quad k=b_1/t\ge1,\quad K=1+k,\quad \ell=k-1,
 \quad e=q-1-t>0,\quad g=(1+t)/h,\\
 P=p,\quad Q=kp',\quad X=P+tQ=u,\quad Y=Q+tP=kv,\quad
 H=Q-P,\quad a=P+Q .
\end{gathered}
\]
Use primes for the reverse graph at $Y$. The two tests are
\[
 \mathcal S_D^*(u)+k^3\mathcal S_{D^T}^*(v)>
 \sum_j(X_jd_j^2+Y_j(d'_j)^2)                                      \tag{17}
\]
at every cutoff, and, for **binary** $D$ at three,
\[
 4(\mathcal S_D(u)+k^3\mathcal S_{D^T}(v))>
 \sum_j\big[X_j(2d_j+m_j)^2+Y_j(2d'_j+m'_j)^2\big].                 \tag{18}
\]

**Proof.** Multiply the two equations by $p,p'$ and cross-test them. The cross-tests give $b_2p^TDp=b_1(p')^TDp'$. The direct tests then give $b_2/b_1=(1-c\|p'\|^2)/(1-c\|p\|^2)$. Consequently
\[
 \sum H=\ell,\qquad c\sum aH=K\ell,\qquad K\ell^2\le c^2\sum aH^2 ,
\]
where the last inequality uses Cauchy and $\sum a=K$. Products under sums are coordinatewise. We have
\[
 o=1-cP,\quad o'=k-cQ,\quad
 m=e(1+gP)+t(H-\ell),\quad m'=e(k+gQ)-t(H-\ell).
\]
Here and below scalar constants added to vectors mean constant vectors. For a scalar $f$ define
$J(f)=\sum[X(1+fP)m+Y(k+fQ)m']$. Then
\[
\begin{split}
 J(f)&=e\sum[X(1+fP)(1+gP)+Y(k+fQ)(k+gQ)]\\
 &\quad+t\left[\frac{K(t-1)}2\|H\|^2-f\sum aH^2+
 K\left(1+\frac{f-(t+1)/2}{c}\right)\ell^2\right].               \tag{19}
\end{split}
\]
To expand, use $X(1+fP)-Y(k+fQ)=(t-1-fa)H-\ell Y$ and $2Y=(1+t)a-(t-1)H$. At $f=-c$ the bracket is at least $(t-1)\sum(K-ca)H^2/2\ge0$. The first line is positive. Now (16) gives (17).

For (18) let $q=3,\ f=(t-1)/3=c/(t+1)$. Every column has an entering arc since $D^Tv>0$. A binary entering arc gives $a_j\le X_j\le1$ by the row equation. Complete the square in (16) to get
\[
 4\mathcal S_D(X)=\sum X(2d+m)^2+\sum Xm(4o-m).
\]
Here $4o-m=t(K-a)+e(1+fP)$ and $4o'-m'=t(K-a)+e(k+fQ)$. The joint remainder is $t\sum(K-a)(Xm+Ym')+eJ(f)$. Its first term is nonnegative because
\[
\begin{split}
 Xm+Ym'&=e[X(1+gP)+Y(k+gQ)]+t(t-1)H(H-\ell),\\
 \sum(K-a)H(H-\ell)&=\sum(K-a)H^2+K\ell^2(1/c-1)\ge0 .
\end{split}
\]
For the second term set $z=(t+5)/6-c=(7+t-2t^2)/6>0$ for $1<t<2$. The bracket in (19) is at least
\[
 K(t-1)\|H\|^2/2-(f+cz)\sum aH^2\ge0,
\]
since $2/(t+1)-z=(t-1)^2(2t+5)/(6(t+1))\ge0$ and $f+cz\le3f=t-1$. Thus $J(f)>0$. Homogeneity gives the factors $k^3$ in both tests. $\square$

**Application at three.** In the binary case let $E_i=\sum_{j,k\in O_i}X_jX_kD_{jk}$ and $G_i=\sum_{j\in O_i,k\in F_i}X_jX_kF_{jk}$. For each row, direct partition into $O_i,I_i,F_i,\{i\}$ gives
\[
 \sum_{j\in O_i}X_j s_{ij}
 =\sum_{j\in O_i}X_j^2+3E_i-\sum_{j\in O_i}X_j o_j-G_i.           \tag{20}
\]
In fact the common-successor term contributes $E_i$ and gaps internal to $O_i$ contribute $o_i^2-\sum_{O_i}X_j^2-2E_i$ to the subtracted term. If the underlying graph is $K_4$-free, the graph on $O_i$ is triangle-free and $E_i\le o_i^2/4$. For completeness, under fixed mass maximize the weighted edge sum with least support. Two nonadjacent occupied labels can be merged to the endpoint with larger neighbor mass without loss. Thus the support is a clique of size at most two, proving the bound.

Use $X=u$ here, and use $v$ without rescaling for the reverse analogue. If $\max_j(u_j+cp_j)\le1/4$, the right side of (20) is at most $3(o_i^2-o_i)/4\le0$. Both orientations cannot satisfy these bounds by (18). In particular **some entry of $u$ or $v$ exceeds $1/8$** in the $K_4$-free case. Alternatively if the numbers of common successors and common predecessors on every arc are at most $r$, then $E_i\le r o_i\max_j X_j$ in each orientation. Equation (20) and $cp\le u$ force some entry of $u$ or $v$ above $1/(2+3r)$.

**BARRIER.** The sink argument for common neighborhoods at a constant outgoing score does not transfer unchanged. For a sink $b$ of $O_i\cap O_j$, its exits lie in $(O_j\setminus O_i)\cup(F_j\setminus I_i)$ by the return exclusions. Thus $s_{ij}\le o_i-o_b=c(p_b-p_i)$ for $X=u$. For an empty common set take $b=j$. The sum of these variable differences has no established sign here. Neither (17) nor (18) alone rules out unrestricted paired laws.

## 5. Offline replay and the remaining questions

Run from this directory with the existing offline environment.

~~~sh
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn25_trackA_lab.py
~~~

The lab imports previous modules read-only. Search and basis discovery use single-thread LPs. A strict exclusion requires a nonnegative combination of sign rows plus signed equalities with every coefficient negative. A weak exclusion requires a combination bounded coefficientwise by $-d$, with positive common scale. The original coordinates are nonnegative. Each accepted certificate is multiplied out with integers. Exact basis recovery is used if rounding is insufficient. Before each implication the lab also reconstructs a rational column with strict deficit and checks every sign and equality. Floating LP statuses alone never justify an exclusion.

### PROVED · Finite conditioning results

Entries are ordered graph/problem trials with possible repetition. Each cell gives **tested / admitted a deficient capped column before conditioning / maximum number of implications used**. All terminal exclusions were verified. The caps and $d\ge0$ are present from the start here. A deficient capped column is in particular a strict witness against the bare bound. The converse was not assumed.

| Construction | $Q$, three | $V$, three | $Q$, four | $V$, four | $Q$, five | $V$, five |
|---|---:|---:|---:|---:|---:|---:|
| Blocks | 1040 / 327 / 3 | 1040 / 200 / 6 | 800 / 4 / 1 | 800 / 0 / 0 | 758 / 0 / 0 | 758 / 0 / 0 |
| Mixtures | 722 / 52 / 13 | 722 / 12 / 4 | 311 / 0 / 0 | 311 / 0 / 0 | 305 / 0 / 0 | 305 / 0 / 0 |
| Adaptive | 1514 / 1338 / 19 | 1443 / 978 / 6 | 998 / 911 / 19 | 975 / 536 / 3 | 984 / 888 / 19 | 813 / 374 / 4 |

The two fixed generators use random transitive or cyclic substitutions in tight intervals, saturated cycle blocks, repeated Relax14 copies, their perturbations and missing interval arcs. The replay retains orders at most 72. The adaptive generator starts from Relax14 at three and from transitive blocks on a return cycle at each cutoff. At a low column it minimizes each offending slack separately, scoring the resulting minima with weights proportional to $y_i s_i$. Deletion, resaturation and mutation move toward smaller scores with occasional exploratory moves. Its visited-state filter is local to each problem and cutoff. This targets the simultaneous availability of many zero faces.

There were 7,432 covering tests and 7,167 threshold tests. Of these 3,520 and 2,100 respectively had an exact strict first-column witness. All 14,599 tests were excluded by the linear rule, so none required a PSD test. Implication lengths describe this pivot order only. No enumeration of all graphs is claimed.

### Other exact checks

* The terminal census is computed by induced reachability. The new family uses $k=q+1,\ldots,q+9$ with ten integer weight tests per graph, in addition to the graph-theoretic checks. The incidence family uses $4\le k\le14$. The token family uses widths one through four and checks both sides of the double-packing optimum.
* Thirty rational signed faces at cutoffs three through eight test (6)–(9), the inverse formula, congruences, the two-price identity and the deletion expansion. Only the six-label control is used as a positive one-slack example. The other signed solves test algebra without asserting positivity or stationarity as constrained minima.
* The 97 named fractional-support exclusions comprise 59, 15, 13, 7, 2 and 1 inputs at $q=3,4,5,6,7,10$ respectively. The other 648 comprise 228, 216 and 204 at $q=3,4,5$, with orders $q+1$ through 22. These include interval supports, transitive substitutions and random saturations. Every box is tested in both orientations. The arc identities are checked on integer weights with binary and rationally thinned arcs. The lab checks the key polynomial expansions in (15)–(19) symbolically. The universal inequalities follow from the proofs, independently of sampling.

**OPEN.** The uncharged-pair criterion leaves genuine overlapping controls unresolved for radius one. The exact fixed-point criterion has neither a legal witness nor a universal alternative. For $Q$, a single slack still permits signed directions beyond the transitive-clique problem. For paired laws, (18) requires a strictly positive aggregate excess, but the variable sink differences in (20) have not been controlled in general. These are the remaining gaps to unrestricted closure.

