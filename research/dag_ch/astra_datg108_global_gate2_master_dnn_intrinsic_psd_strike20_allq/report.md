# DATG 108 · The cost of looking only forward

### Direct all-$q$ CH closure strike 20 · Gate 2

**Abstract.** The diameter-four conjecture B3 is false for every $q\ge5$. Its proposed four-petal test graph passes. The obstruction needs a different junction. Affine lines feed points, the points merge, and a row supported in the prescribed forward ball cannot evade a simultaneous score floor. A signed coordinate for each pair of parallel classes makes the separating matrix doubly nonnegative. The unrestricted denominator of this very matrix is zero. In fact all the positive-indegree junctions in B3 pass even the unrestricted linear test.

Two constructions reach past junctions. One couples a fractional cover to a fractional packing by squares of differences. It proves Gate 2 for **every sinkless graph in which no arc has an alternative walk of length $2,\ldots,s+1$**, including graphs with sources. It also gives a first-order gain under a bounded coloring condition with no local walk-selection assumption. The second construction changes which vertices carry the initial mass of a forward walk. It allows inserted groups with arbitrary additional exits and gives a positive definite penalty on branching strongly connected cores. On strong prime examples the pure twin optimum is exactly $L_q<1$, whereas even the forward DNN optimum is **strictly greater than one**. The uniform law and the full residual test (1.11) fail there.

A further reduction preserves the three universal infima on strong primes of arbitrarily high connectivity without cycle covers. The unrestricted universal Gate 2 problem, its universal first-order constant, and CH remain open in this work. All proofs below are mathematical. There is no Lean claim.

## 1. Programs, conventions and provenance

All digraphs are finite, simple, nonempty and free of positive closed walks of length at most $q\ge2$. This is equivalent to the cycle prohibition by taking a shortest closed subwalk. Unless stated otherwise there are no sinks. Use tail rows, $O(i)$ and $I(i)$ for the two open stars, $A$ for adjacency, $M=I+qA$, $g=q+1$, $r=\lfloor q/2\rfloor$, $s=\lceil q/2\rceil$. Write $H_j$ for positive reach through $j$ steps, $H_0=0$, and $\operatorname{Sym} X=(X+X^\top)/2$. Put
\[
 \Omega=\operatorname{Sym}{\bf1}[I+H_s+H_r^\top>0],\quad
 S=\operatorname{Sym}{\bf1}[I+H_s+H_r^\top+AA^\top+A^\top A>0],
 \qquad \Gamma=S-\Omega .
\]
Each Boolean union precedes averaging. A twin pair has a common predecessor or a common successor. For allowed sets $E_i$ the primal at level $c$ is
\[
 Q\ge0,\quad Q{\bf1}=c{\bf1},\quad \operatorname{supp} Q_{i:}\subseteq E_i,
 \qquad K=K^\top\succeq0,\qquad \operatorname{Sym}(QM)+K\le S.       \tag{1}
\]
All other inequalities are entrywise. The doubled penalty is $2K$. Write $c_D,c_F,c_P$ for the maxima with all rows, forward rows $E_i=\{i\}\cup H_{s-1}(i)$, and all rows with $K=0$, respectively. Gate 2 asks for $c_D\ge1$. Compactness follows from $0\le K_{ii}\le1$, $|K_{ij}|\le1$ and $QM\ge Q$. Levels can be decreased by scaling.

For symmetric $Y\ge0$ put $d_i^E(Y)=\min_{j\in E_i}(MY_{i:}^\top)_j$ and $D_E=\sum_i d_i^E$. Then (1) holds exactly when
\[
                  \langle S,Y\rangle\ge cD_E(Y)
                 \quad\text{for every }Y\ge0,\ Y\succeq0.          \tag{2}
\]
For the pure program delete the PSD restriction on $Y$. Indeed the compact image of the row simplices plus the PSD and nonnegative cones is closed. A converging sum of the two cone terms bounds their diagonals, hence the PSD term by its two-by-two minors, hence both terms. Strict separation tests the two cones by nonnegative entries and rank-one squares, and minimization over the compact image is independent by row. The converse is direct pairing. Strict separation can always be made rational by perturbing first toward $I+J$ and then approximating. Here $J={\bf1}{\bf1}^\top$.

For $x\ge0$, level one implies
\[
 ({\bf1}^\top x)\min Mx\le x^\top QMx\le x^\top Sx\le({\bf1}^\top x)^2 .
\]
The uniform input yields $1+q\delta^+\le n$. For a positive probability $x$, equality $\min Mx=1$ holds exactly when $S=J$, the entry slack in (1) vanishes, $Kx=0$, and every column used by $Q$ minimizes $Mx$. For the analogous equality with $x^\top Sx$ omit $S=J$. These follow by taking the successive nonnegative differences. Under forward row minima use minimization separately in each allowed set.

**Starting points.** The normalization and (2) are [99, D and F1](../astra_datg99_bare_omega_and_allq_master_dnn_spectral_sdp_strike12_allq/report.md). The recurrence comes from [102, §§2–3](../astra_datg102_uniftwinq_gbar_fredholm_strike15_allq/report.md). The experiment and inverse question are [104, B3, §§9–10](../astra_datg104_strategic_datg_lead_generation_and_next_frontiers_allq/report.md). The cut estimates and comparator are [105, §§1.2–1.8](../astra_datg105_cut_convolution_bare_omega_abelian3_and_ball_growth_strike17_allq/report.md). Two older overlaps matter. The predecessor formula is already present in [Wave 16 S2, §3.2](../wave16_s2_allq_master_dnn_gram_bessel/report.md) and in the unmarked core of [W2.1, §3](../astra_w2_1_master_dnn_signed_contrasts_allq/report.md). The undeformed branching test is anticipated by [W3.4, §6](../astra_w3_4_master_dnn_dense_tt_and_bare_allq/report.md). Neither is counted here as a new general principle.

### 1.1. The walk budget

Set $t_j=1+[2j\le q]$ for $1\le j\le s$ and
\[
 p_s=0,\qquad qp_{j-1}=t_j-p_j,\quad \alpha=1-p_0,\quad
 b=\alpha/g,\quad \gamma=qb,\quad L_q=1-b.                       \tag{3}
\]
Backward induction gives $0\le p_j\le2/q$, and summation gives $\sum_{j<s}p_j=L_q$, $p_0+b=1-\gamma$. For $q>2$, $p_1\ge1/q>b$ and $b>0$. At two, $p_0=1,b=0$ and $Q=I,K=0$ works universally. The numbers $u_j=(1-(-1/q)^j)/g$ solve $u_0=0,\ u_{j-1}+qu_j=1$, so $\sum t_j u_j=L_q$ by (3).

Call a graph *shortcut-free through $s+1$* if no arc has an alternative walk of length $2$ through $s+1$. Equivalently, distinct successors of one vertex are incomparable by positive reach through $s$, and the same equivalence holds for predecessors. To see this, remove the first or last edge of the alternative walk. Short returns exclude coincidences. In a junction representation $a_i\ne b_i$, $b_i=a_j$ on transitions and the multigraph of arcs $a_i\to b_i$ is $q$-free. An alternative walk repeats the junction of the direct transition after at most $s$ positive steps. Thus all such graphs satisfy the condition regardless of the bipartite diameters.

Choose a walk $i=i_0,\ldots,i_{s-1}$ and put $R_i=\sum_{j<s}p_j e_{i_j}^\top$. The sets $O(i_j)$ are disjoint in a shortcut-free graph. An overlap would give a shortcut or short return. In $RM$ the noncentral hit at step $j$ is at most $qp_{j-1}+p_j=t_j$. Two opposed hits require odd $q$ and both lengths $s$, in which case both Boolean directions hold. A single hit of length $j$ has doubled budget at least $t_j$. Consequently
\[
                  \operatorname{Sym}(RM)\le \Omega-\alpha I.       \tag{4}
\]
This uses no compatibility between the chosen walks. A useful variant chooses $i_j$ independently as a sink in the induced graph on $H_j(i)$ for each $1\le j<s$. If these sinks exist, each is at exact depth $j$ and sends only to depth $j+1$, by sinklessness and freeness. The same bound follows since even a direct mass landing outside the preceding chosen exit set fits the shell budget.

### 1.2. Positive indegree already solves the unrestricted junction question

Choose a predecessor $f(i)$ at every vertex of a shortcut-free graph. Set $a=qb/(q-1)$ and use
\[
                 Q_i=R_i-(a/q)e_i^\top+a e_{f(i)}^\top,\quad K=0.
\]
These rows sum to one and are nonnegative since $p_0\ge1/q$ and $a\le1$. The diagonal is $p_0-a/q+qa=1$. Direct hits on arcs decrease by $a$, enough for the opposite direct predecessor mass. Every other new hit goes to a sibling and costs $qa\le1$ per direction, since $q^2 b\le q-1$ by $p_0\ge1/q$. There is no short reach on such pairs. This proves unrestricted passage at arbitrary diameter. A construction allowing sources follows in §3.

## 2. The exact change at diameter four

**Theorem 1.** For $s\le2$ all sinkless junctions pass forward. For every $q\ge5$ and every prescribed integer $d\ge4$ there is a strong graph with positive degrees whose distinguished junction has diameter $d$, all other junctions have diameter at most two, and
\[
                             c_F<1\le c_P\le c_D .
\]
The bipartite joins are connected. The four-$g$-cycle test from B3 and its arbitrary-petal extension pass forward for every cutoff.

For $s=2$ choose one successor per vertex, with selection matrix $F$. Take $Q=2I/q+(1-2/q)F$, $K=(1-2/q)(I-F)(I-F)^\top/2$. In doubled budget the direct extra selection cancels against the negative cross terms, the two-step cost is $q-2=t_2$, and positive collisions occur only on short-incomparable twin pairs. The diagonal is one. This is the short instance of W3.4's walk squares. The other positive assertion is proved in §4.

For comparison, at diameter at most three the same-side vertices of each connected bipartite join are at distance at most two and hence share a neighbor. The original #104 formula takes $Q=R+bI$ and $K$ equal to $\gamma/2$ times the Gram of $e_{b_i}-e_{a_i}$. Its diagonal is $\gamma$, the inner product on an arc is $-\gamma/2$ after scaling, and a positive off-diagonal entry requires a shared endpoint of the same kind. Such pairs have no short reach by multigraph freeness, and the common neighbor supplies a full unit. This pays the $\gamma A$ in $QM$ and proves the diameter-three baseline for positive degrees. Two opposite entering petals of the eight-cycle join break this particular formula by requiring a positive charge at zero budget.

### 2.1. A graph with an affine incidence junction

Fix a prime $k>40q^3$ and take the affine plane over $\mathbb F_k$ with $n_0=k^2$ points and $m=k(k+1)$ lines, including vertical lines. Layer zero consists of the lines and layer one of the points. Use incidence as transitions from lines to points. Every point goes to $z_2$, then follow the singleton layers $z_2,\ldots,z_s$. Return from $z_s$ to each line by its own path, with one private vertex in each layer $s+1,\ldots,q+1$. Thus the period of the displayed layers is **$q+2$**. In particular even at odd $q$ no reverse reach through $s$ supplements a pair at distance $s$ in the first block.

For diameter four this suffices. Distinct points determine one line, transverse lines meet once, and parallel distinct lines have distance four. A point has eccentricity three. For $d>4$ attach an undirected pendant path of length $d-3$ to a point of the incidence graph. Its new vertices alternate between new lines and new points, and all incidences still run from the left to the right. Give all new lines private return paths and send all new points to $z_2$. The diameter is exactly $d$. The resulting digraph is strong because every vertex can get to $z_s$ and every vertex is reached from it.

To realize the junctions, give a separate label to each connected component of each bipartite join, including separate labels for the isolated matching edges along the return paths. A vertex has the preceding and following component as its two endpoints. Every multigraph step advances one layer, proving freeness. The joins outside the incidence graph are stars or single edges.

### 2.2. Rational Gram factors and both minima

Put $\eta=1/16,\ X=2k\eta^2,\ c_1=1$ and
\[
 c_2=1+(2\eta-1/k)/q,\qquad c_j=1+(2\eta-c_{j-1})/q\quad(3\le j\le s).
                                                                    \tag{5}
\]
Use one orthonormal coordinate per old point and one per unordered pair of distinct parallel classes. Write $h_a$ for the signed incidence vector of class $a$ on the edges of the complete graph of the $k+1$ classes, oriented by any total order. It has squared norm $k$ and $h_a\cdot h_b=-1$ for $a\ne b$. The following are the **rows** of a rational $V$.
\[
 v_L=\eta({\bf1}_L,h_{\mathrm{class}(L)}),\quad
 v_P=(e_P,0),\quad v_{z_j}=c_j({\bf1},0).
\]
All private and pendant vertices have vector zero. Set $Y=VV^\top$. Line-line entries are $X$ on the diagonal, $k\eta^2$ on distinct parallels, zero on transverse pairs. Line-point entries are $\eta$ on incidences and zero otherwise. Point-point entries are Kronecker deltas. Against $z_j$ the line and point products are $k\eta c_j,c_j$, and $Y_{z_i z_j}=n_0c_i c_j$. This exhausts every entry and certifies both cones. The rank is exactly $k^2+k$. The points span the first $k^2$ coordinates, and subtracting those components from the line vectors leaves the class contrasts. Their Gram is $(k+1)I-J$ before scaling, of rank $k$. Only the positive parallel products are hidden in the line layer. Parallel lines have private predecessors and disjoint exits, and there is no short same-layer reach.

For an old line root the eligible scores are precisely
\[
 X+qk\eta,\quad \eta+qk\eta c_2,\quad
 k\eta(c_j+qc_{j+1})\quad(2\le j<s).
\]
They all equal $D=X+qk\eta$. The line sees no new point. At an old point the scores are $1+qc_2$, $c_j+qc_{j+1}$ for $2\le j<s$, and $c_s$, with minimum $c_s$. Indeed $1-1/q\le c_j<2$ follows by induction. Every singleton root sees the first private vertex within $s-1$ steps, with a zero successor. All remaining roots have zero vector. The same private vertex is an unrestricted zero-score choice for **every** root. Hence
\[
 \begin{split}
 D_{\rm all}&=0,\qquad D_{\rm fwd}=mD+n_0c_s,\\
 \langle S,Y\rangle
  &=m\left(X+k\eta\sum_{j=1}^s t_j c_j\right)
        +n_0\left(\sum_{j=1}^s c_j\right)^2.                       \tag{6}
 \end{split}
\]
The last square counts the full positive block of points and singletons. Its span in layers is $s-1\le r$. Line to later-layer products use the doubled directional prices, and all surviving same-layer line costs are diagonal.

For $j\ge3$, $1-c_j\ge27/(40q)$, whereas $1-c_2\ge-1/(8q)$. The saving per line is at least
\[
 \frac{k\eta}{q}\left((q-4)\frac{27}{40}-\frac14\right)
                  \ge \frac{k}{40q}.
\]
The square in (6) is at most $q^2$ since $1+2(s-1)\le q$. Thus $D_{\rm fwd}-\langle S,Y\rangle>0$. This refutes B3 with a rational sum of rank-one squares, while §1.2 proves unrestricted linear passage on the identical graph.

**Sharp first-order loss.** At each fixed diameter $d\ge4$ the infimum of $c_F$ over these positive-degree junction graphs has $q(c_F^{\inf}-1)\to-1$. The lower bound follows from (4) and $qb\to1$. In (5) first allow any rational $0<\eta\le1/16$, let the prime tend to infinity at fixed $q$, then send $\eta$ to zero. The normalized line denominator tends to $q$, the cost to $\sum t_j c_j$ with $c_1=c_2=1,\ c_j=1-c_{j-1}/q$ thereafter. The square term divided by $mk\eta$ disappears in the first limit. The total saving lies between $(q-4)(1-1/q)/q$ and $(q-4)/q$. Equation (2) supplies the upper bound. Thus arbitrarily high PSD rank cannot repair this restriction even to first order.

## 3. A global construction from fractional incidence

### 3.1. An identity with independent choices on the two sides

For a column $v$ write $[v]=vv^\top$. In a sinkless graph solve the ordinary fractional packing and covering pair
\[
 \tau=\max\{{\bf1}^\top\lambda:A^\top\lambda\le{\bf1},\ \lambda\ge0\}
     =\min\{{\bf1}^\top\mu:A\mu\ge{\bf1},\ \mu\ge0\}.
\]
These are finite rational linear programs with feasible bounded optima. Equality follows from finite LP duality, or by normalizing both sides in the minimax game of $A$ and taking the reciprocal of its positive value. Rational optima follow by selecting vertices. Write $a_i=(A\mu)_i$, $h_j(i)=A_{ij}/a_i$, $w_k={\bf1}_{O(k)}$. Then $\sum\mu_jh_j={\bf1}$. More generally use **any** columns $0\le h_j\le{\bf1}$ with this partition identity, weights $\mu$ of total $\tau$, and any packing of the same total. The cover index set need not be the vertex set.

Let $T={\bf1}\lambda^\top/\tau$. For a residual row mass $u\ge0$ set
\[
 K_u=\frac{u}{2\tau}\sum_{j,k}\mu_j\lambda_k
        \big([h_j-e_k]+q[h_j-w_k]\big).
\]
Expanding the squares gives the exact identity
\[
 \operatorname{Sym}(uTM)+K_u
   =\frac u2\left(g\sum_j\mu_j[h_j]
                +\operatorname{diag}\lambda+q\sum_k\lambda_k[w_k]\right).
                                                                    \tag{7}
\]
The first sum before its scalar multiplier is at most one entrywise by the partition identity and $h_j\le1$. The last sum before its multiplier is at most one by packing, and $\lambda_k\le1$ by sinklessness. In particular the right side is bounded by $ug$ entrywise. Its off-diagonal support consists only of pairs within a cover set or a packed exit set. The residual can use rows at arbitrary distance. The negative products in the displayed Gram cancel every remote term exactly.

**Theorem 2 (incidence construction A).** On every sinkless shortcut-free graph, $Q=R+bT,\ K=K_b$ proves Gate 2. In particular the infimum of $c_D$ on this class is exactly one at every cutoff.

Indeed the ordinary cover columns are supported in predecessor stars. All the possible off-diagonal pairs in (7) are twins outside both short reaches, so $\Gamma=1$ there. The diagonal costs at most $bg=\alpha$. Apply (4). The directed $g$-cycle gives the reverse bound by pairing with $J$. This resolves the source case without a selected parent, even when a branch has no pair of children with disjoint exits and the junction incidence has unbounded diameter. The argument needs no junction labels or cycle cover.

**Positive equality.** If a vertex has two exits or two entrances there is a twin pair off short reach, with strict slack since $\alpha<1$. Otherwise sinklessness and counting give a disjoint union of cycles. Equality $x^\top Sx=({\bf1}^\top x)\min Mx$ for a strictly positive vector forces all scores equal by $R_{ii}>0$. The unique values on the cycles are the same constant, since deviations from the constant are multiplied by $-1/q$ along each edge. Conversely constant weights on such a union give equality by counting the $g$ units of mask in each row. Equality for a positive probability at game value one requires just one cycle of length $g$.

### 3.2. A first-order gain allowing short comparable twins

**Theorem 3.** Fix an integer $l\ge1$. Suppose a fractional optimal pair can be chosen such that each $I(j)$ used by $\mu$ and each $O(k)$ used by $\lambda$ can be partitioned into at most $l$ sets of vertices pairwise incomparable by reach through $s$ in either direction. For $q\ge(10^4 l)^4$,
\[
             c_D\ \ge\ 1-\frac{1+1/(4l)}q+
                     \frac{1-2/q}{l(q+1)}
                  \ \ge\ 1-\frac{1-1/(2l)}q .                      \tag{8}
\]
There is no condition on other stars, prefix structure, or total degrees. For instance a bound $l$ on the chromatic numbers of the undirected short-comparability graphs inside all individual stars suffices. The assertion for $l>1$ allows transitive triangles. It is a class bound. The parameter can grow without bound, even in transitive subgraphs of free graphs.

**Proof of the matrix step.** Split each $h_j$ into the $l$ color restrictions, padding by zeros. Replace it in (7)'s Gram formula by $l$ times a uniformly selected piece. Independently do the same for $w_k$, leaving $e_k$ alone. Here and below a finite expectation means the corresponding rational sum of Gram columns with their weights. The means are unchanged. Each second moment becomes $l$ times the sum of the piece squares. Thus the right side is now bounded by $ugl$ on the diagonal and supported off it on pairs with $\Gamma=1$, with the same bound. Take $u=(1-2/q)/(lg)$.

We need rows of mass $a=1-(1+1/(4l))/q$ with product bounded by $2I/q+H_r+H_s$. The next lemma gives this directly. At root $o$, apply it to a nonnegative column with score floor $D=\min Mx$ after replacing $x_o$ by zero and adding $x_o/q$ to one successor. The row at $o$ keeps its score and no other demanded row can use $o$ by freeness. Scaling and summing both horizons gives
\[
          2x_o/q+x(H_r(o))+x(H_s(o))\ge a D.
\]
Separation of the scaled row hull from the downward box of the stated budget now gives the desired row, since a separating normal must be nonnegative. The data are rational, so these rows may be taken rational. Symmetrizing uses $\operatorname{Sym}(H_r+H_s)=\Omega-I$ by freeness. Add $uT$ and the colored squares. This proves (8), where the last inequality uses $(q-2)/(q+1)\ge3/4$.

### 3.3. The local estimate used in (8)

Here is a self-contained version of the two counts of 105 with loose constants. Use the same $q,l,a$ as in (8). Write $B_i=H_i(o)$, $S_i=B_i\setminus B_{i-1}$, $z_i=x(B_i)$ and $s_i=x(S_i)$. If $x\ge0,\ x_o=0$ and scores at depths $0,\ldots,t-1$ are at least $q$, then
\[
                       z_t\ge at\qquad (1\le t\le s).             \tag{9}
\]
For this lemma allow sinks. Induct on order, choosing the first failing $t$ on that order. On a proper induced subgraph, at horizon $h\le r$ and local floor $D\ge0$, transfer as above gives
\[
        x_v/q+x(H_h(v))\ge ahD/q
\]
at a nonsink. At a sink use only the consequences $x_v+x(H_h(v))\ge ahD/q$ and $x_v+2x(H_h(v))\ge2ahD/q$, which hold since $x_v\ge D$ and $2h\le q$. These arguments also start the induction. The first shell has mass at least one, so $t\ge2$.

Let $i=t-1,\ m=i-1,\ P=B_m,\ L=S_i,\ X=z_m,\ V=s_i,\ d=q(1-s_{i+1})$. In $G=D_{\rm graph}[B_i]$ the score floor on $P$ is $q$ and on $L$ at least $d$. Indeed exits advance at most one layer and cannot return to the original root. First failure gives
\[
 d>1+1/(4l),\quad X-am<2,\quad V<2a-1+d/q,\quad V<2,\quad X<q/2+1 .
\]

For $m\ge1$ there is a point $z\in P$ such that the mass of vertices in $P$ **not** reaching $z$ positively inside $P$ through $r$ steps, including $z$ itself, is at most $B=3\sqrt q$. Here are the details. Split the mass of $P$ in increasing shell order into early mass $y$ and late mass $J=X-y$, splitting a single atom if necessary. If $X\le B/2$ take any $z$. Otherwise take $J=B/2$. For a vertex in shell $b$ the sum of its mass divided by $q$ and its open $r$-reach mass in $P$ is at least $a(m-b)$ by the proper-subgraph estimate through $m-b$. For $b<m$ a sink would need weight at least $q>X$. For $b=m$ use zero. Integrating over the early mass, ending in shell $w$, gives at least
\[
 a(m-w)y+a\sum_{b<w}z_b
 \ge a(m-w)y+a^2 w(w-1)/2
 \ge (m-1/2)ay-y^2/2-a^2/8 .
\]
The last inequality completes a square. For early weights $e_v$ the early-early contribution including the diagonal is at most
$y^2/2+\sum_v(e_v x_v/q-e_v^2/2)\le y^2/2+X^2/(2q^2)$, since opposed reaches through $r$ are impossible. The missing early-to-late product mass is therefore at most $y(X-am+a/2)+a^2/8+X^2/(2q^2)<B^2/4$. Averaging over late targets proves the assertion, counting all late mass as exceptional.

Any walk from $z$ in $G$ through $r$ steps can visit in $P$ only this exceptional mass, by the return prohibition. The closed estimate in $G$ gives $d/q\le(B+V)/(ar)$. For $m=0$ use any vertex of $L$ and $B=0$. In particular $d/q\le1/(100l)$. Put $h=\lceil q/(100l)\rceil,\ k'=r-2h$ and $R'=1-B/(ah)$. The assumed cutoff gives $R'\ge1-1/(100l)$ and $2ak'/q\ge1-1/(16l)$ by substitution.

For $m\ge1$ let $T$ be the part of $L$ hit from $z$ inside $G$ by time $h$, with mass $W$. In $P$ the local floor from $z$ through the demanded depths is at least $q(1-W)$, so $W\ge R'$ by the closed estimate and the exceptional mass bound. If $W>1$ this is automatic. For $v\in T$ reaching $c\in P$ inside $G$ within $k'$ steps, the closed $h$-ball at $c$ in $P$ still costs at most $B$ because $2h+k'=r$. The same argument finds at least $R'$ mass in $L$ reachable from $c$ in $G$ by time $h$. Thus $v$ sees that much by positive reach through $r$. Otherwise the floor $d$ is intact inside $L$ through depths $<k'$ from $v$. In either case
\[
       x_v+2x(L\cap H_r^G(v))\ge\min(2R',2ak'd/q).
\]
For $m=0$ take $T=L$, with only the second bound needed. Integrate against masses on $T$. The upper count is $W^2+2W(V-W)$ by freeness, and $W>0$. Hence the minimum is at most $2V-W\le 1+3/(100l)$. Both entries exceed this since $(1-1/(16l))(1+1/(4l))>1+3/(100l)$. This contradiction proves (9).

The parameter $l$ controls actual overlaps in the mask. Applying the uncolored formula to a comparable twin pair after consuming its entire reach budget would double count it. This is the unresolved point in passing from (8) to a bound uniform over all graphs.

## 4. Rerouting the initial mass and separating the two supports

### 4.1. An insertion operation

Begin with a sinkless shortcut-free core $C$. Mark any vertices $y$ with a unique successor $v_y$ in $C$. At each mark insert a nonempty disjoint set $W_y$ with a representative $o_y$. Retain all core arcs and impose the following conditions.

* The only arcs from the core to $W_y$ start at $y$, and $y\to o_y$ is present.
* Every member of $W_y$ points to $v_y$. The only exit of $o_y$ is $v_y$. Every other member points to $o_y$.
* Other arcs out of nonrepresentatives are arbitrary subject to freeness and the preceding conditions.

These are tests on the actual graph. For example a single insertion with only the two new arcs $y\to o_y\to v_y$ preserves freeness automatically by shortening. Even this smallest insertion forbids **any** junction labeling. The arcs $y\to o_y,\ y\to v_y,\ o_y\to v_y$ force $a_{o_y}=b_{o_y}$. This also excludes line digraphs.

Write $\rho(i)=y$ on $W_y$ and $\rho(i)=i$ on the core. For each root take the core walk from $\rho(i)$, with identical choices allowed on a fiber. Make the initial atom of (3) land on $o_y$ whenever $\rho(i)=y$ is marked. Leave all later atoms at their core vertices. Call the resulting matrix $R'$.

**Budget check.** Apart from the initial atom, the old hits from a marked fiber start at $v_y$, reached directly from every member. There is one possible extra set of columns per later walk position. When a selected core vertex at time $j\ge1$ is a mark $z$, its extra exits in $W_z$ receive $qp_j$ apiece. No other selected vertex can contribute to these columns. The walk cannot revisit its starting mark. Such extra exits have paths of length $j+1$ from the actual root. More precisely for a root in $W_y$, a hit at another group projects to a core path from $y$ ending at the other mark, followed by an extra step. A core root hitting $W_y$ likewise must pass through $y$. Thus outside each $\{y\}\cup W_y$ the old directional check applies. Inside this set the only hit is the initial atom $p_0$ at the representative in each row. Distinct members share $v_y$. Diagonal costs are at most $p_0$, and the sole nonzero off-diagonal symmetrized costs inside the set are $p_0/2$. In particular $R'$ alone proves pure level $L_q$.

**A with insertions.** Use the core packing and cover of §3. In the cover duplicate each marked coordinate throughout its inserted group, keeping the original coordinate too. Move packed row weight from each mark to its representative. All packed exit sets remain exactly what they were in the core, so packing is preserved. Use (7) on the actual graph with these data and $u=b$. For a core cover pair, two vertices sharing a successor cannot see each other by a short core walk. After duplication the same statement holds for the hits just described between distinct fibers, since hitting an inserted group requires hitting its mark first. These pairs are full by the original common successor, retained also by every duplicate. Packed exit pairs are core siblings with no core hit between them. Inside a marked fiber the extra budget required is at most $\alpha$, which fits with $p_0$. This proves unrestricted Gate 2 for the whole operation, even with overlapping incidences and arbitrary additional exits from the nonrepresentatives. A mark has diagonal cost at most $\alpha<1$ after rerouting, hence positive equality is impossible.

### 4.2. Construction B, a forward square with slack at branches

The next construction has no optimization step and uses only one coordinate per vertex. On the core choose the walks used above. At every vertex $i$ with at least two exits require a second child $z_i\ne i_1$ such that
\[
                   O_C(z_i)\cap\bigcup_{0\le j<s}O_C(i_j)
                           =\varnothing .                        \tag{10}
\]
Use $q>2$. For each actual root let $F_i=e_{v}^\top$ when $\rho(i)$ has the unique core successor $v$, and $F_i=0$ otherwise. Start with $R'$. At the first kind of root add $b$ at its initial atom. At the second kind add $b$ at $z_i$. Put
\[
                        K=\frac{\gamma}{2}(I-F)(I-F)^\top .        \tag{11}
\]
This gives forward support. The rerouted initial vertex is at distance at most one, and the later core positions are at their original walk lengths or closer.

At a deterministic row the additional adjacency hit $\gamma$ at $v$ is canceled in doubled budget by $-\gamma F$. The initial mass becomes $p_0+b=1-\gamma$. At a branch the extra direct $b$ at $z_i$ fits since the first hit there was only $qp_0=2-p_1$. Its exit hits have cost $\gamma<1$ at distance two, disjoint from the other hits by (10). This remains true for inserted columns since only their own mark can send to them and the alternative child is off the chosen walk. The diagonal of $K$ is $\gamma$ at a deterministic row, $\gamma/2$ at a branch. The only positive off-diagonal products come from two deterministic rows having the same core successor. Distinct original such rows have no short core reach between them. Their copies have no hits across fibers by the preceding projection check. Within a marked fiber a pair costs at most $(1-\gamma)/2+\gamma/2$ in the half convention. This proves (1). The new feature is the use of a different initial vertex on a whole set of rows while continuing to use the original marked vertex at later times. Treating all occurrences as interchangeable would change the incoming columns.

One can weaken the core hypothesis for (11). It suffices to check disjointness of the chosen exit sets along each walk, (10), and absence of short hits between distinct deterministic core vertices with the same successor, including the projected paths to their copies. The proof uses no other part of shortcut exclusion. The simpler structural versions A and B used below refer to the stated shortcut-free core and the permitted insertions.

**Strict improvement.** If the partial function $F$ has no directed cycle then
\[
              c_F\ge 1+\frac{\gamma}{4n^3 q}.                    \tag{12}
\]
In particular this holds on a strong core with a branching vertex, since any cycle consisting of deterministic vertices would be closed to exits. Inserted vertices have no incoming $F$-edge. Write $B=I-F$, $D=B^{-1}=\sum_{j=0}^{n-1}F^j$. Its entries are zero or one. For $W=QM$ take $\epsilon=\gamma/(4n^3q)$ and replace $Q,K$ by $(1+\epsilon)Q,K-\epsilon\operatorname{Sym}W$. The total left side is unchanged. The new penalty is
\[
          B\left(\tfrac{\gamma}{2}I-
             \epsilon\operatorname{Sym}(DWD^\top)\right)B^\top .
\]
Every entry of $W$ is at most $q$, so the inner matrix has positive row sums and nonpositive off-diagonals. Its exact rational decomposition uses a square $[e_i-e_j]$ of weight minus each off-diagonal entry for $i<j$ and $[e_i]$ of weight the row sum. This proves the claim without any eigenvalue computation. At level one in (11) every branch has strict diagonal slack, and every mark also has strict slack. In the remaining case the core is functional, and multiple predecessors give a strict off-diagonal twin slack. This leaves exactly the equality cycles of §3.1.

**Petals.** Take any number of directed $g$-cycles in the underlying multigraph sharing only their common junction. At that junction use any permitted continuations with nonempty rows. At a branching entrance take one outgoing petal for the walk and any other for $z_i$. The second arcs of distinct petals are private, and the selected walk cannot come back around within $s$ steps. Thus (10) holds, independently of how many petals there are or how the joins overlap. This proves the positive part of Theorem 1, including the $C_8$ in B3. Opposite entrances have zero budget there. Both rows are branches, so (11) of this chapter has zero in that position. On the strong four-petal example (12) even gives strict passage for $q>2$.

### 4.3. Composition and its limits

Here is a further exact operation usable with either construction. For a base $C$ replace vertices by nonempty free blocks and use arbitrary subjoins on base arcs. Write $U$ for membership and $P$ for a matrix of probability rows confined to the respective blocks. Suppose each row has internal column loads at most one under its block score matrix, and $S_{\rm new}\ge U S_C U^\top$. Then
\[
              Q'=UQP,\qquad K'=UKU^\top                         \tag{13}
\]
works at the same unrestricted level, since $PM_{\rm new}\le M_C U^\top$. Projection discards internal steps of a crossing walk, proving freeness. These tests compose by multiplying the corresponding matrices. For incomplete joins the visibility test can be checked by demanding a common neighbor within each block pair requiring twins, and lifts of the prescribed short reaches, with the two halves checked separately. The exact test is the displayed entrywise comparison. Reachability of selected rows must be checked anew for a forward assertion.

For complete joins and a sinkless base, the mask is exactly the lift. The precise downstairs matrix for an equality of **optima** is $\operatorname{diag}(v_i)+qA_C$, where $v_i=\max_{x\in\Delta_i}\min M_i x$. Indeed finite minimax gives block row laws with internal loads at most $v_i$ and block columns $X_i$ with internal scores at least $v_i$. Form the matrix $X$ of these columns extended by zero. The first laws prove the lift. Conversely $M_{\rm new}X\ge U(\operatorname{diag}(v_i)+qA_C)$, $X^\top U=I$, so compression by $X^\top Q'U,X^\top K'X$ works. This older substitution identity is included to specify exactly what iteration preserves. Any block already passing weighted CH has $v_i\le1$. Complete substitution, (13), the insertion theorem on its stated cores, and disjoint union by block diagonals give an explicit recursively generated class. There is no claim of a largest possible class of graph operations. Without fixing which operations and what data must be transported, maximality has no unique meaning. In particular the affine example prevents unrestricted retention of forward support even in a very simple class of joins.

## 5. Strict comparisons on strong prime graphs

A uniform dual here means the uniform probability $u$ with $M^\top u\le\mathbf1$, equivalently $1+q\Delta^-\le n$. A module is a vertex set with identical incidences in each direction to each exterior vertex. Prime means that no proper module has two or more members. A cyclic partition here has more than one part and all arcs advance exactly one part.

### 5.1. A single family separating four tests

**Theorem 4.** For every $q\ge3$ there are unbounded-order strong prime graphs of period one, irregular in both degrees, nonnormal, without cycle covers, satisfying
\[
                c_P=L_q<1<1+\gamma/(4n^3q)\le c_F\le c_D.        \tag{14}
\]
Both A and B apply. No junction assignment exists, the uniform dual fails, and even reoptimizing every comparison row of 105 (1.11) cannot prove level one.

**Construction.** Take $\ell\ge6q+10$, $h=\ell$, $t=2q$. Use junctions modulo $\ell$ and a cycle of arcs $v_i=(i,i+1)$. Replace $v_{-1}$ by $h$ parallel arcs $U_0=v_{-1},U_1,\ldots,U_{h-1}$. Add $h$ arcs $V_i=(0,t)$ and the $s$ individual arcs $(-j,t)$ for $1\le j\le s$. In the line digraph allow all transitions except $U_i\to V_i$ for $1\le i<h$. This is the core. Mark $y=v_0$ and add $y\to o\to v_1$ retaining $y\to v_1$. The order is $n=\ell+2h+s$. For the residual exclusion take $\ell\ge20q^3$.

A closed walk in the junction graph using any shortcut must get from $t$ back at least to $-s$ before the next shortcut, taking at least $\ell-s-t>q$ steps. Thus the core is shortcut-free in the sense of §1. The cycle through $U_0$ remains, every other arc is entered from and returns to that cycle, and the insertion gives cycles of lengths $\ell,\ell+1$. This proves strength and period one, excluding a nontrivial cyclic partition. The $V_i$ have only $v_t$ as successor, excluding even a fractional cycle cover by the column bound. The in-degree at $v_t$ is $h+s+1$, the outdegree is one. Consequently the uniform test $1+q\Delta^-\le n$ fails, the diagonal of $AA^\top-A^\top A$ is nonzero, and both degree sequences vary. The inserted triangle excludes all junction representations.

Any proper nonsingleton core module would have an exterior predecessor and an exterior successor by strength. These force identical tails and identical heads, respectively. Within the two possible parallel classes, the missing matching distinguishes every pair by an exterior vertex. Thus the core is prime. A module in the new graph intersects the core in a core module. A full core with $o$ outside is split by $o$. In a pair $\{a,o\}$, if $a=y$ a core predecessor distinguishes them. Otherwise all core predecessors of $a$ would have to be $y$, forcing $a=v_1$, and $v_2$ distinguishes them. This proves primeness.

To check (10), always continue around the ordinary cycle, using $U_0$ when necessary. From any other arc take the ordinary continuation at its head. A branching head is one of $-s,\ldots,0$. At it choose the shortcut to $t$ as the second child, using $V_0$ at zero. Its only exit is $v_t$, absent from all the ordinary walk's charged sets since the walk is too short to reach the junction $t$. This verifies both constructions, including (12). For A one may even take a unit cover group per junction consisting of all incoming arcs, with $o$ in the group of $y$, and one packed incoming arc at each junction, using $o$ instead of $y$. The packed exit sets are disjoint. The universal $V_0$ and $U_0$ and the other full joins ensure the required common neighbors.

A larger version for B inserts a second point $p$ with $y\to p$ and $p\to o,v_1,v_t$. It is free since any return from $v_t$ must traverse the long unmodified segment. The same structural properties hold. For primeness, $o,p$ are distinguished by $v_t$. A module with just one core member and one or both inserted points is ruled out by the same predecessor argument and $v_2$. A full core is split by either exterior inserted point. This illustrates the unused rows with extra exits in §4. The exact pure optimum calculation below is for the one-point insertion.

**The pure upper bound.** Give $o$ and all its predecessors through distance $s$ weight zero. Give $v_j$ weight $u_j$ from (3) for $1\le j\le s$, and all remaining vertices weight one. The two prescriptions are disjoint. Every zero predecessor other than $y$ has a shortcut child of weight one, including $V_0$ for each $U_i$. Both $y,o$ see $v_1$ of weight $1/q$. The path recurrence and then the unit weights give $Mx\ge{\bf1}$. The only extra twins of $o$ can be $y,v_1$, already seen. Thus $Y=e_ox^\top+xe_o^\top$ has mask cost $2(Sx)_o=L_q$ and unrestricted denominator one. The row at $o$ has minimum one, and every other row is a multiple of $e_o^\top$ with zero minimum. This is a pure witness, indefinite on $o,v_1$. The lower bound was proved by $R'$ in §4.1. This establishes (14) without an optimizer.

**Why even the full diagonal-credit residual test fails.** In the notation of 105 one uses valid lower bounds $L_i$ for the zero-center two-radius cost at score floor one, $b_i=(1-L_i)_+$, and any stochastic $T$. A necessary condition for its proposed PSD plus nonnegative decomposition is
\[
    (1-2/q)\|z\|^2+z^\top\Gamma z
        \ \ge\ \sum_i b_i z_i\qquad(z\ge0,\ Mz\ge{\bf1}).        \tag{15}
\]
This follows by testing the residual on $zz^\top$. Put $z=1/g$ on the ordinary cycle including $U_0$, with $v_1,v_t$ raised to $1/q$. Put $z_{V_0}=1/q$ and zero elsewhere. Every score is at least one. In particular the extra $U_i$ see $V_0$, and shortcuts see $v_t$. The only new twin pairs on the support are $V_0$ with $v_0$ and with $v_{t-1}$. Indeed ordinary cycle arcs have distinct heads and tails, and the inserted point creates no new pair of ordinary arcs. Thus
\[
 g^2\|z\|^2=\ell-2+3(g/q)^2\le\ell+5,\qquad
 g^2 z^\top\Gamma z=4g/q\le6 .
\]
At least $\ell-3s-4$ ordinary roots have an unbranched ordinary path through the charged radii. For example discard all starts whose first $s$ tails of transitions meet the consecutive exceptional positions $v_{-s-1},\ldots,v_0$. At any retained root place zero there, $u_j$ on its next $s$ vertices and one elsewhere. This has floor one even globally, so $L_i\le L_q$. Hence the right side of (15), multiplied by $g^2$, is at least $(\ell-3s-4)(1-p_0)$. This exceeds $(1-2/q)(\ell+5)+6$ since $2/q-p_0=p_1/q\ge1/q^2$ and $\ell\ge20q^3$. This excludes all $T$ for that test. The saved amount $2/q-p_0$ explains how (7) can succeed while (15) fails. The actual initial atom preserves more diagonal capacity.

### 5.2. Reverse comparisons and the inclusion that cannot be reversed

For $q\ge5$ take two base cycles of lengths $m,m+1$ meeting just at $0$, with $m\ge2q+5$. Replace each base vertex by seven labels modulo seven. Each base edge advances the label by any of $0,1,3$. Consider both the original graph and one with **one additional arc** from label zero of the first layer of the first arm to label zero of its third layer. Write $x$ for the exceptional tail, designating the same point in the unmodified graph.

Both graphs are strong by the zero and one shifts and have period one by the two original cycle lengths. Every circuit costs at least $m-1$ steps by projection. Two first layers have just seven possible predecessors, so no cycle cover exists. Degrees vary and the uniform dual works since $\Delta^-\le7$ and the order is $14m$. The two first layers contain points with a common predecessor and disjoint successor sets, proving nonnormality (choose identical labels away from the exceptional tail). To prove primeness, a module inside a layer is split by ordinary successors, since distinct translates are distinct. A proper module meeting distinct layers would need both a common predecessor and a common successor for each cross pair. Common predecessors across layers require the two first layers or layers two and three of the first arm. Common successors require the two final layers or layers one and two of the first arm. The lists are disjoint.

In the original graph #104 applies. Assign each base vertex a distinct arc, identifying heads with tails at the base transitions. This is two directed multigraph cycles with the arc of $0$ shared. Repeat each arc for its seven labels. The six ordered nonzero differences of $\{0,1,3\}$ are all distinct, so same-side pairs have a common neighbor, also across the two initial or two final layers. The multigraph is free. B fails its branching hypothesis because all children of a vertex have pairwise intersecting exit sets **within each following common layer when that layer is unique**. It suffices to inspect an ordinary interior vertex far from $0$. There is no representative of outdegree one to remove first. The inserted-skip graph contains a transitive triangle and has minimum outdegree three, so it fails both shortcut-free-core tests A and B even allowing their insertions.

Here are direct proofs that the other three older tests pass also with the skip. Each proper horizon $H_j(i)$ for $j<s$ induces an acyclic graph. Its projection is a forward segment or two branches at $0$, with at most one step skipped and no possible return. Use the independent sinks of §1.1. In the predecessor formula choose a predecessor by an ordinary edge avoiding $x$. All its siblings lie in the same layer as the root or across the two initial layers. No positive reach through $s$ is possible there even with the skip. The direct hit of the root is bounded by $qp_0+p_1$ before the predecessor correction. The proof of §1.2 now gives the pure certificate.

For (1.11) choose one ordinary parent layer per root and take $T_i$ uniform on its labels other than $x$ that do not point to $i$. At least three choices remain, and the column sums are at most $14/3<5$. Every entry of $TA$ lies at a new twin pair in the same layer or across the two first layers, by the difference calculation. In particular its diagonal vanishes. Use $L_i=L_q$, valid by (4) with the independent sinks and zero center. Then $bq\operatorname{Sym}(TA)\le\Gamma$. The rest is
\[
 (1-2/q)I-b\operatorname{Sym}T
   =\frac b2\sum_{ij}T_{ij}[e_i-e_j]+
     \operatorname{diag}\left(1-2/q-b(1+\operatorname{colsum}_i T)/2\right),
\]
which has nonnegative diagonal remainder for $q\ge5$. This proves the reverse comparisons on unbounded strong prime families.

| Graph family | A | B | #104 II.2 | #105 (1.11) | Pure twin | Uniform law |
|---|---|---|---|---|---|---|
| §5.1, one insertion, long cycle | yes | yes, strict level | no | no | no | no |
| §5.2, original | yes | no | yes | yes | yes | yes |
| §5.2, one skip | no | no | no | yes | yes | yes |

Here A and B denote the structural sufficient hypotheses, not arbitrary searches over matrices of similar appearance. For A versus #104 there is a proper inclusion on sinkless inputs, since all junctions are shortcut-free. A reverse strict separation on that comparison is logically impossible. For B versus #104 and for each construction versus the other three tests the table gives both directions. A failure of a sufficient test alone says nothing about $c_D<1$.


## 6. What a minimal separator has to do

One can minimize the order of a failing graph, the rank among separating matrices, or choose an extreme maximizer of a normalized gap. The following statements specify which is used. They apply to either row system unless explicitly restricted.

### 6.1. An extreme face and a rank bound

Normalize $\operatorname{tr}Y=1$ and maximize $D_E(Y)-\langle S,Y\rangle$ on the doubly nonnegative slice. It is compact by the principal minors. Introduce variables $d_i$ with upper bounds the eligible scores. At a maximum each is the minimum. The maximizing face in this lifted set is compact, and an extreme point of it is extreme in the whole lifted set. For each row let $J_i$ denote its active choices. Write $Y=VV^\top$ with $V$ of full column rank $p$, and let $v_i^\top$ be its rows. On the space of symmetric $p$-by-$p$ matrices impose
\[
 \begin{array}{ll}
 \operatorname{tr}(VHV^\top)=0,&\\
 v_i^\top H v_j=0 & (i<j,\ Y_{ij}=0),\\
 v_i^\top H V^\top M^\top(e_j-e_{j_i})=0
    &(j\in J_i\setminus\{j_i\},\ j_i\in J_i).
 \end{array}                                                       \tag{16}
\]
Extremality is equivalent to trivial kernel here, at a point with all $d_i$ at their upper envelopes. Indeed perturb $I$ in the Gram by $\pm\epsilon H$ and perturb each $d_i$ by the common active change. Inactive inequalities stay strict and a zero diagonal already gives $v_i=0$. Conversely in a midpoint decomposition each PSD summand kills $\ker Y$ by nonnegative quadratic forms, hence both are supported on the columns of $V$. All zero entries and active score equalities are inherited. This gives exactly (16).

In particular with $Z$ the number of off-diagonal zero pairs among nonzero Gram rows,
\[
                 p(p+1)/2\le 1+Z+\sum_i(|J_i|-1).                 \tag{17}
\]
Taking the rank of the displayed constraints instead of counting them is exact. Thus a strictly entry-positive extreme witness with unique choices has rank one. If any strict separator exists there is one satisfying (17). Rational positive definite separators from §1 need not have the extreme rank. A strict separator of any rank $p$ can also be approximated by rational Gram factors of that rank when all entries are positive. If there are zeros, move each nonzero row slightly toward the sum of the rows first. Its inner product with that sum is at least its own squared norm. This makes all nonzero-row pairs positive without increasing rank, and strictness persists. Leave zero rows zero. Thus **minimal separating rank itself** has a rational Gram realization.

### 6.2. Support, diagonals and invisible entries

For unrestricted rows let $P=\{i:Y_{ii}>0\}$. The other rows vanish. For each $i$ with $d_i>0$ the support of $Y_{i:}$ must hit every closed exit star $\{j\}\cup O(j)$, since the score there is positive. In particular $P$ hits every such star. Restrict to the induced graph on $P$. Surviving candidate scores there are unchanged and removing other choices only increases minima. Mask entries can only decrease. This preserves strict separation. For the forward test the surviving allowed sets may shrink further and the same proof applies. Thus at minimum order the whole diagonal is positive whenever this deletion is admissible. For minimum order **among sinkless graphs**, a proper positive support must induce a sink.

Even if sinks arise, for the unrestricted program a sinkless realization is possible at the cost of extra vertices. Replace each new sink by a directed $g$-cycle with complete incoming joins and spread its Gram row evenly over the cycle, each copy receiving $1/g$ of the vector. The lifted score against an internal cycle row uses $(1+q)/g=1$ and every other block score is unchanged before scaling the root. Summing the root scales preserves the denominator. Projection gives at most the old mask cost. This operation can increase order, so it does not prove a stronger minimal-order claim.

On a zero of $S$, a primal requires $K_{ij}\le-((QM)_{ij}+(QM)_{ji})/2$. Thus a zero penalty diagonal at an endpoint forbids both hits, and in general their sum is bounded by $2\sqrt{K_{ii}K_{jj}}$. There is no dual rule $S_{ij}=0\Rightarrow Y_{ij}=0$. In fact §2 uses positive entries precisely on such pairs. A useful rigidity condition works in the other direction. Among normalized gap maximizers maximize the sum of entries on zero-mask pairs. At any such pair $i,j$ one cannot increase just $Y_{ij}=Y_{ji}$ while staying PSD. Such an increase would preserve feasibility, could only increase every score, and would improve one of the two objectives. More explicitly project $v_i,v_j$ orthogonally off the span of all the other rows, with residuals $u_i,u_j$. Then
\[
                    u_i\cdot u_j=\|u_i\|\,\|u_j\|.                \tag{18}
\]
Indeed fixing their projections and lengths permits the full residual interval of inner products by allowing new coordinates. This does not assert that all objectives can simultaneously be extremized at a minimum-rank separator.

At large $q$ the proof of (9) gives the quantitative necessity
\[
  (1-2/q)\operatorname{tr}Y+\langle\Gamma,Y\rangle
       < (c-a)D_{\rm all}(Y)                                      \tag{19}
\]
for any strict violation at level $c$, with the parameters of §3.3. It uses only the row estimate and symmetry. The colored squares of §3 give a lower bound of $(1-2/q)D_{\rm all}(Y)/(lg)$ on the left side when the coloring assumption holds. At any cutoff testing at the center gives
\[
 D_E(Y)\le\operatorname{tr}Y+q\sum_{i\to j}Y_{ij},\qquad
             0\le Y_{ij}\le\sqrt{Y_{ii}Y_{jj}}.
\]
The center test by itself can be arbitrarily wasteful. On labels in $(\mathbb Z/5)^d$ advance one layer modulo $L>q$ and add independently $+1$ or $-1$ to each coordinate. Use the same Gram on every layer, the tensor power of $W=I+(3/5)A(C_5)$ for the undirected pentagon. The leading principal determinants of $5W$ are $5,16,35,31,11$ in cyclic order, by tridiagonal expansion for the first four and expansion with the wrap edges for the last. Thus its rational elimination pivots are their successive ratios starting at one. Tensoring the rational weighted Gram gives a rational weighted Gram again. Distinct twins differ by two in some coordinate, so the twin increment pairs to zero. Yet the arc sum divided by trace is $(6/5)^d$. A comparison row different from the center avoids this loss.

### 6.3. Rank one and the centered inverse

If $Y=xx^\top\ne0$ is entrywise nonnegative we may take $x\ge0$ and normalize $\mathbf1^\top x=1$. For **unrestricted** choices the separator condition is exactly
\[
             \min Mx>x^\top Sx
         \quad\Longleftrightarrow\quad
             \min (M-J)x>-x^\top(J-S)x .                          \tag{20}
\]
This is the scalar twin inequality of 102 with its sign reversed. The proposed implication that a rank-one witness must itself refute CH needs an additional argument when there are missing pairs. Its threshold is exactly the CH threshold on supports with full mask. In general the right side of (20) can be negative. A strict CH witness always suffices, and the converse for a particular rank-one witness requires its gap over $x^\top Sx$ to exceed $x^\top(J-S)x$. No separation of the universal scalar conjectures is asserted. Even sums of nonnegative rank-one terms cannot be tested termwise since the minimum of sums can exceed the sum of minima.

For completeness let $N=M-J$. If $N^{-1}$ exists and is entrywise nonnegative, $N^{-1}{\bf1}$ is positive and gives a strict CH witness after normalization. Conversely take a minimum-order strict CH failure and a law $x$ with $Nx>0$. Every such law is positive by restriction to the support. If $Nz\ge0$ and $z$ has a negative coordinate, move along $x+tz$ to the first zero coordinate. The resulting nonnegative vector has strictly positive image and is nonzero, a contradiction after normalization. Thus $Nz\ge0$ implies $z\ge0$. Applying this to both signs of a kernel vector and then to inverse columns proves invertibility and the required signs. These are statements about minimum **CH** failures. On a full mask weighted passage is also sufficient for the unrestricted pure program by the constant minimax row. There a Gate 2 failure is exactly a CH failure.

The relation to literal CH is exact under universal quantification. Approximate a strict weighted failure by positive rational masses and clear denominators to get $a_i+q\sum_{i\to j}a_j\ge A_0+1$ with $A_0=\sum_i a_i$. Substitute at $i$ a cycle power of order $qLa_i+1$ with steps $1,\ldots,La_i$ and use complete joins. Short walks cannot wrap internally or project to a positive short closed walk. Minimum outdegree is at least $L(A_0+1)$ and order is $qLA_0+n$, giving a literal failure for $qL\ge n$. The converse follows from uniform masses. Nothing about the restricted witness in §2 produces this strict weighted premise.

## 7. The unrestricted infimum is unchanged on strong primes

The two operations below remove the strong-input condition from the failure transfer in 99 D.4. They also remove the multiplicative loss. The first operation is one-sided. The second preserves all three optima exactly.

**Theorem 5.** Fix $q\ge2$ and any positive integer $h$. For each of $c_D,c_P,c_F$, the infimum over all sinkless free digraphs equals the infimum over those satisfying **all** the following conditions.

* The graph is strong and remains strong after deletion of fewer than $h$ vertices. Both minimum degrees are at least $h$.
* It is prime, irregular in both degrees, nonnormal and of period one.
* It has no cycle cover, admits no junction labeling, and fails the uniform dual.

A strict separating matrix on an input transfers with the same cost, denominator and rank. In particular the universal first-order question cannot become easier just by adding all of these restrictions. The construction does not put an arbitrary input into the bounded-color class of (8).

### 7.1. Connecting components without changing old scores in the dual

Order the old vertices cyclically, irrespective of their old arcs. For each consecutive ordered pair $i,j$ insert a private path
\[
                   i\to w_1\to\cdots\to w_q\to j.
\]
Choose an old walk $i=v_0\to\cdots\to v_{q-1}$, possible by sinklessness. For $1\le t<q$ also send $w_t$ to every member of $\{v_t\}\cup O(v_t)$. Send $w_q$ to $\{j\}\cup O(j)$. Set unions suppress repetitions. The result is strong. Optionally add arbitrarily many extra vertices with sole incoming arc from one fixed old $i$ and exits to $\{v_1\}\cup O(v_1)$, without a continuation along a path.

Any segment between consecutive old visits along a walk of length at most $q$ either is an old edge or returns via some $w_t$ with $t<q$ or an extra vertex. It can be replaced by a **positive** old walk no longer than the segment, using the corresponding prefix and possibly one more old edge. Every closed walk visits an old vertex since the new part is acyclic. This proves freeness and preserves both short reaches on old pairs. A new common successor cannot have two old predecessors. A new common predecessor sees old vertices only in one closed exit star, already a full clique by adjacency and the twin test. Thus the old principal mask is exactly unchanged.

Extend any test matrix by zero rows and columns. In a surviving row, a candidate $w_t$ has score at least the old score at $v_t$ since its old exits contain both $v_t$ and $O(v_t)$ and $q\ge1$. The same holds with $j$ at the last position and $v_1$ for extras. For forward minima, if $w_t$ is eligible then so is $v_t$ from that root. Indeed the only way to enter the private chain is through $i$, and one can shorten the preceding old-to-old segments. The last position cannot be reached within $s-1$ from an old root. The old eligible sets on old vertices are unchanged. Therefore both denominators and the cost are exactly preserved, and the zero extension works with or without PSD. By (2) none of the three optima increases. This argument depends on the factor $q$ at the exits and on taking the twin union before symmetrization.

### 7.2. An exact lift with a distinguished vertex in every block

For a strong base $H$ of order $N$ replace each $i$ by $m\ge3$ labels $0,\ldots,m-1$. Denote $(i,0)$ by $a_i$. Use the internal arcs $(i,b)\to a_i$ for all $b>0$, and no others. On every base edge use the complete join except pairs of equal **nonzero** labels. Let $U$ denote membership and $X$ the matrix whose columns select the $a_i$. With primes for the new graph,
\[
 S'=US_HU^\top,\qquad
 X^\top M'\le M_HU^\top,\qquad M'X\ge UM_H,\qquad X^\top U=I.       \tag{21}
\]
Projection proves freeness and gives the upper mask bound. Within a block any two vertices share an external successor. Across a base arc a missing pair shares the head block's distinguished vertex as a successor. Longer walks lift through distinguished intermediate vertices. A common neighbor in a third block lifts by its distinguished vertex. This proves the mask equality including the half entries. Each $a_i$ has every external target on its base exits and no internal exit. Each other point sends to $a_i$ and all the appropriate distinguished external vertices. These give the two score comparisons.

Lift by $UQX^\top,UKU^\top$ and compress by $X^\top Q'U,X^\top K'X$. Equation (21) proves equality of unrestricted and pure optima with their respective base values. For $q>2$ the lift preserves forward support because one can reach the same block's distinguished point in at most one step, and all other selected distinguished points along old paths of their original lengths. Compression preserves forward support by projection. At $q=2$ the forward value is identically one by the diagonal condition and $Q=I$. A dual $Y$ lifts as $XYX^\top$. Only distinguished roots contribute, and the distinguished candidates retain their scores while all others cost at least the projected scores. For forward minima use projection and the distinguished paths as above, including the root itself at two. Cost and both denominators are preserved, as is rank.

**Structural checks.** Every block still has at least three vertices after fewer than $m-2$ deletions. To join prescribed surviving endpoints use a base walk of length at least two, lengthening it around a cycle as needed. Choose intermediate labels successively, avoiding at most two forbidden labels at the last intermediate vertex. This also connects points in one block. Minimum degrees are at least $m-1$. Both sequences vary within each block by the missing matchings and the internal star, except that the outdegrees coincide in a block of base outdegree one. For the bases below there is a vertex of outdegree greater than one. At $a_i$ the degree difference is $m(d_i^+-d_i^-)-(m-1)\ne0$, proving nonnormality. An old cycle on distinguished vertices can be lengthened by one by inserting a nondistinguished copy just before a distinguished vertex. Thus the period is one. The same insertion with its shortcut produces a transitive triangle.

For primeness a pair in one block is distinguished by an exterior target of a suitable nonzero label if the module stays in that block. Suppose a module meets two blocks $i,j$. Whenever $j$ does not point to $i$, it must contain $a_i$, since this vertex otherwise receives from its members in $i$ and none in $j$. Thus it contains an anchor, say $a_i$. If it contains no second anchor, every other occupied block $j$ must satisfy $i\to j$. Choose a member $(j,b)$, $b>0$, and any predecessor $k$ of $i$. Then $k\ne j$ and $(k,b)$ points to $a_i$ but misses $(j,b)$, so it must belong to the module. Since $i$ does not point to $k$, this forces $a_k$ inside, a contradiction. Given two anchors $a_i,a_j$, say $j$ does not point to $i$. All nondistinguished points of $j$ point to $a_j$ and miss $a_i$, forcing that entire block. Any block containing all its nondistinguished points forces all nondistinguished points of every successor block by the missing matchings. Strength propagates this around the base. Every remaining anchor receives from its own block and misses a successor block as incoming neighbors, so it too is forced. This proves primeness.

In §7.1 take more extra vertices than the order before the extras, all using the same $i,v_1$. If their number is $B_0$, the $B_0(m-1)$ nondistinguished points of those blocks have only the $m$ points above $i$ as possible predecessors. This precludes a cycle cover. At $a_{v_1}$ the indegree is at least $m B_0$, so $1+q\Delta^->mN$. Choose $m\ge h+2$. Together with inclusion of the restricted class in the original one, this proves Theorem 5.

**Consequences.** Applying just (21) to §5.1 preserves (14) at unbounded minimum degree and connectivity. There is still no cover, since the $h$ blocks above the $V_i$ have at most $h+m$ possible successors collectively for $hm$ vertices. The uniform test still fails by the indegree at the distinguished point above $v_t$. Applying (21) to §2 likewise keeps the exact forward separation and unrestricted passage. In that case the many point blocks can send only to their own anchors and the singleton-layer block. The lifted graphs are strong primes of period one. Their high minimum degrees do not restore forward passage.

Finally let $f(q)$ be the infimum of $c_F$ on **all** sinkless graphs. The row separation after (9) uses only scores up to depth $s-1$ and hence gives forward rows of mass $a$ even without a coloring, by using that local minimum in place of the global floor. The center transfer preserves exactly those demands. For each fixed $l$ this gives $\liminf q(f(q)-1)\ge-1-1/(4l)$. Let $l$ increase and apply §2 for the upper bound. Thus
\[
                 \boxed{\displaystyle\lim_{q\to\infty}q(f(q)-1)=-1.}
\]
Theorem 5 preserves this limit on its restricted class. The unrestricted conclusion from these arguments is only $-1\le\liminf q(c^*_{\rm DNN}(q)-1)\le\limsup q(c^*_{\rm DNN}(q)-1)\le0$, using the $g$-cycle at the upper end. The first-order improvement (8) has a genuine extra hypothesis.

### 7.3. A maximal class for a specified transport rule

The following gives a precise categorical boundary for one choice of what must be transported. Fix the row system. For an injection $\phi:H\hookrightarrow G$ let $X$ select its images. Require cost preservation for **all** zero-extended DNN matrices and preservation of the minimum at **each** retained root for every nonnegative row on $H$. These maps are exactly those with
\[
 X^\top S_GX=S_H,\qquad
 \operatorname{conv}\{(M_G X)_{j:}:j\in E^G_{\phi(i)}\}
           +\mathbb R_+^{|H|}
 =
 \operatorname{conv}\{(M_H)_{j:}:j\in E^H_i\}
           +\mathbb R_+^{|H|}\quad(i\in H).                       \tag{22}
\]
The mask identity follows by testing the squares of coordinate vectors and of their pairwise sums. The row identity is equivalent to equality of lower support functions on nonnegative columns. If two such upper closed convex sets differ, separate a point of one from the other. The orthant forces a nonnegative minimizing normal, proving necessity. Sufficiency follows by minimization. Testing all nonnegative rows can even be recovered at a specified root from rank-one tests, since any row with positive central coordinate can be realized at that root by a nonnegative square and the other rows follow by continuity. Compositions work by successive zero extension. Thus (22) describes the largest class of injections for this pointwise requirement. It includes §7.1 and the distinguished section of §7.2. Equality of a single optimal value is a weaker requirement.

There is a corresponding exact scope for the block construction. Keep the distinguished section and let every internal block have a sink at the distinguished point, with every other point pointing to that sink. Permit any further internal arcs preserving freeness and the sink. On each base join keep every arc **from** or **to** the distinguished points, and allow arbitrary omissions elsewhere. Equation (21) and its proof persist unchanged. Indeed any omitted cross pair still has the head sink as a common successor. Within substitutions with no off-base joins, the score inequalities in (21) have a simple exact description. The first inequality forces the internal sink, the second forces all other vertices to hit it and all rows to hit each prescribed external sink. To force every join from a distinguished tail one must also impose the exact external row loads $X^\top M'=M_H U^\top$ **on off-diagonal blocks**. Without that extra equality those particular outgoing arcs may be omitted if visibility is verified independently as in (13). The score inequalities compose, and full distinguished incidences compose by choosing the nested distinguished points. Only the specified missing matchings are used for the primeness assertion above.

## 8. Replay and closure scorecard

The accompanying standalone program uses integers and rational fractions. It constructs both Boolean directions separately. Primal checks expand weighted Gram columns and use cleared denominators on every ordered pair. For (12) it checks the inverse products and the nonnegative coefficients of the middle diagonal and edge squares, so no spectral approximation enters. It also reconstructs the pentagon matrix by rational LDL. The finite program has no stored graph or solver input.

| Finite check | Scope and result |
|---|---|
| Entrywise certificates | 196 matrices, 2,237,923 ordered entries. The explicit Gram accumulator processed 51,512 columns across its uses. |
| Petals and sources | 45 petal graphs at $2\le q\le16$ with cycle or path incidence. Five three-label cyclic examples with a source and half-integral packing and covering weights. |
| Affine calculation | At $(q,k)=(5,2),(6,3),(7,5)$ and diameters $4,5,8$, nine full expansions check 126,340 entries of $Y$, both minima, diameter and (6). These small controls check identities and are not claimed as strict separators. |
| Strict forward separators | For each $5\le q\le32$ the prime $k=2147483647$ is checked by trial division. All Gram entry types and their multiplicities, all possible minimizing score types, and the strict gap are checked by (5)–(6). These 28 enormous matrices are checked by classes, without materializing them. At five the exact forward gap is $3218642761474135941765272368879/40000$. A separate smaller exact instance at $q=5,k=1009$ has gap $38918760529/40000$ by the same exhaustive pair classes, below the sufficient prime threshold. Both unrestricted denominators are zero. |
| Strong comparisons | 14 inserted graphs, seven stars with exact pure optimum, 14 positive boosts, six reverse comparisons. The expanded examples use $\ell=6q+10$. The separate residual bound uses $\ell=20q^3$ at 126 cutoffs $3\le q\le128$. |
| Transfer | Starting with two disjoint cycles and a source, three connector and block constructions check 400,441 ordered entries of the transfer comparisons. Across all sections 28 graphs were checked for strength, period one, primeness by closure of vertex pairs, irregular degrees and nonnormality. |
| Unrestricted search | 4,950 exact Gram probes including repeated and boundary cases. No negative slack, with equality attained. This search does not certify feasibility on its five inputs. |

For the last row use the interval on $3q+1$ points with steps $1,2,3$, $5\le q\le9$. Add a point receiving from the last two points and sending to $0,1,2,3$. These controls have both minimum degrees at least two and a nonfull mask. On the interval take vectors $(4,\pm t)$ with plus on a cyclic interval of length $1,3$ or $\lfloor(3q+1)/2\rfloor$, every translate, $t=0,1,3$. At the extra vertex take $(0,0),(1,\pm1),(2,\pm1)$. Each Gram entry and every unrestricted minimizing row is evaluated. The constant core with zero extra vector is a useful equality control since its core scores match its core mass. The sign test is strict.

The required replay from the repository root was

```bash
OMP_NUM_THREADS=1 /usr/bin/time -v /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg108_global_gate2_master_dnn_intrinsic_psd_strike20_allq/verify_astra_datg108.py
```

The final run exited 0 with no warnings, 5.40 seconds elapsed, 36,336 KiB maximum resident set and no bytecode cache in the deliverable directory. These measurements describe this run only.

### Conclusions by quantifier

| Question | Status |
|---|---|
| Four petals and arbitrary petal counts | Forward passage, strict in (12)'s regime. |
| General B3 | True for $s\le2$. False at every $q\ge5$ already at diameter four and at every larger prescribed diameter. The unrestricted positive-indegree junction problem passes purely. |
| Worst forward program | Exact first-order constant $-1$, even with the simultaneous restrictions of Theorem 5. |
| Unrestricted positive classes | Exact infimum one on sinkless shortcut-free graphs. Constructions A and B extend to inserted groups. The colored bound (8) improves the first-order loss on a broader class. |
| Strict separation | Equation (14) puts the two optima on opposite sides of one on the same strong primes. The block construction preserves the optima at unbounded connectivity. |
| Universal Gate 2 | Exact reduction to the simultaneous strong prime class. No unrestricted separator and no proof of a uniform gain for arbitrary sinkless graphs. |
| Scalar and literal CH | The implication and inverse equivalence are proved above. Neither universal conjecture is resolved here. |

The remaining obstacle for (7) is concentrated on cover and exit pairs already charged by short reach. The unrestricted score floor must hold even at distant vertices. The affine witness deliberately leaves those scores zero. Any attempt to convert it to an unrestricted refutation has to change that feature while paying for the new Gram entries.
