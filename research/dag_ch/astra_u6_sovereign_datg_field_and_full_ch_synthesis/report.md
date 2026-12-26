# Which information survives substitution?

## A weighted all-$q$ theorem, exact substitution formulas and a limit of separate capacity bounds

**Result.** Theorem 1 proves weighted Caccetta–Häggkvist for every cyclic grading of period at least two, with arbitrary omissions, at **every cutoff**, including arbitrarily many turns around the grading. For four or more layers it suffices to control **one selected successor per vertex and all successors of the selected vertices**. Every other arc is free subject to the return hypothesis. This includes strongly connected aperiodic graphs. There is an equality classification, a quantitative strictness bound and a fractional version without a partition. Theorems 3 and 9 separate three different ways of using the fractional criterion. Theorem 10 gives a second all-$q$ test based on the shortest even return through each arc, allowing short even cycles.

**Scope.** Unrestricted `LiteralAllQCH q`, `LiteralCH3` and `WeightedEulerianCH4` remain open here. All proofs below are mathematical. The [verifier](verify_astra_u6.py) checks finite certificates and polynomial identities with exact arithmetic. No Lean compilation or kernel verification was performed.

**Structural answer.** The common operation is elimination of the interior of a block while retaining the feasible costs or demands at its boundary. Which quantities have to be retained is a theorem in each case. For both MASTER LPs a block has exactly **one** observable number, and a single cycle context distinguishes any two different numbers. For QUAD the observable is a **function of one real variable**. A source or sink of variable mass reads that function exactly. For the tournament LP and backward walks the relevant boundary data are vectors. Replacing a joint feasible set by the separate maxima of its coordinates can count the same resource twice. This gives a precise comparison of the five fronts without assuming they are all linear or invariant in value.

The comparison is with the supplied [monograph](../../../paper/datg/datg.tex), [catalog](../../../LeanCH/DATG/CATALOG.md), [capstone](../../../LeanCH/DATG/Capstone.lean), [ledger through D82 and W72](../LEADS_LEDGER.md) and the linked wave reports. No literature-wide priority claim is intended. The bipartite recurrence is credited explicitly in §2. The application to weighted scores uses a time shift and projection before applying the recurrence. The reverse implications in §§5–6 are important for distinguishing the new statements from previously known lifts.

## 1. The all-$q$ theorem

Use finite nonempty oriented graphs for the CH and substitution statements, and general directed relations for the auxiliary bipartite arguments. Use tail rows $A$, $O(x)=\{y:x\to y\}$ and nonnegative vertex weights $w$. Put
$$
 W=\sum_x w_x,\quad B_q=I+qA,\qquad t_q(w)=\min_x (B_qw)_x .
$$
The weighted conclusion is $t_q(w)\le W$. At $w=\mathbf1$ it gives $1+q\delta^+\le n$, precisely the contrapositive needed in [Core.lean, lines 313–321](../../../LeanCH/DATG/Core.lean#L313). A positive closed walk of length at most $q$ contains a cycle of length at most $q$, by taking a shortest nonempty closed subwalk.

**Theorem 1 (cyclic layers with selected successors).** Fix $q\ge2$, $\ell\ge2$, and set
$$
 h=1+\lfloor q/\ell\rfloor,\qquad m=h\ell,\qquad Q=m-1.
$$
Partition $V$ into nonempty $V_i$ indexed modulo $\ell$. Assume there is no closed walk of any length $\ell,2\ell,\ldots,(h-1)\ell$. In particular, `QFree(q)` suffices. Either of the following structures suffices.

1. Every arc advances the layer by one.
2. $\ell\ge4$ and there are sets $C_i\subseteq V_i$ such that every $x\in V_i$ has a successor in $C_{i+1}$, and $O(x)\subseteq V_{i+1}$ for every $x\in C_i$.

Then $t_Q(w)\le W$ for **every** $w\ge0$. Consequently $t_q(w)\le W$. In case 1 a sink makes the inequality immediate. The equality and stability assertions below assume no sinks.

If $W=1$, $\tau=\min_x w_x>0$, then either $D$ is the single directed $m$-cycle, or
$$
 1-t_Q(w)\ \ge\ \frac{\tau^2}{8\ell m^2}.                         \tag{1}
$$
On that cycle $t_Q(w)=1$ exactly at the uniform law. Thus equality at $q$ with a positive law and no sinks also requires $Q=q$.

For uniform weights the stronger open-degree conclusion $n\ge m\delta^+$ follows by the same layer argument without the time shift. Both constants are sharp, the first on $C_m$ and the second on its equal independent blowups. In particular, an outdegree-$d$ counterexample at $q$ cannot have a nontrivial cyclic grading even after pruning its arcs to any spanning subgraph still meeting the degree hypothesis.

**Why case 2 matters.** In each of $m$ cyclic cells put $a\ge3$ vertices numbered $0,\ldots,a-1$, with all joins to the next cell. Within each cell add all arcs from larger to smaller indices. Use the cells modulo $\ell$ as layers and the zeros as $C_i$. The graph has cycles of lengths $m,m+1$, no shorter one, and $n=m\delta^+$. The transitive triangles and aperiodicity are genuine. One may delete internal arcs, thin the joins while keeping the next zero, or take $m+\ell$ cells and add a nonzero tail's arc two cells forward. In the last example every cycle using the one new arc has length at least $m+\ell-1$, and that arc skips a layer. The proof never completes these graphs to a $q$-free quotient on the $\ell$ labels. Such a quotient already has a forbidden $\ell$-cycle when $\ell\le q$.

### The time shift

Replace $x$ by $x^0,x^1$ with masses $Qw_x,w_x$, respectively. In $L(D)$ put
$$
 x^i\to y^j\quad\Longleftrightarrow\quad
 \text{there is a walk of length }1+i-j\text{ from }x\text{ to }y\text{ in }D,
 \qquad i,j\in\{0,1\}.
$$
Length zero means identity. The total mass is $mW$. Around a closed walk the lengths telescope to its original length, so every prohibited return remains prohibited. In fact the return lengths coincide because the primary copy is induced.

Write $P_x=O_L(x^0)=\{x^1\}\cup\{y^0:y\in O(x)\}$. Its mass is $(B_Qw)_x$. The second row has the exact description
$$
             O_L(x^1)=\bigcup_{y\in O(x)} P_y.                  \tag{2}
$$
Thus the minimum outgoing mass in the lift is **exactly** $t_Q(w)$ when there are no sinks. The union forgets path multiplicity and retains the separately identifiable $y^1$. This is where both the diagonal correction and the rigidity come from.

Put $x^j$ in layer $i+j$ when $x\in V_i$. In case 1 all lifted arcs still advance by one. In case 2 use only the primary copies of $C_i$ as selected vertices. Each primary reaches a selected primary in one step. Each secondary reaches one in its next layer by projecting two successive choices. A selected primary sends its whole row, including its own secondary, to the next layer. This proves preservation of the hypothesis.

## 2. The quantitative bipartite inequality

The odd-reach recurrence below follows the idea of Bo Ning's *Bipartite analogs of the Caccetta–Häggkvist conjecture*, Thm 1.5, as recorded in the supplied corpus files `CH_Ning_bipartite_primary_scope_20261104_1817.md` and `CH_Ning_bipartite_scope_independent_audit_20261104_1821.md` under `ch-corpus/drive/`. The unweighted degree bound is prior work. Here is a self-contained capacity proof retaining both sources of slack. It uses no asymmetric bipartite conjecture.

**Lemma A.** Let a bipartite digraph have nonempty shores $X,Y$, positive masses $b_v$, totals $a=b(X),c=b(Y)$, and no positive closed walk of length at most $2(h-1)$, with $h\ge2$. Suppose every row has outgoing mass at least $d>0$. Choose *any* stochastic $P$ supported on the arcs with $P_{xy}\le b_y/d$ (normalizing the outgoing masses works). Take a stationary law $\mu$ normalized to mass one on **each** shore. With $S(v)$ denoting the shore of $v$, put
$$
 E=\sum_v \frac{(\mu_v-b_v/b(S(v)))^2}{b_v},\qquad
 J_0=\sum_{x\to y}\mu_x\mu_y(1-dP_{xy}/b_y).
$$
Then
$$
 2-hd(1/a+1/c)\ \ge\ hd E+2J_0\ \ge0.                         \tag{3}
$$
In particular $a+c\ge2hd$. Equality in the latter forces $a=c=hd$ and every row has mass exactly $d$. For $h=1$ the sum and row equality conclusions follow from $a,c\ge d$ alone.

*Proof.* A stationary probability exists by taking a convergent subsequence of the Cesàro means of any probability under $P$ (the boundary difference is bounded by $2/N$ in $\ell^1$). The shores exchange all mass, so double that probability. No irreducibility is assumed.

Let $R_j(x)$ be the opposite-shore endpoints of odd walks of lengths $1,3,\ldots,2j-1$. Write
$$
 F_j^X=\sum_{x\in X}\mu_x\mu(R_j(x)),\qquad
 \beta_Y=d\sum_{y\in Y}\mu_y^2/b_y
$$
and exchange $X,Y$ for the other two quantities. Then $F_1^X\ge\beta_Y$ by stationarity and the row cap. The two first-step differences sum to $J_0$.

For $1\le j\le h-2$ and $x,z\in X$ one has
$$
 P_x\{y:z\in R_j(y)\}+\sum_y\min(P_{xy},P_{zy})
       \ \le\ P_z(R_{j+1}(x)).                                \tag{4}
$$
If the first term is positive then $O(z)\subseteq R_{j+1}(x)$ by concatenation. No counted $y$ lies in $O(z)$, by the excluded return of length at most $2j$. Thus the left side is at most one. If it is zero, the overlap is bounded by $P_z(O(x))$, which suffices. Average (4) against $\mu_x\mu_z$. The first term becomes $F_j^Y$ and the right side $F_{j+1}^X$. The overlap contributes at least $\beta_Y$ since $\min(u,v)\ge duv/b_y$ under the two caps. Consequently $F_{j+1}^X\ge F_j^Y+\beta_Y$.

Finally $F_{h-1}^X+F_1^Y\le1$ by disjointness of reach from $x$ and the predecessors of $x$, and likewise in reverse. Adding and iterating gives
$$
 2\ge 2(F_1^X+F_1^Y)+(h-2)(\beta_X+\beta_Y)
   =h(\beta_X+\beta_Y)+2J_0 .
$$
Expanding the squares gives (3). Use $1/a+1/c\ge4/(a+c)$. At equality $E=0$, so $\mu$ has full support. Then $J_0=0$ forces $P_{xy}=b_y/d$ on every arc, giving the row assertion. $\square$

**A quantitative consequence.** If a row $x\in X$ can omit a set $U\subseteq O(x)$ of mass $u>0$ and still see mass $d$, choose that row of $P$ supported off $U$. The left side of (3) is at least
$$
 \tfrac14\min\{hd b_x/a^2,\ hd u/c^2,\ b_x u/(ac)\}.          \tag{5}
$$
Indeed if $\mu_x<b_x/(2a)$ or $\mu(U)<u/(2c)$ use $E$, with weighted Cauchy–Schwarz on $U$. Otherwise use $J_0$ on $\{x\}\times U$.

### Proof of Theorem 1

Assume first $W=1$, $w>0$, and no sinks. Denote the lifted layers by $U_i$, their masses by $a_i$, and set $d=t_Q(w)>0$. Use $p=1$ in case 1 and $p=2$ in case 2. For each $i$ form a bipartite relation between $U_i$ and $U_{i+p}$. From the first side use all walks of length exactly $p$ ending on the second side. Use length $\ell-p$ to go back. Each row sees mass at least $d$. In case 1 follow any walk up to the last step. In case 2 both lengths are at least two, so choose selected successors until the last step and then use the entire outgoing row. A return of $2j$ steps in this relation gives a closed walk of length $j\ell$ in $D$. Apply Lemma A, including the $h=1$ case, and sum to obtain
$$
 2m=2\sum_i a_i\ge2\ell hd=2md.
$$
For nonnegative weights use continuity, and for arbitrary total mass use homogeneity. The open-degree assertion uses $D$ itself with unit masses in exactly the same argument.

For strictness suppose $d\ge1/2$, since otherwise (1) is immediate. When $h\ge2$, let $\Delta_i=2-hd(1/a_i+1/a_{i+p})$. Then
$$
 \sum_i\Delta_i=2\ell-2hd\sum_i 1/a_i\le2\ell(1-d).
$$
If a vertex $x$ branches in case 1, the length-one row of $x^1$ contains $P_y$ and a spare $z^1$ for different successors $y,z$. In case 2 take a branching **selected** $x$, choose a selected successor $y$ and any other successor $z$. The length-two row of $x^0$ into $U_{i+2}$ contains $P_y$ and $z^1$. In both cases the row's source and spare have mass at least $\tau$. Since $hd\ge1\ge\tau$ and $a_i\le m$, (5) gives $\Delta_i\ge\tau^2/(4m^2)$ for the appropriate pair. This proves (1). For $h=1$, all layers have mass at least $d$, and the one with the spare has at least $d+\tau$, giving $1-d\ge\tau/m$.

In the remaining case the selected vertices (all vertices in case 1) have a unique successor and it is selected. They contain a cycle of length $L$ divisible by $\ell$, hence $L\ge m$. Summing the corresponding $B_Q$ scores gives $Ld\le m w(C)$. A vertex outside costs at least $\tau$ in $1-d$, and $L>m$ costs at least $1/L\ge\tau$. Otherwise the whole graph is $C_m$. Equality gives $w_i+Qw_{i+1}=1$ throughout, whose unique periodic solution is $w_i=1/m$ because $Q>1$. This also proves the assertion for $q<Q$ since a positive law on a sinkless graph has strictly positive minimum outgoing mass. $\square$

## 3. Fractional packing without layers

There is a useful extension when a partition is unavailable. Use the same lift with masses $qw_x,w_x$ and $d=t_q(w)$, assuming no sinks. Each **pair** consists of two nonempty subsets $X,Y$ of the lift, taken as distinct shores even if they overlap, two directed cross relations, and an integer $h\ge1$. Require the bipartite relation to have no closed walk of length $2,4,\ldots,2(h-1)$. For example, positive path lengths at most $a$ going out and $b$ coming back suffice when $(h-1)(a+b)\le q$ and $D$ is $q$-free. Require each cross row to contain a full $P_v$ on the opposite shore. This requirement can be checked with sets alone. More generally one can certify the row has mass at least $d$ for all weights by dominating any convex combination of rows of $B_q$ coefficientwise, after charging primary and secondary copies at $q$ and $1$.

**Theorem 2 (fractional packing).** For a finite family of such pairs give pair $j$ weight $\lambda_j\ge0$ and let $l(x^i)$ be total shore incidence weight at that copy, counting both incidences in an overlap. If
$$
 ql(x^0)+l(x^1)\le q+1\quad(\forall x),\qquad
                   2\sum_j h_j\lambda_j\ge q+1,                \tag{6}
$$
then $t_q(w)\le W$ for every $w\ge0$.

*Proof.* Lemma A gives $2h_jd\le b(X_j)+b(Y_j)$. Sum with the indicated coefficients and use (6). Extend from positive weights by continuity. Theorem 1 uses pair weights $1/2$ at cutoff $Q$. A different example uses seven layers, all unordered nonconsecutive pairs at weight $1/4$, and the two complementary forward distances. Every vertex has load one, even though each layer appears four times. $\square$

**Corollary.** If $D$ has no even closed walk of length at most $2q$, then $t_q(w)\le W$. Take both shores to be the whole lift, both relations its adjacency, $h=q+1$ and $\lambda=1/2$. Equivalently for $q$-free graphs one need only exclude even **cycles** through $2q$, since any nonsimple closed walk there splits into two positive closed walks, each longer than $q$. Thus a $q$-free counterexample would be forced to have a short even return as well as to evade the layer theorem.

### Exact boundary of this method

**Theorem 3 (failure of separate loads).** The stronger accounting rule $l(x^0),l(x^1)\le1$ cannot be universal for full-$P_v$ pairs. It fails on **every** $d_0$-out-regular graph of order $n=qd_0+1$ with $d_0>1$. This includes the $q$-free circulants $C_{qd_0+1}^{1,\ldots,d_0}$, since at most $q$ positive steps cannot sum to the circumference.

*Proof.* At $w=\mathbf1$ each $P_v$ has mass $n$ and total lift mass is $(q+1)n$. Equality must hold in all bounds for positive-weight pairs, and every copy must have load one. Each shore has mass $hn$ and each cross row is exactly a $P_v$. For $h=1$ each shore is one such set. For $h\ge2$ use the equality case of Lemma A. Normalize each row proportionally to the target masses. The stationary law on a shore is $b/(hn)$. At the secondary $v^1$ the only possible arrivals are from rows assigned $P_v$, so these rows have stationary mass exactly $1/h$ if $v^1$ is present and zero otherwise. At each primary $z^0$ the same equation now says that **exactly one** of the present centers $v$ has $z\in O(v)$. Thus on either shore the number of primaries is exactly $d_0$ times the number of secondaries. Summing with the pair weights contradicts equal total loads $n,n$. $\square$

The joint rule (6) avoids that obstruction, but unrestricted $h=1$ is circular. Indeed take two copies of $P_v$, all cross edges, and $h=1$. Giving them weights $(q+1)p_v/2$ is exactly the ordinary CH dual $p\in\Delta$, $B_q^\top p\le\mathbf1$. Thus mere existence of (6) with those pairs allowed is **equivalent** to weighted CH by finite minimax. No unproved universality of layer certificates is being used. The nontrivial proof in §2 constructs the pairs directly, with no knowledge of such a dual.

## 4. A common substitution principle

Fix a class of finite substitution contexts with one distinguished slot. Call two fillings equivalent if every context gives the same optimum. For weighted contexts keep the slot's total mass fixed. A sufficient statistic of a filling is *complete* if equality of the statistic is also necessary for equivalence.

Here is the elementary elimination rule used below. If after fixing external data $z$ each block has local choices $u_i$ subject only to $T_i(u_i)=b_i(z)$, and cost $C(z)+\sum_i c_i(u_i)$, retain
$$
 f_i(b)=\inf\{c_i(u):T_i(u)=b\},\quad \inf\varnothing=+\infty .
$$
The optimum is $\inf_z[C(z)+\sum_i f_i(b_i(z))]$. Restriction gives one inequality, and simultaneous local choices within $\varepsilon/k$ of the $k$ infima give the other. The same proof works for maxima, and a feasibility version retains the projected feasible set. Substituting at two depths in either order optimizes over precisely the same tuples. This general rule is elementary. The substantial claims are the unexpectedly small **complete** statistics in §§5–6 and the precise boundaries that must be kept in §7.

There is no common requirement to use one more forward step. Shared successors make a whole fiber indistinguishable to a MASTER mask. A new site in QUAD probes the response of the entire block. External circulation in a tournament can pay an internal imbalance. A walk crossing a block uses up a variable number of slots. Equations (2) and (4) illustrate both sides of the rule for CH itself. Retain which primary row can be taken in full, then charge overlap once even when many paths realize it.

## 5. The exact number seen by the two MASTER programs

For a finite nonempty matrix $B$ put $\nu(B)=\max_{w\in\Delta}\min_i(Bw)_i$. By finite minimax this is also $\min_{p\in\Delta}\max_j(p^\top B)_j$. Equivalently separate the convex hull of the columns from $\{u:u_i>\nu(B)\ \forall i\}$. The separating normal is nonnegative by upward unboundedness of that orthant, and normalization gives the stated $p$.

Write $\Omega$ for the **symmetrized** Boolean union of the diagonal, forward reach through $\lceil p/2\rceil$, reverse reach through $\lfloor p/2\rfloor$, shared successors, and optionally shared predecessors. The union is taken before symmetrization. Use $p=q+1$ without squares for [S1 §3](../wave17_s1_pure_linear_masterq_4on3_and_allq/report.md), or $p=q$ with the dictionary in [S2 §1.5](../wave17_s2_allq_master_nhd_lp_bessel/report.md). Write $c(B)$ for the optimum with the graph's mask and dictionary held fixed, maximizing $c$ subject to
$$
 R\ge0,\quad R\mathbf1=c\mathbf1,\qquad
 \operatorname{Sym}(RB)+P\le\Omega .                            \tag{7}
$$
Here $\operatorname{Sym}(M)=(M+M^\top)/2$ and $P=0$ or a nonnegative combination of the following matrices. The clique list consists of mask row classes, closed in-neighborhoods enlarged by row classes, and also enlarged closed out-neighborhoods in the two-sided version. For missing rectangles $U\times V$ between the specified row-closed cliques, use
$$
r\mathbf1_U\mathbf1_U^\top-\mathbf1_U\mathbf1_V^\top-
\mathbf1_V\mathbf1_U^\top+r^{-1}\mathbf1_V\mathbf1_V^\top
$$
at $r=q,1,1/q$. The conclusions hold for either all maximal rectangles or the row-generated list in S2, provided the same convention is used on both levels. For the row-generated version take the zeros of one row in the second clique, then all rows of the first clique vanishing there. Include both orders of a pair of cliques.

**Theorem 4 (exact reduction and a distinguishing context).** Let $D=G[H_i]$ be complete lexicographic substitution of nonempty graphs into a sinkless base. Fix $q\ge2$ and put
$$
 t_i=\nu(I+qA_{H_i}),\qquad \bar B=\operatorname{diag}(t_i)+qA_G .
$$
For each of the two programs, including their shared-successor versions,
$$
               c_D(B_q(D))=c_G(\bar B).                          \tag{8}
$$
Also $\nu(B_q(D))=\nu(\bar B)$, including bases with sinks. No hypothesis on the truth of weighted CH in the fibers is required. In the class of sinkless base contexts the number $t_i$ is complete for each program. The single context $C_{q+1}$ with all other slots singletons already distinguishes unequal numbers.

*Proof.* For different blocks, walks project by removing internal steps, and every base walk lifts. A shared successor internal to an endpoint's block can only add an already adjacent pair. The same holds for predecessors. Within one block all pairs share any vertex in an outgoing base block. Thus $\Omega_D=L\Omega_G L^\top$ for the block indicator $L$. The diagonal completion here is essential.

For the square dictionary, equal mask rows upstairs are exactly preimages of equal mask rows downstairs, by surjectivity. Closing a closed in- or out-neighborhood under equal rows gives the preimage of its base closure. This also holds for a single row class. A maximal zero rectangle between these sets takes whole fibers, since each missing column or row could otherwise be duplicated inside it. A row-generated rectangle commutes with the same preimage operation, directly from its two set comprehensions. Hence the whole cone upstairs is precisely $L P L^\top$ as $P$ varies downstairs.

Take optimal column and row strategies $w_i,p_i$ of the inner games. Thus $B_iw_i\ge t_i\mathbf1$ and $p_i^\top B_i\le t_i\mathbf1^\top$. Lift $\bar R$ by $R_{xy}=\bar R_{ij}p_j(y)$ for $x\in H_i,y\in H_j$. This preserves row sums and gives $RB_q(D)\le L\bar R\bar B L^\top$. Conversely let $U$ have column $i$ equal to $w_i$ supported on its fiber. Then $U^\top L=I$, $B_q(D)U\ge L\bar B$, and $\bar R=U^\top R L$ preserves the row sum. Compress (7) by $U^\top(\cdot)U$ to get (7) downstairs, including exactly the same $P$. This proves (8). For the ordinary game, distribute the quotient column mass according to $w_i$ for one direction. For any distribution of those masses, some row in each block scores internally at most $t_i$ times its mass, proving the other.

To see necessity, note $0<t_i\le q/2$ by a uniform lower test and $w^\top B_i w\le\|w\|^2+q(1-\|w\|^2)/2$. The cycle context has $\Omega=J$ and no missing rectangle. Its optimum is $1/\nu(\bar B)$, by constant-row lifting of a minimizing strategy and testing against $ww^\top$ for a maximizing one. Both strategies can be chosen strictly positive. Indeed the equations $d_i z_i+qz_{i+1}=1$ with $d_i=t$ at one slot and $1$ elsewhere have a cyclic solution in $[0,1/q]$. Compose the maps $u\mapsto(1-d_i u)/q$ around the cycle and use the intermediate value theorem. Each output is positive. Reverse the order for the transpose and normalize both solutions, whose totals agree by pairing. If $t$ increases, pair the old positive column strategy with the new positive row strategy. This strictly increases the game value, so strictly decreases the observed optimum. $\square$

For instance $C_{q+1}\mapsto C_{q+1}[I_a]$ changes each LP optimum from $1$ to $a(q+1)/(qa+1)$ by the constant row and column sums. This is why a feasibility lift is different from equality of optima. The scalar law also allows arbitrary nesting of Theorem 1's weighted factors, singletons and any other weighted-CH factors, followed by any arc deletions. The game value is nondecreasing in the entries of $\bar B$, so $t_i\le1$ suffices. For the MASTER programs this monotonicity runs in the opposite direction by (7).

## 6. QUAD has a complete one-variable statistic

This section uses [S6 §2](../wave17_s6_ch3_all_s_quadpe_2root_and_om3dv/report.md) with the strict two-step matrix $N$. For $s\ge1$ let
$$
 D=\big[sA-A^\top-\tfrac{s-1}2(N+N^\top)\big]w,\qquad
 C=s w^\top(A-N)w,\qquad
 F(y)=C-D^\top y+\tfrac12\|y\|^2,\quad -sw\le y\le w .
$$
Here $D$ denotes a score vector locally. Write $H_W(t)=t^2/2$ for $-sW\le t\le W$, and $+\infty$ outside. Define
$$
 f(t)=\min_{\sum y=t}F(y),\quad
 H_W^*(r)=\max_{-sW\le t\le W}(rt-t^2/2),\qquad
 E_G(r)=H_W^*(r)+\min_y(F(y)-r\sum y).
$$
Thus $E_G(0)$ is ordinary QUAD. A singleton has $E\equiv0$. Each minimizing coordinate is $\operatorname{clip}(D_i+r,-sw_i,w_i)$, including at zero mass.

**Theorem 5 (translation, testing and substitution).** For graphs of directed girth at least four and complete substitutions,
$$
 E_{G[H_i]}(r)=E_G(r)+\sum_i E_{H_i}(r+D_i(G)),                  \tag{9}
$$
where the outer weights are the inner totals. For equal total mass the whole function $E$ is complete for the observation “ordinary QUAD value in every one-slot substitution context.” Moreover
$$
 \sup_r E_G(r)=\max_{-sW\le t\le W}\{f(t)-t^2/2\}.             \tag{10}
$$
Thus $E\le0$ is exactly the universal condition for replacing a singleton without increasing ordinary QUAD in *any* context. It is closed under arbitrary full substitution. A violation is witnessed by just one extra vertex.

*Proof.* An external two-step walk cannot leave a block and return because the base has no digon. Between different blocks strict two-step incidence is exactly the lifted base incidence. A middle point in an endpoint block only witnesses an existing arc. Put $Y_i=\sum_{x\in H_i} y_x$. Then
$$
 F_{G[H_i]}(y)=F_G(Y)+\sum_i\big(F_{H_i}(y_i)-Y_i^2/2\big).
$$
In $F_G(Y)$ the quadratic terms cancel the subtractions. Minimize independently after subtracting $r\sum Y_i$, obtaining (9). For (10), put $t=\operatorname{clip}(r,-sW,W)$ to bound $E_G(r)$ from above by $f(t)-t^2/2$. Conversely at any prescribed $t$, choose $r$ so the sum of clipped coordinates equals $t$. The sum is continuous and sweeps the entire box of totals. Then $H_W^*(r)\ge rt-t^2/2$ gives the reverse bound.

For $r\ge0$ add a universal sink of mass $x=r/s$. The additional cost for new coordinate $z$ is $sWx-sx\sum y+Wz+z^2/2$. Minimizing over $-sx\le z\le x$ gives $H_W^*(r)-r\sum y$. For $r\le0$ add a universal source of mass $x=-r$ instead. The additional cost $sWx+x\sum y-sWz+z^2/2$ gives the same formula. Neither operation adds a strict two-step pair. The unshifted optimum in the extended graph is therefore exactly $E_G(r)$. A singleton with the same total mass in that slot gives zero. Combined with (9) this proves both completeness and necessity. $\square$

**Finite exact test at fixed weights.** Sort the knots $-sW,W,-sw_i-D_i,w_i-D_i$. Between successive knots $E$ is quadratic and
$$
 E'(r)=\operatorname{clip}(r,-sW,W)-\sum_i\operatorname{clip}(r+D_i,-sw_i,w_i).
$$
It is constant on the two exterior rays. Test every knot and the interior zeros of the derivative on concave pieces. Rational data need only rational operations. The entire test composes by shifted addition, even through deep towers.

### New consequence for arbitrary inner blocks

**Theorem 6.** All weighted posets, all weighted DAGs in which every comparable pair is at directed distance at most two, and the weighted directed square have $E(r)\le0$ for **all** $r$ and all $s\ge1$. They may be nested arbitrarily and substituted inside **any** ordinary QUAD instance with no increase. No separate isotonicity or up-set hypothesis is required. This asserts the exact penalty needed for substitution, without asserting the extra constraints of `StrongQuadSionPE`.

*Proof for posets.* We supply the ordinary sign argument to make the upgrading step explicit. For a transitively oriented poset put $d_i=w(O_i)$ and $l_i=w(I_i)$. The weighted inequality
$$
                 2\sum_i w_i\min(d_i,l_i)\le w^\top Aw         \tag{11}
$$
follows first with unit weights by induction on edges. In a longest nontrivial chain the first vertex has positive out-minus-in degree, the last negative, and this difference strictly decreases. Consecutive edges are covers. If an adjacent positive-to-negative transition occurs, removing its edge preserves transitivity and does not change either endpoint minimum. If there is a tie vertex of difference zero, remove the two flanking covers. The minimum drops by one at that vertex only. Both steps give (11) by induction. Deleting these covers cannot destroy an edge required by another surviving two-step chain, by the definition of a cover. Use independent copies for integer weights, scaling for rationals, and continuity for reals.

Let $P=\{i:s d_i-l_i>0\}$ and $M$ its complement, discarding zero masses. There is no $M\to P$ edge. With weights multiplied by $s$ on $M$, the sign of the new divergence still has positive set $P$. At a maximal member of $P$ and a minimal member of $M$ the new divergence is exactly $s d_i-l_i$. Monotonicity along chains gives the rest. Apply (11) to the new weights. With $e$ denoting old weighted arc sums this gives
$e(P,P)+s^2 e(M,M)\le s e(P,M)$.
Choosing $y=w$ on $P$, $y=-sw$ on $M$ makes $C-D^\top y$ exactly the left side minus the right.

Refine each vertex into a transitive chain of $k$ equal masses. This is again a poset. Apply the last linear estimate there, so the remaining cost is at most $s^2\sum_i w_i^2/(2k)$. A chain has constrained minimum $t^2/2$ at each total $t$. Indeed
$$
 F(y)-(\sum y)^2/2=\sum_{i<j}(w_i-y_i)(sw_j+y_j)\ge0,
$$
and filling the coordinates from $-sw_i$ to $w_i$ in order attains zero on the right. Thus refinement leaves ordinary QUAD unchanged by (9)–(10) or direct minimization at fixed totals. Let $k$ increase. The unrefined optimum is nonpositive. Both one-vertex extensions of a poset are posets, so Theorem 5 gives the whole profile.

*Proof for the DAGs.* Compare with the transitive closure at the **same** $y$. A new arc $i\to j$ replaces one old strict two-step gap. For $s>1$ write $\sigma=s/(s-1)$ and $a=\sigma-y_i/w_i$, $b=\sigma-y_j/w_j$ for positive masses. Then $b/a\le s^2$. Since $C=\sigma w^\top D$, the old minus new pair cost divided by $w_iw_j$ is
$-(s+c)a+(1-c)b$, $c=(s-1)/2$.
This is nonpositive for $c\ge1$, and otherwise follows from
$$
 c-\frac{s^2-s}{s^2+1}=\frac{(s-1)^3}{2(s^2+1)}\ge0.
$$
Zero masses contribute zero, and $s=1$ follows by taking $s\downarrow1$ with $y$ fixed. This pointwise comparison persists after subtracting the same linear term and minimizing, so the whole profile is dominated by the poset's.

*Proof for the square.* Subtract $u=\min w_i$ from all four weights. The score matrix and its transpose kill $\mathbf1$, and $A-N$ does too in both orientations. Hence $C,D$ are unchanged. On the residual support the cost is at most that on the induced DAG, since keeping an extra directed strict two-step pair changes cost by
$-s w_iw_j+(s-1)(y_iw_j+y_jw_i)/2\le-w_iw_j$.
The induced graph is covered above. For totals in the residual box reuse its witness. Above that box start at $y'=w'$ and add $c\mathbf1$ up to $c=u$. Below it start at $y'=-sw'$ and add $c\mathbf1$ down to $-su$. The cost increment is $c\sum y'_i+2c^2$, at most $4c\sum y'_i+8c^2$, the increment in the scalar penalty. Apply (10). $\square$

### From the old two-cap inequality to the all-$q$ complementary pencil

The earlier [Turn 42 §5.3](../dag_turn42_uhp_datg.md) and [Turn 52 §4, (18)](../dag_turn52_global_datg.md) already study the two-cap functional $\Phi_1$. The following identity places it and Gate 4 in a single exact substitution law. Let $q\ge3$, $s=q-1$, $K=B_q-J$, $F_0=J-I-A-A^\top$. For symmetric $0\le Z\le F_0$ put
$$
 M=K+Z,\qquad D=Mw,\qquad C=\frac{q-1}{q-2}w^\top Mw.
$$
Use the same $F(y),E(r)$ definition. For $0\le b\le W$, $r=W-qb$, and $a_i=(Aw)_i+(Zw)_i/q$ one has
$$
 -\frac{2}{q^2}E(r)=
 \sum_i\big[(b-a_i)_+^2-(b-a_i-w_i)_+^2\big]
 +\frac{w^\top(F_0-2Z/q)w}{q(q-2)}-b^2 .                    \tag{12}
$$
Indeed put $y_i=w_i-qz_i$, $0\le z_i\le w_i$. The variable cost is $q^2\sum_i[z_i^2/2+(a_i-b)z_i]$. Minimize by clipping. The constant part is $q^2 b^2/2-(q w^\top F_0w-2w^\top Zw)/(2(q-2))$, using $2 w^\top Aw=W^2-\|w\|^2-w^\top F_0w$. This proves (12).

At $Z=0$ this recovers $\Phi_1$. Take $H_j$ to be positive reach through $j$ with diagonal removed, $a=\lfloor q/2\rfloor$, $c=q-a$, and $Z=J-I-\operatorname{Sym}(H_a+H_c^\top)$. On a $q$-free graph the two complementary reaches are disjoint entrywise, giving $0\le Z\le F_0$, and $M=\overline G_q$ exactly. At $q=3$ this is S6's $s=2$ matrix. Increasing $Z$ increases the cost pointwise because $(\sigma w-y)^\top Z w$ is monotone. This records the direction of implication and the exact cost of a missing observation. The two choices $Z=0$ and $Z$ from complementary reach compose by (9) because their matrices and costs split across blocks. For the reach endpoint, leaving and returning to a block within the radii would give a forbidden short base return.

In particular, recording the diagonal $t_i$ in (8) and retaining the translation $D_i$ in (9) are different operations. The latter cannot be replaced by storing only an unshifted minimum.

On the class of **all** $q$-free graphs the all-weight, all-shift test $E\le0$ for this last $M$ is equivalent to universal $(q-1)^2$ clipping. In one direction drop the nonnegative quadratic at $r=0$. The resulting minimum is $(\sum w_i D_i^+-s^2\sum w_i D_i^-)/(s-1)$. Conversely apply clipping to equal transitive refinements and use the $O(1/k)$ argument from Theorem 6. Adding either apex preserves $q$-freeness and creates only the prescribed $s,-1$ cross coefficients, so the previous apex calculation applies. Universal clipping excludes $Mw>0$ for a probability $w$, and $M\ge K$ entrywise, yielding weighted CH. [Capstone Gate 4](../../../LeanCH/DATG/Capstone.lean#L624) only asks for clipping on strictly positive score instances. This universal version is a sufficient target. No equivalence of unrestricted CH to that stronger target is claimed.

## 7. Two vector boundaries

### Tournament circulation

For a tournament $T$ let $B$ have one row per arc and one column per **directed** triangle, with entries given by incidence. Put $h=B\mathbf1$ and let $\partial$ denote outgoing minus incoming arc mass. The [actual coboundary operator](../../../LeanCH/DATG/DoublyRegStripAndPairwiseC3.lean#L2629) is $BB^\top$. Finite LP duality gives
$$
\begin{aligned}
 \mathcal L(T)
 &=\min_{w\ge0,\,\theta\ {\rm free}}
 h^\top w+\sum_{uv\in E}[2+\theta_u-\theta_v-(BB^\top w)_{uv}]_+\\
 &=\max\{2\mathbf1^\top x:0\le x\le1,\ \partial x=0,\ BB^\top x\le h\}.
                                                               \tag{13}
\end{aligned}
$$
Indeed, attach $w$ to the last inequality and add $\theta^\top\partial x$. Maximizing over the box gives exactly the positive parts. Both finite programs are feasible and the primal is bounded.

**Theorem 7.** In $T=T_0[S_i]$ let $z$ run over cross arcs with the box and triangle-average inequalities of (13) restricted to cross triangles. For each $S_i$ define $f_i(b)$ by the maximum in (13) on its internal arcs with $\partial x=b$, using $-\infty$ for infeasibility. Then
$$
 \mathcal L(T)=\max_z\left[2\mathbf1^\top z+
              \sum_i f_i\big(-(\partial z)|_{S_i}\big)\right].  \tag{14}
$$
A directed triangle is internal or uses three different blocks, since all arcs between two blocks agree in orientation. Thus the box and the entire matrix inequality split, and the displayed divergences are exactly the remaining coupling. Restrict any solution for one inequality and join the optimizing flows for the other. In particular a transitive pair permits zero internal flow at $b=0$ and unit flow at $b=(1,-1)$. A table retaining just balanced flows discards that choice. For a concrete coupling take the base triangle with the first vertex expanded to $u\to v$ and other vertices $a,b$. Send $1/3$ around $u\to v\to a\to b\to u$. Each directed triangle sees at most $2/3$. The internal imbalance is nonzero. $\square$

**A distinction relevant to Gate 15.** $B^\top x\le\mathbf1$ implies the averaged constraint, and the converse fails even with balance. In the rotational tournament on seven vertices with steps $1,2,3$, send $1/2$ around $0\to2\to4\to0$ and zero elsewhere. The three active arcs lie in $2,2,3$ triangles, respectively, by listing the two remaining steps summing with the first to seven. On an active arc the left side is $(h_e+2)/2\le h_e$, on any other arc each incident triangle sees at most one active arc. Yet the active triangle has sum $3/2$. This separates feasible sets. It says nothing by itself about a gap of optimum values.

The embedding argument in [S4 §3.1](../wave17_s4_frontier3_lpcob_scc_and_shadow_star/report.md) is best read as a **sufficiency** argument. Here are the steps that recover the diagonal. Extension by zero preserves (13) on an induced enlargement. Each new triangle sees at most one old arc. Replication of a feasible $x$ of an $n$-vertex host on all cross arcs of equal transitive blocks of order $K$, with zero internal flow, also preserves (13). Balance scales by $K$ and the averaged constraints on cross arcs scale by $K$. A bound $\binom{nK+O(1)}2$ on such enlargements thus gives $\mathcal L(T)\le n^2/2$ after division by $K^2$. There is still $n/2$ of slack relative to the finite coboundary target.

For an Eulerian $4$-free digraph $D$, orient every missing pair along any two-step path when one exists, breaking remaining ties arbitrarily. Opposite demands would give a closed four-walk. A directed triangle in the host has at most one original arc. Thus $\mathbf1_{E(D)}$ is feasible and $4|E(D)|\le n^2$. Apply **this last bound again** to the graph replacing each vertex by the circulant on $4k$ points with steps $1,\dots,k-1$. It stays Eulerian and $4$-free by projection and the internal step bound. The arc count is $(4k)^2|E(D)|+n(4k)(k-1)$. Division and passage to the limit give $4|E(D)|\le n(n-1)$, the input of the [catalogued diagonal recovery equivalence](../../../LeanCH/DATG/GeneralReductionsAndTransfer.lean#L770). This explains how the asymptotic argument reaches weighted Eulerian CH4 without establishing the converse implication back to the whole coboundary relaxation.

### Backward paths, prices and shared capacities

In a $k$-free graph, let the hyperedges at $v$ be the $k$ vertices preceding $v$ on a length-$k$ walk ending there. Write $\tau^*$ for the minimum total nonnegative price giving each hyperedge price at least one, $\nu$ for the maximum number of disjoint hyperedges. The fixed-price question underlies the thresholds in [BF-Cut, Thm 3](../wave16_s5_doubly_reg_cutatom_window_closure/report.md). It has an exact substitution formula even without a minimum cut.

**Theorem 8.** Let the base and every factor of $G[H_i]$ be $k$-free and let $v\in H_b$. For fixed prices let $m_i(r)$ be the cheapest directed path on $r$ vertices in $H_i$ for $i\ne b$, charging all its vertices. Let $m_b(t)$ be the cheapest $t$-edge path to $v$ inside $H_b$, excluding $v$, with $m_b(0)=0$. An absent type has price $+\infty$. Then the cheapest global hyperedge costs
$$
 \min_{i_1\to\cdots\to i_j\to b,\ \sum r_a+t=k}
          \left(\sum_{a=1}^j m_{i_a}(r_a)+m_b(t)\right),          \tag{15}
$$
where $j=0$ is allowed, $r_a\ge1$ and $t\ge0$. The following two optimizations are exact.

* For covering retain the function $C_i(\alpha)$ giving the least price sum in block $i$ forcing **simultaneously** $m_i(r)\ge\alpha_r$ on all available positive types, $0\le\alpha_r\le1$. Then minimize $\sum C_i(\alpha_i)$ subject to the sums in (15) with $\alpha$ in place of $m$ being at least one on every realizable schedule. Use zero for the terminal type of length zero.
* For packing retain the feasible vectors of total segment weights by positive type under vertex capacities one inside each block, always excluding $v$. Give each realizable schedule a weight. Its contributions must sum in each block to one of these feasible vectors, with a contribution of its weight to every positive type used. Maximizing the sum of schedule weights gives the fractional packing number. Requiring both schedules and local path multiplicities integral gives $\nu$.

*Proof.* Collapse consecutive equal block labels. No block can recur, since it would witness a short closed walk downstairs. Every choice of internal paths of the prescribed types joins, since all external joins are complete. This proves (15). Truncating each minimum to one preserves all unit covering constraints. Conversely choose optimal local prices for the specified lower bounds and apply (15). For packing, restriction is immediate. For a schedule of positive weight choose, independently at each used block, a segment with probabilities proportional to the local path weights for that type. Multiply the resulting product distribution by the schedule weight. Summation restores every prescribed path load by the matching of type totals, hence the vertex capacities. For integers assign the occurrences of each type bijectively to its local path copies. $\square$

Two singleton segments or one two-vertex segment fit a transitive pair. The joint constraint is $u_1+2u_2\le2$. Independent coordinate maxima lose it. Even the optimum changes under blowup. At a root in $C_{k+1}[I_a]$ one preceding layer covers all walks, and the $a$ constant clone indices provide disjoint hyperedges. Both optima are $a$.

**A direct price proof across a cut.** Let $X,S,Y$ be a minimum strong cut of size $s=|S|$ with $X,Y$ nonempty and no $Y\to X$. Put $v\in X$, $A=I(v)\cap S$, $a=|A|$. For $k\ge2$ a single $y_0\in Y$ of distance at least $k+1$ to $v$ suffices for
$$
            \tau^*_D(v)\ge \tau^*_{D[X]}(v)+a .               \tag{16}
$$
This is also implied by the earlier far-set packing theorem, since $y_0$ has at least $s$ successors, none in $X\cup A$, and at least $a$ in $Y$ at distance at least $k-1$ from $A$ in $D-X$. The point here is the choice of which prices to restrict.

Indeed restrict **the original cover** $p$ to $X$ for the first term. For the second put $\phi(v)=0$ and elsewhere take the minimum of one and the cheapest price to $v$ in at most $k-1$ edges, excluding $v$. Along $u\to z$ one has $\phi(u)\le p_u+\phi(z)$, since the sole overflow is a $k$-edge path and is covered. With $Z=\{\phi<t\}$, $0<t\le1$, the length of the set of thresholds with $u\in\partial^- Z$ is at most $p_u$. Here $\partial^-$ means the external vertex in-boundary. At each threshold
$$
 |\partial^- Z\setminus X|
 \ge a-|A\cap Z|+|\partial^-(X\cup Z)|-s+|S\cap Z|
 \ge a .
$$
Indeed $A\setminus Z$ contributes in $S$, and the $Y$ part of the larger set's boundary contributes in $Y$. The far vertex is outside both the larger set and its boundary, so minimality gives $|\partial^-(X\cup Z)|\ge s$. Integrate, or sum over the finitely many threshold intervals. The invalid D81 step would restrict the *drops of the global potential* to the inside. Here the inside never uses them. This does not remove the far-vertex assumption.

## 8. A matching theorem for the remaining capacity problem

Return to (6). The next result distinguishes three genuinely different versions even on the sharp boundary. Permit arbitrary bipartite cross relations as in Theorem 2, require full $P_v$ rows, and require $h\ge2$ in every pair. Write $F$ for the simple undirected graph on centers with $uv\in E(F)$ iff $O(u)\cap O(v)=\varnothing$, $u\ne v$.

**Theorem 9.** Suppose every outdegree is $d_0\ge1$ and $n=qd_0+1$. Define $p=(B_q^\top)^{-1}\mathbf1$. Then (6) in this version is feasible **if and only if** $p$ is the degree vector of nonnegative edge weights on $F$. Equivalently $p\ge0$ and for every independent set $S$ in $F$,
$$
                 p(S)\le p(N_F(S)).                              \tag{17}
$$
Every feasible instance admits a representation using only $h=2$. When both degrees are $d_0$ $p=\mathbf1/n$ and (17) is the fractional perfect matching criterion.

*Proof.* The integer determinant of $I+qA$ is one modulo $q$, so the inverse exists. Pair the defining equation with $\mathbf1$ to get $\sum p=1$. At uniform weights equality is forced in every positive pair and at every **joint** vertex capacity, exactly as in Theorem 3. The stationary-law argument there proves that each shore partitions into precisely $h$ disjoint full $P_v$ sets. The centers therefore form an $h$-clique of $F$. If $r_v$ is the total weight of shore occurrences of center $v$, then the joint loads give $B_q^\top r=(q+1)\mathbf1$. Thus $r=(q+1)p$. On each shore give every edge of its center clique weight $\lambda/((q+1)(h-1))$. Summing gives degrees $p$.

Conversely for an edge $uv$ of weight $\gamma$, use two copies of $P_u\sqcup P_v$ as shores. Connect the four parts by complete joins in the cyclic order
$$
        P_u^L\to P_u^R\to P_v^L\to P_v^R\to P_u^L .
$$
This has no digon and each row is a full fan. Take $h=2$ and $\lambda=(q+1)\gamma/2$. Summed center weights are $(q+1)p$, so all joint capacities are met exactly. Since $\sum\gamma=1/2$ the reward is $q+1$.

To verify (17), split the vertices into left and right copies with supplies and demands $p$, and allow shipment along both orientations of $F$. A feasible shipment yields the desired weights by averaging opposite flows. Edge weights also give a shipment by copying in each direction. The cut inequalities are $p(U)\le p(N_F(U))$ for all $U$ by max-flow min-cut, using capacity two on the allowed arcs. They follow from (17) applied to $U\setminus N_F(U)$, which is independent and has neighbors only in $N_F(U)\setminus U$. Necessity follows by summing degrees. $\square$

**Examples and a second obstruction.** In $C_{qd_0+1}^{1,\dots,d_0}$ the pairs $\{i,i+d_0\}$ are disjoint-neighborhood pairs. Weight each by $1/(2n)$. Thus the joint theorem succeeds on the entire family that defeats separate loads. For $q=2$ the regular tournament on $\mathbb Z/7$ with steps $1,2,4$ has $F$ empty, because the six ordered nonzero step differences are all distinct. There is no claim of a corresponding obstruction from this tournament at $q\ge3$.

Now require each cross arc to come from a positive lift walk of length at most $a$ or $b$ according to direction, with $(h-1)(a+b)\le q$. At the tight boundary with $d_0>1$, **each of $a,b$ must be at least two**. Indeed if $a=1$, every primary $x^0$ on the source shore must see its own $P_x$ on the opposite shore. The source contains $hd_0$ primaries, the target only $h$ secondaries. This is impossible. Consequently every such pair of positive weight has $h\le1+\lfloor q/4\rfloor$. In particular, even the joint rule restricted to these short paths and $h\ge2$ fails on every such tight circulant at $q=3$. The unrestricted four-part construction above uses abstract cross relations, which explains the difference. The analytic recurrence alone cannot supply the missing incidence structure.

## 9. Strategic audit

### The closest all-$q$ route

My first choice for unrestricted CH is **S1's $\Omega_{q+1}$ pure linear program**, allowing both twin directions. This is a judgment about the number of simultaneous constraints still needing a proof. A feasible unit row sum gives the conclusion directly by testing (7) against $ww^\top$ and using $\Omega\le J$. There is no square allocation to coordinate. On the other hand, the following exact dual quantifier is why I would assign no probability of success from the numerical counts.

For $X=X^\top\ge0$ entrywise write $y_i=\min_j(B_q X_{i,:}^\top)_j$. Unit feasibility is equivalent to
$$
          \sum_i y_i\le \langle\Omega,X\rangle                 \tag{18}
$$
for **every** such $X$, restricted in S2 by $\langle P,X\rangle\ge0$ on its generators. To see this, take the convex set of symmetrized products of row-stochastic matrices, add the square cone and the nonnegative symmetric orthant. It is closed as a compact polytope plus a polyhedral cone. Separation gives a nonnegative symmetric functional nonnegative on the generators, and minimization over independent rows gives the left side. Scaling down establishes equivalence with $c\ge1$. CH itself needs just the rank-one test against the **full** budget $J$. A counterexample to (18) would have to be evaluated separately for CH.

* **S1.** The shell identity in §3.6 uses the extra forbidden length $q+1$. On $C_{q+1}$ the two antipodal routes have lengths $(r,r)$ for $q=2r-1$ and $(r,r+1)$ for $q=2r$. The unrestricted shell sum would charge an unordered unit pair four or three times respectively against budget two. The cycle has an easy certificate anyway. The unresolved issue is paying this overlap simultaneously with missing entries elsewhere. The proper-induced weighted hypothesis in the ball proof must also be carried through any induction. D79 and W70 exclude simply fixing the support at radius one.
* **S2 and DNN.** The escape inequality is valid by weighted induction on the support. At odd $q$ its extra half entries still require payment. Even at even $q$, a closed rectangle inequality bounds the **whole class sum**. It need not bound the singleton expression with the same singleton diagonal charge. For example two identical mask rows in a class $U=\{i,i'\}$ missing a singleton $b$ allow $X_{ib}=X_{bi}=1$, $X_{i'i'}=2q$ and all other entries zero on these indices. Every scale $1/q,1,q$ on $(U,\{b\})$ passes, while the singleton square on $(\{i\},\{b\})$ fails. Such rows arise by independently duplicating a missing endpoint. This illustrates the logical step even without asking for a positive floor. In the one-sided mask a common predecessor alone does not make a clique. Repeated use of a valid closed diagonal still needs a global budget. W69 is a reason to keep arbitrary rank in view.
* **Tournament LP.** Equation (13) is strictly looser in feasible points than imposing every directed triangle separately. Gate 14 was refuted by D80. The successes of [S4 §3.2–3.5](../wave17_s4_frontier3_lpcob_scc_and_shadow_star/report.md) on its killers are important evidence for a different sufficient condition. The unequal substitution argument involves bounded mean-zero inner potentials and a separate cross inequality. Equation (14) shows where external imbalances enter. The weighted Eulerian conclusion still leaves the general minimum-degree problem.
* **QUAD.** The function $E$ is piecewise quadratic. Pure linearity is already false as a description of the objective. Checking only unshifted instances of selected blocks does not certify their use in arbitrary contexts. For example two isolated vertices of mass one have $E(0)=0$ and $E(1/2)=-1/8$, while the singleton of mass two has both values zero. The apex distinguishes them. The all-graphs unshifted conjecture would suffice by the apex argument. Theorem 6 and (12) identify the missing general inequality. They do not supply the up-set witnesses or solve the dense-in, cyclic-out case of W72. Fixed truncation of the circulation hierarchy also runs into D82.
* **Global bidirectional and strong cuts.** [S3](../wave17_s3_global_bidir_conv_ch4_closure/report.md) properly uses both directions. Conservation of $\sum(d^- -d)=0$ for out-regular graphs controls a signed total. It supplies no incidence assignment of the available terms to the deficits. Cross pairs already present in two-step reach and nested successor sets explain why the corrections matter. D78 rules out every fixed forward horizon for the stated charging scheme. Equations (15)–(16) keep actual shared capacities and avoid the D81 projection. Neither the far-vertex hypothesis nor W71's scalar ceiling disappears by that change.

### An exact correction to the all-$R$ witness in S2

The **conclusion** of [S2 Thm 0B(ii)](../wave17_s2_allq_master_nhd_lp_bessel/report.md) survives. Its asserted constant row floor does not. Here is a corrected proof for the whole family, separate from the live three-scale conjecture.

Let $R\ge1$, $q=2r\ge14R$, $s=q+1$. Take $C_{q+1}$ labeled $0,\ldots,q$ and a new vertex $s\to2$. Both masks at $p=q$ have just the missing rectangle $K\times\{s\}$ and its transpose, $K=\{0,r+2,\ldots,q\}$. Indeed the cycle is fully visible, the source reaches $2,\ldots,r+1$ and shares a successor with $1$. Thus $K$ is a single row class and the only nonempty closed rectangle is the indicated pair. Set
$$
 X_{CC}=J+(E_{12}+E_{21})/q,\quad X_{ss}=0,\quad
 X_{si}=X_{is}=(q+1)v_i,\quad
 v_0=1,\quad v_j=\frac{1-(-1/q)^{j-1}}{q+1}\quad(1\le j\le q).
$$
The source floor is $s$ by $v_0+qv_1=1$, $v_j+qv_{j+1}=1$ for $1\le j<q$, $v_q+qv_0\ge1$, and $qv_2=1$. In an old row the cycle minimum is $s$ because there is an unaffected adjacent pair. The new column costs $q+X_{is}+\mathbf1_{i=1}$. Hence
$$
 y_i=s-\begin{cases}q^{-(i-1)}&3\le i<q,\ i\text{ odd},\\0&\text{otherwise}.\end{cases}
$$
Already $y_3=s-q^{-2}$. For every scale in $[1/R,R]$ the smaller possible diagonal payment is at least $r^2/R\ge 7q/2>2(3q/2+2)\ge2\sum_{i\in K}X_{is}$, since every tail term after $0$ is at most $1+1/q$. The visible off-block entries are indices $1,\ldots,r+1$. Summing their geometric progression gives
$$
 \langle\Omega,X\rangle-\sum_i y_i
 =\frac2q-\frac{q-1+2(-1/q)^r}{q+1}
                   +\sum_{j=1}^{r-1}q^{-2j}<0 .
$$
Indeed the positive terms are at most $2/q+1/(q^2-1)$ and the subtracted fraction is at least $(q-3)/(q+1)$. This repairs the separation with no change to the range of $R$. The growing scale $q$ is outside that interval.

## 10. An all-$q$ return inequality without a grading

There is a way to keep part of the bipartite proof when even returns are present. It gives an independent unconditional result on the literal, unweighted side.

**Theorem 10 (mean length of even returns).** In a finite $d$-out-regular graph, $d>0$, take **any** stationary probability $\mu$ for the uniform successor walk. For an arc $e=z\to y$, let $\kappa_e$ be half the shortest positive even closed walk starting with that arc, with value $+\infty$ if absent. Then for every integer $h\ge1$,
$$
              \sum_{z\to y}\mu_z\mu_y\min(h,\kappa_{zy})\le1.  \tag{19}
$$
In particular, on a strongly connected graph the $\mu_z\mu_y$-weighted mean of $\kappa$ is at most $1/(d\|\mu\|_2^2)\le n/d$. Every arc there has $\kappa\le n$ by doubling a simple cycle containing it. In a regular graph with both degrees $d$ the ordinary mean is at most $n/d$. Equality is possible on every odd directed cycle and on its equal independent blowups.

*Proof with exact remainder.* Use $R_j(x)$ as in Lemma A, now on a single vertex set, and $F_j=\sum_x\mu_x\mu(R_j(x))$. For each $x,z$ set $U=\{y:z\in R_j(y)\}$. There is an exact disjoint count
$$
 |O(z)\cap R_{j+1}(x)|
  = |O(x)\cap U|+|(O(x)\cap O(z))\setminus U|+s_j(x,z),        \tag{20}
$$
where the nonnegative integer remainder is
$$
 s_j(x,z)=\begin{cases}
 |O(x)\setminus(U\cup O(z))|& O(x)\cap U\ne\varnothing,\\
 |(O(z)\cap R_{j+1}(x))\setminus O(x)|&\text{otherwise}.
 \end{cases}
$$
In the first case the left side is $d$ by concatenation, equal to $|O(x)|$. In the second use $O(x)\subseteq R_{j+1}(x)$. Average (20) with weights $\mu_x\mu_z/d$. Stationarity gives $F_{j+1}$ on the left and $F_j$ from the first term. In the second term the sum over $x\to y$ replaces $\sum\mu_x/d$ by $\mu_y$. The exclusion $y\notin U$ is exactly $\kappa_{zy}>j$ on $z\to y$. Starting at $F_1=\sum_{z\to y}\mu_z\mu_y=d\|\mu\|_2^2$ now gives
$$
 1=\sum_{z\to y}\mu_z\mu_y\min(h,\kappa_{zy})+
     \sum_{j=1}^{h-1}\sum_{x,z}\frac{\mu_x\mu_z}{d}s_j(x,z)
     +(1-F_h).                                                 \tag{21}
$$
This proves all assertions, using Cauchy–Schwarz and the fact that the first even return on an odd cycle of order $n$ is of length $2n$. $\square$

**A degree-only sufficient class allowing short even returns.** Given minimum outdegree $d>0$, prune to any spanning $d$-out-regular subgraph. Fix $h>q$ and put $b_e=(h-\kappa_e)_+$. Let $\Delta$ be the maximum, over vertices, of the sum of $b_e$ on **both** incoming and outgoing arcs in the pruned graph. Then
$$
                         n\ge hd-\Delta/2 .                     \tag{22}
$$
In particular $\,\Delta<2(h-q)d\,$ proves the literal conclusion $n>qd$ on a $q$-free graph. Equality of the degree threshold also suffices if the pruned graph is not in-regular or some vertex has smaller incidence sum. Indeed (19) gives
$$
 1\ge hd\|\mu\|_2^2-\sum_{z\to y}b_{zy}\mu_z\mu_y
   \ge (hd-\Delta/2)\|\mu\|_2^2 .
$$
Use $2uv\le u^2+v^2$, and for a positive coefficient use $\|\mu\|_2^2\ge1/n$. Equality in this last step requires uniform stationarity and hence in-regularity. The incidence bound must then be tight everywhere. This proves (22) including the strict cases. For $h=q+1$, only even cycles of length at most $2q$ contribute on a $q$-free graph, since a nonsimple return through that length would split into two closed walks each longer than $q$. An edge on several such cycles is charged only for its shortest one.

For example, start with $2q$ cyclic cells of size $d\ge2$ with complete forward joins. Delete one arc $u\to v$, add one new vertex $z$, join $u$ to $z$, and join $z$ to **all** $d$ vertices of the cell containing $v$. Every original vertex lies on a $2q$-cycle, but the new intermediate vertex lies on none. All original arcs remaining on these cycles have charge one for $h=q+1$, and all new arcs have charge zero. Thus $\Delta\le2d$ and the strict case applies. The graph has closed walks of lengths $2q$ and $2q+1$, so periodicity cannot explain this certificate.

**Necessary conditions on a smallest literal counterexample.** Put $d=\lceil n/q\rceil$. Every choice of exactly $d$ outgoing arcs per vertex is strongly connected, since a proper sink component would be a smaller counterexample. Its cycle lengths have gcd one. Indeed if the gcd were $\ell>1$, assign to each vertex a path length from a fixed root modulo $\ell$. Appending a common return path shows this is well defined, and a cycle visits every residue. This gives case 1 of Theorem 1. No such choice can have the selected-successor structure either. Moreover **every** choice has $\Delta\ge2(h-q)d$ for each $h>q$, strictly so for an irregular choice or a nonconstant incidence sum. In particular it must retain an even cycle of length between $q+1$ and $2q$. These constraints hold after *arbitrary* degree-preserving choices of the retained neighborhoods.

### The highest-leverage next move

**Build a joint allocation theorem for the pairs at the two complementary radii in S1.** Start with exact costs, including the collision of the two directions. Let $a=\lfloor(q+1)/2\rfloor$, $b=q+1-a$. For an unordered distinct pair at distances $u,v$, put $f(t)=2\mathbf1_{1\le t\le a}+\mathbf1_{a<t\le b}$. The forward shell calculation budgets $f(u)+f(v)$. The available amount is $2\Omega_{ij}$. On $q$-free graphs the only negative correction to the forward budget comes from $u+v=q+1$ with $\{u,v\}=\{a,b\}$, of size two when $a=b$ and one otherwise. Twin completion supplies the positive corrections. This follows by considering distances above $b$, then the two distances at most $b$ and using $u+v\ge q+1$. In the case $u=v=b>a$ the two halves already add to two.

Use that correction **once per unordered pair**, and keep a joint feasible set of the amounts actually assignable to all affected roots. A concrete local object for a set of roots $I$ is the polytope of outgoing column charges $(B_q^\top p_i)_{i\in I}$, with $p_i$ probabilities, internal pair budgets imposed, and the remaining entries to $V\setminus I$ left as boundary coordinates. Gluing two sets amounts exactly to imposing the crossing pair budgets and projecting. This follows by retaining the two witnessing families and then taking their union. A substitution block in a sinkless quotient can first be compressed by (8). The open step is a bound on the **joint** exposed faces when many antipodal pairs share witnesses, allowing induction without retaining the entire LP. A product of coordinatewise minimum demands gives no such theorem. Equation (20) suggests tracking shared successors left after deletion of the return set. Theorem 9 explains why limiting all witnesses to short forward walks would be too restrictive.

There is also a useful check on priorities. In a maximal $q$-free graph every missing ordered arc between nonadjacent vertices has a reverse path of length at most $q-1$, since otherwise the arc could be added. Thus for $q=3,4$ the S1 mask on a maximal graph is already $J$ (both directions are within $b$). There (18) is precisely the ordinary weighted game by §5. Saturation followed by an unrestricted solve loses the extra information. A successful argument needs to retain the partial masks encountered **before** saturation, or exploit structure beyond their values.

The stationary identity (21) is a second diagnostic, without any assumption of a high-entropy stationary measure. For a putative $d$-out-regular counterexample and every $h>q$, it forces $\sum b_{zy}\mu_z\mu_y\ge(h-q)d\|\mu\|_2^2$ plus the two nonnegative remainders of (21), since $qd\|\mu\|_2^2\ge1$. Treating $\mu$ as uniform would lose precisely the irregular case. This use of stationarity requires neither the fixed-marginal conjecture in D58 nor the flux averages in D76.

## 11. Verification and formalization map

From the repository root run

~~~bash
/home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_u6_sovereign_datg_field_and_full_ch_synthesis/verify_astra_u6.py
~~~

The program uses Python integers, fractions and SymPy exact arithmetic. It reads no data, writes no files, and uses no optimizer tolerances or random sampling. Its success line is `PASS | exact arithmetic only | no graph census`. The test runs here took about four seconds each. The following are independently checkable finite tests. The quantified proofs are in the text.

| Part | What is checked |
|---|---|
| §§1–3 | Exact stationary laws by rational elimination, pointwise (4), both losses in (3), projections at six choices of period and depth, equality and slack, a skipped layer, the overlapping seven-layer packing and even-return double covers |
| §§5–6 | Lifted and compressed saddle values, masks and neighborhood closures, profile composition, extrema and apex evaluations, polynomial cancellations, the two-cap identity and complementary reaches of both parities |
| §7 | A strict separation of the tournament feasible sets, a nonzero block imbalance, all 27 realizable schedules of one substituted rooted instance versus direct paths, two covers across a minimum cut with a back arc |
| §§8–9 | Explicit joint-load matchings, failure of the separate capacities, empty disjointness graph, corrected S2 minima and objective on five parameter values, shell collisions and the class-square distinction |
| §10 | Exact first even return lengths computed independently of cumulative odd reach, all three terms of (21), nonzero remainders and the strict degree test |

**Suggested proof order.** Theorem 10 has the shortest independent formalization path. Define exact walk sets recursively by finite union, define $R_{j+1}$ by adjoining the next odd length, and use the two cases in (20). For a truncated version no extended natural numbers are needed. Represent $\min(h,\kappa_{zy})$ by $1+\sum_{j=1}^{h-1}\mathbf1_{z\notin R_j(y)}$. The only probability input is a nonnegative vector summing to one with the specified finite stationarity equations. From that interface (19)–(22) use finite sums, the square inequality and Cauchy–Schwarz. Existence follows by the Cesàro argument of Lemma A.

For the weighted result, use a product with two indices for the time shift and a disjoint sum of types for the bipartite relation. Prove the telescoping length identity in the natural-number form “projected length plus final index equals lifted length plus initial index.” Then prove (2), (4), (3), (5) in that order. For the open-degree application the lift can be omitted. For Theorem 4, the compression and lifting implications can take the two saddle witnesses as explicit hypotheses, isolating minimax from the matrix proof. For (9), the clipped minimizer gives the minimum without any differentiability lemma. The piecewise derivative is only needed for the optional finite test. These are proposed proof interfaces. No new catalog entry or capstone theorem is assumed.
