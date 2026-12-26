# What a tight graph must reveal
## Cross-frontier results, Stage §5.32 and a revision plan for DATG

**Verdict.** Unrestricted `LiteralCH3`, `WeightedEulerianCH4` and `LiteralAllQCH q` remain open here. For fixed $q\ge3$ the full order conjecture is equivalent to **excluding two vertices with identical open neighborhoods** on strongly connected $q$-free outregular graphs of order $qD+1$. Even a vanishing-density test for invisible pairs suffices on the restricted tight classes below. A second theorem proves a gluing law for prescribed sums across cut vertices. It handles opposite signs at a shared source and, at the untilted parameter, arbitrary mixed cut vertices. These are mathematical results of this report, with finite exact regression checks. No priority claim beyond the supplied work and no new Lean verification are intended.

| Start here | What changes |
|---|---|
| §1, Theorem A and Corollary A′ | At exact order the PSD term cannot improve level-one feasibility. Even a vanishing *density* of invisible pairs for a much larger observation radius on a restricted tight class would settle CH. |
| §2, Theorem B | One can join weighted pieces at a common source or sink, then perform complete substitutions. An explicit error term handles a mixed cut. The two operations require different proofs. |
| §3.4, Theorem C | At three and four a literal failure forces quadratically many arcs with dense common successors concentrated at roots with large negative packing scores. |
| §§3–4 | Distinguish the two failed LPs, the surviving implications and the four proposed proof attempts. |
| §5 | Lean 4.35 interfaces, dependency order and disposition of all sixteen existing gates. |
| §§6–7 | Manuscript migration by file and label, then the exact audit and its limits. |

**Source key.** U1–U6 below refer respectively to [linear masks](../astra_u1_pure_linear_masterq_closure/report.md), [signed squares](../astra_u2_allq_master_ccq_and_dnn/report.md), [tournaments](../astra_u3_frontier3_lpcob_weighted_eulerian_ch4/report.md), [backward packing](../astra_u4_non_eulerian_ch4_and_doubly_reg_allq/report.md), [quadratic envelopes](../astra_u5_all_s_quadpe_and_beyond_ttfree_ch3/report.md) and [substitution and returns](../astra_u6_sovereign_datg_field_and_full_ch_synthesis/report.md). The baseline is the [ledger](../LEADS_LEDGER.md), [catalog](../../../LeanCH/DATG/CATALOG.md), [845-line capstone](../../../LeanCH/DATG/Capstone.lean) and [master manuscript](../../../paper/datg/datg.tex). The adjacent Wave 2 reports are identified separately where they affect the recommendations.

**Snapshot correction.** The ledger advertises 348 items, 86 disproofs and 76 walls. Counting the ID rows gives 349 distinct entries, split as 21 L, 79 P, **82** V, 86 D, 76 W and 5 R. In particular V40–46 and V48–95 both count. The displayed 81 V subtotal is one short. Historical priority headings and the current snapshot also reuse labels. Cite the mathematical predicate and the report section alongside the ID. A wall excludes a proof tactic in its stated domain. It has no automatic implication for the underlying conjecture.

# I. Cross-frontier mathematics

## 1. Exact order, density of missing pairs and the conic programs

Write arcs as tail rows. Unless stated otherwise, the graphs in the mathematical results are finite, nonempty and oriented. A graph is $q$-free if it has no positive closed walk of length at most $q$. Equivalently it has no such cycle, by taking a shortest positive closed subwalk. Fix **one** integer $q\ge3$. Write $M=I+qA$, $J=\mathbf1\mathbf1^T$. The raw mask $B_p(i,j)$ is the Boolean union of equality, forward distance at most $\lceil p/2\rceil$, reverse distance at most $\lfloor p/2\rfloor$, a common successor and a common predecessor. Put $\Omega_p=(B_p+B_p^T)/2$. The parameter $p$ determines visibility, **never the coefficient of $A$**. The conclusions below about the enlarged mask also work with either or both common-neighbor clauses removed.

A level $c$ witness is
$$
 Q\ge0,\qquad Q\mathbf1=c\mathbf1,\qquad
 \Omega_p=\operatorname{Sym}(QM)+P+R,\qquad P\succeq0,\quad R\ge0.                 \tag{1}
$$
The inequalities without $\succeq$ are entrywise. DNN here means the program whose **dual** tests matrices in the intersection of the entrywise nonnegative and PSD cones. Its primal penalty $P$ can have negative entries. The pure program takes $P=0$. The standard DNN mask has $p=q$.

### 1.1 What is lost at a sharp probability vector

**Lemma 1 (a common row law).** Suppose (1) holds at level one. For any probability column $w$ put $t=\min_i(Mw)_i, u=Q^Tw, \delta=w^T\Omega_p w-t$. Then $u$ is a probability and
$$
 \delta=w^TRw+w^TPw+u^T(Mw-t\mathbf1)\ge0,\qquad
 M^Tu\le2\Omega_p w-t\mathbf1+2\sqrt{\delta}\mathbf1.                    \tag{2}
$$
At $t=1$ the mask is full on the square of the support of $w$, $Pw=0$, $Rw$ vanishes on that support, and $u$ is supported on rows attaining $t$. In particular every vertex, even outside that support, has $(\Omega_p w)_i\ge1/2$.

*Proof.* Pair (1) with $ww^T$. The row sums give the probability assertion and the three nonnegative terms. Since $0\le P_{ii}\le1$, positivity of the quadratic on the span of $w,e_i$ gives $|(Pw)_i|^2\le P_{ii} w^TPw\le\delta$. Multiply (1) by $2w$, use $QMw\ge t\mathbf1$ and $Rw\ge0$. At $t=1$ the bound $\Omega_p\le J$ forces equality. The scalar equality gives $Pw=0$ and vanishing of $Rw$ **on the support**. For a zero coordinate it only gives $2(Rw)_i\le2(\Omega_p w)_i-1-(M^Tu)_i$. For the single arc $0\to1$, take both rows of $Q$ equal to $w^T=(0,1)$ and $P=0$. Then $Rw=(1/2,0)^T$ at the standard mask. Full support removes this qualification. The visibility bound follows from $M^Tu\ge0$. $\square$

**Lemma 2 (collapse at exact order).** On a $d$-outregular graph of order $n=qd+1$, let $\pi=(M^T)^{-1}\mathbf1$. For every $p$ the following are equivalent.
1. A level-one witness in (1) exists.
2. $\Omega_p=J$ and $\pi\ge0$.
3. A level-one witness exists with identical rows and $P=0$.

Indeed $M\equiv I\bmod q$, so its determinant is $1\bmod q$ and every coordinate of $\operatorname{adj}(M^T)\mathbf1$ is $1\bmod q$. In particular no coordinate of $\pi$ vanishes. Also $M\mathbf1=n\mathbf1$ gives $\sum\pi=1$. Use $w=\mathbf1/n$ in Lemma 1. Then $\Omega_p=J$, $M^Tu\le\mathbf1$, and summation forces equality, so $u=\pi$. Conversely $Q=\mathbf1\pi^T$ works. Any certificate with $c\ge1$ has $c=1$ by testing against $J$. More generally
$$
                   c\le \frac{\sum_{ij} B_p(i,j)}{n^2}.                        \tag{3}
$$
This follows because $\sum QM=cn^2$ and $\mathbf1^TP\mathbf1\ge0$. This is a collapse of **existence**. It does not say that every optimal penalty vanishes.

### 1.2 A new reduction with two long chains of layers

**Theorem A.** For a fixed $q\ge3$, let $p(n)$ be any integer function with $2q-3\le p(n)=o(n)$ eventually. Consider $q$-free graphs of exact outdegree $D\ge1$, order $n=qD+1$. In each test one may restrict to graphs remaining strongly connected after any fewer than $K$ vertex deletions, for any fixed $K\ge1$. The following assertions are equivalent.

* Literal CH at cutoff $q$ on **all** orders.
* The proportion of zeros of $B_{p(n)}$ tends uniformly to zero on the indicated tight class.
* For every $\varepsilon>0$, all sufficiently large members admit (1) at some $c\ge1-\varepsilon$.
* All sufficiently large members admit the **pure**, identical-row witness at level one.

The second test can be weakened further to forbidding, for each fixed $\eta>0$ and all sufficiently large orders, two disjoint sets of at least $\eta n$ vertices each with both cross rectangles zero. At constant $p\ge2q-3$, it even suffices to pass the asymptotic tests **along every sequence with $\liminf\kappa/n>0$**, where $\kappa$ is strong vertex connectivity. The positive lower bound may depend on the sequence. For the other direction the construction works for **every** $p(n)=o(n)$, including $p=q$ and $q+1$, with no lower bound on the radius. Thus these smaller-mask tests are sufficient, with equivalence whenever the displayed lower bound on $p$ is met. In particular this covers the standard DNN mask at $q=3$ and the U1 mask at $q=3,4$.

*Proof, forward.* We record the sharp-order argument also used in [Wave 2 #2 §5.1](../astra_w2_2_even_return_stationary_allq_ch/report.md). Literal CH implies $\min Mw\le\sum w$ for every nonnegative $w$ on every $q$-free graph. Otherwise approximate with positive rational weights preserving every strict inequality and rescale to integers $a_i$. Replace vertex $i$ by the forward power of a cycle on $qL a_i+1$ vertices with steps $1,\ldots,L a_i$. Use full joins along base arcs. An internal walk of at most $q$ steps cannot wrap, and a mixed closed walk projects to a positive closed walk of no greater length. Outdegrees are at least $L(Ma)_i$ against order $qL\sum a_i+|V|$, a contradiction for large $L$.

Consequently a probability $u$ with $M^Tu\le\mathbf1$ exists. For example, separate the convex hull of the columns of $M$ from the open orthant $z_i>1$. The separating normal is nonnegative by unboundedness in each positive direction, and can be normalized to sum one. At exact order, summing forces equality and $u=\pi>0$ by Lemma 2's modular argument. No new arc can be added preserving $q$-freeness. Otherwise the larger graph would have a row law feasible for the smaller one, hence equal to $\pi$, and the new head would be overloaded. Thus every nonadjacent pair has directed distance at most $q-1$ **in each direction**, by trying each new arc. Adjacent pairs are fully seen by radius one in both halves. For $p\ge2q-3$ every ordered nonadjacent pair is seen by its forward radius. Lemma 2 gives the strongest test. The implications down to the rectangle test follow from (3) and counting.

*Proof, converse.* Suppose a counterexample exists. Prune to exact positive outdegree $d$, and take a terminal strong component $H$ of order $m\le qd$. Orientation gives $m\ge2d+1$. Fix an arc $u\to v$ of $H$. For integers $j\to\infty$ set
$$
 t=qj+1,\quad D=td+j,\quad n=qD+1=t(qd+1),\quad R=n-mt=t(qd-m+1).
$$
First make a core $H[C_t^{1,\ldots,j}]$, every block of size $t$. Its rows have degree $D$. As in the forward proof it is $q$-free. There are exactly $R\ge t$ remaining vertices to be placed.

Choose $L\ge\max(q,\lceil p(n)/2\rceil,4(qd-m+1)+1)$, with $L=o(t)$. Take the maximum itself for large $j$, which is bounded for constant $p$. Form two disjoint chains of layers $A_1,\ldots,A_L$ and $B_1,\ldots,B_L$. Give each terminal layer $b=\lfloor t/8\rfloor$ vertices. Divide $R-2b$ as evenly as possible among the other $2(L-1)$ layers. Their minimum size tends to infinity and their maximum is at most $\lfloor t/4\rfloor$ eventually, by the lower bound on $L$. With bounded $L$ their sizes are all $\Theta(t)$.

1. In the core block of $u$, choose two disjoint sets of $\lfloor t/4\rfloor$ rows. In each row of the first set replace $|A_1|$ targets in the block of $v$ by the entire first layer $A_1$. Do the same for $B_1$ on the second set. Leave every other core arc unchanged.
2. Every nonterminal new vertex points to its entire next layer $S$ in its chain, and to $D-|S|$ distinct old vertices in the blocks of $\{v\}\cup O_H(v)$. There are $(d+1)t\ge D$ available. The two terminal layers send to disjoint old sets of size $D$ each, constant within a layer. They fit because $mt-2D\ge t-2j>0$. There are no other arcs.

Every row has degree $D$. For a closed walk using a new vertex, start at an entrance from the block of $u$. If it traverses a terminal layer, the entrance through exit costs at least $L+1>q$. Otherwise consider the exit and the old segment up to the next entrance, cyclically. If it exits into $v$'s block, projection of that segment from $v$ back to $u$, prefixed by $u\to v$, is a positive base return. If it exits into a successor block of $v$, prefix the projection by both base arcs. Either prefix costs at most the actual excursion. Hence every such walk is longer than $q$. This checks orientation as well.

Let $k$ be the minimum of the layer sizes and $\lfloor t/4\rfloor$. Delete fewer than $k$ vertices. There is an unmodified representative in every old block. They communicate via $H$ and can reach every surviving old vertex via a predecessor representative. Every modified row can reach an unmodified representative in the block of $v$, since it retains at least $3t/4$ targets there. Both entrance sets and every layer still have members. Thus all surviving new vertices are reachable and each has a surviving old target. This proves $\kappa\ge k\to\infty$, with $k/n$ bounded below for constant $L$.

Finally the terminal layers have disjoint predecessor sets and disjoint successor sets across the two chains. From either terminal one must first exit to the core and then traverse the other chain to reach the other terminal. Both directed distances are at least $L+1$. Hence **all** $2b^2$ ordered cross pairs are invisible. Since $b/n\to1/[8(qd+1)]$, the obstruction has positive limiting density and (3) gives a fixed loss at every rank. This contradicts even the rectangle test. $\square$

**Why this matters.** The vertex-count slack comes from the internal circulants, the long separation from incomplete joins, and the level bound from a single rank-one test. Simple padding by sources would lose strong connectivity. Full substitution alone would leave the old mask visible. Unlike U1 and U2 these are *conditional* obstructions, produced from a hypothetical CH failure. They do not furnish a DNN counterexample. At $p=q$ and $q\ge4$ the forward saturation argument alone does not reach the missing radius. Neither does a theorem at the single connectivity value $\kappa=D$ cover the quantifier on $\kappa/n$.

**An exact finite formulation.** It suffices to take $p=2q-3$ and to forbid even one bidirectionally invisible pair on every strongly connected tight instance. Equivalently on that domain one may require $\pi\ge0$, or require level one in (1) with this enlarged mask. For the claim about $\pi$, the forward direction was proved above. In the construction, every vertex of layer $S_{i+1}$ has exactly the previous layer $S_i$ as its predecessors. Thus
$$
 \pi(S_i)=(1-\pi(S_{i+1})/|S_{i+1}|)/q .
$$
Nonnegativity would force each of the $2(L-1)$ predecessor layers to have mass at least $(1-1/k)/q$, exceeding total mass one for large $j$ since $L\ge q\ge3$. This also rules out the prescribed fractional matching of U6 Theorem 9 on these conditional examples. Conversely nonnegativity of $\pi$ at **one graph** need not by this argument imply full visibility there. The equivalences are universal statements at fixed $q$.

### 1.3 A finite test without matrices or long paths

**Corollary A′ (duplicate neighborhoods).** For fixed $q\ge3$, literal CH is equivalent to injectivity of $x\mapsto I(x)$ on every strongly connected $q$-free $D$-outregular graph of order $qD+1$, $D>0$. Here $I$ denotes the **open** predecessor set. It is even equivalent to forbidding two distinct vertices with **both** open neighborhoods identical. One may instead require that the largest such class be $o(n)$ along every sequence of these graphs with $\liminf\kappa/n>0$.

*Proof.* If $I(x)=I(y)$ for distinct vertices then neither arc is present. Any positive walk from $x$ to $y$ of length at most $q$ could be closed at $x$ by changing its last target. So adding $y\to x$ creates no cycle of length at most $q$, contrary to the saturation deduction in §1.2 under CH. For the asymptotic converse use either terminal layer of the constant-length construction. It has identical incoming and outgoing neighborhoods and size asymptotic to $n/[8(qd+1)]$.

Here is a shorter independent finite converse, useful for formalization. Take $H,m,d,u,v$ as in §1.2. Set $a=qd-m\ge0,\ t=a+3,\ D=td$ and $r=ta+1$. Then $1\le r\le(t-1)^2$. Make $t$ independent copies of each old vertex with full joins on base arcs. Index $r$ extra vertices by distinct cells $(i,j)$ in a $(t-1)$-square, using indices $1,\ldots,t-1$. Replace $u_i\to v_j$ by $u_i\to e_{ij}$. Each $e_{ij}$ points to all old copies of successors of $v$. Every arc projects to an arc of $H$ upon sending extras to $v$, so girth is preserved as a lower bound. Outdegrees are $D$ and the order is $mt+r=qD+1$. The index-zero copies form a strong core reaching all old vertices through unmodified predecessor rows. Every old vertex reaches that core by one arc, every extra reaches it, and the designated incoming arc reaches each extra. In any old block other than $u,v$ all $t$ copies have identical open neighborhoods in both directions. Such a block exists since $m\ge2d+1$. This proves the converse. $\square$

This is a reduction to a very special kind of failure of saturation. It also explains why proving the claim only for prime graphs cannot suffice by itself. The duplicated vertices are already a nontrivial module. Contracting them loses degree at their common predecessors.

## 2. Prescribed sums beyond substitution

### 2.1 A common normalization, with two different matrices

For weights $w\ge0$ put $W=\sum w_i$. Let $N$ be the ordered, strict second-step matrix, excluding loops and forward arcs. For **ordinary** QUAD, on oriented graphs and $s\ge1$, set
$$
 M_s=sA-A^T-\tfrac{s-1}{2}(N+N^T),\quad D=M_sw,\quad C=s w^T(A-N)w.
$$
Use $F(y)=C-y^TD+\|y\|^2/2$ on $-sw\le y\le w$. At $s>1$ we also have $C=\sigma w^TD$, $\sigma=s/(s-1)$. At $s=1$ use the first definition. For the **complementary** problem on a $q$-free graph take $s=q-1$, $a=\lfloor q/2\rfloor$, $c=q-a$, $H_j$ the positive reach indicator through $j$ with diagonal removed, and use instead
$$
 M=\overline G_q=qA-\tfrac12(H_a+H_a^T+H_c+H_c^T),\quad
 D=Mw,\qquad C=\sigma w^TD .
$$
The matrices agree at $q=3,4$ with ordinary $s=2,3$ respectively. At larger cutoffs the complementary matrix generally sees longer distances. For example on $P_4$ the first-to-last entry is $-1/2$ at $q=5$, versus zero for ordinary $s=4$.

Write
$$
 g_x(z)=\max_{-sx\le u\le x}(zu-u^2/2),\qquad
 E(r)=C+g_W(r)-\sum_i g_{w_i}(r+D_i).
$$
The maximizing $u$ is the clip of $z$ into its interval. Here is the precise dictionary from U5 §§1,4 and U6 §6.

* **Prescribed sums.** Write $f(T)=\min_{\sum y=T} F(y)$ in the box. Then $\sup_r E(r)=\max_{-sW\le T\le W}(f(T)-T^2/2)$. For the upper bound use the minimizing witness at $T=\operatorname{clip}(r,-sW,W)$. For the reverse, choose $r$ so that the sum of individual clips of $D_i+r$ is $T$, possible by continuity and the two tails. These clips minimize $F-r\sum y$ and therefore minimize at their sum. Use $g_W(r)\ge rT-T^2/2$. Thus (P) means exactly $E(r)\le0$ for **all** shifts, including zero-mass cases.
* **Full substitution.** For $G[H_i]$ use outer masses $W_i$. The costs add, and each score inside block $i$ is the inner score plus the outer $D_i$. Indeed an internal path cannot leave and return within either relevant radius, and a cross path projects by removing internal steps. Every base path lifts. This proves by cancellation
$$
 E_{G[H_i]}(r)=E_G(r)+\sum_i E_{H_i}(r+D_i).                          \tag{4}
$$
  A sink of mass $r/s$ for $r\ge0$ or a source of mass $-r$ for $r\le0$, joined to the whole graph, reads out $E_G(r)$ as the unshifted optimum. For example a sink adds $sWx-sx\sum y+Wz+z^2/2$ at mass $x$, whose minimum over $z$ is $g_W(sx)-sx\sum y$. The source calculation exchanges the bounds and gives $g_W(-x)+x\sum y$. In both cases no internal reach changes. Thus $E(0)$ alone cannot certify arbitrary reuse. Two independent unit vertices and a singleton of mass two have the same zero-shift value and values $-1/8$ and $0$ at shift $1/2$.
* **Gate 4.** Put $K=I+qA-J,\ F_0=J-I-A-A^T,\ Z=M-K$. For the complementary problem $0\le Z\le F_0$ entrywise, since opposite positive reaches at complementary radii would give a forbidden return. Put $\alpha=Aw+Zw/q$. U6 (12) reads
$$
 -2E(W-qb)/q^2=
 \sum_i\big[(b-\alpha_i)_+^2-(b-\alpha_i-w_i)_+^2\big]
 +\frac{w^T(F_0-2Z/q)w}{q(q-2)}-b^2,\quad 0\le b\le W.             \tag{5}
$$
  Directly, $D_i=w_i+q\alpha_i-W$. Substitute $y=w-qz$ into $F-r\sum y+g_W(r)$ for $r=W-qb$. The constant is $q^2b^2/2-(q w^TF_0w-2w^TZw)/(2(q-2))$ and the variable part is $q^2\sum_i(z_i^2/2+(\alpha_i-b)z_i)$. Clip $z$ to $[0,w]$. This also works for any symmetric $0\le Z\le F_0$. Increasing $Z$ increases $F$ by $(\sigma w-y)^T(\Delta Z)w\ge0$ for entrywise increments. A proof at $Z=0$ alone cannot be moved upwards.

### 2.2 New theorem. Gluing at a cut vertex

Take two oriented graphs $G_1,G_2$ meeting only in $v$, with no edges between their exclusive parts. Write $G$ for their union. For the complementary version assume each piece is $q$-free, so the union is too, since a simple cycle cannot cross the cut. Use consistent weights, $x=w_v$, exclusive masses $a,b$, and $d_i=D_{G_i}(v)$. Let $o_i,\ell_i$ be the out- and in-masses at $v$ **within piece $i$**. All profiles on the right use the same shift as the left.

**Theorem B.** For ordinary QUAD,
$$
 E_G(r)\le E_1(r)+E_2(r)-\mathcal S(r)
       +(-d_1d_2)_+ -(\ell_1 o_2+\ell_2 o_1),                         \tag{6}
$$
where $\mathcal S=g_{x+a}(r)+g_{x+b}(r)-g_{x+a+b}(r)-g_x(r)\ge0$. Three consequences follow.

1. At $s=1$ the union of **any** two pieces satisfying (P) satisfies (P), including mixed articulation vertices.
2. At every $s\ge1$, if the two graphs have (P) for all weights, their union at a common **source** or a common **sink** has (P) for all weights. The conclusion also holds when both scores have the same weak sign at the weights being tested.
3. The pure-source, pure-sink and same-sign assertions hold for the complementary matrix at every $q\ge3$. In (6) one may then use the cross credit $2\lambda(\ell_1o_2+\ell_2o_1)/(s-1)$ in place of $\ell_1o_2+\ell_2o_1$, with $\lambda=1/2$ at $q=3$ and $1$ at $q\ge4$. In particular these operations preserve the nonnegative right side of (5) for all $b$ if the inputs have the all-shift sign.

*Proof.* Temporarily omit all new cross reach. On their old vertices the two old reach matrices are unchanged, since any excursion through the other piece can be removed from a walk. At $v$ the scores add. The cost constants also add. The clipped formula shows that the profile of this truncated matrix minus $E_1+E_2$ is exactly
$$
 -\mathcal S(r)+g_x(r+d_1)+g_x(r+d_2)-g_x(r)-g_x(r+d_1+d_2).         \tag{7}
$$
For fixed $r$, $g_x(r)$ is concave in $x\ge0$. It equals $[r^2-(|r|-\beta x)_+^2]/2$ with $\beta=1$ for $r\ge0$, $\beta=s$ otherwise. Diminishing increments prove $\mathcal S\ge0$ and also $g_{a+b}\le g_a+g_b$. For fixed $x$ its derivative in $r$ is the clip, increasing and 1-Lipschitz. Differences over an interval of length $|d_1|$ therefore show that the four-term expression is nonpositive for equal weak signs and at most $|d_1d_2|$ for opposite signs. This includes $x=0$.

For ordinary QUAD a new ordered strict pair $i\to\cdot\to j$ changes $F$ by
$$
 -s w_iw_j+\tfrac{s-1}2(y_iw_j+w_i y_j)\le-w_iw_j.
$$
The new pairs are exactly the two cross products of predecessors and successors at $v$. For complementary reach, a symmetric decrement $\lambda$ in entries $ij,ji$ changes $F$ by at most $-2\lambda w_iw_j/(s-1)$ using $\sigma w-y\ge w/(s-1)$. The distance-two cross pairs give the stated $\lambda$, and every additional decrement helps. A uniform upper bound on the change of $F$ applies also after subtracting $r\sum y$ and minimizing. This proves (6) and its complementary version. At $s=1$, $d_i=o_i-\ell_i$, so $-d_1d_2\le o_1\ell_2+o_2\ell_1$. At a common sink both scores are nonpositive. This settles all claims except a source with opposite signs.

Suppose $d_1<0$ at a common source. Necessarily $s>1$. Every entry of column $v$ outside the diagonal in the first piece is nonpositive. There are no new cross reaches. In $F=(\sigma w-y)^TMw+\|y\|^2/2$ (with $M_s$ for ordinary QUAD), all interactions of this piece with $v$ total
$$
 (\sigma x-y_v)d_1+x\sum_{i\in G_1-v}(\sigma w_i-y_i)M_{iv}\le0 .
$$
Deleting the source from that piece cannot destroy any path among the remaining vertices. Keeping its single coordinate in $G_2$, we have thus bounded $F_G$ above by the cost on the disjoint union $(G_1-v)\sqcup G_2$. The first part has (P) because setting the **source** weight to zero in $G_1$ gives exactly its induced profile. For a general zero-weight middle vertex that equality could fail. The disjoint union has the sign by $g_{a+b}\le g_a+g_b$. Exchange pieces for the other sign. This proves the theorem. $\square$

**Opposite signs actually occur.** At $s=2$, take the source of a directed five-vertex path weighted $(4,1,13,3,2)$ and the source of a single arc weighted $(4,11)$. Their scores are $2-13/2=-9/2$ and $22$. Both pieces have (P) by U5. The sign argument in (7) alone gives no free gluing rule here. The source deletion does.

**Concrete scope.** Start with U5's directed paths and cycles (including the one-point graph), and U6's posets and DAGs where every comparable pair has distance at most two. Allow disjoint unions, complete substitutions in either position and single-vertex joins at pure sources or sinks, in any finite order. Every resulting graph has ordinary (P) for all weights and $s\ge1$. The class is reversal closed, so the PE implication in U5 §1 gives both signs of the parameter. For a direct application, every orientation of a forest in which a vertex with both kinds of neighbor has exactly one of each is obtained by joining maximal directed paths at pure endpoints. The path incidence through these endpoints has no cycle because the underlying graph is a forest. At $s=1$ even that degree restriction disappears, by adjoining individual edges. For a single edge $i\to j$, $F-(y_i+y_j)^2/2=(w_i-y_i)(sw_j+y_j)$, zero at each prescribed total by filling $i$ first. This supplies the induction base independently of path subtraction.

At $q=3,4$ use the same constructions within the $q$-free class for (5). At larger $q$ start with verified complementary pieces, for example single arcs and the tight powers in [Wave 2 #4 §3](../astra_w2_4_quadpe_all_s_and_global_bidir_ch3_ch4/report.md). The latter have no source or sink but may be used as fibers. The source/sink result also applies to arbitrary all-shift pieces with such endpoints. The construction differs from substitution. A cut vertex is counted twice in the inputs, once in the union, and creates new cross reach. Formula (7) accounts for both its quadratic cost and the change of total mass.

**Boundary of the upgrade.** U5 Theorem 6 proves the ordinary unshifted sign on *all* pure-endpoint branching graphs. Its proof uses the $T=0$ recursion. U5 Theorem 2 on three layers is likewise a witness statement. Three-layer DAGs get (P) independently from U6's distance-two result. Equation (6) upgrades tree-like gluing, with no assertion here about arbitrary cycles in the incidence of pieces. Identifying a second vertex of two already joined pieces does not satisfy its hypotheses.

**Minimal obstruction.** At fixed $s$ or fixed complementary $q$, minimize order over graphs admitting a positive profile and choose offending weights and shift. All weights can be assumed positive, since deleting a zero vertex can only lose favorable reach. The graph is connected by subadditivity, has no pure articulation, and every split at a mixed articulation must obey
$$
 -d_1d_2>\mathcal S(r)+\text{cross credit}.
$$
In particular exactly one side has positive score, for **every** grouping of its components into two nonempty parts. At $s=1$ there is no articulation. It is also substitution-prime by (4), in the corresponding hereditary domain of all oriented or all $q$-free graphs. A nontrivial module contracts to the induced graph obtained by retaining a representative. This last argument concerns minimal failure of the profile. It is not a necessary condition for arbitrary counterexamples to a weaker order statement.

## 3. Reading all six reports together

### 3.1 What exactly failed

For $X=X^T\ge0$ entrywise let $y_i=\min_j(XM^T)_{ij}$ and $Y=\sum y_i$. Pairing (1) gives the accounting identity
$$
 \langle X,\Omega_p\rangle-cY
 =\langle X,R\rangle+\langle X,P\rangle+
   \sum_{ij}Q_{ij}((XM^T)_{ij}-y_i).                                 \tag{8}
$$
The first and last terms are nonnegative. For the middle term the pure test needs nothing, a square dictionary needs nonnegativity on every allowed square, and the full conic test needs $X\succeq0$. In finite dimension the converse at fixed $c\ge0$ follows by separation. The product set from the row simplices is compact. In a convergent sum of a PSD and an entrywise nonnegative symmetric matrix the PSD diagonals are bounded, hence its off-diagonals are bounded by their geometric means. Subsequence extraction gives closedness. For finitely many squares the cone plus orthant is polyhedral. A separating functional is symmetric, entrywise nonnegative and nonnegative on the penalty cone. Row minimization gives $cY$. No strong SDP duality assumption is needed. For the continuous dictionary below only the upper-certificate direction is needed.

* **D83, U1 §§2–3.** Here $q=3,p=4$. The root/core/drop construction $H_g$ has $R_0=7g+1$ roots and order $R_0(R_0+9)+4$. The paid entries per root are $39g-3$ on the diagonal, $19$ to each other root and $20g-3$ at seven private cores in both orders. Free entries have value $459g-66$. The row floor is $459g-66$, giving $c\le(452g-45)/(459g-66)<1$ for $g\ge4$. The checker reconstructs the arcs and tests every column at $g=4$ with total cost $51127$ against demand $51330$. There are retained and dropped antipodes. The four return vertices carry a row law bounding $M$ by one in each column. This refutes a universal LP, including every restriction of its primal support. It neither refutes CH nor settles the analogous pure question at every other cutoff.
* **D84, U2 §3.** Here $p=q$, on a different graph denoted below by $H^{\rm rect}_q$. To $C_{q+1}$ add $s\to2,t$ and $t\to2,3$. The row-closed missing-rectangle LP fails for $q\ge46$ at scales $q,1,1/q$, and for $q\ge126$ at **all positive real scales**, including arbitrary row-closed sides. Both masks and the specified strong extension work. These are sufficient cutoffs. The conclusion relies on row closure. In U2 notation $X_{CC}=J,\ X_{sC}=u v^T,\ v_0=1,v_1=0,v_{i+1}=(1-v_i)/q$ for $i\ge1$. Every all-scale test is $X(U,V)^2\le X(U,U)X(V,V)$. Yet
$$
 f=e_s+(e_1-e_0)/q,\qquad f^TXf=X_{ss}-2u/q<0.                    \tag{9}
$$
  The contrast of two visible core entries has zero self-cost and nonzero cross term. A missing singleton test at column 0 was excluded by closing its row class. Arbitrary scales on that class do not restore the lost distinction. A different dictionary, for example one using the explicit signed vectors, is a different conjecture.
* **V91.** For a cycle of distinguished representatives, $O(c_j)=B_{j+1}$, every member of $B_j$ hits $c_{j+1}$, every member of $G_j$ hits $c_j$, and the consecutive and attachment rectangles are full. The vectors $\mathbf1_{G_j}+(\mathbf1_{B_{j-1}}-\mathbf1_{B_{j-2}})/q$ and U2 §2's backward recursion supply (1). With simultaneous escape cliques of arbitrary prescribed intersections, every level-one penalty on the examples has rank at least $\lceil k/2\rceil$. This is a **primal penalty** rank statement. It does not justify restricting the dual to low rank. Nor do D83/D84 prove that all LP approaches must fail.
* **V90.** The bare $p=q+1$ shell argument requires $(q+1)$-freeness and no sinks for strictness. At $q=5,6$ the contradiction margins in U1 §4 are $227331/5000000$ and $9774305413/4811400000000$. They are not improvements of those sizes to the optimum. Without the extra forbidden length, two complementary routes with sum $q+1$ can consume the same pair twice. U6's proposed unconditional S1 allocation is impossible by D83. The one-sided construction for $q\ge16$ on sinkless graphs mapping to $C_{q+1}$ is a different positive result.

### 3.2 What a substitution must remember

| Question | What survives elimination | What goes wrong if discarded |
|---|---|---|
| U1 linear, U2 conic certificates | On a sinkless full quotient, each internal game contributes $t_i=\max_{w\in\Delta}\min (I+qA_i)w$ to the diagonal of the quotient score matrix. | Unit feasibility can lift while optimal values change. Mask rows collapse, but the score diagonal need not remain one. |
| U6 stationarity and pair packing | A fan has both a center cost and a target cost. The constraint is $q l(x^0)+l(x^1)\le q+1$. | Separate unit capacities fail on every sharp $d>1$ outregular example with full fans. Allowing unrestricted $h=1$ pairs recovers exactly the unknown minimax law. |
| U5–U6 QUAD | The function $E$, with translated argument (4), or the constrained costs at each total. | Shifts are measurable by one extra apex. Cut vertices require the correction (7). |
| U3 tournaments | For each interior keep the maximum balanced-flow objective with **specified divergence vector** $b$ on its internal arcs. | A transitive pair carries one unit at $b=(1,-1)$ and zero at $b=0$. The cross flow may supply the opposite imbalance. |
| U4 cuts and backward walks | Price minima by segment length, or the joint set of simultaneously packable segment loads. | On a two-vertex chain, $u_1+2u_2\le2$ couples the two types. A path that uses a back arc spends residual internal capacity. |

For the first row, lift quotient rows by inner minimizing row strategies. Compress by inner maximizing column strategies in each fiber. These bound the internal load above and below by $t_i$ respectively. The mask is constant on each block pair by projection and lifting, and on each diagonal block by a shared external successor. Congruence preserves PSD, and the row-closed dictionaries pull back by unions of fibers. This is U6 Theorem 4 for its two LPs and the same calculation for PSD penalties as in [Wave 2 #1 §2.4](../astra_w2_1_master_dnn_signed_contrasts_allq/report.md). At a sink this diagonal-mask argument needs replacement. It is also why a literal minimal counterexample, a minimal failure of (1), and a minimal positive profile cannot be assumed to be the same object.

**Returns.** U6 Theorem 10 uses any stationary law $\mu$ of the uniform walk of a $d$-outregular pruning. Let $R_j(x)$ be endpoints reached in odd lengths up to $2j-1$, $F_j=\sum_x\mu_x\mu(R_j(x))$, $\kappa_{zy}$ half the first even closed walk starting with $z\to y$, possibly infinite. Put $U=\{y:z\in R_j(y)\}$. The identity
$$
 |O(z)\cap R_{j+1}(x)|=|O(x)\cap U|+|(O(x)\cap O(z))\setminus U|+s_j(x,z)
$$
has remainder $|O(x)\setminus(U\cup O(z))|$ if the first term is positive, and $|(O(z)\cap R_{j+1}(x))\setminus O(x)|$ otherwise. In the first case concatenation includes all $O(z)$ and both rows have size $d$. In the second $R_{j+1}(x)$ contains $O(x)$. Weighting by $\mu_x\mu_z/d$ telescopes, using stationarity once per target. The result is
$$
 1=\sum_{z\to y}\mu_z\mu_y\min(h,\kappa_{zy})
   +\sum_{j<h,\ j\ge1}\sum_{x,z}\mu_x\mu_z s_j(x,z)/d+(1-F_h).      \tag{10}
$$
If $\Delta$ is the largest sum of $(h-\kappa_e)_+$ on **both** directions incident to one vertex, $2ab\le a^2+b^2$ gives $n\ge hd-\Delta/2$. For $h>q$ a strict $\Delta<2(h-q)d$ suffices. At equality of the threshold nonuniform stationarity or nonconstant incidence sums still force $n>qd$. A minimal literal failure survives **every** exact degree pruning, each strong by the sink-component argument. Each is aperiodic by U6 Theorem 1 and has a short even cycle through $2q$. U6 Theorem 9 requires the prescribed degree vector $\pi$ to be realized by nonnegative edge weights on the graph joining distinct centers with disjoint out-neighborhoods, when only full fans with $h\ge2$ are allowed at exact order. This differs from unconstrained matching even when $\pi$ is positive. The time shift uses arcs of length $1+i-j$ and masses $(Qw_x,w_x)$, with $Q=\ell(1+\lfloor q/\ell\rfloor)-1$. It proves the weighted inequality on cyclic layers and for $\ell\ge4$ with only selected successors advancing and every row of a selected vertex advancing. It also yields the no-even-cycle-through-$2q$ result. No uniform-stationary assumption is available for an arbitrary pruning.

**Packing.** For $q=3,4$, let $H$ be positive reach through two steps, $N_2=H\setminus A$, $Q_x$ the reciprocal strict seconds, and $T$ the ordered incomparable distinct pairs with a common successor or predecessor. For exact outdegree $d>0$ put
$$
 S_q(x)=(q-2)(|N_2(x)|-d)+[q=3]|N_2(x)\setminus Q_x|,\qquad
 U_q=\sum_x S_q(x)+\frac1d\sum_{(x,y)\in T}|O(x)\cap O(y)|.
$$
Thus $U_q\le\sum B_4-n(qd+1)$, with **mask 4 even at $q=3$**. At three subtract the reciprocal pairs in the reach union. At four none occur. U4 gives $U_q\ge\frac{q-2}{q-1}\sum_{w:c_w=0}b_w$ for doubly $a$-regular interiors of sizes $M\ge qa+1$ expanding every nonempty $Z$ to at least $\min(M,|Z|+a)$ in its closed out-neighborhood, over a TT-free, triangle-free oriented quotient with arbitrary nonempty links. Here $b_w=d-a_w$ and $c_w$ counts incoming external arcs. The $c_w=0$ restriction matters. The result allows irregular joins. The deficits-only LP can be negative even on strong examples, while excess indegree centers pay it. The separate degree claim D85 fails at $(x,r,d)=(30,7,11),(102,22,80)$ by 5 and 7. The ordered-core replacement excludes $s_{\rm cut}\le3d/4$ only under the two component bounds of U4 Theorem 7. Neither the order-only Seymour argument at three nor the residual repair proves an internal maximum on arbitrary sides. U4 §7 embeds the unrestricted difficulty even in a minimum separator with a back arc.

**Why the remaining internal bound matters.** In U4 §7.2, the proposed internal maximum on the specified small sides with a back arc ($s_{\rm cut}=d-3$) would force unrestricted CH(3). Reverse a terminal strong component of a putative failure of minimum outdegree $b$, then take four independent copies per vertex with complete joins. The resulting side has at most $12b$ vertices and minimum indegree at least $4b$. At every root the constant $1/3$ on the others covers all incoming three-step paths at cost at most $4b-1/3$. U4's embedding realizes that side unchanged. Thus even finding one root attaining its internal indegree on every such side is a full-strength task. An assumption that the ambient graph violates the order bound would change this argument.

**Tournaments.** If $B$ is arc-by-cyclic-triangle incidence, $c=B\mathbf1$, U3 and U6 study $0\le x\le1,\ \partial x=0,\ BB^Tx\le c$, maximizing $2\sum x$. Per-triangle constraints $B^Tx\le\mathbf1$ are stronger. On the seven-vertex rotation put $1/2$ around $0\to2\to4\to0$. Each active arc has $c_e\ge2$, and averaged load $(c_e+2)/2\le c_e$, but one triangle has sum $3/2$. A fractional perfect matching of the arc graph $G_T$ bounds independent sets and binary markings on that host. It does not prove the averaged bound.

U3's local Hall argument on $B_v$ gives perfect matchings if $16\min c_e\ge5r$ on a regular tournament of order $2r+1$. This is asymptotically sharp for that local conclusion. The global proof at $(5/16-10^{-6})r$ uses that nearly tight Hall rectangles at distinct pivots with large intersection must nearly coincide. At most $63r/2000$ pivots support the specified near-tight rectangles in the exceptional regime. The palette calculation tests an independent set $I$ by assigning $1/c_e$ to each of two labeled return slots per return vertex of $e$. The loads sum to $2|I|$, have at most $2|N(I)|$ positions and squared sum $2\mathcal E$, hence $|N(I)|\mathcal E\ge |I|^2$. A violation forces a fully marked transitive triple whose two short sides share **different** return witnesses with the long side. No matching conjecture for every regular host follows.

The averaged coboundary result instead gives, with $D_0=r-3k-3>0$, $D_0^2\ge64(k+1)^3$, and arbitrary simultaneous reversals of steps $r-k,\ldots,r$, a dual value at most $\binom n2-5|F_0|/16-8|F|/D_0$, where $F_0$ consists of step-$r$ flips and $F$ the others. Unequal round substitutions use **constant-potential** inner certificates or their transitive sums. Allow arbitrary interiors in $C_3[S,1,1]$, or both free end bands at every fixed width, and one already has the full averaged question. Primeness and linearly many two-step paths per ordered pair alone do not remove that difficulty.

**Three versus four.** U5's $F_1(y_A)\le0$ for TT-free graphs charges each two-step pair once via the smaller endpoint degree. D86 gives $B_2(y_B)=3/127750>0$ at 14 leaves and defeats the proposed large-parameter guarantees. The optimum survives. TT-free means no transitive triangle and is different from $3$-free. At a prime root of order $3d+3$, U5 §6 gives $\max V_\infty<2d<V_2(1/2)$, so a Hall obstruction alone can miss a successful collision estimate. Its variable-degree stationary entropy proof needs the TT-free quotient and explicit join coverage hypotheses. For clarity, U5 Theorem 11 bounds $\sum_u\pi_u\log((B_3\pi)_u/\pi_u)$ below by $\log(3d+1)$, for the actual simple-walk stationary law. Its strongly connected graph has $d\ge3$, doubly $r_i$-regular interiors of size at least $3r_i+1$, and each vertex has positive external degree at least $2r_i$. Each link misses at most $1/20$ of either opposite side per row or column. At each missing entry from block $i$ to $j$, the column misses at most $r_i$ or the row at most $r_j$. This last qualification covers a missing adjacent pair. The raw $\Omega_3^{\rm twin}$ is asymmetric in general. For instance $C_5$ sees $(0,2)$ but misses $(2,0)$. In U5 §8 one may restrict the universal entropy assertion to prime strongly connected out-irregular graphs with a cycle in every out-neighborhood and an induced $C_{3t+1}^{1,\ldots,t}$ in every in-neighborhood for a common $t\ge2$. That restriction still carries the full problem.

### 3.3 Contemporaneous results that change the plan

These results are credited to the neighboring paper drafts, separately from Wave 1 and the proofs above. Their full universal proofs have not been replayed here.

* [Wave 2 #1 §§2–4,7](../astra_w2_1_master_dnn_signed_contrasts_allq/report.md) gives DNN witnesses on both D83 families, minimum rank one on basic D84, examples with exact minimum rank $k$, and strict bare closure through $q=9$ on $(q+1)$-free inputs. Its scalar profile at ten is a relaxation obstruction.
* [Wave 2 #2 §§1–5](../astra_w2_2_even_return_stationary_allq_ch/report.md) extends the return recurrence and excludes literal failures without an odd cycle through $2q-1$ (weighted version through $2q+1$). At three a minimal failure must contain a pentagon and a 4- or 6-cycle. The tight connectivity-$d$ classification and the positivity equivalence without the connectivity requirement are complementary to Theorem A.
* [Wave 2 #3 §§3–8](../astra_w2_3_frontier3_global_fpm_and_lpcob/report.md) reports large-order regular matching at $5r/18$, every-order shadow coverage at $\min(623r/2000,153r/500+1)$, and a large-order averaged bound at $24999n/200000$ with sparse exceptions as specified there. Its six-vertex example separates the averaged, pointwise and binary balanced optima ($143/14,112/11,0$). Use U3's finite stability argument as a formalization option, not as the latest threshold.
* [Wave 2 #4 §§2–7](../astra_w2_4_quadpe_all_s_and_global_bidir_ch3_ch4/report.md) refutes the **all-input complementary** sign for every $q\ge7$. Our checker independently finds $E(0)=5759/40$ at seven on its 34-vertex path, with both score signs. The same weights pass every ordinary shift at $s=6$. Its seven-vertex tree rules out a universal balanced subtraction direction. It also proves $U_q\ge0$ for $d\le q+3$ and at all degrees under the stated acyclic-or-chordless-cycle condition on arc common successors. At $s=1$ it gives (P) for TT-free DAGs. Combining that last input with Theorem B gives (P) on every orientation of a cactus at $s=1$. Each block is an edge or cycle. A consistently oriented cycle uses U5, a transitive triangle is a chain and every other cycle orientation is a TT-free DAG. Peel the leaf blocks.

**Important logical distinction.** At $s>1$ dropping the nonnegative square at $r=0$ gives the optimized linear value $(\sum w_iD_i^+-s^2\sum w_iD_i^-)/(s-1)$. For strictly positive scores the proposed clipping is already impossible for a probability law. Gate 4 asks to derive it *under that contradiction hypothesis*. The mixed-sign examples kill a much stronger universal inequality. They do not exhibit strictly positive scores. Conversely universal clipping on a class stable under chain refinements and the two apex operations gives the all-shift sign by U6's vanishing-square argument. One cannot assume these closure operations preserve strict positivity.

### 3.4 From missing rectangles to dense local obstructions

This consequence combines the two-chain construction with the U4 backward score, U5's missing-entry count and the [Wave 2 #4 §5](../astra_w2_4_quadpe_all_s_and_global_bidir_ch3_ch4/report.md) local allocation. We give the counting proof so the precise scale of the obstruction can be checked independently.

Fix $q=3$ or $4$ and write $d$ for the exact outdegree. At a root $x$ write $D_x=G[O(x)]$, let $m_x$ count its missing unordered pairs, and for each $w\in O(x)$ set
$$
 C_{xw}=O(x)\cap O(w),\quad t_w=|C_{xw}|,\quad
 e_w=|N_2(x)\setminus(\{w\}\cup O(w)\cup I(w))|,\quad
 B_x=\frac{2m_x}{q-2}-\sum_{w\in O(x)}(t_w-e_w).
$$
Put $k_w=|I(w)|,\ V=\sum_w(k_w-d)^2,\ L=\sum_{x\to w}|N_2(x)\setminus(Q_x\cup I(w))|$. Define $\delta(C)=\delta^+(G[C])$ with value zero for the empty set. Superscripts $+$ and $-$ on the scalar $B_x$ denote positive and negative parts, both nonnegative. The two-argument $B_4(i,j)$ continues to denote the mask.

**Theorem C.** Suppose $X,Y$ are disjoint nonempty classes of identical copies within each class (equal open in- and out-neighborhoods), of sizes $a,b$, with both cross rectangles of $B_4$ zero. Write $s=a+b$. On a $q$-free graph of exact degree $d>0$ and arbitrary order $n$,
$$
\begin{aligned}
 (q-2)\sum_x B_x^- &\ge (q-2)\sum_x B_x^+ + V+[q=3]L
                       +2dab-dn(n-qd-1),\\
 B_x^- &\le \sum_{w\in O(x)}\delta(C_{xw}),\qquad
 (n-s)V\ge sn(3d+s-n)_+^2.
\end{aligned}\tag{11}
$$
If literal CH fails at this cutoff, there is a constant $\gamma>0$ and a sequence of $q$-free instances with $n=qd+1\to\infty$, $\kappa\ge\gamma n$, $a,b\ge\gamma n$, and **at least $\gamma n$ roots** with $B_x\le-\gamma n^2$, each having at least $\gamma n$ heads $w$ with $\delta(C_{xw})\ge\gamma n$. Thus excluding even this simultaneous asymptotic pattern suffices. At three the variance term alone is at least $sn(s-1)^2/(n-s)$ on these tight graphs.

*Proof.* Let $H_0$ count ordered zeros of $B_4$. Counting the union of diagonal, two reaches and new twin pairs gives
$$
 n^2-H_0=n(qd+1)+\sum_x S_q(x)+|T|.
$$
As in §3.2 each pair of $T$ contributes at most $d$ common successors, hence $dU_q\le dn(n-qd-1)-dH_0$. Here $H_0\ge2ab$.

We recall the allocation identity $dU_q=V+(q-2)\sum_x B_x+[q=3]L$. In the center $I(w)$ start with $k_w(k_w-1)$ ordered distinct pairs. They already share a successor. Per arc $x\to w$ subtract $2(t_w+h_w)$ for one- and two-step comparabilities, where $h_w=|N_2(x)\cap I(w)|$, restoring $|Q_x\cap I(w)|$ for double subtraction. Indeed the only mutually comparable pairs are reciprocal strict seconds, absent at four. The initial count sums to $V+nd(d-1)$. Add $d\sum S_q(x)$, using one row charge per arc. Use $|N_2(x)|=d-t_w+e_w+h_w$ because the $d-t_w$ targets of $w$ outside $O(x)$ are strict seconds. Collecting at $x$ leaves $d(d-1)-2\sum t_w-(q-2)\sum(t_w-e_w)$ and, at three only, $\sum_{w\in O(x)}(|N_2(x)|-|Q_x|-h_w+|Q_x\cap I(w)|)$. These are exactly $(q-2)B_x$ and the indicated part of $L$. This proves the first line.

Let $n_w$ be the number of strict seconds of $w$ inside $D_x$. Then $\sum n_w\le 2m_x/(q-2)$, since each missing pair admits at most two directions at three and at most one at four. For any $u\in C_{xw}$ its $d-t_u$ external targets lie in $N_2(x)$ and none can point to $w$ by triangle exclusion. At most $d-t_w$ of them are targets of $w$. Thus $t_w-e_w\le t_u$. Of the $t_u$ internal targets at most $n_w$ are outside $C_{xw}$ by the path $w\to u\to\cdot$. Minimize over $u$ to obtain $t_w-e_w-n_w\le\delta(C_{xw})$, also true for empty $C_{xw}$. Summing proves the local bound.

Finally $X\cup Y$, $O(X)$, $O(Y)$ and $I(X)$ are disjoint. Indeed equal copies are independent, the zero rectangles exclude arcs, shared successors and paths of length two across classes, and orientation separates a class's two neighborhoods. Both outgoing sets have size $d$. Interchanging classes gives $k_w\le n-s-2d$ throughout $X\cup Y$. There are vertices outside these classes. For $c=3d+s-n>0$, their combined indegree surplus is at least $sc$, so $V\ge sc^2+s^2c^2/(n-s)$ by Cauchy. For $c\le0$ the stated bound is automatic.

Apply §1.2 with constant $p=4$ in its **construction** direction. Each terminal layer has identical copies, and $a,b,\kappa$ are bounded below by a positive multiple of $n$. At exact order (11) gives $\sum B_x^-\ge \lambda n^3$ for some fixed $0<\lambda\le1$. Since $B_x^-\le n^2$, at least $\lambda n/2$ roots have $B_x^-\ge\lambda n^2/2$. At each of these, summands in the local bound are at most $n$, so at least $\lambda n/4$ of them are at least $\lambda n/4$. Reduce $\gamma$ to accommodate all four lower bounds. This proves the theorem. $\square$

**Control against overinterpretation.** Dense common-successor sets alone occur at exact order. Substitute $C_{qk+1}^{1,\ldots,k}$ in each position of $C_{q+1}$. The degree is $d=(q+1)k+1$ and the order is $qd+1$. For each internal arc its common successors include the next block, which has internal degree $k$, and any remaining common successors see that whole block. There are quadratically many such arcs as $k$ grows. An argument must exploit the negative scores or the shared deficit beyond mere density.

# II. Where closure could occur

## 4. The missing deductions and a Wave 3 agenda

There is no established equivalence of the five engines. The precise common issue is the exchange of **a single simultaneous witness** with witnesses chosen separately after seeing a row, pair, shift or cut. If a projection $C$ of valid joint assignments is replaced by the product of its coordinate projections, $C\subseteq\prod_i\mathrm{pr}_i C$. The inclusion can be strict even for the two-vertex path-load example. The D84 dual passes all class tests and violates (9). Equation (7) measures the error of pricing the same vertex twice. In (10) an incidence maximum discards both the stationary weights and positive remainders. In tournament gluing the divergence must cancel at each vertex. These examples diagnose the loss in those arguments. Other proof methods may avoid it.

**Ranking for unrestricted all-$q$.** First try the duplicate-neighborhood and rectangle tests of Theorem A and Corollary A′ with stationary returns and cut expansion. Both admit asymptotic tests equivalent to the full assertion. Second try full signed PSD allocation off exact order, with ordinary uniform counting as a fallback. It is stronger than needed, but has an explicit support calculus and a meaningful disproof certificate. Third keep the strict-score game (Gate 4) and the power-ball implication and word-counting equivalence as independent checks. Universal complementary clipping is gone at large $q$, and a fixed-depth host computation misses the quantifier in Gate 1. For $q=3,4$ specifically, the backward score is a shorter route to the literal conclusions than the full conic assertion. For weighted Eulerian four, put exact integral layering first. An irregular minimum-degree theorem does not imply the weighted Eulerian energy inequality by simple degree averaging.

### Four experiments with stopping rules

1. **Tight graphs, Gate 2 and its new sibling.** Mark an independent class $X$ of $b\ge2$ identical copies, common predecessors $S$ and common successors $T$, $|T|=D$. Every return from $T$ to $S$ takes at least $q-1$ steps. Thus $B_i^+(T)\cap B_{q-2-i}^-(S)=\varnothing$ for every split, and these balls avoid $X$. In particular
$$
  \sum_{i=0}^{q-3}|B_{i+1}^+(T)\setminus B_i^+(T)|
       \le (q-1)D+1-b-|S|.
$$
   Try to prove a lower bound $(q-1)D-|S|-o(n)$ for the same sum, uniformly on linearly connected tight inputs with $b\ge\eta n$. This would settle CH by A′. A stronger target, itself equivalent to CH, is $|S|+\sum_i|\Delta B_i^+(T)|\ge(q-1)D$ for **any tight strong graph** and $T=O(x),S=I(x)$, without assuming copies. It says that all but at most one vertex are accounted for by these layers, the first row and the incoming row. Under CH this follows by saturation, since every nonneighbor is reached within $q-1$ steps. Conversely a duplicate violates the bound. Check the proposed proof inequalities on sharp powers and heterogeneous tight substitutions. Try to pay the deficits of small layers by predecessor surplus via (10), retaining its last two terms. If a proposed local payment rule fails on those controls, abandon that rule and specialize to macroscopic classes. A second sufficient target follows from Theorem A with $p(n)=\lfloor\sqrt n\rfloor$ eventually. An invisible rectangle with sides of size $\eta n$ gives, by growing a forward closed ball from one side, a layer of size $O(\sqrt n)$ separating two linear sides. Exclude such directed cuts on tight graphs with $\kappa\to\infty$. This uses the actual connectivity of the constructed sequence. A counterexample to that stronger cut assertion alone would leave the pair test open. Do not assume the unknown order bound on an induced side.
2. **Signed squares, Gate 2.** For one graph, collect all sharp laws $w\in\Delta$ with $Mw\ge\mathbf1$. Test the finite linear requirements at their extreme points using **the same** stochastic $Q$, $M^TQ^Tw\le2\Omega_q w-\mathbf1$, $Q^Tw$ supported on tight rows, and full visibility on support squares. A rational Farkas obstruction disproves level one by Lemma 1. In fact after the inequalities the support condition follows by pairing with $w$. Use attached sharp circulant cores with overlapping entrances and independently thinned exits, and include both D83 families as positive controls. For laws with slack use (2), or test (8) directly with a rational nonnegative PSD matrix and an exact Gram or pivoted $LDL^T$ certificate. If the face tests always pass, the proof target is extension of the common $Q$ from these constraints to (1) on the orthogonal complement of the sharp span. Empty sharp faces require separate analysis. Stop the proposed extension at one explicit failed PSD completion. Replacing each vector by a fresh row law loses the point of the test.
3. **Irregular three and four, Gates 2, 8–10.** Use the notation of Theorem C. It suffices to rule out a linear set of its bad roots, or just show that the total unmet demand in the following flow is $o(n^3)$ on the tight sequences there. Demand $(q-2)(-B_x)_+$ at negative roots. Supply $(q-2)(B_z)_++(k_z-d)^2+[q=3]L_z$ at $z$, with $L_z$ the inner sum over arcs from $z$. Test Hall cuts for routing each demand to itself or a head $w$ with cyclic $O(x)\cap O(w)$, including arbitrary excess centers as a second independent test. A successful all-cuts proof gives $U_q\ge0$. For the asymptotic version the unmatched amount bounds $(-dU_q)_+$ from above. A finite negative Hall cut refutes exact routing on that incidence relation. To refute the proposed error scale one needs a family with a deficit of order $n^3$. Stress nested cyclic cores with shortcuts, and, at three, apply U5 (7) at a common head $v$ with $J=I(v)$ intersected with the bad roots when nonempty. Retain the incoming leakage $-e(I(v)\setminus J,J)$. If no local incidence rule survives, target the total identity directly or use (6) to reduce the separate ordinary-profile question to mixed blocks. A general sign at $s=2$ on $3$-free graphs or $s=3$ on $4$-free graphs suffices through Gate 4 at that cutoff. Do not conflate those with full PE for every parameter.
4. **Eulerian four, Gates 13 and 15.** Work on the exact binary target and the averaged relaxation on the **same** prime host. By U3's reduction it is enough to handle arbitrarily large prime hosts with a linear number of two-step paths per ordered pair, for every fixed positive lower density that arises. After the Wave 2 #3 result focus on a positive density of small $c_e$. Form the low-count arc subgraph and split at level sets of the rows' Hamming distances. Use the U3 variance identity to bound near-tight rectangles at many pivots jointly. Test the precise strengthened claim that the averaged maximum is at most $\binom n2$ via nonnegative degree-two arc weights with $\theta=(B-R)/2$ as in U3 (1). First check its feasibility by an exact LP on the large asymmetric controls and rotations with both end bands perturbed. A failure leaves free potentials available. For the exact target fix the marked arc set $R$ meeting each cyclic triangle at most once. Either exhibit integer $h$ with $4\sum_{uv\in R}(1+h_u-h_v)_+\le n(n-1)$ or give a balanced subset of larger cardinality than $n(n-1)/4$. These are dual via unit-capacity circulation. Only the latter is a binary disproof. The divergence table in §3.2 is required at a nontrivial decomposition.

**Stop immediately** on universal S1, the row-closed rectangle dictionary at any scale, bounded universal penalty rank, a universal choice of balanced subtraction direction, the D86 switch, the D85 side-only bound, pairwise pigeonhole and half-integral HT (D80), independent fan budgets, or a proof by successively extending fixed orders. A fixed forward charging horizon also meets D78. A test that fails should return the violated inequality and its domain. A positive finite search alone earns no change of status.

# III. Formalization

## 5. Stage §5.32 in Lean 4.35

### 5.1 What is actually present and what to build first

The catalog summary stops at 51 reusable files through §5.30 and counts `Capstone.lean` as file 52. Four further **source** leaves use §5.31 numbering 52–55. They are `Slot7C1AndCyclicQuadPE`, `DoublyRegCutBernsteinAndRMS`, `AnalyticAllQShatterAndOddTwin3` and `MasterDNNAndPureLinearCH3`. The 845-line capstone still has the former inventory, two §6A bundles and sixteen unfinished `done` sites. Reconcile those inventories before assigning new serial numbers. These observations concern source text. None of the proposed declarations below has been elaborated.

Use `LeanCH/DATG/` for every proposed filename, `namespace DATG.Capstone`, `open Finset`, scoped big operators, matrices and classical decidability as needed. The following is a dependency order. Letters are local to this plan. Each row lists additional imports over `Core` or earlier rows. Keep the branches independent. Names in code blocks are proposed declaration **headers** and interface definitions. Variables `n m d q p r k h L` stand for naturals unless explicitly bound otherwise, `D T : OrientedDigraph n`. Do not introduce a second graph type for the main statements.

| Order | Proposed file | Dependencies and first public result |
|---|---|---|
| A | `StationaryEvenReturn.lean` | `AutoReversalL02`, `SinkhornMetricScalingAndRHP`. Exact finite return identity and order inequality. |
| B | `TimeShiftSelectedSuccessors.lean` | A for the probability argument. Directed bipartite relation lemma, two-copy lift, selected layers, even-cycle exclusion. |
| C | `TightOrderTwins.lean` | `SinkhornMetricScalingAndRHP` for strong connectivity, `AllQComplementaryGames` for finite alternatives. A′, sufficient direction first. |
| D | `ClippedQuadraticProfile.lean` | §5.31 file 52 and `AllQComplementaryGames`. One scalar clip library, two graph specializations. |
| E | `ProfileSubstitutionAndCuts.lean` | D, `PerronMetricSnellAndShannonSub`. Projection, (4), apex, (6), pure joins. |
| F | `ProfilePosetsPathsCycles.lean` | E, `ParabolicAndPKER`. Base classes, subtraction, both signs of PE. |
| G | `MaskDualAndExactOrder.lean` | §5.31 file 55, `TwinCompletedBHGAndRegularHubs`, `SinkhornMetricScalingAndRHP`. (8), (2), (3), collapse. |
| H | `SignedCycleMasterDNN.lean` | G. Constructive U2 certificate and rank obstruction. |
| I | `MaskProgramSeparations.lean` | G, H for the positive controls only. D83, basic D84, continuous scales, then strong extension. |
| J | `BareMaskShellIncidence.lean` | G. Shell induction on order, the two strict V90 endpoints. |
| K | `RegularTournamentPivotHall.lean` | §5.31 file 53, `NonAbelianCayleyHodgeTutte`. Local Hall and conversion. |
| L | `TournamentPaletteStability.lean` | K. Palette energy, cross-pivot estimates and global matching. |
| M | `AveragedCoboundaryBands.lean` | `DoublyRegStripAndPairwiseC3`, `BirkhoffLeakageAndReverseExpansion`. Averaged duality, growing bands. |
| N | `BackwardScoreAndBlockExpansion.lean` | §5.31 file 54. Integer score identity and U4 Theorem 1. |
| O | `ResidualBackArcPacking.lean` | `FourRegPBAndSharpWindowDAG`, `StrongConnThresholdAndFourRegAllQ` and `DoublyRegMengerAndCutFlux`. Rational capacities, truncation and conditional repair. |

**Best return per proof effort**, in my judgment, is A, the constructive direction of C, D's dictionary, G's weak duality and exact-order bound, K's final Hall conversion and N's score-to-mask implication. Each exports a reusable statement without a family-size parameter in the client proof. Next do B, E, H, N's block estimate and F. I's basic obstruction should precede any further pure-certificate work. Schedule J's shell sums, L's stability constants, M's flip bookkeeping, O's flow infrastructure and I's strong extension as independent larger projects. Do not hold the first group hostage to the last. If only one new §6A theorem fits, choose A with the incidence corollary.

### 5.2 Returns and a finite exact-order gate

Use `D.hasWalk 0 x y` as equality and `D.hasDirectedCycleLe q` as the positive closed-walk predicate of `Core.lean`, lines 129–135. Write `oddEnds D j x` for the finite filter of endpoints having a walk of length `2*a+1` for some `a < j`. Define `evenCost D h z y` by counting `j ∈ range h` with `z ∉ oddEnds D j y`. It equals the truncated half-return time **on arcs**, including value `h` for no return. `oddMass D μ h` is $F_h$ in (10). Define `returnSlack D j x z : ℕ` by the two differences in §3.2. Sum first, divide by the common degree only once. Let `incidentLoss D h v` sum `h - evenCost` over outgoing arcs and incoming arcs at `v`, using the proper orientation in each.

```lean
theorem stationary_even_return (D : OrientedDigraph n) (hd : 0 < d)
    (hr : D.Outregular d) (μ : Fin n → ℝ) (hp : IsProbVec μ)
    (hs : IsStationaryFor μ (rwMat D)) (hh : 1 ≤ h) :
    (1 : ℝ) =
      (∑ z, ∑ y ∈ D.outNbrs z, μ z * μ y * (evenCost D h z y : ℝ)) +
      (∑ j ∈ Ico 1 h, ∑ x, ∑ z, μ x * μ z * (returnSlack D j x z : ℝ)) /
        (d : ℝ) + (1 - oddMass D μ h)

theorem order_of_incidentLoss (hn : 0 < n) (D : OrientedDigraph n)
    (hd : 0 < d) (hr : D.Outregular d) (hh : 1 ≤ h)
    (b : ℕ) (hb : ∀ v, incidentLoss D h v ≤ b) :
    2 * h * d ≤ 2 * n + b
```

Prove the local cardinality identity by disjoint unions. Exchange the order of summation and rewrite `∑ z ∈ D.inNbrs y, μ z = d * μ y` with a real cast. Prove the base $F_1=d\sum\mu_i^2$ separately. For the bound, split off $2hd\le b$ before multiplying a Cauchy inequality by the remaining coefficient. Obtain the law from `rwMat_isRowStochastic D hdeg` and `exists_stationary_dist hn (rwMat D) hP.1 hP.2`. Neither strong connectivity nor uniform stationary weights belong in A. The no-even-return order corollary alone at $h=q$ gives only $n\ge qd$. Use B for the extra unit.

For B prove U6 Lemma A on two finite types with directed relations in both directions. One may have a digon there. Define the lift on `Fin n × Fin 2` by `∃ l, 1 + i.val = l + j.val ∧ D.hasWalk l x y` and shifted label `layer x + i.val` in `ZMod L`. The telescoping length proof includes the zero-step edge. Use masses $Qw_x,w_x$ and the two complementary lengths $p,L-p$ with $p=1,2$ respectively. For $h=1$ use the direct row bound. Provide the following single public specialization, with `[NeZero L]` for residue arithmetic.

```lean
theorem selected_successor_bound (hn : 0 < n) (D : OrientedDigraph n)
    (hq : 2 ≤ q) [NeZero L] (hL : 2 ≤ L)
    (layer : Fin n → ZMod L) (onto : Function.Surjective layer)
    (hret : ∀ j : ℕ, 1 ≤ j → j ≤ q / L → ∀ x, ¬ D.hasWalk (j*L) x x)
    (hstep : (∀ x y, D.adj x y = true → layer y = layer x + 1) ∨
      (4 ≤ L ∧ ∃ C : Finset (Fin n),
        (∀ x, ∃ y ∈ C, D.adj x y = true ∧ layer y = layer x + 1) ∧
        (∀ x ∈ C, ∀ y, D.adj x y = true → layer y = layer x + 1)))
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ i, w i + (((L * (1 + q / L) - 1 : ℕ) : ℝ) *
      ∑ j ∈ D.outNbrs i, w j) ≤ ∑ j, w j
```

Take care that `WeightedAllQCH` in Core is a **soft-kernel trace** assertion. The explicit graph conclusion above prevents a type-correct but mathematically different export. For the no-even-closed-walk-through-$2q$ specialization put the whole lift on each shore, take $h=q+1$ and pair weight $1/2$. On a $q$-free graph it suffices to forbid even cycles through $2q$, since a nonsimple return in that range would split into two returns each longer than $q$.

```lean
def TightTwinFree (q : ℕ) : Prop :=
  ∀ (n d : ℕ), 0 < d → n = q*d+1 → ∀ D : OrientedDigraph n,
    D.Outregular d → IsStronglyConnected D → ¬ D.hasDirectedCycleLe q →
    Function.Injective (fun x => (D.inNbrs x, D.outNbrs x))

theorem tightTwinFree_implies_literal (hq : 3 ≤ q) :
    TightTwinFree q → LiteralAllQCH q

theorem tightTwinFree_iff_literal (hq : 3 ≤ q) :
    TightTwinFree q ↔ LiteralAllQCH q
```

For C minimize counterexample order to avoid a separate terminal-component API. Choose $d=\lceil n/q\rceil$ and use `OrientedDigraph.exists_outregular_subdigraph`. Restrict to the vertices reachable from a fixed root if strong connectivity fails. That closed proper set inherits the outdegree, contradicting minimality. Implement the finite converse on `(Fin m × Fin t) ⊕ Fin r`, inject `Fin r` into `Fin (t-1) × Fin (t-1)`, then use successors of both cell coordinates. Prove outdegree by a bijection replacing each removed target with its unique extra. Transport once by `Fintype.equivFin`. This direction requires no minimax, determinants or analysis. For the reverse prove the positive integral blowup implication in §1.2, use density for strict inequalities and `exists_dual_or_strict_primal` on $M-J$. Prove invertibility and nonzero Cramer numerators by mapping the integer matrices to `ZMod q`. Only the image of the determinant being one is used, so composite $q$ works. Add a lemma about changing the last step into an equal-incoming vertex. Reserve the asymptotic version of A for a later file.


### 5.3 One profile library

In D let `clipGain s x z` be $g_x(z)$ in §2.1. Define `profile w s C z r` by the displayed formula for $E$, taking `z : Fin n → ℝ` and `s C r : ℝ`. Use separate score and constant arguments. This avoids a singular expression at $s=1$.

```lean
def HasPrescribedTotals (w : Fin n → ℝ) (s C : ℝ) (z : Fin n → ℝ) : Prop :=
  ∀ t : ℝ, -s * (∑ i, w i) ≤ t → t ≤ ∑ i, w i →
    ∃ y : Fin n → ℝ, (∀ i, -s * w i ≤ y i ∧ y i ≤ w i) ∧
      (∑ i, y i) = t ∧
      C - (∑ i, y i * z i) + (∑ i, y i ^ 2) / 2 ≤ t ^ 2 / 2

theorem prescribedTotals_iff_profile (w z : Fin n → ℝ) (s C : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : 1 ≤ s) :
    HasPrescribedTotals w s C z ↔ ∀ r : ℝ, profile w s C z r ≤ 0

noncomputable def ordinaryProfile (D : OrientedDigraph n) (w : Fin n → ℝ)
    (s r : ℝ) : ℝ :=
  profile w s (s * ∑ i, w i * (slot7D D w i - slot7NPlus D w i))
    (fun i => s * slot7D D w i - slot7L D w s i) r

def HasOrdinaryProfile (D : OrientedDigraph n) (s : ℝ) : Prop :=
  ∀ w : Fin n → ℝ, (∀ i, 0 ≤ w i) → ∀ r : ℝ, ordinaryProfile D w s r ≤ 0
```

For the clip-sum intermediate value argument choose explicit endpoints below all lower knots and above all upper knots, e.g. $\pm(1+\sum_i(|z_i|+s w_i))$. No minimization library is needed. Prove agreement with `quadPEObj` (file 52 near line 1499) for $s>1$ by reindexing the transpose. At one its quotient is Lean's division by zero. One unit arc gives $C=1$ while that term evaluates to zero. `quadPE_implies_lex_clipping` is private and uses transitive fibers and `StrongQuadSionPE`. Do not use it as an equivalence. For `compProfile D q w r` take `z := (gBarMat D q).mulVec w`, `s := (q : ℝ)-1` and `C := s * (∑ i, w i * z i) / (s-1)`. Require $3\le q$ for (5). Prove equality with `ordinaryProfile` only at 3 and 4 under the return assumption, using `compBallMat_apply`. Connect the zero-shift sign to `clipping_sq_implies_compBall_nonpos_of_ge2` by dropping the square and optimizing the remaining box. For $q=3$ use a separate equality with `D.mAvg3Mat` on the stated free class.

```lean
theorem ordinaryProfile_substitution (D : OrientedDigraph n)
    (H : OrientedDigraph m) (f : Fin n → Fin m) (hf : IsHeteroSubstitution D H f)
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (s r : ℝ) (hs : 1 ≤ s) :
    ordinaryProfile D w s r =
      ordinaryProfile H (blockMass f w) s r +
      ∑ a, ordinaryProfile (fiberDigraph D f a) (fiberWeight f w a) s
        (r + s * slot7D H (blockMass f w) a - slot7L H (blockMass f w) s a)

theorem profile_pure_cut (D : OrientedDigraph n) (U V : Finset (Fin n))
    (v : Fin n) (hc : ProfileCut D U V v)
    (hp : D.inNbrs v = ∅ ∨ D.outNbrs v = ∅)
    (s : ℝ) (hs : 1 ≤ s)
    (hu : HasOrdinaryProfile (profileInduced D U) s)
    (hv : HasOrdinaryProfile (profileInduced D V) s) :
    HasOrdinaryProfile D s
```

Use the very same filtered finset and `.equivFin.symm` as `fiberDigraph` at lines 3573ff of `PerronMetricSnellAndShannonSub`. `blockMass f w a` sums that fiber and `fiberWeight f w a` pulls `w` back by that equivalence. `profileInduced D U` similarly has order `U.card`. `ProfileCut` means `U ∪ V = univ`, `U ∩ V = {v}`, no arcs either way between the differences. Give the complementary substitution theorem the additional `¬ D.hasDirectedCycleLe q` assumption and derive freeness of quotient and fibers. First prove (7) for finite sums. Prove the four-point estimate by monotonicity of increments of both $g_x$ and $z^2/2-g_x(z)$, then pay the actual new ordered pairs. Export the mixed cut at one without `hp`. For negative source scores use the interaction proof before minimizing. A zero-mass coordinate can still be a two-step intermediary elsewhere.

For F prove `D.IsTransitive → HasOrdinaryProfile D s` for $s\ge1$ by U6's poset argument and then the distance-two closure by comparing scores with the transitive closure. Export `HasOrdinaryProfile (dirCycleDigraph L hL) s` with `hL : 3 ≤ L` and the directed path `i.val+1 = j.val` including orders zero and one. In U5 Theorem 3 use induction on positive support with the **minimum of both stopping times**, and prove that deleting a vertex may lose strict seconds in the favorable direction when the vertex is put back. A direction on the whole graph alone is insufficient. Export `ParabolicEnvelopeHolds D w` via the two orientations, with the weight hypotheses of `ParabolicAndPKER`. Use the cut and substitution rules on the class before generating this corollary.

### 5.4 Programs and exact failures

G should parameterize `HasMaskCert D q B c` by a **raw** real matrix `B`, copying the doubled inequality of `HasMasterDNNCert`. Define `HasPureMaskCert` by setting the penalty to zero. Prove specializations by unfolding, including `HasMasterQ4on3Cert` at `q = 3` and `B = omegaTwin D 4`. The PSD field is `IsPsdQuad`. Its matrix is **twice** $P$ in (1). Keep the mask index separate in every lemma. The following version of the collapse needs no determinant.

```lean
theorem tight_mask_iff (D : OrientedDigraph n) (hq : 3 ≤ q)
    (ht : n = q*d+1) (hd : D.Outregular d) (p : ℕ) :
    HasMaskCert D q (omegaTwin D p) 1 ↔
      (∀ i j, omegaTwin D p i j = 1) ∧
      ∃ u : Fin n → ℝ, IsProbVec u ∧
        ∀ j, u j + (q : ℝ) * (∑ i ∈ D.inNbrs j, u i) = 1

theorem signedCycle_cert (D : OrientedDigraph n) (hq : 3 ≤ q)
    (hf : ¬ D.hasDirectedCycleLe q) (b : SignedCycleData D q) :
    HasMasterDNNCertOfRank D q (2 * b.positions) 1

theorem not_masterQ4on3 : ¬ MasterQ4on3Holds

theorem bare_shell_five_six (D : OrientedDigraph n) (hn : 0 < n)
    (hq : q = 5 ∨ q = 6) (hf : ¬ D.hasDirectedCycleLe (q+1))
    (ho : ∀ i, (D.outNbrs i).Nonempty) :
    ∃ c : ℝ, 1 < c ∧ HasPureMaskCert D q (bareMask D (q+1)) c
```

* In G prove the quadratic Cauchy bound by testing two-coordinate perturbations, including zero diagonal, or prove $P\mathbf1=0$ directly from $\mathbf1^TP\mathbf1=0$. Prove (8) for a symmetric nonnegative test with **row lower bounds** in place of exact minima. This yields an inequality when $c\ge0$. It suffices for both separations and avoids an SDP library. Parameterize graph arguments without `Nonempty (Fin n)` until a probability or minimum is required. `MasterDNNHolds` also quantifies over order zero.
* In H store a finite position type of size `positions`, a permutation with cycle lengths at least $q+1$, disjoint blocks and groups covering the vertices, distinguished representatives and the three hypotheses in U2 Theorem 1. Full means **both** orders are one. Prove the scalar backward recursion before any matrix proof, separate even and odd endpoints, then classify core/core, group/core and group/group. Duplicate each signed vector as two Gram rows to accommodate doubling, or scale by $\sqrt2$ for the sharper dimension. Convert by `hasMasterDNNCertOfRank_implies_hasMasterDNNCert`. For the lower bound feed U2's $k$ roots to `rankin_obtuseCone_and_unboundedRank_bound.2` with both ordered zeros, nonnegative `w a` satisfying $Mw_a\ge\mathbf1$, and $(B+B^T)w_a$ at that root strictly below $c$. It returns `k ≤ 2*r`. This lower bound is independent of the chosen Gram representation.
* In I implement U1's $H_g$ as disjoint finite index types, with dropped ordered pairs indexed by a subtype. Reindex to `Fin` only at the graph boundary. Prove root visibility and the column floors by vertex sorts. Export `HasMasterQ4on3Cert (dropGraph g hg) c → (459*(g:ℝ)-66)*c ≤ 452*g-45` for $g\ge4$ and use four. A fully expanded $1106^2$ term is unnecessary.
* For D84 let `ClosedRectCert D q scales c` use a finite nonnegative combination of the squares of `sqrt ρ • 1_U - (sqrt ρ)⁻¹ • 1_V`, doubled, with `ρ ∈ scales` positive. Sides are unions of equality classes of **symmetrized** rows and their cross entries vanish. Export failure at one on `rectGraph q hq` (order $q+3$) for `46 ≤ q` and `scales = {q,1,1/q}` in reals, and `126 ≤ q` and `scales = Set.Ioi 0`. Also export `HasMasterDNNCert (rectGraph q hq) q 1` for $q\ge3$. Prove the five rectangle cases up to transpose, the parity recurrence, and $X(U,V)^2\le X(U,U)X(V,V)$ in the continuous case. The extra vertices of U2 (10) require their own distance lemma. Keep the strong extension separate.
* In J define `bareMask` by the first three clauses of `omegaTwin`. Use strong induction on order within the stronger free class. Apply the proper-subgraph bound to return incidences, split the two terminal parities, and clear rational denominators at the very end. To recover **strict** feasibility supply the compact normalization and truncation of free entries from U1 §4 and a finite separating hyperplane lemma. Weak duality alone does not yield existence. Export the rowwise strict inequality first if that final separation step is deferred.

The universal bridge already exists as `(masterDNN_implies_unifTwinQ_and_literalAllQCH.2 q hq hDNN).2` for `hq : 2 ≤ q`. The substitution implication for existence in file 55 does not state the optimum compression formula in §3.2.


### 5.5 Tournaments and backward packing

For K and L use the same `ArcPair T`, `pairwiseC3Adj T` and `tournamentC3Count T u v` as the current modules. Work with the actual arc hypothesis. The count on nonarcs has no role.

```lean
theorem pivotHall_five_sixteenths (T : OrientedDigraph n)
    (ht : IsTournament T) (hn : n = 2*r+1) (hr : T.DoublyRegular r)
    (hc : ∀ u v, T.adj u v = true → 5*r ≤ 16*tournamentC3Count T u v) :
    ∃ M : Fin n → Fin n → Fin n,
      (∀ v x, x ∈ T.inNbrs v → M v x ∈ T.outNbrs v ∧ T.adj (M v x) x = true) ∧
      (∀ v, Set.InjOn (M v) (T.inNbrs v)) ∧
      (∀ v y, y ∈ T.outNbrs v → ∃ x ∈ T.inNbrs v, M v x = y)

theorem pivot_global_independent (T : OrientedDigraph n)
    (ht : IsTournament T) (hn : n = 2*r+1) (hr : T.DoublyRegular r)
    (hc : ∀ u v, T.adj u v = true →
      312499*r ≤ 1000000*tournamentC3Count T u v)
    (I : Finset (ArcPair T)) (hi : IsIndepPairwiseC3 T I) :
    I.card + (domCompArcs T I).card ≤ Fintype.card (ArcPair T)
```

For K turn a deficient Hall set into the rectangle of U3 Theorem 4. Keep the small cases and the residue modulo 16, then call `bv_perfectMatching_implies_halfIntegral_GT_FPM T M hmem hinj hsurj` directly. For L prove the palette inequality as a reusable separate lemma even though stability uses different estimates. Split at the local theorem. Otherwise integrality forces $r\ge62500$. Store the near-tight rectangle bounds as integer inequalities, then prove the overlap dichotomy, pivot count and the final sum in U3 §4.4 separately. `domCompArcs` is the **complement** of the neighborhood, including `I`. For a general left set $S$ in the bipartite double cover, $I=S\setminus N(S)$ is independent, $N(I)\subseteq N(S)\setminus S$. Hence the independent inequality gives Hall for all $S$. Average its permutation matrix with its transpose to get the symmetric nonnegative row-one witness. This conversion gives no improved local Hall assertion.

For M use the existing `cyclicCoboundaryLaplacian` and `cyclicCoboundaryDualVal` at lines 2628–2640 of `DoublyRegStripAndPairwiseC3`. Its `cyclicCoboundary_weak_duality` takes **pointwise** triangle inequalities. Factor out self-adjointness on arc sums and give the new version the hypothesis `∀ u v, T.adj u v = true → cyclicCoboundaryLaplacian T x u v ≤ (tournamentC3Count T u v : ℝ)`, the same arc box and vertex conservation, and the same conclusion. Define `BandFlips T r k F0 F` by reversal of exactly the listed original ordered pairs on the rotation in the existing vertex order. Require step $r$ for `F0`, steps $r-k$ through $r-1$ for `F`. Label intervals by $ir\bmod n$ as in U3 §2. Prove the counter of paired changes per original tail and head, weight nonnegativity and leakage identity before summing.

```lean
theorem bandFlips_dual (T : OrientedDigraph n) (hn : n = 2*r+1)
    (hk : 1 ≤ k) (b : ℕ) (hb : r = b + 3*k + 3) (hp : 0 < b)
    (hs : 64*(k+1)^3 ≤ b^2) (F0 F : Finset (Fin n × Fin n))
    (hf : BandFlips T r k F0 F) :
    ∃ (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ), (∀ u v, 0 ≤ w u v) ∧
      cyclicCoboundaryDualVal T w θ + 5*(F0.card : ℝ)/16 +
        8*(F.card : ℝ)/(b : ℝ) ≤ ((n*(n-1) : ℕ) : ℝ)/2
```

This conclusion feeds the dual side of `CyclicCoboundaryHolds` on the given host. For unequal round substitutions first expose the constant-potential assumption on each internal certificate. The known `cyclicCoboundary_implies_weightedEulerianCH4` requires the unrestricted predicate.

For N define `backScoreNum D q d : ℤ` as $d\sum S_q+\sum_T|O(x)\cap O(y)|$ from §3.2. Cast before subtraction. `ExpandingBlocks D q d` stores a surjective block map, per-block internal degrees and size and expansion hypotheses of U4 Theorem 1, the exact nonempty-link quotient, its orientation, triangle exclusion and transitive-triangle exclusion. Let `sourceExternal` sum the external outdegrees **only at vertices of zero external indegree**.

```lean
theorem block_backScore (D : OrientedDigraph n) (hq : q = 3 ∨ q = 4)
    (hd : 0 < d) (hr : D.Outregular d) (hf : ¬ D.hasDirectedCycleLe q)
    (b : ExpandingBlocks D q d) :
    ((q : ℤ)-2) * d * (b.sourceExternal : ℤ) ≤
      ((q : ℤ)-1) * backScoreNum D q d

theorem backScore_to_mask (D : OrientedDigraph n) (hq : q = 3 ∨ q = 4)
    (hd : 0 < d) (hr : D.Outregular d) (hf : ¬ D.hasDirectedCycleLe q)
    (hu : 0 ≤ backScoreNum D q d) :
    (((q*d+1)*n : ℕ) : ℝ) ≤ ∑ i, ∑ j, omegaTwin D 4 i j
```

For a universal nonnegativity premise, prune, include $d=0$ via the diagonal and transfer pair counts by monotonicity of reach and common-neighbor existence. At three route through `Unif4OnQF3Holds` and `unifPlus3_and_unif4OnQF3_implies_literalCH3.2.2`. At four use `UnifTwinQHolds 4`. For the block conclusion after pruning one must **supply the block hypotheses anew**. Pruning can destroy expansion.

To formalize the finite part of C in N, export `backScore_decomposition` with result `backScoreNum D q d = inVariance D d + ((q : ℤ)-2) * (∑ x, rootTerm D q x) + (if q = 3 then escapeLoss D else 0)`. Use $2m_x$ at three and $m_x$ at four in `rootTerm`. Export `neg_rootTerm_le_common` with conclusion `max (-(rootTerm D q x)) 0 ≤ ∑ w ∈ D.outNbrs x, (commonMinOut D x w : ℤ)`. Use an explicit zero branch for empty common sets. The two-class counting lemma only needs identical rows and columns within each set, zeros across them and disjointness. Clear the factor $n-s$ before applying Cauchy. The asymptotic consequence can wait for A's sequence construction.

For O define `MinBackCut D d X S Y` by a nonempty two-sided partition, no $Y\to X$, $|S|<d$, and `IsStronglyConnectedK D S.card` from `StrongConnThresholdAndFourRegAllQ`. Assume doubly $d$-regular, $3$-free and $v\in X$. Set $A=I(v)\cap S,\ B=\{y\in Y:O(y)\cap A\ne\varnothing\}, F=Y\setminus B,\ R=(X\setminus\{v\})\cup(S\setminus A)$. Use the following interface. `InternalPack3` is an `IsFracMatching` on `backWalkVertexSets D 3 v` supported on sets contained in $X$, with nonnegative rational entries cast to reals. `ResidualMatching` is a nonnegative rational matrix on $R\times B$ supported on actual arcs, left row bounds $1-\operatorname{load}_f$, right column bounds one. `value` in each case sums over exactly that support. Accessors `c.A v` and `c.F v` compute the two sets.

```lean
theorem residual_backArc (D : OrientedDigraph n) (hr : D.DoublyRegular d)
    (hf : ¬ D.hasDirectedCycleLe 3) (X S Y : Finset (Fin n))
    (c : MinBackCut D d X S Y) (v : Fin n) (hv : v ∈ X)
    (f : InternalPack3 D X v) (g : ResidualMatching D X S Y v f)
    (w : Fin n → ℝ) (hw : IsFracTransversal (backWalkVertexSets D 3 v) w) :
    (f.value : ℝ) + min ((c.A v).card : ℝ)
      (((c.F v).card : ℝ) + (g.value : ℝ)) ≤ ∑ u ∈ D.kInBall 3 v, w u
```

Avoid an attained-supremum interface. Any given matching suffices. Clear denominators, split vertices into capacity copies, apply an integral path/cut lemma, append $A\to v$, keep the last three arcs and aggregate paths with equal underlying finite sets. Prove truncation and the weak transversal inequality independently. If maximality is needed later the matching polytope is rational. The unrestricted internal input of size $d-|A|$ is missing. Gate 7 uses $k=q-1$ in the order application. This particular three-step repair is not the two-step assertion for cutoff three.

### 5.6 Capstone migration

Keep `DATG_MasterUnconditional_AllQ` and `DATG_MasterUnconditional_CH3_and_CH4` source-compatible. Add short §6A corollaries for A, B, C, D–F, G–J and K–O under their actual hypotheses. Put negative results in their own group, with the surviving implications beside them. Import leaves into the library entry point and capstone aggregator after verification. No leaf imports `Capstone`. Replace the claim of orthogonality with a dependency table. Keep the original gate numbers as stable references.

| §6B | Action | Exact scope after curation |
|---|---|---|
| 1 | Preserve, defer | Compressed restricted word bound at arbitrary depth. A depth cutoff does not give the quantified statement. |
| 2 | Upgrade | Keep `UnifTwinQHolds`, attach `MasterDNNHolds` as sufficient and `TightTwinFree` as a sibling equivalent to the literal goal for $q\ge3$. Never list `MasterQ4on3Holds` as open. |
| 3 | Preserve | Unweighted power balls at $k\ge2$ give cutoffs $k,k+1$. Add the time-shift classes as independent results. |
| 4 | Narrow the description | The actual proof at lines 627–646 has already split off the dual alternative. Its remaining `hw_pos` is strict at **every** row. Remove all-input clipping from the general agenda at $q\ge7$. |
| 5 | Preserve, defer | Exclude `StrictSubsetGrowthK` with its positive indegree condition. Retain the minimum-degree constraints. |
| 6 | Preserve, defer | Binary Fredholm–binomial bound with the five-cutoff observation restricted to its score range. |
| 7 | Upgrade | Regular maximum fractional transversal only. Attach O, the ordered-core conditional result and the D85 warning. |
| 8 | Preserve | `BipEsc2At D w v` for positive weights. Keep the collision estimate after Hall fails. |
| 9 | Upgrade | Both PE signs on free inputs at 3 and 4. Attach D–F and distinguish the single required tilt from the full envelope. |
| 10 | Cross-reference 4 | `D.mAvg3Mat` at three. Once equality and the strict-alternative equivalence are formalized, leave an alias and one shared unresolved predicate. |
| 11 | Preserve, defer | Single-vertex balance with the exact unweighted right side. |
| 12 | Preserve | Minimal saturated weighted triangle-free equalizer. Do not impose exact unweighted order on it. |
| 13 | Preserve, active | `tournament_triangle_marking_iff_weightedEulerianCH4` uses **all** triangle-free markings and the sum of local minima. The balanced binary specialization counts arcs. |
| 14 | **Retire** | D80 refutes the universal premise of `WeightedEulerianCH4_via_HalfIntegralHodgeTutte`. Keep the proved implication from that premise, the restricted host theorems and the disproof with its exact certificate status. |
| 15 | Preserve, active | `tu_integral_layering_iff_weightedEulerianCH4`. Place averaged coboundary and the band theorem beneath it as sufficient methods. |
| 16 | Preserve | `BHallHolds` on Eulerian four-free inputs with its two families of projected sets. |

Retiring 14 leaves **15 inherited labels** before sharing 4/10. Count predicates, labels and unfinished declarations separately. Do not refill a vacant number. Prefer a `Prop` for each open hypothesis with a proved implication in the buildable library, and an explicit research index for unsolved goals. If the project retains the intentional failure harness, isolate the `done` examples in the excluded research entry point and reconcile the expected list with the catalog and appendix. Do not represent that harness as a successful build.

Acceptance for the future implementer requires isolated leaf checks, import-closure checks, type and axiom inspection of every new public result, then the project CI and capstone replay against the chosen open-goal inventory. Require zero warnings, no proof holes, custom axioms, native decisions or heartbeat overrides in proved code, and only `propext`, `Classical.choice`, `Quot.sound` as possible axioms. Update the inventory from the accepted sources. This is a plan for a later change.


# IV. Manuscript architecture and audit

## 6. Rebuilding the monograph around five questions

### 6.1 Editorial decision and opening

The [master file](../../../paper/datg/datg.tex) is an `amsart` document titled *Directed arithmetic tensor geometry*. Keep that title and its link to arithmetic tensor geometry. Add the subtitle **Foundations of directed algebraic and topological graph theory**. Define DATG once using its existing expansion. The broader field describes the subject of the book. No renaming of the project, Lean namespace or theorem labels is needed.

The organizing question is **what information must a directed graph retain when part of it is replaced?** An ordinary quotient remembers too little. In the first example the necessary information is one number per fiber. The second example needs a function of one real variable. Later examples need simultaneous loads on arcs or a whole divergence vector. This progression explains why one needs matrices, flows and cochains, and why a counterexample to one optimization program leaves the original graph problem alive.

**Suggested abstract after the proposed proofs have been included**

> How much of a directed graph can be replaced without changing an extremal problem? We study this question for graphs with no short directed cycles. We derive substitution formulas for weighted degree games and constrained quadratic minima. For a family of pair-counting bounds we separate linear certificates from certificates built from signed squares. At the extremal order the two kinds of certificate agree, and a repeated-neighborhood test is equivalent to the Caccetta–Häggkvist conjecture. A stationary counting identity relates the order of a graph to the lengths of even returns along its arcs. For tournaments we compare integral markings, fractional matching and averaged triangle inequalities, and prove a matching bound using several vertices at once. The results give exact reductions, theorems on specified graph classes and counterexamples to stronger conjectures. The general short-cycle problem remains open.

Keep [`subsec:miniature`](../../../paper/datg/sections/sec01_intro.tex#L11). After the centered-tensor example, reuse $C_{2q+1}^{1,2}$ throughout the book. Its order is $2q+1$, degree two and first return length $q+1$. The all-ones law divided by $2q+1$ solves the equalizer. Every nonadjacent pair has both directed distances at most $q-1$ because both residues lie in $[3,2q-2]$. Two consecutive step-one arcs and their step-two chord give a transitive triangle. Thus the first running example already distinguishes girth from transitive-triangle exclusion. Introduce the exact-order duplicate test as a question the reader can pose without linear programming. Use $C_5$ with only step one to show the asymmetric raw mask, and the single weighted arc to introduce prescribed totals.

Replace the inventory at `subsec:main-results` (lines 85–158) with a two-page map of five theorems, each with the hypothesis most easily omitted, its consequence and one limiting example. At `subsec:outline` introduce tail rows, exact versus cumulative walks, the three meanings of regularity used here, and the distinction between a universal equivalence, a sufficient condition and a result on a subclass. State the three target propositions with full quantifiers once. In particular display the diagonal term $\sum p_i^2$ in the weighted Eulerian target. Do not write a single unqualified “weighted CH” for the degree game, the soft-kernel trace bound and this energy inequality.

### 6.2 Exact migration of the inputs

The current master places §1 before four `\datgpart` calls, inputs §§2–4 together, then §§5–7, §§8–10, and §§11–14, followed by `\appendix`, `sections/appendices` and `sections/references`. Keep the introduction and appendices in those locations. Replace the middle by the five parts below. Each new basename is a proposed `sections/*.tex` input, in table order. All old filenames below omit `.tex`. Ranges give navigation anchors in the supplied snapshot. Move whole environments with their proofs, including any immediately preceding definitions. Retain each existing label exactly once.

| New part and section | Proposed input | Source and editorial work |
|---|---|---|
| I. What substitution preserves, §2 | `sec02_orientation` | `part1_cones_cocycles` lines 1–83. Keep the scaling obstruction and phase collapse as short examples. |
| §3 | `sec03_substitution` | Same file 84–194, `sec:cocycles`. Put full substitution, walk projection and the five quantities in §3.2 of this report here. State the exact hypotheses beside each formula. Prove the cone law now and refer forward for the other four. |
| §4 | `sec04_support` | Same file from 195, `sec:det-sign`. Minimal-support determinant, Schur elimination, positive equalizers. End with the rational blowup proof and saturation from §1.2. |
| II. Which pair inequalities need signed squares, §5 | `sec05_visibility` | Keep `sec05_half_radius`. Add the bilateral half-girth and twin material from `sec10_resolvent` around 374–468 and 480–499, including `eq:omega-twin`, `thm:omega-twin-allq`, `conj:unif-twin` and the irregular hubs. Keep Gibbs–Perron material with scaling. Introduce raw and symmetrized masks side by side. |
| §6 | `sec06_certificates` | Move the last block of `sec10_resolvent` containing `eq:master-dnn`, `thm:master-dnn-and-linear-dichotomy` and `conj:master-dnn`. Lead with (8) and a table of admissible dual tests. Give the signed-cycle construction before U2's rank lower bound. End with Lemmas 1–2, A′ and A. |
| §7 | `sec07_separations` | Expand the **existing** D83 proof from that block into the $H_g$ family. Add D84 and (9), then the positive certificate on the very same $H_q^{\rm rect}$. Finish with the stronger-girth shell theorem. Place the long scalar estimates in an appendix. |
| III. What a return costs, §8 | `sec08_returns` | New. Start with (10), the order inequality and a nonuniform example. Then give the two-copy lift, bipartite lemma, selected-successor theorem and the even-cycle corollary. Distinguish odd and even return lengths. |
| §9 | `sec09_paths_cuts` | `sec07_power_ball` start through the material before `subsec:snell-qfree3`. Preserve the backward hypergraph, flower, atom and regular-order subsections at 314, 347 and 402. Follow with U4's residual matching theorem and D85. Include the conditional $3d/4$ exclusion with both component conditions. |
| §10 | `sec10_entropy` | `sec07_power_ball` from 470 and `sec10_resolvent` scaling from 205 through the end of the scaling discussion, with `conj:gibbs-perron`. Introduce the escaping walk problem before entropy duality. Show U5's prime $3d+3$ example separating maximum-load and collision estimates. Close with $U_q$ and Theorem C as irregular counting applications linking back to §§5–6. |
| IV. Why several tournament vertices must be considered together, §11 | `sec11_marking` | `sec09_hodge` lines 1–381. Binary markings first, then balanced fractional markings and the flag complex. Develop the Hodge split and general-graph identity only after defining incidence and orientation. |
| §12 | `sec12_layering` | Same file 382–618. Ordering bound, strip, integral potential and `eq:lp-cob`. Put the averaged versus pointwise example before `thm:layering-coboundary`. |
| §13 | `sec13_pivots` | Same file from 619. Separate the duality theorem, Cayley examples, leakage and the later multi-claim theorem at 697 by subject. Prove local $5/16$, local sharpness, then global stability and palette energy. Give D80 a separate negative proposition. End with the growing-band dual and round substitutions in a section of their own within this input. |
| V. Which local quantities fit together, §14 | `sec14_profiles` | `sec06_complementary`. Keep `thm:e4-1`, `thm:e4-2` and `thm:e4-3` as the pencil foundation. Split at `thm:signed-transport` and `thm:slot7c1-cyclic-quad-pe`. Introduce the scalar profile before the cycle applications. Add (4)–(7), paths, posets, gluing and D86. |
| §15 | `sec15_cochains` | `sec08_covariance`, then `sec10_resolvent` lines 1–78, `subsec:girth-cohom`. Show exactly which walk observations determine orientation, then define cochains and their obstruction to compatibility. Cross-reference the tournament incidence operator from §11. |
| §16 | `sec16_resolvents` | `sec10_resolvent` lines 79–204, including binary separation. Return here any purely spectral estimates split out of `thm:doubly-reg-ttconcavity-sawtooth`. Keep analytic assumptions separate from finite combinatorial bounds. |
| §§17–18 | `sec17_hosts`, `sec18_half_circle` | Split `sec11_12_hosts` at line 132, retaining `sec:hosts` and `sec:half-circle`. Present the host adjunction as a way to encode simultaneous constraints. State the depth reached and the first depth requiring new ideas. |
| §§19–20 | `sec19_words`, `sec20_winding` | Split `sec13_14_winding` at 338. Retain `sec:words-modes`, `sec:winding`, long-prefix, shatter and condensation subsections. End with the quantifier over depth and a side-by-side comparison with the exact-order test. |

Where a theorem has several claims, keep the original label on a short summary statement citing the new independently labeled propositions. Use one numbered `\section` per new numbered row. In particular the last topic of §13 should be a `\subsection`. Preserve `sec:cohom-resolvent` at the §15 introduction with a link to §16, and `sec:complementary` at §14. Move any definition needed in an earlier part to §1 or its first use. For example the mask in §5 needs cumulative reach, while the only ingredient of the proof of saturation in §4 is the degree game. It should not depend on the later conic theorem.

### 6.3 What each part should prove in full

| Main result to advertise | What to show on the page | Boundary to print beside it |
|---|---|---|
| Substitution with exact internal values | Work one two-block example in both directions of the minimax argument, then derive the diagonal correction $t_i$. | A shared external successor fills the diagonal block. A sink can break that proof. |
| Separation of program classes | On one drawing of $C_{q+1}$ with $s,t$, color the row class containing 0, show the rectangle inequality and compute the negative square (9). | Failure concerns that dictionary. DNN feasibility there and the rank obstruction on other graphs answer different questions. |
| Stationary even returns | Show a single row pair in the two cases of the cardinality identity. Sum it with the stationary law. Give the time-shift diagram with all four possible layer transitions and their lengths. | $n\ge qd$ at zero deficit with $h=q$ leaves one unit. Explain why the lifted argument supplies it. |
| Stability of tournament matching | Draw the deficient rectangle at one pivot and its overlap at a second. Explain the exceptional pivot count. State the exact stage where local matching is abandoned. | Sharpness at $5/16$ concerns local Hall. The improved global result supplies a fractional matching on $G_T$. |
| Prescribed totals and cohomology | Plot the two profiles at the end of (4), compute the source and sink shifts, then derive the cut correction. In the next chapter give an explicit boundary operator and its kernel. | A real shift in an optimization problem is different from a cohomology class. Use the word “cohomology” only with a specified complex and maps. |

For the first profile figure the two independent unit vertices have $E(r)=g_2(r)-2g_1(r)$ and the singleton has $E(r)=0$. For the tournament example use the seven-vertex rotation from §3.2, followed by the sharper six-vertex separation only after reviewing the Wave 2 proof. For the exact-order construction explicitly caption both inputs as **conditional on a counterexample**. Include a diagram of the projection of the square-cell construction in A′. It is shorter than the two-chain proof and explains why reachability survives. Each figure should illustrate one checkable calculation, with the numbers in the caption.

Distinguish the chronology of evidence. Incorporate Wave 1 proofs with their actual hypotheses. Present the later results listed in §3.3 as improvements only after checking the complete companion arguments, with independent status labels. In particular do not bill $q=6$ as a final barrier, $312499/10^6$ as the best known threshold in this project, or the all-input complementary sign as an open problem at seven. The proof of (6) can be included independently of those improvements.

### 6.4 Repairs required before publication

1. In [`sec09_hodge`](../../../paper/datg/sections/sec09_hodge.tex#L697) `thm:flips-tiltedcob-and-halfht-refutation` records the negative result. In [`appendices`](../../../paper/datg/sections/appendices.tex#L302) `op:dtm` still asks for the refuted universal statement at line 306 and references `conj:half-ht`, for which the supplied section files have no matching label. Remove that item and the corresponding entry of `tab:open-summary` around lines 347–350. Replace it with a backward reference to the negative proposition. Keep the binary equivalences and separate the sufficient fractional problems.
2. Rewrite `app:open` from line 289. Keep `op:word-winding`, `op:bhall`, `op:pe`, `op:pbk` and `op:sinkhorn` as stable anchors. Split visibility and signed squares out of the last into a new `op:tight-order`. Put A′ first, universal DNN second and strict-score feasibility in `op:pe`. Give every row a target, logical direction, strongest proved domain and a failed strengthening. Separate degree three, degree four, cutoff three and cutoff four in the typography. Remove the claim of sixteen unrefuted independent goals in the closing remark and all fixed counts until the index is reconciled.
3. Rewrite `app:lean` lines 1–23 and `tab:lean-index`. Its opening currently speaks of compiling a file that stops at unfinished goals. Give a row per mathematical proposition with exact source module, declaration, hypotheses, verification status and last replay identifier if known. Use four explicit statuses, **proved in text**, **finite certificate checked**, **formal proof replayed**, **open**. A negative result gets the status of its proof. A bridge with an unresolved premise is not a formal proof of its conclusion. Keep the two statuses for a paper proof with a finite check if both apply.
4. Put long arithmetic, the scalar shell sums, graph index sets, dual matrices and stability constants in a certificate appendix before the open problems. State exactly which assertions an executable checks. Keep an elementary proof of each reduction and the witness that explains each failure in the chapter itself. Retain `sections/references` last. Replace report IDs in chapter prose by named results with citations to stable sources and a provenance table in the appendix. Avoid claims of historical priority without a literature check.
5. The master uses section-based theorem and equation counters and a custom `\datgpart` that advances `part` and prints `\Roman{part}`. Its first argument does not set the number. Call the macro five times, in order. Check the custom contents indentation and running heads for two-digit sections. Replace hard-coded old section numbers with references, audit every `\label`, `\ref`, `\eqref` and citation for uniqueness and resolution, then inspect the contents, first theorem of each part, long tables and PDF bookmarks after a clean typeset. This plan changes no TeX source or PDF.

**Style rule for the updater.** Title theorems by their mathematical conclusion, e.g. “A return bound for a stationary walk” and “Matching below the local threshold”. Keep project codes in the index. Replace “closure” with the actual inequality, “killer” with the graph definition, “all-$q$” with the quantified range, “exact” with the equality or dual pair in question, and proof-length claims with the idea of the proof. In each use of “twin” specify whether two vertices share a neighbor or have identical neighborhoods. That distinction separates the mask of §5 from Corollary A′.


## 7. Reproducible audit

From the directory containing this report the entire check is

```sh
/home/brielms/.venvs/dag_ch/bin/python -u -B -W error verify_astra_w2_5.py
```

The [verifier](verify_astra_w2_5.py) uses integer arithmetic, `Fraction`, exact integer square root and least common multiples. It has no input files, random choices, optimization dependencies, subprocesses or file writes. It rejects optimized execution with assertions disabled and invocation without `-B`. A measured run of the final verifier took **7.37 seconds**, peaked at **156,344 KiB** resident memory, exited **0**, and emitted **no warnings**. Timing and memory describe that run. No bytecode cache was created in the deliverable directory.

| Check | Scope and interpretation |
|---|---|
| `audit_support`, `audit_corridors` | A proper-support residual, exact-order equalizers and masks at $q=3,\ldots,7$, $d=1,2,3$. The square-cell lift checks projection on every arc, degree, strong connectivity and identical neighborhoods. The two-chain lift checks disjoint terminal neighborhoods, exact distance exclusions, selected vertex deletions, mask losses and, on small exact examples, a negative equalizer coordinate. Large layer-size calculations cover constant and square-root growth. |
| `audit_gluing` | For each tested weighted graph, a proof of the sign or comparison for **all real shifts** by a finite quadratic calculation. It exercises eight aligned and ten opposite-sign cases in the first loop, all 32 orientations of a five-edge path, arbitrary-cutoff examples through eleven, and 24 opposing mixed-cut cases including zero shared mass and both complementary credits. |
| `audit_profiles` | Heterogeneous substitution for both kernels, translated inner profiles and (5) at four choices of $b$ including endpoints. The 34-vertex complementary example has $E(0)=5759/40$ and clipping excess $33978$ after the specified chain refinement. The ordinary profile passes on those weights. |
| `audit_d83` | The 1,106-vertex strong graph at $g=4$. For each of 29 nonzero-demand rows it computes all 1,106 column loads. The symmetric completion on other rows has floor at least zero by nonnegativity. Counts the paid ordered entries, verifies $51127/51330=1763/1770$ and checks the return-cycle law. |
| `audit_d84` | On the basic graph, signed Gram feasibility and (2) at uniform weights for $q=3,4,5,6,46,47,126,127$. Checks both mask variants. Tests the three scales at the four larger cutoffs, and the whole positive scale continuum at 126 and 127 by a discriminant inequality, including (9) and the exact demand gap. |
| `audit_stationary`, `audit_selected` | Four stationary walks, one nonuniform. For each $1\le h\le n+1$ check the two cases of the counting recurrence, (10) and the order bound with both directions incident. Four selected-successor examples exercise $q<L$, several turns, unrestricted nonselected arcs and the zero-step lift. |
| `audit_packing`, `audit_boundaries` | Odd raw asymmetry, reciprocal seconds, the mask count and an independent local variance calculation at cutoffs three and four. The helper `score_core_bound` checks (11) with the order slack on genuine free examples, including the two-chain controls, and the dense tight control at $k=1$. Two strict U1 margins, U3's Hall polynomial on a finite grid, threshold rounding and a band endpoint, the seven-vertex LP distinction, both D85 degree regimes and the D86 rational excess. |

**How the all-shift checks work.** Partition the real line at $-sW,W,-sw_i-D_i,w_i-D_i$ for every profile involved, translating the aggregate knots too. On each interval the expression is a quadratic in the normalized coordinate $t\in[0,1]$. Values $u,v,w$ at $0,1/2,1$ give coefficients $A=2(u+w-2v), B=w-u-A$ and constant $u$. Test endpoints and the interior stationary point $-B/(2A)$ when present. The two outside rays are constant because all clipped totals agree there. For the correction in (6) include the shared mass knot as well. An equality test checks both extrema. This is stronger than sampling shifts and makes no claim about untested vertex weights.

**How the continuous rectangle check works.** Put $r=\lfloor q/2\rfloor$, $h=\lceil q/2\rceil$, $L_0=\{0,h+3,\ldots,q\}$, $z=h+2$. The two noncore rows miss respectively $L_0\cup\{z\}$ and $L_0$. The core is full, the extra pair is full and all rows in $L_0$ agree. Thus the nonempty row-closed rectangles up to transpose are the three nonempty choices of extra rows against $L_0$, and $\{s\}$ against $\{z\}$ or $L_0\cup\{z\}$. For each, $2X(U,V)\le\rho X(U,U)+X(V,V)/\rho$ for every $\rho>0$ is exactly the squared inequality of §3.1, including zero diagonal sums by taking the appropriate limit. The code constructs $X$ and the lower bounds $y$, clears denominators for all column tests and compares actual cost to $\sum y$. No mesh of scales is used.

**Limits of the evidence.** The lifts in §1 begin from a hypothetical counterexample. The exact-order controls deliberately contain a short cycle. The girth-preserving controls use extra room and are off the exact-order boundary. Neither is reported as a CH counterexample. Universal statements A, A′, B and C rest on their proofs. Parameter ranges for earlier results rest on their cited arguments. The script does not certify all parameters of D83–D86, the strong D84 extension, all tournament stability estimates, a Lean build, or a typeset manuscript. The two files here supply mathematics, a finite audit and change plans only.

