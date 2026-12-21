
# Turn 31 · Track A · Stationary shipments, split closure and tight deletions

**PROVED.** Mirror14 satisfies $D_{3,1}\ge0$ for all real weights and all prices. This closes the last of the five specified overlap controls. The argument converts the search for a first failure into a symmetric matrix on allowed moves. It also gives a structural theorem at three for irregular graphs with sparse contacts to cycles inside outgoing neighborhoods. Both common heads on an arc and the number of two-step paths across a gap can be unbounded.

**PROVED / KILLED.** Full simultaneous linear split closure on a $k$-pair P-matrix needs at most $\max(1,k-1)$ rounds. A positive definite three-pair example survives *every* first-round split inequality in all eight coordinate choices. The example is abstract. Of the 26 graph instances with several flexible pairs, 19 are prime. One prime needs two simultaneous implications, both available in the first round.

**PROVED.** One strict linear system characterizes simultaneous failure of both signed price tests. For a first covering failure, every positive tight law at least two orders smaller is balanced. A singleton packing failure with deletion mass one forces a saturated prime deletion. Tight vertex-transitive deletions and arbitrary heterogeneous trees of them are excluded from the packing branch. Both endpoints of the slack interval give quantitative packing constraints.

**OPEN.** Unrestricted CH, the unrestricted radius and threshold inequalities, universal one-round graph conditioning, signed prices for all irregular $K_4$-free graphs, and exclusion of the entire singleton packing branch remain open. All finite verifications below are in the [offline lab](dag_turn31_trackA_lab.py). Prior results used as starting points are rederived where needed.

## 1. Normalization, equivalence and an adaptive algorithm

Let $q\ge3$ be integral. A legal graph is finite, nonempty, oriented, loopless and has no directed cycle of length at most $q$. Use tail rows of $A$, successor and predecessor sets $O_i,I_i$, gap sets $F_i$, and
\[
 h=q-2,\quad F=J-I-A-A^T,\quad B=I+qA,\quad L=I+(q/h)F,\quad
 hL=qJ-B-B^T,\qquad \kappa=2/(qh).
\]
Here $J$ is all ones. For a probability $x$ let $G=x^TFx=2T$, $K=(1-\|x\|^2)/2$, $c=Ax$, $C_x=\kappa T$. Write $i\leadsto j$ for directed distance at most $r$, including holds. A shipment $f$ is a nonnegative array on these moves with row sums $x$. The set of its column marginals $u$ is $P_r(x)$. The all-price assertion $D_{q,r}\ge0$ means
\[
 W_r(v)^2\le \|v\|^2+C_x,\quad
 W_r(v)=\sum_i x_i\min_{i\leadsto j}(c_j+v_j),\qquad v\ge0.
\]

**PROVED · Exact decision and reconstruction.** As in Turn 30, this assertion at $x$ is equivalent to
\[
 \min_{u\in P_r(x)} H_x(u)\le C_x,\qquad H_x(u)=(u^Tc)^2+C_x\|u\|^2. \tag{1}
\]
Sufficiency follows from $W_r\le u^Tc+\|u\|\|v\|$ and Cauchy. At a minimizing $u$ with $H_x>C_x$, one has $a=u^Tc>0$. First variation minimizes the linear cost $ac+C_xu$ at $u$, so $v=C_xu/a$ gives $W_r=H_x/a$ and strict failure by $H_x(H_x-C_x)/a^2$. If $G=0$ the occupied tournament is transitive and its sink works from every occupied row.

Here is an explicit price-independent, input-dependent rule on every graph proved below. For $G>0$ take the first feasible bipartite forest passing the following tests, in any fixed order. Use all positive rows and any subset of targets. In each tree write $X$ for the sum of its row masses, $J'$ for its target set, $m=|J'|$ and $S=c(J')$. Use one common number
\[
 \lambda=\frac{\sum_{\rm trees}XS/m}
 {C_x+\sum_{\rm trees}(\sum_{j\in J'}c_j^2-S^2/m)},\qquad
 u_j=(X+\lambda S)/m-\lambda c_j\quad(j\in J').
\]
Other targets have load zero. Solve the flows by leaf removal. Require nonnegativity and check that every positive move minimizes $u_j+\lambda c_j$ over **all** accessible targets of its row. Divide by the source mass to obtain the row probabilities, holding at zero rows. Indeed a compact optimum exists, alternating around a bipartite cycle removes an edge without changing either marginal, and first variation makes $u_j+(u^Tc)c_j/C_x$ constant within each remaining tree. Substitution gives exactly the formula. Conversely the tests imply first-order optimality for a convex quadratic. Strict convexity gives a unique marginal when $G>0$, though the flow can vary. The lab pivots between forests and checks these signs exactly.

At input mass $N>0$ apply the probability assertion to $(x/N,v/N)$ to get $W_r(x,v)^2\le N^2(\|v\|^2+\kappa T(x))$. Use $v=(b\mathbf1-qAx)_+/q$, for which $W_r(x,v)\ge Nb/q$, to get, for any $b\ge0$,
\[
 V_A(x;b)=\|(b\mathbf1-qAx)_+\|^2+(q/h)G\ge b^2 .
\]
The zero input is immediate. For $z\ge0,\ Bz\ge\mathbf1$ the residual at one is bounded by $z$, so $Q_A(z)=z^TLz\ge1$. Writing $Z=\sum z_i$, $hQ_A\le qZ^2-2Z$ excludes $Z<1$. Minimum outdegree $d\ge n/q$ would supply such a cover by $z=\mathbf1/(1+qd)$. Thus every all-weight radius result here implies the corresponding CH assertion.

**Substitution.** At a fixed radius complete substitution of certified blocks into a certified quotient preserves the assertion. Give each block mass $X_i$ and outer price $\sqrt{\|v|_i\|^2+\kappa T(i)}$ with internal gap mass $T(i)$. Its internal mean of minimum scores divided by $X_i>0$ is bounded by this price, as is its least score, also at zero mass. Add the common external outgoing mass. Every member of a different reachable block is available to each root in the source block, so its average is bounded by the outer minimum. Sum and split the gap costs. Short cycles crossing blocks would project to short closed walks. In particular a least failing induced subgraph is prime, meaning it has no proper nonsingleton set with uniform exterior incidences. Contracting such a module gives a smaller induced representative.

## 2. PROVED · A symmetric matrix indexed by moves

Set $y=qv$, $l_i=\min_{i\leadsto j}(qc_j+y_j)$, $W=\sum x_i l_i$. A failure is equivalent to negativity for some $b>0$ of
\[
 \mathcal J_b=(q/h)x^TFx+\|y\|^2-2bW+b^2.
\]
Use $b=W$ in one direction and complete the square in the other. Define
\[
 \mathcal K(b)_{ij,kl}=(q/h)F_{ik}-qb(A_{jk}+A_{li})+b^2(1-[j=l]).
 \tag{2}
\]
It is symmetric, with both indices ranging over moves.

### Theorem 1 · A linear obstruction at each scalar price

A least failing induced subgraph has some $b>0$ and a probability $f$ on moves, of strictly positive row sums, with
\[
 \mathcal K(b)f\le\gamma\mathbf1,\quad
 (\mathcal K(b)f)_e=\gamma\ \text{if }f_e>0,\qquad \gamma<0.       \tag{3}
\]
Conversely any such witness gives an actual violation there.

**Proof.** Fix a failing $b$ and minimize $\mathcal J_b$ on the simplex and all real $y$. Coercivity in $y$ gives attainment and replacing negative prices by zero decreases the objective. A zero input coordinate would give a smaller failing graph by deleting it, since balls shrink and the remaining outgoing costs stay unchanged. Thus the input is interior. The objective is a maximum over deterministic choices of one move per row of smooth quadratics. A convex combination of the active gradients vanishes on the tangent space. Otherwise strict finite separation gives a common decreasing direction for every active function, contradicting minimality. Mix the corresponding choices with these coefficients and multiply each row by $x_i$, giving $f$ with column sums $u$. Price variation gives $y=bu$. Half the input gradient is constant across roots and equals
\[
 (q/h)(Fx)_i-b\{l_i+q(A^Tu)_i\}.
\]
Adding $b^2$ gives $(\mathcal K f)_{ij}$ on used moves. Other moves can only decrease it. Averaging gives $\gamma=f^T\mathcal K f=\mathcal J_b<0$. Conversely the inequalities and equality on used moves say precisely that every such move minimizes $qc_j+bu_j$ in its row. Use $y=bu$, giving the same negative value. $\square$

For $r\le h$ only $0<b<q$ needs testing. Put equal mass on all holds in a test vector $\alpha$. Then $n(\mathcal K\alpha)_{ij}$ equals
\[
 (q/h)|F_i|-qb(|I_i|+|O_j|)+b^2(n-1).
\]
The two neighbor sets are disjoint and avoid $i$ by girth, since $i\leadsto j$ takes at most $h$ steps. This is nonnegative for $b\ge q$, contradicting (3) by symmetry.

**Linear exclusions.** At fixed $b$ any $\alpha\ge0$ of positive sum with $\mathcal K\alpha\ge0$ excludes (3). If $\alpha$ is allowed to be signed only at $e$, it excludes $f_e>0$, since that row would be an equality in (3). One can run many such tests in parallel, then require $\mathcal K\alpha\ge0$ only on remaining moves for the final nonnegative test. In every case the contradiction is $0\le f^T\mathcal K\alpha\le\gamma\sum\alpha<0$.

A particularly useful sufficient condition uses a probability $\alpha$ on moves with row and column marginals $w,\eta$. It suffices that, on every move $i\leadsto j$,
\[
 qh\big(\eta(I_i)+w(O_j)\big)^2\le 4w(F_i)(1-\eta_j).          \tag{4}
\]
This is the discriminant test for $(\mathcal K\alpha)_{ij}$, including zero leading coefficient. The test distribution is independent of $x$. The shipment for the input is the adaptive rule of §1.

**Interval certificates.** For $b=(lX+r'Y)/(X+Y)$ with $X,Y\ge0$ clear denominators in $(X+Y)^2h\mathcal K$. Multiply by $X\alpha_0+Y\alpha_1$. The lab checks all four cubic coefficients componentwise, with both vectors of positive sum and the specified signs. Endpoints are included. It proposes small supports by linear programming, clears rational denominators or solves a tight square subsystem exactly, and checks every coefficient over integers. Failure to find a proposal only triggers a different test or interval subdivision. No negative LP status certifies any exclusion.

### Theorem 2 · Mirror14 at three

For the zero-based outgoing bit masks
~~~
1638 7612 4440 12320 8320 6480 4752 10504 13312 6554 6232 12292 8208 1
~~~
the full radius-one inequality holds on every induced subgraph, hence also under arbitrary nested complete substitution with other certified graphs.

Here is the local reduction used in the proof. At $q=3,4$, a first radius-one failure needs a nonempty sinkless $O_i$. Otherwise choose a sink $\sigma(i)$ in each nonempty $O_i$, holding at actual sinks, and put $S_j=\sigma^{-1}(j)$. A single fiber forces a common sink and is immediate. Write $p_j=x(S_j)$, $m=\|p\|$, $K_f=(1-m^2)/2$, $T_S=\sum_j T(S_j)$, $\Delta=T-T_S$, $D^2=\|v\|^2+\kappa T_S$. For $i\in S_j$ let
\[
 U_i=\bigcup_{k\in(\{i\}\cup O_i)\cap S_j}(O_k\setminus S_j),
 \quad M=\sum_i x_i x(U_i),\qquad R=\sum_i x_i x(O_{\sigma(i)}).
\]
Applying the induction assertion inside each fiber and adding external costs gives $W_1(v)\le mD+M$. Testing the chosen heads gives $W_1(v)\le mD+R$. The exits in $O_j$ are gaps of $i$, outside $S_j$ and disjoint from $U_i$ by the sink condition at each internal candidate. Charges follow walks of length at most two, so adjacent pairs are charged at most once. A gap can be charged both ways only at three. At three $R\le2\Delta,\ M+R\le K_f+\Delta$, whence $\min(M,R)^2\le4K_f\Delta/3$ by splitting at $\Delta=K_f/3$ and using $\Delta\le K_f$. At four $R\le\Delta,\ M+R\le K_f$, giving $\min(M,R)^2\le K_f\Delta/2$. These are $(1-m^2)\kappa\Delta$ in each case. Cauchy finishes.

For Mirror14 enumerate all subsets of size at least five, the minimum for a root with a cycle among its successors. Discard those without a sinkless row and those with a module. The module test closes each pair under all vertices distinguishing members by an incoming or outgoing incidence. Exactly 1,819 subsets remain. Refining vertex colors by both neighbor color multisets and individualizing ties gives 481 labeled adjacency matrices after permutation. Equal keys literally have the same permuted matrix. On these representatives start with $[0,1],[1,3]$ and bisect as necessary. The verified final intervals consist of 944 direct, 18 single-pivot and 2 batch exclusions. In a batch each signed test individually forces its corresponding flow to zero. This covers every scalar and every possible first support by Theorem 1. The proof is finite and exact over the entire continuum of inputs and prices. $\square$


## 3. PROVED · Irregular graphs and the all-cutoff radius

### Theorem 3 · Cycles inside outgoing neighborhoods

At three the following conditions suffice for $D_{3,1}\ge0$. For every $i$ with cyclic $O_i$ require that each predecessor of $i$ sends only to $i$. For every **induced directed cycle** $C$ inside $O_i$, of length $k$, require
\[
 k\ge10,\qquad |I_a\cap C|,\ |O_a\cap C|\le k/10\quad(a\ne i).
\]
The bound applies also to members of $C$. No assumption is made on contacts outside the indicated sets. There is no bound on the number of exceptional roots.

**Proof.** These conditions are hereditary. A first failing support has a nonempty sinkless $O_i$ by §2. A shortest cycle in it is induced, since any chord gives a shorter directed cycle. If $F_i$ is empty, $O_i$ is a proper module. Every predecessor sends only to $i$ and cannot receive from $O_i$ by triangle exclusion. So choose $t\in F_i$. Give mass $3/5$ uniformly to $C$ and $2/5$ to $t$, obtaining $w$. Hold it all, except that if $t$ sends to some $r\in I_i$, ship $3/25$ from $t$ to one such $r$. Write $\eta$ for the result and $\epsilon\in\{0,3/25\}$ for the amount moved.

Check (4) for a move $a\leadsto j$.

* If $a,j\ne i$, then $w(F_a)\ge(3/5)(1-2/10-1/k)\ge21/50$ and $1-\eta_j\ge3/5$. The contribution from $C$ to $\eta(I_a)+w(O_j)$ is at most $3/25$. Vertex $t$ cannot contribute twice by girth, and the moved mass sends only to $i$. The sum is at most $13/25$, with $3(13/25)^2\le4(21/50)(3/5)$.
* If $a=i$, then $w(F_i)=2/5$ and $\eta(I_i)=\epsilon$. On the hold $w(O_i)=3/5$ and $\eta_i=0$, so $3(18/25)^2\le8/5$. For $j\in O_i$ we have $w(O_j)\le2/5+3/50$ and $\eta_j\le3/50$, which again suffices.
* If $a\ne i,\ j=i$, then $a\in I_i$ has no incidence with $C$, so $w(F_a)\ge3/5$. With no transfer, $t$ sends to no predecessor and $\eta(I_a)=0$. With a transfer, $\eta(I_a)\le7/25$. Hence $3(22/25)^2\le12/5$ suffices.

Theorem 1 now excludes the support. $\square$

### Theorem 3A · Arbitrary incoming neighborhoods in the $K_4$-free case

**PROVED.** Suppose the underlying graph is $K_4$-free. For every root $i$ with cyclic $O_i$, require that either $I_i$ is acyclic or $O_i$ is itself an induced directed cycle. For every induced directed cycle $C\subset O_i$, require
\[
 |C|=k\ge30,\qquad |I_a\cap C|,\ |O_a\cap C|\le k/30\quad(a\ne i).
\]
Here and below containment permits equality. Then $D_{3,1}\ge0$. In particular when the cyclic neighborhoods are cycles there is **no restriction on the predecessor graphs**. The two alternatives can differ from root to root.

**Proof.** The assumptions pass to induced subgraphs. Choose a first failing support and a bad root $i$ and cycle $C$ as before. Induced predecessor and successor graphs of any vertex are triangle-free in the underlying sense.

If $t\in F_i$ exists, take $w$ of mass $0.55$ uniform on $C$ and $0.45$ at $t$. All terminating decimals in this proof are exact rationals. If $O_t\cap I_i$ is nonempty, send $0.18$ of the mass at $t$ to a sink $r$ of that intersection, holding the rest. Such a sink exists by acyclicity of $I_i$ in the first alternative. In fact in either alternative a shortest cycle in this intersection would be induced in $O_t$ with **all** members sending to $i$, violating the contact bound at $i$ for root $t$. In the empty case simply hold everything.

For $a,j\ne i$ on a move, $w(F_a)\ge0.55(1-3/30)=0.495$. With a transfer $\eta_j\le0.27$ and
\[
 \eta(I_a)+w(O_j)\le0.45+0.18+2(0.55)/30=2/3,
\]
since $t$ cannot be counted twice. Thus $3(2/3)^2\le4(0.495)(0.73)$. Without a transfer replace $0.27$ by $0.45$ and omit $0.18$ in the sum, still giving (4). At $a=i$, the hold has sum at most $0.73$, gap mass $0.45$, and $\eta_i=0$. On an exit from $i$ the sum is at most $0.18+0.45+0.55/30$ and $\eta_j\le0.55/30$. Finally for $a\in I_i,\ j=i$ one has $w(F_a)\ge0.55(29/30)$ since $C$ cannot send to $a$. The sink choice prevents both $t$ and $r$ sending to $a$, hence $\eta(I_a)\le0.27$ even in the transfer case. The sum is at most $0.82$, and $3(0.82)^2\le4(0.55)(29/30)$.

It remains to treat $F_i=\varnothing$. If $I_i$ is empty, $O_i$ is a module. If $I_i$ has a source $r$, this is a source in the whole support. There is a clean arc $r\to c$, meaning $O_r\cap O_c=\varnothing$. Use $c=i$ if $O_r\cap O_i$ is empty, and otherwise take any $c$ in that intersection. The intersection is independent by $K_4$-freeness and $c$ cannot send to $i$ or into $I_i$. Concentrate the test law on $r\to c$. In (4) only $a\in O_c$ incurs a positive sum, equal to one. Then $r$ is a gap of $a$ and $j\ne c$, as required.

In the remaining case $O_i=C$. Choose a shortest directed cycle $D$ of length $l$ inside $I_i$. It is induced. Put mass $p$ uniformly on $D$ and $1-p$ at $i$. Send $D$ to $i$ and $i$ into $C$, with a possible diversion directly from $D$ into $C$ described below. No target is in $I_i$. For a move starting at $i$ the sum in (4) is zero. For $a\in I_i$ it is zero unless $j\in I_i$, in which case it equals $1-p+p|O_j\cap D|/l$ and $\eta_j=0$. For $a\in I_i\setminus D$ its neighbors in $D$ form an independent set, as do the neighbors there of any other outside member of $I_i$. Thus $w(F_a)\ge p/2$ and the sum is at most $1-p/2$. For $a\in D$, $w(F_a)=p(1-3/l)$. If $j\notin D$ is a successor in $I_i$, it already has $a$ as a neighbor in $D$, so $|O_j\cap D|\le\lfloor l/2\rfloor-1$. For $j\in D$ this count is one. These estimates give (4) for $p=2/3$ when $l\ge6$. For $l=5$ use $3(1/3+2/15)^2\le4(2/3)(2/5)$, and for $l=4$ use $p=0.7$ and $3(0.3+0.7/4)^2\le4(0.7)/4$.

For $a\in C$ put $d_a=|I_a\cap D|/l\le1/2$. Indeed consecutive members of $D$ cannot both send to $a$, since together with $a,i$ they would form a four-clique. Then $w(F_a)=p(1-d_a)$, the sum in (4) is $\eta_i+\eta_{a^-}$ with $a^-$ the previous cycle label, and $j=a$ or $a^+$.

* If $l\ge5$, fewer than or equal to $4k/30$ labels have $d_a>1/4$ by counting contacts from $D$. Choose four distinct centers in $C$ whose predecessor, self and successor all have $d\le1/4$. At least $k-12k/30$ centers qualify. Send the mass at $i$ equally to them. If $d_a>1/4$ the sum is $2/3$ and $\eta_j=0$, so (4) holds. Otherwise the sum is at most $3/4$, $\eta_j\le1/12$ and $w(F_a)\ge1/2$.
* If $l=4$, call $a$ heavy if $d_a=1/2$. Select two heavy labels if possible, otherwise all of them. Divert $0.08$ directly from an incident member of $D$ to each selected label. Even two diversions from the same member cost at most $0.16<0.7/4$. Send $i$'s mass equally to four distinct remaining labels, avoiding the predecessor of the heavy label if it is unique. Then $\eta_j\le0.08$ on $C$. With at least two heavy labels $\eta_i=0.54$, so the sum is at most $0.62$. With exactly one, its own sum is $0.62$. Thus at every heavy label $3(0.62)^2\le4(0.35)(0.92)$ suffices. Elsewhere the sum is at most $0.78$ and $3(0.78)^2\le4(0.525)(0.92)$.

This verifies (4) on all moves and finishes the proof. $\square$

For an explicit strong irregular $K_4$-free subfamily take a directed $k$-cycle, $k\ge20$, add $r\to i\to C$ with the last join complete, and add independent satellites, each receiving from between one and $\lfloor k/10\rfloor$ cycle vertices and sending only to $r$. There are no other arcs. A return through a satellite takes at least four steps. There is no four-clique since the cycle has clique number two, the satellites are independent, and none meets $i$. Only $i$ has a cyclic outgoing neighborhood. Give arbitrarily many satellites the consecutive parents $0,1$, and one satellite $\lfloor k/10\rfloor$ parents. The arc $0\to1$ has unboundedly many common heads and the gap from $i$ to the last satellite has unbounded two-step multiplicity. This also permits arbitrary different choices of the remaining parent sets. The proof needs neither disjoint target lists nor a fixed shipment for all inputs.

### Theorem 4 · DAGs, intervals and substitutions for every cutoff

**PROVED.** $D_{q,h}\ge0$ holds on all DAGs and on $C_N^{1,\ldots,d}$ for $N\ge qd+1$, and on arbitrary complete substitution trees of these. The two basic estimates are from Turn 20. For $q=3,4$ the local reduction of §2 already gives radius one on all graphs with acyclic outgoing neighborhoods.

For a DAG at $q\ge4$, more generally take $s$ with $qh\le4s(s-1)$, which includes $s=h$. At a failing input minimize $\mathcal J_b$ jointly over $b\ge0,y$ with $x$ fixed. A feasible marginal $u$ of norm below one makes this coercive, since $W\le q u^Tc+\|u\|\|y\|$ and $b^2+\|y\|^2-2b\|u\|\|y\|$ is positive definite in $b,\|y\|$. Such a marginal exists by holding or splitting unless the input is concentrated on an actual sink, which cannot fail. The negative minimum has $b=W>0$ and $y=b\pi$ for a destination probability $\pi$ supported by minimizing moves, by the price variation of §2.

Let $a$ be the mass of roots unable to reach an actual sink in $s$ steps, $M$ the largest coordinate of $\pi$ at any sink, $P=1-(1-a)M$. Then $M\le1-a$. Other roots pay at most $Mb$. If $a=0$ then $b=W\le Mb$ gives $\|y\|\ge b$, impossible. From a bad root follow the latest successor in a topological ordering. The first $s+1$ vertices are distinct nonsinks, with outgoing rows in successive disjoint forward intervals. The last $s$ rows lie in forward gaps of the initial root. The sampled prices sum to at most $(1-M)b$. With $t_i$ the total mass after $i$ and $g_i^+$ its forward gap mass,
\[
 (s+1)l_i\le qt_i+(1-M)b,\qquad sl_i\le qg_i^++(1-M)b .
\]
Using $\sum_{\rm bad}x_it_i\le a(1-a)+a^2/2$ and $2\sum_i x_i g_i^+=G$ yields
\[
 b[(s+1)P-a(1-M)]\le qa(2-a)/2,\qquad
 (q/h)G\ge(2b/h)[sP-a(1-M)].
\]
Since $a(1-M)\le P$, $P^2-a(2-a)(1-M^2)=(1-a-M)^2$ and $qh\le4s(s-1)$, the lower bound is at least $b^2(1-M^2)$. Together with $\|y\|\ge Mb$ this contradicts failure.

For intervals the wraparound distance gives legality. Hold if $T\ge hK/q$, since $(K-T)^2\le2\kappa TK$ there. Otherwise average the pushes by $d,2d,\ldots,hd$. The resulting $u$ has $\|u\|\le\|x\|$. The outgoing windows at the translated targets are disjoint and lie in the original gap set. Thus $u^TAx\le G/h$ and $(G/h)^2\le G(1-\|x\|^2)/(qh)$ by the remaining range. This proves (1). Apply substitution from §1.

**OPEN.** Acyclicity of all $O_i$ at $q\ge5$ supplies no common topological ordering for this proof. The unrestricted all-cutoff radius conjecture and the full irregular $K_4$-free assertion at three remain open.

### Exact KKT dissection and adversarial probes

For the two starting laws use the uniform law and the normalization of $z_i=1+((i^2+7i)\bmod23)$. The lab recovers one optimal flow by exact augmentations along minimum-price moves. The entries below count split roots and occupied targets and give the mass held at the roots. Flow statistics refer to that reconstruction.

| graph | uniform splits | targets | held | skew splits | targets | held |
|---|---:|---:|---:|---:|---:|---:|
| Mirror14 | 5 | 7 | $299/3108$ | 5 | 8 | $417850/3340113$ |
| $\mathbb Z/15$, steps $1,2,4,8$ | 0 | 15 | $1$ | 8 | 12 | $498833/2249742$ |
| Relax14 | 4 | 6 | $3/14$ | 6 | 6 | $290957/1527195$ |

For instance skew Mirror14 sends root 1's nine units to 3 and 4 in amounts $109892/21007,79171/21007$. Its normalized margin $C_x-H_x$ is $309521581072/5754078035883$. The lab prints every move. Mirror14 and Relax14 have underlying four-cliques. The cyclic 15-label control is regular and $K_4$-free. Twenty distinct irregular strong prime deletions of it retain a sinkless row and supply the irregular controls. Of the 46 reconstructed flows, 45 split a root.

| $(q,r)$ | graph trials | exact QPs | zero margins | certified segments |
|---|---:|---:|---:|---:|
| $(3,1)$ | 23 | 417 | 42 | 278 |
| $(5,3)$ | 36 | 849 | 45 | 607 |
| $(6,4)$ | 36 | 863 | 24 | 628 |

There were no negative margins. The last two groups each include 24 strong primes, paths, banded and randomly shortcut deep DAGs, a transitive tournament, intervals, cycle blowups and perturbed layers. Six separate initial probes at orders 41 and 49 cover width one, width five and full forward width. The earlier radius-one failures on the three-vertex path and shortest legal cycle are also replayed and repaired at $h$ on the same inputs. The search uses projected gradient proposals rounded to integer masses. Every point is checked by rational flows and exact optimality. A segment mixes the two feasible shipments along with their inputs. In homogeneous mass units the numerator
\[
 (z^TFz)((\mathbf1^Tz)^2-d^Td)-qh(d^TAz)^2
\]
for destination mass $d$ becomes a binary quartic. Nonnegative integer or rational coefficients certify the entire segment. Counts are checks, with no inference of universality from the search.


## 4. Linear conditioning

At threshold one use $0\le t\le\mathbf1$, $y,s\ge0$, $Y=\sum y_i\le1$. The bare stationary columns have
\[
\begin{array}{c|cc}
 &s&\text{stationarity}\\ \hline
 V&At+y-\mathbf1&Ft=qhA^Ty\\
 Q&Bt-\mathbf1&Lt=B^Ty .
\end{array}                                                     \tag{5}
\]
A true first failure gives $Y<1$ and $s_i y_i=0$. For $V$ take $t=qx$ and minimize with $y=(\mathbf1-At)_+$. Capping $t$ at one preserves coverage where it changes a row and cannot increase the gap cost. A zero coordinate allows deletion. Differentiate at a positive minimum over the orthant and pair with $t$ to obtain (5) and value $Y$. For $Q$ see §6. The stationarity equations give
\[
 Y+y^Ts'=Y'+(y')^Ts                                             \tag{6}
\]
for any two signed columns, by symmetry of $t^TLt'$ or $t^TFt'/(qh)+y^Ty'$.

The **original parallel round** tests both zero faces of every remaining pair on the same cone. An impossible face forces the other partner zero. Impose the entire batch and test whether any $Y<1$ remains. The stronger operation on a bounded polytope $P$ is
\[
 \mathcal S(P)=\bigcap_i\operatorname{conv}
 \big((P\cap\{s_i=0\})\cup(P\cap\{y_i=0\})\big).                  \tag{7}
\]
It uses linear inequalities only. For example each hull has a formulation as a sum of two scaled copies of the input polytope on the respective faces, with nonnegative scale factors adding to one. All side constraints are retained. This distinction matters in both directions.

### Theorem 5 · PROVED · Full split closure for all P-matrices

After assignments let the $k$ remaining pairs be $s\ge0,\ y=c+Ms\ge0$ with arbitrary additional linear constraints and bounded full polytope. Suppose $M$ is a P-matrix, meaning all principal minors are positive. Then at most $\max(1,k-1)$ iterations of (7) leave only complementary points. In particular this holds for every symmetric positive definite partner matrix. No positivity assumption on $c$ is needed.

**Proof.** Complementary solutions have unique pair coordinates. For differences $d$ of two slack vectors, $d_i(Md)_i\le0$ by complementarity. Restricting to the nonzero support, a principal block plus a nonnegative diagonal would have a null vector. Its determinant is positive by expansion in principal minors. A scalar with positive slope therefore takes at most one split.

For two pairs choose coordinates $w_i$ from either side, writing the partners as $\ell=c_*+M_*w$. Make both off-diagonals nonpositive. If already so, use the original choice. If both are nonnegative take the inverse. For opposite signs pivot the row with positive off-diagonal. In order of the remaining index and then the pivot, the transformed matrix for pivot 1 is
\[
 \begin{pmatrix}
 M_{22}-M_{21}M_{12}/M_{11}&M_{21}/M_{11}\\
 -M_{12}/M_{11}&1/M_{11}
 \end{pmatrix}.
\]
All these choices have positive diagonals and determinant, so $M_*^{-1}\ge0$ entrywise. If $c_*\ge0$, then $\ell_i\le c_{*i}$ on both zero faces of pair $i$. Hence $M_*w\le0$ in (7), forcing $w=0$. If $c_{*i}<0$ the face $w_i=0$ is impossible and $\ell_i=0$ is forced. The other split at such a point uses only points with $\ell_i=0$, by nonnegativity. On that face the remaining scalar has positive slope by the Schur complement, proving the claim in one round.

In general taking a nonnegative coordinate's zero face commutes with (7), since every positively weighted summand giving zero must itself vanish there. On $s_i=0$ the reduced matrix is a principal block, and on $y_i=0$ it is a principal Schur complement, still P by the determinant quotient formula. For $k\ge3$ after $k-2$ rounds both faces of pair 1 therefore contain only complementary points. The next split at 1 takes their hull, still complementary by uniqueness. This proves the bound. $\square$

The P assumption is a hypothesis on the remaining system. For example in $Q$, $y=B^{-T}LB^{-1}(\mathbf1+s)$ and fixing prices eliminates the corresponding block by Schur complementation. Nonsingularity of the relevant blocks does not imply the P property. Without P, a general bound of $k$ rounds to the complementary hull follows by the same exposed-face induction, with no uniqueness conclusion. The saving at $k=2$ and the exact three-pair obstruction concern the stronger rule.

### KILLED · One simultaneous round even with all principal pivots

Here are raw unscaled pairs with
\[
 7M=\begin{pmatrix}16&12&-4\\12&16&4\\-4&4&15\end{pmatrix},
 \qquad 7c=(-544,-576,-18)^T .
\]
The leading minors are positive. The unique complementary solution is $s_*=(16,24,0)$, $y_*=(0,0,2)$. With $K_0=10000$ use actual pairs $(s,y)/K_0$ and define
\[
 D=16y_1+24y_2-2s_3=-c^T(s-s_*),\qquad
 Y=1+(1-D)/K_0^2 .
\]
Use the signs, $s\le K_0\mathbf1$, $Y\le1$, and one assigned zero slack with nonnegative price $Y-\sum y_i/K_0$. This realizes (6) since $M$ is symmetric and the price sum varies by $c^Ts/K_0^2$ up to a constant. At the complementary solution $Y>1$, so there is no feasible complementary point.

In the chart $w=(y_1,y_2,s_3)$ the other partners are
\[
 (s_1,s_2,y_3)^T=(16,24,2)^T+
 \tfrac14\begin{pmatrix}4&-3&4\\-3&4&-4\\-4&4&4\end{pmatrix}w.
\]
The common survivor $w=(7,10,6)$ gives $s=(43/2,91/4,6)$, $y=(7,10,11)$ and $D=340$. For each split use endpoints $t a$ and $t(w-a)/(t-1)$ with weights $1/t,1-1/t$.

| pair | $a$ | $t$ | endpoint deficits in $D$ units |
|---:|---|---:|---|
| 1 | $(7,47/5,0)$ | 320 | $108032,\ 768/319$ |
| 2 | $(6,10,6)$ | 48 | $15552,\ 768/47$ |
| 3 | $(7,0,6)$ | 2 | $200,\ 480$ |

Each endpoint is feasible and strictly deficient since $D>1$. The first two rows give $s_i=0$ then $y_i=0$, the third the opposite order. Every principal pivot is an invertible affine coordinate change. The same combinations therefore pass every valid single-pair hull cut in all eight charts, including the off-diagonal truncation bounds of Turn 30. The lab checks all charts explicitly. A second full round empties this polytope by Theorem 5. This is a sharp abstract barrier at three pairs. It gives no legal graph realizing the block.

### Theorem 6 · PROVED · A one-round graph mechanism

For covering columns write $a=t+hy$. Then $B^Ta=(q\sum t-1)\mathbf1-s$. On an arc $i\to j$ with $I_i\subseteq I_j$,
\[
 s_i-s_j=(B^Ta)_j-(B^Ta)_i\ge(q-1)a_i+a_j .
\]
Consequently $y_i=0$ on both zero faces of pair $i$. One full split kills this price. No saturation or containment of outgoing sets is needed.

Suppose a core $H$ has a balanced probability $\nu>0$, meaning $B_H\nu=B_H^T\nu=\mathbf1$. For an outside label $i$ write $o_i=\nu(O_i\cap H)$ and $p_i=\nu(I_i\cap H)$. Then
\[
 Y-1=\nu^Ts_H+\sum_{i\notin H}
 \left[\frac qh(1-o_i-(q-1)p_i)t_i-(qo_i-1)y_i\right].             \tag{8}
\]
Indeed $L_H\nu=\mathbf1$. Pair the restricted stationarity equations with $\nu$ and eliminate $\sum_H t_i$ using the tight-core slack expression. Thus if $o_i+(q-1)p_i\le1$ throughout and each $o_i>1/q$ has the domination above, a single full split gives $Y\ge1$. The original rule suffices if the corresponding slack-zero faces are impossible.

For example use the interval on $n=qd+1$ labels and add arbitrarily many outside labels. At $i$ choose a start $j$, send to an interval of length $d+1\le L_i\le2d$ starting at $j$, and receive from the $r_i=2d+1-L_i$ positions immediately before $j$. Add arbitrary legal arcs among the outside labels. Without these arcs each passage through an attachment advances between 1 and $2d$ positions, replaceable by at most two core steps, giving legality. Every core predecessor of $i$ sends to $j$. If another attachment $u$ sends to $i$, the forward distance from $j$ to the start of $u$ cannot be in $[1,L_i-1+(q-3)d+r_u]$ since this gives a return through the core. Thus the forward distance from the start of $u$ to $j$ is at most $d+L_u-L_i\le L_u-1$, proving containment. Finally $n-L_i-(q-1)r_i=(q-2)(L_i-d-1)\ge0$. This proves the full split claim at every width with arbitrary interactions outside the core.

### Exact diagnosis of the original rule

The lab rebuilds the 277-graph catalog of strong single edits and substitutions at three. To implement the pure covering packing pivots at $i$, take $J_i=\{j\in O_i:O_j\subseteq O_i\}$. The slack-zero face without stationarity is impossible exactly when $J_i\ne\varnothing$ and these rows have empty intersection. Indeed $1\le t_j+qt(O_j)\le qt(O_i)-(q-1)t_j\le1$ forces $t_i=t_j=0$ and all mass in $O_i$ on common successors. Conversely put $1/q$ at a common successor, or one at $i$ if the family is empty, and one outside $\{i\}\cup O_i$, zero elsewhere.

Of 112 strict survivors after those price deletions, the initial stationary flexibility counts for two through five pairs were $16,4,3,3$, with prime counts $15,4,0,0$. The zero-face queries use the original cone before imposing the batch. The dissection is as follows.

* In 23 cases both zero faces of one label are impossible. The whole complementary problem dies there regardless of the other flexible pairs.
* On masks $(66,68,72,65,79,31,128,32)$ the single forced $y_4=0$ suffices, and on $(64,65,11,19,35,7,128,60)$ it is $y_1=0$. Each retains $Y=1$ after the batch. None of the initially flexible prices can then vanish.
* The prime with the following masks has three flexible pairs. It is the Turn 30 seed with arc $10\to11$ removed.
~~~
491570 491572 491576 491569 1015904 1016000 1032576 1032960 1048079 1047583
1032255 1036351 1040447 1033278 163855 327680 917504 262144 524288 16384
~~~
  Every individual forced pivot retains a strict ray. Both $y_0=0$ and $y_1=0$ follow from the original face tests, and together they empty the cone.

A targeted search coupled two through seven heavy suppliers on cores of widths one through four at three. Among 4,422 distinct strong labeled graphs, 369 had strict bare columns, split as $295,35,17,22$. All outside slack-zero faces in these strict cases were already impossible by exact stationary certificates. Hence (8) terminates the **original** round in every case. The lab checks feasible rays by rational substitution and exclusions by exact linear combinations. **OPEN.** No genuine second round or stalled legal graph was found. The general P-matrix statement concerns the stronger linear rule.


## 5. PROVED · One game for both signed prices

A paired Rayleigh law here means a matrix $0\le D\le A$, probabilities $p,p'$, $0<c<1$, and $b_1,b_2>0$ satisfying
\[
 b_1b_2=1+qhc,\quad u=p+b_1p',\quad v=p'+b_2p,\qquad
 Du+cp=\mathbf1,\qquad D^Tv+cp'=\mathbf1 .
\]
With $y=cp$, $s=Au+y-\mathbf1$, $s'=A^Tv+cp'-\mathbf1$, one has $u\ge y$, both slacks nonnegative, and $b_1v=u+qh y$. Expanding gives
\[
 Fu+s-qh A^Ty=-(1-c)u-b_1s'\le0.
\]
Thus a paired law gives an obstruction to signed prices in both orientations. In one orientation the requested certificate is
\[
 \sum a_i=1,\quad \pi\ge0,\quad a+\pi\ge0,\quad
 D_0=F\pi-A^Ta\ge0,\qquad a+qh A\pi-D_0\le\mathbf1.               \tag{9}
\]
Indeed for $u\ge y\ge0,\ s=Au+y-\mathbf1\ge0,\ Fu+s\le qh A^Ty$,
\[
 1\le(a+qh A\pi-D_0)^Ty-D_0^T(u-y)-(a+\pi)^Ts\le\sum y_i .
\]
The paired value is $c<1$.

### Theorem 7 · Exact alternative for simultaneous failure

Put $k=q-1$ and
\[
 M=\begin{pmatrix}I+A-J&kA\\ kA^T&I+A^T-J\end{pmatrix}.
\]
Both orientations fail (9) exactly when
\[
 t,p\ge0,\qquad M\binom t p>0\quad\text{entrywise}.                \tag{10}
\]
The letters $t,p$ here denote fresh variables. Separation of the column cone from the open positive orthant gives the alternative $x,z\ge0$ nonzero together and $M^T(x,z)^T\le0$ in stacked notation. Write $X=\sum x_i,\ Z=\sum z_i$. In one orientation $kX>Z$, interchanging the two blocks upon reversal if necessary. Then
\[
 a=(kx-z)/(kX-Z),\qquad \pi=z/(kX-Z)
\]
satisfy (9), since the two block inequalities give exactly the cap and $D_0\ge0$. Conversely take $x=a+\pi,\ z=k\pi$. The strict system also constructs the two individual obstructions. Write $T=\sum t_i$, choose $0<\epsilon\le\min M(t,p)^T$ in stacked notation, and use threshold $b=T+\epsilon$, $u=t+kp$, $y=t$. Then $s=Au+y-b\mathbf1\ge0$ and
\[
 qh A^Ty-Fu-s=k[(I+A^T-J)p+kA^Tt]+\epsilon\mathbf1>0 .
\]
Divide by $b$, and interchange $t,p$ for the reverse orientation. This proves both directions without estimating an LP tolerance.

### Theorem 8 · Irregular classes and composition

**Clean arcs.** In (10) both totals are positive. Adding $t(F_i)<kp(O_i)-t(I_i)$ to $kp(F_i)<k^2t(I_i)-kp(O_i)$ gives
\[
 (t+kp)(F_i)<qh\,t(I_i).
\]
On any clean arc $i\to j$, meaning $O_i\cap O_j=\varnothing$, girth gives $O_j\subseteq F_i$. The first block at $j$ forces
\[
 T<t_j+qh\,t(I_i).                                               \tag{11}
\]
If a distribution $\lambda$ on tails has a stochastic clean successor law $\beta$ with $qh A\lambda+\beta\le\mathbf1$, summation contradicts (11). Thus (9) holds in at least one orientation. In particular for outdegree $d$ at three, $n>3d$ and $|S|\le(n-3d)|N_{\rm clean}(S)|$ for every tail set suffice. Match tails into $n-3d$ copies of each head by Hall's theorem and use the uniform tail law. This needs no indegree regularity.

At three suppose the underlying graph is $K_4$-free and every vertex has an outgoing arc in no underlying triangle. Select one, with head $\sigma i$. Multiplication of (11) by $t_i$ gives
\[
 T^2<3\sum_{i\to j}t_it_j+\sum_i t_i t_{\sigma i}.
\]
The right side is at most $T^2$. Transfer the combined mass of any two nonadjacent positive labels to the better endpoint, since the expression is affine along that transfer. Repeat to a clique. A two-clique uses $4ab\le(a+b)^2$. On a triangle no selected edge contributes, and $3(ab+bc+ca)\le(a+b+c)^2$. This proves (9) in at least one orientation, allowing irregular degrees and arbitrary common neighborhoods elsewhere.

In fact both clean-arc results supply **unsigned** prices in the stated orientation. Given the stochastic law above take $a=\beta,\ \pi=\lambda$. The containment $O_j\subseteq F_i$ on each chosen arc gives $F\lambda\ge A^T\beta$ and the cap follows. In the clique argument, for every probability $t$ the weighted average of $3t(I_i)+t_{\sigma i}$ with weights $t_i$ is at most one. In particular the minimum is at most one. Finite minimax therefore gives a tail probability $\lambda$ with $3A\lambda+\beta\le\mathbf1$ for its selected head law.

**A sparse support with no clean-arc requirement.** For any probability $w$ and scalar $1/k\le c_0\le k$, it suffices that
\[
 Fw\ge(kc_0-1)Aw,\qquad Fw\ge(k/c_0-1)A^Tw.                     \tag{12}
\]
Take $x=w,\ z=c_0 w$ in the alternative. At three this gives an additional result for the entire class of Theorem 3 with a cyclic neighborhood. Use $w$ uniform on any of its indicated cycles and $c_0=1/2$. At the apex $A^Tw$ vanishes and elsewhere $Fw\ge7/10\ge3(A^Tw)_j$. This proves even unsigned feasibility there, with $a=w,\pi=w/3$. More generally the presence of just one such cycle and apex suffices for this signed-price conclusion, with no conditions on the predecessors of the apex. For $c_0=1$ the test permits an arbitrary external graph whenever each outside vertex has at most a third of the support mass in either direction at three and the same test holds internally.

**An all-cutoff shortest-cycle criterion.** Let $C$ be a globally shortest directed cycle, of length $g\ge2q-1$. Suppose each outside vertex linked in only one direction to $C$ has at most $g/(q-1)$ neighbors there. Then uniform mass on $C$ satisfies (12) with $c_0=1$ and gives unsigned prices in both orientations. The cycle is induced and its own vertices need only $g\ge q+1$. For a mixed vertex, let $S$ be its successors and $R$ its predecessors on $C$. The forward distance along $C$ from each $s\in S$ to each $r\in R$ is at least $g-2$. Hence $R\subseteq\{s-1,s-2\}$ for every such $s$, and symmetrically for $S$. Two distinct $s$ have at most one common admissible $r$, so $|R|+|S|\le3$. Now $(q-1)\max(|R|,|S|)+\min(|R|,|S|)\le2q-1\le g$, as required.

**Substitution in the game.** All cutoffs allow arbitrary DAGs in place of individual labels of a feasible graph. Place the entire outer $x_i$ at a sink and $z_i$ at a source of the inner DAG. The inner terms $A_i^Tx$ and $A_i z$ vanish, and each diagonal term is bounded by the original block mass. More generally it is enough to have an inner homogeneous solution of $M_i^T(x^{(i)},z^{(i)})^T\le0$ of totals $x_i,z_i$. The two inequalities pay exactly the two diagonal terms of the outer system. These rules iterate and arbitrary arc deletions preserve feasibility since the coefficients increase with adjacency. No assertion about arc deletions for radius shipments is used here.

**Exact attack.** The lab maximizes the common lower margin of (10) on the joint simplex. Both proposed strategies guide edge insertions, short-return repairs, saturations and rare downhill moves. It also uses the hard controls, layered edits, asymmetric substitutions, and greedy insertions constrained by independence or sinks in the adjacent common-successor sets. Each accepted graph has a directly verified integer scaling of (9). The obstruction branch would check both normalized witnesses before reporting a failure. Deduplication identifies reversal at fixed cutoff and labeling.

| $q$ | controls | layers | constrained | saturation search | strong primes | irregular $K_4$-free primes | primes with intersection sinks both ways |
|---|---:|---:|---:|---:|---:|---:|---:|
| 3 | 9 | 26 | 72 | 329 | 68 | 34 | 53 |
| 4 | 3 | 30 | 72 | 275 | 71 | 33 | 59 |
| 5 | 1 | 34 | 72 | 215 | 50 | 32 | 46 |

All 1,138 graph/cutoff pairs passed in at least one orientation. **OPEN.** The proofs above do not establish the signed test on every irregular $K_4$-free graph or every outregular graph with sinks in adjacent intersections. A general obstruction (10) has not been found.


## 6. PROVED · A two-sided interval of covering constraints

Choose the least order $n$ of any failure of $Q$ at this $q$, then minimize $Q$ across all legal graphs of that order and their covers. Write
\[
 \begin{gathered}
 Bz=\mathbf1+s,\quad S=\{j:s_j>0\},\quad H=\bar S,\quad
 Lz=B^T\mu,\quad \mu\ge0,\quad \mu_S=0,\\
 m=Q(z)=\sum\mu_j=1-\delta<1,\quad Z=\sum z_j,\quad D=Z-1,\quad
 U=B^{-1},\quad p=U\mathbf1,\quad\lambda=U^T\mathbf1,\quad P=\sum p_j,\\
 T_B=U^TLU=(q\lambda\lambda^T-U-U^T)/h,\qquad
 m_0=Q(p)=(qP^2-2P)/h .
 \end{gathered}
\]
Sublevels in the orthant are bounded. A zero coordinate permits deletion, so $z>0$, and restriction to a terminal strong component shows the graph is strong. Invertibility follows from $B\equiv I\bmod q$. First variations in $s$ give the multiplier equations and free positive semidefinite curvature, and pairing with $z$ gives $m$. In fact every principal block of $T_B$ is nonsingular, since $U,L,T_B$ reduce to the identity modulo $q/\gcd(q,h)>1$ after reducing fractions. The free curvature is therefore positive definite. Solving $\mu=T_B(\mathbf1+s)$ on the free block gives $s_S\equiv-\mathbf1$ and $\mu_H\equiv\mathbf1$ in that modulus, so $\mu_H>0$. This also justifies the covering part of (5), with the coordinate caps from $Q<1$.

Assume $S=\{i\}$ and write $s=te_i,\ X=z_i,\ e=Ue_i,\ C=(T_B)_{ii}>0$. Thus
\[
 t=-(T_B\mathbf1)_i/C>0,\quad z=p+te,\quad m=m_0-Ct^2,\qquad
 Q(z+re)=m+Cr^2 .                                                \tag{13}
\]
If $m_0<1$, the segment to $p$ stays below one and a first zero would contradict proper validity. Hence $p>0$, $P<1$, a pure weighted CH failure on this graph. We now assume **the packing branch** $m_0\ge1$.

The two sets of probability packings $Bw\le\mathbf1$ and $B^T\eta\le\mathbf1$ are nonempty. Otherwise strict separation of the column hull of $B-J$ or its transpose from the nonpositive orthant gives a nonnegative strict witness $(B-J)x>0$ in one orientation. Every such witness is positive by rescaling to a cover of mass below one and deleting zeros. Following a kernel direction to a first zero shows invertibility of $B-J$. Adding multiples of any inverse column rules out negative entries of the inverse by the same argument. Applying that inverse to $\mathbf1$ and dividing by one plus the resulting mass gives a positive equalizer of total less than one. The equalizer totals coincide in the two orientations, contradicting $m_0\ge1$.

### Theorem 9 · Packing endpoints and splitting savings

Put $R=\sqrt{\delta/C}\le t$, $a=z+h\mu$, $\gamma=qZ-1$. For $|r|<R$ no coordinate of $z+re$ can vanish, since all row scores are at least one and the cost is below one. Thus both endpoints are nonnegative covers and
\[
 Cz_j^2\ge\delta e_j^2\qquad\text{for every }j.                  \tag{14}
\]
Here $e_j$ in scalar expressions denotes entry $j$ of the inverse column $e$. The identities
\[
 B^Ta=\gamma\mathbf1-te_i,\qquad 2Xt=(qZ+h)D+h\delta
\]
follow from $hL=qJ-B-B^T$. For any probability packings $w,\eta$ put $g=\mathbf1-Bw$, $g'=\mathbf1-B^T\eta$. Pairing with $a,z$ gives
\[
 tw_i=(q-1)D+h\delta+a^Tg,\qquad t\eta_i=D-z^Tg'.
\]
Hence $D>0$. Equality at zero would force $g'=0,\ \eta_i=0$, contrary to $\lambda_i\equiv1\bmod q$. Subtraction using $2Xt$ gives
\[
 \min w_i>(q-1)\max\eta_i,\qquad
 \min w_i>X/Z>\frac{qZ+h}{2Z}\max\eta_i .                        \tag{15}
\]
Indeed $2Ztw_i-2Xt=h[D^2+(2Z-1)\delta]+2Za^Tg$ and $2Xt-(qZ+h)t\eta_i=h\delta+(qZ+h)z^Tg'$.

Apply both endpoints of (14) to the residuals $g,g'$. This gives the sharper simultaneous tests
\[
 \begin{aligned}
 tw_i-(q-1)D-h\delta&\ge h\mu^T g+R|e^Tg|,\\
 D-t\eta_i&\ge R|\lambda_i-\eta_i|,\\
 Z-\mathbf1^T\xi-t\xi_i&\ge R|\lambda_i-\xi_i|
             &&(\xi\ge0,\ B^T\xi\le\mathbf1).
 \end{aligned}                                                    \tag{16}
\]
The last line drops probability normalization and follows by pairing $\mathbf1-B^T\xi$ directly. In particular the unrestricted reverse packing optimum is at most $Z-R|\lambda_i|$, by the smaller-mass endpoint. Therefore $CD^2\ge\delta\lambda_i^2$. The endpoint estimates are exact minima of the indicated linear residuals on $[-R,R]$.

Let $V_H=B_H^{-1},\ p_H^*=V_H\mathbf1,\ \lambda_H^*=V_H^T\mathbf1,\ P_H=\sum p_H^*$. The point $z-(X/U_{ii})e$ is the extended deletion equalizer. $U_{ii}\ne0$ by congruence. At each of the equalizers with masses $P_0=P,P_H$ respectively, the line parameter is $r_0=-t,-X/U_{ii}$ and
\[
 \begin{split}
 Cr_0^2&=\delta+(P_0-1)(qP_0+h)/h,\\
 r_0^2(CD^2-\delta\lambda_i^2)
 &=(P_0-1)\left[(qP_0+h)D^2/h-\delta(P_0+1-2Z)\right]\ge0.       \tag{17}
 \end{split}
\]
Use $P_0=Z+r_0\lambda_i$ and the equalizer cost to obtain both identities. Thus $(P_0-1)(qP_0+h)\ge0$ for both equalizers by (14) and $R\le t$. If $P_0>2Z-1$ the second line bounds $\delta$ above. Either equalizer of mass one forces the unrestricted reverse packing optimum to equal one. Also $P U_{ii}P_H<0$. Indeed $Pe-\lambda_i p$ is a nonzero centered vector in $\operatorname{span}(z,e)$, where $L$ is positive definite by orthogonality and (13). Its $B$ quadratic is strictly negative and equals $P(PU_{ii}-\lambda_i p_i)=P U_{ii}P_H$.

**Splitting on a deletion.** Let $y=z+re\ge0,\ t+r\ge0$, with at least $k$ zero coordinates and $y_i>0$. Deleting zeros gives $Cr^2\ge\delta$. Replace $i$ by a transitive tournament of $k+1$ labels with identical exterior incidences. Put $v/k$ on each of the first $k$ and $y_i-v$ on the last, where $0\le v\le\min(y_i,t+r)$. Other scores are unchanged. The last score loses $v$, and earlier ones are at least the last score since they see its entire mass. This gives a legal cover on at most $n$ labels. All external gap costs are unchanged and internal gaps vanish. Consequently
\[
 Cr^2\ge 2y_i v-(1+1/k)v^2.                                     \tag{18}
\]
Use global minimality at order $n$ and proper validity below it. The strongest such bound uses $v=\min(ky_i/(k+1),t+r)$. The same savings apply to any corrected deletion with a remaining slack by using its own mass, slack and excess cost above $m$.

For completeness the **signed Schur test** used below is, for all $w_H\ge0,\ w_i$ arbitrary and $x=\mu^Tw$,
\[
 w^TT_Bw+\max\{x^2/\delta,\ 2(-w_i)_+x/t\}\ge0.                  \tag{19}
\]
If the input hits zero first on $z+\theta Uw$, divide the cost comparison with one by $\theta^2$ and use $2x/\theta-\delta/\theta^2\le x^2/\delta$. If the slack hits first, compare to $m$ there. With neither boundary, $Uw\ge0$ suffices. Minimizing (19) over $w_i$ is precisely the piecewise test of Turn 27 (16). Its failure hypothesis requires $\delta>0$.

### Exact controls · BARRIER

For each $q=3,4,5$ take the $(q+1)$-cycle, substitute a directed pair at zero and an independent pair at the last vertex, and use the first label as slack. The last row below uses the prime masks $(6,12,24,48,224,129,163,3)$ at three with slack 6. All four have $m_0\ge1$, $t,C>0$, $\mu_H>0$, the minor sign and the first two strict comparisons in (15) involving $\min w_i$.

| $q$, order | $\min w_i$ | $X/Z$ | required upper bound $2X/(qZ+h)$ | actual $\max\eta_i$ | $m$ |
|---|---:|---:|---:|---:|---:|
| 3, 6 | $19/82$ | $1317/59651$ | $1317/118241$ | $5/94$ | $64775/57529$ |
| 4, 7 | $235/1227$ | $63142/4462507$ | $126284/26575245$ | $41/1383$ | $9252174/8725217$ |
| 5, 8 | $1693/10418$ | $17898130/2029042997$ | $8949065/4035033347$ | $217/11458$ | $6217888411/5994918403$ |
| 3, 8 | $11/46$ | $-903/5596$ | $-903/11450$ | $0$ | $5725/6112$ |

Every row independently violates the strict reverse bound. The first three have $z>0,\ Z>1$ but $m>1$, so (14) is automatic and the positive-deficit Schur test does not apply. The prime has $Z=1399/1528<1$, negative $X$ and $z_0$, and fails (14) exactly at label 0 by $-4601/64009$. It passes (19) for every direction. Indeed
\[
 18963\left(T_B-T_B[:,i]T_B[i,:]/C+\mu\mu^T/\delta\right)
\]
dominates entrywise the zero extension on labels $1,3,7$ of the positive definite block
\[
 \begin{pmatrix}1315&-134&-1205\\-134&7237&0\\-1205&0&5095\end{pmatrix}.
\]
The slack row vanishes. Complete the free square, then use nonnegativity of $w_H$. The lab checks the minors, all entries, primal and dual packing equality, and (17). For the LP checks the minimum of $l^Tw$ on a probability packing equals $\max_{p'\ge0}[\min_j(B^Tp'+l)_j-\sum p'_j]$, by minimizing the Lagrangian over the simplex. Use $l=e_i$ forward and $l=-e_i$ with $B^T$ in reverse.


## 7. PROVED · Which tight deletions can survive?

A right tight law on a graph $Y$ is a positive probability $\nu$ satisfying $B_Y\nu=\mathbf1$. Write $\lambda_Y=B_Y^{-T}\mathbf1$. It is balanced if $\lambda_Y=\nu$. For disjoint sets $O,I$ say they are separated if there is no path from $O$ to $I$ of length $1,\ldots,h$. For a balanced law consider
\[
 \nu(O)+(q-1)\min(\nu(I),1/q)\le1 .                               \tag{20}
\]
The reverse property means applying this with $I,O$ interchanged on the reversed graph. Empty sides cause no difficulty.

### Theorem 10 · A tight deletion must be prime and saturated

In the singleton packing branch of §6 suppose $P_H=1$. Then $H$ has positive right and left tight probabilities. With $O=O_i\cap H$ and $I=I_i\cap H$ they satisfy
\[
 p_H^*(O)>1/q,\quad \lambda_H^*(I)<1/q,\quad
 p_H^*(O)+(q-1)\lambda_H^*(I)>1 .                                \tag{21}
\]
The deletion is saturated, meaning no further directed arc is legal, and prime. The implication does not assume that its two tight laws agree.

**Proof of the separation.** The deletion equalizer lies at $|r_0|=R$ by (17), so it is nonnegative by (14). Its entries in $H$ are nonzero by reduction modulo $q$. Along the tight rows, with variable $X=z_i$, put
\[
 \alpha=1-q\lambda_H^*(I),\quad b=q p_H^*(O)-1,\quad \beta=1/U_{ii}.
\]
Solving gives $z_H=p_H^*-qX V_H\mathbf1_I,\ Z=1+\alpha X,\ t=b+\beta X$. Thus $\alpha>0$. On this line
\[
 hQ=h+2[(q-1)\alpha-b]X+(q\alpha^2-2\beta)X^2 .
\]
Its curvature coefficient is $hC/U_{ii}^2>0$ and $X>0$ is stationary. Hence $b>(q-1)\alpha>0$, giving (21). Each reverse probability packing paired with the extended deletion equalizer gives $1+b\eta_i\le1$, so $\eta_i=0$ and all remaining reverse scores are tight by positivity. Thus $\eta_H=\lambda_H^*>0$, using congruence once more. The pair is separated by girth. Any legal arc addition inside $H$ would keep the positive right law a cover and strictly reduce $Q$ below one via $hQ=qZ^2-2z^TBz$, impossible at smaller order.

**A duplication lemma at smaller orders.** Every right tight law on $Y$ of order at most $n-2$ is balanced. More generally add a vertex with $I\to *\to O$ for separated sets in $Y$. Put
\[
 z_*=\epsilon,\qquad z_Y=\nu-q\epsilon B_Y^{-1}\mathbf1_I .
\]
All old rows stay tight, the new slack is $q\nu(O)-1+O(\epsilon)$, and total mass is $1+\epsilon(1-q\lambda_Y(I))$. For $q\nu(O)>1$ this is a positive cover for small $\epsilon>0$. Smaller-order validity forces the right derivative of $hQ$ to be nonnegative, namely
\[
 2[(q-1)(1-q\lambda_Y(I))-(q\nu(O)-1)]\ge0.                    \tag{22}
\]
Duplicate label $j$ immediately before it in transitive order. Here $O=O_j\cup\{j\}$ and $I=I_j$, so girth is preserved, the initial new slack is $(q-1)\nu_j>0$, and (22) is $2(q-1)(\lambda_{Y,j}-\nu_j)\ge0$. Both laws have total one, forcing equality entrywise. Now (22) proves (20) when $\nu(O)>1/q$, while the other case is automatic. Reversing gives the reverse property. The spare vertex is essential to this argument.

**Composition lemma.** Both versions of (20) pass through complete substitution of balanced factors satisfying both versions. Indeed the balanced law multiplies outer mass by conditional inner mass, as follows by substitution in both equations. Consider a single substituted module of mass $b_0>0$. For a putative violation contract the module. If at most one side touches it, assign the contracted label to that side and retain the violation. Otherwise put
\[
 u=\nu(O\cap M)/b_0,\quad v=\nu(I\cap M)/b_0,\quad
 x=(1/q-\nu(O\setminus M))/b_0,\quad
 y=(1/q-\nu(I\setminus M))/b_0 .
\]
The following details cover the cap in (20), including the case where both original sides are heavy. We have $x<u$ and
\[
 u+(q-1)\min(v,y)>x+(q-1)y.                                    \tag{23}
\]
Assign the contracted label to either touched side. Separation persists since any path can be lifted, choosing the corresponding touched endpoint. If $y\le0$, assigning it to $O$ already violates (20), since $1>x$. Thus $y>0$. That assignment gives $x+(q-1)y\ge1$. If $x<0$, assigning it to $I$ forces $y>1$ and $x+(q-1)y\ge q-1$, impossible in (23) since $u+v\le1$. Now $0\le x<u\le1$. The assignment to $I$ and the reverse bound give $(q-1)x+y\ge1$ when $y<1$, and this is automatic otherwise.

If $u>1/q$, the inner bound gives $v<1/q$ and $u+(q-1)v\le1$, contradicting (23). If $u\le1/q$, (23) needs $v>1/q$ and the reverse inner bound yields $(q-1)u+v\le1$. But (23) gives $u-x>(q-1)(y-v)$ when $y>v$, and $u>x$ suffices when $y\le v$. Either way $(q-1)u+v>(q-1)x+y\ge1$, impossible. Interchange the orientations for the other assertion.

**Module elimination.** Suppose $H$ has a proper nonsingleton module $M$ of right mass $b_0$. Its internal right scores on the unnormalized restriction are constant, say $c$. If $c>b_0$, division by $c$ gives a smaller cover of mass below one. If $c<b_0$, contracting to a label of mass $b_0$ preserves all other scores and makes that row strictly slack, producing a smaller cover of mass one and cost below one. Thus $c=b_0$. The normalized inner law and quotient law are right tight on at most $n-2$ labels. The duplication lemma makes both balanced and gives both cut properties. Composition makes $H$ balanced with (20), contradicting (21). This proves Theorem 10. $\square$

### Theorem 11 · Every tight vertex-transitive deletion

Every legal tight vertex-transitive graph, and every heterogeneous complete substitution tree of such graphs, has a balanced probability satisfying both versions of (20). Therefore a first singleton covering failure with such a deletion reduces to the pure $m_0<1$ branch. More generally internal nodes can be any in/out regular graphs of degree $d>0$, order $qd+1$ and closed-neighborhood boundary minimum $\kappa_G=d$.

**Proof.** Write $\mathcal N S=S\cup O(S)$, and minimize $|\mathcal N S|-|S|$ over nonempty sets with proper closed neighborhood to define $\kappa_G$. The two orientations have the same minimum by taking the exterior of a minimizing set. In a regular node with this minimum $d$ the uniform law is balanced. For nonempty separated $O,I$, each of the first $h$ expansions of $O$ misses $I$ and adds at least $d$ vertices. Thus $a=|O|,\ c=|I|$ obey $a+c\le2d+1$. If $a\le d$ the cap proves (20). Otherwise $c\le d$ and $a+(q-1)c\le 2d+1+hd=qd+1$. Apply the same argument in reverse and use the composition lemma.

For clarity we include the transitive factorization from Turn 28, §5. Prove simultaneously the order bound $N\ge qd+1$ for every legal vertex-transitive graph of degree $d$ and the factorization at equality. Degree zero is immediate. Choose a smallest boundary-minimizing set $U_0$ over both orientations, working in its orientation, of size $a$ with minimum $\kappa$. Its exterior is a reverse minimizer of size at least $a$, so $N\ge2a+\kappa$. Intersecting automorphic images coincide. Indeed the boundary is submodular by the union formula for closed neighborhoods. For two intersecting images the intersection has boundary at least $\kappa$. If the union expanded to everything, its boundary would be at least $N-2a+1>\kappa$. Otherwise the intersection must attain the minimum and have size at least $a$. This proves the assertion. Translates thus partition into blocks with transitive stabilizers. Counting memberships in their exterior fronts gives $\kappa/a$ per vertex by transitivity, so $a\mid\kappa$ as well as $a\mid N$.

The first $q-1$ expansions from a vertex miss its $d$ predecessors by girth, so $1+(q-1)\kappa+d\le N$. For $\kappa=d$ this proves the order bound. If $\kappa<d$, the internal degree $d_0$ is at least $d-\kappa$ and induction gives $qd_0\le a-1$. Therefore $q\kappa\ge qd-a+1$. If $N\le qd$, divisibility by $a$ forces $q\kappa\ge N$, contradicting the expansion estimate. This proves the order bound.

At $N=qd+1$ with $\kappa<d$ we have $N-a\le q\kappa<N$, hence $q\kappa=N-a$, $qd_0=a-1$, $d_0=d-\kappa$. Every vertex of a block reaches its entire exterior front by arcs. Put a quotient arc when the front meets a different block. Any quotient cycle lifts by selecting in each block a vertex hit from the preceding block, so the quotient is legal. It is vertex-transitive and of degree at least $\kappa/a=(N/a-1)/q$. The proved order bound forces equality, hence each front is a union of full blocks. Both factors are smaller tight vertex-transitive graphs. Recurse, reversing back when necessary. This proves the inclusion and the claimed covering consequence. $\square$

### Exact search and remaining barrier

The search uses tight intervals, one cyclic insertion, saturated Hamiltonian cycles, and repairs after adding a forbidden edge. At orders up to 16 it first checks a necessary congruence using the inverse series through degree seven modulo $q^8$. Survivors are inverted exactly, tested for a positive balanced law and recursively decomposed by module closure. At every prime internal node the lab verifies regular tightness and the full boundary minimum. For every nonempty outgoing side it checks (20) against the whole allowable incoming complement of the radius-$h$ ball, when nonempty.

| $q$ | distinct strong saturated labeled inputs | balanced | factored | separated cuts with maximal incoming side |
|---|---:|---:|---:|---:|
| 3 | 284 | 8 | 8 | 23,256 |
| 4 | 95 | 4 | 4 | 1,360 |
| 5 | 81 | 4 | 4 | 2,246 |

All these cuts passed. **BARRIER.** The sample supplied no balanced example outside the tree class. The duplication derivative cannot be applied to an arbitrary deletion of order $n-1$ by invoking smaller-order validity. A prime saturated tight deletion with no decomposition, or a deletion equalizer of mass different from one satisfying (14)–(19), remains a genuine open branch.

## 8. Replay

Run from this directory with the pre-existing offline environment.

~~~sh
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn31_trackA_lab.py
~~~

The lab imports the earlier graph constructors and exact certificate helpers read-only. It creates no data files. Numerical routines propose supports, strategies and search directions. The finite conclusions use verified integer identities, rational primal and dual signs, exact flows, or coefficientwise polynomial bounds. The structural theorems have separate proofs above.
