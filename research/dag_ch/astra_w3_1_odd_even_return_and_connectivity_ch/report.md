# Odd returns, four-cycle opposites and small vertex cuts

Use finite nonempty oriented graphs with tail rows, out-neighborhoods $O(x)$ and in-neighborhoods $I(x)$. A $q$-free graph has no directed cycle of length at most $q$, hence no positive closed walk of those lengths. Write $d=\delta^+$, $n=|V(D)|$, $W=\sum w_x$ and $t_q(w)=\min_x(w_x+q w(O(x)))$. Weights are nonnegative. Unless specified otherwise $q\ge3$.

## Results

* **Weighted odd cycles.** If a $q$-free graph has no odd cycle of length at most $2q-1$, then $t_q(w)\le W$ for every $w$. This closes the two-unit gap in the supplied [stationary return report](../astra_w2_2_even_return_stationary_allq_ch/report.md), called W2 below. Section 1 gives a quantitative extension with odd returns and classifies equality at positive weights.
* **Four-cycle opposites.** For $q=3$ and outdegree $d$ it suffices that on each pair of opposite vertices of a directed four-cycle,
  $$
  |O(x)\cap I(z)|+|O(z)\cap I(x)|+|O(x)\cap O(z)|\le d+1 .
  $$
  This includes every tight interval circulant and allows dense pentagons. Section 2 gives the cancellation of the pentagon terms, a weighted version and an obstruction to a universal numerical improvement from the two aggregate identities.
* **Connectivity.** At vertex connectivity at least $d-1$, §3 gives $n\ge qd$ and forces a minimal forward fragment of size in $[d+1,(q-3)d]$ at equality. Thus $n\ge qd+1$ for $q=3,4$. At $q=3$ and connectivity at least $d-2$ the same conclusion holds if vertices of indegree greater than $d$ form an independent set. Outdegrees may vary.

I do not prove unrestricted CH, improve its universal triangle density constant, or settle the entire $d-1$ or $d-2$ connectivity question. These are mathematical arguments, with finite checks in [the verifier](verify_astra_w3_1.py). Starting material includes W2, the [synthesis, §§1–3 and 10](../astra_u6_sovereign_datg_field_and_full_ch_synthesis/report.md) including its attribution of the bipartite recurrence to Bo Ning, and [the connectivity module, Part 1](../../../LeanCH/DATG/StrongConnThresholdAndFourRegAllQ.lean). The arguments below include the facts needed from these sources. No literature-wide priority claim is intended.

## 1. Weighted CH with odd cycles excluded through $2q-1$

### 1.1 Reduction to equal scores

Given any weighted violation, take an induced subgraph of least order supporting one. Maximize the minimum score on its probability simplex, calling the optimum $t>1$. Choose an extreme optimum of the linear program with constraints $w\ge0$, $\sum w=1$, $w_x+q w(O(x))\ge t$ with $t$ a variable. Such a point exists since the optimal face is nonempty and compact. Every weight is positive, since deleting zeros preserves all remaining scores. All scores are tight. Otherwise the normalization and the tight constraints have a nonzero common direction in $n+1$ variables, allowing a small move both ways. Every vertex has a predecessor since deleting a source preserves other scores. There are no sinks.

Divide weights by $t$. We now have
$$
 w_x+q w(O(x))=1,\qquad 0<w_x\le1/q,\qquad W<1.                  \tag{1}
$$
The upper bound follows from a predecessor's score. For the next lemmas we require only the equalities and weight bounds, allowing any $W$. Work in this equal-score graph throughout.

Set $r_x=1-w_x$ and $P_{xy}=q w_y/r_x$ on arcs and zero otherwise. Take any stationary probability $\mu$ for $P$, for instance a limit point of Cesàro averages of successive laws, whose change under one step tends to zero. Put
$$
 \Phi(R)=\sum_{(x,z)\in R}\mu_x\mu_z,\quad p=\Phi(D),\quad
 \sigma=\sum_x\mu_x^2,\quad G=p-\sigma .
$$
Here $D$ denotes adjacency too and $D^i$ exact $i$-step reach. Put
$$
 b_{xz}=P_x(O(z)),\qquad K_{xz}=r_x/r_z,\qquad G_{xz}=\mu_x\mu_z b_{xz}.
$$
Thus $b_{zx}=K_{xz} b_{xz}$. Stationarity gives $\sum_{x,z}G_{xz}=p$, and $b_{xx}=1$, so $G=\sum_{x\ne z}G_{xz}\ge0$.

### 1.2 A quantitative inequality valid with returns

Let $k=\lfloor q/2\rfloor$, $m=\lceil q/2\rceil$ and put
$$
 U_j=\bigcup_{i=1}^j D^{2i-1},\quad V_j=D U_j,\quad
 H=V_k\cap U_m^\top,\quad Z=\{(x,z):x\ne z\}\setminus(V_k\cup U_m^\top).
$$
Composition is in walk order. Define
$$
 C=\begin{cases}7/32&q=3,\\1/[2(q-1)]&q\ge4,\end{cases}
 \qquad C_*=\frac{2}{(q-1)(1+\sqrt{1+1/q})^2}.
$$

**Theorem 1.** On every $q$-free instance with the equal scores and weight bounds of (1),
$$
 \boxed{1+\Phi(H)\ \ge\ \sigma+qp+C G\ \ge\ 1/W+(C-C_*)G .}     \tag{2}
$$
In particular a minimal weighted violation requires $\Phi(H)>(C-C_*)G$ for **every** stationary law. The difference is positive. Every pair in $H$ closes an odd walk through $2q-1$, necessarily a cycle since a nonsimple walk splits into two positive closed walks each longer than $q$. The weighted odd-cycle conclusion follows by heredity and §1.1. For $q=2$ the weighted conclusion holds without an extra hypothesis by averaging scores against $w/W$ and using $2\sum_{x\to y}w_x w_y\le W^2-\sum w_x^2$ when $W>0$.

**Return accounting.** Write $F_j=\Phi(U_j)$. For $j\le k$ define
$$
 h_j(x,z)=P_x\{u:(u,z)\in U_j\},\qquad a_j(x,z)=1-h_j(x,z).
$$
Call $(x,z)$ active at $j$ if in $V_j$, equivalently $h_j>0$. Then $a_j\ge b_{xz}$ since no successor of $z$ can reach $z$ in $U_j$ by $2j\le q$. Also $a_j$ decreases weakly with $j$. Stationarity gives
$$
 T_j=\Phi(V_j)-F_j=\sum_{V_j}\mu_x\mu_z a_j(x,z).
$$
For $1\le j<m$ put
$$
 I_j=\sum_{(x,z)\notin V_j}\mu_x\mu_z P_z(U_{j+1}(x)\setminus O(x)).
$$
A second calculation gives
$$
 S_j=F_{j+1}-F_j-p
 =\sum_{V_j}\mu_x\mu_z(a_j(x,z)-K_{xz} b_{xz})+I_j .            \tag{3}
$$
Indeed average $P_z(U_{j+1}(x))-h_j(x,z)-P_z(O(x))$. The first term equals one on active pairs by concatenation. The $S_j$ here can be negative because the rows have different denominators.

The final relations miss the diagonal, so inclusion-exclusion gives
$$
 1+\Phi(H)=\sigma+qp+E,\qquad
 E=T_k+2\sum_{j<k}S_j+{\bf1}_{m>k}S_k+\Phi(Z),                  \tag{4}
$$
omitting the $S_k$ term for even $q$. There are $q-2$ occurrences of $S_j$ with multiplicity. Keep $I_{m-1}$ once.

At each $(i,t)\in V_k$, abbreviate $b=b_{it}$, $K=K_{it}$, and set $A=a_{m-1}(i,t)$ if active at $m-1$, otherwise $A=a_k(i,t)$. After factoring out $\mu_i\mu_t$, the active terms together contribute at least
$$
                         A-(q-2)(K-1)_+ b .                    \tag{5}
$$
Indeed $T_k$ supplies $a_k$ and each active summand of (3) supplies at least $-(K-1)_+b$. If $A>a_k$, necessarily $q$ is even and the two copies of the last active summand each also supply $A-b\ge A-a_k$ beyond that lower bound.

On an arc $i\to t$ one may use the full $A$. Each relevant $a_j\ge b+P_{it}$ since $U_j$ has no loop at $t$, and $P_{it}=q w_t/r_i\ge(q-1)(K-1)$ when $K>1$. Thus each $a_j\ge Kb$ and if $A>a_k$ then $a_k+(A-Kb)\ge A$. For $q=3$, $K>1$ on such an arc, one can use $K A$ since
$2A-Kb\ge(2-K)A+K P_{it}\ge K A$.

**Allocation of the off-diagonal sum.** Select one ordering $(x,z)$ of each unordered distinct pair so that $z\not\to x$. If neither arc exists, prefer $w_x\ge w_z$, breaking ties arbitrarily. The amount to cover is $C(G_{xz}+G_{zx})$. For $q\ge4$ include an additional amount
$$
 \epsilon G_{zx},\qquad \epsilon=1/[2(q-1)^2],                  \tag{6}
$$
on selected nonadjacent pairs with $w_x>1/(q+1)$ and $w_x>w_z$. Set $\epsilon=0$ for $q=3$. Add the identical extra amount to the available contribution at $(z,x)$, whether active or not. These additions cancel in the total.

Apply the following rule in order.

1. If $(x,z)\in Z$, use its term in $\Phi(Z)$.
2. If $(x,z)\in V_k$, use the active contribution at $(x,z)$ directly.
3. Otherwise $(z,x)\in U_m$ and $z\not\to x$. Distribute the amount over predecessors $t\to x$, writing
   $$
   G_{zx}=\sum_{t\to x}\mu_z\mu_t P_{tx}P_z(O(x)).
   $$
   Use the contribution at $(z,t)$, either active at $m-1$ or in $I_{m-1}$.

Here are the checks on simultaneous uses. Write $s=q/(q-1)$ and $B=C(1+s)+\epsilon$. In the direct ordering the required amount is at most $B G_{xz}$, since when (6) is used $K_{xz}\le1$. In the indirect ordering it is at most $B G_{zx}$. Thus the first rule fits since $B\le1$.

At a fixed position $(i,t)$ the indirect amounts come from targets $y\in O(t)\cap(U_m(i)\setminus O(i))$. If inactive at $m-1$ the sum fits in $I_{m-1}$ since $P_i(O(y))\le1$. If active there, then $P_i(O(y))\le A$. Indeed a common successor of $i,y$ reaching $t$ in $U_{m-1}$ would close a walk of length at most $2m-1\le q$ via $t\to y$. Thus after removing $\mu_i\mu_t$ the indirect use costs at most $B A$, by $\sum_y P_{ty}\le1$, and direct use at most $B b$. The use of $m-1$ here matters for even $q$. At a pair in $V_k\setminus V_{m-1}$ the inactive amount is separate from $T_k$.

For $q\ge4$ we have $B=q/(q-1)^2$, $2B\le1$ and $B\le2/q$. Positions with $K\le1$ or an arc $i\to t$ therefore pay both amounts. A pair with $t\to i$ cannot be active at $m-1$ since $2m-1\le q$, and never has direct use. For the remaining case $K>1$ on a nonadjacent pair, there is no direct use by the ordering.

* If $w_t\le1/(q+1)$, then $K\le1+1/q$, so (5) is at least $(2/q)A$.
* If $w_t>1/(q+1)$, the extra (6) at $(i,t)$ adds $\epsilon b$ to (5). The result is at least $A/(q-1)+\epsilon A=(B-\epsilon)A$ since $K\le s$, $b\le A$ and $(q-2)/(q-1)\ge\epsilon$. This suffices here. Every indirect target $y\in O(t)$ satisfies $w_y\le r_t/q<1/(q+1)$, so its selected pair $(y,i)$ has no extra demand and costs at most $C(1+s)=B-\epsilon$ times its indirect term.

For $q=3$ let $C=7/32$. If $K\le1$, direct and indirect costs together are at most $C(2+5/2)A\le A$. If $K>1$ on an arc $i\to t$, the bound $C(1+K+5/2)A\le K A$ suffices. In the remaining active case $K>1$ there is no direct use. On $t\to y$ we have $w_y\le r_t/3$, so the indirect coefficient is at most $C(1+r_i/(1-r_t/3))$. This fits since
$$
 2-K\ge 2-1/r_t\ge C(1+1/(1-r_t/3)).
$$
The final difference vanishes at $r_t=2/3$ and has positive derivative on $[2/3,1]$. This proves $E\ge C G$.

### 1.3 The scalar estimate

Use the stationary arc probability $\pi_{xy}=\mu_xP_{xy}$ and $\rho_y=\mu_y/w_y$. Direct summation gives
$$
 \sigma+qp+cG
 =\mathbb E_\pi \rho_y\left(1-w_x+w_y+\frac c q(1-w_x-qw_y)\right).
$$
In particular $qG=\mathbb E_\pi\rho_y(1-w_x-qw_y)$. By Cauchy–Schwarz and $\mathbb E_\pi(1/\rho_y)\le W$ on the support, it suffices at $c=C_*$ to prove
$$
 \mathbb E_\pi\sqrt{1-w_x+w_y+(c/q)(1-w_x-qw_y)}\ \ge\ 1 .     \tag{7}
$$
Every circulation splits into cycles by following positive arcs to a repetition and subtracting the minimum flow around that cycle, eliminating at least one arc each time. On a cycle minimize the sum of these square roots on the polytope $v_i\ge0$, $v_i+qv_{i+1}\le1$ with cyclic indices. The original weights satisfy these inequalities. By concavity a minimum occurs at a vertex. At each vertex every positive $v_{i+1}$ has the preceding inequality tight. Indeed no inequality going into a zero can be tight since $v_i\le1/q$, and otherwise there would be fewer active constraints than variables. Thus either all entries equal $u=1/(q+1)$ by iteration, or the positive entries belong to $[l,h]=[(q-1)/q^2,1/q]$.

Put $\phi(0)=0$ and on $[l,h]$ take
$$
 \phi(v)=\tfrac12(v-u)+\tfrac3{10}(v-u)^2+\text{constant},
 \qquad \phi(h)=\sqrt{1+h}-1 .
$$
On each possible step $x,y$ the square root in (7) is at least $1+\phi(y)-\phi(x)$. For $0,0$ this is immediate and for $0,h$ it is equality. If both entries are positive, then $x+qy=1$. With $z=y-x\ge-1/q^2$,
$$
 \phi(y)-\phi(x)=z/2-\tfrac3{10}\tfrac{q-1}{q+1}z^2,\quad
 \sqrt{1+z}=1+z/2-\frac{z^2}{2(1+\sqrt{1+z})^2}.
$$
The last coefficient is at most $3/20$ since $z\ge-1/9$. For $x>0,y=0$, the function $\sqrt{(1+c/q)(1-x)}+\phi(x)$ is nonincreasing on $[l,h]$, because
$$
 \phi'(x)\le1/2+3/[5q(q+1)]\le1/2+l/4\le1/(2\sqrt{1-x}).
$$
At $h$ its value is one, precisely the identity
$\sqrt{1+1/q}+\sqrt{(1-1/q)(1+C_*/q)}=2$.
Summing around the cycle proves (7). Also $C>C_*$ immediately for $q\ge4$, and for $q=3$ by squaring the same two-root test at $7/32$ ($384^2\cdot3>665^2$). This finishes (2).

### 1.4 Equality and the lift

**Equality at positive weights.** Under the odd exclusion, $t_q(w)=W$ with $w>0$ on a graph of order at least two is possible only on a single $(q+1)$-cycle at constant weights, so only for odd $q$. The one-vertex graph gives equality separately.

To see this, normalize $W=1$ and induct on order in both orientations. A sink makes the inequality strict for order at least two. Every vertex has a predecessor, since deleting a source would violate the theorem on the remaining graph. Write $B_q=I+qD$ using the adjacency matrix. There is a probability $p'$ with $B_q^\top p'\le\mathbf1$. Indeed the convex hull of the rows of $B_q$ meets the down-set of $\mathbf1$, since otherwise a strictly separating functional must be nonnegative by unboundedness downwards and gives a weighted violation. Pairing with $w>0$ forces equality in every column. If $p'$ has proper support, restriction in the reverse graph gives equality at positive weights. By induction its support is a singleton or a uniform $(q+1)$-cycle. Either case makes $q p'(I(v))=1$ impossible at any vertex outside it. Thus $p'>0$, so $B_q w=\mathbf1$. There is no proper sink component by restriction and the theorem. Hence the graph is strongly connected and $\mu$ is positive. Now (2) forces $G=0$, so distinct rows share no successor. Every row is nonempty, whence the graph is a cycle. Summing scores gives order $q+1$ and iteration of the score equation gives uniformity. The converse is direct.

**Relation to the time shift.** In the lift with masses $qw_x,w_x$ and projected lengths $1+i-j$, the minimum outgoing mass is $t_q(w)$ for a sinkless graph. A primary row is its own secondary plus its successors' primaries, and a secondary row is the union of the primary rows of its successors. Closed lengths are preserved by telescoping. Applying W2 (9) to those masses directly would give $\sum_v b_v/(b_v+q t_q)\ge1$. This numerical test alone does not imply $t_q\le W$. At unit weights, $n=3d$, $q=3$, $t_q=3d+1$, the left side is $3d(1/(3d+2)+1/(9d+4))>1$ for $d\ge3$. These are formal inputs, not a counterexample graph. The proof above uses the original diagonal and the variation in row masses.

**Separation from arbitrary one-direction marks.** Let $a$ be the smallest even integer greater than $q$. Take directed cycles sharing just one vertex, one of each length in
$$
 \{a,a+2,\ldots,2a-2\}\ \cup\ \{2q+1,2q+3,\ldots,2q+a-1\}.
$$
Replace vertices by nonempty independent cells and arcs by full joins. Positive closed lengths are exactly positive sums of the listed lengths, by projecting and cutting at the shared vertex, and by lifting any such concatenation. By reduction modulo $a$ these lengths are all evens at least $a$ and all odds at least $2q+1$. Thus Theorem 1 applies, with arbitrarily many short even cycles and $(2q+1)$-cycles. Any $q+1$ integer marks with gaps at least two have span at least $2q$, itself a closed length. Hence the difference-avoidance test of W2 (6) fails for every choice of such marks, also on the lift.

### 1.5 Two extensions

**A larger weighted coefficient.** If in addition to the odd exclusion there is no $(q+1)$-cycle (automatic for even $q$), put
$$
 \delta=\frac{C-C_*}{q+1+C}>0 .
$$
Then even $t_{q+\delta}(w)\le W$, where the subscript is the real multiplier of outgoing weight. Indeed, if it fails, repeat §1.1 with $r=q+\delta$ in place of $q$, obtaining $W<1$ and $w_x\le 1/r$. Use $P_{xy}=r w_y/(1-w_x)$ on arcs. All estimates of §1.2 hold with the old $q,C$ since the bounds on weights, ratios and $P_{it}$ used there only improve. Thus $1\ge\sigma+qp+CG$. Section 1.3 uses no integrality of the scalar parameter and gives
$$
 1<1/W\le \sigma+rp+C_*G .
$$
Here $C_*(r)\le C_*(q)$ since the logarithmic derivative of $(r-1)(1+\sqrt{1+1/r})^2$ is positive. Any $q+2$ consecutive vertices of a stationary walk are distinct, so every $\mu_x\le1/(q+2)$ and $\sigma\le1/(q+2)$. Consequently $(r+C_*)p>1-(1-C_*)/(q+2)$ and $G/p>(1-\delta)/(q+1+C_*)$. This gives $(C-C_*)G>\delta p$, contradicting the preceding bounds.

**Literal extension with odd returns.** For exact outdegree $d>0$, take $P=D/d$, so $p=d\sigma$ and $G=(d-1)\sigma$. In §1.2 all ratios are one and (5) supplies $A$. The direct and indirect costs each fit with coefficient $2C$ and no extras, so one can take $C=1/4$. A different assignment gives $C=1/3$ at every cutoff.

Indeed $G_{xz}=G_{zx}$. For an unordered pair with both orientations in $V_k$, pay each amount directly at its own ordered pair. With just one orientation in $V_k$, pay both there. If neither is present but a $Z$ term is available, pay both from it. Otherwise both orientations belong to $U_m$. For nonadjacent vertices route one amount through predecessors in each direction as in §1.2. For an arc route both via the direction which is not an arc. Every active position $(i,t)$ used indirectly at $m-1$ pays at most $2CA$ indirectly. If any doubled indirect charge arrives via $t\to y$, then $y\to i$ is an arc, so $(t,i)\in V_k$. Thus positions with doubled direct use have at most $CA$ indirect use, while the others have at most $Cb$ direct use. Inactive terms and $Z$ each need a coefficient at most $2C$. This proves $E\ge G/3$ and hence
$$
 \Phi(H)\le (d-1)\sigma/3\quad\Longrightarrow\quad n\ge qd+1.    \tag{8}
$$
Indeed (4) and $n\sigma\ge1$ give the result. It suffices for every vertex to have combined incoming and outgoing $H$-degree at most $2(d-1)/3$, by $2\mu_i\mu_j\le\mu_i^2+\mu_j^2$. A single successful pruning to exact outdegree suffices for literal CH.

## 2. Coupling at the triangle cutoff

### 2.1 Eliminate the odd reach set

Use a $3$-free graph of exact outdegree $d>0$ and the uniform successor walk. Write
$$
 c_{xz}=|O(x)\cap I(z)|,\qquad a_{xz}=|O(x)\cap O(z)|,\qquad
 U=D\cup D^3,\quad V=D^2,\quad M_{xz}=a_{xz}+c_{xz}+c_{zx}.
$$
Let $N$ denote ordered pairs of distinct nonadjacent vertices. The shared first remainder $S_1$ in the even identity is exactly $F_2-2p$ in (3). It is already present in (4). More explicitly, writing $A_{xz}$ for adjacency, the coefficient at an off-diagonal pair in $d(E-\Phi(H))$ from (4) is
$$
 d-a_{xz}-2c_{xz}-|O(z)\setminus U(x)|+d{\bf1}_{(z,x)\notin U}. \tag{9}
$$
Indeed $dT_1$ contributes $d{\bf1}_{V}-c_{xz}$, $dS_1$ contributes $|O(z)\cap U(x)|-c_{xz}-a_{xz}$, and $d(Z-H)$ contributes $d(1-{\bf1}_V-{\bf1}_{U^\top})$ in indicator notation. The diagonal coefficient is zero. Averaged over all pairs the last two terms of (9) cancel by stationarity. Removing the diagonal leaves $-d\sigma$ from these two terms, since $O(x)\subseteq U(x)$.

Equivalently stationarity gives $\sum\mu_x\mu_z c_{xz}=\sum\mu_x\mu_z a_{xz}=d^2\sigma$ by summing over the intermediate vertex, hence the mean of $M$ is $3d^2\sigma$. On the diagonal $M=d$. On an arc $x\to z$ we have $c_{zx}=0$ by triangle exclusion and $a_{xz}+c_{xz}\le d-1$ since the disjoint sets omit $z$ from $O(x)$. On $N$ the bound $M\le d$ is automatic unless both $c$'s are positive. Such a pair lies opposite on a directed four-cycle, and conversely. Since the mass of $N$ is $1-(2d+1)\sigma$, regrouping gives
$$
 \boxed{(d+1)[1-(3d+1)\sigma]
 =2\sum_{x\to z}\mu_x\mu_z(d-1-a_{xz}-c_{xz})
 +\sum_N\mu_x\mu_z(d+1-M_{xz}).}                               \tag{10}
$$

**Theorem 2.** It suffices that $M_{xz}\le d+1$ on opposite pairs of directed four-cycles, or that the signed sum over just those ordered pairs in (10) be nonnegative. Then $n\ge3d+1$. More generally if $M\le d+L$ there, $L\ge0$, then
$$
 n\ge\frac{3d^2+2d+(2d+1)L}{d+L}.
$$
Both statements follow by $n\sigma\ge1$ and the same regrouping. They hold after any one successful degree-$d$ pruning. Thus a counterexample would require excessive mutual two-step multiplicity on four-cycles even after allowing the full common-successor term. No condition on the count of six-cycles is used.

**Examples.** In the interval circulant of order $3d+1$ with steps $1,\ldots,d$, $d\ge2$, sums through three steps cannot wrap. At offset $j$ from $1$ to $2d$, $c(j)=\min(j-1,2d+1-j)$ and $a(j)=(d-j)_+$. Every nonadjacent pair has $M=d+1$, every arc has $M=d-1$. Every offset $2,\dots,2d$ lies in $H$ since the reverse displacement is a sum of three steps. In particular $c(d+1)=d$, and even the average test of W2 (10) fails since $\sum_{j=2}^{2d}2c(j)=2d^2>d(2d-1)$. All mass in (10) is needed at equality. The arc-only even test with $h=4$ loses on these graphs since each arc lies on a four-cycle.

For an irregular family take $d\ge8$, $D_0=d+1$, order $3d+5$, steps $1,\dots,D_0$ and delete the longest step at every row except row zero, where step $d$ is deleted instead. This is strongly connected via step one and has unequal indegrees. Any mutual two-step displacement and its reverse are both greater than $D_0$, so $a=0$ and the two path counts sum to at most $4D_0+2-(3d+5)=d+1$. At offset $d+1$ away from the exceptional row and its preceding $d$ rows the forward count is $d$, and the reverse length $2d+4$ can be expressed by three steps from $1,\dots,d-1$. Thus the pentagon test still fails locally. Both families have order $\Theta(d)$ and $\Theta(d^r)$ directed $r$-cycles for $r=4,5$ as $d$ grows. Indeed choose any starting vertex and the first $r-1$ steps within $d/100$ of $n/r$. The last step completing the sum to $n$ also lies in $[1,d-1]$ for large $d$. Partial sums are strictly between zero and $n$, and a cycle is counted at most $r$ times.

### 2.2 A weighted four-cycle test

For given weights it suffices that $3w(J_{xz})\le W$ for each opposite pair, where
$$
 J_{xz}=(O(x)\cap O(z))\cup(O(x)\cap I(z))\cup(O(z)\cap I(x)).
$$
The three sets are disjoint. Suppose instead $t_3>W$. Remove zeros and scale to $t_3=1$, preserving the displayed condition with the scaled $W<1$ (after restriction the minimum is at least one if scaled first). Use a stochastic matrix $Q$ with $Q_{xx}=w_x$ and $Q_{xy}\le3w_y$ on arcs, zero elsewhere, by distributing $1-w_x$ proportionally to successor weights. Let $\lambda$ be stationary. Put
$$
 R_{xz}=\sum_y Q_{xy} Q_{zy}/w_y,\qquad S_{xz}=(Q^2)_{xz}/w_z .
$$
The $\lambda_x\lambda_z$ mean of $R+S+S^\top$ is $3\sum\lambda_y^2/w_y\ge3/W>3$. Yet each entry is at most three. On the diagonal $R_{xx}\le3-2w_x$ and $S_{xx}=w_x$ by no digons. On an arc $x\to z$ the reverse two-step term vanishes. The other terms total at most
$$
 3\left(w_x+\sum_{y\in O(x)\cap(O(z)\cup I(z))}Q_{xy}\right)+2Q_{xz}\le3-Q_{xz}.
$$
On a nonedge with at most one positive two-step direction use that direction's row, bounding by three times its mass on $O(z)\cup I(z)$ with $z$ the opposite endpoint. Otherwise the bound is $9w(J_{xz})\le3W$. This proves the test.

### 2.3 What the simultaneous scalar identities allow

Here is a **relaxed pair profile**, with rational masses and integral intersection counts. It rules out deriving the requested universal improvement from the aggregate identities and the listed local constraints alone. It is deliberately not a graph.

Take $n=233,d=80$ and uniform masses. Each root sees the diagonal, $80$ arcs, their $80$ incoming counterparts and $72$ nonneighbors. Each arc type has frequency $40$ in each direction. Put $b'=|I(x)\cap I(z)|$.

| ordered type | $c_{xz}$ | $c_{zx}$ | $a_{xz}$ | $b'$ |
|---|---:|---:|---:|---:|
| arc I | 26 | 0 | 53 | 53 |
| arc II | 53 | 0 | 26 | 26 |
| nonneighbor | 45 | 45 | 0 | 0 |
| diagonal | 0 | 0 | 80 | 80 |

Reverse arcs swap the two $c$ columns. For distinct pairs, after removing the two endpoints, the $O,I,N$ intersection table has upper left block $(a,c;c',b')$. Its margins are $(80-A_{xz},80-A_{zx},72-{\bf1}_N)$ and the reversed margins with the first two entries exchanged. Filling the last row and column gives nonnegative integers. All three row sums of $c,a,b'$ across partners equal $6400$, including the diagonal. Even $\sum c^2=\sum a b'=\sum a^2=285200$ per root, as in the Frobenius identity $\|D^2\|_F^2=\langle D^\top D,DD^\top\rangle$ for ordinary matrix products. The transitive triangle counts agree.

Use $D^2=\text{arcs}\cup N$ as reach, $D^3$ all off-diagonal pairs and all higher powers full. These supports obey the one-step support counts. For distinct $x,z$ the number in $O(x)$ reaching $z$ in two steps is $d-a_{xz}-A_{xz}>0$, and for $x=z$ it is zero. In particular $U$ is all off-diagonal, $H=V_1$, $Z$ empty. The masses are
$$
 233\,(\sigma,p,T_1,S_1,\Phi(H))=(1,80,72,72,152).
$$
For the even recurrence with $R_j=D\cup D^3\cup\cdots\cup D^{2j-1}$ the arc half-return is two on every arc. The second remainder at $(x,z)$ is $A_{xz}/80$ since $R_2$ misses just the diagonal, and the third is zero. Thus $233 S_2=1$, $S_3=0$, $\Phi(R_4)=1$. The identities in both orientations read
$$
 233=1+240+72+72-152=320-160+72+1.
$$
Here the second and third remainders refer to the even-return recurrence with deductions. The verifier checks the local disjoint counts as well. We have $80/233>342702/10^6$. Realizability fails because on each arc $a+c=79$, forcing every out-neighborhood to be a tournament. A tournament without a directed triangle is transitive by transitivity of its comparison relation, hence has a sink, contrary to the two allowed local outdegrees $26,53$. Thus even the added pair and moment information leaves a genuine compatibility condition missing.

## 3. Small cuts without degree balance

Use $\Gamma X=X\cup O(X)$, $\partial X=\Gamma X\setminus X$, $b(X)=|\partial X|$, and $B_i(v)=\Gamma^i\{v\}$. A superscript minus denotes reversal. Connectivity at least $k$ means $b(X)\ge k$ for nonempty $X$ with $\Gamma X\ne V(D)$, equivalently deletion of fewer than $k$ vertices cannot leave a nontrivial partition with no arcs from the first part to the second. This is invariant under reversal. The degree floors are at least $k$ (use singletons in both directions, with the full-expansion case immediate). A fragment has proper expansion and boundary $k$.

We use that $B_{q-1}(v)$ avoids $I(v)$ and
$$
 b(X\cap Y)+b(X\cup Y)\le b(X)+b(Y).                            \tag{11}
$$
This follows from preservation of unions and $\Gamma(X\cap Y)\subseteq\Gamma X\cap\Gamma Y$, with equality precisely when the latter inclusion is equality. Thus intersecting fragments with proper expanded union have fragment intersection and union. A minimal fragment below means inclusion-minimal. A nonsingleton minimal fragment has an internal predecessor at every vertex, since otherwise deletion of that vertex loses at least itself in the expansion and leaves a fragment. The same deletion argument works for a minimum restricted to subsets of a fixed set.

We may assume $d\ge2$, since $d=0$ is immediate and at $d=1$ following arcs finds a cycle of length at least $q+1$.

### 3.1 The all-$q$ bound and the remaining order

**Theorem 3.** At connectivity at least $d-1$ one has $n\ge qd$. If $n=qd$, every minimal forward fragment at $k=d-1$ has a vertex with no predecessor outside its expansion, and in particular has size at least $d+1$. At least one such fragment has size at most $(q-3)d$. For $q=3,4$ one has $n\ge qd+1$.

First suppose $n<qd$. Every vertex $v$ has some $B_j(v)$ with $0\le j\le q-2$ of boundary at most $d-1$. Otherwise $B_{q-1}(v)$ has size at least $1+(q-1)d$ and misses at least $d-1$ vertices. All tested expansions are proper. Among subsets of $B_{q-2}(v)$ containing $v$ with boundary $d-1$ choose $K_v$ inclusion-minimal. Choose $x$ minimizing $|K_x|$ and take $y\in O(x)\cap K_x$, possible by the degree floor. Then $x\notin K_y$ and $K_x\cup K_y\subseteq B_{q-1}(x)$ misses $I(x)$. Even if the expansion of this union is full its boundary is at least $d-1$. The intersection contains $y$ and has proper expansion. By (11) it has boundary $d-1$, forcing $K_y\subsetneq K_x$, impossible.

In fact the same proof gives $n\ge 1+(q-1)d+\delta^-$ at connectivity at least $d-1$ whenever $\delta^-\le d-1$, by starting with the strict opposite inequality. At $n=qd$ some vertex has all first $q-1$ increments exactly $d$ and indegree $d-1$, since the argument only needed a deficient early ball at every vertex. At connectivity $d$, direct ball expansion already gives $n\ge qd+1$.

### 3.2 A local acyclicity lemma

Here is the form of W2 §5.2 needed with a boundary smaller than the degree. Let $F$ be a set such that all nonempty proper subsets have boundary at least $b_0$, and all vertices in $F$ have outdegree at least $b_0$. Write $O_F(v)=F\cap O(v)$ and $P_v=\{v\}\cup O_F(v)$. Suppose each $P_v$ and $O_F(v)$ is a nonempty proper subset of $F$ with boundary $b_0$. Then each $O_F(v)$ is acyclic.

Indeed call these equality sets tight, including any other nonempty proper subset with the same boundary. Intersecting tight sets with union proper inside $F$ are closed under intersection and union by (11). Choose a minimal cyclic tight set $A\subseteq O_F(x)$ if one exists. For $v\in A$, $P_v\cup A$ misses $x$ by no digons. Thus $P_v\cap A$ is tight, and unions along any directed path in $A$ are tight by successive overlapping unions. Write $P_A(S)=\Gamma S\cap A$.

Take a shortest cycle $(v_i)$ in $A$ of length $s\ge4$, with vertex set $C$. It has no chord. Put $A_i=P_A(C\setminus\{v_i,v_{i+1}\})$, $E_i=A\setminus A_i$. The remaining vertices form a path. Thus $A_i$ is tight and contains all cycle vertices except $v_{i+1}$, missed by chordlessness. By minimality it is acyclic. Two different $A_i$ intersect and their union contains $C$, so equals $A$. Hence $E_i$ are disjoint. Also $P_A(C\setminus\{v_{i+1}\})=A$ by minimality, so $E_i\subseteq P_A(\{v_i\})$ and $\Gamma A_i$ contains $A$.

Write $T=\partial A$, $T_i=T\setminus O(A_i)$. The boundary equations give $|T_i|=|E_i|$. The $T_i$ are disjoint since $A_i\cup A_j=A$ for $i\ne j$. Each $v\in A$ has at least $|T\setminus O(v)|$ successors in $A$, hence at least $\sum_{i:v\in A_i}|E_i|$. Set $N_0=\sum_i |E_i|$ and $X=A\setminus\bigcup E_i$. If $X$ is nonempty it has a sink since $X\subseteq A_0$. That sink must send to all $E_i$, hence to all cycle vertices. But $P_A(C)=A$, giving a digon. Therefore $X$ is empty. Now $v_i\in E_{i-1}$ and $P_A(\{v_i\})\subseteq A_j$ for $j\notin\{i-1,i\}$. Thus
$$
 N_0-|E_{i-1}|\le |O(v_i)\cap A|\le |E_{i-1}|+|E_i|-1.
$$
Summing gives $(s-1)N_0\le2N_0-s$, impossible.

### 3.3 Excluding small fragments

Suppose $n=qd$, $k=d-1$. Take a minimal forward fragment $F$, $T=\partial F$. Every vertex of $F$ has an internal successor and an internal predecessor by the degree floor and minimality. Suppose every $v\in F$ has a predecessor outside $\Gamma F$. For $0\le j\le q-2$, the intersection $F\cap B_j(v)$ is nonempty and proper in $F$ since the ball misses an internal predecessor. Its boundary is at least $d$ by minimality. The expanded union misses the exterior predecessor, so (11) gives $b(B_j(v))\ge d$. All increments are exactly $d$, and $d^-(v)=d-1$, by counting through $B_{q-1}(v)$. Equality in (11) gives
$$
 b(F\cap B_j(v))=d,\qquad
 \Gamma(F\cap B_j(v))=\Gamma F\cap B_{j+1}(v).                  \tag{12}
$$
In particular $d^+(v)=d$. At $j=1$, $P_v$ has boundary $d$, and removing $v$ loses at least $v$ in the expansion, so $O_F(v)$ has the same boundary by minimality. Apply §3.2 with $b_0=d$.

Choose $x$ minimizing $r=|O_F(x)|$ and a sink $y$ in $O_F(x)$. Then $O(y)$ misses $P_x$ and has size $d$, so $\partial P_x=O(y)$. The $d-r$ exterior successors of $x$ belong to $O(y)$, forcing $|O_F(y)|=r$ and identical exterior rows. Repeat this sink choice indefinitely. The union $M$ of the internal rows along the resulting sequence is closed under successors in $F$ because $O(O_F(x))\subseteq P_x\cup O(y)$ and none can return to $x$. Its exterior successors outside $F$ lie in the same fixed set of $d-r$ vertices. Hence $b(M)\le d-r$, and connectivity gives $r=1$. The sequence now contains a directed cycle of at least $q+1$ vertices all sending to the same $T$ of size $d-1$. But $\Gamma^{q-1}T$ misses the cycle, so
$$
 n\ge q+1+|T|+(q-1)(d-1)=qd+1,
$$
a contradiction. This proves the exterior-predecessor assertion. If $|F|\le d$ every vertex of $F$ would have such a predecessor since its total degree is at least $2d-1$ while $|\Gamma F|-1\le2d-2$.

Every two-ball now has size at least $1+2d$. Indeed if $d^+(x)>d$ this follows from connectivity. Otherwise $b(B_1(x))=d-1$ would give a fragment $O(x)$ of size $d$ by removing $x$, which is impossible. The next $q-3$ increments each give at least $d-1$, so every indegree is at most $d+q-4$.

By §3.4 below there must be some $x$ with $d^-(x)=d+s$, $s\ge1$, since otherwise all degrees are $d$ by summation. At least $s+1$ of the first $q-1$ increments from $x$ must equal $d-1$, by counting $B_{q-1}(x)$ and $I(x)$. Thus the first such $b(B_j(x))$ occurs at $1\le j\le q-2-s$. The set $B_j(x)\setminus\{x\}$ is a fragment by deletion of the root. Its size is at most
$$
 qd-(d+s)-(q-1-j)(d-1)-1
 = jd+q-2-j-s\le(q-2-s)d .
$$
Taking a minimal fragment inside gives the asserted window, empty for $q=3,4$. This completes Theorem 3 subject to the next lemma.

### 3.4 The two-sided degree lemma

For completeness here is the bidirectional atom argument of the supplied connectivity module in set notation. Assume both minimum degrees are at least $d$ and connectivity at least $d-2$. For each $v$ minimize $b(X)$ over sets containing $v$ and missing $I(v)$, and write $b_v$ for this number. Choose a least-cardinality minimizer $K_v$. The reverse minimum is the same. Indeed $\{v\}\cup(V(D)\setminus\Gamma X)$ is reverse admissible with reverse boundary contained in $\partial X$, and conversely.

If $b_v\ge d$ then $B_0(v),\ldots,B_{q-1}(v)$ each have boundary at least $d$, giving $n\ge qd+1$. Suppose all minima are smaller. All minimizing sets in both directions have size at least two. Orient the graph so that $K_x$ has globally least size in either direction. Take $y\in O(x)\cap K_x$. Then $x\notin K_y$ and $K_x\cap K_y$ is admissible at $y$. If $K_y$ misses $I(x)$, the union is admissible at $x$ and (11) forces the intersection to minimize at $y$, impossible by size. Otherwise the intersection is proper in $K_y$, so its boundary is at least $b_y+1$. Also $x$ belongs to both expansions but not to the expansion of the intersection, making (11) strict. Thus $b(K_x\cup K_y)\le b_x-2<d-2$, so its expansion is full. Now
$$
 |K_x|\le1+n-|K_y|-b_y\le |K_x|+b(K_x\cup K_y)-b_y,
$$
using the reverse minimizer bound and the nonempty intersection. This forces $b_y<d-2$, impossible since $\Gamma K_y$ is proper (otherwise the reverse minimizer could be a singleton).

### 3.5 The $d-2$ threshold for $q=3$ with independent high vertices

**Theorem 4.** Suppose $D$ is $3$-free, $\kappa(D)\ge d-2$, and vertices of indegree greater than $d$ form an independent set. Then $n\ge3d+1$.

Suppose $n\le3d$ and set $k=d-2$. Each vertex $x$ of positive indegree has $|B_2(x)|\ge1+d^+(x)+k$, so $d^-(x)\le d+1$. Call indegree $d+1$ high, $d$ neutral and anything smaller low. Without highs, degree sums force both degrees $d$ and §3.4 applies. Each high $x$ forces $n=3d$, $d^+(x)=d$, $B_2(x)=V(D)\setminus I(x)$ and $B_2^-(x)=V(D)\setminus O(x)$, the last by the reverse expansion bound. Thus $O(x)$ and $I(x)$ are forward and reverse fragments respectively by deleting $x$.

**Both sides contain lows.** In either direction, choose a minimal fragment $F$ inside the corresponding outgoing row of a high $x$. Suppose $F$ has no low, so each vertex there has both degrees at least $d$. Work in the chosen direction. With $T=\partial F$ each $y\in F$ has $r_y=|O_F(y)|\ge2$ and an internal predecessor. Thus $P_y=\Gamma\{y\}\cap F$ is proper in $F$. The expansion of $\Gamma\{y\}\cup F$ misses $x$ by $3$-freeness. Hence (11) gives
$$
 b(\Gamma\{y\})\ge b(P_y)\ge d-1.
$$
Counting $B_2(y)$ and $I(y)$ in $3d$ forces both degrees $d$, equality in both bounds and $\Gamma P_y=\Gamma F\setminus I(y)$. Removing $y$ gives $b(O_F(y))=d-1$ by minimality. Apply §3.2 with $b_0=d-1$. Since $|\Gamma P_y|=r_y+d=|F|+d-2-|I(y)\cap\Gamma F|$, the number of vertices in $F$ distinct from and nonadjacent to $y$ is
$$
 1+|I(y)\cap T|\le 1+(r_y-2)=r_y-1 .
$$
Indeed $y$ sends to $d-r_y$ vertices in $T$. Take $y$ minimizing $r_y$. A sink of $O_F(y)$ must have all its internal successors among these nonneighbors by no digons or triangles, impossible. This proves the claim in both directions.

In the forward direction, even when $F$ contains lows, all internal outdegrees are at least two. The same bound $b(\Gamma\{y\})\ge d-1$ applies to every $y\in F$, excluding highs there and forcing $d^+(y)=d$ at neutral vertices.

**Disjointness.** For distinct highs $x,u$ let $j=|O(x)\cap O(u)|$, $l=|I(x)\cap I(u)|$, $e={\bf1}_{x\to u\text{ or }u\to x}$. If $j>0$, the two forward row expansions have union of size at most $2(2d-2)-(d+1)<3d$, since their intersection contains a closed row. Thus their union is a fragment. Taking its exterior, the intersection of $\{x\}\cup I(x)$ and $\{u\}\cup I(u)$ has size $l+e=j+2$. Likewise if $l>0$, the reverse expansions have union size at most $2(2d-1)-(d-1)<3d$, using the minimum indegree. The same count gives $j+e=l$. Hence for independent highs both $j$ and $l$ vanish.

The disjoint incoming rows imply at most two highs. Total indegree deficit of lows below $d$ is at most the number of highs by the degree sum. A single high needs two distinct lows, one each way. Two highs need distinct low targets and distinct low predecessors, hence exactly two lows each of deficit one, and every outdegree equals $d$. The four vertices form an alternating cycle $x\to y\to z\to w\to x$, with $x,z$ high.

**Final deletion.** Take a minimal forward fragment $F\subseteq O(x)$. Its only low is $y$. For a neutral $f\in F$ put $j=|O(x)\cap O(f)|\ge2$, $l=|I(x)\cap I(f)|$. The set $P=O(x)\cap\Gamma\{f\}$ of size $1+j$ has boundary at least $d-1$. Otherwise it is a fragment and intersecting with $F$ gives the proper fragment $P_f$ inside $F$, since the union expansion misses $x$. Also $\Gamma P$ misses $I(x)\cup I(f)$, so $d+j\le3d-(2d+1-l)$, giving $l\ge j+1$. In reverse, $R=I(f)\cap\Gamma^-\{x\}$ has size $l+1$ and its reverse expansion misses $O(x)\cup O(f)$. Thus $l+d-1\le d+j$, forcing equality. Both $R$ and $R\setminus\{x\}=I(f)\cap I(x)$ are reverse fragments since deleting $x$ loses $x$ from the expansion. The latter contains a minimal reverse fragment inside $I(x)$ and hence a low, necessarily $w$. Thus $w\to f$ for every neutral $f\in F$. None can point to $z$ by $z\to w\to f$. Now $z\notin F$ and $y$ is its only predecessor in $F$, so deletion of $y$ loses at least $z$ from the expansion and leaves a nonempty fragment, a contradiction.

This leaves adjacent highs open. Even without independence the first count and §3.4 give $n\ge3d$ at connectivity $d-2$. At the $d-1$ threshold for $q\ge5$, §3.3 leaves the stated interval of possible fragment sizes. No graph violating CH is constructed here.

## 4. Verification

From the repository root run

~~~bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_w3_1_odd_even_return_and_connectivity_ch/verify_astra_w3_1.py
~~~

The verifier uses integer and rational arithmetic. It checks the allocation and recurrence on finite graphs, the scalar and coefficient inequalities, the relaxed profile including its local tables, the four-cycle examples and small connectivity cases. The quantified statements rely on the proofs above.
