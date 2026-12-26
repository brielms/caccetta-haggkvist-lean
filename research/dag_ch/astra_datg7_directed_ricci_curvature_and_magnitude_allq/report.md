# Directed Ricci curvature and magnitude at a forbidden return time

**DATG · Pillar 7 · All integers $q\ge2$**

## Abstract

Two properties of the outgoing walk separate sharply. A positive lower bound $K$ on directed Lin–Lu–Yau curvature gives a mean distance at most $1/K$ from **each** root to a stationary sample. Yet at each fixed girth $g\ge3$ there are simple, strongly connected digraphs of arbitrarily large diameter with $K$ bounded away from zero, even for the uniform outgoing walk. We give both the stationary and the endpoint-dependent forms of Bonnet–Myers, a stationary tail bound, and exact curvature profiles on every ordered pair of the tight interval circulants. Their longest generator is flat. Their stationary mean **arc** curvature can stay close to $1/2$ as the girth tends to infinity.

For directed magnitude we derive a substitution law that accounts for shortcuts out of a fiber and back. It computes the inverse matrix and determinant as well as the scalar magnitude. A sign condition on the inverse near zero is equivalent to a separation property of geodesics. It implies the weighted Caccetta–Häggkvist inequality by a decomposition around a shortest cycle. A separate test uses only the first $q$ inverse coefficients. On the real axis, even arbitrarily large girth allows an inconsistent weighting system at $t=1/2$, a removable singularity at the same parameter, and divergence to $-\infty$ at $1$ without any interior singularity.

The proofs below give **conditional all-$q$ closures**. The unrestricted weighted and ordinary conjectures remain unsettled by these arguments. All numerical checks are finite, exact, and separate from the proofs. There is no claim of a Lean verification or of literature-wide priority.

## 1. Geometry and conventions

Let $D=(V,E)$ be a finite nonempty simple loopless digraph, with tail rows $A_{xy}=[x\to y]$, $n=|V|$, $O(x)$ and $I(x)$ its open out- and in-neighborhoods, and $\delta=\min_x |O(x)|$. Write $d(x,y)$ for directed distance, infinity if unreachable. Distances obey the triangle inequality. Symmetry is not required. We assume strong connectivity and $n>1$ in the transport sections. The magnitude constructions permit unreachable pairs, with $t^\infty=0$.

Write $g$ for the length of a shortest directed cycle, infinity when acyclic. A positive closed walk contains a cycle. Consequently $\mathrm{QFree}(q)$, meaning $g>q$, is equivalent to
$$
 d(x,y)+d(y,x)\ge q+1\quad(x\ne y).                                      \tag{1}
$$
Indeed, either concatenate shortest paths, or split a shortest cycle at two vertices. On any shortest cycle every forward proper segment is a geodesic, since shortening it would shorten a closed walk. In particular every arc has reverse distance at least $q$.

All claims below that use the cutoff $q$ assume (1), except when we explicitly discuss an auxiliary graph before imposing the girth condition.

For a nonnegative input $a$ let $a(S)=\sum_{z\in S}a_z$ and $T=a(V)$. The two targets are
$$
 \min_x\{a_x+q a(O(x))\}\le T,\qquad n\ge1+q\delta.                       \tag{2}
$$
The second follows by taking $a=\mathbf1$. A probability row $p$ with $p(I+qA)\le\mathbf1^\top$ certifies the first simultaneously for all $a$ by averaging. Such a row exists exactly when the first holds for all $a$, by finite minimax. A certificate on a sink strongly connected component extends by zero. A singleton sink works immediately. This is the degree convention of [the repository's all-$q$ target](../../../LeanCH/DATG/Core.lean#L318). The score weights $a$, the walk kernel $P$, and the magnitude weighting $w$ are separate objects throughout.

**Context.** We use [Ollivier's transport contraction](https://arxiv.org/abs/math/0701886) and the [Lin–Lu–Yau infinitesimal normalization](https://www.jstage.jst.go.jp/article/tmj/63/4/63_605/_article). The out-neighbor model is in the line of [Yamada](https://arxiv.org/abs/1602.07779) and [Fung and Lim](https://arxiv.org/abs/2606.16530). Here $\alpha$ denotes the probability of **moving**. The directed comparison theory of [Ozawa, Sakurai and Yamada](https://arxiv.org/abs/1909.07715) uses a mean transition kernel involving the reversed chain. Changing the kernel changes the statements one can import. We prove the comparisons used here from the directed dual.

## 2. Two exact transport programs

Fix a stochastic matrix $P$ supported on outgoing arcs. It may be uniform on $O(x)$ or proportional there to prescribed positive vertex weights. Write $\Delta=P-I$, $\mu_x^\alpha=(1-\alpha)\delta_x+\alpha P_x$, $0\le\alpha\le1$. Let $\mathcal L$ be the functions satisfying
$$
                     f(v)-f(u)\le d(u,v).
$$
For the graph metric it suffices to impose this on arcs with right side one. In particular both $d(x,\cdot)$ and $-d(\cdot,y)$ are allowed. Reversing just one sign in the dual generally computes the opposite transport.

**Proposition 2.1 (finite directed Kantorovich–Rubinstein duality).** On any finite-valued finite quasimetric, for probability laws $\mu,\nu$,
$$
 W(\mu,\nu)=\min_{\gamma\ge0,\ \gamma\mathbf1=\mu,\ \gamma^\top\mathbf1=\nu}
 \sum_{u,v}d(u,v)\gamma_{uv}
 =\max_{f\in\mathcal L}(\nu f-\mu f).                                  \tag{3}
$$
The same formula holds for laws of equal finite mass. Common mass may be canceled. The cost obeys a directed triangle inequality.

*Proof.* The finite transport LP has dual variables $b(v)-a(u)\le d(u,v)$ and objective $\nu b-\mu a$. Put $f(v)=\min_u(a(u)+d(u,v))$. Then $b\le f\le a$ and the triangle inequality gives $f\in\mathcal L$. Replacing both variables by $f$ can only improve the objective. The feasible set of potentials modulo constants is compact, since pinning $f(o)=0$ bounds it between $-d(v,o)$ and $d(o,v)$. Cancellation and the triangle inequality follow from the maximum formula. On a graph one can also route the net supply $\mu-\nu$ along unit-cost arcs. Path decomposition, deletion of cycles and shortcutting prove equality with (3). $\square$

Put $\ell=d(x,y)>0$, $\kappa_\alpha=1-W(\mu_x^\alpha,\mu_y^\alpha)/\ell$ and $\kappa=\lim_{\alpha\downarrow0}\kappa_\alpha/\alpha$.

**Theorem 2.2 (the saturated dual).** The limit exists. In fact $\kappa_\alpha$ is concave, piecewise affine, and exactly $\alpha\kappa$ on an initial interval. One has
$$
 \ell\kappa(x,y)=
 \min_{\substack{f\in\mathcal L\\ f(y)-f(x)=\ell}}
                 \{\Delta f(x)-\Delta f(y)\}.                           \tag{4}
$$
For graph distance the negative of the left side is a minimum-cost transshipment with supply $P_x-P_y-\delta_x+\delta_y$ and one extra arc $y\to x$ of cost $-\ell$.

*Proof.* After pinning, (3) maximizes finitely many affine functions of $\alpha$, one per vertex of a compact polytope. At zero only the saturated face maximizes. Its greatest slope is the right derivative, and the same line wins for all sufficiently small positive $\alpha$. Negating and normalizing gives (4). The extra arc forces $f(x)-f(y)\le-\ell$ in the transshipment dual, hence equality. Feasibility of a saturated potential excludes a negative cycle. This computes the limit without choosing a small numerical step. $\square$

For any geodesic $x=x_0\to\cdots\to x_\ell=y$, every saturated potential is saturated on every step. Thus
$$
 \ell\kappa(x,y)\ge\sum_{i<\ell}\kappa(x_i,x_{i+1}),\qquad
 \kappa(x,y)\ge K:=\min_{u\to v}\kappa(u,v).                             \tag{5}
$$
The corresponding finite-$\alpha$ inequality follows by the triangle inequality for $W$. Concavity gives $\kappa_\alpha/\alpha\le\kappa$ for $\alpha>0$.

## 3. Bonnet–Myers for the outgoing walk

Put $\rho_x(z)=d(x,z)$, $R_y=\sum_z P_y(z)d(z,y)$, and $D_*=\max_{x,y}d(x,y)$. We distinguish the round-trip diameter $D_\leftrightarrow=\max_{x\ne y}(d(x,y)+d(y,x))$.

**Theorem 3.1 (endpoints, stationarity and tails).** For all distinct $x,y$,
$$
 Kd(x,y)\le d(x,y)\kappa(x,y)\le 1-\Delta\rho_x(y)\le 1+R_y.              \tag{6}
$$
If $K>0$ then
$$
 D_\leftrightarrow\le\max_{x\ne y}\frac{2+R_x+R_y}{K}.
$$
For any stationary probability $\pi$, each root $x$ satisfies
$$
 K\,\mathbb E_\pi d(x,Y)
 \le\sum_{y\ne x}\pi_y d(x,y)\kappa(x,y)\le1.                            \tag{7}
$$
For independent $X,Y\sim\pi$, set $B=1-\sum_x\pi_x^2$. In particular, for $K>0$,
$$
 (q+1)B\ \le\ \mathbb E[d(X,Y)+d(Y,X)]\ \le\ 2/K,\qquad
                         K\le \frac{2}{(q+1)B}\le\frac2q.               \tag{8}
$$
If $\pi$ has full support and $K>0$, a second diameter estimate is
$$
 \pi_y K(1+K)^{d(x,y)-1}\le1\quad (x\ne y),\qquad
 D_\leftrightarrow\le2D_*\le
 2+2\frac{\log(1/(K\pi_{\min}))}{\log(1+K)}.                            \tag{9}
$$

*Proof.* Insert $\rho_x$ in (4). Its drift at $x$ is one. The triangle inequality bounds its drop from $y$ to $z$ by $d(z,y)$, which accounts for the reverse jump in (6). At $y=x$ the expression $1-\Delta\rho_x(x)$ vanishes. Integrating it over $y$ gives one by stationarity. This proves (7). Apply (1) off the diagonal. A stationary path of $q+1$ consecutive vertices contains no repetition, so $(q+1)\pi_v\le1$ for every $v$. Hence $B\ge q/(q+1)$.

For the tail estimate use $f_j=(\rho_x-j)_+$, $j\ge0$. At a vertex $y$ with $\rho_x(y)>j$, take the point $z$ at level $j$ on a geodesic to $y$. The function $f_j$ saturates $z,y$ and $\Delta f_j(z)\le1$. At level $j$ the same upper bound on the drift holds, and below level $j$ the drift is zero. Thus
$$
 \Delta f_j\le \mathbf1_{\rho_x\ge j}-K f_j.
$$
Write $T_j=\pi f_j$. Then $K T_0\le1$, and for $j\ge1$ we have $K T_j\le T_{j-1}-T_j$ because distances are integral. Finally $\pi_y\le T_{d(x,y)-1}$. $\square$

The endpoint term cannot be replaced by the forward jump length. In fact $R_y\ge q$ under (1). A valid finite-step variant of (6)–(8) uses $\kappa_\alpha/\alpha$ and its arc minimum throughout, by (3) with the same radial potential. The tail proof works with that replacement as well.

### 3.1 A fixed positive lower bound and unbounded diameter

**Theorem 3.2.** For every $m\ge3$ and every positive integer $L$ there is a strongly connected simple digraph of girth $m$, diameter at least $L$, with uniform outgoing walk satisfying
$$
                   \min_{x\to y}\kappa_1(x,y)\ge\frac{m}{2m^2+1}.
$$
By concavity this bounds $K$ from below as well. In particular no finite diameter bound in terms of a positive curvature floor alone is possible in this model, even at fixed $q=m-1$.

*Proof.* Use the cyclic group of order $N=2^m-1$ with generators $S=\{2^i:0\le i<m\}$. A repeated power in a positive sum can be carried to the next power cyclically, reducing the number of terms and preserving the residue. A nonempty sum of distinct powers is zero modulo $N$ only when it uses all $m$ powers. Hence the girth is $m$, and binary expansion gives diameter $m-1$. For an arc of type $s$, the common successor of $0,s$ is uniquely $2s$, by the same binary representation. The translation coupling on $S$ can exchange the destinations of $s$ and $2s$. It then sends $2s$ to itself and $s$ to $3s$ by the generator $2s$. All other costs are one. The radial dual gives equality, hence $\kappa_\alpha=\alpha/m$ on every base arc.

Blow up every vertex to $h=2m$ independent copies with complete joins. The preceding coupling lifts by matching equal copies on the common fiber and splitting uniformly elsewhere. A move between any two core vertices costs at most $m$, including different copies in one fiber. Pick one core vertex $z_0$ of type zero. Add new vertices $z_1,\ldots,z_L$ of successive types $1,\ldots,L\bmod N$, giving each the ordinary core successors of its type. Add the arcs $z_i\to z_{i+1}$ for $0\le i<L$, with no other entrances to new vertices. Projection preserves arcs and the core retains girth $m$. The new chain forces $d(z_0,z_L)=L$ and all vertices communicate.

Each outgoing law is a core law, possibly with a fraction $p=1/(mh+1)$ redirected to the next chain vertex. Couple the fraction $1-p$ by the base construction. For the remainder, if the head of the tested arc has an extra successor beyond $z_1$, the tail is its unique chain predecessor and the extras couple at cost one. If the head's extra successor is $z_1$, reach it via $z_0$ at cost at most $m+1$. Otherwise the destination is in the core, at distance at most $m$ from any source by projection and the complete joins. Thus
$$
 W(P_x,P_y)\le(1-p)(1-1/m)+p(m+1)
             =1-\frac{h-m}{mh+1}.
$$
This proves the claim. $\square$

### 3.2 Overlap, and an unbounded negative direction

For an arc $x\to y$, (1) makes $\rho_x$ equal to one on $O(y)\cap O(x)$ and two on the rest of $O(y)$. Therefore
$$
                     \kappa(x,y)\le P_y(O(x)).                         \tag{10}
$$
For a **lower** bound, match the common mass $\eta=\sum_z\min(P_x(z),P_y(z))$ at zero cost. If the remaining mass can be sent at cost at most one per unit, then $\kappa_1(x,y)\ge\eta$. For general residual transport one must subtract $\sum_{u,v}(d(u,v)-1)\gamma_{uv}$ over that residual plan from $\eta$. Short cross-paths are a separate requirement.

For a sharp warning, join directed cycles of lengths $g,h>q$ at $x$ alone. Let $x\to y\to z$ start the first and $x\to b$ the second. If $P_x(b)=\theta$, then $d(b,z)=h+1$ and $P_y=\delta_z$. The potential $-d(\cdot,z)$ saturates the arc and the whole nonlazy transport. Interpolating the plans proves
$$
                 \kappa_\alpha(x,y)=-\alpha\theta h,\qquad
                 \kappa(x,y)=-\theta h.                                \tag{11}
$$
The uniform walk has $\theta=1/2$. A single branch can create arbitrarily negative curvature at any fixed cutoff.

## 4. Exact curvature of the tight interval and its substitutions

Write $I(n,d)$ for $\mathbb Z/n$ with steps $1,\ldots,d$, $1\le d<n$. In this section $n=qd+1$ and $P$ is uniform. For the forward residue $h$ from $x$ to $y$ write
$$
 h=(k-1)d+r,\quad 1\le r\le d,\quad 1\le k\le q,\quad s=d+1-r.
$$
The least number of steps is $k$, by the step-sum bound and an explicit decomposition into steps of size $d$ and a remainder. The reverse distance is $q+1-k$. All distinct pairs attain equality in (1).

**Theorem 4.1 (all ordered pairs, all move probabilities).** Put $b=1-\alpha$, $c=\alpha/d$, $H=b+(s-1)c$. Then
$$
 W(\mu_x^\alpha,\mu_y^\alpha)=
 \begin{cases}
 k-(d-r)c,& k<q,\\
 \max\{qH-sc,\ qsc-H\},& k=q,
 \end{cases}
 \qquad
 \kappa_\alpha=1-W/k,                                                    \tag{12}
$$
$$
 \kappa(x,y)=
 \begin{cases}
 (d-r)/(kd),& k<q,\\
 (qr+s)/(qd),& k=q.
 \end{cases}                                                            \tag{13}
$$
The final sphere has a breakpoint at $\alpha=d/(d+1)$. On arcs the answer simplifies to $\kappa_\alpha=\alpha(d-r)/d$.

*Proof.* Translate $x$ to zero. For $k<q$, send the holding mass to $h$. Send mass $c$ from each $i=1,\ldots,r$ to $kd+i$, and from each $i=r+1,\ldots,d$ to $(k-1)d+i$. The respective distances are $k$ and $k-1$, with no wrap. The potential $d(0,\cdot)$ attains the cost.

For $k=q$ the targets consist of $h$ with mass $b$, $h+1,\ldots,qd$ with mass $c$ each, and $0,\ldots,r-1$ with mass $c$ each. Cancel $1,\ldots,r-1$ and match $\min(b,c)$ at zero. For $i>r$ send $i$ to $(q-1)d+i$ at cost $q-1$. If $b\ge c$, send the rest of zero to $h$ and all of $r$ to $h$. If $b<c$, send mass $b$ of $r$ to $h$ and its excess to zero. The costs are respectively the first and second affine expressions in (12). Direct evaluation on $d(0,\cdot)$ and $-d(\cdot,0)$ gives these same two lower bounds, whose difference is $(q+1)(b-c)$. Taking the initial slope proves (13). $\square$

Thus these graphs have **zero minimum curvature**, even though every round trip is as short as allowed. They cannot attain a positive-floor diameter comparison. The stationary law is uniform, and the stationary mean on an actual step is
$$
 \mathbb E_{X\sim\pi,\ Y\sim P_X}\kappa(X,Y)=\frac{d-1}{2d}.             \tag{14}
$$
In particular this mean has no universal $O(1/q)$ upper bound. In contrast the radial potential is infinitesimally optimal on **every** pair, so (7) is sharp in its second inequality. The same is true for the mean comparison using all pairs in §5.

### 4.1 Transport through a lexicographic product

Replace vertex $i$ of a base by a nonempty digraph $H_i$, with all arcs from one fiber to the other for each base arc. Erasing internal steps projects any walk using a cross arc to a base walk. Between different fibers the distance is the base distance. Within fiber $i$ it is
$$
 T_i(u,v)=\min\{d_{H_i}(u,v),\ell_i\},\qquad
 \ell_i=\min_{i\to j}(1+d_G(j,i)),                                     \tag{15}
$$
where an empty minimum is infinite. A shortest excursion can end at any prescribed vertex of the returning fiber. This proves (15) and also shows that $q$-freeness is preserved when base and fibers have it.

There is an exact reduction even for arbitrary laws $\mu,\nu$ on a substitution with a strongly connected nontrivial base. Let $\mu_i,\nu_i$ be their restrictions to fiber $i$, and $F_i(z)$ the least cost in $T_i$ of matching mass exactly $z$ with marginals bounded by $\mu_i,\nu_i$. Write $\bar\mu,\bar\nu$ for the vectors of fiber masses. Then
$$
 W(\mu,\nu)=\min_{\Gamma\in\Pi(\bar\mu,\bar\nu)}
 \left(\sum_{i\ne j}d_G(i,j)\Gamma_{ij}+\sum_i F_i(\Gamma_{ii})\right).
$$
Project any coupling to get the lower bound. Conversely realize the prescribed diagonal masses optimally, split each residual source and target according to the off-diagonal totals, and couple the two pieces of each block arbitrarily. The cost is constant within every such block. This also applies when the walk has different external move probabilities in different fibers.

Take the tight interval base, so $\ell_i=L=q+1$. Use a common probability $\rho$ of moving externally, selecting a base successor uniformly, then a point of its fiber by a fixed law $\lambda_j$. Otherwise use an internal outgoing kernel $P^{(i)}$. Omit that kernel when $\rho=1$. This includes equal-size, equal-internal-outdegree regular fibers with their uniform full outgoing walk, and arbitrary independent fibers with equal total walk weight per fiber. For general sizes the uniform walk need not have this form.

**Theorem 4.2 (reduction to one fiber).** For cross-fiber pairs let $b=1-\alpha\rho$, $c=\alpha\rho/d$, $H=b+(s-1)c$. For $k<q$ the first line of (12) holds with this $c$. Thus cross-arc curvature is $\rho(d-r)/d$ in the infinitesimal normalization. For $k=q$, let $i$ be the source fiber, $x\in H_i$, and put
$$
 B_x=(1-\alpha)\delta_x+\alpha(1-\rho)P^{(i)}_x,\qquad C=c\lambda_i.
$$
Then
$$
 W=qsc-H+Lb-
 \max_{\substack{\gamma\ge0\\\gamma\mathbf1\le B_x,\ \gamma^\top\mathbf1\le C}}
               \sum_{u,v\in H_i}(L-T_i(u,v))\gamma_{uv}.                \tag{16}
$$
For independent fibers and $\rho=1$ this reads
$$
 W=\max\{qH-sc+Lc(1-\lambda_i(x)),\ qsc-H\},\qquad
 \kappa=\frac{qr+s-L(1-\lambda_i(x))}{qd}.
$$
For two points of a single fiber, $W$ is $b$ times the transport cost in $T_i$ between the internal lazy laws with move probability $\alpha(1-\rho)/b$, with value zero if $b=0$. For independent fibers this gives $\kappa_\alpha=\alpha$.

*Proof.* For $k<q$ lift the first coupling of Theorem 4.1, using identical samples whenever two projected locations coincide. The projected radial potential still proves optimality. At $k=q$ use any subcoupling in (16), of total mass $m$. Cancel the common exterior fibers $1,\ldots,r-1$ in coordinates based at $i$. Send $i'>r$ to $(q-1)d+i'$ as before. Of the mass in fiber $r$, send $m$ to fiber $h$ and $c-m$ to the unmet demand in fiber zero. The unmatched $b-m$ in fiber zero goes to $h$. The cost is
$$
 (q-1)(s-1)c+(q-1)m+q(c-m)+q(b-m)+\langle T_i,\gamma\rangle,
$$
which is the claimed objective. All cross-fiber shipments can be split to realize the specified marginals.

For the lower bound use $f(z)=-d_G(j,i)$ on every other fiber $j$ and $f=g$ on $H_i$, with $-L\le g\le0$ and $g(v)-g(u)\le T_i(u,v)$. This is feasible because base round trips equal $L$. Its objective is $qsc-H+(C-B_x)g$. The dual of the maximum in (16) minimizes $B_x u+C v$ over $u,v\ge0$ with $u_a+v_b\ge L-T_i(a,b)$. Given any feasible pair put
$$
 g(b)=\min\{0,\min_a(u_a-L+T_i(a,b))\}.
$$
It is forward Lipschitz, lies in $[-L,0]$, and $-v_b\le g(b)\le u_b-L$. Thus $(L+g,-g)$ is feasible and no more expensive. This identifies the lower and upper bounds. For independent fibers the only positive saving is $L$ per unit matched at $x$. For the same-fiber assertion cancel the common exterior mass in (3). The restricted metric already accounts for all possible detours. $\square$

## 5. Two curvature criteria for weighted CH

The first criterion uses a mean on independent pairs. The second uses a single path and allows a signed error. Both apply to irregular graphs.

### 5.1 A sharp comparison using stationary pairs

Define the distance-weighted mean and a directed incidence probability by
$$
 K_{\rm pair}=
 \frac{\sum_{x\ne y}\pi_x\pi_y d(x,y)\kappa(x,y)}
      {\sum_{x,y}\pi_x\pi_y d(x,y)},\qquad
 H(p,a)=\frac{\sum_x p_x a(O(x))}{T-\sum_xp_x a_x}.
$$
Here $p$ is any probability row and $a\ge0$. If the denominator in $H$ vanishes the numerator is zero and the desired averaged inequality already holds. Otherwise $H$ is the probability of an arc conditional on unequal endpoints for independent samples from $p,a/T$.

**Theorem 5.1.** Let $B=1-\sum\pi_x^2$ as before. The following condition suffices for (2) at $a$,
$$
             B K_{\rm pair}\ \ge\ \frac{2H(p,a)}{1+H(p,a)}.             \tag{17}
$$
A simultaneous certificate for all $a$ results by replacing $H$ by $\max_{v:p_v<1}p(I(v))/(1-p_v)$. One may replace $K_{\rm pair}$ by the smaller $K$ or by lower bounds obtained from explicit couplings. For uniform $p$ and $a=\mathbf1$ use $H=|E|/[n(n-1)]$.

*Proof.* By (7), $K_{\rm pair}\mathbb E d(X,Y)\le1$. By (1) and exchangeability, $2\mathbb E d(X,Y)\ge (q+1)B$. If $H>0$, (17) now implies $(q+1)H\le1+H$. This is exactly the averaged inequality $\sum p_x(a_x+q a(O(x)))\le T$. For the uniform-in-$a$ version take the ratio of the two linear forms column by column. $\square$

This test uses curvature and incidence data without inserting $q$ in its threshold. Its sharpness has a cost. On the tight interval with uniform $p=\pi$, (12)–(14) give $\mathbb E d=B(q+1)/2$, $K_{\rm pair}=2/[B(q+1)]$ and $H=1/q$ for every nonzero $a$. Thus (17) is exact where replacing $K_{\rm pair}$ by $K$ fails. On the original binary Cayley graph in Theorem 3.2 before blowing up or adding the chain, $K=1/m$, $H=m/(N-1)$ and $B=(N-1)/N$. The stronger floor test holds whenever $(N-1)(N-1+m)\ge 2Nm^2$, for instance for $m\ge7$ since $2^m-2\ge2m^2$ there by induction. Independent blow-ups of arbitrary sizes work as well with uniform type selection and uniform conditional laws. Take $\pi=p$ uniform on types and then uniform in each fiber. Now $B\ge1-1/N$, $p(I(v))=m/N$, $p_v\le1/N$, and the lifted coupling keeps the same floor.

### 5.2 A path with a terminal transport constraint

Take a geodesic $x=x_0\to\cdots\to x_{q-1}$ and define
$$
 e_i=i+1-P_{x_i}\rho_x,\qquad
 U_i=e_{q-1}-\sum_{j=i}^{q-2}\kappa(x_j,x_{j+1}).                        \tag{18}
$$
All successors of $x_i$ have distance at most $i+1$ from $x$. By (4) applied to $\rho_x$,
$$
 0\le e_i\le U_i,\qquad
 \kappa(x_i,x_{i+1})\le e_{i+1}-e_i.
$$
In particular, $e_i$ bounds from above the probability of missing sphere $i+1$. These inequalities work with any certified lower bounds for the curvatures in the definition of $U_i$.

**Theorem 5.2 (terminal constraint).** Suppose $P$ has full support on each outgoing row. If $P_{x_{q-1}}\rho_x=q$ and all curvature suffix sums in (18) are nonnegative, then $O(x_i)$ lie in the pairwise disjoint spheres of radii $i+1$ about $x$. Hence $n\ge1+q\delta$. For weighted CH at $a$ it suffices also that $a_x\ge q^{-1}\sum_{i<q}a_{x_i}$. In particular the existence of such a path from every root proves weighted CH for every input.

The terminal condition is precisely $W(\delta_x,P_{x_{q-1}})=q$. A sufficient combinatorial hypothesis is $O(x_{q-1})\subseteq I(x)$, since (1) forces all those distances to be at least $q$. Under that hypothesis a path of the stated length is automatically geodesic. Nonnegative curvature on the steps suffices for the suffix test. For example a coupling of cost at most one between consecutive outgoing laws suffices.

*Proof.* All $e_i$ must vanish. Full support puts every successor on its assigned sphere. Consequently the sum of the $q$ outgoing masses is at most $T-a_x$. Average the $q$ scores. For an input-independent family of paths start at a maximum-weight root. $\square$

On $I(qd+1,d)$ take steps $d$. The last outgoing row is exactly $I(x)$ and the arcs are flat. Another class consists of arbitrary nonempty cyclic layers, at least $q+1$ of them, with all arcs to the next layer and no others. Every outgoing law on a layer is a unit distance from any law on the next. More generally these arguments do not require symmetry of the fibers or a transitive automorphism group.

**Quantitative version.** Use $P_{x_i}(v)=a_v/m_i$ on $O(x_i)$, $m_i=a(O(x_i))$, with any outgoing law when $m_i=0$. Let $b_*=\min_v(a_v+q a(O(v)))$. The assigned spheres have total mass at most $T-a_x$, so
$$
 T-b_*\ \ge\
 a_x-\frac1q\sum_{i<q}a_{x_i}
 +\frac1q\sum_{i<q}(a_{x_i}+q m_i-b_*)
 -\sum_{i<q}m_i U_i.                                                    \tag{19}
$$
Indeed each sphere contains at least $m_i(1-e_i)$ of its assigned row. For $a=\mathbf1$ the second sum divided by $q$ is $\sum_i(|O(x_i)|-\delta)$. Thus excess degree can pay for some transport loss. Neither the terminal equality nor the sign of the right side follows from girth alone.

**Closure under substitution.** Whenever a base and each fiber satisfy weighted CH, so does their substitution. In each fiber choose a vertex whose internal score is at most its fiber total. Apply the base assertion to those totals and use the complete joins. This extends either curvature criterion even to products whose uniform walk does not satisfy the common-$\rho$ hypothesis of Theorem 4.2.

## 6. Directed magnitude, its coefficients and the girth gap

Write $D_j(x,y)=[d(x,y)=j]$, so $D_0=I$, $D_1=A$. Put
$$
 Z(t)=\sum_{j\ge0}t^jD_j,\quad C=Z^{-1},\quad w=C\mathbf1,\quad
 u=C^\top\mathbf1,\quad M(t)=\operatorname{Mag}(D;t)=\mathbf1^\top C\mathbf1.
$$
The inverse exists over $\mathbb Z[[t]]$ and $\mathbb Q(t)$ since $Z(0)=I$. A real specialization requires a separate check. At a singular parameter one may still ask whether $Zw=\mathbf1$ and $Z^\top u=\mathbf1$ are consistent. When both are, all solutions have the same sum by $u^\top Zw$. A removable value of the rational function alone does not certify this.

The framework is [Leinster's magnitude of metric spaces](https://arxiv.org/abs/1012.5857) and [graph magnitude](https://arxiv.org/abs/1401.4623). The length grading fits [Leinster and Shulman's enriched magnitude homology](https://arxiv.org/abs/1711.00802). For the graph categorification see [Hepworth and Willerton](https://arxiv.org/abs/1505.04125), and for the directed link to path homology see [Asao](https://arxiv.org/abs/2201.08047) and [Hepworth and Roff](https://arxiv.org/abs/2404.06689).

### 6.1 What the first $q$ coefficients count

Write $C_j=[t^j]C$, $c_j=\mathbf1^\top C_j\mathbf1$. The exact recursion is
$$
 C_0=I,\qquad C_k=-\sum_{j=1}^k D_j C_{k-j},\qquad
 C_1=-A,\quad C_2=A^2-D_2.                                            \tag{20}
$$
Thus $c_0=n$, $c_1=-|E|$ and $c_2=\sum_v |I(v)|\,|O(v)|-\#\{(x,y):d(x,y)=2\}\ge0$. In particular the **matrix** score operator is $I+qZ'(0)=I-qC_1$. Replacing the matrix by its sum loses the individual degrees.

Expanding $\sum_{r\ge0}(-1)^r(Z-I)^r$ shows that $C_k(x,y)$ counts tuples $x=x_0,\ldots,x_r=y$ with consecutive entries distinct and total directed length $k$, with sign $(-1)^r$. The sum is finite at fixed $k$. These are the generators of length-$k$ magnitude chains. Deleting a vertex in the boundary retains only faces of unchanged length, so over a field $c_k$ is also their homological Euler characteristic. Path homology appears on the diagonal of the second page of the magnitude–path spectral sequence. This is distinct from identifying it with the entire first page.

Under (1), no such tuple of length $\le q$ repeats a vertex, by concatenating shortest realizations of the segment between repeats. In particular positive-length diagonal endpoint chain groups vanish through $q$. More precisely,
$$
 Z\circ Z^\top=I+O(t^{q+1}),\quad
 \det Z=1+O(t^{q+1}),\quad C_{xx}(t)=1+O(t^{q+1}),\quad
 C\circ C^\top=I+O(t^{q+1}).                                           \tag{21}
$$
Here $\circ$ denotes entrywise product and the estimates are formal. A nontrivial permutation in the determinant contains a cycle of cost at least $q+1$. The tuple expansion gives $\operatorname{ord}_t C_{xy}\ge d(x,y)$ off the diagonal. These prove (21) without inferring a corresponding scalar gap. For example $c_1$ generally survives.

### 6.2 All interval circulants

**Theorem 6.1.** Write $n-1=ad+b$, $0\le b<d$. Then
$$
 S_{n,d}(t)=1+d\sum_{j=1}^{a}t^j+b t^{a+1},\qquad
              M_{I(n,d)}(t)=\frac{n}{S_{n,d}(t)}.                       \tag{22}
$$
On $0<t<1$ the matrix is invertible and $w=u=\mathbf1/S_{n,d}$. In the tight case
$$
 M(t)=\frac{qd+1}{1+d(t+\cdots+t^q)}
     =\frac{(qd+1)(1-t)}{1+(d-1)t-dt^{q+1}},\qquad
 \frac{c_k}{n}=(-1)^k d(d-1)^{k-1}\quad(1\le k\le q),                  \tag{23}
$$
where the value for $k=1$ is $-d$.

*Proof.* The distance to forward residue $j$ is $\lceil j/d\rceil$. Both row and column sums are $S_{n,d}$. For real invertibility set $a_j=t^{\lceil j/d\rceil}$ for $0\le j<n$ and $F(z)=\sum a_j z^j$. The circulant eigenvalues are $F(\zeta)$ at the $n$th roots of unity, by the geometric eigenvectors. At $\zeta\ne1$,
$$
 (1-\zeta)F(\zeta)=\sum_{j=1}^{n-1}(a_{j-1}-a_j)(1-\zeta^j).
$$
Its real part is positive by monotonicity and the strict drop at $j=1$. At one the row sum is positive. Multiplying the tight denominator by $1-t$ proves (23) by formal expansion. $\square$

Here $M$ is strictly decreasing, $M(0)=n$, $M(1^-)=1$, and
$$
 -M'(1^-)=\frac{d\,a(a+1)/2+(a+1)b}{n}.
$$
The poles are precisely the zeros of $S_{n,d}$ with their multiplicities. For the tight graph with $d>1$ they lie strictly inside the unit circle. Indeed a root of $1+(d-1)t-dt^{q+1}$ of modulus $R\ge1$ gives $d R^{q+1}\le1+(d-1)R\le dR$, hence $R=1$ and equality forces $t=1$, which cancels. For $d=1$ the poles are the nonidentity $(q+1)$st roots of unity. Formal inversion and convergence on the full physical interval are different issues.

## 7. Exact magnitude under substitution

Use (15) for an arbitrary base $G$ and arbitrary nonempty fibers. Set $B_i=(t^{T_i(u,v)})$, $\mathcal B=\operatorname{diag}(B_i)$ in block notation, $U_{xi}=[x\in H_i]$, $F=Z_G-I$, and
$$
 w_i=B_i^{-1}\mathbf1,\quad u_i=B_i^{-\top}\mathbf1,\quad
 m_i=\mathbf1^\top w_i,\quad D_m=\operatorname{diag}(m_i).
$$
The $m_i$ are the magnitudes of the **capped** fiber metrics. Even an edgeless fiber of size $s$ in a directed $g$-cycle has $m_i=s/(1+(s-1)t^g)$.

**Theorem 7.1 (substitution).** With $L=I+D_m F$ and $m$ the column of the $m_i$, the full quantities are
$$
 \begin{aligned}
 Z&=\mathcal B+UFU^\top,\qquad \det Z=\Big(\prod_i\det B_i\Big)\det L,\\
 C&=\mathcal B^{-1}-\mathcal B^{-1}UF L^{-1}U^\top \mathcal B^{-1},\\
 \beta&=L^{-1}m,\qquad w|_{H_i}=(1-(F\beta)_i)w_i,\qquad M=\sum_i\beta_i .
 \end{aligned}                                                         \tag{24}
$$
The coweighting is given by transposition. Where every $m_i$ is nonzero, $M=\mathbf1^\top(D_m^{-1}+F)^{-1}\mathbf1$. Formula (24) needs no division by an individual magnitude.

*Proof.* Equation (15) gives the block matrix. Since $U^\top \mathcal B^{-1}U=D_m$, the determinant identity follows from $\det(I+XY)=\det(I+YX)$, and multiplication verifies the inverse. In the weighting equation set $\beta=U^\top w$. Block $i$ has right side $(1-(F\beta)_i)\mathbf1$ after moving the exterior terms. Summing inside each block gives $L\beta=m$. The identities hold formally and rationally. At a real parameter use the displayed inverses only when they exist, or check the full linear system separately. $\square$

For identical capped mass $m$ and a base of constant distance row sum $S_G$, this simplifies to $|G|m/(1+m(S_G-1))$. For a tight interval base of degree $d$ and tight interval fibers of degree $e$ at the same $q$, the cap is inactive. The resulting order is $(qd+1)(qe+1)$, the degree is $d(qe+1)+e$, and (23) holds with this larger degree. Thus an entire sequence of tight substitutions has the interval magnitude.

### 7.1 How much information does the scalar lose?

If two graphs are joined at a single vertex $o$ with no other cross arcs, magnitude is additive minus one. Every cross distance factors through $o$. Retain both weightings away from $o$ and put $w_o=w^{(1)}_o+w^{(2)}_o-1$. The other piece contributes exactly the amount needed in each row by the weighting equation at $o$. This proves the rational identity near zero.

Let $g=q+1$. Attach $g$ copies of $I(2q+1,2)$ to a directed $g$-cycle, identifying one vertex per copy with a cycle vertex. Use either a common root or all distinct roots. The two strongly connected graphs are $q$-free because a simple cycle stays in a piece. Their magnitudes agree as rational functions,
$$
 M_{C_g}+g(M_{I(2q+1,2)}-1),
$$
but their minimum outdegrees are respectively one and two. Even the entire scalar series does not determine the minimum degree or the quasimetric. This example leaves open inequalities using the degree as additional input.

## 8. From the inverse to weighted CH

### 8.1 A certificate using just $q$ coefficients

Let $p$ be a probability row and put
$$
 H(t)=p\left(I+\frac{t}{1-t}A\right)C(t),\qquad
 L_j=[t^j]\frac{p-H(t)}{1-t}.                                          \tag{25}
$$
These are signed rows. In particular $L_0=L_1=0$, $L_2=p(D_2-A)$, and the higher terms include earlier errors propagated by the inverse.

**Theorem 8.1 (finite coefficient criterion).** If $L_j\ge0$ entrywise for $2\le j\le q$, then $p$ certifies weighted CH. More precisely,
$$
 p\sum_{k=0}^q D_k-p(I+qA)=\sum_{j=2}^q L_jD_{q-j}.                     \tag{26}
$$
Thus the componentwise negative part of the right side bounds possible excess in the dual score above one.

*Proof.* Multiply (25) on the right by $Z$ before extracting degree $q$. The distance indicators $\sum_{k=0}^q D_k$ are entrywise at most one. $\square$

For constant column sums of every $D_j$, $p=\mathbf1^\top/n$ has $p Z=S(t)p$ and $p A=d p$, where $d$ is the common indegree. Then $M/n=1/S$ and the criterion is nonnegativity through $q$ of the coefficients of
$$
 \frac{1-(1+d\,t/(1-t))M(t)/n}{1-t}.
$$
For tight intervals these coefficients vanish. For the Cartesian square of a directed $(q+1)$-cycle the distances add, so $S=(1+\cdots+t^q)^2$ and this series equals $t^2/(1-t)$ through $q$. For independent cyclic layers of arbitrary sizes with more than $q$ layers, take equal mass per layer, uniform within it. The rows $pD_j=pA$ for $1\le j\le q$ make all the $L_j$ vanish. This version does not require regularity. The test is sufficient and can fail already in degree two if a column receives more first than second predecessors under the chosen row $p$.

An ordinary degree consequence comes directly from the **matrix** coefficient $C_2$. Suppose $C_2(x,v)=0$ at all off-diagonal nonarcs of a minimum-degree row $x$. By (20) no two outgoing arcs from $O(x)$ to the exterior have the same head. None returns to $x$. At most $\delta(\delta-1)/2$ arcs stay within $O(x)$ by orientation. Therefore
$$
                 n\ge1+\delta+\delta(\delta+1)/2.
$$
This proves (2) in its ordinary form when $\delta\ge2q-3$ under that local condition.

### 8.2 An inverse sign law and forced passage through a geodesic

Call $z$ an intermediate point of $x,v$ if it is distinct from both, the distance is finite and $d(x,v)=d(x,z)+d(z,v)$. Consider the following property.

> For every ordered pair, every intermediate point lies on **every** directed path between the endpoints.

This is stronger than uniqueness of geodesics. A longer bypass also violates it.

**Theorem 8.2 (separation and the inverse).** On a strongly connected graph of diameter $D_*$ the following are equivalent.

1. The stated passage property holds.
2. $C_{xv}(t)$ vanishes identically on all off-diagonal nonarcs.
3. For every sufficiently small positive $t$, $C(t)$ has nonpositive off-diagonal entries.
4. In each off-diagonal nonarc entry, the first nonzero coefficient through degree $D_*+1$, if present, is negative.

It also suffices that at **one** $t\in(0,1)$ the inverse have nonpositive off-diagonals and strictly negative entries on arcs. Strictness on arcs follows in this last test if $w>0$.

*Proof.* Put $a_r=-C_{xr}/C_{xx}$ for $r\ne x$ in a fixed row. Formally $C_{xx}(0)=1$. At a real parameter with the assumed signs $C_{xx}\ge1$ by $(CZ)_{xx}=1$. For every $v\ne x$,
$$
             t^{d(x,v)}=\sum_{r\ne x}a_r t^{d(r,v)}.
$$
For an intermediate $z$, subtract the equation for $z$ multiplied by $t^{d(z,v)}$. This gives
$$
        \sum_{r\ne x}a_r\left(t^{d(r,v)}-t^{d(r,z)+d(z,v)}\right)=0.      \tag{27}
$$
The brackets are nonnegative on $(0,1)$. When nonzero they have positive leading coefficient. Hence the one-parameter sign condition forces $d(r,v)=d(r,z)+d(z,v)$ for each successor $r$ of $x$. If $w_x>0$ then $\sum a_r<1$, so $a_v=0$ on an arc $x\to v$ would give $t\le t\sum a_r<t$. This proves the strictness assertion.

The same distance equality follows from condition 4. Each successor has $a_r=t+O(t^2)$ by (20). A nonzero bracket for such a successor contributes first in degree $1+d(r,v)\le D_*+1$. Every other summand visible by then has positive leading coefficient if nonzero, so cancellation at the earliest such degree is impossible. Propagate the distance equality along any path avoiding $z$. Until $z$ is reached the same equality forces $z$ to remain intermediate, since a successor equal to $v$ would give $0=d(v,z)+d(z,v)>0$. Thus 4 implies 1.

Conversely assume 1. For each $x$ solve
$$
       \sum_{r\in O(x)}a_r t^{d(r,z)}=t\qquad(z\in O(x)).
$$
The coefficient matrix has constant term $I$, so all $a_r=t+O(t^2)$. For any nonneighbor $v\ne x$ take the first step $z$ of a geodesic to $v$. Prefixing $x\to r$ to a shortest path from $r$ to $v$ gives a walk which must visit $z$, since a bypass walk could be shortened to a bypass path. Therefore $d(r,v)=d(r,z)+d(z,v)$ for every $r\in O(x)$. The equations extend to $v$. It follows that $(e_x^\top-\sum a_r e_r^\top)Z$ vanishes away from $x$ and has a unit with constant coefficient one at $x$. Divide by that unit to obtain row $x$ of $C$. This proves 2. Finally 2 implies 3 by the negative linear coefficients on arcs, and 3 implies 4 by the sign near zero. $\square$

The degree bound in this equivalence involves the diameter, which can be much greater than $q$. It does not turn the first $q$ terms into a general recognition algorithm for passage.

### 8.3 A weighted theorem from separation

**Theorem 8.3.** Every $q$-free graph with the passage property satisfies weighted CH. In particular each inverse condition in Theorem 8.2 is an all-$q$ sufficient condition on a strongly connected graph.

*Proof.* Passage is inherited by induced subgraphs. If an induced path between two vertices exists, every vertex of an ambient geodesic lies on that path. The geodesic is therefore available in the induced subgraph. Distances for reachable pairs are unchanged and each induced geodesic is ambient. Induct on order, restricting to a sink component if necessary. A singleton is immediate.

Let $x_0,\ldots,x_{g-1}$ be a shortest cycle, with indices modulo $g$. For each $i$ let $B_i$ consist of outside vertices for which **every** first entrance into the cycle is at $x_i$. These sets are disjoint by strong connectivity, and $O(B_i)\subseteq B_i\cup\{x_i\}$, where $O(S)$ is the union of the outgoing rows in $S$. Indeed any other first entrance from a successor gives one from its predecessor, erasing repetitions if needed.

If a cycle vertex $x_j$ points to an outside vertex $r$, its possible first entrances are confined to $\{x_j,x_{j+1}\}$. Otherwise prefixing $x_j\to r$ bypasses the mandatory point $x_{j+1}$ on a shortest cycle segment. Thus an outside vertex hit by two distinct cycle rows belongs to some $B_i$ and can be hit only by $x_{i-1}$ and $x_i$. No outside vertex is hit by three. There are no cycle chords by shortestness.

Choose $g$ rows as follows. If $B_i$ is empty choose $x_{i-1}$. Otherwise use induction inside $B_i$ to choose a row whose full score is at most $a(B_i)+q a_{x_i}$. Sum the resulting upper bounds.

* Each $x_i$ is charged at most $q$ by the choice for $i$ and at most one as a selected cycle tail.
* Each vertex of $B_i$ is charged once in $a(B_i)$. The row $x_{i-1}$ was replaced, so at most $x_i$ can charge it another $q$.
* Any other outside vertex is charged at most $q$.

The sum is at most $(q+1)T$. Some row costs at most $(q+1)T/g\le T$. $\square$

This argument allows a common successor of adjacent cycle vertices. For example take two directed cycles of length $g>q$ meeting only at $o$, and add a shortcut from the predecessor of $o$ on the first to the successor of $o$ on the second. On a simple route the only possible alternative to the shortcut between those two junctions is the original two-step segment. If both alternatives are available, the shorter one skips $o$ and all its intermediate points remain mandatory. If a route would visit $o$ twice without the shortcut, only the shortcut route is simple. Thus passage holds. In contrast, on the tight interval with $d\ge2$ there are distinct length-two geodesics to residue $d+1$, so the sign condition fails. The CH criteria in §§5 and 8 exploit different geometry.

## 9. What a positive weighting can certify

At every regular real parameter,
$$
                        M'(t)=-u(t)^\top Z'(t)w(t).                     \tag{28}
$$
This follows by differentiating $Zw=\mathbf1$. Positivity of both vectors gives strict decrease on a nontrivial strongly connected graph. For $n>1$ and $0<t<1/(2(n-1))$ both are strictly positive, since the maximum row and column sums of $Z-I$ are at most $(n-1)t<1/2$. The Neumann-series correction to the all-ones vector in either weighting equation has sup norm less than one. Thus positivity at some small scale holds for all graphs and supplies no girth test by itself.

**Proposition 9.1 (round-trip inequality).** Suppose $w\ge0$ and $p=w^\top/M$, or $u\ge0$ and $p=u^\top/M$. Write $\chi=\sum p_i^2$. On any $q$-free graph at such a regular $t\in(0,1)$,
$$
 \frac{1}{M}=pZp^\top\le
             \chi+\frac{t+t^q}{2}(1-\chi).                             \tag{29}
$$
For finite distances $i,j\ge1$ with $i+j\ge q+1$, the maximum of $t^i+t^j$ is $t+t^q$. Reduce the sum of the exponents to $q+1$ and use convexity on that segment. Infinite distances only decrease the bound. Pairing reverse entries now proves (29).

For $\chi<1$ one may invert this inequality to test the integer cutoff. Put $U=2(1/M-\chi)/(1-\chi)-t$. Then $U\le t^q$. If $H=H(p',a)>0$ from §5 for any averaging row $p'$ and $U>t^{1+\lfloor1/H\rfloor}$, it follows that $q\le\lfloor1/H\rfloor$, hence weighted CH at $a$. This can be weak because the pairwise maximization forgets the intermediate layers.

There is a useful endpoint version. If the weighting stays nonnegative on a left neighborhood of $1$ in a strongly connected graph, then $1\le M\le t^{-D_*}$ by the row equations. Every coordinate is bounded and rational, hence has a removable limit there. Let $p_*$ be the limiting normalized row. By the exact identity $1-1/M=\sum p_i p_j(1-t^{d(i,j)})$,
$$
 -M'(1^-)=\sum_{i,j}p_{*,i}p_{*,j}d(i,j)
          \ge \tfrac12(q+1)(1-\|p_*\|_2^2).                            \tag{30}
$$
The same proof works for a nonnegative coweighting. The tight intervals attain equality. When $p_*$ is stationary, (7) also gives $K(-M'(1^-))\le1$. This identifies precisely the moment shared by the two comparisons. Neither stationarity of $p_*$ nor its existence as a probability is automatic.

There is also a finite-scale comparison. For a nonnegative coweighting take $p=u^\top/M$, and let $\pi$ be stationary for a walk with $K>0$. Put $\lambda=\sum_x p_x\pi_x$. The column equations give $pZ\pi^\top=1/M$. Draw $X\sim p$ and $Y\sim\pi$ independently. By (7) their expected distance is at most $1/K$. Conditioning on unequal points and applying Jensen to the decreasing convex function $r\mapsto t^r$ gives
$$
             \frac1M\ge\lambda+(1-\lambda)t^{1/[K(1-\lambda)]}.
$$
Here $\lambda<1$ since a loopless stationary law cannot be a point mass. This argument uses the coweighting on the source side, precisely because (7) puts the stationary sample on the target side.

**Proposition 9.2 (one real coweighting).** In a strongly connected $q$-free graph suppose $u\ge0$, take $p=u^\top/M$, $D=D_*\ge q$, and set $b=(t+(q-1)t^D)/q$. Then
$$
 M\ \ge\ \frac{1}{b+(1-b)\min_v p_v}
 \quad\Longrightarrow\quad p(I+qA)\le\mathbf1^\top.                     \tag{31}
$$
Indeed the column equation bounds
$$
 \frac1M\ge p_v+t p(I(v))+t^D(1-p_v-p(I(v)))
 =b+(1-b)p_v+(t-t^D)\left(p(I(v))-\frac{1-p_v}{q}\right).
$$
This proves (31) since $t-t^D>0$. It also locates the loss. Every distance beyond one was priced at the diameter. For tight intervals with $q>2$ there are intermediate distances of strictly higher price and the test misses equality. A right weighting alone gives analogous **outgoing** inequalities for its own normalized vector. It does not produce the dual row in (31).

## 10. Interior poles and endpoint failures at every girth

### 10.1 Alternating sizes on a directed cycle

**Theorem 10.1.** Let $g>q$ be even. Replace the successive vertices of a directed $g$-cycle by independent sets of sizes $a+1,b+1$ alternately, with complete joins, where $a,b$ are positive integers. The graph has girth $g$. Put $S=1+\cdots+t^{g-1}$. Its per-vertex weights and magnitude are
$$
 w_{\rm even}=\frac{1-bt}{S(1-abt^2)},\qquad
 w_{\rm odd}=\frac{1-at}{S(1-abt^2)},\qquad
 M=\frac g2\,\frac{a+b+2-(2ab+a+b)t}{S(1-abt^2)}.                        \tag{32}
$$
Its full determinant is
$$
          (1-t^g)^{n-1}\big(1-(ab)^{g/2}t^g\big).                       \tag{33}
$$

*Proof.* Within a fiber different vertices are at distance $g$. Between fibers use the forward residue. Differences of rows within a fiber force constant weights there for $0<t<1$. Write $m_i$ for the size of block $i$. Its equation on per-vertex weights $v_i$ is
$$
 (1-t^g)v_i+\sum_{j=0}^{g-1}t^j m_{i+j}v_{i+j}=1.
$$
Subtract $t$ times the next equation and divide by $1-t^g$ to get $v_i+t(m_{i+1}-1)v_{i+1}=1/S$. Solving the two periodic equations gives (32). For (33), each within-block zero-sum direction contributes $1-t^g$. The cyclic row subtraction on the $g$ block equations has determinant $1-t^g$, and the reduced cyclic matrix has determinant $1-(ab)^{g/2}t^g$ by its two nonzero permutation terms. Combining the factors proves the formula. $\square$

For $(a,b)=(1,4)$ the even weights are negative for $1/4<t<1/2$. At $t=1/2$ the numerator in (32) before the factor $g/2$ is $1/2$, so the pole is genuine. In fact averaging any solution under shifts by two would solve $v_0+2v_1=1/S$, $v_1+v_0/2=1/S$, which is impossible. Magnitude tends to $+\infty$ from the left and $-\infty$ from the right. Its derivative is negative at zero and positive near the pole. In particular monotonicity fails even on the first regular interval.

For $(a,b)=(2,2)$ the same matrix singularity at $1/2$ is removable for the scalar magnitude. Both constant weightings with value $1/[S(1+2t)]$ still work there, by equal row and column sums. This distinguishes loss of invertibility from loss of the two weighting equations.

### 10.2 A subdivision identity

For a strongly connected simple loopless base $H$, replace each arc $e:u\to v$ by a private directed path of length $L\ge2$. Denote this graph by $H^{(L)}$ and put $g_e=1+d_H(v,u)$, $S_j(t)=1+\cdots+t^{j-1}$. The new girth is $L g(H)$, since any closed walk can be started at a core vertex and then projects in whole paths.

**Theorem 10.2.** One has
$$
 \begin{aligned}
 \det Z_{H^{(L)}}(t)
    &=\det Z_H(t^L)\prod_e(1-t^{L g_e})^{L-1},\\
 M_{H^{(L)}}(t)
    &= M_H(t^L)+\sum_e\sum_{j=1}^{L-1}\frac{1-t^j}{S_{L g_e}(t)} .
 \end{aligned}                                                         \tag{34}
$$

*Proof.* For an interior point $z$ of the path for $e$ and its successor $z'$, row $z$ minus $t$ times row $z'$ equals $(1-t^{Lg_e})e_z^\top$. Off the diagonal every path must start with that step. The shortest positive return through $z$ has length $Lg_e$. The simultaneous row operations have determinant one by ordering interiors along each path. The surviving core block is $Z_H(t^L)$. Also $w_z=1/S_{Lg_e}(t)$, and the unique-predecessor column calculation gives the same coweight. In core rows the column of the $j$th interior point equals $t^j$ times the column of its path's tail. Adding $t^j w_z$ to the corresponding core unknown therefore restores the base weighting. Summing the differences proves (34). $\square$

Thus the correction tends to zero at $1$ and no interior singularities arise except those pulled back from the base. Two small bases suffice to show the range of endpoint behavior.

**Finite limit different from one.** Join a three-point independent set to a clique of order three in both directions, with the clique bidirected. In the variables of total weight on the two parts the quotient matrix is
$$
 \begin{pmatrix}(1+2s^2)/3&s\\s&(1+2s)/3\end{pmatrix}.
$$
Its determinant is $(1-s)^2(1+4s)/9$, and the two types of zero-sum directions have eigenvalues $1-s^2,1-s$. Solving gives $M_H(s)=6/(1+4s)$. For every $2L>q$ with $L\ge2$, (34) gives a $q$-free example regular throughout $(0,1)$ with limit $6/5$.

**Divergence without an interior singularity.** On nine vertices form a missing-arc matrix $B$ from two disjoint bidirected triangles $A,C$, four distinct arcs from $C$ to $A$, one more vertex pointing to one member of $A$, and two isolates. Take $H$ to be its loopless directed complement. The isolates give two-step detours for all missing arcs. Hence
$$
 Z_H=sJ+(1-s)(I-sB).
$$
Put $d=1-2s$. The row solution of $(I-sB)x=\mathbf1$ on $A$ is $1/d$ per vertex, the sum on $C$ is $(3+4s/d)/d$, and the other three entries sum to $3+s/d$. Therefore
$$
 R=\mathbf1^\top(I-sB)^{-1}\mathbf1
   =3+(6+s)/d+4s/d^2=(1-s)(9-10s)/d^2.
$$
The block triangular determinant is $\det(I-sB)=d^2(1+s)^4$. The rank-one determinant identity and direct substitution in the weighting equation give
$$
 \det Z_H=(1-s)^{10}(1+s)^4(1+6s),\qquad
 M_H=\frac{R}{1-s+sR}=\frac{9-10s}{(1-s)(1+6s)}.
$$
These rational identities extend across the auxiliary denominator $d=0$. Taking $2L>q$ as above produces strongly connected $q$-free graphs regular on the entire open interval, yet
$$
                  M_{H^{(L)}}(t)\sim-\frac{1}{7L(1-t)}.
$$
Thus even the absence of positive interior poles does not justify replacing $Z(1)=J$ by a limiting inverse or assuming a limiting mass of one.

## 11. Reproduction and scope

The companion [verify_astra_datg7.py](verify_astra_datg7.py) is standalone and uses only the Python standard library. From the repository root run

```bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg7_directed_ricci_curvature_and_magnitude_allq/verify_astra_datg7.py
```

The transport code clears rational denominators and solves uncapacitated transshipment by successive shortest augmenting paths. Bellman–Ford handles the negative arc in (4). Every invocation checks flow balance, nonnegativity, all dual inequalities, complementary slackness and equality of the two objective values. In the infinitesimal program it also checks the saturated equality. No difference quotient is taken. For (16) a dummy vertex accepts exports at cost $L$ and supplies imports at cost zero. Shortcuts within the capped metric show that its transshipment value equals $Lb$ minus the maximum saving. Thus the full graph and the reduced formula can be compared without enumerating couplings.

The linear algebra uses pivoted rational Gauss–Jordan elimination. The integer coefficient recursion (20) is checked against the first two explicit coefficients, the diagonal gap and Jacobi's determinant recurrence. Singular cases use exact null vectors or directly exhibited weightings. The checks below are finite regression tests of the proofs.

| Part | Exact checks in the recorded run |
|---|---|
| Tight curvature | All 405 nonzero offsets over $2\le q\le7$, $1\le d\le5$. Five move probabilities per offset, including the breakpoint, and a separate saturated dual |
| Substitution | Six transport examples with 120 cross-fiber costs and internal pairs. Six matrix comparisons of the determinant, weighting and full inverse, including unreachable points |
| Comparison | Binary Cayley graphs for $3\le m\le7$, two chains of lengths 11 and 14 on enlarged cores, stationary weighted bouquets, and signed path estimates |
| Magnitude | 30 interval evaluations, 14 scalar coefficient tests, 12 vector identities, four inverse sign comparisons and three pairs of one-point unions |
| Real axis | 15 alternating cases including singular systems, eight evaluations of the two endpoint bases, three full subdivision identities, and 14 real comparison tests |
| Weighted passage | 14 recursive dual certificates on two cycles sharing a root, with and without the extra shortcut |

The run certified **2,421** ordinary transport programs, **3,321** infinitesimal programs and **30** auxiliary packing programs. It exited zero with warnings treated as errors. External measurement gave **16,192 KiB** peak resident memory and **20.87 seconds** elapsed on the workspace machine. Time and memory are run-specific. The script also checks the 600,000,000-byte peak limit. No bytecode cache was created.

### What remains open here

The mean comparison controls the distance to a stationary *target*. Theorem 3.2 rules out replacing that target by the worst vertex at a cost depending only on the curvature floor. Equation (14) rules out using the stationary arc mean in (8). In the opposite direction, Theorem 5.1 still needs a lower bound for transport contraction compared with incidence, and Theorem 5.2 needs a path whose outward mass reaches sufficiently distant spheres. Equation (11) explains why an arbitrary outgoing kernel can fail both expectations.

For magnitude, the cancellation in (21) occurs at marked endpoints. The scalar evaluation cannot recover those marks, and a determinant with an arbitrarily long initial gap can still vanish on the positive real axis. Theorem 8.3 uses a sign pattern of the entire inverse. The shorter test (26) requires only degree $q$ but has a signed remainder. A specific remaining problem is to control the negative entries of that remainder by the unused column capacity $\mathbf1^\top-p\sum_{k=0}^q D_k$ for a geometrically chosen $p$. By (26) this would prove the dual inequality. Without a mechanism selecting and controlling $p$, this last reformulation is equivalent to the missing certificate. No unrestricted CH conclusion follows from the computations.
