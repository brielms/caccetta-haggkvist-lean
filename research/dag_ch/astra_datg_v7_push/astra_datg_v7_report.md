# DATG v7 · Incoming mass on Hall cuts and a positive coffee-drop example

**OPEN — unrestricted CH(3).** The proofs use the specified DATG foundations. The [standalone lab](astra_datg_v7_lab.py) checks rational inequalities and finite witnesses. No Lean check is claimed.

| Status | Result |
|---|---|
| **PROVED** | Every nonempty finite triangle-free oriented graph satisfies $v(A)<0.34247$, $v(I+3A)<1.02741$ and $\min d^+<0.34247n-1/3$. The proof uses no greedy cover, flag algebra or SDP. |
| **PROVED** | On a least-order weighted counterexample, $\delta<0.023$. A bound on the **number** of vertices in a cut uses both products of the full coupling. |
| **BARRIER — L05 refuted** | A prime 1,587-vertex graph has positive bilateral equalizers, positive slope and $\Phi_1=1/1587$. The same graph has $\Phi_{999/1000}>0.00058$. It is unsaturated with negative excess. |
| **PROVED** | For tight interval outer graphs with regular blocks of value at most one, a nonnegative full coupling at negative excess forces exactly one doubled independent label and all other labels single. This condition is also sufficient, and a pair of twin corners passes unsigned L01 strictly. |
| **OPEN** | The $0.342$ target, the best possible cut bound, L05 under positive-excess minimality, and unsigned L01 on arbitrary full couplings. |

The all-order gain over $0.342701893$ is $0.000231893$. The argument tolerates a budget of $0.000907$ versus $3.4\cdot10^{-9}$ in v6. At $0.342$ the required budget is already above $0.00274$. The numerical target $0.34189$ in the question is used only as a comparison.

## Interfaces from v6

Write $v(M)=\max_{x\in\Delta}\min_i(Mx)_i$, $G=J-I-A-A^T$. Use $O_i,I_i,G_i$ for out-neighbors, in-neighbors and gaps. For a set, $O(S),I(S)$ are unions. Put $Y_i(S)=G_i\cap O(S)$ and $D_i(b,d)=\max_{S\subseteq O_i}[b(S)-d(Y_i(S))]$. By orientation and triangle exclusion $O(S)\subseteq O_i\cup Y_i(S)$ for $S\subseteq O_i$. Integrals and set sizes use the law $x$ unless specified. The notation $\#S$ denotes cardinality.

We use [v6](../astra_datg_v6_coffee_drop/astra_datg_v6_report.md) §§1–3 as given. The complex gives, for arbitrary nonnegative dimensions,
$$
 a^TAb+d^TAc-a^TGd-b^TGc
 \le \sum_i a_iD_i(b,d)+\sum_i d_iD_i(c,a).
$$
For a law $x$ put $q=A^Tx$, $g=Gx$. For **arbitrary nonnegative** $b$ there is a random $(i,S)$ with $i\sim x$, $S\subseteq O_i$ and
$$
 F_j=\Pr(j\in S)\ge q_j-(Gb)_j,\qquad
 H_j=\Pr(j\in Y_i(S))\le g_j-(Ab)_j+D_j(b,x).
$$
Indeed substitute $d=x$ above. The second Hall sum is the maximum of $c\cdot F-a\cdot H$ over conditional row laws. Finite minimax with the nonnegative pair $(a,c)$ of combined mass one gives both inequalities. The law $x$ can be replaced throughout by any law, including the dual law. Taking $b=\theta x$ and summing the marginals at the reference slope $\beta$ gives, for $Ax=\alpha\mathbf1$,
$$
 \mathbb E[|Y|-\beta s]+\int w+\beta\int u+(1+\beta\theta)\|x\|^2
 =P(\alpha)-(\theta-\beta)f(\alpha)+\int D_i(\theta x,x)
$$
where $s=|S|$, $\beta=1-\alpha$, $P(\alpha)=2-8\alpha+7\alpha^2-2\alpha^3$, $f(\alpha)=\alpha-\beta(1-2\alpha)$, and $u,w$ are the two nonnegative marginal slacks at $\theta$. At $\theta<\beta$ the scalar allowance increases near our threshold under the v6 expansion hypothesis, since the deficit is then zero at both slopes. At $\theta>\beta$ a gain in that allowance requires controlling the actual deficit term relative to $(\theta-\beta)f$. This establishes no optimality of $\beta$. Reversal gives the same conclusions for $p$ in the reversed graph. The all-order proof below uses the primal direction. The least-order proof uses both products of the coupling.

**PROVED — mixed-law budget.** For $Ax=A^Tp=\alpha\mathbf1$ let $\xi=x^TAp$, $r=x^Tp$. With $(a,\beta x,c,p)$ the same minimax produces rows drawn from $p$, $F\ge\alpha\mathbf1-\beta Gx$ and $H\le Gp-\beta\alpha\mathbf1+D(\beta x,p)$. Write the slacks as $u,w$. Summing with $x$ gives
$$
 \mathbb E_{i\sim p}\big[x(Y)-\beta x(S)\big]+x^Tw+\beta x^Tu+r+\beta^2\|x\|^2
 =P(\alpha)+\alpha-\xi+x^TD(\beta x,p).
$$
Indeed $x^TGp=1-r-\alpha-\xi$. The reversed calculation swaps $x,p$ and keeps the same $\xi$. The price here is exactly
$$
 D_i(\beta x,p)=\max_{S\subseteq O_i}\big[(x-p)(Y_i(S))-d_S\big]
 \le\sum_{j\in G_i}(x_j-p_j)_+ ,
 \qquad d_S=x(Y_i(S))-\beta x(S)\ge0
$$
under the primal expansion hypothesis. The two prices do not cancel by reversal. No advantage over the primal certificate is claimed for this mixed estimate.

## PROVED — an all-order bound without a greedy cover

The key is to sample an incidence between a vertex and a cut containing it. Missing arcs bound the amount of output that can return to this cut. This controls both the incoming mass of its vertices and the sizes of low-slack cuts they can themselves choose. Completing a square then sums over incidences without charging for a minimum cut size.

Suppose there is a graph with $v(A)\ge a=.3424699$, and take one of least order among both orientations. By the v6 support and expansion results, $Ax=\alpha\mathbf1$ with $x>0$, $\alpha=v(A)$, all proper induced games have value below $a$, and $|Y_i(S)|\ge\beta|S|$. In particular every nonempty proper subset $W$ contains a vertex with output into $W$ of mass at most $\alpha|W|$. Use $\alpha\in[a,.342702]=[a,\bar a]$, $\beta=1-\alpha$, and the v6 cuts at $\theta=\beta$. The upper endpoint follows already from the v5 cubic. In this section $A$ in scalar expressions will also denote the local number $\alpha-z$ when a cut is fixed. Write $q_i=x(I_i)$, $g_i=\beta-q_i-x_i$, $F_i=\Pr(i\in S)$, $u_i=F_i-q_i+\beta g_i$, $X=\sum x_i^2$, $U=\int u$. Thus $0\le F_i\le q_i\le\beta^2$ and
$$
 \mathbb E s=f(\alpha)+\beta X+U,\qquad f(\alpha)=\alpha-\beta(1-2\alpha),\qquad
 \mathbb E d+\beta U+(1+\beta^2)X\le P(\alpha)<p=.000907 .
$$
Here $s=|S|$, $d=|Y|-\beta s$, $E=(O_{\rm root}\setminus S)\cup Y$, $e=|E|=\alpha(1-s)+d$, and $O(S)\subseteq S\cup E$. The pointwise cap on $q_i$ follows from $0\le H_i\le g_i-\beta\alpha$, and $F_i\le q_i$ follows from $S\subseteq O_{\rm root}$. Integrals use $x$-mass. Here $P$ is decreasing on the indicated interval. A second cut $T$ from row $i$ is drawn independently conditional on $i$ and has size $t$ and slack $d_T$. Below, integrals of quantities involving $T$ average over that draw too.

Put $z=d/s$ for $s>0$ and $z=0$ otherwise. Empty cuts contribute zero to all integrals over $S$ and require no division. First assume $s>0$ and $0\le z<.08$ and put $A=\alpha-z$. Write $r_i=|E\setminus O_i|$ for $i\in S$. Then $|O_i\cap S|=As+r_i$. For $s>0$ the v6 estimate before rounding, with its nonpositive norm term dropped, gives
$$
 M=\int_S r_i\le s^2\left[z+\frac{P(\alpha)+2z}{2\beta(1+\beta)}\right]\le M_0s^2,\qquad M_0=.46p+1.92z .
$$

### How much of the exterior can return to the cut?

Let $B_\lambda=\{j\in E: |O_j\cap S|>\lambda\}$, $B=B_0$, $R=\int_E |O_j\cap S|$. For $j\in B$ set $W=O_j\cap S$. By minimality, some $v\in W$ sends at most $\alpha |W|$ into $W$. All of $W$ and $O_v\cap S$ miss $j$, by orientation and triangle exclusion. Consequently $|S\setminus I_j|\ge As+\beta |W|$. Thus
$$
 M\ge As |B|+\beta R,\qquad |B|\le r s,\qquad r=M_0/A .
$$
Define $K=\inf_{\lambda\ge0}(\lambda+\beta|B_\lambda|)$. Since $R=\int_0^\infty|B_\lambda|\,d\lambda$, integrating $(K-\lambda)_+/\beta$ gives
$$
 M\ge As K/\beta+K^2/2,\qquad K\le s K_0,\qquad
 K_0=\sqrt{(A/\beta)^2+2M_0}-A/\beta.
$$

Write $b=|B|$, $r'_i=|(E\setminus B)\setminus O_i|$, $M'=\int_S r'_i$. In fact both lower bounds on $M$ above hold for $M-M'$ alone, since they count only columns in $B$.

### Incoming mass on a cut

For $i\in S$ put $E_i=(E\cap O_i)\setminus B$ and $C_0=V\setminus(S\cup E)$. If $E_i$ is nonempty, some $j\in E_i$ sends at most $\alpha |E_i|$ there. It sends nothing into $S$ or $I_i$, so at least $\alpha(1-e)-\beta(r'_i+b)$ of its output lies in $C_0\setminus I_i$. Indeed the output into $E$ is at most $\alpha|E_i|+(e-|E_i|)$ and $e-|E_i|=r'_i+b$. This gives
$$
 |I_i\cap C_0|\le \beta(1-e)-s+\beta(r'_i+b).
$$
For empty $E_i$ add $As$ on the right. This suffices by $r'_i+b=e$ and $\alpha-e=As$. Such rows have mass at most $M'/(e-b)\le M'/[s(1-A-r)]$, since $s\le\alpha$. The contribution to $\int_S q$ from within $S$ equals $As^2+M$, and the contribution from $E$ equals $R$. Use
$$
 R+\beta sb\le\beta(M-M')/A,\qquad
 \beta+\frac A{1-A-r}\le\frac\beta A .
$$
The first follows by multiplying $M-M'\ge Asb+\beta R$ by $\beta/A$ and using $A\le\beta^2$. The lab checks the second and the positive denominator over $0\le z\le.08$. Combining gives
$$
 \int_S q\le\beta^2s+(Q-\beta^2)s^2,
\qquad Q=\min\{\beta^2,-(1+\beta)z+M_0+\beta r\}.
$$

### Nesting a second cut

Fix $i\in S$, $T\subseteq O_i$, and let $v=|T\cap S|$. Apply Hall expansion to $T\cap S$. At least $\beta v-r_i$ of its covered gaps of $i$ are in $S$, because those outside $S$ lie in $E\setminus O_i$. Also $|(O_i\setminus T)\cap S|=As+r_i-v$. Hence $|E_T\cap S|\ge As-\alpha v$.

If $T\subseteq S\cup B$, then $t\le As+r_i+|B\cap O_i|=As+b+r'_i$. Otherwise for every $\lambda\ge0$ the set $W=T\cap(E\setminus B_\lambda)$ is nonempty. Take a vertex of $W$ sending at most $\alpha |W|$ there. Its output in $S$ is at most $\lambda$ and all output lies in $T\cup E_T$. Writing $b'=|T\cap B_\lambda|$ gives
$$
 \alpha\le\alpha(t-v-b')+b'+\lambda+\alpha(1-t)+d_T-(As-\alpha v),
$$
so $d_T\ge As-K$. Put $k=16$, $y=(t-kd_T)_+$. The two cases give
$$
 y\le r'_i+\max\{As+b,\alpha-k(As-K)\}.
$$
The positive part is absorbed by the first entry. On integrating, $sb+M'\le M/A\le rs^2$. Also $kKs+M'\le kK_0s^2$, because with $u=K/s\le K_0$ the upper bound $ku+M_0-Au/\beta-u^2/2$ is increasing up to $K_0$ and equals $kK_0$ there. The lab checks $k\ge A/\beta+K_0$. Thus using also $y\le\alpha$,
$$
 \int_S y\le sV,\qquad V=\max\{s(A+r),\alpha-sk(A-K_0)_+\}.
$$
For $z\ge .08$ or $s=0$ use $Q=\beta^2$ and $V=\alpha$.

### Cauchy on incoming cut incidences

Put $m=.348$, $h=m-y$, $\eta_i=\beta x_i+u_i$. Since $F=(1+\beta)q-\beta^2+\eta$,
$$
 \int_S F\le sD+\int_S\eta,\qquad
 D=\beta^3+(1+\beta)(Q-\beta^2)s.
$$
For any choice of numbers $w_S\in[0,5]$ depending on the first cut,
$$
 \int h^2\ge\mathbb E_S\left[2w_S\int_S h-w_S^2\int_S F\right].
$$
Indeed, for $F_i>0$ use $2w_S h-w_S^2F_i\le h^2/F_i$ and average over first cuts containing $i$. These have probability $F_i$. Rows with $F_i=0$ contribute nothing to the right. The draws of $T$ are conditionally independent of that first cut. Since $\mathbb E_S\int_S\eta=\int F\eta\le\beta^2(\beta X+U)$, this proves
$$
 0\le\mathbb E\left[(m-s(1-kz)_+)^2-2w_Ss(m-V)+w_S^2sD\right]+25\beta^2(\beta X+U).
$$

Take $L=-1.097$, $C=17.5$, $H=.1322$. For every $0\le s\le\alpha$, $z\ge0$, there exists $0\le w\le5$ with
$$
 (m-s(1-kz)_+)^2-2ws(m-V)+w^2sD\le H+Ls+Czs .
$$
For $z\ge.08$ use $w=0$ since $L+.08C>0$ and $H>m^2$. On $[0,.08]$ the lab proves this by 222 adaptive rational rectangles in $(z,s)$. The check proceeds as follows. On a rectangle $[z_0,z_1]\times[v_0,v_1]$, use directed endpoint arithmetic on $\alpha\in[a,\bar a]$, $A$, $M_0$ and $r$. An upper bound on $K_0$ follows from the lower endpoint of $A/\beta$ and the upper endpoint of $M_0$, rounding the square root upward with integer square root. Bound $D$ above by $\bar\beta^3+qs$ with $\bar\beta=1-a$ using the upper bound on $Q$ and lower bounds on $\beta^2,1+\beta$, capping $q$ at zero. Bound $(m-s(1-kz)_+)^2$ above by using $z_1$, since $m>\bar a$. For each branch of $V$, bound $m-V$ below by an affine function $r_0+t_0s$. On that branch choose a fixed rational $w$ by clipping $(r_0+t_0v)/(\bar\beta^3+qv)$ at the midpoint $v$ of the $s$ interval to $[0,5]$ (use 5 if the denominator is nonpositive). Test the resulting upper quadratic at both endpoints and the vertex if concave and interior, using $z_0$ in $-Czs$. Bisect until both branches pass, with all denominators and auxiliary conditions checked. Different $w$ for the two branches are allowed because the actual larger branch is known once the first cut is fixed.

Finally $f$ is increasing, and the coefficients of $U,X$ after substitution of $\mathbb E s$ are bounded respectively by $C\beta,C(1+\beta^2)$, checked in the lab. Thus
$$
 0\le H+L\mathbb E s+C\mathbb E d+25\beta^2(\beta X+U)
 \le H+Lf(a)+Cp < -.0003607 .
$$
This contradiction proves $v(A)<a<.34247$ for every order.

**Lean notes.** All averaging is finite. Replace the layer integral by a sum over sorted distinct values of $|O_j\cap S|$ and zero, integrating the affine lower bound on each interval up to $K$. $K_0$ can be eliminated in favor of the quadratic inequality for $K/s$ and a rational upper certificate on each rectangle. The incidence step needs only a square and a finite sum with the zero-$F_i$ case split off. Export the subdivision tree with a weight for each leaf and branch. Quadratic maxima can be discharged by completion of a square.

### PROVED — weighted and degree consequences

Use the v6 circulant substitution with block size $3k+1$ and steps $1,\ldots,k$. For any law $x$ its block-uniform lift has row outputs $(Ax)_i+kx_i/(3k+1)$. Taking the limit in the bound on the minimum gives $v(I+3A)\le3a<1.02741$. The uniform law gives $\min d^+<0.34247n-1/3$.

### BARRIER — the integrated cut inequalities stop above .342

The following atomless model at $\alpha=.34218$ satisfies both incidence marginals, the exact global budget, the recursive upper bound on missing mass, the conditional bound on $\int_S q$, and the integrated nesting bound on $\int_S(t-kd_T)_+$ **simultaneously for every $k\ge0$**. Here the two marginal inequalities refer to the reference slope $\beta=1-\alpha$. In particular no choice of incidence weights in the preceding Cauchy argument can force $.342$ from these projected inequalities alone. This is a relaxation. It supplies no common digraph realizing $S\subseteq O_i$, $Y=G_i\cap O(S)$, the missing arcs, or pointwise nesting. The sharp limit with those constraints remains **OPEN**.

Use two disjoint circles with total masses $\lambda_1,\lambda_2$ and uniform angular coordinates. Put
$$
 (s_1,s_2)=(.219,.018),\quad
 \lambda_1=\frac{f(\alpha)-s_2}{s_1-s_2},\qquad\lambda_2=1-\lambda_1,\qquad
 z_1=.0152,\quad z_2=\frac{P(\alpha)-\lambda_1s_1z_1}{\lambda_2s_2}.
$$
A row of type $i$ selects mass $s_i$ split in proportions $(\rho_i,1-\rho_i)$ between the two circles, with $\rho_1=.391$ and $\rho_2=1$. These are intervals starting at the row's angular coordinate. Thus $F_j$ equals the mean selected mass in circle $j$ divided by $\lambda_j$. Set
$$
 q_j=(F_j+\beta^2)/(1+\beta),\quad g_j=\beta-q_j,\quad H_j=\beta^2-q_j .
$$
Here the squared atom term is zero. The type averages obey $\bar q=\alpha$ and $\bar H=\bar y$ for $y_i=s_i(\beta+z_i)$. Immediately after each selection interval place a disjoint coverage interval of mass $y_i\lambda_j H_j/\bar y$ in circle $j$. The lab checks that both intervals fit. One can take all selection intervals open at their start and closed at their end. Rotation gives the stated $H$, both marginal constraints are equalities, and the mean slack is $P(\alpha)$.

For the projected missing-mass data use $(\kappa_1,\kappa_2)=(.0572,.0549)$. In row $i$ write $s=s_i$, $A=\alpha-z_i$, $\kappa=\kappa_i$. Assign tail masses $|B_\xi|=(s\kappa-\xi)_+/\beta$ and $M'=0$, so $K=s\kappa$ and
$$
 M/s^2=\mu=A\kappa/\beta+\kappa^2/2
 < z_i+\frac{P(\alpha)+2z_i}{2\beta(1+\beta)} .
$$
Denote the mean over a selected target by $[v]_i=\rho_i v_1+(1-\rho_i)v_2$. The lab checks two stronger inequalities before the final bounds on returning columns. In the incoming estimate, $R/s^2=\kappa^2/(2\beta)$ and $\beta |B|/s=\kappa$. The two inequalities are
$$
 [q]_i\le\beta^2+\left[-(1+\beta)z_i+\mu+\kappa+\frac{\kappa^2}{2\beta}-\beta^2\right]s,
\quad
 [s_j(1-kz_j)_+]_i\le\max\{U,\alpha-ks(A-\kappa)\},\qquad U=s(A+\kappa/\beta).
$$
For the second inequality it suffices to check $k=0$ and $k=(\alpha-U)/(s(A-\kappa))$. The left side is convex up to the crossing and nonincreasing thereafter. All comparisons use rationals.

## PROVED — a coupling bound on cut cardinality and a minimal-CE ceiling of $0.023$

The notation resets here. Suppose a least-order weighted counterexample exists with $B=I+3A$, normalized laws $Bx=B^Tp=(1+\delta)\mathbf1$, and coupling $\Pi\ge0$ satisfying $B\Pi=\mathbf1p^T+\delta I$, $\Pi B=x\mathbf1^T+\delta I$. We use v6's $x_i>\delta/2$ and $\delta<0.023881$. Put
$$
 m=\delta/2,\quad z_i=x_i-m,\quad h=\int z=\|x\|_2^2-m,\quad
 L=(1+m)/3,\quad C=1-m-L,\quad \eta=m/(1+m),\quad \gamma=2/3+\eta .
$$
Here $\int f=\sum_j x_j f_j$ and $|S|=x(S)$. Write $d_i=|O_i|=L-z_i/3$, $q_i=|I_i|$, $g_i=|G_i|=C-q_i-2z_i/3$. The two-free-vector argument with $(a,\gamma x,c,x)$ applies since $|Y_i(T)|\ge 2|T|/3+x_i/3\ge\gamma|T|$ on nonempty cuts. It gives the same random cuts with
$$
 F_i=q_i-\gamma g_i+u_i,\qquad H_i=g_i-\gamma d_i-w_i,\qquad u_i,w_i\ge0 .
$$
Indeed the two coefficient vectors tested by the free $c,a$ are $q-\gamma g,\gamma d-g$. For one pair $(i,T)$ put $t=|T|$, $Y=Y_i(T)$, $y=|Y|$, $l=y-\gamma t$, and $d=y-2t/3-x_i/3$ for nonempty $T$, with $d=0$ otherwise. On nonempty cuts
$$
 l=d+z_i/3+\eta(L-t).
$$
Call a draw active if $T\ne\varnothing$. Let $a_i=\Pr(T\ne\varnothing\mid i)$, $a=\int a_i$, $Z=\int a_i z_i$, $b=\mathbb E t$. Summing the marginal equations gives
$$
 D:=\mathbb E l+\int w+\gamma\int u
 =\frac{(1-\gamma)^2(1-m-h)-2(1+\gamma+\gamma^2)\delta}{3},
 \qquad b=L-\gamma(1-m-2L)-(1-\gamma)h/3+\int u .
$$
In particular $Z\le3D$, $La-b\le D/\eta$.

### Recursion in a cut

Set $E=(O_i\setminus T)\cup Y$, $r_v=|E\setminus O_v|$ on $T$, $M=\sum_{v\in T}x_v r_v$. For nonempty $T$ the internal score is
$$
 x_v+3|O_v\cap T|=t-3d+3r_v.
$$
For nonempty $S\subseteq O_v\cap T$, minimality supplies $j\in S$ with $x_j+3|O_j\cap S|\le |S|$. Its other output in $T$ is contained in $((O_v\cap T)\setminus S)\cup(Y_v(S)\cap T)$. Subtracting the scores gives
$$
 |Y_v(S)\cap T|\ge 2|S|/3+x_v/3+r_j-r_v.
$$
Thus each internal Hall deficit at $2/3$ is at most $(r_v-x_v/3)_+$. Apply the scalar complex on $T$ with unnormalized law $x|_T$ and multiplier $2/3$. With $J=t^2-\sum_{v\in T}x_v^2$ the internal arc mass is $J/3-td+M$, whence
$$
 \frac{38}{9}(J/3-td+M)-\frac{13}{9}J
 \le 2\sum_{v\in T}x_v(r_v-x_v/3)_+ .
$$
Consequently
$$
 M\le J/60+19td/10-\frac9{10}\sum_{v\in T} x_v\min(r_v,x_v/3).
$$
This also holds for an empty cut.

### The coupling counts vertices

For each $k\in T$, row $i$ of $B\Pi$ gives $3\Pi(O_i,k)\le p_k$. Row $k$ gives $p_k+\delta$ and $O_k\subseteq O_i\cup Y$ with $k\in O_i$. Hence $3\Pi(Y,k)\ge\delta$. For every $j\in Y$, summing column $j$ of $\Pi B$ over rows in $Y$ gives
$$
 \delta\,\#(T\cap I_j)\le3\Pi(Y,T\cap I_j)\le y+\delta .
$$
Multiply by $x_j$ and sum. The missed mass is bounded using $x_k\ge\delta/2$, giving
$$
 y(\delta\,\#T-y-\delta)\le\delta\sum_{k\in T}r_k\le 2M .
$$
As $y\ge2t/3$, on a nonempty cut
$$
 \delta\,\#T\le\tfrac{43}{60}t+\delta+x_i/3+\tfrac{67}{10}d
 \le (43/60+7\eta)t+7l ,
$$
where $\delta+m/3=7\eta L$. The last bound holds also on empty cuts. In particular the dimension vector $b'_j=(79/140)x_j+\delta/7$ is Hall-feasible at every root, since $y\ge(79/140)t+\delta\,\#T/7$. Averaging yields
$$
 \int F_i\frac{z_i}{x_i}=b-m\mathbb E\#T
 \ge (1-43/120-7\eta/2)b-7D/2 .
$$

### Incoming mass on a weighted cut

Put $\lambda=1+\delta$, $Q=1-5\lambda/9$. We claim that
$$
 \int_T q\le Qt-.374t^2+8td-\tfrac13\int_T x .
$$
Indeed $q_i\le1-(1+\gamma)d_i-x_i\le Q-x_i/3$, enough for $t=0$ or $z=d/t\ge.04675$. Otherwise put
$$
 A=1/3-z,\quad M_0=1/60+19z/10,\quad r=M_0/A,\quad e=|E|=\lambda/3-At .
$$
We have $M\le M_0t^2$. Let $B'$ consist of $j\in E$ with $W=O_j\cap T$ nonempty, and put $R=\int_E|O_j\cap T|$. For $j\in B'$ some $v\in W$ satisfies $x_v+3|O_v\cap W|\le|W|$. Since $|O_v\cap T|=At-x_v/3+r_v$, the union of $W$ and $O_v\cap T$ has mass at least $At+2|W|/3$. This union misses $I_j$ by orientation and triangle exclusion. Hence
$$
 M\ge At|B'|+2R/3,\qquad |B'|\le rt,\qquad R+2t|B'|/3\le2M/(3A),
$$
using $A\le4/9$ in the last inequality.

For $i\in T$ let $E_i=(E\cap O_i)\setminus B'$ and $C_0=V\setminus(T\cup E)$. If $E_i\ne\varnothing$, some $j\in E_i$ satisfies $x_j+3|O_j\cap E_i|\le |E_i|$. It sends nothing into $T$ or $I_i$, hence at least $\lambda/3-e/3-2(r_i+|B'|)/3$ into $C_0\setminus I_i$. Thus
$$
 |I_i\cap C_0|\le 1-\lambda/3-t-2e/3+2(r_i+|B'|)/3 .
$$
For $E_i=\varnothing$ add $At$ to the right since $r_i+|B'|\ge e$. Such rows have mass at most $M/(e-|B'|)\le t M_0/(1-A-r)$ by $t\le L\le\lambda/3$. The contribution to $\int_T q$ from within $T$ is $At^2+M-\int_T x/3$, and the contribution from $E$ is $R$. Summing gives the claimed estimate because
$$
 -4/9-5z/3+5M_0/3+2r/3+AM_0/(1-A-r)\le -.374+8z .
$$
The lab checks the positive denominator and this inequality by rational endpoints on 4,675 intervals of width $.00001$.

### A variance certificate

Assume $.023\le\delta<.023881$. Subscripts $0,1$ on parameters $m,L,\gamma,\lambda$ indicate their values at the lower and upper endpoints. Define
$$
 D_0=\big[(1-\gamma_0)^2(1-m_0)-4(1+\gamma_0+\gamma_0^2)m_0\big]/3,
 \qquad k=(1-\gamma_1)^2/3,
$$
$$
 b_0=L_0-\gamma_1(1-m_0-2L_0)-(1-\gamma_0)D_0/(3k)>0.
$$
The budget gives $b\ge b_0$ and
$$
 kh+D_a+D_z+D_r\le D_0,\quad
 D_a=\eta(La-b),\quad D_z=Z/3,\quad D_r=\mathbb E d+\int w+\gamma\int u .
$$
All four costs are nonnegative and $D=D_a+D_z+D_r$. In particular $a=b/L+3D_a/m$.

Let $V=\int F^2$. Using $F_i=(1+\gamma)q_i-\gamma(1-\lambda/3)+2\gamma x_i/3+u_i$, integrate on $T$ then average. The preceding bound on $\int_T q$ gives
$$
 V\le (Q-2\gamma\lambda/9)b-.374(1+\gamma)\mathbb E t^2
 +8(1+\gamma)L\mathbb E d-(1-\gamma)\int F_i x_i/3+\int u .
$$
Use $\int F_i x_i\ge mb$ and $\mathbb E t^2\ge2\tau b-\tau^2 a$ at $\tau=.2194$ by the square on nonempty cuts. With $c=.374(1+\gamma_0)$,
$$
 r_0=1-5\lambda_0/9-2\gamma_0\lambda_0/9-(1-\gamma_1)m_0/3-c(2\tau-\tau^2/L_0),
 \qquad B_0=3c\tau^2/m_0,
$$
this gives $V\le r_0 b+B_0 D_a+4.6 D_r$.

Set $P_i=z_i/x_i\in[0,1]$. The cardinality estimate gives
$$
 \frac{\int F P}{b}\ge n_0-w_0D,\qquad
 n_0=1-43/120-7(\gamma_1-2/3)/2,\qquad w_0=7/(2b_0).
$$
For any $s$, $P_i\le s^2+(1-s)^2z_i/m$, by squaring $s m-(1-s)z_i$. Use the scalar $u=.08$ on active draws and $v=.7005$ otherwise, mixing with probabilities $a_i,1-a_i$. Thus
$$
 \int P\le v^2+(u^2-v^2)a+(1-v)^2h/m+3[(1-u)^2-(1-v)^2]D_z/m .
$$
The variance of $P$ is at most $1/4$. Cauchy–Schwarz and the tangent bound for the square root with $\theta=.578$ give
$$
 \frac{\int FP}{b}\le\int P+\tfrac12\sqrt{V/b^2-1}
 \le\int P+\theta(V/b^2-1)+1/(16\theta).
$$
Substitute $a\ge b_0/L_1+3D_a/m_1$ and $V/b^2\le r_0/b_0+(B_0D_a+4.6D_r)/b_0^2$. The upper bound minus the lower is at most
$$
 v^2+(u^2-v^2)b_0/L_1+\theta(r_0/b_0-1)+1/(16\theta)-n_0
 +D_0\max\left\{
 \frac{(1-v)^2}{m_0 k},\;
 \frac{3(u^2-v^2)}{m_1}+\frac{\theta B_0}{b_0^2}+w_0,\;
 \frac{3[(1-u)^2-(1-v)^2]}{m_0}+w_0,\;
 \frac{4.6\theta}{b_0^2}+w_0
 \right\}<-0.001 .
$$
These four coefficients multiply $kh,D_a,D_z,D_r$ respectively before applying the budget bound. All numerical comparisons are checked exactly in the lab. This contradiction proves **$\delta<0.023$**. Least order at threshold one is essential to this argument. The ceiling has no automatic extension to nonminimal games.

**Lean notes.** The cardinality lemma only requires summing $\delta\le3\Pi(Y,k)$ directly over $k\in T\cap I_j$. The rest uses the induced score formula, the scalar gap-complex inequality on restricted masses, finite sums and Cauchy–Schwarz. The minimax interface needs the product of the finite row-cut simplices and a combined simplex for the two sets of test coefficients. The interval check can be replaced by clearing positive denominators and checking polynomial coefficients in a Bernstein basis.

## Off-line coffee drop

### PROVED — when a single row proves $\Phi_t=\delta$

Use the v6 formula with $y=x>0$, $U=A-A^T$, $C_t=I+(2+t)A+(1-t)A^T$, $C_tx=(1+\delta)\mathbf1$. Write $M_{ik}=O_i\cap I_k$. The column feasibility constraints are
$$
\sum_{i\in T}x_i(1-Q_{is})\le x(G_s\cap I(T))\qquad(T\subseteq I_s),\quad 0\le Q\le1.
$$
We may use these alone. Reducing to a componentwise minimal feasible $Q$ imposes the v6 column total equalities and can only lower the charges $C_k(Q)=\sum_{i\in G_k}x_i\max_{s\in M_{ik}}Q_{is}$, where empty maxima are zero. With $D_k=D_k(x,x)$ and $e_k=D_k-[(A-G)x]_k$, the optimum is
$$
\Phi_t=\max_Q\min_k\{D_k+t(Ux)_k-C_k(Q)\}=\delta+\max_Q\min_k\{e_k-C_k(Q)\}\ge\delta.
$$

Fix $k$. For $T\subseteq G_k$ put $\Gamma(T)=O_k\cap I(T)$ and $h(T)=x(T)-x(\Gamma(T))$. Then $e_k=\max h$ because it is the unmatched mass on the gap side of the same bipartite matching whose unmatched mass on the out-neighbor side is $D_k$. Let $W$ be the least maximizing set, well-defined since $h$ is supermodular. Split $W$ into the gap sides $C$ of the connected components of the bipartite incidence graph between $W$ and $\Gamma(W)$, with edges $j\to i$.

**Pure-row criterion.** $\min_Q C_k(Q)=e_k$ if and only if for each such $C$ some $s\in I_k$ satisfies
$$
C\subseteq I_s,\qquad G_s\cap I(C)=\Gamma(C).
$$
This suffices for $\Phi_t=\delta$. The criterion concerns pure row witnesses only.

Indeed the row minimum is the minimum of $\sum_{i\in G_k}z_i$ over $0\le z_i\le x_i$ with
$$
z(T)\ge x(T)-x(G_s\cap I(T)),\qquad s\in I_k,\quad T\subseteq G_k\cap I_s.
$$
Necessity follows by taking $z_i=x_i\max_{s\in M_{ik}}Q_{is}$. Conversely use $Q_{is}=z_i/x_i$ on the indicated incidences and $1$ elsewhere. Mixed cuts in a column follow by restriction to the indicated incidences. For every such $T$, $\Gamma(T)\subseteq G_s\cap I(T)$ by triangle exclusion on $k\to j\to i\to s\to k$. Thus each right side is at most $h(T)$. If the component condition holds, summing its cuts gives $\sum z_i\ge h(W)$.

To see sharpness, send all mass of $\Gamma(W)$ along its incidence edges into $W$, using **every edge positively** and leaving **strictly positive** unused mass $z_i$ at each $i\in W$. This is possible by weighted Hall. For every nonempty $S\subseteq W$,
$$
x(S)>x(\Gamma(W)\setminus\Gamma(W\setminus S))
$$
by minimality of $W$. This bounds strictly the supply confined to $S$. Finiteness allows reserving a small positive amount on each edge and a small unused amount at each receiving vertex before applying Hall. Outside $W$ set $z_i=0$ and cover all the remaining gap demands from $O_k\setminus\Gamma(W)$ by Hall, using $h(W\cup T)\le h(W)$ for $T\subseteq G_k\setminus W$. The combined matching gives $z(T)\ge h(T)$ and $z(G_k)=h(W)$. Equality on a cut requires every neighbor of $T$ in $O_k$ to send all its mass into $T$. Hence $T\cap W$ is a union of components, by positivity on every internal edge. If the column inequality is also tight then $G_s\cap I(T)=\Gamma(T)$, by positivity of $x$. Every component in $T$ therefore has the required witness $s$. For a component without one, decrease one of its $z_i>0$ slightly. All inequalities involving that coordinate were strict. This proves the converse.

**Why the two v6 L04 counterexamples gave equality.** In both twisted $C_7$ graphs, take $k$ of label 4 (vertices 32 and 26 respectively) and any $s$ of label 2. Then $s\to k$, $G_k$ consists of labels 0 and 1, $G_k\subseteq I_s$, and $G_s\cap I(G_k)\subseteq O_k$ (labels 5 and 6). The same $s$ works for every component and every positive law. No LP solve is needed.

### BARRIER — a prime rising counterexample to the L05 sign

Here is a finite binary witness with $\Phi_t>0$. It has **strict incoming Hall expansion**. Consequently $Q=0$ is feasible and the optimization over $z$ reduces to the minimum of the row scores $D_i(x,x)+t(Ux)_i$. The construction makes the skew term positive at every label but one. At the exceptional label the outgoing Hall deficit more than pays for its negative skew.

Use the following 23 labels. The four digits in the last column give losses $\ell_{ij}$ in the same order as the outgoing labels.

| $i$ | $O_i$ in the base | Losses |
|---:|---|---|
| 0 | 1, 2, 3, 4 | `8834` |
| 1 | 2, 5, 6, 7 | `0788` |
| 2 | 3, 5, 6, 7 | `7880` |
| 3 | 4, 5, 6, 7 | `5288` |
| 4 | 1, 5, 6, 7 | `8708` |
| 5 | 13, 14, 20, 21 | `7088` |
| 6 | 10, 12, 21, 22 | `2885` |
| 7 | 10, 12, 13, 15 | `8825` |
| 8 | 16, 18, 19, 20 | `8078` |
| 9 | 2, 14, 15, 19 | `8861` |
| 10 | 0, 8, 11, 17 | `0878` |
| 11 | 3, 8, 17, 19 | `6818` |
| 12 | 8, 14, 18, 22 | `0887` |
| 13 | 10, 12, 18, 21 | `7088` |
| 14 | 8, 11, 16, 20 | `8681` |
| 15 | 0, 10, 16, 19 | `0788` |
| 16 | 2, 4, 17, 21 | `8870` |
| 17 | 1, 9, 12, 20 | `0887` |
| 18 | 4, 9, 16, 22 | `7808` |
| 19 | 0, 1, 3, 13 | `0887` |
| 20 | 0, 13, 15, 18 | `1868` |
| 21 | 9, 11, 17, 22 | `8384` |
| 22 | 9, 11, 14, 15 | `0887` |

Replace each label by 69 independent vertices indexed modulo 69. Put
$$
 (i,a)\longrightarrow(j,b)\quad\Longleftrightarrow\quad
 j\in O_i\text{ in the base and } (b-a\bmod69)\ge\ell_{ij}.
$$
Write $W_{ij}=69-\ell_{ij}$ on base arcs and zero elsewhere. Each join has these degrees on both sides. Projection excludes 2- and 3-cycles since the base has neither. The row sums of $W$ are 253. The column sums are 275 at label 0 and 252 elsewhere. The graph is strongly connected since the base is strongly connected and any walk of length at least two in the base lifts between arbitrary prescribed endpoints. For length two, the two compatible sets of middle indices each have size at least 61. For longer walks choose the earlier edges successively and apply the length-two argument.

**Hall checks.** For every base label $i$ and every nonempty set of $r$ of its four incoming labels, their incoming neighborhoods cover at least $r+1$ base gaps of $i$. The lab checks all 15 subsets per label. Thus any nonempty vertex cut in an incoming neighborhood touching $r$ labels has at most $69r$ vertices and covers at least $61(r+1)>69r$ gaps. The same outgoing test works at label 8. At time one the primal law is uniform on $N=1587$ vertices. Hence all incoming deficits vanish, and the outgoing deficit at label 8 vanishes. At label 0 take its entire out-neighborhood. The covered gaps can use only labels 5, 6, 7 and the 23 missing neighbors in labels 1 through 4. Thus $ND_i\ge253-207-23=23$ there. Since $NUx$ is $-22$ at the exceptional label and $1$ elsewhere, every row score is at least $1/N$, with equality at label 8. Therefore
$$
 \boxed{\Phi_1=1/1587>0},\qquad \delta=-827/1587.
$$
The graph is unsaturated. Two distinct vertices of the same label are gaps with no two-step path in either direction.

**Bilateral and interior checks.** A law with label masses $X$ puts $X_i/69$ at each vertex of label $i$. The equalizer matrix on these masses is $M_t=I+(2+t)W+(1-t)W^T$ with a divisor 69 for the value. Solve $M_tX=M_t^TP=69(1+\delta)\mathbf1$ for laws $X,P$. At $t=1$, $X_i=1/23$, and the lab verifies $P>0$ by rational elimination. The slope $(1-23P_0)/1587$ lies strictly between $0.0000606126$ and $0.0000606127$.

At $t=999/1000$ the lab solves both systems exactly, checks both laws positive with the same value below one, and checks $P^T(W-W^T)X/69>0.000056$. The slope formula follows by differentiating the primal equalizer along the normalized branch and multiplying by the dual. Invertibility of the label matrices and positivity persist locally, so this branch gives the game value. For every $1\le r\le4$ we still have $61(r+1)\min X>69r\max X$. Put $u=(W-W^T)X/69$. The lab checks
$$
 \Phi_t\ge\min\left\{t\min_{j\ne0}u_j,\quad
 tu_0+\frac{\sum_{j=1}^4(2W_{0j}-69)X_j-69\sum_{j=5}^7 X_j}{69}\right\}>0.00058.
$$
This uses the same full cut at label 0 and the empty cut at all other labels.

**Primeness.** In a module every outside vertex has the same relation to all members. The lab checks that every pair of base labels closes to all labels on adjoining distinguishers. If a module of the lift meets two labels, every forced third label contributes at least 61 vertices. Indeed a distinction between two base relations persists on at least one side's adjacent vertices, since the other base relation is absent or opposite. Iterate this argument. A module meeting all labels contains every vertex, since any outside vertex would have to be nonadjacent to the whole module by its own label. Each vertex has four outgoing labels and at least two of them were added, hence contain more than eight members each. A pair within one label has different out-neighborhoods because one of its joins deletes a nonempty proper consecutive interval and distinct translates differ. Such a pair therefore forces another label. The lab also checks both neighborhood inclusion exclusions by simultaneous cyclic translation. The gap graph is connected since the base gap degree is 14 on 23 vertices and all gap joins are complete.

**Scope.** This disproves the general equalizer sign and its prime rising variant. It does not address a version requiring saturation or positive excess. For a positive-excess equalizer the v6 lower bound already gives $\Phi_t>0$, so ruling out such an example under full minimality remains a closure problem.

**Lean notes.** For the pure-row criterion the strict Hall slack can be replaced by the minimum over finitely many nonempty subsets. Encode the 23 rows and digit vectors on finite types. Prove the lift lemma once by counting touched labels and a single incident vertex per label. For the inverse calculations supply cleared integer vectors and check the products. No inverse computation or optimization over 1,587 coordinates is needed for the sign.

### BARRIER — the identity fails even on prime saturated rising graphs

For any even $m\ge2$ use $\mathbb Z/(4m)$ with steps $1,3,\ldots,2m-1$. Add a vertex $z$ with $B\to z\to D$, where $B,D$ are residues 1 and 3 modulo 4. The graph is bipartite with $z$ on the even side, so it is triangle-free. For distinct base vertices of one parity, the outgoing intervals in the other parity have the same length $m$ and are distinct. Their two set differences give paths of length two both ways. Every even base vertex sees both $B,D$ in each direction, giving both paths for its gap with $z$. This proves saturation. Each base arc lies on a square using steps $a,b,2m-a,2m-b$ for any allowed $b$, and paths from $D$ to $B$ close the new arcs into squares. A module containing base vertices of opposite parities contains every other base vertex by adjacency to exactly one of the pair, then also $z$. Two base vertices of one parity force a distinguisher of the other parity. So does a pair consisting of $z$ and an even vertex, since alternating and consecutive half-sets differ. A pair consisting of $z$ and an odd vertex forces every even vertex. This proves primeness.

For $0\le t\le1$ let
$$
K=1+2t,\quad L=1+mK^2/2,\quad c=3/(2(3m-1)),\quad b=L+c-K/2,\quad d=L+c+K/2,\quad Z=4mL+2mc+1.
$$
Take $Zx=(L,b,L,d)$ repeated $m$ times, followed by $1$ at $z$, and swap $b,d$ for $Zp$. These are positive. Each even vertex has $m/2$ out-neighbors in each of $B,D$ and similarly for in-neighbors. Substitution gives
$$
C_tx=C_t^Tp=\frac{(3m+1)L+3mc}{Z}\mathbf1,\qquad ZUx=(0,1,0,-1)^{\times m}\oplus(mK),\qquad p^TUx=2mK/Z^2>0.
$$

All forward and reverse Hall deficits with weights $x$ vanish. In either direction the base neighborhoods of $\ell$ distinct vertices of one parity, $1\le\ell\le m$, cover at least $m+\ell-1$ vertices of the other parity. These are length-$m$ intervals with distinct starts on a $2m$-cycle. If their union misses a vertex, cut there and count on a line. When the $\ell$ vertices are chosen from an out-neighborhood, all covered base vertices are gaps of the original row. A row on the even side, including $z$, has demand at most $\ell d$ and capacity at least $(m+\ell-1)L$. A row on the odd side has demand at most $\ell L+1$ allowing $z$, and capacity at least $(m+\ell-1)b$. The cut consisting only of $z$ has capacity at least $mb\ge1$. Since $b<L<d$, both nontrivial tests are worst at $\ell=m$, where
$$
(2m-1)L-md\ge(2m-1)b-mL-1\ge2/5.
$$
The difference is $((m-1)K-1)/2$. The smaller expression increases in $K\ge1$, and at $K=1$ is $m-2+(m^2-3m+1)/2+(2m-1)c$, giving $2/5$ at $m=2$ and more at $m\ge4$.

Consequently $Q=0$ works and
$$
\delta=-\frac{(m-1)L+1-mc}{Z}<\Phi_t=-t/Z\le0.
$$
For fixed $t>0$, $\Phi_t\to0$ while $\delta\to-1/4$. At $m=2,t=1$ this recovers the earlier End9 fixture, with $\Phi_1=-5/411$ and $\delta=-52/411$.

Thus no uniform positive fraction of $-\delta$ can lower-bound $-\Phi_t$ on this family. The family's gap graph is disconnected. For a **connected** gap graph the lab verifies the earlier End13 fixture at $t=1$, whose out-neighbor bit masks in zero-based order are $(2058,276,552,5200,160,321,4738,1029,6792,5137,2082,84,1168)$. Exact positive bilateral equalizers, primeness, saturation, no in- or out-inclusions, every arc on a square and both Hall tests are checked directly. Here $p^TUx=598717435203/89787588998128>0$ and
$$
\delta=-134658/895363<\Phi_1=-155415/7162904<0.
$$

## PROVED — full-vertex L01 on regular substitutions of interval circulants

Recall the unsigned test. For row and column laws $a=\nu^{(i)},b=\mu^{(k)}$ obtained by normalizing a row and a column of $\Pi=\delta(B-J)^{-1}$, one seeks $k_1(a,b;b,a)<\|a-b\|^2/6$. Here $B=I+3A$, and $k_1$ is the generic first stacked nullity from v6. Right Hall injectivity suffices to make it zero. We show why the v6 40-label construction cannot give an all-pairs failure on vertices, even if its sizes are changed to pass the global trace test.

Let a tight regular outer graph have $K=3r+1$ labels and out- and in-degree $r$, $r\ge1$. Replace its vertices by regular blocks of orders $m_i$, internal degrees $d_i$ in both directions and values $c_i=(1+3d_i)/m_i\le1$. Joins follow the outer graph. Suppose $\delta<0$ and $N=\Pi/|\delta|=-(B-J)^{-1}\ge0$ on **vertices**. Every off-diagonal entry is strictly positive. Indeed the adjugate identity for a scalar matrix plus a rank-one matrix gives $\operatorname{adj}(B-J)\equiv(1-n)I+J\pmod3$. In particular no off-diagonal cofactor can vanish.

Let $\Theta_{ij}$ sum the entries of $N$ in block rectangle $(i,j)$, and put $\epsilon_i=1-c_i$. Average rows and sum columns in $(B-J)N=-I$, and apply the transposed procedure to $N(B-J)=-I$. With $T=I+3A_{\rm out}$ the result is
$$
(T-J-\operatorname{diag}\epsilon)\Theta=\Theta(T-J-\operatorname{diag}\epsilon)=-I,\qquad
\epsilon^T\Theta=\mathbf1^T,\quad\Theta\epsilon=\mathbf1.
$$
For block $H_i$ write $B_i=I+3A[H_i]$ and $N_{ii}^{\rm blk}=N[H_i,H_i]$. External terms in the restricted product have identical rows, hence $B_iN_{ii}^{\rm blk}=\mathbf1w^T-I$. Summing all entries and then taking the trace gives
$$
\operatorname{tr}(B_iN_{ii}^{\rm blk})=c_i\Theta_{ii}-(m_i-1)\ge0,
$$
strictly if $H_i$ contains any arc. There must be some $\epsilon_i>0$. At each such index $\epsilon_i\ge1/m_i$, so $1\ge\epsilon_i\Theta_{ii}\ge\epsilon_i(m_i-1)/c_i\ge1$. All inequalities are equalities. Off-diagonal positivity excludes any second defect, and the trace forces no arcs in the defective block. Thus $1/m_i=c_i=1-1/m_i$, giving two independent vertices.

Now assume the outer graph has steps $1,\ldots,r$ on $\mathbb Z/K$. Name the doubled label 0. Then $\Theta_{0j}=\Theta_{j0}=2$, and $(T-J)\Theta_{\cdot j}=e_0-e_j$. Since $T$ is invertible modulo 3 and $T-J$ kills the constants, for $v=e_j-e_0$,
$$
\Theta_{jj}=2-v^TT^{-1}v.
$$
On $\mathbf1^\perp$ let $S$ act by $(Sy)_i=y_{i-r}$, so $S^3$ is shift by 1 and $S^2$ shift by $r+1$. Summing the geometric progression yields
$$
T(I-S^3)=I+2S^3-3S^2=(I-S)^2(I+2S),\quad
T^{-1}=-I/2+(I-S)^{-1}+\tfrac12(I+2S)^{-1}.
$$
The restrictions of $I-S$ and $I-S^3$ are invertible because both shifts are full cycles. Orthogonality gives $(I-S)^{-1}+(I-S^T)^{-1}=I$, so the first two terms of the inverse have zero quadratic form. Also $\|(I+2S)y\|\ge\|y\|$, whence $v^TT^{-1}v\ge-\|v\|^2/2=-1$ for $j\ne0$. Thus $\Theta_{jj}\le3$. Any nonsingleton tight regular block would have $m_j\ge4$ and an arc, contradicting $\Theta_{jj}>m_j-1$.

**PROVED — sufficiency for every $r$.** Let $v_i=e_i-e_0$ and define
$$
\Theta_{ij}=2-v_i^TT^{-1}v_j.
$$
Column $j$ is a constant vector minus $T^{-1}v_j$, with first entry 2. Thus $(T-J-\tfrac12e_0e_0^T)\Theta=-I$. For $j\ne0$, $y=(I-S)^{-1}v_j$ on $\mathbf1^\perp$ has just two levels differing by one. Along the shift cycle the only jumps occur at $0,j$, and $y_j-y_0=1$ since $y_j-y_{j-r}=1$ and $y_0-y_{-r}=-1$. Consequently $v_i^Ty\in\{0,1\}$. If $i,j\ne0$ are distinct, the contribution of $(I-S)^{-1}-I/2$ to $v_i^TT^{-1}v_j$ has absolute value $1/2$. The remaining contribution has absolute value at most 1 by the same norm bound as above. Thus $\Theta_{ij}\ge1/2$ there and $\Theta_{jj}\ge1$.

Lift $\Theta$ by splitting all singleton-to-twin and twin-to-singleton entries in half. Use the two-by-two exchange matrix in the twin square. This gives $(B-J)N=-I$ directly. On singleton columns the twin rows are equal, so their average gives the quotient equation. On each twin column the singleton equations are half the quotient equations and vanish. The two twin entries of the product average to $-1/2$ and differ by the exchange column's entry difference, giving the required negative unit column. Thus $N\ge0$. With $Z=\sum_{ij}N_{ij}$, the law $\Pi=N/Z$ has positive marginals and $\delta=-1/Z$ by the two matrix products. This family passes $1+n\delta>0$ by the positive off-diagonal terms of $\operatorname{tr}(B\Pi)$. The lab independently inverts the full vertex matrices for $r=1,2,13$.

Take opposite twins $i,k$. Their normalized row and column laws $a=\nu^{(i)},b=\mu^{(k)}$ each collapse to the uniform law on the $K$ labels by twin symmetry and $\Theta_{0j}=\Theta_{j0}=2$. Their own diagonal coordinates vanish by the block trace equality. The two laws thus differ only by putting mass $1/K$ on opposite twins. Every right Hall demand at a label $h$ is matched by sending the mass at step $s\in[1,r]$ to step $s+r$, a gap, along a step-$r$ arc. This works even at the doubled label since joins are complete and label totals agree. Hence the first right nullity is zero and the stacked kernel obeys
$$
k_1(a,b;b,a)=0<1/(3K^2)=\|a-b\|^2/6.
$$
This excludes every all-pairs failure from this substitution class. The unrestricted full-coupling question remains **OPEN**.

**Lean notes.** For the block trace use finite double sums and the two restricted matrix products. Off-diagonal positivity follows by reduction modulo 3 of the adjugate identity, or by computing the corresponding minor of $I-J$ directly. The shift calculation can avoid complex numbers entirely. Use the real zero-sum subspace, the shift isometry, and Cauchy–Schwarz. The twin conclusion only needs the right Hall injection.

## Verification and remaining scope

Run in this directory with

```bash
OPENBLAS_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -B -W error astra_datg_v7_lab.py
```

The lab uses the Python standard library only. It reads no data files. The all-order and least-order verifications are certificates for scalar inequalities, with the graph-theoretic reductions proved above. For the L05 witness it verifies the small graph, cyclic join data, Hall expansion, equalizer products, signs and structural checks directly. The L01 proof uses symbolic shift identities, checked separately along with three full matrix examples.

**OPEN.** The all-order theorem still leaves a gap of more than $0.009$ to $1/3$. The least-order improvement is $0.000880349$ relative to the previous rounded ceiling. Neither proves nonexistence. The projected obstruction identifies information lost in integration. A further attack could keep the dependence between a selected vertex's own cut, the exterior it can hit and the same graph's reversed cuts. No compatibility theorem for these data is assumed here.
