# DATG v6 · Two free dimension vectors, directed coffee drop and bilateral corners

**OPEN — unrestricted CH(3).** The improvement below is small and uniform in the order. It uses the v4 complex, finite minimax and weighted counting. All decimals in inequalities are exact rationals. The proofs here are on paper. The [standalone lab](astra_datg_v6_lab.py) verifies the numerical inequalities and finite certificates. No new Lean verification is claimed.

| Status | Result |
|---|---|
| **PROVED** | For every finite triangle-free oriented graph, $v(A)<0.342701893$, $v(I+3A)<1.028105679$, and $\min d^+<0.342701893\,n-1/3$. The gain over the **root** of the v5 cubic exceeds $8.6\cdot10^{-10}$. |
| **PROVED** | Every least-order weighted counterexample has $50\delta^3+114\delta^2+81\delta-2<0$, hence $\delta<0.023880349$. |
| **BARRIER — L04** | The prime saturated rising inequality fails at $t=1$ on 35 vertices even with full bilateral gap expansion. It also fails at $t=1/3$ on 29 vertices. Both have $\delta<0$. |
| **PROVED** | With all incoming Hall cuts, the explicit opposite-gap conflict inequalities can be dropped without changing any optimum. The resulting residual and the generic stacked kernel are incomparable. |
| **BARRIER — L01 transfer** | A positive, irregular 40-block shortfall coupling fails the unsigned test on **all 1,600 pairs**, even with the undiluted block norm. The corresponding full vertex coupling has negative entries. |
| **OPEN** | L05 for the proposed equalizers, the unsigned all-pairs question with a nonnegative **full vertex** coupling, and L01 under the positive-excess hypotheses remain undecided. |

Throughout, $v(M)=\max_{x\in\Delta}\min_i(Mx)_i$, $G=J-I-A-A^T$, and $O(S),I(S)$ are unions of out- and in-neighborhoods. The only previous results needed for the main proof are the [v5 minimal-support argument](../neon_datg_v5_closure/report.md), the [v4 four-vector rank identity](../neon_datg_v4_extensions/report.md) and ordinary Hall rank. The second bound also uses the established coupling and expansion on a minimal counterexample.

## 1. PROVED — breaking the scalar Hall bound

The proof uses the complex twice. First, two free dimension vectors force a distribution on outgoing cuts with a lower bound on how often each vertex is selected and an upper bound on how often it is covered as a gap. Second, applying the complex inside a cut shows that small Hall slack forces almost complete output to its exterior. A greedy union then leaves a positive mass of rows whose gap sets must be large. Three consecutive such rows force two almost disjoint sets with total mass greater than one.

### 1.1. The new inequality keeps two dimension vectors free

Write
$$
 Y_i(S)=G_i\cap O(S),\qquad
 D_i(u,v)=\max_{S\subseteq O_i}\{u(S)-v(Y_i(S))\}.
$$
For nonnegative $a,b,c,d$, the gap complex gives
$$
 a^TAb+d^TAc-a^TGd-b^TGc
 \ \le\ \sum_i a_i D_i(b,d)+\sum_i d_i D_i(c,a).                 \tag{1}
$$
Indeed the two stacked nullities sum to the left side plus $\dim H^1$ in common squared units. Each is at most its right-multiplication nullity, whose generic value is the indicated Hall sum. In the first map the row at label $i$ has $b_j$ columns of each type $j\in O_i$ and $d_k$ target coordinates of each type $k\in G_i$. Its rank is the matching number, and it occurs $a_i$ times. In the second map the three dimension vectors are $c,a,d$ in those roles. To use rational dimensions clear denominators, and choose the finitely many maximum matching minors simultaneously nonzero over an infinite field. The displayed inequality extends by continuity, including zero coordinates. This step makes no assumption about a generic stacked rank formula.

Take a minimum-order $D$ with $v(A)\ge L=0.342701892999$, if one exists. By the established bilateral support argument there is an everywhere positive law $x$ with $Ax=\alpha\mathbf1$, $\alpha=v(A)$. Every proper induced subgraph has value $<L$. Put
$$
 \beta=1-\alpha,\quad |S|=x(S),\quad q_j=|I_j|,\quad
 g_j=|G_j|=\beta-q_j-x_j.
$$
The usual expansion gives $D_i(\beta x,x)=0$. By v5,
$$
 L\le\alpha<0.342701894,\qquad
 0\le P(\alpha)=(1+\beta^2)(1-2\alpha)-2\beta\alpha
 =2-8\alpha+7\alpha^2-2\alpha^3 < D_0=3.4\cdot10^{-9}.
$$
Here $P(0.34270189386)>0$, so the claimed gain is measured against the unrounded root.

**Two simultaneous marginal constraints.** There exists a random pair $(i,T)$, with $i\sim x$ and $T\subseteq O_i$, such that, writing $Y=Y_i(T)$,
$$
 F_j:=\Pr(j\in T)\ \ge q_j-\beta g_j,\qquad
 H_j:=\Pr(j\in Y)\ \le g_j-\beta\alpha.                        \tag{2}
$$
To see this put $(a,b,c,d)=(a,\beta x,c,x)$ in (1). The first Hall sum vanishes. For **every** nonnegative $a,c$ we get
$$
 c\cdot(q-\beta g)+a\cdot(\beta\alpha\mathbf1-g)
 \le \sum_i x_i\max_{T\subseteq O_i}\{c(T)-a(Y_i(T))\}.
$$
The right side maximizes $c\cdot F-a\cdot H$ over the product of the conditional simplices. Minimize the difference between right and left over $a,c\ge0$ of combined mass one. Finite minimax interchanges the two optimizations, and the minimum tests every coordinate. This proves (2).

The distinction from v5 is that $a,c$ can vary **independently**. Scalar optimization of $\beta$ cannot supply (2). Although only right-multiplication ranks were used to derive it, the next steps use the incoming mass at the endpoints of the outgoing cuts. No estimate of a joint kernel above the scalar injectivity threshold is assumed.

Use $\int f=\sum_j x_j f_j$ on vertices and $\mathbb E$ on pairs. Subscripts on expectations restrict the row $i$ without renormalizing. For a pair let $t=|T|$, $d_T=|Y|-\beta t\ge0$, and
$$
 E_T=(O_i\setminus T)\cup Y,\qquad |E_T|=\alpha(1-t)+d_T.
$$
Here $T$ in a subscript always includes its row. Triangle exclusion gives $O(T)\subseteq T\cup E_T$. Define $u_j=F_j-q_j+\beta g_j$ and $w_j=g_j-\beta\alpha-H_j$, both nonnegative. Direct summation gives the full error budget
$$
 \mathbb E d_T+\int w+\beta\int u+(1+\beta^2)\|x\|_2^2=P(\alpha)<D_0.       \tag{3}
$$
In particular $q_j\le\beta^2<.433$. Set
$$
 q_*=\beta^2/(1+\beta)\in(.2606,.2607),\qquad
 m=\beta q_*=\beta^2-q_*\in(.1713,.1714).
$$
Then $F_j\ge(1+\beta)(q_j-q_*)$ and $H_j=m-(q_j-q_*)-x_j-w_j$.

### 1.2. A cut with little slack sends almost all possible arcs to its exterior

Let $M_T=\sum_{v\in T}x_v|E_T\setminus O_v|$, the missing ordered mass from $T$ to $E_T$. We claim
$$
 M_T\le 2t d_T+D_0t^2,\qquad \mathbb E M_T<.805D_0.                 \tag{4}
$$
For $t=0$ the claim is immediate. Otherwise put $y=x|_T/t$, $d_v'=y(O_v\cap T)$, $\bar d=\sum_{v\in T}y_v d_v'$. Since all external output is in $E_T$, $d_v'\ge\alpha-d_T/t=:a_0$. Inside $T$, every nonempty $S\subseteq O_v\cap T$ contains a vertex with output into $S$ of $y$-mass at most $\alpha y(S)$, by minimality applied to $y|_S/y(S)$. Its other output in $T$ is in $((O_v\cap T)\setminus S)\cup (Y_v(S)\cap T)$. Hence the induced right Hall deficit $D_v^{T}(\beta y,y)\le d_v'-a_0$, also for an empty cut. Applying (1) inside $T$ with $(y,\beta y,\beta y,y)$ yields
$$
 2\beta\bar d-(1+\beta^2)(1-2\bar d-\|y\|^2)\le2(\bar d-a_0),
 \quad 2(\beta+\beta^2)(\bar d-\alpha)\le P(\alpha)+2d_T/t .
$$
Now $M_T=t^2(\bar d-\alpha)+td_T$ exactly. Use $\beta+\beta^2>1$, then $t\le\alpha$ and (3). This proves (4) without assuming an equalizer on the induced graph.

### 1.3. A greedy union and its complement

Start with $W=\varnothing$. Adjoin a cut $S$ from the finite support of (2) whenever its gain $b_S=|S\setminus W|$ satisfies
$$
 b_S\ge r=.00008,\qquad d_S\le h b_S,\qquad h=.00004 .
$$
Assign each newly added vertex to this first covering cut. Stop when no cut qualifies. Write $R=V\setminus W,\ \rho=|R|$. For the chosen cuts, $s=|S|\ge r$, their number is at most $1/r$, and $\sum_S d_S\le h$. For a random cut,
$$
 \int_R F=\mathbb E |T\cap R|\le r+D_0/h=.000165,\qquad
 \int_R(q_j-q_*)_+<.0001.                                         \tag{5}
$$
This follows because every remaining gain is either below $r$ or at most $d_T/h$.

For $i$ assigned to $S$, put $r_i=|E_S\setminus O_i|$. Then $O_i\subseteq S\cup E_S$, and $|O_i\cap S|=\alpha s-d_S+r_i$. For a random $T\subseteq O_i$ put $v=|T\cap S|$, $e=|T\cap E_S|=t-v$. The crucial overlap estimate is
$$
 e(\alpha s-d_S-r_i)\le 2M_S+2M_T.                             \tag{6}
$$
In fact if $v>0$, every vertex of $S\cap T$ sends at least $\alpha s-d_S$ into $S$, all into $(S\cap T)\cup(S\cap E_T)$. By orientation the mean internal output on $S\cap T$ is at most $v/2$. Thus $|S\cap E_T|\ge\alpha s-d_S-v/2$. If $v=0$, $O_i\cap S\subseteq E_T$ gives the same lower bound. Use $v\le\alpha s-d_S+r_i$. Between $S\cap E_T$ and $T\cap E_S$ every ordered pair in one direction or the other is missing. Its missing weight is counted by $M_S+M_T$, proving (6).

Integrate over assigned rows, using $e\le\alpha$. In detail,
$$
\begin{aligned}
 \int_W r_i&\le\sum_S M_S\le2\alpha h+D_0\alpha^2/r<.0000325,\\
 \mathbb E_W e
 &\le (2/\alpha)\sum_S M_S+2\mathbb E M_T/(\alpha r)
       +\sum_S d_S+\sum_S M_S/s\\
 &\le 7h+(4+5\alpha)D_0/r\le .0005265 .
\end{aligned}                                                       \tag{7}
$$
For the last line use $\sum_S M_S/s\le2h+D_0\alpha/r$ and $\mathbb E M_T\le(2\alpha+\alpha^2)D_0$. The assignment sets are disjoint, each of mass at most $s$.

Write $y_T=|Y_i(T)\cap R|$. Expansion on $T\cap S$ covers at least $\beta v$ in $Y_i(T)$, all within $S\cup E_S$. At most $r_i$ of this coverage is outside $S$, since it consists of gaps of $i$. Consequently
$$
 \mathbb E_W y_T\le \beta\mathbb E_W e+\mathbb E d_T+\int_W r_i<.00038.       \tag{8}
$$
Also $t\le\alpha^2+r_i+e$ on $W$ and $t\le\alpha$ on $R$. Therefore
$$
 \alpha-\beta(1-2\alpha)\le\int F=\mathbb E t
 \le \alpha^2+\alpha\beta\rho+.0005265+.0000325,
$$
so $\rho>.079$.

### 1.4. There must be three consecutive good cuts

By (3), (5), (8) and the expression for $H_j$,
$$
 \mathbb E_R(m-y_T)=m\rho-\int_R H+\mathbb E_W y_T
 \le .0001+2D_0+.00038.
$$
To control the positive part, let $f_j=(q_j-q_*)_+$. For each cut, counting the mass missing from $T$ into $Y\cap R$ gives
$$
 y_T(t-q_*)_+\le M_T+\int_{Y\cap R} f_j .
$$
When $y_T>m$, use $y_T\le\beta t+d_T$ and $\beta/y_T\le1/q_*$. Hence
$$
 \mathbb E_R(y_T-m)_+
 \le D_0+\frac{\mathbb E M_T+\int_R f_j H_j}{q_*}
 \le D_0+\frac{.805D_0+.0001m}{q_*}.
$$
The last step uses $H_j\le m$ on $f_j>0$. Adding yields
$$
 \mathbb E_R(m-y_T)_+<.00055.
$$
Since $y_T\le\rho$, the initial $\rho>.079$ now gives $\rho\ge m-.00055/\rho>.164$.

Call a pair with row in $R$ good if
$$
 C_T=(1+1/\beta)(m-y_T)_+ + |T\cap R|+5000d_T\le .010.
$$
By (3) and (5), $\mathbb E_R C_T<.00157$. Thus the mass of rows in $R$ admitting no good cut is less than $.157$. For good pairs $d_T\le .000002$, $t\ge (y_T-d_T)/\beta>.2545$ and $M_T<.0000014$. Trim to
$$
 Z_T=\{j\in Y_i(T)\cap R:\ |T\setminus I_j|\le .002\}.
$$
The loss is at most $.0007$ by (4), so $|Z_T|>.166$. We can choose good pairs $(i,S),(j,T),(\ell,U)$ with $j\in Z_S,\ \ell\in Z_T$.

### 1.5. The contradiction

Since $T\subseteq O_j$, $|S\cap T|\le .002$. Likewise $|T\cap U|\le .002$. The sets $Z_S,Z_T$ are disjoint, because a common vertex would have incoming mass at least $2(.2545)-3(.002)>.433$. Similarly $Z_T\cap Z_U=\varnothing$.

For each good cut,
$$
 |Z_S|+|S\setminus R|\ge m+q_*-C_S-.0007.
$$
Indeed $s\ge q_* - ((m-y_S)_++d_S)/\beta$. Also $|Z_U|\ge m-C_U-.0007$. If $Z_S\cap Z_U=\varnothing$, the union of the three trimmed sets in $R$ and the two sets $S\setminus R,T\setminus R$ would have mass at least
$$
 3m+2q_*-.030-3(.0007)-.002>1.
$$
Thus there is a common vertex of $Z_S,Z_U$. Its incoming mass is at most $.433$, implying
$$
 |S\cap U|\ge 2(.2545)-2(.002)-.433>.07.
$$

Now compare $S\cup E_S$ with $T\cup E_T$. Their intersection has four parts.

* $|S\cap T|\le .002$.
* Every $z\in S\cap I_j$ sends to $j$, which sends to every vertex of $T$. Triangle exclusion forbids all $T\to z$. Hence $|S\cap E_T|\le .002+M_T/.2545<.0021$.
* Every $z\in T\cap I_\ell$ sends to $\ell$, which sends to $U$. Thus all arcs from $S\cap U$ into such $z$ are forbidden, and $|T\cap E_S|\le .002+M_S/.07<.0021$.
* Every $z\in E_S\cap E_T$ misses incoming mass at least $2(.2545)-.002-.433$ from $S\cup T$. Hence $|E_S\cap E_T|\le(M_S+M_T)/(2(.2545)-.002-.433)<.0001$.

But $|S\cup E_S|=\alpha+\beta s+d_S$, and likewise for $T$. Their union would have mass greater than
$$
 2(\alpha+.2545\beta)-.002-2(.0021)-.0001>1.
$$
This contradiction proves $v(A)<L$ for every finite triangle-free oriented graph.

### 1.6. Weighted and literal consequences

Replace every vertex by the regular circulant on $3k+1$ vertices with steps $1,\ldots,k$, keeping complete joins. This preserves triangle exclusion. Spreading an arbitrary law $x$ uniformly in the blocks gives minimum output $\min_i[(Ax)_i+kx_i/(3k+1)]<L$. Let $k\to\infty$ and maximize over $x$. Then
$$
 v(I+3A)\le 3L<1.028105679,\qquad
 \min_i d^+(i)<0.342701893\,n-\tfrac13
$$
by the uniform law. The spare $10^{-12}$ in $L$ handles the non-strict limit. This is an all-order bound, with no flag algebras, SDP, saturation assumption or finite-order extrapolation.

## 2. PROVED — a stronger ceiling on minimal counterexamples

Here $B=I+3A$ and $\delta>0$. From $B\Pi=\mathbf1 p^T+\delta I$ and column sums $p$,
$$
 p_i+\delta=\Pi_{ii}+3\sum_{j\in O_i}\Pi_{ji}<3p_i.
$$
The strict inequality follows from a positive off-diagonal entry at an in-neighbor. The transposed identity gives $x_i>\delta/2$ as well. Hence $\|x\|^2>\delta/2$. For nonempty $S\subseteq O_i$, the extra term of the established expansion is uniform in relative units,
$$
 \frac{x_i}{3x(S)}\ge\frac{x_i}{1+\delta-x_i}>\frac{\delta}{2+\delta}.
$$
Use $\gamma=2/3+\delta/(2+\delta)$ in (1) with dimensions $(x,\gamma x,\gamma x,x)$. Both Hall sums vanish. The equalizer gives
$$
 2(1+\gamma+\gamma^2)\delta\le (1-\gamma)^2(1-\|x\|^2)
 <(1-\gamma)^2(1-\delta/2).
$$
Multiplying the difference by $9(2+\delta)^2/2$ gives $50\delta^3+114\delta^2+81\delta-2<0$. The polynomial is strictly increasing on the positive axis, with root between $.023880348$ and $.023880349$. This argument uses a minimal counterexample to CH itself. It does not give the same ceiling for arbitrary nonminimal graphs.

## 3. PROVED — what directed coffee drop measures

Use the [original directed LP](../astra_directed_coffee_drop/astra_directed_cd_report.md) and the [off-line minimax](../neon_surgery_cd/report.md). Write $M_{ik}=O_i\cap I_k$, $U=A-A^T$, and
$$
 b_s(x,y)=\max_{T\subseteq I_s}\big[y(T)-x(G_s\cap I(T))\big].
$$
Let $\mathscr Q$ be the box $0\le Q\le1$ satisfying all the incoming Hall inequalities
$\sum_{i\in T}y_i(1-Q_{is})\le x(G_s\cap I(T))$, with the additional equalities $\sum_{i\in I_s}y_iQ_{is}=b_s(x,y)$. Define
$$
 C_k(Q)=\sum_{i\in G_k}y_i\max_{s\in M_{ik}}Q_{is},
 \qquad \max\varnothing=0.
$$
Then, for all nonnegative masses,
$$
 \boxed{ R_A(x,y;z)=\sum_k z_k D_k(x,y)-\min_{Q\in\mathscr Q}\sum_k z_k C_k(Q). }   \tag{9}
$$
In particular the explicit constraint $U_{*ki}+V_{*ik}\le1$ is **redundant for the optimum**. It still excludes feasible points of the relaxation.

**Proof.** Temporarily omit the conflict constraints. With minimal coverage $U_{*ki}=\max_{j\in M_{ki}}P_{kj}$, the row score before reverse charges is at most $D_k(x,y)$ by integrating level sets. An indicator of any maximizing $S\subseteq O_k$ realizes it. Independently decrease the coordinates of any feasible $Q$ to a componentwise minimal feasible point, for example by minimizing their sum in the lower box. Each positive $Q_{is}$ has $y_i>0$ and belongs to a tight cut $T\subseteq I_s$, since otherwise it could decrease. Unions of tight cuts are tight by submodularity of weighted neighborhood coverage. Taking their union in a column shows that its total retained mass is exactly $b_s$, using the lower bounds on retained mass from every cut.

A conflict would give $k\to j\to i\to s\to k$ with $j\in S$ and $Q_{is}>0$. Take a tight cut $T\ni i$ in column $s$. Let $J'=S\cap I(T)$, $I'=T\cap O(S)$. Every arc between these sets completes such a square, so $J'\subseteq G_s$ and $I'\subseteq G_k$. Removing $J'$ from $S$ loses every covered gap in $I'$, giving $x(J')\ge y(I')$ by maximality. Removing $I'$ from the tight cut $T$ loses every covered gap in $J'$, so
$$
 x(J')\le\sum_{h\in I'}y_h(1-Q_{hs})<y(I').
$$
This is impossible. The replacements improve every row weakly and restore all conflicts, proving (9). The argument uses **all** column cuts.

**Exact link to the complex.** In $\mathcal C^\bullet(z,x,c,y)$, the first right nullity is $\sum z_kD_k(x,y)$. The second left nullity is $\sum c_s b_s(x,y)$. Formula (9) subtracts a coverage cost for allocating the second set of Hall deficits. By comparison, the first stacked nullity subtracts the rank of $L_U$ on the first right kernel. These subtractions have no universal order. For self-dual dimensions $(p,x,x,p)$, the established identity gives $k=\delta+\|p-x\|^2/6+h^1/2$ at $t=1$. Section 4 supplies exact strict examples in both directions.

For $C_t=I+(2+t)A+(1-t)A^T$ and $C_tx=(1+\delta)\mathbf1$, put $e_k=D_k(x,x)-[(A-G)x]_k$. By (9) and finite minimax,
$$
 \Phi_t=\delta+\max_{Q\in\mathscr Q}\min_k[e_k-C_k(Q)].              \tag{10}
$$
One can linearize each maximum in $C_k$ with its coverage variable before interchanging the optimizations. Thus L05 requires an upper bound on the best simultaneous unused capacity after these charges. The original lower bound ensures the max-min is nonnegative. **OPEN** whether it is always at most $-\delta$ under the proposed hypotheses.

## 4. BARRIER — the rising L04 conjecture is false

Use $\mathcal R=(R_A(x,p;p)+R_{A^T}(p,x;x))/2$, $s=p^TUx$ and $B_t=(1-t)s/3+\|p-x\|^2/6$. These are the bilateral conventions of [Astra #3](../astra_directed_coffee_drop/astra_directed_cd_report.md). Subscripts on circulant labels start at zero. A twist of size $r$ on consecutive labels replaces both by independent $r$-sets, reverses just the matched edges, and preserves all other joins.

**PROVED — endpoint counterexample.** In $C_7^{1,2}$ twist $(0,1),(2,3)$ both with size 8. The resulting 35-vertex graph is triangle-free, prime, saturated, strongly connected, gap-connected, in- and out-inclusion-free, and every arc is on a directed four-cycle. The lab checks each predicate, closing every pair under distinguishers for primeness. At $t=1$ the mass **per vertex** in label order has numerators
$$
 (39742,45919,62803,34954,571492,191158,455449),\qquad D=2685443.
$$
The dual law is the reflection $j\mapsto3-j\bmod 7$, preserving the copy index. Both equalizers are positive and
$$
 \delta=-174130/D,\quad
 s=1368030381/D^2>0,\quad B_1=5309977683/D^2,\quad
 \mathcal R=6362716775/D^2,\quad
 \boxed{\mathcal R-B_1=1052739092/D^2>0}.
$$
All **full** gap expansion cuts for $x$ and their reflected dual cuts for $p$ hold. For each $j\in O_i$, the lab routes demands $2Dx_v+D x_i\,1_{v=j}$ for $v\in O_i$ into gaps of $i$ along arcs, with capacities $3Dx_h$. Saturation of these demands certifies every cut containing $j$.

**Explicit lower certificate.** In units $1/D$ let the seven block totals of $x$ be
$$
 (a,b,c,d,e,f,g)=(317936,367352,502424,279632,571492,191158,455449)
$$
and $L'=c+d-g-f=135449$. Set $P=1$ on $1\to2,1\to3$, $Q=L'/c$ on $1\to2$, and zero elsewhere. Use minimal coverages. For a fixed column with label $k$, the following amounts are split uniformly over compatible paths $h\to v\to s$ with $h\in G_s$, $s$ the fixed column. A string of three digits denotes the labels of $h,v,s$.

| $k$ | Path and amount in units $1/D$ |
|---|---|
| 0 | $010:c/8,\ 350:f,\ 460:e$ |
| 1 | $101:7d/8,\ 461:e$ |
| 2 | $502:f,\ 602:d-f,\ 612:g-d+f,\ 232:a/8$ |
| 3 | $613:g,\ 013:c-g,\ 323:7d/8,\ 023:7(b-d)/8$ |
| 4 | $024:a,\ 124:b-a,\ 134:a$ |
| 5 | $135:a,\ 245:g$ |
| 6 | $246:g,\ 356:f$ |

The lab checks the demand and capacity at every vertex for every column and checks every conflict. The attained score is $(c-g)L'/D^2$ in both directions by reflection. The matching LP dual verifies optimality separately. Here $\Phi_1=\delta$ at $z=e_{32}$, so this counterexample separates the two proposals.

**PROVED — interior counterexample.** Twist only $(2,3)$ with size 12, giving 29 vertices, at $t=1/3$. The same structural predicates hold. The exact values are
$$
 \delta=-376307/10495454,\quad s=7157691225/110154554666116>0,
 \quad \mathcal R-B_t=(99992389064-86164881300)/27538638666529>0.
$$
Again $\Phi_t=\delta$. These examples refute the rising structural conjecture. A statement restricted to actual positive-excess minimal counterexamples remains open.

### 4.1. PROVED — exact stress tests and the comparison with $k$

The one-pair rows twist $(2,3)$. The separated row twists $(0,1),(3,4)$. For $C_{10}^{1,2,3}$ the five successive disjoint pair sizes are $(2,4,4,2,2)$. The two $C_8^{1,3}$ modules in the 21-vertex row replace labels 2 and 3. The last row evaluates the four-label LP with equalizer diagonal $(1,4/5,4/5,1)$, using the outer $A,G$. It is a shortfall quotient, so equalizer identities requiring unit diagonal must be adjusted there.

Both directed scores agree on every row. Only the last two rows have $s>0$. The first two mixed columns below use the **same** shift $Ux$ while changing just the LP laws to $(x,p)$ or $(p,x)$ and minimizing over $z$. For the corrected versions use $Ux+G(p-x)$ and $Ux+A(x-p)$, respectively, so that the base linear bound again tests $(A-G)x+Ux$. Both corrected optima equal the displayed pure $\Phi_1$ in every row. Each pure optimum admits a unit row. The equalities are finite diagnostics only.

| Graph | $B_1$ | $\mathcal R$ | $\Phi_1=\delta$ | Raw $xp$ | Raw $px$ |
|---|---:|---:|---:|---:|---:|
| Separated 3 | 13576216/5089601163 | −123353852/15268803489 | −8605/123567 | −12161/123567 | −12161/123567 |
| One pair 3 | 1067901/417711844 | 6561/208855922 | −529/20438 | −923/20438 | −933/20438 |
| 4 | 339675/162144032 | 648/5067001 | −525/18008 | −813/18008 | −525/18008 |
| 5 | 387869/208917360 | 169/773768 | −349/11196 | −583/11196 | −349/11196 |
| 6 | 2764608/1613227225 | 472392/1613227225 | −1307/40165 | −2279/40165 | −1307/40165 |
| 7 | 36417/22486564 | 3969/11243282 | −159/4742 | −285/4742 | −159/4742 |
| 8 | 1308329/842392806 | 56448/140398801 | −2437/71094 | −4453/71094 | −2437/71094 |
| 9 | 48565095/32290652416 | 59049/133432448 | −6265/179696 | −11611/179696 | −6265/179696 |
| 10 | 3599916/2455106405 | 233928/491021281 | −783/22159 | −1467/22159 | −783/22159 |
| $C_{10}$, five pairs | 1263063501177/195711538213636 | −367023851009/391423076427272 | −1648341/13989694 | −1929127/13989694 | −1929127/13989694 |
| $C_7$, two $C_8$ | 58181/3061035414 | 6061/4591553121 | −689/135522 | −778/67761 | −478/67761 |
| $C_4$ shortfalls | 221/1415907 | 1681/4247721 | −52/2061 | −82/2061 | −22/2061 |

**BARRIER — no ordering.** On one pair 3 the iterated row and column Hall core is empty, giving $k(p,x)=0<\mathcal R$. On separated 3 the only surviving arc is $(13,14)$. Its tensor-product nullity is $69139225/15268803489>\mathcal R$. Since the two directions agree, these also separate the individual directed score from the stacked kernel. The lab computes the [established DM support test](../neon_oai_ch3_closure/report.md) by intersecting all maximizing cuts, then evaluates the surviving rectangle. The raw mixed optima can be below $\delta$, so simply swapping a law breaks the proposed lower-bound interpretation.

### 4.2. PROVED — inserting the extremal row in the complex

For $z=e_i$, take $(a,b,c,d)=(z,\beta x,\beta z,x)$. There are no loops, so the multiplier from $a$ to $c$ is zero. The exact generic nullities and characteristic are
$$
 k_1=D_i(\beta x,x),\qquad k_2=\beta b_i(\beta x,x),\qquad
 \chi=\beta[(A+A^T)x]_i-(1+\beta^2)(Gx)_i .
$$
Thus $h^1=k_1+k_2-\chi$. At $\beta=1$, $k_1$ is precisely the first term of (9). The charge there can be strictly positive even when $k_2=0$, since it involves **other columns** with paths back to $i$.

| Optimal row | $\beta$ | $k_1$ | $k_2$ | $h^1$ |
|---|---:|---:|---:|---:|
| Separated 3, $e_7$ | 1 | 1148/41189 | 15493/123567 | 0 |
| Same | 2/3 | 0 | 53896/370701 | 3053/41189 |
| One pair 3, $e_0$ | 1 | 170/10219 | 0 | 171/929 |
| Same | 2/3 | 0 | 3739/91971 | 1959/10219 |

On the last graph the unshifted row score is $-1317/20438$ even though $k_1>0$ at unit scale. At the same two respective rows, changing the **gap law** to $2x/3$ gives $R_A(x,2x/3;z)=14899/123567,\ 3301/61314$. Changing the gap law and shrinking the domain dimension are distinct operations. For general $z$, (1) supplies a linear-algebraic minimax inequality. Keeping $c$ independent of $z=a$ is what gave (2).

## 5. PROVED and BARRIER — which corner statement fails

### 5.1. PROVED — all four dimensions on an interval circulant

On $C_{3r+1}^{1,\ldots,r}$, indices are cyclic. For arbitrary dimension vectors put
$$
 L_i=a_i-c_{i-r},\qquad R_j=b_j-d_{j+r},\qquad
 l_i(s)=\left(\min_{1\le t\le s}\sum_{h=0}^{t-1}L_{i+h}\right)_+,\qquad
 u_j(s)=\left(\min_{1\le t\le s}\sum_{h=0}^{t-1}R_{j-h}\right)_+ .
$$
The exact generic first nullity is
$$
 \boxed{\displaystyle k_1(a,b;c,d)=\sum_i\sum_{s=1}^r l_i(s)\,u_{i+s}(s).}   \tag{11}
$$
Use integer dimensions first. Division by the square of the common scale gives the formula for rational densities. For the self-dual specialization take $c=b,d=a$.

**Proof.** Lift indices periodically to $\mathbb Z$, with period $3r+1$. The unknown $X$ has upper block band $1\le j-i\le r$. Define $C_{ij}=U_{i-r,j}$ and $F_{ij}=V_{i,j+r}$ on lower block lags $0,\ldots,r-1$, zero elsewhere. The two equations are exactly
$$
 [CX]_{>0}=0,\qquad [XF]_{>0}=0 ,
$$
where brackets keep strictly upper blocks. Indeed a product at positive displacement $s$ represents original displacement $r+s$, precisely a gap. All shorter displacements are discarded. This formulation avoids a boundary choice on the cycle.

Periodic lower block triangular matrices act on the upper band by multiplication and projection. This is associative because discarded lower blocks stay lower and the upper width never increases. Lags at least $r$ act trivially. Invertible lower changes $C\mapsto P C Q,\ F\mapsto S F T$ therefore preserve the nullity by the change $X\mapsto[Q^{-1}XS^{-1}]_{>0}$. All computations can be truncated at lower lag $r$.

Reduce $C,F$ separately to partial permutation matrices in scalar coordinates within the blocks. For clarity, process block lags $0,1,\ldots,r-1$. Among unused coordinates all smaller lags are zero. At a fixed lag each row block meets a single column block and vice versa. Rank-reduce these blocks by invertible changes on unused coordinates. Clear a pivot column in later row blocks by adding multiples of its pivot row, and its row in earlier column blocks by adding multiples of its pivot column. These operations are lower triangular, preserve earlier isolated pivots, and introduce terms only at larger lags in the remaining matrix. Apply the same operations on all period translates, which do not interact within the retained band. This gives the asserted reduction in finitely many stages.

For an interval $[i,i+s)$, $s\le r$, the diagonal interval submatrix of $C$ has invariant rank under these operations, since the interval restriction of a lower triangular product is the product of the restrictions. Its generic nullity is the maximum of zero and all suffix sums of $L$ there. This is Hall's formula for the full lower triangular block incidence, since a column sees its own and every later row block. All entries of an interval are independent generic entries. The difference from the nullity on $[i+1,i+s)$ is the number of coordinates in column block $i$ having no pivot before row block $i+s$. The difference is $l_i(s)$. By transposing and reversing the analogous interval in $F$, the number of row coordinates at $j=i+s$ without a pivot strictly after column block $i$ is $u_j(s)$. Exactly the product of these two counts is free in $X_{i,j}$. Summing proves (11). Even when $U=V$, the finitely many required individual interval minors can simultaneously be nonzero, and the two reductions use independent changes of coordinates on the two sides of $X$.

### 5.2. BARRIER — all 1,600 undiluted shortfall pairs fail

Take the 40-label outer graph with steps $1,\ldots,13$. Use masses $m_i=89$ for $i=0\bmod 4$ and $86$ otherwise, with $d_i=1-1/m_i$. These are genuine block values, realized by the regular saturated $3q+2$ vertex circulants with steps $1,\ldots,q-1,q+1$ for $q=29,28$. Let $B_0=\operatorname{diag}(d)+3A_{\rm outer}$ and form $\Pi_0=\delta(B_0-J)^{-1}$ with total mass one. Direct rational inversion gives
$$
 \delta=-13099091/45443837950,\qquad \Pi_0>0,\qquad x\ne p.
$$
For the normalized rows $a=\nu^{(i)}$ and columns $b=\mu^{(k)}$ of $\Pi_0$, **using the undiluted 40-coordinate norm**,
$$
 1.005453<
 \min_{i,k}\frac{k_1(a,b;b,a)}{\|a-b\|^2/6}<1.005454.
$$
The minimum occurs at $(2,25),(3,26)$ and their simultaneous translates by four. The lab checks periodicity, clears denominators and evaluates (11) on all 160 representatives. The maximum ratio from the $s=1$ summands alone is below $0.587014$. Longer steps are essential.

This refutes the extension using only positivity of the **block** coupling and legal shortfalls. It also distinguishes the hypotheses that fail. For $u=\mu^{(1)}$ the quotient singleton cut at $0\to1$ has $3u_{14}-2u_1-u_0<-1/100$. Moreover, in the 3,470-vertex substitution, the same equalizer value follows by uniform spreading within the regular blocks. The trace obstruction is
$$
 1+3470\delta=-1000782/4544383795<0 .
$$
Thus the full coupling cannot be nonnegative. The quotient computation makes no assertion that (11) computes the full vertex-corner kernels of the substitution.

**A smaller obstruction to the vertex-diluted comparison.** On $C_{10}^{1,2,3}[C_{11}^{1,2,4},C_8^{1,3},\ldots,C_8^{1,3}]$ the ten-label coupling is positive and irregular. Lift its corners uniformly within blocks. On the rectangle $i\to i+1$ the only incoming and outgoing gap constraints come from $i-3$ and $i+4$. Hence, writing $D_i=a_i-b_{i-3}$, the direct sum of kernels supported separately on these rectangles gives
$$
 k_{\rm lifted}\ge\sum_i(D_i)_+(-D_{i+4})_+.
$$
For all 100 pairs this lower bound exceeds $1.107251\sum_i(a_i-b_i)^2/(6m_i)$, where $m=(11,8,\ldots,8)$. The minimum lower ratio occurs at $(6,2)$. Here again $1+83\delta<0$. No full vertex sign conclusion is inferred from the block law.

### 5.3. PROVED — a full coupling audit and the signed inequality

The established trace identity is $1+n\delta=\operatorname{tr}(B\Pi)$. In fact on a graph with an arc, $\delta<0,\Pi\ge0$ and positive marginals imply **strictly** $1+n\delta>0$. Otherwise every diagonal entry and every $\Pi_{ji}$ on $i\to j$ is zero. Since $\mu_i^{(i)}=0$, on $S=V\setminus\{i\}$ the remaining coordinates solve $B_S\mu_S^{(i)}=\mathbf1$. Each Cramer numerator and the determinant are $1\bmod 3$ because $B_S\equiv I\bmod3$. No coordinate can vanish, a contradiction. In particular a regular directed graph with equal in- and out-degree and negative excess cannot supply such a full coupling when it has an arc. Its $n\delta$ is a negative integer. The lab also directly checks a negative entry in every full graph of the stress table, including the 21-vertex example.

For a genuine nonnegative full coupling replace vertex 0 of $C_7^{1,2}$ by two independent twins, indexed 0 and 1. This graph is unsaturated. Its excess is $-43/4256$, its coupling has zeros exactly at $(0,0),(1,1)$, and every other entry is positive. The independent twins can be grouped in (11) because no two-step path returns to their label, so the new intra-label gaps impose zero equations. Use the full eight-coordinate norm. The 64 pairs have 38 strict $k<B_{\rm norm}$, two equalities and 24 strict reverse inequalities. Six have zero kernel. The worst positive-denominator ratio is $3024/1261$ at $(4,5)$. The pure $\Phi_1(A,\mu^{(k)})$ and the corrected mixed optimum with $(\mu^{(k)},\nu^{(k)})$ agree, in order,
$$
 0,\ 0,\ -43/613,\ -43/568,\ -43/670,\ -43/499,\ -43/706,\ -43/598.
$$
For corner inputs the base vector is $(\delta/p_k)e_k$, so a constant-$\delta$ interpretation would be incorrect.

**Logical boundary.** For full bilateral laws let
$$
 E_{ik}=\frac{\|\nu^{(i)}-\mu^{(k)}\|^2}{6}
 +\frac{\delta}{3}\left(\frac{\Pi_{ii}}{x_i^2}
 +\frac{\Pi_{kk}}{p_k^2}+\frac{\Pi_{ik}}{x_i p_k}\right).
$$
The self-dual Euler law gives $k-E_{ik}=h^1/2\ge0$ at every actual pair. A strict $k<E_{ik}$ under the minimal positive-excess assumptions would be a contradiction proof. The unsigned test on negative excess is a different question. For example the twin pair $(0,1)$ has $k=E_{01}=0$ and unsigned norm term $1/147$. The 40-label obstruction excludes a selector based on positive quotient coupling and legal shortfalls alone. **OPEN** whether all unsigned pairs can fail for a full nonnegative vertex coupling, and whether the additional expansion and minimality assumptions suffice for a contradiction.

## 6. Verification scope

Run in this directory with

```bash
OPENBLAS_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -B -W error astra_datg_v6_lab.py
```

The script reads no other project file. The LP uses nonnegative discarded flows with a separate capacity per gap and column. HiGHS suggests active rows and dual supports. Sparse elimination over the rationals reconstructs a feasible primal and nonnegative prices. For a unit-box problem $Lv\le b$ with objective $c$, the accepted upper bound is $h^Tb+\sum_j(c-L^Th)_j^+$, with zero reduced cost required at a free minimax variable. Every reported optimum requires exact equality. The 35-vertex lower witness is also verified without relying on the LP solution. The interval calculation is independently checked against explicit matrices at $r=1,2,3,4$ over both $\mathbb F_{1000000007}$ and $\mathbb F_{1000000009}$. The requested command completed with exit code 0 and no warnings. The all-order proofs have not been formalized in Lean.
