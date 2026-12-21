# Turn 12 · Track A · Excess, minimum scores and exact tightness

**OPEN.** I do not prove CH(3) or CH for all cutoffs. Neither universal compensated row positivity nor the unrestricted minimum-score inequalities are settled here. The main advances are a finite positive-excess reduction, a sharp obstruction to small compensation constants, a substitution-closed auxiliary inequality that handles sinkless intervals at every nesting depth, and a reduction of a first positive $J_3$ maximum to one candidate per ordered head partition.

Throughout, $q\ge3$, $h=q-2$, and $A$ has outgoing rows. A $q$-free digraph has no directed cycle of length at most $q$. Write $O_i,I_i$ for the out- and in-neighborhoods, $B=I+qA$, $K=B-\mathbf1\mathbf1^T$, $F=\mathbf1\mathbf1^T-I-A-A^T$, $p=B^{-1}\mathbf1$, $r=B^{-T}\mathbf1$, $P=\sum p=\sum r$. Invertibility follows modulo $q$. In §§1–4 assume positive equalizers unless specified. Write
$$
 d=P-1,\quad R=B\operatorname{diag}p,\quad
 g=\mathbf1-B^Tp=q(A-A^T)p,\quad
 D=(hI+qF)p-h\mathbf1=qd\mathbf1+g,\qquad E=RD.
$$
The variable $d$ is mass excess except where an outdegree is explicitly specified. Set $\Phi(d)=d+d^2/2$, $\mathcal P_i(C)=E_i+C\Phi(d)$. In units $Bw=t\mathbf1$, multiply these normalized quadratic quantities by $t^2$ and use mass excess $td$.

## 1. PROVED · A finite bridge from strictly positive excess to exact tightness

**Theorem 1.** A lower bound $E_i\ge-\omega_q(P-1)$ with $\lim_{u\downarrow0}\omega_q(u)=0$ suffices for CH at this cutoff. It suffices to impose it on strong prime $q$-free graphs with positive equalizers and $1<P<1+\eta$ for any fixed $\eta>0$. In particular a finite lower bound on either ratio in the question on that punctured range suffices. No value at $P=1$ need be assumed.

First, $p^Tg=0$ and $p^TR=(p_i(1-g_i))_i^T$ give
$$
 \boxed{\quad \sum_i p_i(E_i-qd)=-\sum_i p_i g_i^2 .\quad}       \tag{1}
$$
At tightness all rows are nonnegative precisely when $p=r$, in which case they all vanish. By [Turn 10, Theorem A](dag_turn10_trackA.md), a failure of CH yields a strong tight graph with positive equalizers and two distinct left prices but uniform right prices. Thus some fixed row has $E_i<0$. The earlier balanced-vertex reduction would also suffice.

Here is the exact lift. Fix $s\equiv1\bmod q$, $s>1$ and $t>s$ integers. Replace each vertex by a cyclic interval of order $t$, width $(s-1)/q$. On each old arc put a biregular incidence of degree $s$ in both margins, for example cyclic offsets $0,\ldots,s-1$. Internal girth follows from the width. A short cycle leaving a block would project, after removal of stationary steps, to a nonempty short closed walk. Strength follows from the internal cycles and the strong quotient.

The lift is prime for a nontrivial strong oriented quotient. A proper module inside a block is impossible by interval primeness. Indeed a consecutive arc entering a proper module puts it in a single successor window, and the last member's furthest successor distinguishes it from the first if there are two. A module meeting a block partially and also meeting another block would have to accommodate both crossing orientations inside the first strong interval, impossible for a foreign member by orientation of the quotient. A union of entire blocks is distinguished across a supporting cut by strict partial incidence.

On block constants both closed operators are the old operators multiplied by $s$. Thus, identifying copied vectors with their base values,
$$
 p'=p/s,\quad r'=r/s,\quad P'=tP/s,\quad
 R'|_{\rm const}=R,\quad g'=g,\qquad E'=E+q(P'-P)\mathbf1.       \tag{2}
$$
At $P=1$ take $t=s+1$. The ratios at the inherited bad row are exactly
$$
 q+sE_i,\qquad \frac{q+sE_i}{1+1/(2s)} .
$$
Both are unbounded below as integers $s$ increase in the prescribed progression. The row itself stays below $E_i/2$ for $s>2q/|E_i|$. This proves the theorem. The construction preserves outregularity of an outregular base. Its order defect in that case is exactly the old order when $P=1$.

**PROVED · A direct conditional estimate.** Since $B^Tp$ is positive and $R$ stochastic, $E_i\ge qd+1-qP+1=2-q$ using $B^Tp=(qP-1)\mathbf1-(hI+qF)p$. Thus for either proposed ratio only the small-excess range can be unbounded below. A bound on $\mathcal P(C)$ with $C=q^2/(q+2)$ also gives a strictly positive persistent third-step bracket at positive excess by [Turn 10, (20)](dag_turn10_trackA.md), since its quadratic coefficient is strictly larger than $C/2$. A failure of this sufficient test alone would not settle the sign of that bracket.

**BARRIER / KILLED · Dropping girth.** On the interval of order $5q+1$, width five, replace $0\to2$ by $0\to8$, for $q=3,4$. The graph remains strong by step one and has a short cycle by the new step and at most $q-1$ old steps back. Its uniform $p$ and positive $r$ are checked in the lab. The indegree deviation is $e_8-e_2$, giving $\min E=-q^2/(5q+1)^2$. Equation (2) kills every finite compensation on this relaxed class. Already at $s=301,401$ respectively the first ratios are $-1941/256,-4652/441$ and the brackets are $-55568109/2899232000,-2338940948/119205158121$. These controls cannot refute any $q$-free law.

## 2. PROVED · Arbitrary outer substitution and the exact correction

Let the inner graphs have normalized right and left equalizers $p^i,r^i>0$, total $L_i$. Use $A$ for the outer adjacency. Define
$$
 C_0=\operatorname{diag}(1/L_i)+qA,\quad x=C_0^{-1}\mathbf1,\quad
 w=C_0^{-T}\mathbf1,\quad y_i=x_i/L_i,\quad e_i=x_i-y_i,\quad d=\sum x_i-1 .
$$
The compressed matrix is invertible since a null vector would lift via the $p^i/L_i$ to a null vector of the full closed operator. Positivity of $x,w$ is exactly the remaining positivity requirement. In block $i$ the global equalizers are $y_i p^i$ and $(w_i/L_i) r^i$. Set
$$
 M=C_0\operatorname{diag}x,\qquad
 \beta=qd\mathbf1+\mathbf1-C_0^Tx=qd\mathbf1+q(A-A^T)x .
$$
Then $M$ is stochastic. Direct expansion of the height gives
$$
 D'_{iv}=y_i D^i_v+\beta_i-qe_i,\qquad
 E'_{iv}=y_i^2 E^i_v+(M\beta)_i-qy_ie_i .                       \tag{3}
$$
Indeed the mean of $D^i$ under $p^i/L_i$ is $q(L_i-1)$, so the mean of $D'$ inside block $i$ is exactly $\beta_i$. Only the inner term of the row sees deviations from that mean.

**Theorem 2.** For every real $C$ the difference from the inherited potential in common mass units is independent of the inner label and is exactly
$$
 \boxed{\ \mathcal P'_{iv}(C)-y_i^2\mathcal P^i_v(C)
 =(M\beta)_i-qy_i e_i+C\{\Phi(d)-y_i e_i-e_i^2/2\}.\ }           \tag{4}
$$
For linear compensation replace the braces by $d-y_i e_i$. If the unmodified outer left equalizer is $r^0$, then $d=P^0-1+(r^0)^Te$ since $B x=\mathbf1+e$. These formulas apply even when the unmodified outer equalizers are signed. At fixed outer graph the right side of (4) depends on the inner totals alone.

**PROVED · Exact test for monotonicity for all $C\ge0$.** The intercept and the coefficient in (4) must both be nonnegative, and these two checks suffice. If $d,e_i\ge0$, $y_i\le1$ and $d\ge e_i$, the coefficient is automatic. For intervals both checks hold even without the last comparison by [Turn 10, Theorem C](dag_turn10_trackA.md). For general exteriors the two checks are genuinely separate from the sign of the full potential. In particular, for regular inner blocks with $E^i=q(L_i-1)\mathbf1$, (3) simplifies all the way to $E'_{iv}=(M\beta)_i$. This gives an exact optimization problem in the diagonal entries of $C_0$.


## 3. BARRIER / KILLED · Small constants fail on a single non-interval exterior

Take the 3-free graph with outgoing bit masks
$(48,5,128,70,544,524,19,337,75,270)$, numbered from zero. Replace label 1 by $m$ independent copies, $m\ge1$. Write
$$
 Z=467451m-12070,\qquad U=32773m-961,\qquad
 N=6923709333m^2-9350543266m+1885547673 .
$$
**PROVED.** Both equalizers are positive and
$$
 d=2U/Z,\qquad \min E=E_{1v}=-3N/Z^2.
$$
In particular the worst ratios over this infinite family have the exact infima
$$
 \boxed{\ \inf\frac{E_i}{d}=-\frac{256433679}{378265966},
 \qquad \inf\frac{E_i}{\Phi(d)}=-\frac{20771127999}{32787682304}.\ }   \tag{5}
$$
Both infima are approached strictly from above. They lower-bound the constants needed in the corresponding laws after reversing sign. Equation (2) transfers these same necessary bounds to prime graphs by taking $s$ arbitrarily large at each fixed $m$. The lifted independent-block graph uses the entire strong composite as its base.

Here is a reproducible polynomial proof. In (3) put $C_0=3A+\operatorname{diag}(1,1/m,1,\ldots,1)$. Then $X=Zx$ has entries
$$
 (76464m-13810,58379m,79353m-9673,2460m+7160,15219m+8699,
 115110m-8119,17265m+3263,129366m-799,3747m-1909,35634m+1196).
$$
Likewise $Zw$ has entries
$$
 (37686m-856,1838m,132051m-3484,21168m-640,110043m-3052,
 24264m-346,10152m-532,71298m-1618,59967m-1588,64530m-1876).
$$
Multiplication verifies the two equations and positivity. Since the leaves are regular, $Z^2 E=C_0\operatorname{diag}(X)((6U+Z)\mathbf1-C_0^TX)$. Entry 1 is $-3N$. The nine differences from it have positive constant and nonnegative other coefficients in $m-1$. The same coefficient test applies to the negative derivatives of $-3N/(2UZ)$ and $-3N/[2U(Z+U)]$ after multiplication by the squared denominators. The lab performs these finite polynomial checks, and $N$ is positive in $m-2\ge0$. Taking leading coefficients gives (5).

At $m=1$ every exterior row is positive. For $m\ge2$ the negative row is **inside the independent block**, whose own $E$ is positive. Thus (4) already has a negative intercept. Here $y_1=58379/Z$ tends to zero but $x_1$ tends to $58379/467451$. The row of $M$ puts almost all its mass on the two external successors 0 and 2. Their weighted drift overwhelms the positive excess term. The test at $9/5$ still passes at every $m$ by (5), so the persistent bracket is strictly positive throughout.

**OPEN.** This does not yield a lower bound on all 3-free graphs. In particular it would be invalid to assume the off-diagonal part of (4) is nonnegative from the signs on the inner graphs. Whether negative corrections on different scales can accumulate past the proposed compensation is open.

## 4. PROVED · Sharp calculation on the near-tight two-price model

For a $d_0$-outregular graph put $T=1+qd_0$, $\Delta=n-T$, $c_i=|I_i|-d_0$. Then
$$
 p_i=1/T,\quad D=q(\Delta\mathbf1-c)/T,\quad
 E=q(\Delta T\mathbf1-Bc)/T^2 .                                 \tag{6}
$$
In [Turn 10, §4](dag_turn10_trackA.md), take $t,M\ge2$, $k\ge1$, independently. Write $a=q(M+1)$, $b=1+2qk$, $R_0=1+at$. There $T=bat+1-ak$, $\Delta=a(t+k)-1$. Each packet contains one heavy deviation $-Mt$ and $M$ light deviations $t$, so every exterior contribution to $Ac$ vanishes. Inside the heavy rows the $t$ heavy exits cancel the $Mt$ light exits in this sum, while light rows have only light internal exits. Hence $(Bc)_S=-Mt$ and $(Bc)_L=R_0t$. The light rows are the minimizers and
$$
 \boxed{\ \min_i\frac{E_i}{P-1}=q-\frac{q R_0t}{T\Delta}
 >q-\frac1{(M+1)(1+2qk)}\ \ge q-\frac1{3(1+2q)}.\ }              \tag{7}
$$
Indeed $T\Delta-batR_0=at[b(ak-2)+1-ak]-(ak-1)^2>0$ since $b-1=2qk$, $a\ge3q$ and $t\ge2$ (the bracket is $(b-1)(ak-2)-1\ge qk(ak-1)$). At fixed $M,k$ the first lower bound is the limit as $t$ grows, proving sharpness also of the global infimum. Divide (7)'s exact value by $1+\Delta/(2T)$ for the quadratic ratio. Both stay positive under every hierarchy of parameters. Small overlap in this family is therefore compatible with a uniform positive linear margin.

## 5. PROVED · A second inequality with an exact substitution law

For the rest of the paper arbitrary nonnegative weights $x$ are allowed. Put $W=\sum x$, $t=Bx$, $a=\min_i t_i$, $k=\lfloor(q-1)/2\rfloor$, $m_i=\min_{\operatorname{dist}(i,j)\le k}t_j$, $\mu=x^Tm$. Write
$$
 J=x^TKx+h(\mu-W^2),\qquad
 \Gamma=x^TKx+\frac hq(\mu-W^2)-\frac{h(q-1)}{2q}(W^2-a^2).
$$
The two functionals are not ordered pointwise. On $C_4$ in cyclic order, the pairs $(\Gamma,J)/W^2$ at $(8,3,1,3)$ and $(8,6,5,3)$ are respectively $(-227/675,-26/75)$ and $(-123/484,-83/484)$. The exact decomposition that will matter is
$$
 \Gamma=\frac1q J+\frac{q-1}{q}\left[x^TKx-\frac h2(W^2-a^2)\right].       \tag{8}
$$

For a threshold $b\ge0$ introduce
$$
 y=(b\mathbf1-qAx)_+,\qquad
 V_D(x;b)=\|y\|^2+\frac qh x^TFx .
$$
Call the assertion $V_D(x;b)\ge b^2$ for all $x,b\ge0$ the threshold inequality. At $b=a$, $y_i\le x_i$. Since
$2x^TKx=h(W^2-\|x\|^2)-q x^TFx$, the threshold inequality gives
$$
 x^TKx-\tfrac h2(W^2-a^2)\le-\tfrac h2(\|x\|^2-\|y\|^2)\le0.     \tag{9}
$$
At $b=W$, a strict CH witness $Bx>W\mathbf1$ would give $y\le x$ and $x^TKx>0$, violating the threshold inequality. Thus a universal proof would itself suffice for CH.

**Theorem 3 · Composition.** At any outer graph $G$ and arbitrary inner graphs let $W_i$ be block masses and $b_i=(b-q(A_G W)_i)_+$. Then
$$
 V_{G[H_i]}(x;b)=\sum_i V_{H_i}(x^i;b_i)+\frac qh W^TF_G W.     \tag{10}
$$
This is exact by splitting the gap pairs and using nonnegative internal outgoing masses. Hence the threshold inequality is closed under arbitrary finite substitution whenever it holds on all factors. A graph with a sink satisfies it from that single coordinate of $y$. Deleting arcs also preserves this inequality, because both terms on the left can only increase.

**PROVED · Equivalent scalar optimization.** For fixed $x$ on a graph of order $n>1$, put $u=qAx$. The threshold inequality for all $b$ is equivalent to
$$
 \frac qh x^TFx\ \ge\
 \inf_{\substack{\nu\ge0,\ \sum\nu=1\\\|\nu\|<1}}
 \frac{(\nu^Tu)^2}{1-\|\nu\|^2}.                               \tag{11}
$$
Indeed $b^2-\|(b\mathbf1-u)_+\|^2\le b^2-(b-\nu^Tu)_+^2/\|\nu\|^2$ by Cauchy–Schwarz. The supremum of the right side is the displayed quotient. If some $u_i=0$, the left supremum and right infimum are both zero by concentrating $\nu$ at $i$. Otherwise the left supremum is attained at a positive $b$ satisfying $\sum y_i=b$. Then $\nu=y/b$ has norm less than one and $\nu^Tu=b(1-\|\nu\|^2)$, giving equality. This eliminates $b$ without a selector search.

### PROVED · Every cyclic interval satisfies the threshold inequality

Take $D=C_N^{1,\ldots,r}$, $r\ge1$, $N\ge qr+1$. Write $Y=\sum y_i$. The $q$ consecutive disjoint windows of width $r$ after $i$ miss at least $i$. The middle $h$ windows consist entirely of gaps from $i$. Therefore
$$
 x_i\le W-b+\frac1q\sum_{j=0}^{q-1}y_{i+jr},\qquad
 \frac qh(Fx)_i\ge b-\frac1h\sum_{j=1}^{h} y_{i+jr}.
$$
Multiply the second inequality by $x_i$ and sum. In the subtracted term use the first inequality, and bound each shifted correlation of $y$ by $\|y\|^2$. This gives
$$
 V_D(x;b)-b^2\ge (W-b)(b-Y).                                    \tag{12}
$$
For fixed $b>0$ minimize along the ray $\lambda x$, $\lambda\ge0$. The minimum exists because after the last finite breakpoint the remaining terms are constant or nondecreasing. A value below $b^2$ would have a positive minimizing scale, where differentiability of the squared positive part gives $V=bY$. Thus $Y<b$. But $Y\ge Nb-qrW$ implies $W>b$ there, contradicting (12). The zero ray and $b=0$ are immediate.

### PROVED · Sinkless $\Gamma$ and iterated interval closure

On a single interval, with $w_j$ as in [Turn 10, (19)](dag_turn10_trackA.md), put $\mathcal D=\frac12\sum_{j=1}^k w_j\|x-Z^{jr}x\|^2$ where $Z$ is the unit cyclic shift. Replacing each positive-distance score by its allowed minimum in the interval bound of [Turn 8, (6)](dag_turn8_dagt.md) and dividing by $w_0=2(q-1)/q$ gives
$$
 x^TKx+\tfrac h2(\mu-W^2)\le-\mathcal D/w_0.
$$
For larger order the same bound holds by the offset comparison in Turn 10. Since $\mu\ge Wa$ and $a\le W$ by the average interval score,
$$
 \boxed{\ \Gamma\le-\mathcal D/w_0
             -\frac h{2q}(W-a)(W+(q-1)a).\ }                    \tag{13}
$$
At exact interval order the only nonzero equality weights are constant, since $w_1>0$ and $\gcd(r,qr+1)=1$. At larger order $a<W$ for $W>0$.

**Theorem 4.** Start with arbitrary DAG leaves, or more generally any leaves satisfying both the threshold inequality and $\Gamma\le0$. Form a finite tree of interval substitutions, with arbitrary widths, slack and depth. Every node satisfies the threshold inequality and $\Gamma\le0$, and every internal node satisfies $J_{q,k}\le0$. Indeed DAGs have sinks and satisfy the inner bound by Turn 10, §7. The threshold inequality propagates by (10). Turn 10, (19) gives $J\le0$ from the child $\Gamma$ inequalities. Equations (8)–(9) then close the induction at the parent. This allows sinkless blocks at unboundedly many levels. The proof does not assume the repaired $J$ on a general DAG leaf.


### PROVED · The threshold inequality detects the compensated row direction

At $b=1$, $x=p$ one has $y=p$. Differentiating the squared positive part, with $V$ denoting $V_D(\cdot;1)$, gives
$$
 V(p)-1=d(P+1+2P/h),\qquad
 \nabla V(p)=\frac{2q}{h}(Fp-hA^Tp)
             =\frac{2q}h d\mathbf1+\frac{2(q-1)}h g,
 \qquad R\nabla V(p)=\frac{2(q-1)}h E-2qd\mathbf1.              \tag{14}
$$
Thus the rows in question are actual directional derivatives after subtracting the explicit mass term. If the threshold inequality holds on this graph, at $P=1$ the positive point $p$ minimizes $V$, so $g=0$. At $P>1$, set $u=R_{i,*}^T$ and $C_i=q^2\|Au\|^2+(q/h)u^TFu$. The upper quadratic bound for $V(p+\tau u)$ at $\tau\ge0$ uses the ordinary square before clipping, which agrees to first order at $p$. Minimizing that upper bound on the half-line yields
$$
 E_i\ge\frac h{q-1}\left(qd-\sqrt{C_i\,d(P+1+2P/h)}\right).
$$
This estimate does not remove size dependence or give a linear modulus. On the short-cycle edits of §1, taking $x=p-g/10000$ gives $V-1=-179811/6400000000$ and $-4987/229687500$ respectively.

**PROVED · Two additional exact consequences.** Suppose $D$ is obtained by deleting arcs from a graph satisfying the threshold inequality and $p$ is the positive right equalizer of $D$. Write $a_i$ for the total $p$-mass of deleted successors of $i$. Applying the parent inequality at $(p,1)$ gives
$$
 d(P+1+2P/h)\ge \frac{2q}{h}\sum_i p_i a_i+
                    \sum_i\{p_i^2-(p_i-qa_i)_+^2\}.
$$
Indeed the right side is the exact increase of $V$ under deletion. Thus a proper spanning deletion with positive right equalizer cannot be tight. On a tight graph satisfying the inequality, all the residuals at $p$ are positive. The full Hessian condition there is $F+qh A^TA\succeq0$. Completing the square gives the necessary spectral inequality
$$
 \|(qh A-I)u\|^2+qh(\mathbf1^Tu)^2\ \ge\ (q-1)^2\|u\|^2
 \qquad(u\in\mathbb R^n).
$$
Here $qh+1=(q-1)^2$. Both consequences apply beyond interval trees to arbitrary substitutions of certified threshold factors.

**PROVED · Necessary conditions for a threshold failure.** At $b=1$ a minimum exists, since coordinates above $1/q$ can be truncated to $1/q$ without increasing the objective. A first-order (smallest vertex count) failure has a positive minimizer, since deleting a zero coordinate only removes a nonnegative square. A terminal strong component alone would still fail, so the graph is strong. One may saturate it, since adding an allowed arc decreases the gap penalty and cannot increase any residual. It is prime by (10). At a positive minimum, writing $Y=\sum y_i$ and $D_0=\operatorname{diag}[q(Ax)_i\le1]$, necessarily
$$
 Fx=hA^Ty,\qquad V=Y<1,\qquad F+qh A^TD_0 A\succeq0.           \tag{15}
$$
The first identity is stationarity. Pair it with $x$ for the second. The indicated quadratic bounds the objective locally from above with equality and the same derivative at $x$, including full squares at kinks. Its Hessian must be positive semidefinite. In particular these conditions use all columns simultaneously.

**OPEN.** The threshold inequality and $\Gamma\le0$ on arbitrary sinkless $q$-free inputs remain open. Neither (15) nor the first-order formula (14) is a proof that an arbitrary strong prime obeys either law.

## 6. PROVED · Exact variation at a tight exterior, with a modular obstruction

Return to (3) and take any tight outer graph with $p=r>0$, $P=1$. No regularity is needed. Write $X=\operatorname{diag}p$ and define
$$
 \mathcal C=(BXB^T-B^TXB)B^{-1}.
$$
Parameterize the inner totals along a ray by $e=\tau u$ with $u\ge0$ nonzero, $v=B^{-1}u$, $x=p+\tau v$, $y=x-\tau u$, $L_i=x_i/y_i$. For small positive $\tau$ both compressed solutions are positive by continuity. In (3) take regular inner blocks, so $E'=M\beta$. For the continuous formula only their totals and $E^i=q(L_i-1)$ are needed. Put $\rho=p^Tu$, $f=q\rho\mathbf1+u-B^Tv$. Then $d=\tau\rho$ and
$$
 \boxed{\ E'=\tau\{q\rho\mathbf1+(B-B^T)Xu-\mathcal C u\}
             +\tau^2(B\operatorname{diag}v-\operatorname{diag}u)f.\ }       \tag{16}
$$
Indeed $Bx=\mathbf1+e$, $\beta=\tau f$, and $M=R+\tau(B\operatorname{diag}v-\operatorname{diag}u)$. Thus on every admissible ray the first ratio is affine and the second is linear-fractional with positive denominator. Both attain their extreme limits at endpoints of any interval of admissible parameters. For the hereditary **difference** at $C=0$ in (4), subtract $qy_i e_i$ from (16).

In particular take $u$ the $j$th coordinate vector and $j\to i$. The linear term from $(B-B^T)X$ cancels $q\rho$, so
$$
 \lim_{\tau\downarrow0} E'_i/d=-\mathcal C_{ij}/p_j.              \tag{17}
$$
This limit is realized along actual graphs. Insert $C_{qk+2}^{1,\ldots,k}$ at $j$ only, of total $1+1/(qk+1)$. Then $e$ has exactly that support and tends to zero through positive values, with both equalizers positive for all sufficiently large $k$. These are $q$-free when the exterior is. Consequently any universal compensation constant must dominate $\mathcal C_{ij}/p_j$ on every such reverse entry. A strict excess over $q^2/(q+2)$ here would break even the persistent bracket, since $d^2=o(d)$.

**PROVED · A necessary condition for uncorrected heredity.** In every row,
$$
 \mathcal C_{ii}+q\sum_{j\in I_i}\mathcal C_{ij}
 =(BXB^T-B^TXB)_{ii}=q^2(p(O_i)-p(I_i))=0 .                    \tag{18}
$$
For the intercept in (4), the derivative in the diagonal direction $j=i$ is $-\mathcal C_{ii}$, since the subtracted term cancels $qp_i$. On incoming directions it is $-\mathcal C_{ij}$ by (17). Hence monotonicity at $C=0$ in all these directions forces **every** one of these entries to vanish. Put $Z=(X-I)/q$ and $U=A-A^T$. Then
$$
 \mathcal C/q^2=(AXA^T-A^TXA+UZ-ZU)B^{-1}.
$$
Since $Z=-\operatorname{diag}(Ap)$, the $(i,j)$ entry modulo $q$ is
$(AA^T-A^TA)_{ij}+U_{ij}(d_i^+-d_j^+)$ in the localization at denominators coprime to $q$. On a regular exterior a discrepancy modulo $q$ between numbers of common successors and common predecessors along any arc already prevents that monotonicity. On a nonuniform exterior the degree correction is essential. If $BXB^T=B^TXB$, all first derivatives of the intercept on the nonnegative orthant are nonnegative, as follows directly from (16) and orientation. This last assertion does not control the quadratic term.

**BARRIER / KILLED · Even regular tight short-cycle exteriors can fail after regular substitution.** In $C_{3q+1}^{1,2,3}$ switch $0\to1,5\to6$ to $0\to6,5\to1$. Both margins stay regular, the equalizers agree, $E=0$, and short cycles are present. The largest reverse entry divided by $p_j$ is $1269/224$ at $(i,j)=(9,6)$ for $q=3$ and $6623488/855385$ at $(12,9)$ for $q=4$. The single interval insertion with $k=1000$ gives respective exact row ratios
$$
 -2581275748959/455650965616,\qquad
 -766353410311952384/98971859604862501 .
$$
Both persistent brackets are strictly negative. This second control separates the role of the reverse entries from a pre-existing imbalance. No $q$-free instance breaking the proposed constant is certified here.


## 7. PROVED · A subset identity and the curvature squeeze at three

In this section assume a smallest-order 3-free example with $J_3>0$. At that order maximize $J_3$, then the number of arcs, then the number of all active incidences, as in [Turn 10, §6](dag_turn10_trackA.md). Take $\sum x=1$, $\delta=J_3(x)>0$, $\lambda=2+\delta$. Thus $x>0$, the graph is strong, every safe insertion $i\to j$ requires $m_i>t_j+3x_j$, and every smaller induced graph has nonpositive functional at all nonnegative weights. Write $C_i=\{i\}\cup O_i$ and let $\sigma$ choose an active head in each row, with selector $P_\sigma$. The full active head classes join heads minimizing for a common tail, with transitive closure and isolated heads retained. If there are $b$ classes, put $\ell_0=n-b$ and
$$
 U=\{u:\mathbf1^Tu=0,\ Bu\text{ is constant on every class}\}.
$$
The dimension is $b-1$. Each $H_\sigma=(I+P_\sigma)B$ has strictly negative quadratic form on $U\setminus\{0\}$ by Turn 10, (16). The vanishing first derivative is $u^T(H_\sigma+H_\sigma^T)x=0$ there. The one-sided cross term need not vanish separately.

### The deletion identity

For a nonempty proper set $S$, put $T=V\setminus S$, $s=x(S)$ and define
$$
 e_i=x_i(m_i+3x(I_i)-1),\qquad
 P_k(S)=\min_{j\in C_k\cap T}
 \{t_j-m_k+3x(S\setminus(I_k\cup O_j))\},\quad k\in T .
$$
These penalties are nonnegative, including at zero score gaps. For $j\in C_k$, orientation and triangle exclusion imply $O_j\cap I_k=\varnothing$. Therefore the change of the surviving row minimum is exactly $P_k(S)-3x(S\setminus I_k)$. The direct score loses $3x(O_k\cap S)$. On expanding the normalization $-2(1-s)^2$, internal and crossing arcs combine to give
$$
 \boxed{\ J_3(D[T],x_T)=\delta-\sum_{i\in S}e_i+s^2-\sum_{i\in S}x_i^2
                           +\sum_{k\in T}x_kP_k(S).\ }           \tag{19}
$$
In particular $\sum e_i=1-\|x\|^2+\delta$. For every partition $\mathcal P$ into $m\ge2$ nonempty sets we obtain
$$
 \boxed{\ (m-1)\delta+\sum_{S\in\mathcal P}\sum_{k\notin S}x_kP_k(S)
           \le 1-\sum_{S\in\mathcal P}x(S)^2.\ }                 \tag{20}
$$
This works for an out- or in-neighborhood and its complement, the head classes, or arbitrary unions of classes. For a singleton $v$ the last term includes at least $3x_vM_v$, where $M_v$ is the mass of gaps $k$ with no two-path $k\to *\to v$. This recovers the bound in the question with a weak inequality. Strictness needs a positive penalty or a strictly negative deletion.

**PROVED · What equality would cost.** If $(n-1)\delta=1-\|x\|^2$, then every singleton deletion has value zero and every singleton penalty vanishes. Necessarily $e_v=\delta$ for every $v$. Every row has at least two active heads. For a unique nonholding head delete that head to get a positive penalty. For a unique holding head delete a gap of the row. Such a gap exists since otherwise the nonempty outset could reach neither the vertex nor its nonempty inset. Moreover a nonholding row must have at least four active heads. For each active $v\in O_k$, zero $P_k(\{v\})$ requires another active head entering $v$, so the active heads contain a directed cycle.

There is a further differential restriction. On any line $x+\tau u$, $u\in U$, all old active ties persist locally. For each $k\ne v$ a choice giving $P_k(\{v\})=0$ continues to give zero, because it was active and the missed set was empty by positivity. Thus (19) on this line gives $J_{-v}=J-e_v$ identically near zero. Both $J_{-v}$ and $J$ attain maxima there. Differentiating for every $v$ gives
$$
 (P_\sigma B+3A^T)u=-\delta\operatorname{diag}(x_v^{-2})u,\qquad x^Tu=0.    \tag{21}
$$
The second assertion follows by summing the derivatives of $e_v$. Comparing the quadratic coefficients for $J_{-v}$ also gives
$$
 \|u\|^2-\delta\sum_i u_i^2/x_i^2\le-\delta u_v^2/x_v^2
 \quad\text{for every }v .
$$
In particular equality is excluded whenever $x$ is not orthogonal to $U$, or a row has too few active heads. A strict conclusion from summation alone would skip these equality issues.

### Local inertia

**PROVED.** The symmetric part of $H_\sigma$ has trace $n+\#\{i:\sigma_i=i\}$ by orientation. Its nonnegative index on the zero-sum space is at most $\ell_0$ by strict curvature. Trace alone leaves the multiplicities undetermined. A local bound uses the actual rank of the tie equations.

For any vertex set $W$ let $\ell(W)$ be the rank of all active head differences $B_{j,*}-B_{j',*}$ restricted to columns in $W$. Let $a(W)$ be the number of distinct head classes selected by the rows in $W$. Write $n_{\ge0}$ for the number of nonnegative eigenvalues including multiplicity. Then
$$
 n_{\ge0}\big(I+\tfrac32(A_W+A_W^T)\big)\le\ell(W)+a(W).          \tag{22}
$$
On vectors supported in $W$ impose the tie differences and one zero mass sum on each selected-class fiber. These imply zero total and make $u^TP_\sigma Bu$ vanish by grouping. The nonnegative spectral subspace of the displayed matrix cannot intersect this kernel nontrivially. When all members of $W$ can hold, choose their holds. Then curvature there is twice the unselected quadratic, and only the single total constraint is needed in addition to the ties, replacing $a(W)$ by one.

## 8. PROVED · Eliminating the forest variables by ordered head classes

The following gives one rational candidate per ordered partition, with no forest variables in the calculation. The classes must still be those of **all** active heads. Order them by increasing score with arbitrary ordering of equal levels. For each proper nonempty prefix $L_j$ set
$$
 H_j=V\setminus L_j,\quad \partial_j=\{i\in H_j:O_i\cap L_j\ne\varnothing\},
 \quad \phi_j=\mathbf1_{H_j},\quad \psi_j=\mathbf1_{H_j\setminus\partial_j}.
$$
Then $P_\sigma\phi_j=\psi_j$ for every active selector. A row meeting the prefix cannot select a head outside it even in a score tie, since its active heads would then be in the same class. In particular the stationary head marginal satisfies $w(L_j)=x(L_j)+x(\partial_j)$.

Here $p,r$ may be signed and write $\Pi=\sum p$. If $\Pi=0$, the nonzero vector $p$ is in $U$ with zero quadratic form, impossible. For $\Pi\ne0$ define
$$
 z_j=B^{-1}\phi_j-r(H_j)p/\Pi,\qquad
 D_j=2r(L_j)-2p(L_j)-p(\partial_j),\quad
 Q_{ij}=-\tfrac12[z_i^T(\phi_j+\psi_j)+z_j^T(\phi_i+\psi_i)] .
$$
The $z_j$ are a basis for $U$, since the prefix steps together with the constant vector are independent after applying $B$. Thus $Q\succ0$ by strict curvature. Let $\Delta_j\ge0$ be the successive differences of class scores, now unrelated to order defect. Then
$$
 x=p/\Pi+\sum_j \Delta_j z_j,\quad
 \lambda=2/\Pi+D^T\Delta/\Pi-\Delta^TQ\Delta .
$$
Indeed $Bz_j=\phi_j-r(H_j)\mathbf1/\Pi$. Pairing $H_\sigma z_j$ with $p$ gives $D_j$, and the other cross term vanishes since $H_\sigma p=2\mathbf1$. Both signs of every basis perturbation preserve all active ties locally. Differentiation gives
$$
 \boxed{\ 2\Pi Q\Delta=D,\qquad
 \delta=\frac{D^TQ^{-1}D-8\Pi(\Pi-1)}{4\Pi^2}.\ }                \tag{23}
$$
For $b=1$ interpret the quadratic term as zero. That case is already a strict CH equalizer. Otherwise actual constancy of all scores would give $\Delta=0$ and again a strict CH witness. For nonconstant scores and $\Pi>0$, $D^T\Delta>0$, so at least one proper prefix with a positive score jump requires $2r(L)>2p(L)+p(\partial L)$.

**PROVED · Coupling to the tensor and deletion.** Each $i\in H_j\setminus\partial_j$ and $v\in L_j$ has either $v\to i$ or a two-path $i\to u\to v$ with $u\in\partial_j$. Indeed $i\to v$ is absent. If they are a gap, insertion $v\to i$ would violate the necessary $m_v>t_i+3x_i$, so is unsafe. The two possibilities are disjoint by triangle exclusion. This covers the whole rectangle by reverse arcs and the rectangles $(I_u\cap(H_j\setminus\partial_j))\times(O_u\cap L_j)$, which can overlap each other.

Deleting $L_j$ costs at least $x(\partial_j)\Delta_j$ in (20), because each boundary tail must switch above the prefix. For the partition into head classes each nonholding tail incurs at least its mass times the score increase to its cheapest allowed head outside its minimizing class when that class is deleted. More generally put $\mathcal R(\mathcal P)=\sum_{S\in\mathcal P,k\notin S} x_kP_k(S)$. The simultaneous squeeze is
$$
 0<D^TQ^{-1}D-8\Pi(\Pi-1)
 \le \frac{4\Pi^2}{m-1}
 \left[1-\sum_{S\in\mathcal P}x(S)^2-\mathcal R(\mathcal P)\right].       \tag{24}
$$
All quantities now come from the graph and ordered partition. One can reject a partition by (22), failure of positive definiteness, signs, inconsistency of the reconstructed active classes, (24), or the rectangle test. Conversely a retained positive vector with its actual active classes, scores and positive value already exhibits a violation on that graph. There is no need to infer existence from a relaxed price system.

**OPEN.** These tests do not prove that every tied partition is impossible. In particular (22) and the trace do not independently bound the number of ties from above. The costs in (24) depend on the actual geometry of the classes.


## 9. PROVED · A light-degree lattice and an exact energy transfer at tightness

Use the exact class of [Turn 10, Theorem A](dag_turn10_trackA.md). The heavy and light orders are $s,l$, with $l=qK_0s$, $s\equiv1\bmod q$. Write $u$ for the internal heavy indegree, $v$ for the internal light outdegree, $n=1+qd_0=s+l$. Put
$$
 G=J_0(qK_0+1),\qquad \gamma=1+qG=H/\ell,\quad
 \alpha=1+qu-s>0,\qquad \beta=1+qv-l>0.
$$
Here $H,\ell$ are the two normalized prices. Use $h_i=s-[i\in S]-q|I_i\cap S|$ in this section. By the exact count equation $c_i=G h_i$, so $\sum h_i=0$, $h_S=-\alpha$ and $h_i\equiv1\bmod q$ on $L$. The two column sums split exactly as
$$
 B^T\mathbf1_S=s\mathbf1-h,\qquad B^T\mathbf1_L=l\mathbf1+\gamma h.
$$
Consequently for $b_i=|I_i\cap L|$, $i\in L$,
$$
 \boxed{\quad 1+qb_i-l=\gamma h_i,\quad b_i\equiv l/q+G\pmod\gamma,\qquad
                 \gamma\alpha=qK_0\beta.\quad}                   \tag{25}
$$
For the last identity sum over $L$ and use $\sum_L h_i=s\alpha$. With $g_0=\gcd(K_0,1+qJ_0)=\gcd(qK_0,\gamma)$ one gets $\gamma/g_0\mid\beta$, $qK_0/g_0\mid\alpha$. If the internal light indegrees are not constant their spread is at least $\gamma$. If constant, $\beta/\gamma$ is a positive integer congruent to one modulo $q$.

Equation (6) at $\Delta=0$ now gives a signed transfer between the two classes,
$$
 \boxed{\quad
 \sum_S E_i=\frac{qG}{n^2}\|h\|^2,\qquad
 \sum_L E_i=-\frac{q\gamma G}{n^2}\|h\|^2 .\quad}                \tag{26}
$$
Indeed these sums are $-qG/n^2$ times the pairings of the respective column sums with $h$. Thus
$$
 \min_L E_i\le-\frac{q\gamma G}{ln^2}(s\alpha^2+l).
$$
For a sharper lattice bound let $\bar h=\beta/\gamma$ and $a=1+q\lfloor(\bar h-1)/q\rfloor$. Summing $(h_i-a)(h_i-a-q)\ge0$ over $L$ gives
$$
 \sum_L h_i^2\ge l\left[\bar h^2+(\bar h-a)(a+q-\bar h)\right].
$$
One can use the larger of this bound and $l$ in (26). On the near-tight family of §4 the displaced cut equation of Turn 10, (6) instead has an order-defect term. In particular the heavy internal excess is $1-qt-qk<0$. Neither (25) nor the pure signed transfer (26) follows there.

**BARRIER / KILLED · The equalities alone are consistent without girth.** Let $K_0=J_0=1$, $k=q+2$, $s=1+qk$, $l=qs$, $u=k+1$, $v=s+q+1$. Use internal cyclic intervals of those widths. For each light vertex $j$ numbered from zero let heavy vertices $j,\ldots,j+k-1$ enter it and let it enter heavy vertex $j+k$, all heavy indices modulo $s$. The cross sets are disjoint. Both internal widths are below half their orders. Each heavy vertex has $qk$ cross exits, each light vertex one, giving common outdegree $(s+l-1)/q$. Here $h_S=-q$, $h_L=1$, $\alpha=q$, $\beta=\gamma$ and $nr$ is $\gamma/(q+1)$ and $1/(q+1)$ respectively. The heavy interval admits a short cycle since $qu>s$. This family attains the light mean bound and the minimum allowed light lattice value. Thus (25)–(26) are exact obstructions to candidate data, but alone cannot contradict the two strict internal excesses. I do not establish any necessity that a proof must work solely on the internal subgraphs.

## 10. PROVED · A finite all-weight certificate for the threshold inequality

For a fixed graph it suffices to treat induced strongly connected supports $T$ with at least two vertices. Indeed if the threshold inequality fails, take a smallest induced subgraph on which it fails. The truncation, positivity and terminal component arguments of §5 apply without changing any arcs. Scale $b=1$. Among all minimizers on that subgraph choose one maximizing the number of indices with $q(Ax)_i\le1$, and let $S$ be this set. Write $A_S$ here for the rows indexed by $S$ with all columns of $T$, $v=A_S^T\mathbf1$, and put
$$
 H=F+qh A_S^TA_S.
$$
The following stricter alternative holds,
$$
 \boxed{\ H\succ0,\quad Hx=hv,\quad x>0,\quad
 S=\{i:q(Ax)_i\le1\},\quad |S|-1-qh\, v^TH^{-1}v<0.\ }           \tag{27}
$$
The linear system and semidefiniteness follow from (15). To prove definiteness, suppose $Hz=0$ for $z\ne0$. Choose the sign with a negative coordinate. Move from $x$ along that direction until the first vanishing coordinate or the first outside row attaining the threshold. Until then the quadratic using full squares on $S$ and zero on the other rows is constant by stationarity. It bounds the true objective from above. Since the starting point is a global minimum, equality persists, so no row in $S$ can leave it strictly. The endpoint contradicts minimal support or maximality of $|S|$. Finally $Y=|S|-qv^Tx$ gives the last inequality. Conversely any such solution is a strict failure on its induced graph. A failure on an induced graph need not automatically lift to its parent, which is why the test proves the inequality simultaneously on **all** induced graphs when no such pair survives.

A positive diagonal of $H$ requires each vertex of $T$ to receive an edge from $S$. For every support passing this test the lab eliminates the bordered integer matrix
$$
 \begin{pmatrix} H&v\\ qh\,v^T&|S|-1\end{pmatrix}.
$$
It requires positive leading pivots through $H$ and a negative last Schur complement. Fraction-free elimination here uses positive previous leading minors as divisors. Surviving systems are solved rationally, checking strict positivity and all threshold comparisons, with equality assigned to $S$.


**PROVED · Exhaustive rational results at $q=3$.** In the following table the third column counts pairs remaining after the positive-diagonal test. The fourth counts systems with the indicated strict signs on the pivots and last Schur complement. The fifth additionally requires the solution and active set in (27).

| Input | Strong induced $T$, size at least two | Covering pairs $(T,S)$ | Matrix candidates | Violations |
|---|---:|---:|---:|---:|
| Five-label masks $(4,17,8,2,5)$ | 3 | 5 | 0 | 0 |
| $D_6=(2,8,11,16,33,7)$ | 6 | 15 | 0 | 0 |
| Prime10 | 213 | 3,691 | 22 | 0 |
| base10 | 174 | 2,363 | 55 | 0 |
| Mirror14 | 3,749 | 375,557 | 242 | 0 |
| Best14 | 7,468 | 809,765 | 783 | 0 |

All six graphs and their induced subgraphs satisfy the threshold inequality at all weights. This part is finite enumeration, independent of the numerical searches.

**PROVED · All-weight $\Gamma$ on the six graphs.** For the five-label example, $D_6$, Prime10 and Mirror14 use the face-complete $J_3$ certificates of [Turn 10, §5](dag_turn10_trackA.md). The lab additionally runs the same signed dual splitting proof for base10 and Best14. For clarity, use states $(i,j)$ with $j\in C_i$, and $G_{ij,ab}=B_{ia}+B_{ja}+B_{ai}+B_{bi}$. On each nonempty tail face a positive maximum would give a nonnegative vector $v$ of mass below $1/4$ with $Gv\ge1$ and equality on its positive entries, by averaging active gradients and rescaling. At a node with available columns $C$ and forced equality rows $R$, a vector $z$ nonnegative off $R$, $G_{*,C}^Tz\le1$, $\sum z\ge1/4$ excludes this possibility by pairing. Otherwise split an undecided state into deleting its column or requiring row equality. All rows here are restricted to the current tail face, while heads retain the original allowed sets. The solver proposes splits and prices, and each terminal inequality is checked rationally.

| Input | Nonempty faces | Nodes | Maximum depth | Leaves | Leaves with negative prices |
|---|---:|---:|---:|---:|---:|
| base10 | 1,023 | 1,025 | 1 | 1,024 | 1 |
| Best14 | 16,383 | 16,963 | 5 | 16,673 | 289 |

This proves $J_3\le0$ on the two additional graphs. Equation (8) now proves $\Gamma\le0$ for every weight vector on all six. In particular all six are allowed as leaves of **any** interval tree in Theorem 4 at cutoff three. This includes both controls where the single universal state-price relaxation failed. The argument does not assert $J_3$ closure for arbitrary non-interval parents.

## 11. PROVED · Reproduction and finite scope

Run [the lab](dag_turn12_trackA_lab.py) from this directory with

~~~sh
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn12_trackA_lab.py
~~~

The seed search uses asymmetric safe edits and resaturation, with separate annealing objectives for the linear and quadratic ratios. Substitution proposals use the compressed outer matrix. Blocks include independent sets, crowns, near-tight intervals, named examples, and previous composites. A size budget of 100 leaf references per sampled tree keeps exact rational replay practical. The separate prescribed tests include three 24-level chains at label 1 of base10 and 560 eligible single placements across base10, Mirror14, Best14, Prime10, $S_5$ and $C_5$. Here $C_5$ is an interval control. The independent-size theorem in §3 is symbolic and has no search cap.

| $q$ | Root proposals | Retained exact roots (prime) | Substitution proposals | Eligible by screening | Exact final trees | Exact distinct composite nodes |
|---|---:|---:|---:|---:|---:|---:|
| 3 | 14,400 | 34 (31) | 9,000 | 7,397 | 248 | 305 |
| 4 | 14,400 | 15 (15) | 9,000 | 5,475 | 73 | 107 |

The printed minima for the final trees are exact fractions. In the order $E/d,E/\Phi(d)$ they lie in the following rational intervals, endpoints in millionths,
$$
 q=3:\quad (-647107,-647106),\ (-604569,-604568),\qquad
 q=4:\quad (2538095,2538096),\ (2430460,2430461).
$$
No retained $q$-free input violated the proposed compensated bound or had negative persistent bracket. No assertion about the global optimum follows. The family (5) is stronger than these particular sampled trees.

The sinkless search uses projected ascent, graph mutations and constrained quadratic refinement with variables for the minima. It replays integer weights after rounding, always recomputing actual minima. The independent threshold search uses a bound-constrained optimizer and rational replay. Counts include repetitions.

| $q$ | Exact sinkless $\Gamma$ probes | Exact zeros | Positive | Exact threshold probes | Below threshold |
|---|---:|---:|---:|---:|---:|
| 3 | 378 | 88 | 0 | 657 | 0 |
| 4 | 208 | 48 | 0 | 609 | 0 |
| 5 | 192 | 47 | 0 | 606 | 0 |
| 6 | 153 | 29 | 0 | 600 | 0 |

The lab also checks 1,092 proper subset deletions, the ordered-partition expansion and gradient, 288 independent parameter choices for (7), the symbolic signs for (5), prime lifts, the reverse commutator calculation, the interval and substitution formulas, the gradient at the named equalizers and the short-cycle controls. Floating scores guide discovery only. In particular passing a search means passing its exact replays, not proving an inequality on a continuum. The all-weight claims above use separate proofs.

**OPEN · Remaining closure problem.** Any size-independent modulus in Theorem 1 suffices. A proof of the threshold inequality on the prime systems (27) would suffice independently. The remaining $J_3$ obstruction must pass (19)–(24), including the full active ties. None of these three alternatives is eliminated in general here.

