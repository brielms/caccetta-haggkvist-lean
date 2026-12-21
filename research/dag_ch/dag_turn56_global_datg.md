# Turn 56 · Reverse degree laws, interacting insertions and tight substitutions

**OPEN.** I do not prove unrestricted Caccetta–Häggkvist (CH), the sharp cubic, or its higher-cutoff counterpart. I obtain stricter necessary conditions at a negative infimum, a separation between two insertion tests, and an exact answer to the five-site boundary question.

**PROVED · Main conclusions.**

1. Every optimal price vector has a pointwise cap, with no exceptional-mass term. On a negative minimizing sequence the reversed price law, after deleting vanishing mass, satisfies a **uniform** degree equation at every remaining vertex. The trace adjustment in this equation matters when feeding the law back into the infimum.
2. Interactions give a copositivity inequality between two different mixed triangle counts. The full single-site gain can tend to zero on ordinary graphs while a balanced interacting block improves the objective by a fixed amount. This separation persists in the open density range \((1/3,3/8)\). On each of six cyclic examples one can even start with a strictly losing menu of new cuts and improve using an internal graph with at least the old return density.
3. Prime orientations approach a hypothetical negative infimum. More strongly, a tight cyclic substitution with cell masses \(x_i\) has defect at least \(D_*\sum_i x_i^q\) for the CH objectives. This includes heterogeneous substitutions and all cutoffs. The same multiplier works for the sharp \(q\)-return objective with its own infimum.
4. A global lower bound from weighted MaxCut on gap neighborhoods proves the sharp sign for the alternating family, the two-row switches and a nonuniform soft source example. A modified six-cycle **kills its universal sign even on doubly regular orientations**. Imposing the exact row balance changes the test.
5. The maximum density in the specified 317-variable conditional-outdegree relaxation is **irrational of degree 19**, approximately \(0.3610793453822\). Section 7 gives exact algebraic certificates and proves global optimality by thinning.

**PROVED · Conventions.** Each status label covers the associated claim and argument. “KILLED” marks a refuted assertion, “BARRIER” a limitation. The [standalone lab](dag_turn56_global_datg_lab.py) verifies the finite arithmetic. Neither a numerical optimization status nor a rounded algebraic number is a premise.

## 1. PROVED · The limiting dual has a uniform reverse degree law

Use the notation of [Turn 55 §7](dag_turn55_global_datg.md). For an ordinary oriented graph \(A\) with zero diagonal and row sum \(d\), put \(a=d/n>1/q\). Define
\[
 \begin{split}
 T_j&=\operatorname{tr}(A^j)/n^j,\quad T_\Sigma=\sum_{j=3}^q T_j,\quad
 L=\sum_{j=3}^q(6/j)T_j,\quad D=L-f(a),\\
 f(a)&=\frac{6}{q5^{q-1}}\left(\frac{(a-1/q)_+}{4}\right)^r,\quad
 r=\lceil(5q-3)/2\rceil,\quad H=f'(a)/6,\\
 W&=\sum_{\ell=1}^{q-2} A^\ell/n^{\ell-1},\qquad
 t_j=(AWA)_{jj}/n^2 .
 \end{split}                                                       \tag{1}
\]
At three we also use \(f=(3a-1)_+^2\), in which case \(H=3a-1\). Write \(T=T_3\) at three. All indices of \(t\) denote vertices. We have \(n^{-1}\sum t_j=T_\Sigma\). The entry bound \(0\le W_{ij}\le M\) holds with \(M=2\), or 1 at three.

Let \(D_*\le0\) be the infimum over all finite probability kernels \(C\) with zero diagonal, \(C\ge0,\ C+C^T\le J\), using the actual minimum score, \(T_j=\operatorname{tr}((CX)^j)\) and \(X\) the diagonal matrix of masses. Turn 55 (17)–(19) and Turn 54 (28)–(29) give the ordinary outregular approximations and the descent estimate. Specifically, for probability prices \(\pi\) let
\[
 \Gamma=\min_\pi\max_{R\cap S=\varnothing,\ |R|=d}
 \left\{H\pi(S)-\frac{\mathbf1_R^TW\mathbf1_S}{n^2}\right\}
                 -(aH-T_\Sigma).
                                                                    \tag{2}
\]
Then \(0\le\Gamma\) and \(2\Gamma^2/(5q^2)\le D-D_*\), also valid at the sharp cubic slope. The CH objective in (1) has universal nonnegativity equivalent to CH at cutoff \(q\).

### 1.1. PROVED · Exact price cap by an exchange at a tight cut

For **every optimal** \(\pi\),
\[
 \boxed{\qquad n\pi_i\le K:=\frac{M}{H}+\frac1{1-a}\quad(i\in V).\qquad}       \tag{3}
\]
Take an optimal primal mixture. Its support consists of maximizing cuts at these prices. For each \(\pi_i>0\), the entrance probability equals the minimum entrance probability, which is at most \(1-a<1\). Thus there is a maximizing cut missing \(i\) from \(S\). If \(i\notin R\), adding it costs at most \(Md/n^2\). Otherwise remove it from \(R\) and replace it with a least-priced \(k\notin R\), so \(\pi_k\le1/(n-d)\). Add \(i\) to \(S\) and remove \(k\) if necessary. The extra unnormalized cost is at most \(M(d+|S|)\le Mn\), from the new head and the new tail. Optimality gives (3). In particular \(\sum\pi_i^2\le K/n\). This argument uses primal complementary slackness and removes the additive error in Turn 55 (6).

**PROVED · Quantifiers.** Suppose \(D_*<0\) and take \(D\to D_*\). Then \(f(a)\ge |D_*|/2\) eventually. Thus \(H\) and \(a-1/q\) are bounded below for this fixed problem, \(K\) is bounded above, and \(\delta=\Gamma/H\to0\). Any prescribed positive error budget bounded away from zero on the resulting compact parameter range can be met. This includes every fixed positive power of \(H|D|\). A positive function with infimum zero on that range need not have this property. No rate in \(n\) is asserted.

### 1.2. PROVED · Delete once and control every surviving column

Write \(\tau=T_\Sigma/H,\ c=a-\tau,\ r_j=\pi(I_j)-t_j/H-c\), where \(I_j\) is the set of predecessors of \(j\). Using \(O_j,I_j\) in (2) gives \(r_j\le\delta\) and \(\sum r_j=0\). For \(\eta>0\) take \(E=\{j:r_j<-\eta\}\), \(V_0=V\setminus E\), \(\beta=\pi(E)\). Then
\[
 |E|/n\le\delta/\eta,\qquad
 \beta\le K\delta/\eta,\qquad
 \boxed{\quad
 \left|(A^T\pi_0)_j-c-t_j/H\right|\le \max(\eta,\delta)+\beta
           \quad(j\in V_0).\quad}                                \tag{4}
\]
Here \(\pi_0\) is conditioned on \(V_0\) when \(\beta<1\), and extended by zero. Conditioning changes the mass of any set by at most \(\beta\). For example take \(\eta=\sqrt{K\delta}\) when \(\delta>0\). For \(\delta=0\) take all vertices. Zero-price survivors may be omitted when forming a positive law.

At the CH objective let \(\epsilon=a-1/q\). Then
\[
 \tau\le(q/6)L/H
       = (q/r)\epsilon - q|D|/(6H)
       \qquad (D<0).                                               \tag{5}
\]
Thus the minimum reverse degree on the restricted support exceeds \(1/q+(1-q/r)\epsilon\) eventually, with room from the last term. At three this gives the proposed strict \(1/3+\epsilon/2\). Simultaneously the **original** law conditioned on the same vertices loses at most \(\delta/\eta\) of any row degree. For the sharp cubic the corresponding general lower bound before errors is \((1-a)/2+|D|/(2H)\). It need not exceed a third by this calculation.

### 1.3. PROVED · Exact trace feedback and its limitation

Put \(s_j=(A^T\pi_0)_j\) on the positive support, and let \(0<b\le\min s_j\). Define \(z_j=b\pi_{0j}/s_j\). Scale row \(j\) of the restricted reverse matrix by \(b/s_j\). This preserves pair feasibility and attains score \(b\). Cyclic permutation in each trace and transposition give
\[
 \boxed{\quad
 \sum_{\ell=3}^q\frac6\ell\operatorname{tr}
       ((A\operatorname{diag}z)^\ell)\ \ge\ D_*+f(b).
 \quad}                                                           \tag{6}
\]
The left side uses the unnormalized \(z\). For instance each trace is at most \((K/(1-\beta))^\ell T_\ell\) by (3). Equation (4) supplies the more informative individual denominators \(s_j=c+t_j/H+o(1)\), uniformly. One can use the actual minimum in (6), even if it exceeds the guaranteed floor.

**BARRIER · A bounded price density alone cannot finish this comparison.** At three put \(x=T/f(a)\in[0,1/2)\) for the weak objective. Since \(\tau=\epsilon x\), the right side at the guaranteed limiting floor \(b=c\), divided by \(f(a)\), is
\[
                      2x-1+(1-x)^6+o(1).
\]
It is negative, for example, at \(x=1/4\). At the sharp slope the corresponding expression is \(2x-1+(1-3x)_+^2+o(1)\), negative for every \(0<x<1/2\). These comparisons use \(D=D_*+o(1)\). Even a zero reverse trace would pass (6) when the right side is negative. A feedback contradiction requires a better floor, a different reweighting, or additional restrictions on the trace ratio.

## 2. KILLED · An absolute price bound from small gain alone

**PROVED · Exact optimal prices can concentrate.** Take an integer \(k\ge2\), \(m=k^2,\ n=m(3k+2),\ d=m(k+1)\), and the ordinary cyclic interval of steps \(1,\ldots,d\). Then \(h=3d-n=m,\ z=n-2d=mk,\ \epsilon=1/[3(3k+2)]\). Give price \(m/n\) to the multiples of \(m\) and zero elsewhere. At the weak slope \(nmH<1\), so a head with even one incoming arc from the exits earns strictly negative net revenue.

For any \(d\) exits, split their complement into cyclic runs of lengths \(l\). The free heads in a run are its last \((l-d)_+\) positions. At most one run contributes since \(n-d<2d\). Thus the free heads lie in an interval of length at most \(z\), with price at most \(z/n\) since \(m\mid z\). Consecutive exits achieve that bound, and averaging their translates certifies the matching lower value at **all** prices. Hence
\[
 \Gamma=T-Hh/n\longrightarrow0,\qquad
 T=(h+1)(h+2)/(2n^2),\qquad
 n\|\pi\|_\infty=n\|\pi\|_2^2=m=\Theta(H^{-2/5}).                 \tag{7}
\]
Uniform prices are also optimal. The example refutes an absolute bound on *every* optimizer from small raw gain. It has positive defect and large \(\Gamma/H\).

**PROVED · Even small normalized error permits concentrated approximate prices.** Now take \(m\ge3,\ n=3m^4+2m,\ d=m^4+m\), the same periodic prices and the sharp slope. Each contributing head has fewer than \(m^2\) incident tails, since \(n^2H\pi_i\le m^2\). Cover the contributing heads by their length-\(d\) cyclic intervals ending at those heads, including the endpoint. Each interval contains fewer than \(m^2\) exits. Take an inclusion-minimal subcover of their **union**. No point is covered three times, because of three equal intervals through a point the middle one lies in the union of the extremes. Hence at most \(2n/d<6\) intervals remain. The union has length at most \(n-d+6m^2<n\). Cut the circle at a missing position. There are at most two components since each has length at least \(d\). In a component of length \(l\) all original endpoints occupy its last \(l-d+1\) positions. Their total price is bounded by \((n-2d+6m^2+2m)/n\), using periodicity, with the rounding allowance \(m\) per component. Thus even the maximum earning at these prices, minus baseline and divided by \(H\), is at most
\[
                    (6m^2+2m)/n+T/H=o(1).
\]
The same price norms diverge. This second statement concerns approximate dual feasibility.

**OPEN.** Neither example is a negative minimizing sequence. Equation (3) gives a uniform-in-order bound on such a sequence. Whether an absolute constant independent of the limiting slope can be imposed there is unresolved.

## 3. PROVED · Simultaneous exchanges and the exact limiting cut condition

Let \(e(U,V)=\mathbf1_U^TW\mathbf1_V\), allowing intersections in intermediate expressions. At \(R_0=O_j,S_0=I_j\) exchange exits \(U\) out and \(V\) in, and entrances \(C\) out and \(B\) in. Use actual set differences, \(|U|=|V|\), and require the two final sets disjoint. In \(n^2\) units the gain over the original cut is
\[
 \begin{split}
 &n^2H(\pi(B)-\pi(C))
  +e(U,S_0)-e(V,S_0)+e(R_0,C)-e(R_0,B)\\
 &\hspace{20mm}+\boxed{e(U,B)+e(V,C)-e(U,C)-e(V,B)} .            \tag{8}
 \end{split}
\]
This follows by multiplying the two differences. The term \(e(V,C)\) refunds precisely the arcs sent by incoming replacement tails to removed heads. The maximum of the entire expression at \(j\) is \(n^2H(\delta-r_j)\), since every disjoint cut can be reached. Its mean is \(n^2\Gamma\). One-sided KKT bounds do not control the boxed term separately.

On the six step sets of Turn 55 §3 the lab requires one actual change of each set, new exits, positive cost, and equal sizes \(d,d\). The exact maximum improvements in arc units at uniform prices are \(3,2,3,2,3,2\) in order \(16,17,19,20,22,24\). Translation gives balanced primal mixtures. The first five returned maximizers gain one unit from the boxed term. The 24-site maximizing witness loses one unit there. The term has no prescribed sign.

### 3.1. PROVED · A fractional quantile inequality stable under blowup

Use normalized counting measure \(\mu\) and price density \(p_i=n\pi_i\). For arbitrary \(0\le s\le1\) with \(\int s\le1-a\) let \(b_s(i)=\int_j W_{ij}s_j\). Define
\[
 \mathcal C_a(s)=\sup_{\lambda\in[0,M]}
 \left\{a\lambda-\int_i(1-s_i)(\lambda-b_s(i))_+\right\}.          \tag{9}
\]
This is the cost of filling \(a\) exit mass at the lowest \(b_s\) values with capacities \(1-s_i\). Indeed the formula is a lower bound for any fill, with equality by filling up to a quantile and splitting ties. At **every** optimal discrete price one has
\[
 0\le \max_s\{H\int p s-\mathcal C_a(s)\}-
          (aH-T_\Sigma+\Gamma)\le M/(4n).                        \tag{10}
\]
For the upper bound fix a fractional exit \(r\), \(\sum r_i=d\), and optimize entrances as \(s_i=(1-r_i)\mathbf1_{i\in J}\). With \(J\) fixed the earning is a quadratic. Round any two fractional coordinates by a mean-preserving random transfer to the endpoints of their feasible segment. The quadratic coefficient in the transfer is
\[
 [W_{ii}1_{i\in J}+W_{jj}1_{j\in J}
       -W_{ij}1_{j\in J}-W_{ji}1_{i\in J}]/n^2\ge-2M/n^2.
\]
The expected loss is at most \(2M/n^2\) times the transfer variance. The expected increase in \(\sum r_i^2\) is twice that variance. At most \(n/4\) total increase is possible, and the integer sum leaves no last fractional coordinate. Some rounded cut achieves the asserted bound. The lower bound uses the original menu.

For cell-constant kernels and prices, arbitrary equal replication leaves (9) and its optimized value unchanged by averaging each profile within each cell. The same holds after minimizing prices, by symmetry and convexity. Path matrices (1) replicate exactly under independent blowup. Thus along a negative minimizing sequence \(H\int p s-\mathcal C_a(s)\le aH-T_\Sigma+o(1)\) **simultaneously for all fractional entrances**, with equality in the supremum up to \(o(1)\). This is the exact asymptotic directed cut condition. It avoids guessing a circular order and covers correlated additions and deletions.

**BARRIER.** Section 4 constructs positive-defect inputs satisfying the limiting condition with a fixed positive distance from objective minimality. The condition by itself cannot characterize global minima.

## 4. PROVED · Interacting insertions detect a second obstruction

At three give new types \(u\) probabilities \(y_u>0\), profiles \(r_u,s_u\) against old sites and internal kernel \(B\), with the usual pair constraints and zero diagonal. Write \(\langle\cdot,\cdot\rangle\) for the old probability inner product. Let \(v\in[0,1]\) be the new mass. Define
\[
 \begin{split}
 C_1&=\sum_u y_u\int_{i,j}r_u(i) A_{ij}s_u(j),\\
 C_2&=\sum_{u,w}y_u y_w B_{uw}\langle r_w,s_u\rangle,\qquad
 T_B=\operatorname{tr}((B\operatorname{diag}y)^3).
 \end{split}
\]
An internal arc \(u\to w\) costs the overlap of **\(w\)'s exits with \(u\)'s entrances**. The actual score \(a_v\) is the minimum over the old scores \((1-v)a+v\sum y_us_u(i)\) and the new scores \((1-v)\int r_u+v(By)_u\). By counting the three positions,
\[
 T_v=(1-v)^3T+3v(1-v)^2 C_1+3v^2(1-v)C_2+v^3T_B .
\]
Consequently, with \(e=D-D_*\),
\[
  \boxed{\quad e\ \ge\ \max_{0\le v\le1}
        \{\,2(T-T_v)+f(a_v)-f(a)\,\}.\quad}                     \tag{11}
\]
This finite improvement is exact for the specified family, including score changes. The maximum uses a lower envelope of affine scores and polynomial pieces. With the original boosted profiles from Turn 55 §7.1, arbitrary feasible \(B\) only helps the score bound and the probability of at least two new sites is unchanged. Thus the uniform \(2\Gamma_q^2/(5q^2)\) guarantee survives at every cutoff. For all \(q\) the exact replacement in (11) is \(L-L_v\) for \(2(T-T_v)\), computing \(L_v\) by the powers of the full two-by-two block matrix times its mass diagonal. Internal arcs first enter with at least two new positions. They cannot strengthen the linear coefficient for fixed limiting profiles.

### 4.1. PROVED · A sharp mixed-cost inequality

Take \(\int r_u=a,\ \sum_u y_u s_u(i)=a,\ By\ge a\mathbf1\). For \(v<1\) the score is \(a\), and the trace formula extends continuously to the endpoint. Put
\[
                  X=C_1-T,\quad Y=C_2-T,\quad Z=T_B-T .
\]
Use the odds \(t=v/(1-v)\). The exact uniform test from this block is
\[
 e\ \ge\ \sup_{t\ge0}
       \frac{-2t}{(1+t)^3}\big(3X+3tY+t^2Z\big).                 \tag{12}
\]
In particular for **any varying sequence of such blocks** over a minimizing sequence, every subsequential limit of the three coefficients satisfies
\[
 \boxed{\quad X\ge0,\qquad Z\ge0,\qquad
          Y\ge-\frac2{\sqrt3}\sqrt{XZ}.\quad}                    \tag{13}
\]
For each fixed \(t>0\) pass to the limit in (12). A quadratic is nonnegative on the positive half-line exactly under (13), by the endpoint tests and its minimum when \(Y<0\). This includes \(X=0\) or \(Z=0\). The first variation at zero sees only \(X\). A negative \(Y\) with \(X=0\) gives quadratic improvement even if \(Z>0\). For \(X>0,\ Y<0\), the choice \(t=2X/(-Y)\) gives improvement exactly when \(3Y^2>4XZ\).

**PROVED · Exact internal LP and the remaining nonlinear term.** At fixed profiles and masses write \(k_{uw}=\langle r_w,s_u\rangle\). In the second-order test minimize \(C_2\) over the internal rates with \(By\ge a\mathbf1\). The dual is
\[
 \max_{\lambda\ge0}
 \left\{a\sum_u y_u\lambda_u
   -\sum_{u<w} y_u y_w
       \max(0,\lambda_u-k_{uw},\lambda_w-k_{wu})\right\}.          \tag{14}
\]
Indeed the row constraints have multipliers \(y_u\lambda_u\), and each pair independently fills its unit triangle in the cheaper direction if the reduced cost is negative. Finite LP duality applies when the row constraints are feasible. For the full finite test \(Z\) is cubic in \(B\), so minimizing (14) alone need not optimize (12). For fixed \(B,y\), \(X,Y\) are bilinear in the two cross-profile arrays with linear balance and pair constraints. These formulas specify both the second-order LP and the exact higher-order test.

For a literal pair of new sites with one arc, its internal sink cannot satisfy \(By\ge a\mathbf1\) at positive \(a\). Equation (11) still applies. At fixed mass and target \(a\), the two exits must have masses at least \((a-vy_2)/(1-v)\) and \(a/(1-v)\) for the arc \(1\to2\). With two equally massive types, binary disjoint entrance profiles cannot be required to hit each old vertex with probability exactly \(a\in(1/3,1/2)\). The larger cyclic blocks below achieve exact balance without these losses.

**PROVED · A necessary combinatorial obstruction on near-optimal menus.** Suppose the menu already has exact cross balance. Make one resource of size \(y_u y_w\) per unordered pair of distinct new types. Let it supply tail \(u\) only if \(k_{uw}\le h\), and tail \(w\) only if \(k_{wu}\le h\). Denote by \(N_h(F)\) the resources eligible for at least one member of a set \(F\) of tails. For every \(t>0\) such that
\[
     ah < T- X/t-t(a^2-T)/3-e(1+t)^3/(6t^2),                     \tag{14a}
\]
there must be a set of tails \(F\) with
\[
     \sum_{\{u,w\}\in N_h(F)} y_u y_w < a\sum_{u\in F}y_u .        \tag{14b}
\]
Otherwise the capacitated Hall inequalities supply exactly \(ay_u\) to every tail. To see this, connect the source to resources with their stated capacities, each resource to its eligible tails with unlimited capacity, and tails to the sink with capacities \(ay_u\). The minimum cut is the minimum over sink-side tail sets of their neighbor capacity plus the other tails' demands. Divide the resulting resource flows by \(y_u y_w\) to get feasible rates with \(By=a\mathbf1\). Then \(C_2\le ah\) and \(T_B\le a^2\) by dropping the closing edge. This contradicts (12). Thus at a limiting positive trace, every balanced menu with \(X\to0\) must eventually have a deficient set for any fixed threshold strictly below the limiting \(T/a\). One can take a small fixed \(t\) first. This is a condition on intersections of **different** cuts. For the neutral 19-site witness below all seven selected steps have overlap at most \(2/19\), and \(7\cdot2<15\), so those steps themselves certify the absence of such a deficiency at that threshold. This example has a genuine second-order descent.

### 4.2. PROVED · Finite adverse examples, including strictly losing first variations

On \(\mathbb Z/n\) use the six old step sets in the lab, in the order of Turn 55 §3. Give new labels uniform mass. At label zero replace exit \(i\) by \(h\) and entrance \(l\) by \(k\) in \(O_0,I_0\), obtaining disjoint \(R,S\). Translate both profiles. All exits are new. For each possible internal step \(w\) the intersection fee is \(|(R+w)\cap S|\). Pick the cheaper of each opposite pair, exclude involutions and take the \(d\) cheapest remaining. This minimizes \(C_2\) among cyclic oriented choices. It also solves (14) when there is no nonzero involution, or when a half-rate involution offers no improvement. In fact averaging preserves cyclic symmetry and the objective, and a half-rate involution supplies half a step of capacity. Sorting the available fees gives the fractional optimum, certified by a constant multiplier at the last selected fee. The proof of (14) itself does not assume integrality. The table claims only the oriented cyclic optimization.

The columns \(T,C_1,C_2,T_B\) here are multiplied by \(n^2\). The neutral column gives \((C_2,T_B)\) for a separate profile with \(C_1=T\). The last four columns refer to the strictly losing profile.

| \(n\) | \(n^2T\) | Neutral | \((i,h,l,k)\) | \(n^2C_1\) | \(n^2C_2\) | \(n^2T_B\) |
|---:|---:|:---|:---|---:|---:|---:|
|16|12|8, 6|3, 4, 13, 12|17|8|12|
|17|9|4, 3|8, 11, 9, 6|12|6|9|
|19|15|10, 21|15, 8, 4, 11|21|9|18|
|20|12|9, 27|13, 4, 7, 16|16|9|12|
|22|15|9, 6|7, 0, 15, 10|16|14|15|
|24|19|17, 19|1, 0, 7, 10|20|18|19|

Every strictly losing row has \(X>0,\ Z\ge0\) and violates (13). Every distribution on that specific orbit fails at first order, since the mean entrance mass is \(a\), so minimum coverage is at most \(a\) and all costs are \(C_1>T\). The interacting uniform distribution wins at the mass in §4.1. For example at 19 the internal graph itself is worse by six normalized defect units, yet \(3\cdot6^2>4\cdot6\cdot3\). The lab reconstructs the winning graphs and evaluates the actual weighted traces and scores. Other single-site cuts do win on these finite inputs.

**PROVED · Alternating and nested controls.** On the alternating graphs \((L,S,d)=(12,11,16),(16,13,20)\), keep the external incidences of each label. In its own interval cell of degree \(r\), move the last exit \(r\) to \(r+1\) and replace entrance \(-r\) by 0 in local coordinates. Use \(B=A\). This preserves column coverage by rotation, with new disjoint profiles. In units \(n^3\) the triples \((T,C_1,C_2)\) are \((306,212,212)\) and \((672,512,512)\), so \(v=1/2\) wins. Here the linear term already helps.

Lift any balanced example through a tight interval of order \(m\) by applying the entire construction inside each cell and keeping all outer joins. Mixed triangles cannot cross cells. Every one of \(T,C_1,C_2,T_B\) scales by \(m^{-2}\), and the common score becomes \((k+a)/m\) for \(m=3k+1\). Thus the example at 16 with strictly losing cuts survives inside every \(C_4[C_m^{1,\ldots,k}[A_{16}]]\). This test uses the interior coordinate that was invisible to the leading phase in Turn 55.

### 4.3. PROVED · Strict separation from the full first-order game

There exist ordinary outregular orientations with \(1/3<a<3/8\) and sharp \(\Gamma\to0\) on which the right side of (12) stays bounded below by a **positive constant**. Thus no modulus tending to zero with the full first-order gain can bound the interacting improvement on general positive-defect inputs.

**Proof.** Take \(\alpha=(3-\sqrt5)/2\), so \(3\alpha-1=\alpha^2\). In the constant probability kernel of rate \(\alpha\) on an atomless space, every exit profile of mass \(\alpha\) costs \(\alpha^2\int s\) and \(T=\alpha^3\). All earnings and the baseline at uniform prices vanish. Inserting a circular interval kernel of degree \(\alpha\), with its own interval rows and columns as cross profiles using the same circle coordinate, gives
\[
                   C_1=T,\qquad C_2=T_B=(3\alpha-1)^2/2<T .
\]
The last inequality has gap \(\alpha^3(1-\alpha/2)\). Thus at \(v=1/2\) the improvement in \(2T\) is exactly that gap.

Here is a finite justification. Orient unordered pairs independently with probability \(\alpha\) per direction. With probability tending to one every row degree is within \(o(n)\) of \(\alpha n\), and uniformly for **all** two sets the arc count differs from \(\alpha |R||S|\) by \(o(n^2)\). For example use thresholds \(n^{3/4},n^{7/4}\) and the bounded independent sum tail \(2\exp(-2t^2/N)\) for \(N\) terms in intervals of length one. A pair contributes at most one even for overlapping sets. Union bound over \(n\) rows and \(4^n\) pairs of sets, allowing \(O(n)\) diagonal error. The rooted trace converges in probability by the second moment, since distinct triples with disjoint sets of unordered edges are independent and only \(O(n^4)\) ordered pairs of triples can share an edge. Trim rows to a common \(d=\lfloor \alpha n-2n^{3/4}\rfloor\). The edits are \(o(n^2)\), preserving both limits. The uniform cut bound extends to fractional profiles by integrating their level sets.

Use the ordinary degree-\(d\) cyclic interval for the inserted graph and its rows and columns for the cross profiles. Its trace is \((3d-n+1)(3d-n+2)/(2n^2)\) by counting step deficits. The limits above follow on these ordinary graphs, and the **continuous** first-order test at uniform prices has error \(o(1)\) by the fractional cut bound. Finally substitute each instance at all four positions of an outer directed four-cycle. The new score tends to \((1+\alpha)/4\in(1/3,3/8)\). The constant-price substitution theorem of [Turn 54 (15)](dag_turn54_global_datg.md), with inner price \(3d/n-1\le d/n\), divides the continuous upper gap by 16. Discrete \(\Gamma\) is squeezed between zero and this bound. The improvement also divides by 16 by the preceding lift. This proves the assertion. \(\square\)

**BARRIER.** The example disproves first-order sufficiency for global optimality. It does not exhibit a negative stationary point. No claim of a strict first-order advantage from a fixed internal block is made.

**PROVED · An interacting pair beats every independent block at the same mass and score.** This comparison isolates the effect of a single arc from any benefit of using several profiles. Use an atomless old space of constant rate \(a\in(1/3,1/2)\), with \(T=a^3\), and require the final score to equal \(a\). At mass \(v\) an independent new block requires each exit mass at least \(a/(1-v)\) and average entrance coverage at least \(a\) everywhere. Consequently \(C_1\ge T/(1-v)\), and the minimum return is exactly
\[
                     T_{\rm ind}(v)=(1-v^3)T .
\]
Constant entrances \(a\) and exits \(a/(1-v)\) attain it for sufficiently small \(v\).

Give two new types equal weights and put in the single arc \(1\to2\). Let \(h=\pm1\) on equal old halves. For any \(0<u<(1-2a)/2\) use
\[
 s_1=a+uh,\quad s_2=a-uh,\qquad
 r_1=\frac{a-v/2}{1-v},\quad r_2=\frac a{1-v}-uh .
\]
For small positive \(v\) all pairs are feasible and every row has score exactly \(a\). Substitution gives
\[
        T_{\rm pair}(v)-T_{\rm ind}(v)
       =\frac34 v^2\big[a^2v-(1-v)u^2\big]<0
                 \quad\text{if }v<\frac{u^2}{a^2+u^2}.
\]
The sink's exits are negatively correlated with the source's entrances. This pays at second order, while the independent block saves only \(v^3T\). At \(a=\alpha\) above, \(u=1/12,\ v=1/32\) work, even though the full first-order gain vanishes. The same parameters work at \(a=7/20\).

These strict comparisons pass to all sufficiently large members of the corresponding trimmed ordinary sequences in the preceding proof, using their own \(a=d/n\) and even orders. The uniform cut error bounds the error in each \(C_1\) independently of the number of types. The old return error is \(o(1)\), and the pair overlap uses exactly equal halves. The comparison holds between insertions with soft profiles on these ordinary inputs. It concerns a fixed target score and mass. It does not compare independent blocks at other masses.

### 4.4. PROVED · The exact interaction cost at every cutoff

Write \(\mathsf X,\mathsf Y\) for the old and new probability diagonals. Define matrices on the new types by
\[
 P_0=B,\qquad (P_\ell)_{uw}=r_u^T\mathsf X(A\mathsf X)^{\ell-1}s_w
                   \quad(\ell\ge1).
\]
These are the averaged path weights from \(u\) to \(w\) through exactly \(\ell\) old positions. For every \(j\),
\[
 T_j(v)=(1-v)^j T_j+
 \sum_{k=1}^j\frac jk v^k(1-v)^{j-k}
 \sum_{\substack{\ell_1+\cdots+\ell_k=j-k\\ \ell_i\ge0}}
 \operatorname{tr}(P_{\ell_1}\mathsf Y\cdots P_{\ell_k}\mathsf Y).
 \tag{14c}
\]
Mark a new position in a cyclic word with \(k\) new positions. Its index has \(j\) choices and the old runs following successive new positions specify the displayed composition. Each word was marked \(k\) times. This argument counts positions even when site labels repeat.

For the balanced test of §4.1 put \(U_j=\operatorname{tr}(P_{j-1}\mathsf Y)\). The first and second coefficients of \(L(v)-L(0)\) are
\[
 \begin{aligned}
 b_1&=6\sum_{j=3}^q(U_j-T_j),\\
 b_2&=3\sum_{j=3}^q\left[(j-1)(T_j-2U_j)
       +\sum_{\ell=0}^{j-2}
       \operatorname{tr}(P_\ell\mathsf Y P_{j-2-\ell}\mathsf Y)\right].
 \end{aligned}                                                    \tag{14d}
\]
Exactly two terms per length contain \(B\). Thus minimizing \(b_2\) uses (14) with fee \(k_{uw}=\sum_{j=3}^q(P_{j-2})_{wu}\), and a factor of six on the optimized cost. At three, \(b_1=6X\) and \(b_2=6(Y-2X)\) in the notation of (12). Along a minimizing sequence with \(b_1\to0\) one must have \(\liminf\min_B b_2\ge0\) for any such balanced menus with feasible internal rates. Indeed all the traces in (14c) lie in \([0,1]\), so the remainder is uniformly \(O_q(v^3)\). A negative second coefficient bounded away from zero on a subsequence would give a fixed improvement by taking a sufficiently small fixed \(v>0\). This argument permits the number of types to diverge.

## 5. PROVED · A negative infimum repels tight cyclic substitutions

The tuple approximation in Turn 55 §7 already gives prime ordinary orientations tending to a negative \(D_*\). A module is a set to which each outside vertex has constant incidence. If a proper module contains distinct \(i,j\), fix \(z\) outside it. Prescribe a witness \(i\to w\to j\), with its incidence to \(z\) different from that of \(i\) to \(z\). The first two arcs force \(w\) inside the module and the last incidence forces it outside. This proves primeness. The following bound also addresses proximity to a product.

Take any complete substitution into the directed interval of order \(m=qk+1,\ k\ge1\), steps \(1,\ldots,k\). Use arbitrary positive cell masses \(x_i\) totaling one and arbitrary admissible inner kernels. Write \(a_i\) for their minimum scores and \(a=\min_i(o_i+x_i a_i)\), where \(o_i=\sum_{j=1}^k x_{i+j}\). For (1), and for the sharp cubic at three,
\[
                       \boxed{ D_{\rm product}\ge D_*\sum_i x_i^q. }            \tag{15}
\]
For the sharp higher-cutoff objective
\[
       (q-1)!\,T_q-(qa-1)_+^{q-1}
\]
on oriented graphs with no directed cycle shorter than \(q\), the analogous bound is \(D_*^{\rm sharp}\sum_i x_i^q\) using its own infimum. This is a substitution result, independent of the sign conjecture for that objective.

### 5.1. PROVED · Scalar transfer without a preceding-cutoff hypothesis

It suffices to handle \(b=qa-1>0\). Put \(s_i=x_i+qo_i-1\). The elementary pair bound \(a_i\le1/2\) gives
\[
 b-s_i\le x_i(qa_i-1)\le(q-2)x_i/2.
\]
For **all integer \(r\ge q-1\)**, let \(c=(q-2)/(2(q-1))\). We claim
\[
 x\big((b-s)_+^r-b^r\big)\ge
 r c\, b^{r-1}\left((x-s)_+^2-x^2-\frac{2xs}{q-2}\right)         \tag{16}
\]
when \(x>0,\ b>0,\ b-s\le(q-2)x/2\).

If \(s>x\), it suffices that \(b\le rcx+rs/(q-1)\), immediate from the cap. Otherwise put \(v=s/b\), \(F(v)=(1-v)_+^r-1+rv\). We need \(F(v)\ge rc(b/x)v^2\). Now \(b/x\le q/2\). The ratio \(F(v)/v^2\), continuously filled at zero, is nonincreasing because it equals
\(\int_0^1 (1-t)F''(tv)\,dt\) with nonincreasing second derivative almost everywhere. For \(r=2\) use \(F''(u)=2\mathbf1_{u<1}\). At \(v=2/q\), \(F(v)\ge 2r/q-1\ge 2rc/q\). This proves the claim up to that point, including negative \(v\). For \(v\ge2/q\), \(b/x\le1/v\) and \(rv-1\ge rcv\). This proves (16).

The sum of the brackets in (16) is nonnegative. For clarity set \(v_i=1/q-o_i\), let \(S\) shift by \(k\), \(M=\sum_{j=0}^{q-1} S^j,\ N=\sum_{j=1}^{q-2} S^j\). The consecutive windows partition the complement of one site, giving \(x=Mv\). The middle windows are its gaps, with gap mass \((q-2)/q-(Nv)_i\). Expanding the bracket sum gives
\[
             q^2\|v_+\|^2-\frac{q}{q-2}\langle x,Nv\rangle\ge0 ,
\]
since \(\langle x,Nv\rangle\le\langle Mv_+,Nv_+\rangle\le q(q-2)\|v_+\|^2\). Consequently
\[
                 \sum_i x_i(b-s_i)_+^r\ge b^r.                   \tag{17}
\]
The cap here uses only orientation. In particular higher cutoffs require no assumption of CH at \(q-1\).

### 5.2. PROVED · Defect and distance

All closed walks of lengths \(3,\ldots,q\) are internal. A walk changing cells would project after removing stationary steps to a short closed walk in the outer interval. Thus the return part in (1) is the sum of inner terms with multipliers \(x_i^\ell\) at length \(\ell\). Write \(T_{\ell,i}\) for the corresponding normalized inner returns. Keeping the excess at every shorter length gives
\[
 D_{\rm product}\ge D_*\sum_i x_i^q
       +\sum_i\sum_{\ell=3}^{q-1}\frac6\ell(x_i^\ell-x_i^q)T_{\ell,i}.
                                                                    \tag{18}
\]
Indeed \(x_i^\ell\ge x_i^q\) for \(\ell\le q\), and
\(x_i^q(qa_i-1)_+^r\ge x_i^{q-r}(b-s_i)_+^r\ge x_i(b-s_i)_+^r\).
Multiply the latter by the constant in the power floor and use (17) to get \(\sum_i x_i^q f(a_i)\ge f(a)\), which is immediate also for \(b\le0\). Subtract the floor and apply the inner infimum to the terms with multiplier \(x_i^q\). This proves (18) and (15). The same proof for the sharp objective has only length \(q\), and \(r=q-1\) gives the exact multiplier \(x_i\).

If \(D_*<0\), a sequence of these products approaching \(D_*\) must have \(\max_i x_i\to1\), since \(\sum x_i^q\le(\max x_i)^{q-1}\). In particular the equal-cell constructions of Turn 55 §4 cannot be such a sequence. For two outregular orientations on the same order differing on fraction \(\theta\) of ordered entries, the scores differ by at most \(\theta\) and each normalized length-\(\ell\) trace by at most \(\ell\theta\), by telescoping. Since \(f'\le3\), the defect change in (1) is at most \((6(q-2)+3)\theta\). Thus if the comparison product is outregular, \(\max x_i\le1-\rho\) forces a limiting edit distance at least
\[
          |D_*|\,\frac{1-(1-\rho)^{q-1}}{6(q-2)+3}.
\]
This excludes even vanishing-edit perturbations of the balanced hidden-coordinate products at a negative infimum.

**BARRIER.** This conclusion excludes a specific construction at the infimum. It does not restore a one-eigenvector rule on arbitrary prime graphs.

## 6. PROVED · A global cut lower bound for the cubic tensor

Now take a row-equalized probability kernel \(C\) of score \(a>1/3\) and use the sharp objective. Allow diagonal \(1/2\) as well as zero. Put \(U=C+C^T,\ G=J-U,\ K=(C-C^T)/2,\ g=1-2a,\ Z=\operatorname{tr}((GX)^3),\ \sigma^2=\operatorname{Var}_x(Gx)\). Tildes denote conjugation by \(X^{1/2}\) on both sides. The identities of Turn 53 give
\[
 4D=12\operatorname{tr}(\widetilde G\widetilde K^T\widetilde K)-Z+3g(1-2g),
 \qquad
 2D=3\int G_{ij}(CXC^T+C^TXC)_{ij}-2Z+3\sigma^2 .
\]
For each root \(v\) form the finite measure \(m_v(i)=x_i U_{vi}\). On this whole neighborhood define
\[
 \begin{gathered}
 \phi(v)=\min_{-1\le h_i\le1}
       \frac12\sum_{ij}m_v(i)m_v(j)G_{ij}(1+h_i h_j),\\
 \boxed{\qquad 2D\ge 3\sum_v x_v\phi(v)+3\sigma^2-2Z .\qquad}
 \end{gathered}                                                    \tag{19}
\]
Indeed \(h_i=2K_{vi}/U_{vi}\), set to zero off the support, gives the exact summand of the second identity. The minimum can be strengthened by imposing \(\sum_i m_v(i)h_i=2a-\sum_i m_v(i)\). It is invariant under splitting identical atoms, since the weighted mean sign of each group gives exactly the same quadratic form. The optimization compares entire neighborhoods, including vertices in other gap components. It discards the actual directions after retaining the variance and optional row constraint.

For the spectral version write \(L_v=\operatorname{diag}(Gm_v)-G\operatorname{diag}(m_v)\), self-adjoint on the support with measure \(m_v\). For signs \(\pm1\) the functional equals \(m_v^TGm_v-\langle h,L_v h\rangle_{m_v}/2\). When \(G_{ii}=0\), the unconstrained minimum is attained at signs, by affine rounding in each coordinate. Thus (19) uses an exact MaxCut on each weighted neighborhood. For arbitrary diagonal retain the box minimum or split the atoms. It is not justified to replace a fractional minimizer by signs in the presence of a positive diagonal.

### 6.1. PROVED · Integer form and an exact limitation of linear consistency

For a binary orientation \(A\), set \(C=A+I/2\) and \(F=G\). On \(N_v=I_v\cup O_v\) let \(\ell_v\) be the minimum number of monochromatic edges of \(F[N_v]\) in a two-coloring. The extra mass at \(v\) has no gap edges to its neighbors. If \(Z_0\) counts unordered independent triples, then
\[
 \frac{n^3D}{3}\ \ge\ \boxed{\ \sum_v\ell_v+
              \tfrac12\sum_v(d_v^--d)^2-2Z_0\ }.                \tag{20}
\]
The right side uses only the underlying undirected graph and \(d\). It is valid even if no single orientation realizes all minimizing cuts. The finite zero-diagonal inequality follows from a nonnegative right side, by the correction in Turn 55 (11).

On a doubly regular support one may insist on balanced local colorings. Suppose a relaxation picks a random balanced coloring at each vertex, requiring that each edge have complementary *marginal* probabilities of its two directions at its ends. Its minimum total monochromatic count is exactly the sum of the balanced minima. Indeed mix any local minimizer equally with its color reverse. All edge marginals are then \(1/2\). Thus even optimal linear prices for matching edge marginals cannot improve this particular relaxation. Correlation of the endpoint decisions is a genuinely additional constraint.

### 6.2. PROVED · Three tests at the previous obstructions

**Alternating cells.** Use \(L>S,\ n=2(L+S),\ 3d\ge n\) and internal interval degrees \(d-S,d-L\) as in Turn 55. Write \(f=L-1-2(d-S),\ j=S-1-2(d-L)\), and \(z=(j-d+L-1)_+\). In the link of a large vertex, the two neighboring small cells induce all \(S^2\) cross gaps and \(Sj\) internal gaps. Any cut of their \(2S\) vertices has at most \(S^2\) crossing edges. Hence \(\ell_v\ge Sj\), and analogously \(\ell_w\ge Lf\) in a small cell. These values are attained by the given orientation, since the preceding and following cells have opposite colors and internal interval predecessors and successors are individually cliques. This works even if the inner interval has its own gap triples.

Counting independent triples by the repeated cell, including those wholly inside a small cell, gives
\[
 Z_0=L^2 f+S^2 j+S z(z+1)/3.
\]
For the last term each small vertex sees \(z(z+1)/2\) internal gaps within its internal gap interval. Thus three times the right side of (20) is
\[
        6(L-S)^2(2d+1-L-S)-2S z(z+1)>0 .
\]
Use \(z\le(L-S-2)_+\) and \(3(2d+1-L-S)\ge L+S+3\). This recovers the exact defect without a directed flow. Its source is the upper bound on a whole bipartite cut.

**Two-row switch.** For \(n=3d-1,\ d\ge18\) switch \(0\to1,\ d+2\to d+3\) to \(0\to d+3,\ d+2\to1\) in the degree-\(d\) interval. The original gap graph has no triangles. The only new gap edges are the two deleted arcs. Their common-gap sets are respectively
\[
      [d+4,2d-2],\qquad [2d+4,3d-2].
\]
Each has \(d-5\) members, so \(Z_0=2(d-5)\). A link containing the endpoints of the first edge and any one of its common gaps contains a triangle, so has at least one unavoidable monochromatic edge. The vertices adjacent in the underlying graph to both endpoints are \(2,\dots,d\) and \(2d,\dots,3d-2\). All except 2 and 3 are adjacent to a common gap, as seen using the two endpoints \(d+4,2d-2\) of the displayed interval. Reflection \(x\mapsto d+3-x\bmod n\) gives the same count for the second edge. The two triangle witnesses within any one link have disjoint vertex sets. Hence \(\sum\ell_v\ge4d-8\), giving at least **12** in (20). This proves the sharp sign on the entire switched family, though forward one-step payment at zero fails.

**Soft sources.** Give 17 core vertices mass \(1/23\) each and six sources masses \((8,9,10,10,11,12)/230\). Use rate \(49/50\) on the degree-eight interval tournament in the core and from every source to core sites \(0,\ldots,7\), zero elsewhere. At any of these eight targets, the source part of its neighborhood has mass \(s=(49/50)6/23\). The nine nontarget core sites have combined mass \(t=(49/50)9/23\). All source-source and source-nontarget pairs are gaps. If source color masses are \(u,s-u\), these contributions alone cost at least \(u^2+(s-u)^2+2t\min(u,s-u)\ge s^2\) since \(t\ge s\). Here a fractional sign is a split between two colors. In addition all pairs of the 16 other core sites have gap rate at least \(1/50\), contributing at least \(((49/50)16/23)^2/100\). Their terms are disjoint from the previous ones. Using only the eight target links and the exact variance gives
\[
                    2D\ \ge\ 554762/190109375>0 .
\]
This proof tolerates source vertices unreachable by any directed walk.

### 6.3. PROVED · Adversarial audit and the pseudolaw

For the six cyclic fixtures, the lab computes \(\ell_v\) by exact binary branching with the cost of the already colored edges as a lower bound. The values of (20) and the actual \(n^3D/3\), in order, are
\[
 (64,51,76,120,88,144),\qquad (64,68,114,120,132,144).
\]
For additional adverse tests the lab starts with intervals at orders \(13,16,19,22,25,28,31,17\), proposes single-row replacements into unused pairs, and favors lower values of (20). In the first seven cases the half-diagonal score is \((\lfloor n/3\rfloor+1/2)/n\), with \(d=6\) for the last case. At 17 the half-diagonal score is above the open test window and is a control. The search uses 200 proposal slots per start and seed 56. The least tested right sides were \(2,1,1,1,2,2,2,0\). These are finite search results only.

**BARRIER · The four-site law.** On the Turn 53 law the actual integrated monochromatic term before minimizing is \(3471/158750\). The required value with zero variance is \(2Z/3=1054/47625\). The shortfall is \(1/3750\). The lab reconstructs both moments from the labeled weights. Any attempt to apply (19) to those formal moments while letting the formal orientation be a feasible coloring would already have too little cost *before* minimization. The law supplies no common whole neighborhoods on which to perform MaxCut. There is no defined value of \(\sum x_v\phi(v)\) from those marginals alone. The diagnostic identifies missing realization information. The law is not a counterexample.

### 6.4. KILLED · Independent neighborhood MaxCuts can underpay on doubly regular graphs

The right side of (20) can be **negative of order \(n^3\)** even in the open interval \(1/3<d/n<3/8\). The construction first creates many gap triangles with shared edges, then adjusts parity and degree with a controlled loss.

**PROVED · The gap construction.** Take six independent cells of size \(r\) with complete gap joins along the undirected six-cycle \(0,1,\ldots,5,0\). In each of cells \(0,2,3,5\) mark \(k=r/4\) vertices. Among marked blocks only, remove joins \(05,23\) and add joins \(02,35\). Every gap degree remains \(2r\). The only gap triangles consist of the new marked edge and a vertex in the intervening cell, so \(Z_0=2rk^2\).

Number the ten blocks in cell order, unmarked first within each split cell, starting at zero. Thus their cell indices are \(0,0,1,2,2,3,3,4,5,5\) and the marked blocks are \(1,4,6,9\). In the following table a row lists the blocks of one color in the nongap neighborhood at the indicated root. Give the remaining neighbors the other color and omit the root itself.

| Root block | First color | Monochromatic gap edges |
|---:|:---|---:|
|0|0,1,5,6|0|
|1|0,1,3,7|\(k^2\)|
|2|2,5,6,8,9|\(k^2\)|
|3|0,1,3,7|0|
|4|0,3,4,7|\(k^2\)|
|5|0,1,5,6|0|
|6|0,1,4|\(k^2\)|
|7|0,1,3,4|\(k^2\)|
|8|2,5,6|0|
|9|1,3,4|\(k^2\)|

These counts follow by summing products of the two block sizes over same-color gap joins. The root block has no gap edge within its own link. Thus the total cost less twice the triangle count is at most
\[
                 (2r+4k)k^2-4rk^2=-r^3/16 .                    \tag{20a}
\]
The chosen colorings need not be balanced. In particular a link can spend just \(k^2\) to cover a whole family of triangles.

**PROVED · Ordinary supercritical realization.** Choose \(4\mid r,\ r>1152\). Delete three disjoint perfect matchings from the gap graph. Use cell pairs \(01,23,45\), numbering marked vertices first at both ends. For \(01,45\) use shifts \(0,1,2\) modulo \(r\), and for \(23\) use \(k,k+1,k+2\). The latter avoid all deleted marked pairs. Each of the \(9r\) removed gaps kills at most \(2r\) gap triangles. At each root, extend the coloring to the three added neighbors arbitrarily. At most \(6r\) monochromatic edges are added, since each new neighbor has gap degree at most \(2r\). Deleting gaps can only remove additional costs among old neighbors. Hence the left expression in (20a) increases by at most \(36r^2+36r^2\).

The complement off the diagonal is now \((4r+2)\)-regular. Orient an Euler tour of every component to get \(d=2r+1\) incoming and outgoing edges at every vertex. The variance term vanishes. Thus (20) has right side at most \(-r^3/16+72r^2<0\) and \(n=6r\). The same failure holds in (19) for the corresponding half-diagonal kernels. This is a counterexample to the **sign of the bound**, with no assertion of negative actual defect.

**OPEN · The balanced version.** Requiring the local color sizes to be the true in- and outdegrees still gives a valid bound. The preceding colorings do not satisfy this constraint. In the unperturbed ten-block calculation with the root included, imposing equal color masses changes the optimum total from \(3rk^2\) to \(5rk^2\) for \(r=4k\). To check this, minimize the monochromatic count over the first-color masses per block with sum \(2r\). Along a transfer between two split blocks the function is concave, since the cross term has nonnegative coefficient and there are no within-block gaps. A minimum therefore has at most one split block. Scaling by \(k\), all capacities and the sum are integers, so this last split is integral as well. The lab enumerates exactly these possibilities. This calculation concerns the link problem before matching deletion. I do not know whether the row-constrained version suffices in general.

## 7. PROVED · The single five-site boundary audit

The test is the one in Turn 55 (15), with the four-site probabilities now free. It imposes exchangeability, nonnegativity, no directed triangles, and conditional **outgoing** degree \(a\) at every one of the four old vertices given their full labeled pattern. There is no reversal quotient, conditional indegree equation, PSD or added dissociation constraint. At fixed \(a\) this is an LP. With \(a\) variable its equations form a matrix pencil, so there is no reason to expect a rational optimum.

### 7.1. PROVED · Exact answer

Order signs \(-1,0,1\) on lexicographically ordered pairs, \(+1\) meaning forward. Under vertex permutations take the least word of each triangle-free orbit and sort the representatives from index zero. There are 32 four-site and 317 five-site orbits. Let \(w_i\) be a four-site representative. For row \(4i+j,\ 0\le j<4\), and column \(g\) put
\[
 \begin{aligned}
 X_{4i+j,g}&=\#\{v\in\{-1,0,1\}^4:(w_i,v)\in g\},\\
 Y_{4i+j,g}&=\#\{v:(w_i,v)\in g,\ v_j=1\}.
 \end{aligned}
\]
The four new signs are interleaved in the full pair order. If \(p_g\) is a probability per labeled member and \(m_g\) the orbit size, the system is
\[
             (Y-aX)p=0,\qquad p\ge0,\qquad m^Tp=1.                \tag{21}
\]
All marginals are obtained by summation. Symmetry gives the equations at all placements, including smaller old sets by averaging.

The maximum \(a_*^{(5,\mathrm{LP})}\) is the unique root \(\alpha\) in
\[
       \left(\frac{361079345}{10^9},\frac{361079346}{10^9}\right)
\]
of the following polynomial \(F\), whose coefficients are listed from degree 19 down to the constant term.
~~~text
 21484513111176     -143121713643724     426861805861404
-729813744820424     728129600675544    -278953431303557
-352171950927198     754105068516225    -766820154351984
 535807818626324    -280708447316640     113944594538833
 -36277092349361       9063388354444      -1761074793846
    261033820368        -28531928760          2168061720
      -102267520             2254336
~~~
The lab checks irreducibility over the rationals and isolates this root. Thus an exact rational maximum does not exist. The same supremum over rational densities is approached from below by thinning and rational feasibility of the resulting fixed-parameter linear systems.

### 7.2. PROVED · Exact reproducible primal and dual

The two 94-entry integer lists **ROWS** and **COLS** in the lab are the certificate indices. They are sufficient to reconstruct all algebraic entries, without an optimizer. Denote the lists by \(I,J\), and put \(B=Y_{I,J}, E=X_{I,J}, V=(B+E)^{-1}\). Define
\[
 P(x)=F(x)x^3(x-1)^2(3x-2)(3x-1)(5x-4)
                    (4x^4-9x^3+14x^2-2x-4).
\]
Write \(P(x)=\sum_l c_l(x+1)^l\). For inputs \(M,N,u\) form the polynomial vector \(R(x)=\sum_l v_l(x+1)^l\) by
\[
 v_0=c_0 Mu,\qquad v_l=M N v_{l-1}+c_l Mu .
\]
Use \(R_1\) for \((V,E,\mathbf1)\), and \(R_2\) for \((V^T,E^T,m_J)\). The products with the last coefficients satisfy \(Nv_{\rm last}=0\). The recurrence is just multiplication by the pencil about \(-1\). No determinant factorization needs to be trusted.

The lab reduces coefficients modulo \(F\) and verifies both assertions below.
* The vector \(z=-R_1(\alpha)\), extended by zero outside \(J\), has 83 positive entries and satisfies all 128 equations \((Y-\alpha X)z=0\). Normalizing by \(m^Tz>0\) gives the primal.
* The multiplier \(y=R_2(\alpha)\), extended by zero outside \(I\), has \((Y-\alpha X)^Ty\ge0\) on all 317 columns, with 222 strictly positive and 95 zero. Column 310, the unique one-arc orbit, is strictly positive.

All zero tests are polynomial remainders. For signs the lab refines the root to rational interval width below \(10^{-60}\) and uses rational interval Horner evaluation. These tests give exact inequalities.

**PROVED · Why the dual excludes every larger density.** At \(\alpha\) any solution must have zero mass on the single-arc orbit by the multiplier. Suppose a solution existed at \(a>\alpha\). Independently keep each arc with probability \(\alpha/a\). The new four-site pattern depends on the old pattern and the thinning coins within it. Conditional on that information each old vertex has outgoing probability \(\alpha\) to site five. Averaging gives the new equations, and deletion preserves triangle absence. But a positive-density law has positive probability of at least one arc, and every such pattern thins to a single arc with positive probability. This contradicts the dual. The proof avoids assuming that a local numerical boundary is the global maximum.

**BARRIER.** This LP admits densities strictly above \(1/3\). Killing the particular \(17/50\) law of Turn 53 at five sites did not preclude other laws, even at larger densities. The boundary says nothing about the optimum after adding semidefinite or higher consistency conditions.

## 8. PROVED · Verification and outstanding question

~~~sh
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn56_global_datg_lab.py
~~~

The lab uses exact integers, rational arithmetic, polynomial remainders and rational root isolation. It independently constructs the five-site pencil, checks the two certificates, and verifies the insertion witnesses by evaluating the enlarged matrices. The exchange, conditional-law, rounding, substitution and link checks exercise the formulas on finite instances. General identities and the asymptotic examples are justified by the proofs in the text.

**OPEN.** The new obstruction at a negative minimizing sequence is simultaneous. The same inputs must pass (4), (6), (10) and the interacting inequalities (13) and (14d), and cannot approach a substantial tight cyclic substitution. The mixed overlap \(C_2\) is a concrete additional quantity to control on nearly optimal balanced menus. I have no proof that such a menu necessarily violates (13), or that the row-constrained version of (19) always has the required sign. No unconditional CH conclusion follows.

