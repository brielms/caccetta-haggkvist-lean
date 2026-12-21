# Turn 20 · Track A · Eliminating local sinks at a first failure

**PROVED.** At three, every threshold counterexample of least order has a nonempty outgoing neighborhood without a sink. This conclusion has no activity, reversal, or recursive sink-selection hypothesis. The new step is an elimination order on each entire fiber, charging **one** orientation of each gap pair. Section 2 gives the exact error for general selectors. Sections 3–7 treat the stronger functional, positive-support moments, reversal and type lifts.

**BARRIER / KILLED.** The radius-one functional fails at every cutoff from five on, already on a three-vertex path with the optimal residual prices. Neither averaging nor RMS replacement is a valid general minimization rule for the threshold functional on equal-type lifts.

**OPEN.** I do not prove the universal threshold inequality or CH. The first-failure theorem is a structural reduction. It also gives a sufficient condition for an individual graph, with a hereditary threshold assumption only inside its fibers. Local sinks alone are not hereditary.

Use finite nonempty oriented graphs with no directed cycle of length at most $q$, outgoing adjacency $A$, $h=q-2$, $F=J-I-A-A^T$. Let $O_i,I_i,F_i$ denote outgoing, incoming and gap sets. Use $x(U)=\sum_{i\in U}x_i$. The threshold assertion is
$$
 V_D(x;b)=\|(b\mathbf1-qAx)_+\|^2+\frac qh x^TFx\ \ge b^2,\qquad x,b\ge0.
$$
A failure of CH would violate this at $x=\mathbf1,b=n$ by the edge count. For the prior reductions see [Turn 12](dag_turn12_trackA.md), [Turn 14](dag_turn14_trackA.md) and [Turn 17](dag_turn17_trackA.md). All finite certificates below are replayed by [the lab](dag_turn20_trackA_lab.py).

## 1. PROVED · One charge per unordered gap

### Lemma 1 · Elimination on the whole fiber

Suppose every nonempty induced subgraph of $H$ satisfies the threshold assertion. With **arbitrary** $x,y\ge0$ on $H$, put
$$
 r=qAx+y,\quad L_i=\min_{k\in\{i\}\cup O_i} r_k,\quad
 X=\sum x_i,\quad G=x^TFx,\quad w^2=(q/h)G+\|y\|^2,\quad w\ge0 .
$$
Then
$$
 \boxed{\quad \sum_i x_i L_i\ \le\ Xw+\frac q2 G .\quad}             \tag{1}
$$

For any nonempty remaining set $U$ take $T=U\cup O(U)$, with exits in the original $H$. For $k\in T$ take $i\in U$ with $k=i$ or $i\to k$. Then $O_k\setminus T\subseteq F_i\setminus U$ by orientation and triangle exclusion. Hence
$$
 qx(O_k\cap T)+y_k\ge L_i-qx(F_i\setminus U).
$$
If all right sides for $i\in U$ exceed $w$, the minimum internal score on $T$ exceeds $w$. Apply the threshold assertion on $T$ at that minimum. Its residual squares cost at most $\|y|_T\|^2$ and its gap term at most $(q/h)G$, impossible. Remove an $i$ with $L_i\le w+qx(F_i\setminus U)$. Start with $U=V(H)$ and repeat. On multiplying each inequality by $x_i$, each unordered gap is charged at its later endpoint exactly once. This proves (1). The argument uses the entire fiber on the first step and keeps the exits of all remaining rows at every subsequent step.

### Theorem 1 · A smallest failure at three cannot have ordinary local sinks

Here is the individual-graph version. At $q=3$, suppose every nonempty $O_i$ has an internal sink $\sigma(i)$ and each nonempty induced subgraph of each fiber $S_j=\{i:\sigma(i)=j\}$ satisfies the threshold assertion. Then the graph satisfies it. An actual sink is immediate, so assume all choices are on arcs.

Suppose the conclusion fails. Take a minimum at threshold one. Truncation of each weight at $1/3$ permits a global minimum, which is stationary on the positive coordinates in the original orthant. Radial differentiation gives $V=\sum y_i<1$ for the residual $y$ before normalization. Divide weights, residuals and threshold by the positive total weight. From now on
$$
 \sum x_i=1,\quad r=3Ax+y=b\mathbf1+s,\quad
 y=(b\mathbf1-3Ax)_+,\quad s\ge0,\quad Y=\sum y_i<b,
 \quad D=3G+\|y\|^2-b^2<0 .
$$
In particular $b>0$. For $i\in S_j$ set
$$
 W_i=O_i\setminus S_j,\quad g_i=x(F_i\cap S_j),\quad
 e_i=x(F_i\setminus O_j),\qquad v_j=x(S_j),\qquad
 w_j^2=\sum_{i\in S_j}(y_i^2+3x_i g_i),\quad w_j\ge0 .
$$
Use $G_0=x^Tg,\ E=x^Te,\ A_0=\|v\|^2,\ K=v^Tr-b=v^Ts\ge0$ and $R=\sum_i x_i(b-3x(W_i))$. Since $O_j\subseteq F_i$ and $O_j\cap S_j=\varnothing$, we have $G_0\le E$ and $v^TAx=G-E$. If $i\to k$ in $S_j$, then
$$
 W_k\setminus W_i\subseteq F_i\setminus(O_j\cup S_j).
$$
Indeed $k$ cannot return to $i$ or $I_i$, and $j$ is a sink in $O_k$. Thus the **internal** minimum score at $i$ in its fiber is at least $b-3x(W_i)-3(e_i-g_i)$. Applying (1) separately on each fiber gives
$$
 R\le v^Tw+3(E-G_0)+\tfrac32G_0.                                 \tag{2}
$$

Put $d=1-b$. The two exact identities, obtained using $2x^TAx=1-\|x\|^2-G$ and its within-fiber sum $A_0-\|x\|^2-G_0$, are
$$
 D=bd+\|y\|^2-v^Ty+K+3E,\qquad
 3d=3A_0-2R-3G_0-v^Ty+K+3E .
$$
Substitute (2), using $\|w\|^2=\|y\|^2+3G_0$. This yields
$$
 3(D+d^2)\ge \|v-w\|^2+2\|v-y\|^2+6E-3G_0+4K,                  \tag{3}
$$
$$
 3(b-1)+3A_0\le 2v^Tw+v^Ty+3E-K .                              \tag{4}
$$
The extra $3G_0$ retained in (3) compared with [Turn 17, §3](dag_turn17_trackA.md) is essential in the argument below.

If $d\ge0$, the first identity excludes $y=0$ and forces
$$
 \|v\|>\|y\|+(bd+3E)/\|y\|\ge\|w\|+d .
$$
Both differences in (3) have norm greater than $d$, impossible.

Suppose $a=b-1>0$. For every $i$, its own outgoing row and its selected successor's outgoing row are disjoint and avoid $I_i$. Thus
$$
 v_i\le x(I_i)\le1-(2b-y_i-y_{\sigma(i)})/3<1-b/3,\qquad
 A_0<1-b/3.                                                     \tag{5}
$$
In particular $b<3$. The two score tests at $x,v$ give
$$
 2b\le\tfrac32(1-\|x\|^2+G)-3E+(x+v)^Ty .
$$
Use $3G<b^2-\|y\|^2$ and complete squares in $y$ and then $x$ to obtain
$$
 (b-1)(3-b)<-3\|x\|^2-\|y\|^2+2(x+v)^Ty-6E
 \le-2\|x\|^2+2x^Tv+A_0\le\tfrac32 A_0<(3-b)/2 .
$$
Hence $0<a<1/2$ and $A_0<2/3$. Cauchy–Schwarz in (4), with (3) and $G_0\le E$, now yields
$$
 3a<\frac3{\sqrt2}\sqrt{A_0}\sqrt{3a^2-3E}+3E
 \le3\sqrt{a^2-E}+3E\le3a .
$$
The final inequality follows by squaring, since $E\le a^2$ and $2a<1$. This finishes the proof.

**PROVED · Consequences.** Every fiber misses its own head, so all the required inequalities are on smaller graphs. Applied to a least-order failure this excludes the entire ordinary local-sink case, even with inactive rows. Equivalently, any graph with such local sinks that fails must already contain a failing induced subgraph inside a single fiber, for **every** choice of the sinks. In particular one can test much larger classes by certifying only those smaller induced graphs.

**OPEN · Quantifiers.** A graph $H$ of arbitrary 3-free structure may occur as a proper fiber by adjoining $H\to j\to k$. Thus one cannot drop the induced hypotheses from the individual-graph theorem merely by asserting heredity. The example itself has a sink. The result rules out all local-sink graphs as *first* failures.


## 2. PROVED · Exact cost of selecting a nonsink

Use the normalization of Theorem 1 at a smallest failure, now with **any** selector $\sigma(i)\in O_i$. Keep $e_i=x(F_i\setminus O_j)$ and all other definitions. Set
$$
 \mu_i=x(O_i\cap O_j),\quad U=\sum_i x_i\mu_i,\quad
 \lambda_i=\max_{k\in\{i\}\cup(O_i\cap S_j)}(\mu_k-\mu_i),
 \quad \Lambda=\sum_i x_i\lambda_i,\qquad j=\sigma(i).
$$
We have $O_j\setminus O_i\subseteq F_i$, $S_j\cap O_j=\varnothing$, $G_0\le E$, and $v^TAx=G-E+U$. In the two exact identities preceding (3), replace $E$ by $E-U$. On an internal arc $i\to k$ the exterior containment still holds after removing $O_j$ from both exterior sets. Thus
$$
 x(W_k)-x(W_i)\le e_i-g_i+\mu_k-\mu_i .
$$
One may use the smaller $\lambda_i=\max_k[x(W_k)-x(W_i)-e_i+g_i]_+$ on the same index set. Formula (1) now gives a nonnegative remainder
$$
 H=v^Tw+3E-\tfrac32G_0+3\Lambda-R\ge0 .
$$
The exact replacements for (3) and (4) are
$$
 \begin{aligned}
 3(D+d^2)&=\|v-w\|^2+2\|v-y\|^2+P,\\
 3(b-1)+3A_0&=2v^Tw+v^Ty+C,\\
 P&=6E-3G_0-12U-6\Lambda+4K+2H,\\
 C&=3E+3U+6\Lambda-K-2H .
 \end{aligned}                                                   \tag{6}
$$

**PROVED · A necessary selector obstruction.** No selector at a first failure can simultaneously satisfy
$$
 K+3(E-U)\ge\tfrac32G_0,\qquad P\ge\max(0,C),\qquad
 b\le1\quad\text{or}\quad A_0\le1-b/3,                           \tag{7}
$$
where the last disjunction is the third condition. For $b\le1$, $\|w\|-\|y\|\le3G_0/(2\|y\|)$ when $y\ne0$, giving the same norm contradiction as before. For $b>1$, the bound for $2b$ in §1 now has $-K-3(E-U)$ in place of $-3E$, since $v^Tr=b+K$. The square argument still yields $a<1/2$. Equations (6) give $3a<3\sqrt{a^2-P/3}+C\le3a$. A simple sufficient condition for the first two tests is $E-G_0\ge5U+4\Lambda$. For the last one at $b>1$ it suffices that $3\mu_i\le b-y_i-y_{\sigma(i)}$ for every $i$, by counting $O_i\cup O_{\sigma(i)}$ and retaining $x_i>0$ in (5).

### PROVED · What the induced threshold and second neighborhoods pay

Let $B=O_i$, $m=x(B)$, $G_B=x_B^TF[B]x_B$, and $\alpha_k=x(O_k\cap B)$ on $B$. The induced threshold assertion gives
$$
 \sum_{k\in B}(t-3\alpha_k)_+^2+3G_B\ge t^2 \qquad(t\ge0).
$$
In particular $\min\alpha_k\le\sqrt{G_B/3}$. One also has some $k$ with $3\alpha_k+x_k\le m$. Otherwise at threshold $m$ the induced value is at most $\|x_B\|^2+3G_B$, which is strictly less than $m^2$ since summing $3\alpha_k+x_k>m$ against $x_k$ gives $3G_B<m^2-\|x_B\|^2$. Equivalently, minimizing $\nu^T\alpha/\sqrt{1-\|\nu\|^2}$ over probabilities gives an infimum at most $\sqrt{G_B/3}$ by [Turn 12, (11)](dag_turn12_trackA.md), with the singleton sink handled separately. These tests bound overlap itself, while (6) also sees its variation along internal arcs.

The following comparison uses the supplied weighted second-neighborhood result only for selector choice. For any vertex $k$ satisfying that result on $B$,
$$
 \alpha_k\le x(N^{++}_B(k))\le x(F_k\cap B).
$$
For an arbitrary selector, $x_i x(F_{\sigma(i)}\cap O_i)$ charges a pair of gaps *inside the outgoing neighborhood*. It need not contribute to the uncovered **root** gap $x_i e_i$. There is a sharp obstruction to paying the overlap out of $E$ alone. In $C_4[C_4,C_4,C_4,C_4]$ at uniform weights, take each root to the matching label of the next block. Its neighborhood consists of one internal successor sending to the next four-cycle, plus that cycle. The chosen label is both a minimum-overlap and a second-neighborhood witness. One has
$$
 \mu_i=e_i=1/16,\quad G_0=\Lambda=K=0,\quad
 U=E=1/16,\quad H=3/16,\qquad P=C=0 .
$$


Here $x=y=\mathbf1/16,b=1$. Dropping $2H$ makes the displayed $P$ negative. The internal four-cycle supplies the same second-neighborhood mass as outgoing mass. In the next section a transport certificate handles this example at the stronger functional level.

**PROVED · Cubic comparison.** Fix a fiber of mass $p$, put $m_i=x(O_i\cap S_j), n_i=x(I_i\cap S_j)$, let $D_j$ be its unordered distinct-pair mass and $D_g$ its unordered gap mass. Write $E_j,U_j$ for the restricted sums. For each internal arc $i\to k$ let
$$
 \ell_i=y_i-s_i-x_i,\quad \theta_i=x_i+3(m_i+\mu_i)+\ell_i,
 \qquad c_{ik}=3(e_i-g_i)-\theta_i+\theta_k\ge0 .
$$
Indeed $3x(W_i\setminus O_j)=b-\theta_i$. By expanding [Turn 13, Theorem 7](dag_turn13_trackB.md) at the actual masses one gets
$$
\begin{aligned}
 3p(E_j+U_j)-pD_j
 &=\mathcal R_j+\sum_{i\to k}x_ix_k(c_{ik}+\ell_i-\ell_k)\\
 &\quad+3\sum_i x_i[(e_i-g_i)(p-m_i)+\mu_i(p+m_i-n_i)],\\
 \mathcal R_j&=6pD_g-pD_j+\sum_{i\to k}x_ix_k[x_i-x_k+3(m_i-m_k)] .
\end{aligned}                                                    \tag{8}
$$
All sums here are internal. To check, substitute $c_{ik}$ and collect the two directed margins and $2D_g=\sum_i x_i g_i$. The nonnegativity of $\mathcal R_j$ is exactly the repeated-label and triangle-free triple count there, valid for arbitrary nonnegative masses. The extra signed row difference in (8) is required outside the equalizer case. Even when it vanishes, the left side pays $E_j+U_j$, while (6) needs control with a negative coefficient of $U$. This explains the gap in applying the cubic inequality directly.

## 3. PROVED · The stronger functional and exact radius repairs

For a row radius $s\ge1$ let $B_s(i)$ include $i$ and labels reachable in at most $s$ directed steps. With $\sum x_i=1$ and arbitrary $y\ge0$, put
$$
 r=qAx+y,\qquad L_i=\min_{k\in B_s(i)}r_k,\qquad b=x^TL,\qquad
 D_{q,s}=(q/h)x^TFx+\|y\|^2-b^2 .
$$
Nonnegativity implies the threshold assertion by normalizing $x$ and its actual residual by the mass of $x$. A zero mass is immediate for the threshold assertion. Increasing $s$ decreases $b$.

**PROVED · Exact optimization at fixed $x$.** A transport sends mass $x_i$ to allowed labels in $B_s(i)$, splitting freely. Let $\pi$ be its target marginal. Then $b=\min_\pi\pi^Tr$. For fixed $x$, $D_{q,s}$ is the maximum of convex quadratics in $y$ because $I-\pi\pi^T\succeq0$. Unless $x$ is concentrated on one actual sink there is a feasible $\pi$ of norm less than one, giving a coercive lower bound. At a minimizing $y$, the convex first-order condition gives a mixture of minimizing transports with
$$
 y=b\pi,\qquad \sum y_i=b.                                      \tag{9}
$$
Indeed $y-b\pi$ vanishes on positive coordinates and is nonnegative at zeros, so it vanishes there too. Conversely a minimizing transport with (9) certifies a global minimum. When $b=0$ a nonnegative $y$ satisfying (9) is optimal as well. Concentration on a sink gives $L_i=y_i$ at the occupied row.

The lab constructs a transport supported on a bipartite forest. For a component with source mass $X$, target set $T$ and $c=qAx$, its common price is $(c(T)+bX)/|T|$. Thus $b(1-\sum X^2/|T|)=\sum Xc(T)/|T|$. Leaf removal recovers its flows. The search merges components on cheaper edges and removes edges when a flow hits zero. No convergence claim is needed. Every reported minimum is checked by rational nonnegative flows, exact row and column sums, minimizing edges, and (9). The continuous descent in $x$ only chooses test points.

### BARRIER / KILLED · One step fails even at the optimum

On $0\to1\to2$ use $x=(1/2,1/4,1/4)$, $\pi=(1/4,1/4,1/2)$, $b=q/5$ and $y=b\pi$. Source 0 splits equally between 0 and 1, the others send to 2. The minimizing row prices are $(3q/10,q/10,q/10)$. Consequently
$$
 D_{q,1}=\frac q{4h}-\frac{q^2}{40}<0\qquad(q\ge5).
$$
The actual threshold inequality holds by the sink.


**BARRIER / KILLED · Strong, regular, and acyclic outgoing neighborhoods.** On the directed $(q+1)$-cycle use $x=(1,1,1,0,\ldots)/3$, $\pi=(1,1,2,2,0,\ldots)/6$, $b=2q/13$, $y=b\pi$. Split source 0 equally as above, send 1 to 2 and 2 to 3. This again satisfies (9) on minimizing edges. Now
$$
 D_{q,1}=\frac{2q}{9h}-\frac{2q^2}{117}<0\qquad(q\ge5).
$$
The threshold inequality holds by the cyclic interval theorem. Both strict examples persist on nearby positive weights, by continuity of the displayed functional with $y$ fixed.

More generally on the path $0\to\cdots\to s+1$ take $x_0=1/2$ and $x_i=1/[2(s+1)]$ otherwise. Split the initial mass uniformly over the first $s+1$ labels and send every other mass to the terminal sink. For the resulting $\pi$ take $b=q/(3s+2)$ and $y=b\pi$. The first $s+1$ scores are equal and exceed the sink score, giving (9). Then
$$
 G=\frac{s(3s+1)}{4(s+1)^2},\qquad
 D_{q,s}=\frac qh G-\frac{q^2}{4(s+1)(3s+2)}.
$$
Thus $qh>9s^2+2s/(s+1)$ suffices for failure, in particular $q\ge3s+2$.

### Theorem 2 · PROVED · A transport test at every cutoff

It suffices at the given $x$ to have **one** attainable target distribution $u$ such that
$$
 \|u\|\le\|x\|,\quad h u^TAx\le G,\qquad u_i\le1-x_i.            \tag{10}
$$
For the threshold inequality alone the transport restriction can be dropped, as $r\ge b\mathbf1$ at a threshold test. In that version to exclude a violating global minimum it suffices to check (10) at its normalized $x$, with $\sum y<b$. For the stronger functional use (9) at a putative negative minimum.

Put $E=G-hu^TAx,\ K=h(u^Tr-b),\ d=1-b$. Then
$$
 D=bd+\|y\|^2-u^Ty+(qE+K)/h,\qquad
 qd\ge q\|x\|^2-(2x+hu)^Ty+qE+K .
$$
The second relation follows from $x^Tr\ge b$ and the total edge mass. Hence
$$
 q(D+d^2)\ge\|x-y\|^2+(q-1)\|u-y\|^2+
 (q-1)(\|x\|^2-\|u\|^2)+(1+q/h)(qE+K).                         \tag{11}
$$
If $d\ge0$, negativity forces $\|x\|\ge\|u\|>\|y\|+d$, a contradiction. Otherwise set $a=b-1>0$. By the second relation,
$$
 qa\le 2x^T(y-x)+hu^T(y-u)
 <\sqrt{4\|x\|^2+h^2\|u\|^2/(q-1)}\sqrt q\,a .
$$
Thus $\|x\|^2>(q-1)/q$. But $2x+hu\le\max(2,h)\mathbf1$ coordinatewise, so $(q-\max(2,h))b\le q(1-\|x\|^2)<1$, impossible.

**PROVED · Sorted necessary condition.** For an arbitrary threshold first failure with mass-one weights, the minimum of $h\sum_i x_i(Ax)_{\sigma(i)}$ over fixed-point-free permutations must strictly exceed $G$. Otherwise the permuted weights satisfy (10). Equivalently use any doubly stochastic zero-diagonal matrix, by norm contraction and the coordinate cap. This is a linear assignment obstruction independent of whether the permutation follows arcs. One can strengthen the test by minimizing over the full capped Euclidean ball (10).

**PROVED · Radius $h$ on disjoint successive rows.** Suppose a successor permutation $\sigma$ makes $O_i,\ldots,O_{\sigma^h(i)}$ pairwise disjoint at every root. Average the pushes of $x$ by $\sigma,\ldots,\sigma^h$. This is a radius-$h$ transport. All later rows lie in $F_i$ by disjointness and girth. The averaging contracts the Euclidean norm and has zero diagonal, so (10) holds. This includes all $C_N^{1,\ldots,k}$ with $N\ge qk+1$ via step $k$.

### PROVED · Radius repair on arbitrary DAGs

For every DAG the assertion $D_{q,s}\ge0$ holds if $qh\le4s(s-1)$, in particular at $s=\lceil q/2\rceil$. At a negative minimum use (9). Call a vertex bad if it cannot reach any actual sink in at most $s$ steps. Let $a$ be their total mass, $M$ the largest sink coordinate of $\pi$, and $P=1-(1-a)M$. Then $M\le1-a$. If $a=0$ we have $b\le Mb$, forcing $\|y\|=b$, impossible.

In a topological order, choose the latest successor from every nonsink. For a bad $i$ the first $s+1$ vertices along this walk are nonsinks. Their outgoing rows lie in disjoint successive intervals of the order. All these rows lie after $i$, and the last $s$ lie in its forward gaps. With $t_i$ the entire mass after $i$ and $g_i^+$ its forward gap mass,
$$
 (s+1)L_i\le qt_i+(1-M)b,\qquad sL_i\le qg_i^++(1-M)b .
$$
Every other vertex has $L_i\le Mb$. Use $\sum_{\rm bad}x_i t_i\le a(2-a)/2$ and $2\sum_i x_i g_i^+=G$ to get
$$
 b[(s+1)P-a(1-M)]\le qa(2-a)/2,\qquad
 (q/h)G\ge(2b/h)[sP-a(1-M)].
$$
Since $\|y\|\ge Mb$, it suffices that
$$
 qh\,a(2-a)(1-M^2)\le4[sP-a(1-M)][(s+1)P-a(1-M)].
$$
This follows from $a(1-M)\le P$ and $P^2-a(2-a)(1-M^2)=(1-a-M)^2$.

### PROVED · Arbitrary substitution at fixed radius

If the outer graph and every substituted graph satisfy $D_{q,s}\ge0$, so does their substitution. Put $X_i=x(H_i)$ and $Y_i^2=(q/h)x_i^TF[H_i]x_i+\|y_i\|^2$ on the blocks. Scores in block $i$ shift by $q(A_{\rm out}X)_i$. The $x$-weighted mean of its local minima, normalized by $X_i>0$, is bounded by that shift plus $Y_i$ by the internal theorem. It is also bounded by shift plus $Y_j$ at each other block $j$ reachable in at most $s$ steps, since every member of that block can be reached and its least internal score is at most $Y_j$. For $X_j=0$ the latter follows directly from the norm. Hence the overall weighted mean is bounded by the outer mean with inputs $X,Y$. Gap costs split into internal and external terms exactly. This proves the assertion, including all finite interval trees at radius $h$ and their many sinkless outgoing neighborhoods at three.

**OPEN.** The experiments below do not settle the unrestricted radius-one question at three or four. At four the disjoint-row theorem and the DAG theorem both give radius two. Acyclicity of all outgoing neighborhoods need not supply the permutation or the longer disjointness required by that argument.


## 4. PROVED · Positive-support quadratic moments

Use $t=qx$, $Z=(b,t,y)$, $s=At+y-b\mathbf1$, $f=Ft-qhA^Ty$, $c=b\mathbf1-t$, $d=b-\sum y_i$ in this section. For linear forms write $[uv]=u^TMv$ using coefficient columns. The system under test is
$$
 M\succeq0,\quad [b^2]=1,\quad L_+ML_+^T\ge0\text{ entrywise},\quad
 [y_i s_i]=0,\quad fM=0,\qquad L_+=(b,t,y,s,c,d).                \tag{12}
$$
Here $fM$ uses the coefficient rows. One may work in the nullspace of those rows, of dimension $2n+1-\mathrm{rank}[F\mid -qhA^T]$. In particular $[bY]=[t^TFt]/(qh)+[y^Ty]$ by pairing with $t,y$. At a first failure every minimizer has positive $x$ because deletion of a zero coordinate can only decrease the cost. Thus $f=0$ holds, and the remaining signs follow from the threshold-one minimum with truncation and radial differentiation. A feasible moment with $[bY]<1$ would be an obstruction to this proof system.

### PROVED · The entire previous obstruction family is excluded

Take the $b$-column, writing $t,y,s$ for its first moments at $b=1$. They satisfy $Ft=qhA^Ty$, $At+y\ge\mathbf1$ and all listed signs. On a tight regular graph of degree $d_0>0$ the gap degree is $hd_0$, so $\sum t_i=qY$ and $n\le d_0\sum t_i+Y=nY$. This gives $Y\ge1$, sharp at the uniform solution, including order 76.

**Theorem 3.** On each prime of order $12r+6$ in [Turn 17, §1](dag_turn17_trackA.md), the first-moment equations **alone** with $t,y\ge0$, $At+y\ge\mathbf1$ imply $Y\ge4/3$. This bound is sharp for those linear constraints without $d\ge0$. In particular (12) is infeasible there.

Recall $k=3r+1$ and the cyclic blocks $L,R,S,T$ of width $r$ on $k$ labels. For each even block $L$ delete $L_0\to R_0$ and add $z$ with predecessors $L_{r+1},\ldots,L_{3r},R_0$ and successors $L_0,R_1,\ldots,R_{2r}$ and the entire $S$. Average the equations with their two-block rotation. Put
$$
 a=t(L),\quad b_0=t(R),\quad c_0=t_z,\qquad
 p=y(L),\quad l=y(R),\quad \rho=y_z .
$$
Subtract the $R_r$ equation from the $z$ equation. Since $F_{R_r}\subseteq F_z$ and $I_z\subseteq I_{R_r}$, all terms of the resulting sum are nonnegative and sum to zero. In particular
$$
 t(L_{1,\ldots,r})=0,\quad y(L_{0,\ldots,r})=0,\quad
 y(R_{1,\ldots,r-1})=\rho=0 .
$$
Set $e_j=t_{L_j}-3y_{L_{j+r}}$ cyclically, $\lambda=3(l+\rho)-a$, $D_0=3\rho-t_{R_0}$. The $L_i$ equations read
$$
 \sum_{j=i+r+1}^{i+2r} e_j
 =\lambda+[i=0]D_0-[1\le i\le r]c_0 .
$$
Indeed the internal predecessors are the same window shifted by $r$. Successive differences determine $e$ up to a constant since $\gcd(r,k)=1$. The solution is
$$
 e_0=e_r=B,\qquad e_{2r+1}=B-c_0,\qquad
 e_j=B+D_0\quad\text{otherwise}.
$$
This can also be checked by sliding the window one step. Now $e_0\ge0$, $e_r\le0$, $e_{2r+1}\ge0$ force $B=c_0=t_{L_0}=0$. Also $e_1\le0,e_{3r}\ge0$ force $D_0=0$. Thus $e=0$, $a=3p$, $l=p$ and $t_{R_0}=0$. Summing the $R$ equations gives $(r+k)b_0=3(rl+kp)=3(r+k)p$. The row $L_0$ requires $1\le b_0$. Therefore $Y=4p\ge4/3$.

For equality in the indicated linear problem, on each block pair take $t_{L_{r+1}}=t_{R_r}=1$, $y_{L_{2r+1}}=y_{R_{2r}}=1/3$, zero elsewhere. The internal shifted windows match, each next block has unit $t$-mass and the added vertices see the full opposite block. The $z$ gap and predecessor sums match as well. The lab verifies the coefficient identities and the attaining vector at $r=8,9,10,12,16$, as well as the exact family argument above.

### PROVED · The 14-vertex linear witness needs only one complementary pair

Use zero-based indices of Relax14 from [Turn 17's lab](dag_turn17_trackA_lab.py). Modulo the $f$ equations, the following are identities.
$$
\begin{aligned}
 42y_7-8b={}&4t_0+6t_5+10y_8+6y_{10}+6y_{12}
 +2s_8+3s_9+3s_{11}+12s_{13}+12d,\\
 42s_7-131b={}&13t_0+12t_1+42t_2+30t_5+90y_3+169y_8
 +51y_{10}+51y_{12}\\
 &+59s_8+57s_9+57s_{11}+102s_{13}+102d .
\end{aligned}
$$
The lab supplies both signed $f$ coefficient rows and checks every integer coefficient. Multiply the expressions for $42y_7$ and $42s_7$ and evaluate using (12). This gives $42^2[y_7s_7]\ge1048$, impossible.

**PROVED · Other tests.** The $b$-column itself was infeasible on Z31, Edited31, Best14, Mirror14, Prime10, base10, Arc12, SplitCrown18, Z63extra at four, the double insertion and the order-102 prime. It was also infeasible on 78 seeded saturated strong primes at each of three and four, three per order 15 through 40. Of these, respectively 78 and 64 had a sinkless nonempty outgoing neighborhood. Each certificate combines nonnegative multiples of $L_+$ and signed multiples of $f$ to give a row strictly negative in every coefficient. The returned floating proposals are scaled and checked as integers. No cubic constraint or semidefinite solver is required for these exclusions.

### PROVED · Conditioning without branching

Suppose that adding $s_i=0$ makes the first-moment cone trivial. Apply its exclusion certificate to the $y_i$ column of (12). This is a point of that cone since $[y_i s_i]=0$. Thus the entire $y_i$ column vanishes, and its vanishing can be used in the next test. Interchange $s_i,y_i$ freely. To implement this test every combination includes the forms $b,t,y$ with nonnegative multipliers allowed, signed $f$ and any currently known zero forms. Integer coefficients strictly negative in every $Z$ coordinate certify triviality. Entire zero columns make the next conditioning step legitimate.

For example, the strong saturated prime with masks
$$
 (7686,15884,15896,16176,16224,16321,16259,16135,6657,1024,10240,4096,512,6400)
$$
has positive definite full Hessian and admits the first moments $b=1$, $t$ the indicator of $\{4,9,10,11,12\}$, $y=e_6/3$. These satisfy $f=0$ and all the signs, with $Y=1/3$. They fail complementarity at 6. The lab excludes the whole system in three column implications. Across 240 mutations of Relax14 the lab retained 35 distinct labeled strong saturated primes. Nine needed only the first column, 22 needed one implication, two needed two and two needed three. These are counts in the specified search, with no assertion of minimal certificate length. Thus the tests include examples in which the first-column problem really does admit small $Y$.

**OPEN.** The positive-support system is not proved complete. Infeasibility on one support does not certify its boundary supports. Section 6 addresses this separately where an all-weight conclusion is asserted.


## 5. PROVED · Rayleigh normalization makes all-active reversal exact

At a positive stationary point for the ordinary threshold objective at threshold one, put $W=\sum x_i,\ Y=\sum y_i=V,\ \delta=1-Y,\ s=(qAx-\mathbf1)_+$, $a=x+hy,\ B=qW-1$. The ordinary-square version of [Turn 17, (10)](dag_turn17_trackA.md) gives
$$
 \|B\mathbf1-qA^Ta\|^2+(q/h)a^TFa-B^2
 =-\delta(1+qhY)+\|s\|^2 .
$$
Clipping subtracts $\|(y-qx)_+\|^2$. The homogeneous ordinary-square identity is a consequence of the linear $f=0$ equations and the signed complementary products. It therefore holds under the moment evaluation in (12). Clipping is not itself a linear functional of these moments. Nor may one impose a nonnegative reversed excess without an additional argument.

**PROVED · Largest ordinary deficit at the first order.** Choose a graph and point maximizing $\delta$ over all failures at the least order. This is possible by finiteness and truncation. Here $B>0$ since $Y\ge n-q(n-1)W$. The reversed cost is at least $(1-\delta)B^2$ by homogeneity. Hence
$$
 \|s\|^2\ge\delta\big[q(1-W)(q-2+qW)-qh\delta\big]
              +\|(y-qx)_+\|^2.                                \tag{13}
$$
In particular $W<1$ and $s=0$ require $1-W<\delta$. For an all-active failure the positive-definite $H'=F+qhAA^T$ and reverse ordinary minimum in Turn 17 (12) strengthen this to
$$
 B^2\ge 1+qhY+qh\delta\,\mathbf1^TH'^{-1}\mathbf1 .
$$
Indeed the reverse signed minimum is at a positive point by the smaller-order deletion argument there. Clipping can only improve its deficit, so its signed deficit $\delta'$ is at most $\delta$.

### Theorem 4 · A symmetric extremal choice including the inactive case

At the least failing order maximize instead
$$
 \epsilon=\frac{b^2-V_D(x;b)}{b^2+(q/h)\|x\|^2}
$$
over all graphs of that order and all nonnegative nonzero pairs. Compactness after normalization gives $0<\epsilon<1$. Fix $b=1$ by scaling. Positivity of $x$ follows by deletion. Write $c=1-\epsilon$, $y=(\mathbf1-qAx)_+$, $s=(qAx-\mathbf1)_+$, $a=x+hy$, $B=qW-1$. The extremal point minimizes the nonnegative homogeneous functional
$$
 \Phi_D(x;b)=V_D(x;b)-c b^2+(q/h)\epsilon\|x\|^2 .
$$
The two first derivatives give
$$
 (F+\epsilon I)x=hA^Ty,\qquad Y=c,\qquad B>0.                  \tag{14}
$$
These are shifted stationarity equations. The unshifted $f=0$ equations of §4 apply to a different choice of optimizer.

Set $u=B\mathbf1-qA^Ta$. Direct substitution gives
$$
 u=qc x-y+s,\qquad (F+\epsilon I)a-hAu=-h(cs+As).
$$
For the second identity expand $Fa=Fx+hFy$ and use $Fy=Y\mathbf1-y-Ay-A^Ty$. Since $\sum u=cB+\sum s$ and $q a^T(cs+As)=B\sum s-\|s\|^2$, the exact reversed value is
$$
 \boxed{\quad 0\le\Phi_{D^T}(a;B)
       =\|s\|^2-\|(y-qc x)_+\|^2.\quad}                         \tag{15}
$$
The inequality here is justified by the common extremal choice on **both** orientations. It can be sharpened in any nonnegative direction $v$. In the ordinary reverse quadratic move $a$ to $a+\tau v$, keeping $B$ fixed. Its value is $\|s\|^2-2q\tau v^T(cs+As)+(q/h)\tau^2 v^T(H'+\epsilon I)v$. Nonnegativity for all $\tau\ge0$ requires
$$
 qh\,[v^T(cs+As)]^2\le\|s\|^2 v^T(H'+\epsilon I)v .
$$

**PROVED · Paired all-active alternative.** If $s=0$, (15) forces $y\le qc x$ and the reverse is itself an all-active extremizer. Put $x'=a/B,\ y'=(qc x-y)/B,\ B'=q\sum x'_i-1$. Then
$$
 y,y'\ge0,\quad \sum y=\sum y'=c,\quad BB'=1+qh c<(q-1)^2,\qquad
 Bx'=x+h y,\quad B'x=x'+h y'.                                  \tag{16}
$$
In particular at least one orientation has mass strictly below one. Setting $p=y/c,\ p'=y'/c$ gives two probability vectors with
$$
 qx=p+Bp',\quad qx'=p'+B'p,\qquad
 A(p+Bp')+cp=\mathbf1,\quad A^T(p'+B'p)+cp'=\mathbf1 .          \tag{17}
$$
These are necessary simultaneous **unsigned** equations, in contrast to the possibility of a negative residual at the unconstrained ordinary reverse minimum.

### PROVED · A singular-value test without taking any inverse

For arbitrary real $x,b$, set
$$
 T_A=\begin{pmatrix} I-qhA&\sqrt{qh}\,\mathbf1\\
              \sqrt{qh}\,\mathbf1^T&-1\end{pmatrix},\qquad
 z=(\sqrt{q/h}\,x,b).
$$
Let $V^{\rm ord}$ denote the objective before clipping. Multiplication gives
$$
 \|T_Az\|^2-(q-1)^2\|z\|^2=qh(V^{\rm ord}_D(x;b)-b^2).
                                                                    \tag{18}
$$
The upper left block of $T_A^TT_A-(q-1)^2I$ is $qhH$ with $H=F+qhA^TA$. Its last column above the diagonal is $-qh\sqrt{qh}A^T\mathbf1$, and the corner is $qh(n-1)$. Thus $H\succ0$ permits at most one singular value below $q-1$. The Schur complement after dividing by $qh$ is exactly $n-1-qh(A^T\mathbf1)^TH^{-1}(A^T\mathbf1)$. Transposition exchanges the two orientations.

For (16), $T_A z=B z'$ and $T_A^T z'=B'z$, using $b=b'=1$. The squared singular value is $BB'$. In fact it must be the smallest and simple. The ordinary quadratic $\Phi_D^{\rm ord}$ is nonnegative in the orthant and vanishes at a strictly positive interior point, hence is positive semidefinite on the whole real space. A second independent null vector would allow a nonzero boundary zero along a line through that interior point. The case $b=0$ is impossible on the nonnegative orthant since $\epsilon>0$. A zero vertex coordinate with $b>0$ would give a smaller threshold failure by deletion. This proves simplicity, and proves the same statement in reverse. The lab works with integer-scaled blocks, avoiding numerical singular values.

**OPEN.** Equation (15) does not guarantee that a graph with some violating all-active point has an all-active Rayleigh extremizer. The paired reduction applies when the extremizer is all-active. Equations (13) and the ordinary Schur identities remain available at the unshifted stationary choice.


## 6. PROVED · Exact continuous limit and all weights on the killer supports

Use the type construction of [Turn 15, §1](dag_turn15_trackB.md), with support graph $B$, $N$ labels per type, internal steps $1,\ldots,k_i$ and cross degrees $h_{ij}$. To avoid a holding-term error, define
$$
 C_{ii}=k_i/N,\quad C_{ij}=h_{ij}/N,\qquad K_N=C+I/(qN).
$$
The two have the same continuous limit $K$ with $0\le K_{ii}\le1/q$ and $0\le K_{ij}\le B_{ij}$ off the diagonal. Put mass $z_i/N$ on each label of type $i$. Row counts give the exact finite formula
$$
 V_N=N\|(b\mathbf1-qCz)_+\|^2+
        (q/h) z^T(J-I/N-C-C^T)z .                               \tag{19}
$$
In particular the continuous assertion is the following covering inequality,
$$
 qKz\ge b\mathbf1,\quad z\ge0\quad\Longrightarrow\quad
 (q/h)z^T(J-K-K^T)z\ge b^2 .                                    \tag{20}
$$
For fixed uncovered $z$ the residual cost diverges. For a covered $z$ and entry errors $O(1/N)$, including the specified floor rounding, that cost is $O(1/N)$ even at ties. For arbitrary convergent entries the lower limit is at least the right energy on covered inputs, and a recovery sequence is obtained at $b>0$ by scaling $z$ up by a factor tending to one to restore coverage. For $b=0$ the residual is always zero. Thus a strict violation of (20) would transfer to finite uniform weights. A limiting equality by itself does not certify every finite rounding.

**PROVED · Worst densities and a uniform all-weight theorem.** On a fixed support the maximal matrix $K_*=B+I/q$ enlarges the covering region and decreases the gap energy pointwise. At this matrix (20) reduces exactly to
$$
 z+qBz\ge b\mathbf1\quad\Longrightarrow\quad
 \|z\|^2+(q/h)z^TF_Bz\ge b^2 .
$$
The ordinary threshold theorem on $B$ suffices, since the residual vector is at most $z$. This proves the continuous assertion **simultaneously for all densities** on every certified support, without an equalizer condition.

There is a stronger finite argument for completely nonuniform weights. Complete every supported cross pair. Adding arcs decreases the threshold cost, and the completed graph is a substitution over $B$. In each block apply the cyclic interval theorem with threshold $(b-q(Bz)_i)_+$, where $z_i$ is the actual total mass of that block. External gaps give precisely $(q/h)z^TF_Bz$. Thus
$$
 V_{\rm partial}(x;b)\ge V_{\rm complete}(x;b)\ge V_B(z;b).      \tag{21}
$$
This works at every finite size, with arbitrary cross incidences and even unequal block sizes. It requires only threshold-certified internal graphs. In particular, taking infima over these allowed lifts at fixed totals gives equality in (21) when singleton complete lifts are included.

**BARRIER / KILLED · Averaging the weights.** Jensen lowers the squared residual at arithmetic means, but the gap term can increase. At three take four types on a four-cycle, each an internal four-cycle, with the unique offset-zero matching to the next type. Write weights in thirds. The four block strings $0110,0110,1110,1110$ give $V=22$ at threshold one. Arithmetic means give $68/3$. On the same graph $0000,0000,1000,1111$ gives $31/3$, and block RMS replacement gives $32/3$. All original weights are at most $1/3$. The full-cost monotonicity required by either replacement is false.

### Theorem 5 · PROVED · Transferring all exits of a cut to one vertex

Let $L$ be nonempty and proper, with $U=O(L)\setminus L$. Suppose $k\in L$ receives from every tail in $L$ of an edge to $U$, and every gap of $k$ inside $L$ is a gap of every label in $U$. Then
$$
 V_D(x;b)\ \ge\ V_{D[L]}(x|_L+x(U)e_k;b).
$$
Indeed every retained row sees at least as much outgoing mass. New gap costs from the transferred mass were present in full before transfer, and masses discarded outside $L\cup U$ had no effect on retained outgoing rows. In particular a first failure has no such cut.

If the only outgoing tail is $v\in L$, it suffices that $v\to k$ and every gap of $k$ in $L$ reaches $v$ within $q-2$ internal steps. Such a gap cannot send to $U$ by the single-tail assumption and cannot receive from $U$ by girth. Consequently **every directed $(q+1)$-cycle in a first failure has at least two distinct tails of exits from the cycle**. The cycle is chordless, and taking $k$ just after its only exit tail would meet this criterion. A graph consisting only of the cycle is already certified.

**PROVED · Both paired constructions for every cutoff.** Take the first copy in [Turn 13, §3.3](dag_turn13_trackB.md) or [Turn 15, (10)](dag_turn15_trackB.md) as $L$. It is a directed $(q+1)$-cycle with its last label replaced by a transitive pair, in order $E,q$. The only outgoing tail is the additional label $E$. Take $k=0$, the original successor of the pair. Its internal gaps are precisely $2,\ldots,q-1$, since 0 sends to 1 and receives from $E,q$. From each such $i$ follow the spine to $q-1$ and then to $E$, in $q-i\le q-2$ steps. The theorem applies regardless of the admissible return pattern or the structure of the second copy. The first copy satisfies the threshold assertion by substitution. Equation (21) now proves it on all corresponding lifts.

### PROVED · Exhaustive support certificates

The lab reconstructs the specified matrices using [Turn 15's exact constructors](dag_turn15_trackB_lab.py). It verifies the original negative signs on the rounded inputs by exact type solves, including the connected Turn 13 returns at four, five, six, seven and ten. The support theorem covers their real perturbations with the same or smaller support, as well as every indicated rounded lift.

* For [Turn 13, §2](dag_turn13_trackB.md) at three and four and the 13-type example at five, the complementarity trees from [Turn 14](dag_turn14_trackA.md) have respectively 37, 67 and 49 nodes with 19, 34 and 25 leaves. A branch sets one factor of $t_i f_i$ or $y_i s_i$ to zero. Each leaf checks an integer nonnegative combination strictly negative coefficientwise, with the branch equalities allowed both signs. This excludes every threshold failure on the support.
* For Turn 15 (8), of **any** interval width $d\ge1$ and cutoff $q\ge3$, send the added $b$ label's mass to old label 0 and remove that row. Every predecessor of $b$ already sends to 0, and every retained gap of 0 is also a gap of $b$. Indeed the only old predecessors are $I$ and the other added vertex $c$ sends to 0. The gap between $b$ and 0 disappears harmlessly. Now $c$ is a source, so deleting it and its mass cannot increase the cost. This leaves the original interval. This proves the assertion on the whole family, including the three heavy examples of orders 23, 15 and 10.
* For the compact split and Turn 15 (10), the lab exhausts the strong induced subgraphs. A smallest induced failure must be strong by restricting to a terminal component, prime by substitution, and have $F+qh A^TA\succ0$ by the active-set theorem of Turn 12. A directed cycle passes by the interval theorem. The last column applies the exact linear test of §4. Every discarded nonprime graph has a module whose quotient is itself represented by a smaller induced subgraph.

| Input | Strong subsets of size at least $q+1$ | Cycles | Other modules | Failed positive definiteness | Linear exclusion |
|---|---:|---:|---:|---:|---:|
| Compact 10, $q=3$ | 28 | 7 | 6 | 15 | 0 |
| Paired 10, $q=3$ | 28 | 7 | 6 | 15 | 0 |
| Paired 12, $q=4$ | 34 | 7 | 4 | 14 | 9 |
| Paired 14, $q=5$ | 41 | 7 | 4 | 17 | 13 |

**OPEN.** For an arbitrary $q$-free support, universal validity of (20) is still open. Universal validity of the finite arbitrary-weight lifts would include the original threshold question. Equations (19)–(21) distinguish those quantifiers.


## 7. PROVED · An all-cutoff fiber reduction allowing repeated targets

**Theorem 6.** Let $q\ge4$, and suppose a successor map $\sigma$ gives pairwise disjoint rows
$$
 O_i,O_{\sigma(i)},\ldots,O_{\sigma^h(i)}\qquad(h=q-2)
$$
at every vertex. Let $v$ be the push of mass-one $x$ by $\sigma$, and $u$ the average of the pushes by $\sigma^a$ for $1\le a\le h$. Consider
$$
 \|u\|^2\le\|v\|^2=A_0.                                         \tag{22}
$$
This holds for every $x$ if $\sigma$ is injective on its image, since every push after the first then preserves the norm of $v$. Distinct labels may have the same first target.

1. If each nonempty induced subset of each fiber satisfies the threshold assertion, a violating threshold minimum cannot satisfy (22). Thus at a smallest failure **every** disjoint-row selector must increase this squared norm. In particular none can be injective on its image.
2. If every fiber satisfies $D_{q,h}\ge0$ and (22) holds for all $x$, then the graph satisfies $D_{q,h}\ge0$. The internal condition holds, for example, for DAG fibers by §3.

**Proof.** Use $b$ constant in the first problem after mass normalization, and $b=x^TL$ in the second, at a negative minimum over $y$. Write $\beta_i=b$ or $L_i$ respectively. In both problems $\sum y_i\le b$. The $h$ later outgoing rows form a common set $T_i$ for all $i$ in a fiber. They lie in $F_i$ by disjointness and girth. They miss $S_{\sigma(i)}$ because a return from such a label to $\sigma(i)$ would close a cycle of length at most $h+1$. Define $e_i=x(F_i\setminus T_i)$, retain $W_i,g_i,G_0,E$ as in §1, and use
$$
 w_j^2=\sum_{i\in S_j}(y_i^2+(q/h)x_i g_i),\quad
 R=\sum x_i(\beta_i-qx(W_i)),\qquad K=h(u^Tr-b)\ge0 .
$$
For a path inside a fiber from $i$ to $k$ of length at most $h$, exits of $k$ outside the fiber that are missed by $i$ cannot hit $i$ or $I_i$ by girth. They also miss $T_i$ by disjointness at $k$. Thus the internal minimum at radius $h$ is at least $\beta_i-qx(W_i)-q(e_i-g_i)$. For the first problem only the same assertion at radius one is needed. Write $\eta=1$ in the first problem and $0$ in the second. Lemma 1 or the internal stronger assertion gives
$$
 R\le v^Tw+q(E-G_0)+\eta qG_0/2 .
$$
Set $\kappa=q/h$, $D=\kappa G+\|y\|^2-b^2$ and $d=1-b$. Since $hu^TAx=G-E$, the two identities are
$$
 D=bd+\|y\|^2-u^Ty+\kappa E+K/h,\qquad
 qd=qA_0-2R-qG_0-hu^Ty+qE+K .
$$
It follows that
$$
\begin{aligned}
 q(D+d^2)\ge {}&\|v-w\|^2+(q-1)\|u-y\|^2+(q-1)(A_0-\|u\|^2)\\
 &+2\kappa E+(q-\kappa-\eta q)G_0+(1+\kappa)K .                \tag{23}
\end{aligned}
$$
For $d\ge0$ negativity would force $\|v\|\ge\|u\|>\|w\|+d$ as in §1, impossible. Now write $a=b-1>0$. By (22) and the second identity,
$$
 qa\le 2v^T(w-v)+h u^T(y-u)+qE .
$$
With $C=q A_0/(q-1)$ the weighted Cauchy bound from (23) is
$$
 a<\sqrt{C(a^2-(2-\eta)E/h)}+E.                               \tag{24}
$$

Here is a common bound for both cases. Put $m=\max x_i$. Along a successor path the first $h+1$ labels are distinct, so $2x+hu\le(1+m)\mathbf1$. Use $qb\le2x^Tr+h u^Tr$ to get $(q-1-m)b\le q(1-m^2)$. Consequently
$$
 t=1-ha\ \ge\ \frac{1-(q-1)m+qh m^2}{q-1-m}
 \ge\frac{2}{3(q-1)} .
$$
The numerator is at least $1-(q-1)^2/(4qh)\ge2/3$.

For the threshold problem $(\eta=1)$, counting the $h+1$ disjoint rows outside $I_i$ gives $v_i\le1-hb/q$, since their respective scores are at least $b$ and their total $y$ is at most $b$. Thus $C\le(1+t)/(q-1)\le1$. Put $z=E/(ha^2)\in[0,1]$. Equation (24) would imply
$$
 1<\sqrt{C(1-z)}+(1-t)z .
$$
For $t\ge1/2$ use $\sqrt{1-z}\le1-z/2$. For $t<1/2$ use $C\le(3/2+1/3)t\le4t(1-t)$ and $2\sqrt{t(1-t)(1-z)}\le t+(1-t)(1-z)$. Both give contradictions.

In the stronger problem $(\eta=0)$, (24) and $ha<1$ force $C>1$, by $\sqrt{a^2-2E/h}\le a-E/(ha)$. But $\|u\|^2\le1/h$, since no path in the average visits a label twice. Thus (23) implies
$$
 qa^2>(q-1)((q-1)/q-1/h).
$$
For $q\ge5$ the left side is less than $q/h^2\le5/9$ and the right side is at least $4(4/5-1/3)$. For $q=4$ the common bound gives $a\le7/18$, hence $4a^2<3/4$, again impossible.

**OPEN.** At four the disjointness hypothesis requires the third outgoing row to avoid the first as well as the second. This proof does not give that or (22) from acyclicity of every outgoing neighborhood. At three the one-step push already equals $v$ and §1 uses only the local sink.


**BARRIER / KILLED · Acyclic neighborhoods do not ensure the required chain.** At four take the eight labels $0,\ldots,7$, arcs from 0 to $1,2,3,4$, the cycle $1\to2\to3\to4\to5\to1$, and $5\to6\to7\to0$. This is a strong 4-free prime. Every outgoing neighborhood is acyclic. Yet disjoint adjacent rows force $\sigma(0)=4$ and $\sigma(4)=5$, and $O_0\cap O_5=\{1\}$. The graph passes the actual threshold assertion by the same induced-subgraph check as §6, with two cycles and three linear exclusions. The example separates the sufficient hypothesis from the desired broader theorem.

## 8. PROVED · Reproduction and finite scope

Run in the working directory with the offline environment.

~~~sh
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn20_trackA_lab.py
~~~

The main stronger-functional search uses seed 20311. It includes Mirror14, Z31 and its edit, Z63extra, SplitCrown18, the four-cycle products of orders 16 and 64, the order-28 seven-block product, the nested and double insertions, the Paley-43 subgraphs, the two Turn 17 moment inputs of orders 76 and 102, controls from the small certificate tests, cyclic intervals, DAGs, and partial lifts of orders 80 and 99. At each order 12 through 28 it also generates three saturated primes per cutoff at three and four, requiring a sinkless outgoing neighborhood at three. Starts include integer dense, skew, uniform and two-heavy-coordinate profiles. Projected steps use the price and transport at the current profile, with rational reconstruction and optimality checks at the final $x$.

| $q$ | Radius | Main checks | Negative $D_{q,s}$ |
|---|---:|---:|---:|
| 3 | 1 | 282 | 0 |
| 4 | 1 | 138 | 0 |
| 4 | 2 | 138 | 0 |
| 5 | 1 | 28 | 4 |
| 5 | 3 | 28 | 0 |
| 6 | 1 | 20 | 4 |
| 6 | 4 | 20 | 0 |

There were 485 exact zeros in these 654 evaluations. The lab prints the exact negative values and input numerators. All eight negatives are on paths or intervals, so their threshold assertions hold. With seed 171 a separate pass added 598 radius-one DAG evaluations and 594 arc-deletion evaluations at four, and 64 strictly positive weight evaluations at three on inputs having a sinkless outgoing neighborhood. None of those 1,256 was negative. Thus the radius-one totals at three and four are 346 and 1,330. These are minima in $y$ at the chosen $x$, not minima over $x$.

The type search uses seed 2033. On each input it optimizes a ray numerically, rounds it to a positive integer vector $z$ and divides by $q\min_i(Kz)_i$ to obtain exact coverage at one. It checks (20) with fractions. The search included 75 tests of the original type matrices, 300 of their density variants, and 384 further tests on high-transitivity supports. For the latter it used the largest transitive-triple count among four saturated proposals at each even order 12 through 26 and each cutoff three through six. It modified the density entries and reoptimized the ray, retaining the best rational score. No score among the 759 was below one. The all-weight conclusions in §6 rely on the support proofs.

The lab also checks the overlap and cubic identities on 111 selector inputs, verifies one-charge elimination on the small controls, and checks the shifted reversal expansion with explicit stationarity errors and the scaled singular matrix on 45 inputs. Every finite exclusion uses integer or rational signs. No file output, remote computation, or solver status alone is used as a proof.

**OPEN · Boundary of the result.** The unresolved first failure at three must contain a sinkless outgoing neighborhood and defeat (7) for every selector. At every cutoff it must also evade (10), the positive-support tests and the applicable reversal alternative. These are necessary conditions for the specified optimizers, which need not coincide. The stronger-functional searches and the unrestricted type search are finite evidence only.

