# Turn 7 · Digraph arithmetic geometry at the exact CH threshold

**OPEN.** I do not prove Caccetta–Häggkvist at three or in general. The sharp question is whether every finite loopless oriented graph of directed girth greater than $q$ has a vertex with $1+q d^+\le n$. Equivalently its maximum minimum closed score $\Lambda=\max_{w\ge0,\,\sum w=1}\min_i(Bw)_i$ is at most one, as a universal assertion. The integral lift in [Turn 1, §2](dag_foundation.md) proves the nontrivial direction. At positive equalizers $\Lambda=1/P$ by playing $p/P$ and $r/P$.

**KILLED.** At three the requested closed two-step reciprocal inequality already fails on a saturated 28-vertex graph. More strongly, a finite saturated 3-free example violates it and the reciprocal first-return inequality **at the same strictly low vertex**. The example still satisfies strict A1, strict sharp A3 and positive scalar Green energy. Section 2 gives the proof, including a rational bound on every path in the eliminated interior. Section 3 transfers the two failures to primes with safe arcs.

**PROVED.** The new invariant responsible for the separation is an exact quadratic correction under four-cycle substitution. On the tight uniform class, even the linear terms of the two path tests have a compulsory wrong sign somewhere if the graph is unbalanced. Theorem D can force this at almost all vertices conditionally on a CH failure. A different, integral coupling on forbidden return rectangles has a first possible nonzero digit given by the entire shortest allowed return tensor. It uses the minimal inverse and both orientations. Sections 4–7 give the operator calculations and the remaining gap.

## 1. PROVED · Conventions, support and arithmetic

Use tails on rows, $J=\mathbf1\mathbf1^T$, $h=q-2$, $B=I+qA$, $K=B-J$, $F=J-I-A-A^T$. Write $X=\operatorname{diag}p$, $Y=\operatorname{diag}r$, $p=B^{-1}\mathbf1$, $r=B^{-T}\mathbf1$, $P=\sum p=\sum r$. Except for purely algebraic formulas take both vectors positive. Define
$$
 R=BX,\quad R^\star=B^TY,\qquad
 z=(hI+qF)p=(qP-1)\mathbf1-B^Tp,\quad
 D=z-h\mathbf1,\quad \delta=q(P-1).
$$
A star exchanges $A,p$ with $A^T,r$. Both $R$ and $R^\star$ are stochastic. Use $Z=\operatorname{diag}z$, $T=h Z^{-1}R$, $N=Z-hR$, $f=h/z$, $b=Rf-\mathbf1$. Keep $L=\{D\le0\}$ and $U=\{D>0\}$. In this paper
$$
 G=N_{UU}^{-1},\quad M=R_{LL}+hR_{LU}GR_{UL},\quad
 S=Z_L-hM.
$$
The first-return operator formed using $T$ is $hZ_L^{-1}M$. The distinction matters when applying it to $f_L$. In general $S$ need not be symmetric. The scalar under study is $p_L^TS\mathbf1$. Use empty correction terms for empty $U$. Empty $L$ has no reciprocal rows.

Three normalizations matter.

* [Turn 3, §1](dag_turn3.md) uses the **open** transfer $\widehat T=h\operatorname{diag}(Fp)^{-1}AX$. The question specifies the **closed** $T$. The zero residual conditions for one reciprocal step agree up to positive row factors. Two-step residuals differ. At three, where all denominators exist, their respective sign tests are
  $$
  b+R\operatorname{diag}(1/z)b\le0,\qquad
  b+3A X\operatorname{diag}(1/(z-p))b\le0.
  $$
  For the first, $z_i(T^2(1/z))_i-1$ is the displayed residual. For the second multiply $\widehat T^2(1/z)-1/z$ by $\operatorname{diag}(z-p)$ and factor $I-\widehat T^2$.
* The sharp all-$q$ A3 from [the original notes](../../docs/atg3.md) is $h\sum p_i/z_i\le1$. By Cauchy and $p^Tz=P(qP-2)$ it implies $P\ge1$. The literal sum in the question is also tested. At four it accepts $C_8^{1,2}$ with $P=8/9$, since $\sum p_i/z_i=4/7$.
* At order $n=qd+1$ and outdegree $d$, $p_i=1/n$ and $|F_i|=hd-c_i$ for $c_i=d_i^- -d$. Thus
  $$
  z_i=(h+qhd-qc_i)/n=h-qc_i/n.
  $$
  Omitting $h$ on the $qd$ term is valid only at three. The specified $\mathbb Z_{31}$ fixture has $d=8$ at three, so $P=31/25$. It is a useful off-boundary control. The interval with $d=10$ at order 31 and $C_7^{1,2}[C_4^7]$ with $d=9$ at order 28 are tight.

### Support is a filtered tensor condition

**PROVED.** For nonnegative adjacency the vanishing of $\operatorname{tr}(D_1A\cdots D_kA)$ for every diagonal insertion is equivalent to absence of closed walks of length $k$. Diagonal matrix units read the individual monomials. Girth greater than $q$ requires this for **all** $1\le k\le q$, equivalently $(A^j)\circ A^T=0$ for $1\le j<q$ together with looplessness. A single order-$q$ test suffices after imposing the lower orders. Alternatively replace each arc factor by $I+A$ and subtract the all-holding trace. Nonnegative expansion at all $D_i=I$ already detects every forbidden length.

**BARRIER.** At four the bare fourth tensor misses a directed triangle. The linear identity $hI+qF=qJ-B-B^T$ forgets orientation. Even the directed path restriction only fixes support. At three it gives $A^2\circ(I+A^T)=0$, so every genuine two-step endpoint lies in $O_i\cup F_i$. For a saturated graph both directions on each gap have a two-step path, since a missing arc is blocked exactly by a short return. Neither fact specifies the endpoint multiplicities or the inverse heights of the middle vertices. The saturated counterexample below satisfies all of these restrictions.

### Two places and a common lattice

**PROVED.** Use $\mathcal R_q=\{a/b:\gcd(b,q)=1\}$, the intersection of the local rings at primes dividing $q$. For composite $q$ this notation avoids treating $q$ as a prime. Put $Q=|\det B|$, $\sigma=\operatorname{sgn}\det B$. Then $Q\equiv\sigma\bmod q$, $B\in{\rm GL}_n(\mathcal R_q)$ and
$$
 B^{-1}\equiv\sum_{j=0}^{m-1}(-qA)^j\pmod{q^m}.
$$
Multiplication by $B$ proves the congruence. The lattice quotient $\mathbb Z^n/B\mathbb Z^n$ has order $Q$. The order of $[\mathbf1]$ there is the minimal denominator of $p$ since $s\mathbf1\in B\mathbb Z^n$ iff $sp$ is integral. This is the denominator used in the cyclic lift. The transposed quotient supplies the analogous order for $r$. Both are prime to $q$, and $p,r\equiv\mathbf1$, $P\equiv n\bmod q$.

The determinant lemma gives $\det K=\det B(1-P)$. Invertibility of $K$ over $\mathcal R_q$ requires $\gcd(1-n,q)=1$. Minimality alone does not give that congruence. Use the integral adjugate in §6 even when $H=K^{-1}$ has bad denominators. At the real place minimum strict order gives $H\ge0$, $p,r>0$, $P<1$ by [Turn 1, §2](dag_foundation.md). Saturation may be imposed by extension at the same order. The high Green inverse exists on every positive input by the substochastic series in [Turn 1, §5](dag_foundation.md). These are different positivity statements. Here arithmetic geometry refers to these explicit lattice, height, transport and real positivity identities. No arithmetic intersection theorem is assumed.

## 2. KILLED · Two reciprocal tests and the invariant that separates them from energy

### A small saturated witness

**PROVED by exact arithmetic.** Let $C_k(G)$ in this section mean the interval on $3k+1$ labels with steps $1,\ldots,k$, replacing **only zero** by $G$. All other blocks are singletons. Let $B_0$ have zero-based outgoing masks
$$
 (48,5,128,70,544,524,19,337,75,270).
$$
Replace label 1 by the ten-vertex crown with arcs $L_i\to R_i$, $R_i\to L_j$ for $i\ne j$, in left-then-right order. Call the resulting 19-vertex graph $C$. For $C_1(C_2(C))$ the exact solve gives
$$
 P=\frac{288617609878}{288572532763},\qquad
 z_6=\frac{295361024704}{288572532763},\qquad
 8\cdot10^{-7}<z_6(T^2(1/z))_6-1<9\cdot10^{-7}.
$$
The lab prints the entire rational excess. It checks positive equalizers, orientation, girth and saturation. The first-return margin here is positive. A 23-vertex nonsaturated witness and another saturated one of order 31 are in `witnesses()`. The next construction moves the failure to a strict low and defeats the first-return test itself.

### PROVED · A four-cycle transformation

Use the unnormalized units of Turn 3 at $q=3$. Write $Bw=t\mathbf1$, $\sum w=t+d$, $Z_i^0=((I+3F)w)_i=t+D_i^0$, $M^0=B\operatorname{diag}w$, $\mathcal F=M^0D^0$ and
$$
 V=\sum_i w_i(D_i^0)^2,\qquad b_i^0=t^2 b_i
 =-\mathcal F_i+\left(M^0((D^0)^2/Z^0)\right)_i .
$$
Here $d$ is a **mass excess**, independent of the outdegree notation elsewhere. We take $d>0$. In $C_1(G)$ keep all old atom masses and put
$$
 x_0=t+d,\quad (x_1,x_2,x_3)=t\mathbf1+\tfrac d{20}(27,18,21),\qquad
 t'=4t+81d/20,\quad d'=d/4.
$$
With $y=(t,x_1,x_2,x_3)$ the four equations $y_j+3x_{j+1}=t'$ hold cyclically. Reflecting singleton masses and using the left equalizer in block zero gives a positive left solution. Substitution preserves girth by projection and saturation by the two directions of every old or quotient gap.

An old deviation shifts by $-27d/20$. The new deviations in order $1,2,3$ are $(9,-3,21)d/20$, by $y_j-y_{j+1}$. Consequently
$$
 \mathcal F'_i=\mathcal F_i+(27d/20)^2\quad(i\text{ old}),\qquad
 \mathcal F'_1=81d^2/400.
$$
Indeed the old increment is $-27td/20+3x_1(9d/20)$, and the singleton value is $(9d/20)(x_1-x_2)$. Expanding the new second moment using $\sum w_iD_i^0=3(t+d)d$ gives
$$
 V'=V-\tfrac{99}{20}td^2-\tfrac{3861}{800}d^3 .
$$
Thus the following three quantities are unchanged on old labels or globally, respectively,
$$
 \boxed{D_i^0-\tfrac95d,\qquad
 \mathcal F_i+\tfrac{243}{125}d^2,\qquad
 V-\tfrac{33}{5}(t+d)d^2.}                                      \tag{1}
$$
This follows by substituting $d'=d/4$ and $t'$ in each expression. The first two keep track of a specific label. The third controls a global quadratic cost.

### PROVED · A finite simultaneous failure including the Green tail

Take as core the depth-3,578 graph with the largest-$W$ rounding specified by [Turn 3, §1, (37)](dag_turn3.md). We use its established bounds as a lemma. In the preceding unnormalized units it is saturated, strong, 3-free, with positive equalizers, and has
$$
 1\le t_0<8^{3578},\quad 1/3500\le d_0<1/2900,\quad
 |D_i^0|<900,\quad D_a^0<0,\quad \mathcal F_a<-6/1000
$$
at the tracked original label $a=6$ in the crown before wrapping. The size bound on deviations uses $1+3578/4<900$. Now apply **6,000 additional $C_1$ substitutions**. This changes the quotient and removes the auxiliary block at every new level. In what follows put $m=6000$, $t=t_m$, $d=d_m$ and use the final normalized $R,z,G$.

By (1), $a$ stays strictly low and
$$
 b_a^0\ge-\mathcal F_{a,m}>6/1000-(243/125)d_0^2.
$$
Every new label 2 stays low. Every new label 1 stays strictly high, since at birth its deviation is $9d_j/20=(9/5)d_{j+1}$, and the first invariant keeps this equality with the current excess. From a core row, before hitting a low label, one can reach only core labels and labels 1. From a label 1 the only exits besides holding are its own 2 and later labels 1. In particular **no label 3 is needed in this Green solve**.

Put $K_0=1000\cdot8^{3578}$, $\eta=2K_0/4^m$. On the core, $b^0\ge-K_0$ by (1) and $|\mathcal F_{i,0}|\le900t_0$. On every label 1, $b^0\ge-3d_0^2$ by its birth value and (1). Every row in this reachable region sends at most $2/4^m$ of its mass into the core, since old closed row mass there is $t_0/t$ or zero. The same bound applies at $a$.

For the closed two-step test, all final $|D_i^0|\le901$, so $1/z_i\le2$. For the open test the coefficient on a successor uses $1/(z_i-p_i)$, also at most two. Indeed the largest new atom is below $t/3$ by the four equations and the core atoms are smaller. The scaled residual for either test is therefore at least
$$
 6/1000-(243/125)d_0^2-2(\eta+3d_0^2)>1/200.                   \tag{2}
$$

For the first-return test restrict to the reachable high states just described, let $P_U$ denote the corresponding restriction of $R$, and put $C_U=\operatorname{diag}(1/z_U)P_U$ there. Every earlier state sends more than $1/2$ to the newest 1, which sends more than $1/2$ to the newest 2, a low. The newest 1 itself has this one-step escape. These inequalities follow from $3x_1/t',3x_2/t'>1/2$. Hence $\|C_U^2\|_\infty\le3/4$ and $\|(I-C_U)^{-1}\|_\infty\le8$. The Green correction has
$$
 Gb_U^0=(I-C_U)^{-1}\operatorname{diag}(1/z_U)b_U^0
 \ \ge\ -K_0\mathbf1_{\rm core}-8(3d_0^2+\eta)\mathbf1
$$
on these states. To see this, keep the zeroth term of the core charge separately. Applying $C_U$ once to $K_0\mathbf1_{\rm core}$ costs at most $\eta$ everywhere, and the entire remaining series has norm at most eight. High states outside this region are unreachable before return and cannot affect the restricted equation. By Green elimination,
$$
 \boxed{\ t^2\big[(M(1/z_L))_a-1\big]
 =b_a^0+R_{aU}Gb_U^0
 >6/1000-(243/125)d_0^2-\eta-8(3d_0^2+\eta)>1/200.\ }          \tag{3}
$$
The inequalities hold at the specified finite depth and every greater depth. The lab checks their rational endpoints and the polynomial recurrences. There is no need to materialize a matrix of the final order.

### PROVED · Strict global certificates on the same graphs

For a real vector $v$ the exact identity at three is
$$
 v^TXNv=\tfrac12\sum_{ij}p_iR_{ij}(v_i-v_j)^2
            +\sum_i p_i(3D_i/2-\delta/2)v_i^2.                 \tag{4}
$$
This uses $(p^TR)_j=p_j(1+\delta-D_j)$. Here $D=D^0/t$ is normalized. The four outer blocks all have mass at least $1/5$, $P<2$, and $\|D\|_\infty<1/100$. Let $v=c\mathbf1+y$ with $p^Ty=0$, and $Y_0=\sum p_i y_i^2$. Let $e_j$ be the mean squared difference of independent samples from successive blocks $j,j+1$ using their conditional $p$ laws. The first term in (4) is at least $(3/50)\sum e_j$. Two independent samples from any prescribed pair of blocks can be joined through at most two sides of the undirected four-cycle, using an independent intermediate point. For the same block use a neighbor and return, which gives a bound $4e_j$ by the elementary square inequality, or the sharper $2e_j$ by independence since the mean squared difference within the block is twice its variance. For distinct blocks the bound is $2\sum e_j$. Thus $Y_0=(2P)^{-1}\sum p_i p_j(y_i-y_j)^2\le P\sum e_j$, and the Dirichlet term is at least $3Y_0/100$.

For precision, $901/t<1/1000$ and $\delta=3d/t<1/1000$ here. Writing $V_m/t^3=\sum p_iD_i^2$ and using $p^TD=P\delta$, (4) is bounded below by
$$
 P\delta c^2-3|c|\sqrt{(V_m/t^3)Y_0}+Y_0/50 .
$$
Now $V_m\le V_0<10^6t_0$, $t\ge4^m t_0$, $d=d_0/4^m$, so $(V_m/t^3)/\delta\le10^6/(3d_0\,4^m)<1/10000$. The displayed quadratic is positive definite. This proves strict weighted A2 directly. Testing a positive Perron vector of $T$ gives $\rho(T)<1$. Testing the harmonic extension of $\mathbf1_L$ gives $p_L^TS\mathbf1>0$. For A3 use
$$
 \sum p_i/z_i=P-P\delta+\sum p_iD_i^2/z_i
 < P-P\delta+2\delta/10000<1.
$$
These proofs use the output of the four-cycle calculation, without assuming a general A2 inequality.

**BARRIER.** The local failure costs order $t^{-2}$ at a row of tiny mass. The global second moment costs at most $V_0/t^3$. First return can only use the high states reached before a low, which is why even the full reciprocal Green correction misses this row. The positive global signs do not follow from that boundary vector.


## 3. PROVED · Substitution, cyclic lifts and transfer to primes

### Exact transformation laws

Let the exterior be $A_0$ and the interior data carry a superscript $i$. Put $L_i=\sum p^i=\sum r^i>0$, $C=\operatorname{diag}(1/L_i)+qA_0$, $x=C^{-1}\mathbf1$, $x^\star=C^{-T}\mathbf1$, $y_i=x_i/L_i$, $y_i^\star=x_i^\star/L_i$. Assume the resulting masses positive. The row and column equations give
$$
 p_{iv}=y_i p_v^i,\quad r_{iv}=y_i^\star r_v^i,\quad
 z_{iv}=y_i z_v^i+q(F_0x)_i,\qquad
 R_{ii}=y_iR^i,\quad R_{ij}=q(A_0)_{ij}\mathbf1(y_jp^j)^T\quad(i\ne j).
$$
Use the transpose data for $z^\star,R^\star$. The diagonal blocks of $N$ are $y_iN^i+q(F_0x)_iI$ and the other blocks are $-hR_{ij}$. The blocks of $T$ equal $hZ_i^{-1}R_{ij}$ with the **new** row heights. Thus the new high sets $U_i$ are obtained by thresholding the affine formula. Old Green blocks cannot simply be pasted together.

Here is an explicit smaller inverse. Put $D_b=\bigoplus_i N_{ii}[U_i,U_i]$, let $E$ insert block constants on the nonempty $U_i$, and let $V^T$ sum on each such block against the new right masses. Write $C_b=hq A_0$ restricted to these indices. Then
$$
 G=D_b^{-1}+D_b^{-1}E(I-C_bV^TD_b^{-1}E)^{-1}C_bV^TD_b^{-1},
 \qquad M=R_{LL}+hR_{LU}GR_{UL},\quad S=Z_L-hM.                 \tag{5}
$$
Every diagonal inverse exists by the high row bound. Multiplication verifies the formula for $N_{UU}=D_b-EC_b V^T$. Invertibility of the middle factor follows by lifting a null vector by $D_b^{-1}E$. This also gives the first-return matrix formed from $T$ by left scaling. The determinant transformation at the arithmetic place is
$$
 \det B_{\rm full}=\left(\prod_i\det B^i\right)\left(\prod_i L_i\right)\det C .
$$
Factor the block diagonal $B^i$ out of the full matrix and use $\det(I+UV)=\det(I+VU)$ on the interblock constant columns. This proves the formula over the rationals even when individual $L_i$ are nonunits. For the path tensor, expand each arc into internal and exterior parts. A cyclic word with an exterior step projects to a nonempty closed walk on the exterior after deleting internal steps. A word without one stays in one interior. This proves girth inheritance, including under partial interblock densities supported on the same exterior.

If all inner graphs are balanced tight, $p^i=r^i$, $L_i=1$, $z^i=h\mathbf1$. The heights pull back, and the inclusion $E_0$ of block constants intertwines $R,T,N$ and the corresponding starred maps. Restricting $E_0$ to high or low indices intertwines the two Green inverses, $M$ and $S$, by uniqueness. In particular the scalar boundary energy, both reciprocal tests on block data and both A3 sums pull back. For strong exteriors positive Perron vectors pull back too, giving the same spectral radii. This covers the integral cyclic lifts $w_i=tp_i\equiv1\bmod q$, where each internal closed degree is $w_i$. For a uniform wrap by $m=qk+1$ equal copies of one graph of total $P$, the common multiplier is $a=1/(1+(m-1)P)$, the new $D$ is $aD$, and $R$ acts on identical profiles by
$$
 u\longmapsto aRu+(m-1)a\mathbf1 p^Tu .
$$
The height signs persist. Applying (5) on identical profiles gives the same formulas with this rank-one update. This uniform wrap differs from the single occupied block in §2.

### PROVED · The two kills persist on prime supports

For either saturated example in §2 take $w=p/P$, $\beta=1/P-e$, $a=(1-e^2)A$,
$$
 \alpha_i=(\beta-q(aw)_i)/w_i,\quad
 C=\operatorname{diag}\alpha+qa,\quad C^Ty=\beta\mathbf1 .
$$
Here $e>0$ is sufficiently small in $q\mathcal R_q$. At zero the solutions are $w,r/P$. Since $\alpha_i=1-e/w_i+qe^2(Aw)_i/w_i$, the diagonal and all supported exterior densities are strictly between zero and one for small $e$. Both equalizers stay positive. We need $P$ to be a unit in $\mathcal R_3$ for this lift. For the order-28 example this follows from $P\equiv28\bmod3$.

**Arithmetic detail.** The large example starts at order 19. Each seven-block step adds an auxiliary block of size $W+1$ and five singletons, with $W\equiv1\bmod3$. Each four-cycle step adds three. Thus the order is congruent to $19+3578\cdot7\equiv0\bmod3$, making $P$ a nonunit. Before using the perturbation, replace the initial rounding depth 3,578 by **3,579** for the prime version. In (37) of Turn 3 the next shift subtracted at the root is $(405d-36u)/301>0$, since $d\ge1/3500$ and $u<21/10000$. Its quadratic increment is at most $1.46d^2+0.406u^2<1/100000$. The new $d'=(d+u)/7$ is still between $1/3500$ and $1/2800$, the deviation bound is still $900$ and $t_0<8^{3579}$. Equations (2)–(4) still hold using $599/100000$ instead of $6/1000$, $1/2800$ instead of $1/2900$, and $8^{3579}$ instead of $8^{3578}$. Now the order is $1\bmod3$.

Choose arbitrarily large $n$ clearing the mass and density denominators, so each $n_i=nw_i$ is integral and divisible by the density denominators, and $n\beta\equiv1\bmod q$ with $n\beta$ integral. This is possible by the unit condition and the Chinese remainder theorem. Use biregular intertype pairs of density $a_{ij}$ and the internal cyclic interval of width $(\alpha_i n_i-1)/q$. This is an integer by $Cw=\beta\mathbf1$ and positive for large $n$. Explicitly, for density $s/m$ split both sides into $m$ equal parts, each part reaching the next $s$ target parts cyclically starting at its own index. Strong connectivity, projection and the prime argument of [Turn 2, Theorem D](dag_turn2.md) apply. A partial module meeting another type would require both exterior directions from the two crossing directions of a proper cut in a strong interval. A proper union of types is distinguished by partial incidence. A module inside one type is excluded by primeness of the interval. There are safe additions within each type for large $n$.

On types the new $R$ is $C\operatorname{diag}(w)/\beta$ and heights are $q/\beta-1-C^Tw/\beta$. Right and left masses per vertex are $1/(n\beta)$ and $y_i/(\beta n_i)$. Thus the closed two-step failure persists by continuity. For (3), classification of ties in the old core might change. The proof of (3) bounds the correction for **every** choice of high subset inside that core satisfying $z\ge1$, keeping the tracked row low. At the initial point every tie assignment has an invertible restricted solve by the same two-step escape on the reachable part. There are finitely many assignments, the new singleton signs are strict, and the coefficients on the reachable part vary continuously with $e$. The strict bound therefore persists. No uniformity in the number of core labels is required.

**BARRIER.** This gives prime examples and saturated examples separately. The proof gives neither property simultaneously with the other. All examples here have $P>1$. The prime construction has outdegree $(n\beta-1)/q$, outside the tight class.

## 4. PROVED · Exact uniform expansion and the direction of the first variation

Assume strong connectivity, $n=qd+1$, $A\mathbf1=d\mathbf1$. Put
$$
 \mu=\mathbf1/n,\quad R=B/n,\quad x=qc/(nh),\quad X_0=\operatorname{diag}x.
$$
Then $\mu^Tx=0$, $R^T\mathbf1=\mathbf1+h x$, $L=\{x\ge0\}$ and $U=\{x<0\}$. Freeze $R$ and vary prices $z(s)=h(\mathbf1-sx)$, $0\le s\le1$, keeping the partition from $s=1$. Put $f_s=1/(1-sx)$, $T_s=\operatorname{diag}(f_s)R$. This parametrizes the rational expansion in the actual small vector $x$, without requiring a differentiable family of zero-one graphs. Each Taylor coefficient below is the coefficient of $s^j$, with the factorial already divided out. Bounds on remainders depending on a return time or mixing time are **not** uniform in $n$. We give separate sign arguments at $s=1$.

### The two-step test

The scaled excess is
$$
 z_i(s)(T_s^2(1/z(s)))_i-1
 = [R(f_s\odot R f_s)]_i-1=s\ell_i+s^2 k_i+O(s^3),
$$
where
$$
 \ell=R(I+R)x=\frac{q}{hn^3}\big[(n+1)c+q(n+2)Ac+q^2 A^2c\big],\qquad
 k=R[x^2+x\odot Rx+R(x^2)] .                                    \tag{6}
$$
The unscaled difference has coefficients $\ell/h$ and $(k+x\odot\ell)/h$. For an $R$ path from $i$, the scaled expression averages $1/[(1-sx_{X_1})(1-sx_{X_2})]-1$. The quadratic contribution is half the sum of the square of the path sum and the sum of the squares. At $s=1$ the exact scaled excess is at least $\ell_i$ since $-\log(1-u)\ge u$ and $\exp v\ge1+v$. At a balance $c_i=0$, the linear test asks $(n+2)(Ac)_i+q(A^2c)_i\le0$. The Turn 1 test asks $(Ac)_i\le0$. The tensor removes the predecessors from the last sum without deciding its sign.

There is a quick sign check even before introducing stationarity,
$$
 \mathbf1^T\ell=h(2\|x\|_2^2+x^TRx)>0
$$
for nonzero $x$ in the near-regular range, since $\|R\|_2\le\sqrt{1+h\|x\|_\infty}<2$. Thus the first-order **vector** test is already impossible at nonzero imbalance. The sum has quadratic size because $R$ itself records $x$ in its column sums.

### Stationarity and first returns

Let $\pi>0$ be the stationary probability column, $R^T\pi=\pi$. For any positive right equalizer in §1 use $\mu=p/P$ temporarily, so $(\mu^TR)_i/\mu_i=1+\delta-D_i$. The log-sum inequality, applied separately at each output of $R$, gives
$$
 0\le {\rm KL}(\pi\Vert\mu)-{\rm KL}(\pi\Vert R^T\mu)
 =\sum_i\pi_i\log(1+\delta-D_i)\le\delta-\pi^TD .                \tag{7}
$$
The last inequality is strict unless all the ratios are one. At tight uniform mass, $\alpha=\pi^Tx>0$ for $x\ne0$. One also has
$$
 \alpha=h\,\mu^TX_0(I-R+\mathbf1\mu^T)^{-1}x .
$$
Indeed $(\pi-\mu)^T(I-R)=h\mu^T X_0$ and $(\pi-\mu)^T\mathbf1=0$. In particular the first derivative can carry two factors of the imbalance after averaging.

Put $Q_U=(I-R_{UU})^{-1}$, well-defined if $U$ is nonempty by irreducibility and nonempty $L$. Use $X_U=\operatorname{diag}(x_U)$. Then
$$
 \begin{aligned}
 M_s&=R_{LL}+R_{LU}(I-R_{UU}-sX_U)^{-1}R_{UL}
      =M_0+sM_1+s^2M_2+O(s^3),\\
 M_j&=R_{LU}Q_U(X_UQ_U)^j R_{UL}\qquad (j=1,2),\\
 M_s f_{s,L}-\mathbf1
 &=s(M_0x_L+R_{LU}Q_U x_U)\\
 &\quad+s^2\big[M_0 x_L^2+M_1x_L+R_{LU}Q_U X_UQ_U x_U\big]+O(s^3).
 \end{aligned}                                                  \tag{8}
$$
This is the inverse expansion, using $Q_U R_{UL}\mathbf1=\mathbf1$. When $U$ is empty drop every excursion term. With $\tau$ the first positive return to $L$, the tested value before subtracting one is exactly $\mathbb E_i\prod_{j=1}^\tau f_s(X_j)$. For each fixed finite chain the hitting time has a geometric tail by a finite path to $L$ from each state, justifying differentiation near zero. The coefficients are the expected path sum and half the expected square of that sum plus half the expected sum of squares. The full excess again dominates the linear one. The unnormalized $\pi_L$-average of the linear term is $\alpha$ by $\pi_L^TM_0=\pi_L^T$ and $\pi_L^TR_{LU}Q_U=\pi_U^T$. Thus some row fails whenever $x\ne0$. The fixed-length $k$ path has average linear term $k\alpha$ by stationarity.

### Scalar energy, spectral radius and A3

With $S_s=h(I-sX_L-M_s)$, equations (8) give
$$
 \mu_L^TS_s\mathbf1
 =-\frac{h^2}n s\,x_U^TQ_U x_U
 -\frac hn s^2\,\mathbf1_L^TR_{LU}Q_U X_U Q_U x_U+O(s^3).      \tag{9}
$$
Use $\mathbf1_L^TR_{LU}Q_U=\mathbf1_U^T+h x_U^TQ_U$ and $\sum x_i=0$. Both coefficients are strictly negative when $x\ne0$. At $s=1$ the exact expression is
$$
 -\frac{h(h+1)}n x_U^T(I-R_{UU}-X_U)^{-1}x_U<0,
$$
by $p^TN=(h+1)D^TX$ and harmonic extension. The first coefficient in (9) is linear in the artificial price parameter and already quadratic in $x$ after column cancellation.

For A1 let $(I-R)g=x-\alpha\mathbf1$, $\pi^Tg=0$. The Perron eigenvalue is simple near zero, and
$$
 \rho(T_s)=1+s\alpha+s^2\beta+O(s^3),\qquad
 \beta=\pi^T(x^2+x\odot Rg)
 =\alpha^2+\tfrac12\pi^T[g^2-(Rg)^2+(x-\alpha)^2].             \tag{10}
$$
Expand a right eigenvector $\mathbf1+sg+s^2w$ against $\pi$ and substitute the Poisson equation. The last mean is nonnegative by Jensen and stationarity. At the actual price, applying Jensen to the logarithm of the positive Perron equation and averaging under $\pi$ gives
$$
 \log\rho(T_s)\ge-\pi^T\log(1-sx)\ge s\alpha .
$$
More generally (7) and Jensen give $\rho(T)\ge h/(\pi^Tz)\ge h/(h+\delta)$ on any strong positive input. Thus a strict obstruction must have $\rho(T)>1$.

Sharp A3 has expansion and exact remainder
$$
 \mu^T f_s=1+s^2\mu^T x^2+O(s^3)
 =1+s^2\mu^T\big[x^2/(1-sx)\big].                              \tag{11}
$$
Divide by $h$ for the unscaled version. For $h>1$ that version has fixed slack near balance.

**PROVED.** All five sharp tests on a strongly connected tight uniform graph are equivalent to $c=0$. They give equality there. The argument requires no girth. The two first derivatives in (6),(8) having a positive entry is a conditional obstruction, not an example with $q$-free tight unbalanced data. Proving any of these signs from the tensor on this class would already prove rigidity.

### PROVED · Amplifying the first two means together

The construction of [Turn 2, Theorem D](dag_turn2.md) can be required to give $Rx>0$ and $R^2x>0$ at every marked type, and hence a positive linear term in (6) at more than $(1-\xi)n$ balanced vertices. Here is the additional induction.

Use the notation of that construction, $Cw=\mathbf1$, $R=C\operatorname{diag}w$, $t=(C^T-C)w/q$. On realized uniform types $x=qt/h$. The exact identities are $w^Tt=0$ and $w^TRt=q\sum w_jt_j^2>0$ for nonzero $t$. Start without marks. Under the amplification, heavy layers have mass $H$, internal operator $bH R$ and imbalance $s_\theta t$, $s_\theta=bH+L\theta>0$. Light layers have imbalance zero. The exterior mean of the next imbalance on every heavy row is zero. Hence $R't'$ on a heavy layer is $bHs_\theta Rt$. Its layer mean is strictly positive. On a light row the biased transition gives $qH\tau s_\tau\sum w_jt_j^2>0$. Therefore on an inherited mark the internal part of $R'^2t'$ is $(bH)^2s_\theta R^2t>0$ and the exterior contribution is positive by the next layer mean. On a new light mark the internal term is positive and the biased exterior mean of $Rt$ stays positive for sufficiently small $\tau>0$ by its strict unbiased mean. This choice is compatible with the open inequalities and rational density in Theorem D. Its lifting proof is unchanged. The two rounds on forbidden cycles in the lab check the algebra. They do not provide a $q$-free starting obstruction.


## 5. PROVED · A symmetric two-orientation Green form

Let $W=YBX$. Its row and column sums are $r,p$. Thus $R^\star$ is the adjoint of $R$ between the spaces with measures $p$ and $r$. In general $R^\star$ does not reverse a stationary $R$ chain. Define
$$
 \begin{aligned}
 \mathcal L&=
 \begin{pmatrix}
 \operatorname{diag}(r z^\star)&-hW\\
 -hW^T&\operatorname{diag}(p z)
 \end{pmatrix},\\
 \mathcal L[u,v]&=
 h\sum_{ij}W_{ij}(u_i-v_j)^2+
 \sum_i r_iD_i^\star u_i^2+\sum_i p_i D_i v_i^2.
 \end{aligned}                                                  \tag{12}
$$
Products of two vectors in a diagonal are entrywise. The equal marginals prove the second formula. The constant pair has value $2P\delta$. Normalize the two diagonal blocks to identity. The resulting block matrix is positive semidefinite exactly when
$$
 h\|\operatorname{diag}\sqrt{r/z^\star}\ B\ \operatorname{diag}\sqrt{p/z}\|_2\le1 .
$$
Equivalently the squared norm is the Perron root of
$h^2\operatorname{diag}(1/z^\star)R\operatorname{diag}(1/z)R^\star$
by diagonal similarity. The heights are on **opposite** sides from the same-orientation $T,T^\star$ in each factor. At $P=1$ semidefiniteness forces the constant pair into the kernel, hence $D=D^\star=0$, equivalently $p=r$. Conversely at tight balance (12) is a sum of squares.

Take both sets of strictly high coordinates together as the interior $U_b$ and the remainder as boundary $L_b$. Its principal matrix is positive definite, by the positive high potential and nonnegative edge squares on vectors zero on the boundary. It has a nonnegative inverse by the row series after dividing by its positive diagonal. Thus the Schur complement $S_b$ on $L_b$ satisfies
$$
 \mathbf1^TS_b\mathbf1=2P\delta-
 \begin{pmatrix}r D^\star\\pD\end{pmatrix}_{U_b}^{\!T}
 (\mathcal L_{U_bU_b})^{-1}
 \begin{pmatrix}r D^\star\\pD\end{pmatrix}_{U_b}.                \tag{13}
$$
Complete the square by holding the boundary at one and minimizing over the interior. This proof also covers an empty interior. If the boundary is empty then $P>1$ already. Otherwise a nonnegative left side suffices for CH on the input. When $P<1$ it is strictly negative. At $P=1$ and nonzero imbalance the subtracted energy is strictly positive. This is a scalar alternative to the full norm bound.

**PROVED · Compatibility with substitution.** With the notation of §3 take $U_i,V_i$ to be means of $u_i,v_i$ under $r^i/L_i,p^i/L_i$, respectively. Write $\mathbb E_i^\star,\mathbb E_i$ for these averages. Substitution into (12) gives
$$
 \begin{aligned}
 \mathcal L[u,v]={}&\sum_i\mathcal L^i[y_i^\star u_i,y_i v_i]\\
 &+q\sum_i\left[x_i^\star(F_0x^\star)_i\mathbb E_i^\star u_i^2+
                 x_i(F_0x)_i\mathbb E_i v_i^2\right]
 -2qh\sum_{i\to j}x_i^\star x_j U_i V_j .
 \end{aligned}                                                  \tag{14}
$$
The interblock term factors because every supported pair is complete. If the exterior is regular in both directions of degree $k$ with at least $hk$ gaps per row and all inner totals equal, the block masses agree and are constant. Jensen and $2U_iV_j\le U_i^2+V_j^2$ show that inner positivity implies full positivity. If all interiors are balanced tight, split each profile into its mean and centered part. In (14) the mean terms are the exterior form, and centered terms are sums of nonnegative inner forms and nonnegative gap potentials. The mixed terms vanish because the inner constant pair is null and the means of the centered parts vanish separately. Full positivity is then equivalent to exterior positivity.

**PROVED · What the short path tensor adds.** Set $C_j=\{j\}\cup O_j$, $E_i=\{i\}\cup I_i$, $m=qP-2$. Inclusion–exclusion on $W$ gives
$$
 z_i+z_j^\star=m+(q-1)(p_i+r_j)
       +q W(C_j^c,E_i^c)-qW(C_j,E_i).                           \tag{15}
$$
Indeed $q p(E_i)=qP-1-z_i+(q-1)p_i$ and similarly for $r(C_j)$. If $i\leadsto j$ has length $1\le t\le q-3$, the last rectangle vanishes. An entry gives a return of length at most three including the entering and exiting steps. For $i=j$ only $W_{ii}=r_i p_i$ remains. At three the excess $W(C_i,E_i)-r_ip_i$ summed over $i$ detects every directed triangle with positive weight. At four an arc gives a completely empty rectangle. The bound $t\le q-3$ is essential here.

**OPEN.** I cannot deduce the norm bound or even (13)'s nonnegative sign from these exclusions. Testing the form on a single pair of constants would just recover the mass question. The independent arithmetic coupling next retains the shortest allowed returns lost by that test.

## 6. PROVED · The adjugate on a forbidden return rectangle

### The inverse algebra and its support barrier

At a strict minimum put $H=K^{-1}$, $u=H\mathbf1=p/(1-P)$, $v=H^T\mathbf1=r/(1-P)$, $s=\mathbf1^Tu$. Then
$$
 qHA=I-H+u\mathbf1^T,\qquad qAH=I-H+\mathbf1v^T,
$$
$$
 q^2HA^2H=(I-H+u\mathbf1^T)(I-H+\mathbf1v^T),\qquad
 q^2AHA=qA-I+(1+s)J-u\mathbf1^T-\mathbf1v^T+H .              \tag{16}
$$
The second sandwich follows from $qA=K+J-I$. For each $i$, under the weights $H_{kl}$ with $k,l\ne i$, the events $k\in O_i$ and $l\in I_i$ are independent with probabilities $1/q$. In fact the restricted total is $s-u_i-v_i+H_{ii}$, both margins are this number divided by $q$ by the first line, and the intersection is the diagonal of $AHA$. The intersection excludes $k=l$ and $k\to l$ by girth. This is a restriction on the **support of the arc matrix** inside the rectangle. It does not force $H_{kl}=0$ there.

**BARRIER.** A Hadamard mask cannot be passed through the two factors $H$. With a positive matrix on both sides of a nonzero $A^2$ every sandwich entry is positive. Even a trace contraction has to keep the intermediate indices. The following change of normalization keeps those indices intact.

### A canonical integral transport

Keep $Q,\sigma$ from §1, and use new symbols
$$
 W_0=QB^{-1},\quad a=Qp,\quad b_0=Qr,\quad d_K=Q(1-P),\quad
 Z_K=\sigma\operatorname{adj}K .
$$
All are integral, including the defect $d_K$. The determinant lemma and rank-one inverse formula give
$$
 \begin{aligned}
 QZ_K&=d_K W_0+a b_0^T,&
 BZ_K&=d_KI+\mathbf1 b_0^T,&
 Z_K B&=d_KI+a\mathbf1^T,\\
 Z_K&\equiv\sigma((1-n)I+J)\pmod q.
 \end{aligned}                                                  \tag{17}
$$
For the singular case apply the adjugate identity to $B-\lambda J$ and specialize the polynomial formula at $\lambda=1$. The congruence uses $\operatorname{adj}(I-J)=(1-n)I+J$. At a strict minimum $Z_K=d_K H\ge0$. Formula (17) expresses the real inverse using a lattice whose denominator stays defined even at $P=1$.

Fix a path $x\leadsto y$ of length $1\le t\le q-1$. Then $B_{yx}=0$. On $C_y\times E_x$ put
$$
 C_{kl}=B_{yk}(Z_K)_{kl}B_{lx},\qquad
 \alpha_k=B_{yk}a_k,\qquad \beta_l=(b_0)_l B_{lx}.
$$
The row and column sums are $\alpha,\beta$ by (17), since $k\ne x$ and $l\ne y$. Each marginal totals $Q$. At a strict minimum $C/Q$ is a coupling of the stochastic rows $R_y,R^\star_x$. At $P=1$ it is their product. Its centered integer array satisfies
$$
 Q C_{kl}-\alpha_k\beta_l
      = d_K\,B_{yk}(W_0)_{kl}B_{lx}.                            \tag{18}
$$
The right-hand matrix without $d_K$ has zero marginal sums even if $d_K=0$, by $BW_0=W_0B=QI$. This is a two-sided constraint on a shared array, not a separate choice of transport at each arc.

### First possible digit and the cycle space

Let $t\le q-2$, $e=[k\ne y]+[l\ne x]$. The path from $l$ to $k$ through $x,y$ has length $t+e\le q$. Every walk back of length $0,\ldots,q-t-e$ is excluded. Expand $B^{-1}$ in §1 and use $B_{yk}B_{lx}=q^e$. The result is
$$
 B_{yk}(W_0)_{kl}B_{lx}
 \equiv\sigma(-1)^{q+1-t-e}\,q^{q+1-t}
              (A^{q+1-t-e})_{kl}\pmod{q^{q+2-t}}.              \tag{19}
$$
The first possible digit counts the shortest allowed completions, with a sign from the two endpoints. No division by $d_K$ modulo $q$ occurs.

On an arc $x\to y$, put $L_0=(A^{q-2})_{O_y,I_x}$. Order the row $y$ and the column $x$ first. The matrix $D^a=(B_{yk}(W_0)_{kl}B_{lx}/q^q)_{kl}$ is integral and
$$
 \boxed{\quad D^a\equiv
 J_a:=\sigma(-1)^q
 \begin{pmatrix}
 \mathbf1^TL_0\mathbf1&-\mathbf1^TL_0\\
 -L_0\mathbf1& L_0
 \end{pmatrix}\pmod q .\quad}                                  \tag{20}
$$
The first row and column are forced by the zero margins. In chain language the zero-margin arrays are the cycle lattice of a complete bipartite graph. A basis over $\mathbb Z$ consists of $(e_k-e_y)(e_l-e_x)^T$ for $k\in O_y,l\in I_x$. Subtract the combination with coefficients the interior cells and all remaining entries vanish by the margins. Thus (20) specifies the coordinates in an integral basis without a field assumption. At three the coefficients are signed incidences of the fourth arc completing each square.

**PROVED.** Every arc at a saturated minimum strict order belongs to a $(q+1)$-cycle. As proved in [Turn 3, Theorem I](dag_turn3.md), no out-row is contained in another at such an order. Pick $k\in O_y\setminus O_x$. Then $x,k$ are a gap by triangle exclusion. Saturation gives a return $k\leadsto x$ of length at most $q-1$, necessarily exactly $q-1$. This proves the assertion. At three every arc therefore has a nonzero digit. For $q>3$ a positive count may be zero modulo $q$.

In particular, with $[b]_{\pm q}=\min_{j\in\mathbb Z}|b-jq|$, the total variation distance of this coupling from independence is at least
$$
 \frac{d_K q^q}{2Q^2}\sum_{kl}[(J_a)_{kl}]_{\pm q}.
$$
At three even the sum restricted to interior cells counts every square through the arc. This couples support, both positive equalizers and real nonnegative inverse entries in one inequality.

### A finite obstruction and its exact limit

Put $M_0=q^{q+1}$ and use least nonnegative residues
$$
 c_{kl}^0=[Q^{-1}(\alpha_k\beta_l+d_K q^q(J_a)_{kl})]_{M_0}.
$$
Since $Q$ is a unit, a nonnegative integral table of the prescribed margins and residues exists exactly when
$$
 \sum_l c_{kl}^0\le\alpha_k,\qquad\sum_k c_{kl}^0\le\beta_l .    \tag{21}
$$
Necessity is cellwise. For sufficiency the residual margins are multiples of $M_0$ by the zero margins of $J_a$ and the total $Q$ of each marginal. Divide by $M_0$ and fill an ordinary integer transportation table greedily, then multiply back and add the residues. Full compatibility still requires the **same** $Z_K$ for all arcs.

**BARRIER.** The forbidden $C_q$ has $Q=|1-(-q)^q|$, $d_K=Q/(q+1)$,
$$
 B^{-1}=\frac{\sum_{j=0}^{q-1}(-q)^j A^j}{1-(-q)^q},\qquad
 H=B^{-1}+J/(q+1)>0.
$$
For odd $q$ the largest negative magnitude in the inverse is at most $q^{q-2}/(1+q^q)$, and for even $q$ at most $q^{q-2}/(q^q-1)$, both below $1/(q+1)$. Yet $(W_0)_{yx}=q^{q-1}$ on the reverse of each arc, violating (19). Thus inverse positivity alone misses a failure that this digit distinguishes. Conversely on a $q$-free graph (19) is automatic, and (21) has no proved universal contradiction with the margins. A large determinant can make first-digit capacity inexpensive. This is exactly where the arithmetic argument stops.


## 7. PROVED · A third step pays on the simultaneous counterexample

There is a short direct A1 certificate on the graphs in (3). In this section $q=3$, $C=R\operatorname{diag}(1/z)$ and $b=C\mathbf1-\mathbf1$. At any depth $k$ the scaled excess vector $z\odot T^k(1/z)-\mathbf1$ equals $C^k\mathbf1-\mathbf1$. In particular the three-step excess is $(I+C+C^2)b$. The corresponding all-$q$ formula uses $C=R\operatorname{diag}(h/z)$. A passing sign yields the explicit A1 vector
$$
 v=(I+T+T^2)(1/z)>0,\qquad (I-T)v=(I-T^3)(1/z)\ge0.
$$

Use two further established bounds from [Turn 3, §1](dag_turn3.md), $t_0>6^{3578}$ and every core $\mathcal F_i>-1$. The latter follows from the seed bound, nondecrease on old labels and positivity at birth on new ones there. For each additional four-cycle step, with input units $t_j,d_j$, the two remaining birth values are
$$
 \mathcal F'_2=x_2(-3d_j/20)+3x_3(21d_j/20),\qquad
 \mathcal F'_3=x_3(21d_j/20)+3(t_j+d_j)(3d_j-27d_j/20).
$$
Both are at least $3t_jd_j\ge3t_0d_0$. All old values increase, and the birth value of 1 is positive. Therefore everywhere $b^0\le B_*=1+2\cdot901^2$ by the expansion in §2 and $Z_i^0\ge t/2$. On the newest 2 and 3 the bound improves to $B_*-3t_0d_0$.

Every row of $C$ has sum at most two. Starting in the old block of the last step, the path to the newest 1 and then the newest 2 has $C$-weight greater than $1/16$, since each $R$ probability exceeds $1/2$ and $1/z>1/2$. From 1 the single edge to 2 suffices, and from 2 or 3 the zeroth term suffices. Hence
$$
 (I+C+C^2)b^0\le (7B_*-3t_0d_0/16)\mathbf1<0 .                \tag{22}
$$
This proves the third-step law strictly at **every** row of the finite counterexample. The high-only excursion of (3) cannot use the price correction at 2 because it ends upon arrival there. Equation (22) uses the residual at that arrival. This is one concrete reason the two path laws separate.

### OPEN · A tensor test on the minimal support

For general $q$, put $g=Fp$ and $U_A=h\operatorname{diag}(1/g)AX$ when $g>0$. A strong $q$-free graph with both equalizers positive and at least two vertices has $g_i>0$ at every vertex. Indeed if $i$ has no gap, its nonempty successor set cannot exit to $i$ or to any predecessor by orientation and triangle exclusion, violating strong connectivity. Since $N=q(\operatorname{diag}g-hAX)$, a positive supersolution of $U_A$ is one of $T$ and conversely. For a strong support this is equivalent by Perron theory to the corresponding spectral inequalities.

Here is a direct path formulation which retains multiplicities. On a saturated minimum strict support define, for each $k\in F_i$,
$$
 n_{ik}=\sum_{j=2}^{q-1}(A^j)_{ik},\qquad
 c_{ij}=\sum_{k\in F_i}\frac{p_k}{n_{ik}}
                     \sum_{b=1}^{q-2}(A^b)_{jk}\quad(j\in O_i).
$$
Saturation gives $n_{ik}>0$, every genuine path of length at most $q-1$ avoids $I_i$ and $i$, and $\sum_{j\in O_i}c_{ij}=g_i$ by first-step decomposition. Each $c_{ij}>0$ since some $k\in O_j\setminus O_i$ is a gap, as in §6. At three this is exactly equal splitting of each gap over its two-step intermediates. Thus $Q_{ij}^0=c_{ij}/g_i$ on arcs is stochastic. Write $\nu$ for any stationary probability of an arbitrary stochastic $V$ supported on arcs. The **exact** condition for A1 on this support is
$$
 \sum_{i\to j}\nu_i V_{ij}\log\frac{h p_j}{c_{ij}}
 \ \le\ \sum_i\nu_i\,{\rm KL}(V_i\Vert Q_i^0)
 \qquad\text{for all such }(\nu,V).                            \tag{23}
$$
To prove this let $v>0$ be a Perron vector of $U_A$ with eigenvalue $\lambda$. Normalize the rows to $V^\lambda_{ij}=(U_A)_{ij}v_j/(\lambda v_i)$. The left minus right side is $\log\lambda-\sum_i\nu_i{\rm KL}(V_i\Vert V^\lambda_i)$, since the terms in $\log v$ cancel by stationarity. Its maximum is $\log\lambda$ by using $V^\lambda$ and its stationary law. The identity is exact, including zero transition probabilities by continuity.

**BARRIER.** The splitting in (23) cancels algebraically if one expands both sides. The proof provides no entropy bound from girth. In particular testing just the reference chain $Q^0$ discards the maximizing tilt. Nor does the exclusion of predecessors alone settle the third-step test, since genuine three-step paths at three can reach predecessors. A proof of (23) on saturated prime minimal supports, or of the three-step test there, would suffice for CH. Neither is proved here.


## 8. PROVED · Exact finite checks and their scope

Run in this directory.

~~~bash
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn7_dagt_lab.py
~~~

The lab imports only the permitted fixture modules from the project. It writes no auxiliary result files. Append `--fractions` to print the full rational minima and spectral certificates, including the long numerators. The ordinary run prints the exact 28-vertex violation and compact rational enclosures for the other batches. All mathematical signs come from integers, fractions or symbolic polynomial arithmetic. No Lean formalization is claimed.

### Search design

Five objectives are optimized separately, maximizing the closed two-step excess, return excess, negative scalar energy, approximate spectral excess and sharp A3 excess. The graph annealer forces arbitrary ordered arcs, breaks short return paths and greedily resaturates, with a penalty for losing positive equalizers or skew primeness. It does not impose reversal symmetry. There are 10 orders and 1,600 proposals per objective and order at each cutoff. Every retained prime is rechecked for orientation, girth, both gap directions, both positive equalizers, $p\ne r$ and closure of each vertex pair under distinguishers. Counts use labelled masks, without isomorphism reduction.

The substitution search has 4,000 proposals per cutoff, retaining the best scores by objective and size range, periodic samples and apparent violations. Cores include noninterval primes. Layers include intervals, heterogeneous leaf blocks, noninterval exteriors and iterated substitutions. The number scored after the size and numerical positivity screens was 3,820 at three and 3,897 at four. Only exact replays are counted in the table. The two further chains at each cutoff use seven depths each, one with $k=1$ throughout and the other alternating $k=2,1$. The 34 positive control entries are the 20 named $q$-free inputs from Turn 1, seven extra fixtures and seven further cases, including overlap. The signed cut fixture is checked separately and excluded from positive-price statistics.

| Family | Exact cases | Strict low | Different equalizer multisets | Closed two-step failures | Return, scalar, A1, sharp A3 failures |
|---|---:|---:|---:|---:|---:|
| Positive control entries | 34 | 15 | 7 | 0 | 0 |
| Saturated primes, three | 150 | 105 | 54 | 0 | 0 |
| Substitutions, three | 126 | 90 | 83 | 1 | 0 |
| Further wraps, three | 14 | 14 | 14 | 10 | 0 |
| Saturated primes, four | 119 | 8 | 43 | 0 | 0 |
| Substitutions, four | 116 | 91 | 44 | 0 | 0 |
| Further wraps, four | 14 | 14 | 0 | 0 | 0 |

The large analytic counterexample (3) is separate from these finite matrix batches. Its verification uses Turn 3's proved core bounds and exact polynomial and rational estimates on the added layers. In particular zero return failures in the search table does **not** indicate a surviving universal test.

### Exact margins

Take minima over each batch. Row margins are $1-\max_i z_i(T^2(1/z))_i$ and $1-\max_L M f_L$, omitting empty boundaries. The scalar margin is $p_L^TS\mathbf1$. The other margins are $1-\rho(T)$ and $1-h\sum p_i/z_i$. An integer $k$ in the next table denotes the certified interval $[k,k+1)/10^{18}$, with an explicit range of possible floors for the two wider spectral enclosures. A zero marked $=$ is exact. The A1 bounds use a positive integer vector $w$ and the exact minimum and maximum of $(Tw)_i/w_i$. For a batch take the minimum of the lower bounds and the minimum of the upper bounds on the margins. The auxiliary eigenvector computation only proposes $w$, with rounded integer power steps for near ties. For the two-sided test the lab similarly certifies the squared norm in (12). This method makes no assertion that the Perron root is rational.

| Family | Two steps | Return | Scalar | A1 floor or floor range | Sharp A3 |
|---|---:|---:|---:|---:|---:|
| Controls | $=0$ | $=0$ | $=0$ | $=0$ | $=0$ |
| Primes 3 | 8837967310772530 | 39995119678214135 | 2203100088832092 | 9591478382882959–9591478382886205 | 6593644535833613 |
| Substitutions 3 | −2205699486477 | $=0$ | $=0$ | $=0$ | $=0$ |
| Wraps 3 | −864883713698 | 21 | 15556901 | 15556885 | 10371270 |
| Primes 4 | 175815195528410887 | 790130285292993325 | 2638130993500592 | 102747268223159053–102747268223162158 | 53083237368058142 |
| Substitutions 4 | 329 | 102714 | 3409628 | 1704813 | 852407 |
| Wraps 4 | 125 | 703 | 1171411 | 585705 | 292852 |

The literal A3 minimum margins at four have floors $526541618684029071$, $500000000000426203$, $500000000000146426$ in the last three rows. The two-sided squared norm margin and third-step margin are nonnegative in every positive batch, with equality on the balanced tight controls. The code reports their bounds alongside the other five. The two-sided interior solve and (13) are independently checked on the named controls and the three explicit small two-step witnesses. The finite prime lift of order 28's example is verified by type counts using $e=3/10^{16}$. It still has two-step excess greater than $8/10^7$.

### Perturbations and negative controls

For the perturbation rows start with steps $1,\ldots,d$ modulo $qd+1$, and in row zero replace step 2 by $d+3$. These have $|c|_\infty=1$, a positive left equalizer and prime support at every tested size. They contain a short cycle. The $q-1$ return steps may total $(q-1)d-2$ by reducing one step $d$ to $d-2$. Thus they check the algebra without supplying a $q$-free nonzero imbalance. The table gives the maximum linear coefficients of the scaled two-step and return excesses, the first two scalar coefficients, and the sharp A3 quadratic excess.

| $q,n$ | Two steps | Return | Scalar first | Scalar second | A3 second |
|---|---:|---:|---:|---:|---:|
| 3,16 | $135/2048$ | $9/256$ | $-3/1280$ | $-3/1600$ | $9/2048$ |
| 3,31 | $540/29791$ | $9/961$ | $-3/9610$ | $-27/96100$ | $18/29791$ |
| 3,61 | $1080/226981$ | $9/3721$ | $-3/74420$ | $-57/1488400$ | $18/226981$ |
| 4,21 | $104/3087$ | $8/441$ | $-4/2205$ | $-8/11025$ | $8/9261$ |
| 4,41 | $632/68921$ | $8/1681$ | $-2/8405$ | $-9/84050$ | $8/68921$ |
| 4,81 | $424/177147$ | $8/6561$ | $-1/32805$ | $-19/1312200$ | $8/531441$ |

The lab checks both spectral coefficients by solving for the stationary law and both successive eigenvector corrections, and verifies the nonnegative quadratic path coefficients. All are zero on the tight balanced fixtures. At $q=3,n=31$ the floors of $10^{18}(\alpha,\beta)$ are $(577921990835706,577253037095873)$, and at $q=4,n=81$ they are $(29262938738599,14628628583514)$. Two rounds of marked amplification on deliberately forbidden supports give 6 of 18 and 8 of 44 marked **types** respectively, all with both means positive.

The five original short-cycle controls and $C_4,C_5$ at their own cutoffs fail the five sharp signs. Their sharp A3 margins, in lab order, are $-2,-1,-4/25,-4/55,-1/7,-1/3,-2/13$. The positive-inverse forbidden cycles violate the reverse-arc digit as predicted. The lab checks the adjugate formulas even at singularity, the zero-margin arrays, the filtered path congruences, the two-sided rectangles, the two-sided form and its substitution law. These checks certify finite inputs and algebraic identities. They do not estimate the probability that a conjecture holds.

## 9. OPEN · What remains for closure

At a putative minimum strict support we have **both** positivity of the integral transport (17)–(21) and the strict wrong spectral sign $\rho(T)>1$ from (7). An upper bound on that same radius from the short paths would contradict it. The sharp scalar Green test, sharp A3, the two-sided test (13) and the cubic test (22) as universal assertions on those minimal supports all remain open here. At three the two-step and reciprocal Green laws cannot be used universally, including on prime graphs alone or saturated graphs alone. Their restriction to supports simultaneously prime and saturated is undecided. The tight reduction still needs a proof that its compulsory imbalance cannot occur. No computed example violates CH.

