# Turn 37 · Track A · Moving both game inputs

**PROVED.** The single-probability lift has an exact dual with one scalar threshold and a nonnegative test vector. A second linear alternative varies both game inputs. The construction uses finite legal cells even when a reverse margin is negative.

**BARRIER.** For every cutoff the two-label obstruction persists in an algebraic family with both hyperplane families positive definite, strictly positive inverse signs and the clipped threshold inequality on every proper support in both directions. The missing graph conditions matter.

**PROVED.** Stationarity covers the entire path family that defeats every fixed shipment, with arbitrarily many parallel paths of unrelated lengths. At a global covering failure, sets of exits of a slack label obey a strict expansion test in the graph with that label removed.

**KILLED.** Restoring the blocked face can preserve both a strict column and a three-pair crossing. A different label can block the round.

**OPEN.** This is partial progress on whole-plane closure. No proof of unrestricted CH, universal game exclusion or universal covering validity is claimed. The offline lab checks finite examples and identities. There are no Lean claims.

## 1. Conventions and targets

Take an integer $q\ge3$ and a finite nonempty loopless oriented graph of directed girth greater than $q$. Call such graphs legal. Adjacency $A$ has tail rows. Use $O_i,I_i,F_i$ for successors, predecessors and nonadjacent distinct labels, $x(U)=\sum_{j\in U}x_j$, $\mathbf1$ for the ones vector and $J=\mathbf1\mathbf1^T$. Set
\[
 k=q-1,\quad h=q-2,\quad m_g=qh=k^2-1,\quad
 B=I+qA,\quad K=B-J,\quad F=J-I-A-A^T,\quad L=I+(q/h)F.
\]
Then $hL=qJ-B-B^T$. Write
\[
 V_A(x;b)=\|(b\mathbf1-qAx)_+\|^2+(q/h)x^TFx,\qquad Q(z)=z^TLz .
\]
The threshold assertion $V_A(x;b)\ge b^2$ for $x,b\ge0$ implies $Q(z)\ge1$ for covers $z\ge0,Bz\ge\mathbf1$, by bounding the residual at one by $z$. Also $hQ(z)\le qZ^2-2Z$ for $Z=\sum z$, so a cover with $Z<1$ violates the covering assertion. Minimum outdegree $r\ge n/q$ would supply one via the constant $1/(1+qr)$. This explains the unbounded-degree targets.

Use $t,p\ge0$ of masses $T,P$, $u=t+kp,v=p+kt$. The strict game is
\[
 M\binom t p>0,\qquad M=\begin{pmatrix} I+A-J&kA\\ kA^T&I+A^T-J\end{pmatrix}.
\]
Its two scores are $Au+t-T\mathbf1$ and $A^Tv+p-P\mathbf1$. Both totals are positive in a strict game since with either zero the other score cannot be strict. The input cone is equivalently $ku\ge v,kv\ge u$, with $m_g t=kv-u,m_g p=ku-v$. A complete substitution replaces labels by internal legal graphs and arcs by complete forward joins. Any short cycle using joins projects after contractions to a short closed walk in the quotient. Hence all such substitutions are legal.

## 2. PROVED · Exact dual of the single-probability test

Start with complementary covering data
\[
 z>0,\qquad s=Bz-\mathbf1\ge0,\qquad Lz=B^T\mu,\qquad
 \mu\ge0,\quad s^T\mu=0,\quad m=\sum\mu=Q(z)<1 .
\]
Write $S=\{i:s_i>0\}$, $W=\bar S$, $\delta=1-m$. Then $m>0$ and $W$ is nonempty. Put $G=B^T\pi-Lz$. Turn 36 (21b) asks for
\[
 \pi\text{ a probability on }W,\quad qz-\pi>0,\quad G\ge0,\quad
               kz_i-s_i+hG_i>0\quad(i\in S).                    \tag{1}
\]
Indeed $G_i=q(\pi-\mu)(I_i)$ there. One may require $G>0$ by mixing a sufficiently small amount of $\mu/m$, whose gain is $(\delta/m)Lz>0$. No price cap on $\mu$ is assumed.

**Theorem 1.** Failure of (1) is equivalent to nonnegative $a,b,c$, not all zero, with $b$ supported on $W$, $c$ on $S$, and, writing $r=a+hc$,
\[
 \max_{j\in W}\big[(Br)_j-b_j\big]-(Lz)^Tr+qz^Tb+(kz-s)^Tc\le0. \tag{2}
\]
It is also equivalent to the following threshold test. There are $r\ge0$, $\beta\in\mathbb R$, $(r,\beta)\ne(0,0)$, such that
\[
 \boxed{\ \delta\beta+\sum_{j\in W}
 \left[\mu_j(\beta-(Br)_j)_++(qz_j-\mu_j)((Br)_j-\beta)_+\right]
 \le \frac1h\sum_{i\in S}r_i(s_i-kz_i)_+.\ }                     \tag{3}
\]

**Proof.** Separate the compact convex hull of the output vectors of (1) on the unit probabilities from the open positive orthant. Its separating normal has nonnegative entries, and maximization over those probabilities gives (2). The caps on $S$ are automatic. For fixed $r$, the best $c_i$ is $r_i/h$ where $s_i>kz_i$, zero elsewhere. For a proposed upper bound $\beta$ on the maximum use the least possible $b_j=((Br)_j-\beta)_+$. Expanding with $(Lz)^Tr=\mu^TBr$ gives (3). In passing from (2) use the actual maximum for $\beta$. If $r=0$ a certificate must have $\beta<0$ because $z>0$. Conversely any solution of (3) with $r=0$ also has $\beta<0$, hence supplies nonzero cap weights. This handles the strict endpoints.

**One slack and simultaneous slacks.** At $S=\{i\}$ either a certificate has $r_i=0$ and already obstructs the gain and cap tests alone, or normalize $r_i=h$ and compare the left side of (3) with $(s_i-kz_i)_+$. This is an exact test over the remaining coordinates and one scalar. More generally $r=z,\beta=1$ yields the necessary budget
\[
              \sum_{i\in S}z_i(s_i-kz_i)_+<h\delta.              \tag{4}
\]
It is also immediate from $z^TG=\delta$ and $G>0$. A negative threshold is never needed if $qz(W)>1$, since for fixed $r$ the expression on the left has slope $1-qz(W)$ below the least $(Br)_j$. If $qz(W)\le1$, the cap test already fails.

Let $U=B^{-1}$, which exists since $\det B\equiv1\bmod q$. For $d_i=(s_i-kz_i)_+/h$ on $S$ and zero elsewhere, (1) is exactly
\[
 G>d,\qquad z^TG=\delta,\qquad (U^TG)_S=0,\qquad
                 0\le\mu+U^TG<qz.                              \tag{5}
\]
The mass identity in the reverse direction uses $Bz=\mathbf1+s$. At one slack, with $D=\delta-z_i d_i>0$, a necessary condition is that
$-U_{ii}d_i/D$ be a strictly positive weighted average of **all** the numbers $U_{ji}/z_j$. Indeed use weights $z_j(G_j-d_j)/D$. In particular the column must change sign when $d_i=0$. This exploits the missing price exactly.

## 3. PROVED · A joint linear lift and its obstruction

**Theorem 2.** Fix any set $S$ of labels, which can be the slack support above. Take $x\ge0$ and a probability $y\le qx$. Write
\[
 \sigma=Bx-\mathbf1,\qquad w=B^Ty-Lx,\qquad
 f=q\sigma,\quad R=(q/k)(h w-\sigma),\qquad D=q(x-y).
\]
A sufficient linear test for a strict game on a finite legal substitution is
\[
 \begin{array}{ll}
 \sigma>0 &\text{everywhere},\\
 R_j>0 &j\notin S,\\
 R_i+D_i>0,\qquad qh w_i>k y_i &i\in S .
 \end{array}                                                     \tag{6}
\]
For a single slack these are two scalar inequalities at that label in place of its reverse sign. There are no stationarity or total mass hypotheses on the new $x$. For fixed support this is one LP.

**Normalization.** At $T=1$ the exact variables of the input cone are
\[
 t=y,\quad p=(qx-y)/k,\quad u=qx,\quad v=(q/k)(x+h y).
\]
This parametrizes the entire cone up to scaling where $T>0$. In particular both $u$ and $v$ move. Starting from $u_0=a z,v_0=z+h\mu$, the changes after choosing a common scale $\lambda>0$ are $\lambda qx-u_0$ and $\lambda(q/k)(x+h y)-v_0$. The two base margins $Bu-qT\mathbf1,B^Tv-qP\mathbf1$ are exactly $f,R$, and $D=k(p-t)$. The last test in (6) reads $f_i+kR_i>kt_i$.

**Realizing each cell.** In a cyclic interval on $N=1+qj$ labels use steps $1,\ldots,j$ forward modulo $N$ and distribute both inputs uniformly. No walk of at most $q$ positive steps can wrap. The two game scores multiplied by $q$ become $f_i-D_i/N,R_i+D_i/N$ because the internal open contribution in the first is $(1-1/N)u_i$ and similarly in reverse. Thus take large finite intervals wherever $R_i>0$.

Suppress the index on a remaining cell. Put $g=-R\ge0$. Then $D>g$ and $f>k(g+t)$. If $g/D<1/(q+1)$ choose a reciprocal $1/N$ strictly between $g/D$ and $f/D$. For $g>0$ the least allowed reciprocal strictly above the lower endpoint is at most $kg/D$, since consecutive size ratios starting at $1+q$ are at most $k$. For $g=0$ use a sufficiently small reciprocal.

Otherwise use a singleton sending to a large tight interval. Give the singleton only second-input mass $r$ and the interval all remaining input uniformly, where
\[
                  (v+g)/q<r<\min(p,f/k).                        \tag{7}
\]
The first upper bound follows from $qp-v=D>g$. For the second,
$q(g+t)-(v+g)=kg-(p-t)\ge0$ since $g\ge k(p-t)/(q+1)$ and $k^2\ge q+1$. At the singleton the scaled internal scores before subtracting the external requirements are $q(u-kr),qr$. On the interval they tend to $u-kr,v+kr$. Each forward contribution exceeds $u-f$ by (7) and nonnegativity. Both reverse contributions exceed $v+g$ since $v\ge p>r$. Strictness gives finite sizes. All cells can be chosen independently because the external joins see just the totals.

**Containment of (1).** Choose its strictly improved $G>0$. At $x=z,y=\pi$, the off-support reverse signs hold, and on $S$ the signs are exactly $hG_i-s_i+kz_i>0$ and $qhG_i>0$. The only weak signs left are $\sigma_j=0$ off $S$. Increase $x$ to $(1+\epsilon)z$ for sufficiently small $\epsilon>0$. All signs now hold. This proof drops even the old $Z\ge1$ hypothesis. It also works at $S=\varnothing$.

**The joint Farkas test.** Failure of (6) is equivalent to $a,b,c\ge0$, not all zero, $c$ supported on $S$, such that, with $b_S$ extended by zero,
\[
 \begin{split}
 C_x&=B^T(a-b)-hL(b+c)+k b_S\le0,\\
 C_y&=(\mathbf1^T(b-a))\mathbf1+hB(b+c)-k b_S-(k/q)c,\\
 C_x+qC_y&\le0. 
 \end{split}                                                     \tag{8}
\]
Indeed homogenize the constant in $\sigma$ by $\sum y$. Weight the three strict blocks $\sigma$, $h w-\sigma+k(x-y)_S$, $h w-(k/q)y$ on $S$ respectively by $a,b,c$, where the middle block runs over all labels. Substitute $qx=y+r$, $y,r\ge0$ and separate from the open orthant. A strict solution has $y\ne0$ because $Lx\ge0$ and $\sigma>0$. This proves both directions. In particular, an obstruction to (6) implies an obstruction to (1) under the complementary hypotheses. It need not obstruct every possible substitution.

**KILLED · Equality of the two tests using stationarity alone.** Here is an oriented control **violating the girth requirement** at three. Use an independent triple $X_i$ and a directed triangle $Y_i$, with $X_i\to Y_i$ and $Y_j\to X_i$ whenever $j\ne i$. Give per-vertex values on the two groups
\[
 z=(1,21)/64,\quad\mu=(7,0)/64,\quad Bz=(64,90)/64,\quad
 Lz=B^T\mu=(7,21)/64.
\]
Then $Z=66/64$, $m=21/64$ and (1) fails by the cap $3z(W)=9/64$. But $x=(1,20)/60$, $y=(1,19)/60$ per vertex give $\sigma=(1,26)/60$, $R=(107,33)/40$ and pass (6). Thus the improvement is strict on complementary algebraic inputs, including oriented incidence data. **OPEN** whether it is strict on a legal deficient cover, whose existence itself is unknown.

**A singleton separation in the rational relaxation.** At $q=3$ use
\[
 B=\begin{pmatrix}1&75/76\\27/19&13203/11552\end{pmatrix},\quad
 L=3J-B-B^T,\quad z=(25,76)^T/100,\quad\mu=(7,0)^T/10 .
\]
These matrices are not graph incidence data. Directly $Lz=B^T\mu$, $Bz$ has first label tight and second slack, $Z>1$, $Q(z)=7/10$, and the all-tight cost is $3253843/2994003>1$ with positive one-slack curvature. Again the cap fails. Yet $x=(8,13)^T/20$, $y=(13,12)^T/25$ pass (6), with $R=(1071/1900,171177/2310400)^T$. The missing incidence assumptions therefore matter even in the singleton packing regime.

**Legal controls.** Use row masks as in §8.1. With the singleton label indicated, take

* $q=3,\ i=2$ on $(14,60,120,112,448,448,896,513,513,3)$,
* $q=4,\ i=7$ on $(28,28,56,112,480,960,1920,3840,3584,7168,30720,61440,57347,32775,32775,15)$.

Set $T_B=U^TLU$, $s_i=-(T_B\mathbf1)_i/(T_B)_{ii}$ with other slacks zero, $z=U(\mathbf1+s)$ and $\mu=T_B(\mathbf1+s)$. These have positive inputs and nonnegative complementary prices. Their masses are respectively $10754895/9922891$ and $70827279282309603/69610586629518449$, both **above** one. Thus even the weak gain is impossible by $z^TG=1-m<0$. This argument does not use the strictification step from §2. The lab independently reconstructs and prints nonnegative integer certificates (8) for both. These are checks of signs and duality outside the deficient regime, not evidence of a legal covering failure.

## 4. BARRIER · The inverse comparison can survive every proper threshold test

For a putative least weighted CH failure $Kx>0,x\ge0$, deletion forces every strict input positive. A signed kernel direction or a negative entry of an inverse column would permit movement to a first zero while retaining strictness. Thus $H=K^{-1}\ge0$. Write
\[
 e=(1+\mathbf1^TH\mathbf1)^{-1},\quad p=eH\mathbf1,\quad
 \lambda=eH^T\mathbf1,\quad P=1-e,\quad \alpha=k/h,\quad
 M_H=I-J/(n-1)-\alpha(H+H^T).
\]
Here $p$ is the forward equalizer, unrelated to the game input. Then $Bp=B^T\lambda=\mathbf1$. The equal-order branch assumes all smaller threshold assertions. We test which of its algebraic consequences can exclude the following obstruction.

For $u=t+kp',v=p'+kt$, $t,p'\ge0$, the strict inequality $\min Ku+\min K^Tv>0$ is equivalent to all pairwise sums being positive. Its exact alternative is a pair of probabilities $x,z$ with
\[
               K^Tx+kKz\le0,\qquad kK^Tx+Kz\le0 .                \tag{9}
\]
Indeed separate the pairwise sums and take the two marginals of the resulting probability on pairs. Conversely take the product of the marginals. Under (9) on every inner graph, substitution into any quotient with a positive probability $w$ satisfying $Bw=B^Tw=\mathbf1$ cannot have comparable strict CH inputs. Apply the local minima to the restrictions and average the remaining quotient scores on their totals against $w$. Both quotient terms vanish. The statement concerns comparison at the cell level. Passing the opposite alternative would still require matching the outer totals to obtain a specific lift.

**PROVED · Restrictions from incidence.** Put $a=-(K^Tx+kKz)$ and $b=-(kK^Tx+Kz)$. Necessarily
\[
 x=H^T(a-kb)/m_g,\quad z=H(b-ka)/m_g,\quad
 p^T(a-kb)=\lambda^T(b-ka)=m_g e .
\]
In particular the maximum divided by the minimum of $p_i/\lambda_i$ must exceed $k^2$, by comparing the two positive weighted ratios. Also $p^TKz,\lambda^TK^Tx\le-ke$. On graph data both $K^Tx,Kz$ lie in $[-1,1/k]$ by (9). Pairing the first with $p-\lambda$ now gives
\[
                 \tfrac12\|p-\lambda\|_1\ge k e.                \tag{10}
\]
Indeed its pairing is at least $(k+1)e$ and the range is at most $1+1/k$. At equality its entries must take opposite endpoints on the two strict sign sets of $p-\lambda$, and the same is true with the signs exchanged for $Kz$. If $p,\lambda>0$, equality in $p^TKz\le-ke$ forces the whole second inequality of (9) to be equality. But then $p^T(a-kb)>0$ and $\lambda^T(b-ka)>0$ cannot both hold. Thus (10) is strict.

**Theorem 3.** For every $q\ge3,n\ge4q$ there are real matrices with $H>0$ satisfying (9), the two-label comparison, the required inertia, positive definiteness on all $2n$ inverse hyperplanes, entrywise positivity of $-L_0^{-1}$ and its reversed counterpart, and full clipped threshold validity on every proper principal deletion in both orientations. The algebraic models have $K_{ii}<0$.

Put $u=\mathbf1/n$, $w=e_0-e_1$, $\Pi=I-J/n$, $P_w=ww^T/2$ and
\[
 \theta=1/(4q),\quad \eta=k/q,\quad \Delta=\eta w/n,\quad
 a=u+\Delta,\quad b=u-\Delta,\quad t=16q^4n^2,
\]
\[
 G=\Pi-(1-\theta)P_w,\quad W=\Pi+(\theta^{-1}-1)P_w,\quad
 d=t^{-1}+\Delta^TG\Delta,\qquad
 H=t ab^T-W,\quad K=dJ+(G\Delta)\mathbf1^T-\mathbf1(G\Delta)^T-G .
\]
The centered matrices satisfy $GW=WG=\Pi$, $G\Delta=\theta\Delta$. Direct multiplication gives $KH=I$, $H\mathbf1=ta$, $H^T\mathbf1=tb$. Each rank-one entry in $H$ is at least $16q^2$, whereas $|W_{ij}|\le4q$. Also
\[
                 H_{0*}> kH_{1*},\qquad H_{*1}> kH_{*0}.          \tag{11}
\]
Indeed $a_0-ka_1=b_1-kb_0=1/n$, giving rank-one differences at least $16q^3$ against errors at most $4q^2$. Thus $H^T(e_0-ke_1)$ and $H(e_1-ke_0)$ are positive with the same total $t/n$. Normalizing gives (9) with the two outputs supported negatively at $0,1$, respectively. This is exactly the two-label test with ratio one.

**Hyperplanes and inverse signs.** Write $x=S u+r$ with $r$ centered. Then
\[
 Kx=G(S\Delta-r)+(dS-\Delta^TGr)\mathbf1,\qquad x^TKx=dS^2-r^TGr.
\]
If a nonzero $x$ has a zero or mixed signs, some $|r_i|\ge |S|/n$. Cauchy on the centered space gives $S^2\le n^2 L_* r^TGr$, $L_*=\max W_{ii}\le 2q+1/2$. Moreover
\[
 dn^2L_*\le\eta^2(1+1/(4q))+(2q+1/2)/(16q^4)\le1-3/(4q)
\]
using $\eta^2\le1-1/q$. Consequently for $L_0=K^TM_HK$,
\[
 x^TL_0x=\|G(S\Delta-r)\|^2-\frac n{n-1}(dS-\Delta^TGr)^2-2\alpha x^TKx
 \ \ge\ [2\alpha\,3/(4q)-4nd/(n-1)]r^TGr>0 .                    \tag{12}
\]
Here $(\Delta^TGr)^2\le d r^TGr$ and $d\le1/(qn^2)$. The transpose replaces $\Delta$ by $-\Delta$. Thus $M_H$ is positive definite on the hyperplanes normal to rows and columns of $H$. At $\mathbf1$ it is negative, proving inertia $n-1$ positive, one negative and no zeros. Both $-L_0^{-1}$ and $-(KM_HK^T)^{-1}$ are strictly positive entrywise. Indeed their diagonals are positive by principal cofactors, and each column has strictly negative quadratic value in the respective original form, so (12) forces a single strict sign.

**Clipping on all deletions.** Define $B=K+J,A=(B-I)/q,F=J-I-A-A^T$ algebraically. Here $B>0$, $F\ge0$. These signs follow from $K_{ii}=d-G_{ii}\in(-1,0)$, $G_{ij}\in[-1/n,1/2]$ off diagonal and $|(G\Delta)_i|\le1/(4qn)$. For a probability $x$ with a zero let $\rho=\|x\|^2$ and $d_x=x^TKx<0$ by the bound before (12). On any principal support containing its nonzero coordinates, use $y=(b_0\mathbf1-qAx)_+$ there. Then
\[
 b_0\le x^Ty+1-\rho+d_x\le\sqrt{\|y\|^2+1-\rho},\qquad
 (q/h)x^TFx=1-\rho-2d_x/h .
\]
The second inequality uses Cauchy on $(x,\sqrt{1-\rho})$. This proves the entire threshold assertion on each nonempty proper deletion by scaling, also for the transpose. The full input $p=eH\mathbf1$ at threshold one has excess $-e(1+qP/h)<0$ since $Bp=\mathbf1$.

In particular for any sparse $c\ge0$ with at least one zero, put $v=Hc$, $\nu=\min_i v_i/p_i$, $z=v-\nu p$, $\sigma=\sum v$. Then $Bz=(\sigma-\nu)\mathbf1+c$ and $\sigma-\nu\ge0$ since $B>0$. The preceding deletion argument at that threshold gives, by expansion,
\[
 2\nu(p+k\lambda)^Tc-e(qP+h)\nu^2
 \ \ge\ 2c^THc+h(\|z\|^2-\|(z-c)_+\|^2).
\]
This includes both clipped unit bounds by taking $c=e_i$, dropping the final nonnegative loss and taking the lower quadratic root, also after transposition.

**The finite diagonal still matters.** Set $\ell=\theta/(\theta+2\alpha)$ and use comparable probabilities $U=u+\ell\Delta,V=u-\ell\Delta$ since $\ell\eta<h/q$. Their original scaled game scores are
\[
 KU+\alpha(V-U)=K^TV+\alpha(U-V)=(d-\ell\Delta^TG\Delta)\mathbf1>0 .
\]
Thus this model even separates the comparison obstruction from the direct game. Its diagonal $A_{ii}<0$ is a real defect. With zero diagonal, $x^TKx\le0$ on all proper supports would force every pairwise symmetric sum nonpositive by testing pairs, impossible for a strict CH input at $n>2$. **OPEN** whether graph incidence together with the Branch 1 hypotheses excludes (9).

## 5. PROVED · An all-cutoff stationarity certificate and the path obstruction

For a first induced failure of $V$ take threshold one by scaling and minimize the value. Capping inputs at $1/q$ preserves all zero residuals in affected rows and cannot increase the gap charge, so a minimum exists. Deletion of any zero input would preserve failure, hence the minimizer is interior in the original orthant. With $y=(\mathbf1-qAx)_+$ differentiation and pairing with $x$ give
\[
 qAx+y\ge\mathbf1,\qquad Fx=h A^Ty,\qquad \sum y=V_A(x;1)<1 .   \tag{13}
\]
The support graph is strongly connected by restriction to a terminal component. A singleton cannot fail. For the direct game take $x=u/(qT)$, $y=t/T$. Then
\[
 qAx+y>\mathbf1,\qquad Fx<h A^Ty,\qquad \sum y=1 .
\]
Indeed with game scores $s,s'$ one has $Fu+s+ks'=qh A^Tt$ by expansion.

**Theorem 4.** A certificate on the current graph is any pair of nonnegative columns $a,b$ with
\[
     \mathbf1^Ta=q,\qquad F b\ge h A^Ta,\qquad a/q+Ab\le\mathbf1. \tag{14}
\]
It excludes (13) and also the direct game. In fact
\[
 1\le a^Ty/q+x^TA^Ta\le a^Ty/q+b^TFx/h\le(a/q+Ab)^Ty\le\sum y ,
\]
with strict first inequality in the game. For $V$ it suffices to certify every nonsingleton strongly connected induced subgraph, allowing different certificates on different supports. This argument uses stationarity in place of a prescribed shipment.

Two useful choices follow.

* Choose $q$ rows $R$ with pairwise disjoint outgoing sets of union $T$. Choose $h$ labels $D$ all gaps to all of $T$, whose predecessor sets are pairwise disjoint and miss $R$. Use $a=\mathbf1_R,b=\mathbf1_D$.
* Choose an induced directed cycle of length $l\ge q+1$ such that every outside label sends to at most one member and receives from at most one. Use $a=(q/l)\mathbf1_C,b=(1-1/l)\mathbf1_C$. The smallest possible number of gaps to the cycle is $l-3$, and $(l-1)(l-3)\ge qh$.

**Theorem 5.** Take hubs $a,b,i$, the arc $b\to a$, any positive number of internally disjoint paths from $a$ to $b$, and any positive number from $b$ to $i$. All path lengths are independently at least $q$, all interiors mutually disjoint and outside the hubs. Add $i\to a$ and all arcs from $i$ to interiors of the first collection. Send every interior of the second collection to $a$. There are no other arcs. Then $V_A(x;b_0)\ge b_0^2$ for every input and threshold. There is no direct strict game. In particular this includes one path each of length $q$, exactly the Turn 36 fixed-shipment obstruction, at every $q\ge5$.

Every cycle passes through $b$ and either traverses an entire first path after reaching $a$ or reaches $i$ by a full second path before returning. Thus the graph is legal. Every outgoing neighborhood is acyclic, including the union of paths at $i$ and the inward star at $b$. Consider any nonsingleton strongly connected induced support. It contains $b$.

* With $a,i$ present, a complete path of each kind survives. Take the first $q$ tails on that first path, including $a$. Their outgoing sets are disjoint, even with other surviving first vertices. Their union lies in first interiors and possibly $b$. The positions $2,\ldots,q-1$ from $b$ along the chosen second path have only their distinct preceding positions as predecessors and are gaps to the union. This gives the first certificate.
* Without $i$, use a full surviving first path and the arc $b\to a$. Every outside interior has at most one contact each way with that cycle. In particular a second-path interior can send to $a$ and receive from $b$.
* Without $a$, a full second path survives together with a last first-path interior $v$ giving $i\to v\to b$. Use this cycle. Other first-path interiors can receive from $i$ and send to at most one of $v,b$ because they have just one outgoing arc. Other second-path interiors also have at most one contact each way. Both $a,i$ cannot be absent.

This proves the result by (14), including a direct certificate on the original graph. The threshold class is closed under arbitrary arc deletions by monotonicity and arbitrary finite complete substitutions of certified graphs. For the latter let $X_j$ be the cell masses. Apply the internal inequalities at $(b_0-q(A_{\rm out}X)_j)_+$ and sum, retaining exactly the outer gap term. This gives the outer threshold inequality. One can also attach arbitrary acyclic arrangements of such components, by restriction to a terminal component.

**An input-dependent shipment consequence.** On a strongly connected graph just certified, at a probability $x$ put $c=Ax$, $C=x^TFx/(qh)$. There is a marginal probability $p$ such that
\[
             (p^Tc)^2+C\|p\|^2\le C.                            \tag{15}
\]
Ship each source according to that marginal. This allows the directed diameter as radius. To compute it minimize the left side on the simplex, depending only on $x$. If $C=0$, the support induces a transitive tournament and its sink has zero outgoing cost. Otherwise if the minimum exceeded $C$, $a=p^Tc$ would be positive. First variation at the minimum gives $\min_j(c_j+Cp_j/a)=(a^2+C\|p\|^2)/a$. But $V$ at threshold $q\min_j(c_j+v_j)$ implies $\min_j(c_j+v_j)^2\le C+\|v\|^2$ for every nonnegative price $v$. Taking $v=Cp/a$ contradicts the strict excess. Conversely (15) pays every price by Cauchy. **OPEN** whether radius $h$ suffices here. The threshold proof itself requires no distance relaxation and establishes the requested $V$ alternative.

## 6. PROVED · Short cycles with cyclic predecessor sets

Here $q=3$ and $O_i=C$ is an induced directed cycle of length $l=4$ or $5$. Write $I_*=I_i$ and $D=F_i$. No arc goes from $C$ to $I_*$ by triangle exclusion. The following two tests impose no source condition on $I_*$. Their other incidence conditions differ.

### 6.1 A direct game dual with arbitrary contacts from the predecessors to the cycle

Suppose the graph is $K_4$-free in the underlying sense. If $I_*=\varnothing$ the reverse score at $i$ precludes the game. Otherwise there exists a probability $\beta$ on $I_*$ satisfying $\beta(O_j)\le1/4$ for every $j\in I_*$. Indeed, for every probability $w$ there, $\min_j(A[I_*]^Tw)_j\le w^TA[I_*]w\le1/4$. To prove the last inequality, move the mass of two nonadjacent occupied labels to the one with larger incident neighbor mass. The edge sum cannot decrease. Iterate until the support is a clique, of size at most two since adjoining $i$ would give a four-clique. The bound now follows, and finite minimax gives $\beta$.

Let $a>0$, $e=(2-2/l)/3$, $d=(1-4/l)/3+a/2$. For each $f\in D$ put $b_f=|C\cap I_f|$. A sufficient test for **no strict game** is
\[
 \beta(O_f)\le \min\left\{\frac{1+d-b_f/l}{2a},
                       1+\frac{e-2b_f/l}{a}\right\}
                         \qquad(f\in D).                         \tag{16}
\]
No bound on arcs from $f$ to $C$ is needed. The test works with any chosen $\beta$ satisfying the predecessor bound. Use dual weights $x=\mathbf1_C/l+d e_i$, $z=e e_i+a\beta$. The dual rows require $x+A^Tx+2Az\le(1+d)\mathbf1$ and $z+Az+2A^Tx\le(e+a)\mathbf1$. At $i$ the left sides are $d,e$. On $C$ they are $2/l+d,2/l+2d$. On $I_*$ they are at most $2e+a/2$ and $e+a$ by disjointness of the diagonal and exits. On $D$ the two tests are exactly (16). Pair with the nonnegative game input for the contradiction.

For a square take $a=1$. In order of zero, one and two cycle parents the allowed masses are $3/4,5/8,1/2$. For a pentagon take $a=4/5$ to get $11/12,19/24,2/3$. To allow three parents take $a=6/5$, giving $25/36,11/18,19/36,4/9$. In particular a cyclic predecessor set need not be isolated from the gap vertices.

### 6.2 A separate quadratic proof for two groups of exits

Partition $C=C_1\sqcup C_2$, $D=D_1\sqcup D_2$. Suppose the following conditions hold.

* Each $|C_j|\le l-2$. Between $C$ and $D$ allow only arcs $C_j\to D_j$, with any subset present.
* There are no arcs between $D_1,D_2$. All exits from $D_j$ to $I_*$ land in $R_j\subseteq I_*$, with $R_1,R_2$ disjoint.
* $R_j$ is anticomplete to $C_j$ and to $D_{3-j}$ in both directions.

The predecessor graph can be arbitrary, with all remaining incidences subject only to legality. Assume threshold validity on each nonempty $D_j$ as an induced graph. This holds automatically in a first induced failure. Then **$V_A(x;1)\ge1$**. This allows two parents on a square and three on a pentagon, and requires no regularity of the $D_j$.

For $s\ge0$ put $H(s)=1-(1-s)_+^2$, $J(s)=(1-3s)_+^2$. For $s,t\ge0$,
\[
 J(t)+6st\ge H(s),\qquad J(s)+H(s)\ge1/2,\qquad
 H(s+t)+2st\ge H(s)+H(t).                                      \tag{17}
\]
Minimize the first expression in $t$, complete the square on $s\le1/3$ for the second and use monotonicity thereafter. For the last integrate the derivative of $H$, which is $2$-Lipschitz. Also $H$ is increasing and subadditive by concavity and $H(0)=0$. A disjoint gap between two sets pays six times the product of their masses.

When both groups of gaps are nonempty write $c_j=x(C_j),f_j=x(D_j),r_j=x(R_j)$, $m=c_1+c_2$, $f=\max f_j$. The internal threshold on $D_j$ at $(1-3r_j)_+$ pays $J(r_j)$ using its rows and internal gaps. With the gaps from $R_j$ to $C_j,D_{3-j}$ this pays $H(c_j+f_{3-j})$. The separate gaps $C_j,D_{3-j}$ now give at least $H(c_j)+H(f_{3-j})$ per group by (17). This totals at least $H(m)+H(f)$. The apex pays $J(m)$ and the cycle pays $J(f)$ by its internal threshold at $(1-3f)_+$, valid by (14) or by deleting to paths. The two half bounds finish. No pair or row has been charged twice.

With only $D_j$ nonempty use the actual parents $P\subset C_j$ of that set. If $P$ is empty the cycle alone suffices. The internal threshold on $D_j$ with gaps from $R_j$ to $P$ pays $H(x(P))$. There are at least two nonparents.

* If a run of two or more nonparents occurs, take the last two $r,a$ of that run followed by $b\in P$. Their rows pay $J(x_a)+J(x_b)$. The row of $b$ with gaps from $a$ to all exits of $b$ pays $H(x_a)$, since the successor of $b$ is nonadjacent to $a$ and $a$ misses $D_j$. Use $H(x(P))\ge H(x_b)$.
* Otherwise take two isolated nonparents. Their distinct successors $a,b$ lie in $P$ and are nonadjacent. The two rows pay $J(x_a)+J(x_b)$, and $H(x(P))+6x_ax_b\ge H(x_a)+H(x_b)$.

With neither group present the cycle suffices. The hypotheses persist under deletions retaining the cycle, provided the required internal assertions hold on the surviving groups. More generally this rules out any first induced failure having such an apex. It does not assume that an apex survives every deletion.

**BARRIER for the earlier measure test.** Use directed squares $C,D'$ with alternating colors $A,B$ in each, all of $D'\to i\to C$, and complete joins from each color of $D'$ to the same color of $C$. Add $C_A\to f_A\to D'_B$ and $C_B\to f_B\to D'_A$ with complete joins and no other arcs. This legal $K_4$-free graph has a cyclic predecessor square and passes both tests, with uniform $\beta$ on $D'$ in (16). The first line of Turn 36 (11) would require a probability $\nu$ anywhere and a probability $\alpha$ on $C$ with $\nu(F_j)\ge3\alpha(I_j)+3d$ on $C$, $d\ge0$. Every label misses at most two cycle members, so summing would give $2\ge3+12d$. Thus even optimizing that external probability cannot recover this case.

**OPEN.** The quadratic argument uses separation of the groups. The dual still bounds the outgoing predecessor mass. These results do not settle arbitrary external contacts even when each gap vertex has at most half the cycle as parents.

## 7. PROVED · A strict expansion law for the exits of a slack label

Assume a covering failure exists. Choose its least order and then the minimum $m<1$ of $Q$ over all legal graphs of that order and their covers. Sublevels are compact on the orthant since $Q\ge\|z\|^2$ there. By deletion $z>0$ and by restriction to a terminal component the graph is strong. It is saturated against any legal arc addition, since such an addition improves the cost and preserves coverage. Write $U=B^{-1}$ and $T_B=U^TLU$. First variations in $s=Bz-\mathbf1$ give the complementary data in §2 with $\mu=T_B(\mathbf1+s)$. No all-tight cost assumption is needed below.

**Residue rigidity.** Put $d_*=q/\gcd(q,h)>1$. Work with rational denominators coprime to $d_*$. Then $B,U,L,T_B$ reduce to the identity modulo $d_*$. Every principal block of $T_B$ is invertible with inverse reducing to the identity. Solve $\mu_S=0$ for $s_S$ to obtain
\[
 s_S\equiv-\mathbf1,\qquad \mu_W\equiv\mathbf1,\qquad
 z_S\equiv0,\qquad z_W\equiv\mathbf1\pmod {d_*}.                 \tag{18}
\]
In particular a fixed positive minimizing input determines the tight labels even after changing the graph. This matters in cost-neutral surgeries.

**Theorem 6.** Suppose the only slack is $s_i=t>0$, $X=z_i$. In $H=G-i$ write $N_h^+(D)$ for the union of closed forward balls of radius $h$ from $D$. For nonempty $P\subseteq O_i$ put
\[
 E(P)=V(H)\setminus\big(I_i\cup N_h^+(O_i\setminus P)\big).
\]
Then
\[
              qz(P)\le t\quad\Longrightarrow\quad z(E(P))<z(P).
                                                                    \tag{19}
\]
Equivalently, every proper $D\subset O_i$ with $z(D)\ge(1-X)/q$ has
\[
                  z(N_h^+(D)\setminus D)>z(F_i).                 \tag{20}
\]
In particular, the full successor set is the unique minimizer of its external reachable mass among subsets meeting this quota. Saturation gives $N_h^+(O_i)=O_i\cup F_i$ because a missed gap could be made a predecessor. Girth prevents reaching $I_i$ in this radius.

**Proof.** Remove every exit to $P$, then add all arcs from $E(P)$ to $i$, including reversals of removed exits where permitted. Any new short simple cycle would start at $i$, take a retained exit and reach a new predecessor within $h$ further steps in $H$. This is excluded by definition. The only potential lost coverage is at $i$, paid by the hypothesis. With the same input the cost change is
\[
                    (2q/h)X\,[z(P)-z(E(P))] .
\]
If zero, $E(P)$ is nonempty, and each such formerly tight label has positive slack on another minimizing graph. This contradicts (18). Taking complements yields (20). The same strict comparison applies at arbitrary slack support when $E(P)$ contains at least one originally tight label, and the weak comparison always holds.

**Consequences.** On $O_i$ draw an auxiliary arc between distinct labels when the second is reachable from the first in $H$ in at most $h$ steps. Every initial strongly connected component $P$ of this graph has
\[
                    qz(P)>t.                                    \tag{21}
\]
Indeed $E(P)\supseteq P$. The same holds for every nonempty predecessor-closed subset. If there are $a$ initial components then $(a-1)t<1-X$ by summation. At three the auxiliary graph is exactly $G[O_i]$. Thus every source there has $z_j>t/3$, and if all exit weights are at most $t/3$ then $O_i$ contains a directed cycle. At any cutoff, if $qz_j\le t$ for all exits, each initial component must contain a cycle, giving a closed walk in $H$ and hence a directed cycle there. For a singleton removal with $qz_j\le t$, $j$ must be reached from another exit, and the **total** weight of gaps reached exclusively through $j$ is strictly smaller than $z_j$.

**Along the entire protected line.** Put $e=Ue_i$, $C=e^TLe>0$ by local minimality and (18)'s principal-block argument. On $y=z+r e$ write $x=y_i$, so $Q(y)=m+Cr^2$, $By=\mathbf1+(t+r)e_i$. For every $y\ge0$ with $q y(P)\le t+r$ and $E(P)\ne\varnothing$ one has
\[
          Cr^2+(2q/h)x[y(P)-y(E(P))]>0.                          \tag{22}
\]
The same reorientation proves the weak sign. At equality any zero input permits deletion, so $y>0$. As a new minimizer $y$ is rational with denominators coprime to $d_*$. Then $r=(y_i-z_i)/U_{ii}$ has the same property and $y_j\equiv1$ for every $j\ne i$. This contradicts the new positive slacks on $E(P)$. Thus equality is excluded even after changing the input. The price of moving along the line is exactly quadratic.

### 7.1 PROVED · An antichain and shortest cycles through prescribed arcs

There is an additional global consequence of the duplicate comparison. It works with arbitrary slack support. For every **tight** $j$ and every $a\ne j$,
\[
               I_j\not\subseteq I_a .                            \tag{23}
\]
Thus the tight predecessor sets are a Sperner family. Equivalently $\bigcap_{v\in I_j} O_v=\{j\}$. In particular a unique predecessor of a tight label can have no other exit.

To prove this assume $I_j\subseteq I_a$, which precludes $a\to j$. Put $x=z_a,w=z_j$, $d=z(I_a\setminus(I_j\cup\{j\}))$. Delete $j$ and replace $a$ by an earlier and a later duplicate of masses $w,x$ with a forward arc and identical exterior incidences. This is legal by projection. Every old predecessor of $j$ receives the same target mass via the new pair, the later row retains its coverage and the earlier row has extra closed score $w+kx$. More generally this applies without tightness of $j$. The diagonal costs are unchanged. The cost difference is
\[
             \frac{2w}{h}\,[s_j-s_a-kx-w-qd].                   \tag{24}
\]
Indeed $z(F_a)-z(F_j)=k(w-x)/q+(s_j-s_a)/q+z(I_j)-z(I_a)$, and an old gap between the two labels must be removed exactly once, subtracting $x$ inside the gap difference when they are nonadjacent. This yields (24) in either incidence case. It is strictly negative when $j$ is tight.

For a **slack** $j$ the necessary condition under inclusion strengthens to
\[
        s_j\ \ge\ s_a+kx+w+qd+\frac{h(w-x)_+^2}{4w}.             \tag{25}
\]
Indeed if $w>x$, equalize the two duplicate masses, increasing the later one and preserving both rows. This saves $(w-x)^2/2$. Thus in the singleton case $t\le X$ already forces the entire predecessor family to be an antichain. The bound is expressed entirely in primal masses and works on both sides of the signed deletion alternative.

For **every arc $j\to a$ with tight tail** choose $v\in I_j\setminus I_a$ by (23). The arc $a\to v$ would close a triangle, so $v\in F_a$. Saturation against $v\to a$ gives an $a$-to-$v$ path of length at most $q-1$. Appending $v\to j\to a$ forces its length to be exactly $q-1$ by legality. Thus every such arc lies on a shortest allowed cycle of length $q+1$, through each of its private predecessors. For one slack all arcs except possibly exits of $i$ are covered, and (25) gives the price of every exception. In particular a source of $I_i$ must receive a last step from the distance-$q-1$ layer from $i$.

**Combining the two surgeries.** For $j\to i$ put $N=I_j\setminus I_i\subseteq F_i$ and let $P_j$ be all possible first steps of length-$q$ paths from $i$ to $j$. Then $P_j$ is nonempty. If $qz(P_j)\le t$, write $E=E(P_j)$, $w=z_j$ and $d=z((I_i\cup E)\setminus(I_j\cup\{j\}))$. Necessarily
\[
 qX[z(P_j)-z(E)]\ \ge\
 w[kX+w+t-qz(P_j)+qd]+\frac h4(w-X)_+^2 .                       \tag{26}
\]
Indeed every $v\in N$ is at distance $q-1$ and every shortest path to it starts in $P_j$, hence $N\subseteq E$. After the first surgery $j$ remains tight and all its predecessors are predecessors of $i$. Apply the duplicate construction with later mass $X$ there and compare the combined cost with $m$. The first cost increase is exactly the one in (19). This proves (26), in particular $z(P_j)>z(N)+(k/q)z_j$ whenever $qz(P_j)\le t$. This is a constraint on the whole collection of shortest return paths, independent of game exclusion.

### 7.2 PROVED · Strict reverse bounds on simultaneous predecessors

For every probability $\rho$ supported on $I_i$,
\[
 \sum_j\rho_j\left[\mu(O_j)+\mu_j/q\right]
       < m(1-qX)+\frac{t}{2q^2}Q(\rho).
\]
In particular if $J_0\subseteq I_i$ is an underlying clique, the common targets of $J_0$ have price mass strictly below
$m(1-qX)+t/(2q^2|J_0|)-\mu(J_0)/(q|J_0|)$ by uniform averaging. This charges shared successors simultaneously, including any exceptional exits in (25).

Indeed $v=z+h\mu$, $\gamma=q\sum z-1$ satisfy $B^Tv=\gamma\mathbf1-t e_i$, $Lv=q m\mathbf1-B\mu$, and $Q(v)=m(1+qh m)=m\gamma^2-2qmXt$ by $hL=qJ-B-B^T$. In particular $\gamma>0$. The reversed input $(v+t\rho/q)/\gamma$ covers. Its cost is strictly above $m$. Otherwise by (18) its total mass has denominator coprime to $d_*$. Multiplying that total by $q\gamma$ yields $q\sum v+t$, which reduces to $-1$ modulo $d_*$ whereas the left side reduces to zero. Expansion now gives the strict inequality. The argument also covers irrational $\rho$, since equality would make the reversed minimizer rational.

**OPEN.** These arguments do not establish a directed cycle inside $F_i$ or $O_i$ unconditionally, or rule out the two remaining signed deletion ranges. No inference that all exits of $i$ lie on shortest cycles is needed.

## 8. PROVED · One original round on a family with a common exit

At three use the linear relaxation
\[
 0\le t\le\mathbf1,\qquad y\ge0,\quad Y=\sum y\le1,\quad
 s=Bt-\mathbf1\ge0,\qquad Lt=B^Ty.                              \tag{27}
\]
A strict column has $Y<1$. The caps hold at a positive covering minimum below one since $Q(t)\ge\|t\|^2$. Each complementarity pair requires $s_j=0$ or $y_j=0$. One original parallel round tests each zero face on the **weak** system (27), forces the opposite zero for each empty face and imposes all implications simultaneously. A full split takes the intersection over pairs of the convex hulls of their two faces. An original-round exclusion implies full-split exclusion.

Partition into a label $d$, a nonempty set $H$, two labels $r,u$ and a core $C$. Put all joins
\[
                 d\to H,\qquad \{d\}\cup H\to r\to u\to C.
\]
Allow arbitrary arcs from $C$ to $\{d\}\cup H$, and arbitrary interiors on $H,C$ subject to legality. There are no other arcs. Assume probabilities $\psi$ on $H$, $\alpha,\beta$ on $C$ with
\[
 B_H^T\psi\le\theta\mathbf1,\quad B_C^T\alpha\le\mathbf1,\quad
 B_C\beta\le\mathbf1,\quad L_C\beta\ge\kappa\mathbf1 .
\]
Either $(\theta,\kappa)=(1,1)$ or $(1/2,3/4)$ suffices for **one original round**, even without caps. A sink in $H$ gives the first bound at $\theta=1$, two sinks at $\theta=1/2$. The core probabilities may differ.

Use input masses $D,T,R,U,X$ in the displayed partition order $d,H,r,u,C$ and prices $y_d,W,P,Q,V$ respectively. Define
\[
 \begin{array}{lll}
 A_1=\theta T+3R-1,&A_2=R+3U-1,& A_3=U+3X-1,\\
 A_4=X+3(T+D)-1,&A_5=V+3Q-\kappa X-3R,& A_6=3V-D-3U .
 \end{array}
\]
The first four are nonnegative by covering, averaging on $H$ with $\psi$ and on $C$ with $\alpha$. Stationarity on $C$ tested with $\beta$ gives $A_5\ge0$ since the entire core misses $r$. At $r,u$ the exact equations are
\[
 R+3X=P+3(W+y_d),\qquad U+3(T+D)=Q+3P .
\]
If $s_d=0$, then $D+3T+3R=1$. With $A_1\ge0$ this forces $D=T=0,R=1/3$. Now $A_4\ge0$ gives $X\ge1$, contradicting $R+3X\le3Y\le3$. This part needs only $\psi,\alpha$ with $\theta\le1$.

Thus $y_d=0$ is forced. Then the stationarity row at $d$ gives $A_6\ge0$. Put $E_1=R+3X-P-3W$ and $E_2=U+3(T+D)-Q-3P$, both zero. The two exact identities, using the corresponding choices of $\theta,\kappa$, are
\[
\begin{split}
 324(Y-1)&=(99,63,123,39,84,80)\cdot A-108E_1-72E_2+179D,\\
 324Y-328&=(96,68,108,56,84,80)\cdot A-108E_1-72E_2+4R+7X+128D .
\end{split}                                                       \tag{28}
\]
Here $A$ in the dot products denotes the list $A_1,\ldots,A_6$. Comparing coefficients proves both. In the first case no strictness remains. In the second even the weak face is empty. These identities allow arbitrary core size and arbitrary missing links from the core to $d,H$.

### 8.1 KILLED · Restoring the old face need not destroy a crossing

Use zero-based row masks, bit $j$ indicating an exit to $j$. Start from
\[
        (64,65,779,275,35,7,128,828,19,b),\qquad b=275,283 .
\]
The common exit above is $r=6$, $u=7$, $C=\{2,3,4,5,8,9\}$. The seed has $d=1,H=\{0\}$. Both cores admit $\alpha$ uniform on $2,8,4,5$ and $\beta$ uniform on $2,9,4,5$ with $\kappa=3/4$. Thus the empty $s_1=0$ proof applies. For the seeds the final exclusion on $y_1=0$ is certified separately by exact linear duals. We do not use the first identity with $\kappa=3/4$.

Replace the pair $0,1$ by $0,1,10$, all sending to $6$, all receiving from $C$. Try every oriented interior and optionally delete one of these eighteen incoming arcs. Keep legal graphs. In particular take
\[
              (64,64,1803,1299,1059,1031,128,828,1043,1299,67).
\]
Now $d=10,H=\{0,1\}$ with two sinks, so the second identity applies. But **$s_1=0$ is strictly feasible**, even together with $y_3=0$. An integer column, divided throughout by $628650969$, is
\[
\begin{split}
 t={}&(80716245,80716245,35648879,6850680,32132913,37406862,\\
     &\qquad182644908,148668687,47954760,0,0),\\
 y={}&(7637130,7637130,21257078,0,42675438,18496836,\\
     &\qquad143962635,201078252,0,13701360,157613925).
\end{split}
\]
Here and below these are relaxation columns. They need not obey all complementary products.

For precision on the crossing, write $T=B^{-T}LB^{-1}$, so $y=T(\mathbf1+s)$. With $y_J=0$ eliminate $s_J$ using the Schur complement
$\widehat T=T-T[:,J]T[J,J]^{-1}T[J,:]$. Invertibility follows as in (18). Keep all original side conditions when testing actual columns. Set $s_1=0$. The formal intercept sum $Y^0=\mathbf1^T\widehat T\mathbf1$ need not be feasible. On the ordered triple $(4,6,8)$ at $J=\{3\}$,
\[
 Y^0=251197016/180033881,\qquad
 \det\widehat T[\{4,6,8\}]=533246/180033881 .
\]
The block is positive definite. Normalize by diagonal congruence to diagonal one with off-diagonals $a,b,-c$ in positions $12,23,13$, $a,b,c>0$. The Turn 33 score $a^2+b^2+ab+abc+c$ lies strictly between $115/100$ and $116/100$. Five of the six separate zero faces of this triple admit strict columns. Nevertheless both faces of label $10$ are empty. Thus an edit can shift the obstruction to another label while retaining a crossing. The crossing occurs in a principal block with other pairs still available.

**Exact search outcome.** All 950 legal labeled edits in this family were strongly connected. None survives one original or full split round. Exactly 42 restored a strict column with $s_1=0$. A further 18 made this face weakly feasible, but none of those 18 has a strict column anywhere. Each of the 42 has some $d\in\{0,10\}$ with $s_d=0$ impossible even weakly and $y_d=0$ excluding strictness on the original system. Among them 40 have a crossing with $Y^0>1$ and strict feasibility in at least one of the four choices $J\subseteq\{3,9\}$. In 79 such choices across the graphs there were 127 crossing triples. The counts with two, three, four and five separately strict faces were respectively 12, 36, 61 and 18. None retained strictness after setting every other slack outside $J$ and the triple to zero. This last test does not exhaust other choices of eliminated pairs.

For exact comparison use $A=a^2,B'=b^2,H=c^2,G=abc$. All four are rational. Positive diagonal and $A+B'+H+2G<1$ imply positive definiteness by principal minors. Put $v=A+B'+G$, $w=AB'+H+2G$. The score is $v+\sqrt w$, $v<1$, so crossing is exactly $w>(1-v)^2$. No numerical spectral cutoff is used. **OPEN** whether any legal graph with a strict column survives one original round in general.

## 9. Verification and remaining implications

Run from the research directory with the existing offline environment.

~~~bash
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn37_trackA_lab.py
~~~

The [lab](dag_turn37_trackA_lab.py) imports existing graph and certificate routines from the earlier Track A labs. It uses integer graph operations, rational matrix identities and sign comparisons. For linear feasibility a numerical optimizer proposes a column or multiplier. Feasible columns are reconstructed over the rationals and checked against every row. For an exclusion with nonnegative variables $w$, inequalities $Lw\ge0$ and equations $Ew=0$, the replay checks nonnegative $a$ and signed $b$ with $a^TL+b^TE$ strictly negative in every entry, or bounded above by a negative multiple of the deficit row to preclude a strict column. The former forces triviality and the latter nonpositive deficit. The separate joint dual replay checks (8) directly. The search asserts the entire count, the labeled example and its explicit ray. The all-cutoff proofs use no extrapolation from these checks.

**What would still be needed.** Universal exclusion of the game would force (8) on every support of a putative complementary failure. Connecting this obstruction to (18)–(26) on actual graph incidence remains open. The family in §4 shows that the inverse hyperplanes and proper threshold inequalities alone cannot settle the comparison alternative. The short-cycle proofs remove the predecessor-source assumption under different exterior hypotheses. They leave the general cyclic case, full acyclic-outgoing threshold assertion, radius-$h$ inequality and unrestricted conditioning open.

