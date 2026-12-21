# Turn 33 · Track A · Two threshold deficits, finite lifts and deletion envelopes

**PROVED.** A strict two-vector game forces a threshold failure in at least one orientation. There is an exact negative sum identity. Conversely a pair of comparable forward and reverse CH witnesses gives a strict game on a legal finite lift. Even at **equality**, unequal positive right and left laws give a strict game on a lift when both orientations pass the covering test. Thus universal game exclusion would force balance in the mass-one deletion branch of a first covering failure.

**PROVED.** Relax14 satisfies $D_{3,1}\ge0$ for all real inputs and prices. Two scalar intervals suffice for a new unbounded family with cycle lengths starting at four, arbitrary missing joins and no upper contact bound across those joins. A separate threshold theorem allows arbitrary exterior interactions with at most one third of a terminal cycle contacted in either direction. It also handles more general terminal sets.

**KILLED.** Nonnegative minimax for the symmetric move matrix fails strictly on a six-vertex $K_4$-free prime passing the actual radius test. The sign pattern of the abstract three-pair conditioning obstruction is realizable, even with strict witnesses on all six individual faces in a larger system. It does not suffice for a second graph round.

**PROVED / BARRIER.** Splitting at deleted labels gives an additional protected interval on the free line, bounds applicable even at endpoints with no zero inputs, and a global comparison across tight extensions with nonnegative mass slope and negative initial cost derivative. Two positive stationary controls lose to explicit transitive duplications. A core with a strict packing can suffice for the original parallel rule to terminate in one round.

**OPEN.** There is no proof here of unrestricted CH, a reduction of every CH failure to the game, or a legal strict game witness. The full irregular neighborhood classes, unrestricted radius inequalities, general one-slack exclusion and universal one-round graph termination remain open. Finite results use the [exact lab](dag_turn33_trackA_lab.py).

## 1. Conventions and implications

A legal graph is finite, nonempty, loopless and oriented with no directed cycle of length at most the integer $q\ge3$. Adjacency $A$ has rows at tails, $O_i,I_i$ are the outgoing and incoming sets, $F_i$ the nonneighbors distinct from $i$. Put
\[
 k=q-1,\quad h=q-2,\quad m_g=qh=k^2-1,\quad F=J-I-A-A^T,\quad
 B=I+qA,\quad K=B-J,\quad L=I+(q/h)F,\quad hL=qJ-B-B^T.
\]
Here $J$ is all ones. The inequality $V_A(x;b)\ge b^2$ means
\[
 V_A(x;b)=\|(b\mathbf1-qAx)_+\|^2+(q/h)x^TFx,\qquad x,b\ge0 .
\]
For a probability $x$ and prices $v\ge0$ let $i\leadsto j$ mean directed distance at most $r$, including zero, and put
\[
 W_r=\sum_i x_i\min_{i\leadsto j}(Ax+v)_j,\qquad C_x=x^TFx/m_g.
\]
The assertion $D_{q,r}\ge0$ means $W_r^2\le\|v\|^2+C_x$. At unnormalized mass $N$ multiply the right side by $N^2$ by scaling both inputs. Choosing $v=(b\mathbf1-qAx)_+/q$ gives the threshold assertion. This implies $Q(z)=z^TLz\ge1$ on covers $z\ge0,\ Bz\ge\mathbf1$, since their residual at one is bounded by $z$. With $Z=\sum z_i$, $hQ\le qZ^2-2Z$ then precludes $Z<1$. Minimum outdegree $d\ge n/q$ would give such a cover with all entries $1/(1+qd)$.

Equivalently the existence of an ordinary CH counterexample at fixed $q$ is the existence of a legal graph with $Kx>0,\ x\ge0$. Unit masses work in the ordinary failure direction. Conversely discard zero labels, then approximate a large multiple of the remaining masses by positive integers $n_i\equiv1\bmod q$ with bounded errors. Strictness gives $Kn\ge\mathbf1$ in vector notation. Replace each label by the directed cyclic interval on $n_i$ labels with steps $1,\ldots,(n_i-1)/q$, and every old arc by a complete join. The resulting minimum outdegree is at least the new order divided by $q$. Short cycles crossing cells project to short closed walks and the internal step bound rules out short internal cycles.

## 2. The two-vector game

Write $t,p\ge0$, $T=\sum t_i$, $P=\sum p_i$ and
\[
 u=t+kp,\quad v=p+kt,\qquad
 \binom{s}{s'}=M\binom{t}{p},\qquad
 M=\begin{pmatrix}I+A-J&kA\\ kA^T&I+A^T-J\end{pmatrix}.            \tag{1}
\]
Thus $s=Au+t-T\mathbf1$, $s'=A^Tv+p-P\mathbf1$. A strict game witness has both vectors strictly positive **in the output**. No such witness exists iff there are $x,z\ge0$, not both zero, with $M^T\binom{x}{z}\le0$, by separation from the open positive orthant. For $X=\sum x_i,\ Z=\sum z_i$ we may take $kX>Z$ after swapping blocks and reversing if necessary. Then $a=(kx-z)/(kX-Z)$ and $\pi=z/(kX-Z)$ give
\[
 \sum a_i=1,\quad \pi\ge0,\quad a+\pi\ge0,\quad
 D_0=F\pi-A^Ta\ge0,\qquad a+qhA\pi-D_0\le\mathbf1 .
\]
These are the two block signs after substitution. Conversely take $x=a+\pi,\ z=k\pi$. Hence (1) characterizes simultaneous failure of signed prices in both orientations.

### Theorem 1 · PROVED · Two threshold deficits with an exact sum

The positive definite matrix $R=\left(\begin{smallmatrix}kI&I\\I&kI\end{smallmatrix}\right)$ symmetrizes the game:
\[
 RM=M^TR=\begin{pmatrix}-kF&m_gA-F\\m_g A^T-F&-kF\end{pmatrix}.
\]
In particular $Fu+s+ks'=m_g A^Tt$ and $Fv+s'+ks=m_g Ap$. Put
\[
 E_+=\|t\|^2+u^TFu/m_g-T^2,\quad
 E_-=\|p\|^2+v^TFv/m_g-P^2 .
\]
Direct pairing gives
\[
 \begin{aligned}
 m_g E_+&=m_g t^Ts-u^T(s+ks'),\\
 m_g(E_++E_-)&=-2(u^Ts+v^Ts').                                  \tag{2}
 \end{aligned}
\]
For the second equality use $u+kv=m_g t+2u$ and its reverse. For nonnegative scores the actual threshold excesses at $(u/q,T)$ forward and $(v/q,P)$ in reverse are at most $E_+,E_-$ since the residuals are $(t-s)_+,(p-s')_+$. At a strict witness their sum is strictly negative. This excludes the game on **every graph with both threshold assertions**, without an activity assumption or an equality-law hypothesis. It includes all graphs with hereditary acyclic incoming and outgoing neighborhoods at three and four, and the two-orientation versions of the new classes below.

If only forward validity is available then clipping gives the necessary condition
\[
 m_g\sum_i t_i(s_i-t_i)_+\ge u^T(s+ks').                         \tag{3}
\]
Indeed $t_i s_i-t_i^2+(t_i-s_i)_+^2\le t_i(s_i-t_i)_+$. In particular some $i$ with $(Au)_i>T$ must have $m_g t_i>u_i$. The reverse condition is obtained by interchange. In the weak game, if both threshold assertions hold then $u^Ts+v^Ts'=0$ and the scores vanish on the union of the two supports.

### Theorem 2 · PROVED · Finite lifts and the tight imbalance alternative

Let $u,v$ now denote two nonnegative input vectors, $U=\sum u_i,\ V=\sum v_i$, satisfying
\[
 ku\ge v,\qquad kv\ge u.
\]
On a complete substitution of a tight cyclic interval of size $N_i\equiv1\bmod q$ at label $i$, distribute the masses
\[
 t_i=(kv_i-u_i)/m_g,\qquad p_i=(ku_i-v_i)/m_g
\]
uniformly over that cell. With $E=\operatorname{diag}(1/N_i)$ and $c=k/h$ the two score vectors, multiplied by $q$ and read once per cell, are exactly
\[
 Ku+c(U-V)\mathbf1+cE(v-u),\qquad
 K^Tv+c(V-U)\mathbf1+cE(u-v).                                    \tag{4}
\]
Indeed the internal outgoing contribution before scaling is $(1-1/N_i)u_i/q$, and the diagonal is $t_i/N_i$. Also $qT-U=c(V-U)$ and $qt-u=c(v-u)$. This proves (4) and the reverse formula.

**Strict CH reduction under comparison.** If the two expressions without the $E$ terms are positive, sufficiently large finite intervals work. In particular normalized forward and reverse strict CH weights within factor $k$ coordinatewise suffice. Unequal totals require the displayed scalar corrections.

**An exact obstruction to this route.** At a least weighted CH failure $H=K^{-1}\ge0$. Every strict witness must have full support, so a kernel direction could be followed to an impossible first zero. A negative inverse entry would likewise allow a move along an inverse column to a first zero. This also gives strict witnesses in reverse by $H^T\mathbf1$. The normalized weak cones are the convex hulls of the normalized columns of $H,H^T$ respectively. If they contain $u,v$ with $ku>v,\ kv>u$, perturb the column coefficients to be strictly positive and apply (4). If they contain no such pair, separation of the compact set of pairs $(ku-v,kv-u)$ from the open orthant gives $\alpha,\beta\ge0$ not both zero, and $d\in\mathbb R$ with
\[
 H^T(k\alpha-\beta-d\mathbf1)\le0,\qquad
 H(k\beta-\alpha+d\mathbf1)\le0.                                 \tag{5}
\]
Conversely these signs exclude that open comparison. This test separates the two maxima over the independent column hulls. It diagnoses the specific reduction. It cannot by itself rule out another legal lift.

**Tight imbalance gives strictness.** Suppose on a legal graph $B a=B^T b=\mathbf1$ with positive probabilities $a,b$, $a\ne b$ and $ka>b,\ kb>a$. Then a strict game exists on a finite legal lift. In particular **the comparison is automatic if $Q$ is valid on the graph and its reverse**.

To see automatic comparison, $a$ is a cover of value one. Differentiating at $a$ along $B^{-1}e_j$ gives $2(kb_j-a_j)/h\ge0$ by $hL=qJ-B-B^T$. Reverse to get $ka\ge b$. Since $a,b\equiv\mathbf1\bmod q$ with denominators prime to $q$, equality at any coordinate would imply $-1\equiv1\bmod q$, impossible.

For the strict lift put $d=b-a$, $D=\|d\|^2/2>0$, and choose signed $f,g$ satisfying
\[
 K f=-c(d-(b^Td)\mathbf1),\quad
 K^T g=c(d-(a^Td)\mathbf1),\quad
 \sum f_i-\sum g_i=D-b^Td .                                     \tag{6}
\]
Take initially $f=-c B^{-1}d,\ g=c B^{-T}d$, using $KB^{-1}=I-\mathbf1b^T$ and its reverse. Adjust $f$ by a multiple of $a$ for the last equality. With $N_i=N,\ \epsilon=1/N$ put $u=a+\epsilon f,\ v=b+\epsilon g$. For sufficiently large $N\equiv1\bmod q$ positivity and strict comparison persist. Formula (4) becomes
\[
 c\epsilon\{D\mathbf1+\epsilon(g-f)\},\qquad
 c\epsilon\{D\mathbf1+\epsilon(f-g)\}.
\]
Here $(b-a)^Td=2D$. Both signs hold as soon as $\epsilon\|f-g\|_\infty<D$ and the input signs hold. This is an explicit finite construction.

**Consequence.** Under universal game exclusion, every positive two-sided tight probability law with proper covering validity in both directions is balanced. In particular an unbalanced mass-one deletion in §6 would give a strict game, even though it has no strict weighted CH witness on that deletion. Indeed the opposite tight law separates such a witness. This is conditional on finding such a deletion. No actual separation of the universal conjectures is claimed.

### Corollary 2A · PROVED · The entire zero-entry inverse case reduces to the game

Suppose $Kx>0$ on a legal graph for some $x\ge0$, and covering is valid on every proper induced subgraph in both orientations. If **any entry** of $H=K^{-1}$ is zero, there is a strict game on a finite legal lift. This uses no balance assumption on the deletion.

Indeed the inverse exists and is nonnegative by the preceding support argument. If $w=Hr$ with $0\ne r\ge0$ has a zero input, then $Bw=(\sum w)\mathbf1+r$ and
\[
 h[Q(w)-(\sum w)^2]=-2w^Tr .
\]
Deleting zeros and rescaling forces $w^Tr=0$. A zero $H_{ij}$ off the diagonal therefore gives $H_{jj}=0$ by $r=e_j$, and $H_{ii}=0$ by reversal. Taking $r=e_i+e_j$ forces $H_{ji}=0$. Both columns would then vanish at $i,j$ and be proportional on the remainder to the same principal equalizer, impossible. Thus all off-diagonals are positive.

At a diagonal zero $H_{jj}=0$, normalize $He_j,H^Te_j$ separately to probabilities $u_0,v_0$. On the deletion these are positive right and left tight laws, with strict factor-$k$ comparison by proper covering. They vanish together at $j$. Add $\epsilon H\mathbf1/(H\mathbf1)_j$ to $u_0$ and $\epsilon H^T\mathbf1/(H^T\mathbf1)_j$ to $v_0$, then normalize each to mass one. Both scores are now strictly positive. At the exceptional label the ratio tends to one since the added masses were equal, and elsewhere the original strict comparison persists. Formula (4) applies.

There is another exclusion when both equalizers $a=B^{-1}\mathbf1,\ b=B^{-T}\mathbf1$ pass the one-sided stationarity signs $B^{-T}La\ge0,\ B^{-1}Lb\ge0$. They are positive with common mass $P<1$ by normalizing $H\mathbf1,H^T\mathbf1$ by one plus their common sum. Multiplication by $h$ rewrites the signs as $(qP-1)b\ge a,\ (qP-1)a\ge b$. This is strict comparison with factor $k$, again giving a game. Thus under universal game exclusion a pure failure with proper covering validity requires a **strictly positive inverse** and a descending covering direction in at least one orientation. In particular the globally first covering minimum of §5 cannot have all scores tight. Otherwise $a$ is that minimum and $P<1$ gives a strict CH witness. Then $b$ is positive and has the same covering cost $(qP^2-2P)/h$, hence is itself a global minimum on reversal. Both stationarity signs follow. The proper validity qualification matters if covering fails earlier than CH.

### BARRIER · An exact limitation of a row penalty

One natural route from CH is to penalize inactive rows in the threshold objective to obtain $Fu+s\le m_g A^T y$ directly by differentiation. The following obstruction applies to an entire rowwise version. Use a continuously differentiable homogeneous degree-two penalty $\phi(u,r)$ for one input coordinate and $r=b-(Au)_i$. To use $y=\phi_r/2$ for the residual and the diagonal derivative to cover the slack, require $\phi_r/2\ge r_+$ and $m_g\phi_u/2\ge\phi_r/2-r$ throughout $u>0,\ r\in\mathbb R$. To retain the ordinary CH equality test require $\phi(u,u/q)\le(u/q)^2$. Integrating in $r$ gives $\phi(u,0)\le0$. Homogeneity and $\phi_u(u,0)\ge0$ then force zero. Yet $\phi(u,-1)\le0$ by monotonicity while $\phi_u(u,-1)\ge2/m_g$, a contradiction for large $u$. This kills those simultaneous requirements. It leaves coupled penalties and other reductions open.

### Exact attack and the zero face

The lab evolves strong graphs by pricing possible arcs from the primal and dual strategies, forcing insertions with short-return repairs, saturating and occasionally accepting downhill proposals. Seeds include Relax14, the asymmetric thirteen-label control at four, interval powers, dense joins with a long return, and a graph paired with its reverse. Additional proposals constrain the two input supports to alternate, occupy opposite halves or overlap near their boundary. Every unrestricted upper bound has an integer dual witness, also valid for the restricted problem. For every zero a matching integer primal is checked. Reversal is identified with fixed labels.

| $q$ | strong | irregular | prime | saturated | exact zero | selected zero with disjoint supports | restricted proposals |
|---|---:|---:|---:|---:|---:|---:|---:|
| 3 | 1834 | 1833 | 770 | 1118 | 222 | 82 | 1540 |
| 4 | 1392 | 1391 | 581 | 835 | 188 | 43 | 1144 |
| 5 | 1089 | 1087 | 501 | 616 | 65 | 32 | 946 |
| 6 | 997 | 995 | 472 | 545 | 39 | 5 | 871 |

With normalization $T+P=1$, 514 of 5,312 values were zero, the other 4,798 strictly negative. All six prime zeros were regular. Disjointness cannot imply strict negativity. Replace each vertex of a tight in/out regular graph of degree $d$, order $qd+1$, by a directed pair. Give the last label unit $t$ and the first unit $p$ in every cell. Both scores vanish because each internal contribution is one and the exterior contributes $qd$. The same pair in the dual gives nonpositive signs, since the first block puts mass on sinks and the second on sources. Normalize by their total. This works at arbitrary degree.

**OPEN.** The remaining logical gap includes least pure failures with no comparison as above. Neither the conditional lift nor (2) proves the universal game conjecture or excludes a strict game with only the forward threshold assertion.

## 3. The move test, real prices and short cycles

A shipment is a nonnegative array on moves with row sums $x$. Write $u$ for its column marginal and $c=Ax$. The exact test for all prices is
\[
 \min_u\{(u^Tc)^2+C_x\|u\|^2\}\le C_x .                         \tag{7}
\]
Indeed $W_r\le u^T(c+v)$ and Cauchy proves sufficiency. Conversely take a minimizing $u$. If $a=u^Tc>0$, first variation makes $u$ minimize the linear cost $c+C_xu/a$. Thus $W_r=a+C_x\|u\|^2/a$ at $v=C_xu/a$, which gives (7), including $C_x=0$. If $a=0$, use $\|u\|\le1$.

Complete substitution preserves the radius assertion. Give each block its total mass and outer price $\sqrt{\|v_{\rm block}\|^2+C_{\rm block}}$ using internal gap costs at original masses. The internal mean of minimum scores is bounded by this price, as is the least score, including at zero mass. Add the common outgoing mass in other blocks. Every different reachable block is available in full. The block average is therefore at most the outer minimum and squared costs add correctly. Thus a first failing induced subgraph is prime. A proper nonsingleton module, a set with uniform exterior incidences, would allow contraction to a smaller induced representative and substitution back.

### Move criterion · PROVED

Set $y=qv,\ \ell_i=\min_{i\leadsto j}(qc_j+y_j)$ and $W=\sum x_i\ell_i$. A violation is negativity for some $b>0$ of $\mathcal J_b=(q/h)x^TFx+\|y\|^2-2bW+b^2$. On moves form
\[
 \mathcal K(b)_{ij,al}=(q/h)F_{ia}-qb(A_{ja}+A_{li})+b^2(1-[j=l]).  \tag{8}
\]
A first failing induced subgraph has a move probability $f$ of positive row sums with
\[
 \mathcal K f\le\gamma\mathbf1,\quad
 (\mathcal K f)_e=\gamma\ \text{if }f_e>0,\qquad\gamma<0 .        \tag{9}
\]
Indeed minimize at a failing $b$ over the simplex and real prices. Coercivity gives attainment. Clipping negative prices to zero improves the objective. Deleting a zero input only shrinks remaining balls at unchanged remaining costs, so $x>0$. The objective is a maximum of finitely many smooth functions obtained by selecting one move per row. A convex combination of active gradients vanishes on the tangent space, since otherwise separation gives a common descent direction. Mix these choices and multiply each row by $x_i$ to get $f$ with column law $\eta$. Price variation gives $y=b\eta$. Half the input gradient is constant, equal to
\[
 (q/h)(Fx)_i-b(\ell_i+q(A^T\eta)_i).
\]
Adding $b^2$ gives $(\mathcal K f)_{ij}$ on used moves, other moves only decrease it. Averaging gives $\gamma=\mathcal J_b$. Conversely (9) with positive row sums makes all used destinations minimizing at $y=b\eta$, giving a failure.

For $r\le h$ uniform holds $\alpha$ give
\[
 n(\mathcal K\alpha)_{ij}=(q/h)|F_i|-qb(|I_i|+|O_j|)+b^2(n-1)\ge0
 \quad(b\ge q)
\]
since the two sets are disjoint and omit $i$ by girth. Thus we may minimize jointly over $b\in[0,q]$. Neither endpoint fails by symmetry of (8) and (9), or directly at zero. At the minimum $b=W$ and $(q/h)x^TFx+\|y\|^2<b^2$.

A nonnegative $\alpha$ of positive sum with $\mathcal K\alpha\ge0$ excludes (9). Allowing a negative entry only at $e$ excludes $f_e>0$ using equality there. Run multiple such tests in parallel and require the last nonnegative test to have nonnegative output only on remaining rows. Each contradiction is $0\le f^T\mathcal K\alpha\le\gamma\sum\alpha<0$. A sufficient test uses a move probability of marginals $w,\eta$ with
\[
 qh(\eta(I_i)+w(O_j))^2\le4w(F_i)(1-\eta_j)                      \tag{10}
\]
on all moves, by the quadratic discriminant. For variable prices in $[l,r']$ substitute $b=(lX+r'Y)/(X+Y)$ with $X,Y\ge0$ and multiply $h(X+Y)^2\mathcal K$ by $X\alpha_0+Y\alpha_1$. Check all four cubic coefficients componentwise. Both vectors have positive sum and obey the indicated signs.

**Local reduction at three and four.** Call a row bad if its nonempty $O_i$ has no sink inside it. Without bad rows choose sinks $\sigma(i)$ in $O_i$, holding at actual sinks. Put $S_j=\sigma^{-1}(j)$. One fiber implies a common sink. Otherwise assume radius one in each proper fiber. Write $p_j=x(S_j)$, $m=\|p\|$, $K_f=(1-m^2)/2$, $T=x^TFx/2$, $T_S=\sum T(S_j)$, $\Delta=T-T_S$, $\kappa=2/(qh)$ and $D_0^2=\|v\|^2+\kappa T_S$. For $i\in S_j$ put
\[
 U_i=\bigcup_{a\in(\{i\}\cup O_i)\cap S_j}(O_a\setminus S_j),\quad
 M=\sum_i x_i x(U_i),\qquad R=\sum_i x_i x(O_{\sigma(i)}).
\]
Using the internal assertions plus external exits, or testing the chosen heads, gives $W_1\le mD_0+\min(M,R)$. Exits of $j$ are gaps of $i$, outside $S_j$ and disjoint from $U_i$ by the sink choices and girth. Charges follow walks of length at most two, hence adjacent pairs are charged at most once. Only at three can gaps be charged both ways. At three $R\le2\Delta,\ M+R\le K_f+\Delta$ give $\min(M,R)^2\le4K_f\Delta/3$ by splitting at $\Delta=K_f/3$ and using $\Delta\le K_f$. At four $R\le\Delta,\ M+R\le K_f$ give $\min(M,R)^2\le K_f\Delta/2$. Both bounds equal $(1-m^2)\kappa\Delta$. Cauchy finishes. This proves the assertion for acyclic outgoing neighborhoods by heredity. In a $K_4$-free graph even the single-graph no-bad-row condition suffices. Each fiber is contained in $I_j\cup\{j\}$, where $I_j$ is triangle-free in the underlying graph and $j$ a sink. All outgoing neighborhoods in the fiber are acyclic.

### Theorem 3 · PROVED · Relax14 and its induced subgraphs

At three every induced subgraph of Relax14 satisfies $D_{3,1}\ge0$. Its zero-based outgoing masks are
~~~
7686 15884 15896 16176 16224 16321 16259 16135 2561 1024 10240 4096 8704 256
~~~
Enumerate subsets of size at least five, necessary for a bad row. Retain primes with a bad row. To test primality close each pair under all vertices distinguishing members by either incidence direction. A proper closure is a module. Exactly 1,227 subsets remain. Neighbor color refinement in both directions and individualization of ties give 569 permuted matrices. Equal keys give literally equal matrices. For each cover $[0,1]$ and $[1,3]$ by the cubic procedure, bisecting as needed. The lab verifies 1,058 direct, 74 single-pivot and 78 batch intervals. The verifier clears denominators or solves a proposed tight system, then checks every required coefficient with integer arithmetic. These exclusions exhaust possible first failures by (9). This is an all-real-input assertion and iterates under substitution.

**KILLED · Pure minimax.** The induced labels $(0,1,2,6,8,13)$ have masks $(6,36,32,51,1,16)$. This prime is $K_4$-free with one bad row. At $b=3/4$ give masses $4,4,2,4,5$ respectively to
\[
 (0,1),(1,5),(3,3),(4,0),(5,4).
\]
For the resulting vector $w$, $\max_e(16\mathcal K w)_e=-9$. Symmetry excludes every nonzero nonnegative $\alpha$ with nonnegative output. The used rows do not all attain the maximum in (9). One signed interval and one direct interval certify the true assertion. Even arbitrary dependence on $b$ cannot rescue the unsigned test alone.


### Theorem 4 · PROVED · Short cycles with arbitrary missing joins

At three take four sets $P,C,S,R$, independent except that $C$ carries a directed cycle of any length $l\ge4$. Apart from that cycle allow arbitrary subsets of all joins
\[
 P\longrightarrow C\longrightarrow S\longrightarrow R\longrightarrow P .
\]
There are no other arcs. **Every such graph satisfies $D_{3,1}\ge0$.** These graphs are legal and $K_4$-free. The joins need no contact bound. In particular there can be arbitrarily many common heads of a cycle edge and arbitrarily many paths of length two across a gap.

In a first induced failure the only possible bad row is an apex $i\in P$ sending to the entire intact cycle. A cycle vertex has at most its successor and members of $S$ as successors. The other two layers have independent outgoing sets. If $i$ is a source, put $g=x(F_i)$. Stationarity and $b=W$ give $\ell_i>b+3g/b$. The minimum on $C$ is bounded by its internal radius assertion plus exterior costs, giving
\[
 \ell_i\le\sqrt{3x_C^TF_Cx_C+\|y_C\|^2}+3g<b+3g .
\]
Thus $b>1$. Averaging the scores on $C$ instead gives
\[
 b(1-1/l)<3x(C)/l+3(1-1/b)g\le3b/4,
\]
impossible since $4(b-1)\le b^2$. Here $x(C)+g\le1$ and $\sum y=b$.

If a source $a$ has an arc to $d$ with $O_a\cap O_d=\varnothing$, concentrate (10) on that move. Only roots in $O_d$ incur a nonzero sum, equal to one. They are gaps of $a$ and cannot reach $d$ in one step. Thus from a predecessor $r\in R$ of $i$ we can follow predecessors back to $t\in S$ and then to $c_1\in C$, since a stop at $r$ or $t$ gives such a source arc.

Collapse the three independent cells to $i,t,r$ and fill all joins in the template. The tests below use only available moves on these representatives and the cycle. Every actual row move projects to a template move. Against each test move the $F$ entry can only increase in the actual graph, each $A$ entry can only decrease, and a destination coincidence can only be lost. Thus nonnegative template outputs suffice.

For $l=4$ label the template $0,1,2,3,4,5,6$ with cycle $1\to2\to3\to4\to1$ and $c_1=1$. Use lexicographic order on holds and arcs, omitting $(2,5),(3,5),(4,5)$ from the **test support**. The two vectors for each interval are
~~~
[0,1]
113 4 4 4 39 0 0 35 35 0 35 0 35 0 97 19 67 89
108 0 36 0 0 0 0 36 0 36 0 36 36 0 108 36 36 108
[1,3]
36 0 0 0 0 0 9 0 0 9 0 9 9 0 36 0 0 36
44 0 0 0 8 0 0 16 14 2 12 4 14 2 52 24 0 56
~~~
For $l\ge5$ use the types $(i,i),(i,c),(c,c),(t,t),(t,r),(r,r),(r,i)$ with $c$ ranging over the cycle. Multiply each of entries two and three by $5/l$ **per move**.
~~~
[0,1]
50505 1400 15538 48165 0 20280 47460
72230 496 12896 56730 0 50220 4960
[1,3]
64105 0 12150 66825 21580 59390 18860
58515 3888 22368 54435 0 47280 0
~~~
The four coefficient signs on every template row follow by substitution at four and five, checked in the lab. For larger $l$, each cell total is unchanged. In a cycle row the fraction of cycle mass at gaps increases from $1-3/5$ to $1-3/l$. A specified internal successor, predecessor or atom receives fraction $1/l$ instead of $1/5$. All other incidences are unchanged. Hence every output at fixed $b$ can only increase. This proves the family. Reversal permutes the layers and reverses the cycle, so (2) excludes a strict game as well.

## 4. Terminal contacts and the all-cutoff radius

### Theorem 5 · PROVED · One-third contacts at three

Suppose a legal $K_4$-free graph satisfies the following condition in each induced subgraph with a bad row. There is a vertex $i$ and a nonempty $C\subseteq O_i$ with no arc from $C$ to $O_i\setminus C$. Write $l=|C|,\ D=\lfloor l/3\rfloor$. Each label other than $i$ has at most $D$ incoming and at most $D$ outgoing neighbors in $C$. Assume either

* $C$ induces a directed cycle of length at least four, or
* $l\ge6$ and its internal maximum indegree $a$ and maximum outdegree $d$ obey $4a+d\le l-1$.

Then $V_A(x;b)\ge b^2$ for all inputs and thresholds. In particular it suffices that every cyclic outgoing neighborhood is itself an induced directed cycle with the exterior contact bound, exempting the apex. Deletion either keeps the cycle intact or breaks it. Arbitrary interactions away from the chosen set are allowed. If the hypothesis holds both ways then (2) also excludes the game.

**Proof.** At threshold one choose a first induced failure and minimize over nonnegative inputs. Truncating any coordinate above $1/3$ to $1/3$ cannot increase the value, so a minimum exists. Deleting a zero input preserves failure and hence $x>0$. With $y=(\mathbf1-3Ax)_+$ differentiation in the original orthant gives $Fx=A^Ty$. Thus
\[
 Y=\sum y_i=\|y\|^2+3x^TFx<1 .
\]
The local reduction ensures a bad row. Choose $i,C$ as above and set $g=x(F_i)=y(I_i)$, $m=x(C)$, $w=y(C)$ and $z=y_i$. No exit from $C$ can reach $I_i$ in one step by girth. Summing $y+3Ax\ge\mathbf1$ on $C$ and then summing stationarity there gives
\[
 \begin{aligned}
 l&\le w+3a m+3Dg,\\
 (l-1-a-d)m+(l-2D)g
   &\le lz+d w+D(Y-z-w)\\
   &<D+(l-D)z-(D-d)w.                                         \tag{11}
 \end{aligned}
\]
The second line counts internal gaps and gaps to $F_i$ on the left. On the right, internal tails contribute at most $d$ each. **For the general degree case** using $z\le1-g-w$ gives
\[
 (l-1-a-d)m+(2l-3D)g<l-(l-d)w.
\]
This contradicts the first line when $4a+d\le l-1$, since $2l\ge6D$ and $l-d\ge1$. Cycles of length at least six satisfy that test. For lengths four and five, $a=d=D=1$. If $z=0$, (11) gives $(l-3)m+(l-2)g<1$ while $m+g>1$. If $z>0$ then $m<1/3$ and $g\le1-w-z$, forcing $l<4$. This proves the threshold assertion. The proof uses the stationarity of the clipped objective and gives no radius-one conclusion in this generality.

### Theorem 6 · PROVED · An all-cutoff certificate using sparse sets

Suppose every induced subgraph containing a directed cycle has a nonempty subset $C$ of size $l$ such that **every vertex**, inside or outside $C$, has at most $(l-1)/q$ neighbors in $C$ in each direction. Then $D_{q,h}\ge0$ for every input. In particular any graph mapping by a digraph homomorphism into a directed cycle of length $l\ge q+1$ qualifies, with arbitrary partial joins between consecutive independent layers. Every cyclic induced subgraph still meets all layers, so choose one representative per layer. Reversal preserves the criterion, giving game exclusion too.

Indeed in a cyclic first failure use uniform holds on $C$. Then $w(F_i)\ge h(l-1)/(ql)$, $1-\eta_j\ge(l-1)/l$ and $\eta(I_i)+w(O_j)\le2(l-1)/(ql)$, proving (10). It remains to exclude acyclic first failures. At three and four use the local reduction and radius monotonicity. At $q\ge5$ write $s=h$. In a first DAG failure take $b=W$ as above. Let $a$ be the mass unable to reach a sink in $s$ steps and $M$ the maximum of $\eta$ on sinks. Put $P=1-(1-a)M$. Since $M\le1-a$ and other roots pay at most $Mb$, we must have $a>0$, else $\|y\|\ge b$.

From each such root $i$ follow the latest successor in a topological order. The first $s+1$ vertices are nonsinks and their outgoing sets lie in successive disjoint forward intervals. The last $s$ outgoing sets are in the forward gaps of $i$. Sampled prices sum to at most $(1-M)b$. Writing $t_i$ for mass after $i$ and $g_i^+$ for its forward gap mass gives
\[
 (s+1)\ell_i\le qt_i+(1-M)b,\qquad s\ell_i\le qg_i^++(1-M)b .
\]
Sum over these roots with weights $x_i$, using $\sum_{\rm such}x_it_i\le a(1-a)+a^2/2$ and $2\sum_i x_i g_i^+=x^TFx$. Thus
\[
 b[(s+1)P-a(1-M)]\le qa(2-a)/2,\quad
 (q/h)x^TFx\ge(2b/h)[sP-a(1-M)] .
\]
Now $a(1-M)\le P$, $P^2-a(2-a)(1-M^2)=(1-a-M)^2$ and $qh\le4s(s-1)$. Hence $b(1-M^2)\le qP/(2s)\le2(s-1)P/h$. The lower gap bound and $\|y\|\ge Mb$ contradict failure. This also completes the acyclic base without an external assumption.

**Exact attack.** Test (7) at $r=h$ on interval powers, shortcut deletions, ordered layers with missing joins and edited Hamiltonian saturations, checking girth and acyclicity of every outgoing neighborhood. Integer input proposals include concentrated arcs, sparse and skew weights, followed by projected gradient steps. The active transport graph can be made a forest by canceling alternating cycles. The lab recovers rational marginals and checks optimality by requiring positive moves to minimize $C_xu_j+(u^Tc)c_j$ on each row. Interpolating two shipments with their inputs gives another feasible shipment. After homogenizing the masses the nonnegative margin is certified on a whole segment by nonnegative binary quartic coefficients.

| $q$ | graphs counted by construction | strong prime | exact QPs | equality | certified segments |
|---|---:|---:|---:|---:|---:|
| 5 | 64 | 58 | 1380 | 106 | 879 |
| 6 | 40 | 31 | 906 | 30 | 612 |

**BARRIER.** The sparse-set hypothesis need not follow from acyclicity of the outgoing neighborhoods. Replace each vertex of a directed $(q+1)$-cycle by a transitive pair with complete consecutive joins. Each outgoing neighborhood is acyclic. If a subset of size $l>0$ passed the test, sum the outgoing counts at the earlier member and incoming counts at the later member of each pair. Each selected label contributes twice through adjacent layers and once inside its pair. Thus $3l\le2(q+1)(l-1)/q$, impossible. The graph itself passes by substitution.

**OPEN.** No failed QP occurred. The DAG ordering argument needs disjoint consecutive outgoing windows. A sink in each outgoing set alone does not supply that argument. The full acyclic-outgoing case at five and above, all irregular $K_4$-free graphs at three, and general sink conditions on common outgoing sets remain unresolved.


## 5. The singleton covering line and both endpoints

Fix a cutoff and suppose a covering failure exists. Take its least possible order $n$, then minimize the cover value over all legal graphs of order $n$. This second minimum matters since we will change the graph. Sublevels on the orthant are bounded by the diagonal term. The minimizer $z$ is positive by deletion and the graph strong by restriction to a terminal strong component. Use fresh notation
\[
 U=B^{-1},\quad T_B=U^TLU,\quad \lambda=U^T\mathbf1,\quad P=\sum\lambda_j,\quad
 Bz=\mathbf1+t e_i,\quad t>0,\quad \mu=U^TLz ,
\]
assuming just one slack. Here $e_i$ is a unit vector. Put $e=Ue_i,\ C=(T_B)_{ii}$, $X=z_i$, $Z=\sum z_j$, $D=Z-1$ and $m=Q(z)=1-\delta$. We have
\[
 \mu_i=0,\quad \mu_{-i}>0,\quad C>0,\qquad
 Q(z+re)=m+Cr^2,\quad m_0=m+Ct^2=(qP^2-2P)/h.                   \tag{12}
\]
Indeed first variations in slack coordinates give the weak signs and zero derivative in direction $e$. All $B$ matrices are invertible modulo $q$. With $d=q/\gcd(q,h)>1$ we have $T_B\equiv I\bmod d$ after reducing fractions, so all principal blocks are invertible. Solving the free equation gives $t\equiv-1$, $\mu_{-i}\equiv\mathbf1\bmod d$. Also $m=\sum\mu_j$.

If $m_0<1$ the segment to $U\mathbf1$ stays below one, so it cannot hit a zero coordinate. This gives a positive equalizer of mass $P<1$ and a pure CH failure. Assume below that **$m_0\ge1$**. Both probability packing sets $Bw\le\mathbf1,\ B^T\eta\le\mathbf1$ are nonempty. Otherwise separating the corresponding column hull from the nonpositive orthant after subtracting $J$ gives a strict CH witness in one orientation. Such a witness must have full support by proper covering validity, since scaling gives a cover of mass below one. As in §2 the inverse of $K$ in that orientation exists and is nonnegative. Applying it to $\mathbf1$ and dividing by one plus the resulting mass gives a positive equalizer of mass below one, inconsistent with $m_0\ge1$ since equalizer masses agree on reversal.

Write $R=\sqrt{\delta/C}\le t$. Both $z\pm Re$ are nonnegative covers since an earlier zero would permit deletion below one. Using $hL=qJ-B-B^T$ gives
\[
 \begin{aligned}
 2Xt&=(qZ+h)D+h\delta,\qquad B^T(z+h\mu)=(qZ-1)\mathbf1-te_i,\\
 tw_i&=(q-1)D+h\delta+(z+h\mu)^T(\mathbf1-Bw),\\
 t\eta_i&=D-z^T(\mathbf1-B^T\eta).
 \end{aligned}                                                   \tag{13}
\]
Thus $D>0$, since equality forces $\eta=\lambda,\ \eta_i=0$ whereas $\lambda_i\equiv1\bmod q$. In particular $qX<1$ by any tight predecessor of $i$. Equations (13) imply
\[
 \min w_i>X/Z>\frac{qZ+h}{2Z}\max\eta_i,\qquad
 Cz_j^2\ge\delta e_j^2,\quad D-t\eta_i\ge R|\lambda_i-\eta_i|,\quad
 CD^2\ge\delta\lambda_i^2 .                                      \tag{14}
\]
In the coordinate bound $e_j$ denotes the entry of $e$. The first left difference times $2Zt$ is at least $h[D^2+(2Z-1)\delta]$. The other strict inequality follows immediately from (13). Pair both endpoints with the reverse residual for the last two bounds, using $t\ge R$.

Let $H$ delete $i$, $V=B_H^{-1}$, $p=V\mathbf1$, $\ell=V^T\mathbf1$, $P_H=\sum p_j$. Extend $p$ by zero at $i$. The two equalizers have parameters $r_0=-t,-X/U_{ii}$ and masses $P_0=P,P_H$ respectively. The diagonal $U_{ii}$ is a unit modulo $q$. At either one
\[
 \begin{aligned}
 Cr_0^2&=\delta+(P_0-1)(qP_0+h)/h\ge\delta,\\
 r_0^2(CD^2-\delta\lambda_i^2)
   &=(P_0-1)[(qP_0+h)D^2/h-\delta(P_0+1-2Z)]\ge0 .              \tag{15}
 \end{aligned}
\]
Use (12), the equalizer cost and $P_0=Z+r_0\lambda_i$. The first bound uses (14) for the deletion and $t\ge R$ for the full equalizer.

### Theorem 7 · PROVED · A protected interval from transitive splitting

Write $O=O_i,\ I'=I_i$ and define
\[
 \begin{gathered}
 \beta=1/U_{ii},\quad b=t-\beta X=q p(O)-1,\quad
 \alpha=(Z-P_H)/X=1-q\ell(I'),\\
 c=C\beta^2=(q\alpha^2-2\beta)/h,\quad x=(z+re)_i,\quad s=t+r=b+\beta x .
 \end{gathered}
\]
Indeed on the free line $y=z+re$ one has $y_H=p_H-qxV\mathbf1_{I'}$ where $p_H$ denotes the restriction of $p$. Substitute in $hQ=q(\sum y)^2-2\sum y-2xs$. In particular $Q(y)=m+c(x-X)^2$.

For $x>0$ let $\rho=1-X/x$, so $(1-\rho)y=z-\rho p$ and $s/x=(t-\rho b)/X$. Define
\[
 f(a)=2u(1-u),\quad u=\min(a,1/2),\qquad
 \Phi(\rho)=f((t-\rho b)/X)-c\rho^2 .
\]
There are two roots $\rho_-<0<\rho_+$ since $\Phi$ is strictly concave, positive at zero and tends to negative infinity at both ends. Then
\[
 \begin{aligned}
 \rho_+&\le1-qX,\qquad c(1-qX)^2\ge f(qt+\beta(1-qX)),\\
 z_j&\ge\max_{\sigma\in\{-,+\}}\rho_\sigma p_j,\\
 D-t\eta_i&\ge\max_{\sigma\in\{-,+\}}\rho_\sigma(P_H-1-b\eta_i).
 \end{aligned}                                                   \tag{16}
\]
These bounds involve only two scalar piecewise quadratics and apply also to signed deletion equalizers. They are to be intersected with (14).

**Proof.** Throughout $\Phi>0$ one has $s>0$. Starting from $\rho=0$, suppose an old label first vanishes with $\rho<1$ still in this interval. Delete it and replace $i$ by a transitive pair, with identical external incidences and masses $v,x-v$ where $v=\min(s,x/2)$. The later score loses $v$, the earlier is at least the later, and all other scores stay unchanged. The cost saving is $2v(x-v)=x^2 f(s/x)>c(x-X)^2$. This contradicts global minimality. Thus the entire open interval up to $\rho<1$ has positive inputs. A tight predecessor forces $qx<1$, giving $\rho_+\le1-qX$. Evaluate $\Phi$ there at the upper bound and pass to both endpoints in $(1-\rho)y\ge0$. Pair that vector with $\mathbf1-B^T\eta$ to obtain the last line. This proves (16).

**Both endpoints even without zeros.** For every nonnegative point of the line with $s\ge0$ and every integer $1\le j\le n-1$ put
\[
 M_*=\frac{Z+r\lambda_i-x}{n-1},\qquad v=\min(jx/(j+1),s).
\]
Then
\[
 2xv-(1+1/j)v^2
 \le Cr^2+m[1-(1-qjM_*)_+^2]-jM_*^2.                           \tag{17}
\]
In particular use both $r=\pm R$, $Cr^2=\delta$, $x=X\pm R/\beta$, $s=t\pm R$ and $M_*=(Z\pm R\lambda_i-x)/(n-1)$. Thus the endpoint tests retain the sign of $U_{ii}$.

To prove (17), delete any $j$ old labels $J_0$ and split $i$ into $j+1$ transitive labels of masses $v/j,\ldots,v/j,x-v$. Before deletion the split keeps coverage at one. Afterwards the threshold is at least $(1-qy(J_0))_+$ by nonnegativity. The remaining value must be at least $m$ times the squared threshold. Deletion saves at least $\sum_{a\in J_0}y_a^2$ in addition to the displayed split saving. Average over uniform $J_0$, using convexity of the squared positive part and the mean square bound. This gives (17). A specified zero set of size $j$ gives the sharper right side $Cr^2$ directly.

These comparisons use new legal graphs. They may be imposed together with the same-graph directional test, for $w_{-i}\ge0,\ w_i$ free and $a=\mu^Tw$,
\[
 w^TT_Bw+\max\{a^2/\delta,\ 2(-w_i)_+a/t\}\ge0.
\]
Indeed follow $z+\theta Uw$ to the first boundary. At an input zero compare to one using $2a/\theta-\delta/\theta^2\le a^2/\delta$. At a slack zero compare to $m$. If neither boundary occurs then $Uw\ge0$ suffices.


## 6. Correcting the deletion and comparing all tight extensions

### Theorem 8 · PROVED · A family of corrected deletion inequalities

At the deletion equalizer $x=0$ a split of $i$ itself saves nothing. Instead replace an old vertex $j$ by an earlier duplicate and the old vertex, joined in that order. For any vector $d\ge0$ on $H$ put
\[
 a=V(e_j+d),\quad w=a-e_j,\quad
 g=p_j-p_H^TL_Ha,\quad K_*=a^TL_Ha-2w_j,\quad
 \Delta=cX^2=\delta+(P_H-1)(qP_H+h)/h .
\]
For **every** $\epsilon\ge0$ with $p_H+\epsilon w\ge0$,
\[
 \Delta-2g\epsilon+K_*\epsilon^2\ge0 .                            \tag{18}
\]
If any old mass is zero the right side may be raised to $\delta$. Indeed give the earlier duplicate mass $\epsilon$ and the old labels $p_H+\epsilon w$. Old slacks are $\epsilon d$, and the earlier slack is $\epsilon(1+d_j)+(q-1)(p_j+\epsilon w_j)$. The aggregate is $p_H+\epsilon a$. Splitting saves exactly $2\epsilon(p_j+\epsilon w_j)$, proving (18) by global minimality or deletion. This applies to $P_H\ne1$ without a sign assumption on the original $p$ if the indicated interval is nonempty. In particular at $K_*>0$ and a feasible $g/K_*$ it requires
\[
 g^2\le K_*[\delta+(P_H-1)(qP_H+h)/h].
\]
The allowable interval is just the intersection of the coordinate half-lines. Its endpoints test the stronger inequality when a mass vanishes.

**BARRIER · Two exact controls for the extra comparison.** Use the following masks at three and four respectively.
~~~
14 60 120 112 448 448 896 513 513 3
28 28 56 112 480 960 1920 3840 3584 7168 30720 61440 57347 32775 32775 15
~~~
Both have $m_0>m>1$, $P_H>1$, positive stationary input, $Z>1$, $C,t>0$ and positive multipliers on $H$. The lab checks the root barriers at the candidates for first zeros, and (17) at the center and both actual feasible line ends. There are no real deficit endpoints $\pm R$ for these controls. Nonetheless taking $d=0$ in (18) **strictly improves** both. Indices are original labels.

| $q$ | $i,j$ | $P_H$ | $m$ | $\epsilon$ | duplicated cost |
|---|---|---|---|---|---|
| 3 | 2,0 | $4344/4253$ | $10754895/9922891$ | $2759319/41611489$ | $44809095/41611489$ |
| 4 | 7,4 | $183140959/182076417$ | $70827279282309603/69610586629518449$ | $795369481591082/68758105256087297$ | $69949743069731391/68758105256087297$ |

The lab constructs the duplicated graphs and verifies all rows and costs independently. Both improved costs exceed one. These are examples of a genuine extra comparison, with no claim that either graph violates covering.

### Theorem 9 · PROVED · Global restrictions at mass one

Suppose $P_H=1$. Then the deletion equalizer is an endpoint by (15), so $p_H>0$ by (14) and reduction modulo $q$. Now $\alpha=D/X>0$, and expansion on the free line gives
\[
 hQ=h+2[(q-1)\alpha-b]x+(q\alpha^2-2\beta)x^2.
\]
Stationarity at $X>0$ implies $b>(q-1)\alpha>0$. Pair a reverse probability packing with the extended $p$. Then $1+b\eta_i\le1$, so $\eta_i=0$ and all remaining scores are tight. Thus $\ell>0$ by congruence. Any legal arc addition within $H$ would preserve coverage and strictly reduce $Q$ at $p_H$ below one. Consequently $H$ is saturated. By proper validity in both orientations the two probabilities satisfy $kp_H>\ell,\ k\ell>p_H$ as shown in §2. Hence **either $p_H=\ell$ or Theorem 2 constructs a strict game on a finite legal graph**.

We next obtain restrictions using only proper covering validity and global minimality, independently of any game conjecture. Consider **any** legal graph on $n-1$ vertices with positive probability laws $p_H,\ell$ tight on the right and left respectively. Keep the same notation for its matrices. Take disjoint sets $O,I'$ with no path of length at most $h$ from $O$ to $I'$. This is precisely legality of the added label with these successors and predecessors. Put
\[
 \begin{gathered}
 w=-qV\mathbf1_{I'},\quad b=q p_H(O)-1,\quad
 \beta=1+q\mathbf1_O^Tw,\quad \alpha=1-q\ell(I'),\\
 g=(b-k\alpha)/h,\qquad K_*=(q\alpha^2-2\beta)/h .
 \end{gathered}
\]
Whenever $b>k\alpha\ge0$ define
\[
 L_*=\max\left(\max_j(-w_j/p_j),-\beta/b\right).
\]
Then
\[
 L_*>0,\qquad K_*\ge2g L_*>0,\qquad \delta\ge g^2/K_* .          \tag{19}
\]
The actual extension of a singleton tight deletion **attains equality in the last bound**, so it must maximize the ratio over this entire collection, in both orientations and across graphs.

Indeed take new mass $x$ and old masses $p_H+xw$. Old rows remain tight, new slack is $b+\beta x$, and cost is $1-2gx+K_*x^2$. The predecessor set must be nonempty since otherwise $\alpha=1,\ b\le k$. Some entry of $w$ is negative by $B_H w=-q\mathbf1_{I'}$. At $x=1/L_*$ either an old input vanishes or all scores are tight with total $1+\alpha x\ge1$. In either case cost is at least one. Thus $K_*\ge2gL_*$. The minimum at $g/K_*$ is feasible, proving (19). For the actual extension this is exactly $x=X$.

**Coordinate restrictions on imbalance.** For (18) with $P_H=1$, $p_H>0$ and $g>0$ some $w_j$ or other coordinate of $w$ is negative. Indeed if $w\ge0$ then $a\ge e_j$ and $L_H$ is entrywise nonnegative with unit diagonal, so $g\le0$. Put $L_*=\max_s(-w_s/p_s)>0$. At the first zero (18) has right side $\delta=\Delta$, giving again $K_*\ge2gL_*$ and $\delta K_*\ge g^2$. At $d=0$ these parameters simplify to
\[
 g=k(p_j-\ell_j)/h,\qquad
 K_*=(q\ell_j^2-2kV_{jj}+2h)/h .
\]
Thus for each $p_j>\ell_j$,
\[
 2k\ell_j(1-V_{jj})\ge p_j(2-q\ell_j^2),\qquad
 h\delta(q\ell_j^2-2kV_{jj}+2h)\ge k^2(p_j-\ell_j)^2 .            \tag{20}
\]
The first follows by using just $(1-V_{jj})/p_j$ in the maximum. Reverse to treat the opposite differences, since the globally chosen $m$ applies also to reverse competitors. In particular (19) and (20) constrain a putative imbalance at every coordinate, alongside the exact endpoint equalities. With one further spare label, any $g>0$ already contradicts proper validity by a small positive duplication, which explains the different behavior at order $n-1$.

**Exact search for the unbalanced case.** A mass-one equalizer requires the order to be $1\bmod q$. Starting with labeled parents of orders $qd$ for $2\le d\le\lfloor19/q\rfloor$, the lab uses interval and substitution deletions, saturation and forced arc changes. For each selected parent it enumerates every maximal separated pair with both sides nonempty. In fact for each proper nonempty union $S$ of closed radius-$h$ outgoing balls take $I'$ its complement and $O$ all labels whose balls are contained in $S$. This recovers exactly the maximal pairs. Retain strong saturated extensions. The inverse modulo $q^8$ is the finite geometric sum through degree seven in $-qA$. A failed congruence excludes mass one exactly. Every passing pair of laws is solved over the rationals.

| $q$ | parents | extensions | strong saturated | prime among these | passed congruence | mass one | both positive | prime and positive | positive unequal |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 | 341 | 79635 | 24267 | 12055 | 25 | 18 | 17 | 5 | 0 |
| 4 | 208 | 11864 | 3723 | 588 | 10 | 10 | 10 | 3 | 0 |

One order-16 mass-one result at three was signed, unequal and nonprime. Counts refer to these labeled extensions only. **OPEN.** Neither the comparisons nor the search force unconditional balance at order $n-1$. Theorem 2 gives a conditional reduction and (16)–(20) supply independent tests. They do not eliminate the entire packing branch.


## 7. Which three-pair obstructions are graph-realizable?

For covering, normalize the threshold to one. The original column constraints are
\[
 0\le t\le\mathbf1,\quad y\ge0,\quad Y=\sum y_i\le1,\qquad
 s=Bt-\mathbf1\ge0,\quad Lt=B^Ty .                              \tag{21}
\]
A true first failure gives these constraints, $Y<1$ and $s_i y_i=0$ by the first variations of §5. The **original round** tests both zero faces of each pair on the same initial polytope. An impossible face forces the other partner zero. Impose all such consequences together, then ask whether $Y<1$ survives. The stronger **full split** intersects over $i$ the convex hull of the two faces for $i$, retaining every side constraint on each summand.

With $T=T_B$, $y=T(\mathbf1+s)$. Assigning prices zero on $J_0$ replaces $T$ on remaining rows by
\[
 \widehat T=T-T[:,J_0]T[J_0,J_0]^{-1}T[J_0,:].
\]
One solves for the assigned slacks and keeps their inequalities. Assign other slacks zero on $K_0$. On the remaining index set $R_0$ the partner matrix is $\widehat T[R_0,R_0]$, intercept $(\widehat T\mathbf1)_{R_0}$, and the extrapolated price sum at remaining slacks zero is $Y^0=\mathbf1^T\widehat T\mathbf1$. It need not be feasible.

### Proposition · PROVED · A direct test from a stationary column to the game

For any column (21), write $Z=\sum t_i,\ \delta=1-Y>0$. Fix $0<d<1$ and put
\[
 a=k-hd,\quad F_0=k\delta-(h+Z)d,\qquad R_0=kZd-\delta .
\]
Suppose $y\le(q-kd)t$. For each label choose a number $E_i$ from $\{0\}\cup\{1/(1+qj):j=0,1,\ldots\}$. A sufficient test for a strict game on a finite legal lift is
\[
 s_i-R_0< kE_i((1-d)t_i-y_i)< F_0+a s_i \qquad\text{for every }i. \tag{21a}
\]
This is linear for fixed parameters. It does **not** require complementary pairs or a single slack. Indeed take $u=a t,\ v=t+h y$ in (4). The comparison signs are exactly $v\le ku$ and the automatic $u\le kv$. Stationarity gives $B^Tv=(qZ-1)\mathbf1-s$. The scaled scores are the distances to the two ends of (21a). Each zero choice is a limit of allowable reciprocals and strictness permits a finite replacement.

For example, at any strict column with $t>0$, universal game exclusion would require
\[
 \max_i s_i\ \ge\
 kZ\min\left\{1,\frac{k\delta}{h+Z},
              \frac{q-\max_i(y_i/t_i)}{k}\right\}-\delta .        \tag{21b}
\]
Otherwise choose $d$ just below that minimum and set every $E_i=0$. For actual complementary columns and $F_0,R_0>0$, only positive slack labels need further checks. Each such label permits $E_i=1$ whenever
\[
 \frac{k(1-d)t_i-F_0}{a}<s_i<k(1-d)t_i+R_0 .
\]
Thus a large slack alone need not block the game construction. Other labels may simultaneously use arbitrarily large cells. This connects the lifting argument to the original score equations before any split.

### KILLED · The mixed signs and a strict column alone do not explain termination

At three start from masks $(64,65,11,19,35,7,128,60)$. Substitute a tight directed four-cycle at one or two labels, keeping the other blocks singleton. In **30 of 36** choices there is a triple with a positive definite principal matrix, with signs $M_{12},M_{23}>0,\ M_{13}<0$, and with separate strict columns on all six individual faces. Every graph in the family has $Y^0=2576/1681>1$ before assignments. Labels below are zero-based and ordered by blocks.

| substituted labels | assigned $J_0$ | assigned $K_0$ | ordered triple | $Y^0$ | triple determinant | killing label |
|---|---|---|---|---|---|---|
| 2 | empty | empty | 2,0,6 | $2576/1681$ | $32471/537920$ | 1 |
| 0,2 | 5,7 | 2,3,12,13 | 0,9,1 | $428646/281111$ | $1842397/140555500$ | 4 |

The second triple uses a Schur complement. The six witnesses in each example have deficits $5/2253$ or $5/3321$. In both, already on the unassigned graph $s_{\rm kill}=0$ is impossible and $y_{\rm kill}=0$ forces $Y\ge1$. Thus a different pair kills the full system. A strong prime of order twenty recorded in the lab has the raw pattern on $(6,0,15)$ with $Y^0>1$ and a strict column.

Even **exactly three remaining pairs** can have these signs and a strict column with all six partners positive. Take masks $(64,65,267,275,35,7,128,316,19)$ and $J_0=\{3\}, K_0=\{0,2,5,7,8\}$, triple $(1,6,4)$. Then
\[
 Y^0=478339/313229,\qquad \det M=1539743/50116640 .
\]
The lab gives a column of deficit $10205/10152126$. Yet $s_1=0$ is impossible already before assignments and $y_1=0$ precludes strictness. On the isolated triple the intercept plus $M(1/2,0,0)^T$ is $(0,4,1)^T/16$. Thus the mixed pattern can coexist with a simple complementary solution of the isolated equations. No claim is made that the indicated assignments are forced by a first graph round. Feasible columns are checked by integer substitution and impossible faces by nonnegative combinations of inequalities plus signed equations.

### Theorem 10 · PROVED · A quantitative three-pair test for a full split

Suppose exactly three pairs remain, with a symmetric positive definite matrix of the indicated mixed signs. Normalize its diagonal to one by positive rescaling of each pair in reciprocal directions. Write the entries in positions $12,23,13$ as $a,b,-c$ with $a,b,c>0$. For a noncomplementary point to survive one full split it is necessary that
\[
 a^2+b^2+ab+abc+c>1 .                                           \tag{22}
\]
Moreover the unique orthant solution of the three partner equations must have positive slack set $\{1,2\},\{2,3\}$ or $\{1,2,3\}$ in these local labels.

**Proof.** Ignoring side constraints, minimize the strictly convex quadratic of Hessian $M$ and linear term the intercept over nonnegative slacks. Its unique solution is complementary. Before normalization, at every choice of zero partners the unassigned prices with zero slacks are $1\bmod q/\gcd(q,h)$ and solved slacks with zero prices are $-1$ in the same modulus, by (21) and principal invertibility. Thus the complementary solution has strictly positive opposite partners. Use as coordinates $w$ the partners zero there, pivoting on its positive slack set $J$. The other partners are $\ell=c_*+Pw,\ c_*>0$. In order $J,\bar J$, writing the blocks of $M$ as $A,B,B^T,D_0$, one has
\[
 P=\begin{pmatrix}A^{-1}&-A^{-1}B\\B^TA^{-1}&D_0-B^TA^{-1}B\end{pmatrix}.
\]
Let $N$ keep its diagonal and negative entries and replace positive off-diagonals by zero. For a point in the split of pair $i$ with $w_i>0$, one has $(Nw)_i<0$. In fact on the $w_i=0$ face this row is nonpositive, and on $\ell_i=0$ it is at most $-c_{*i}$. A positive weight on the latter is required.

Every one- and two-index principal minor of $N$ is positive. This follows from the two positive definite diagonal blocks and the opposite signs across the blocks, or directly by the pivot formula. A nonempty positive support of $w$ therefore needs all three indices and a strongly connected graph of negative entries. Otherwise a terminal component of size at most two would have an entrywise nonnegative inverse and strictly negative output there. Also $\det N<0$ is necessary. Indeed all entries of its adjugate are nonnegative by expansion, with positive diagonal. Multiplying $Nw<0$ by it proves the claim even at singularity.

The pivot formula leaves only $J=12,23,123$ with strongly connected negative entries. With no pivot only the outer pair is linked. At a single outer pivot the middle row has no negative exit. At the middle pivot the outer pair has no negative exit to the middle. At the two outer pivots the middle has none. Put
\[
 D=1-a^2-b^2-c^2-2abc>0,\qquad z=a^2+b^2+abc-1<0.
\]
For the full pivot the numerator after multiplying $N$ by $D$ has determinant
\[
 Q_*=(1-a^2)D-(b+ac)^2(1-b^2)=(z-ab-c)(z+ab+c).
\]
For $J=12$ multiplying $N$ by $1-a^2$ gives
\[
 \begin{pmatrix}1&-a&0\\-a&1&-b-ac\\-c-ab&0&D\end{pmatrix}
\]
of determinant $Q_*-b(b+ac)z>Q_*$. The other case interchanges $a,b$. Thus $Q_*<0$ is necessary, giving (22). This is a full split test. The original parallel rule has fewer inequalities.

### Theorem 11 · PROVED · A one-round identity with a nonbalanced core

Take any nonnegative $\nu,\pi$ with $\sum\pi_i=1$. They may be supported on a core with arbitrary outside incidences. Define
\[
 C=L\nu-B^T\pi,\qquad d=B\nu-\mathbf1 .
\]
For every column (21),
\[
 Y-1=\pi^Ts+C^Tt-d^Ty .                                         \tag{23}
\]
This follows by substitution using symmetry of $L$. In particular $C\ge0$ and a forward packing $d\le0$ suffice without a round. More generally assume $C\ge0$. For each $d_i>0$ suppose there is a probability $\theta_i$ and $\lambda_i\ge0$ such that, with $b_i=B(\theta_i-e_i)$,
\[
 C+\lambda_i b_i>0,\qquad h\lambda_i b_i\ge d .                  \tag{24}
\]
Then one original parallel round suffices. Indeed $B^T(t+hy)=(q\sum t_j-1)\mathbf1-s$, so $b_i^T(t+hy)=s_i-\theta_i^Ts$. On $s_i=0$ adding $\lambda_i$ times this nonpositive expression to the right of (23) gives a strictly positive lower bound since $t\ne0$. This contradicts $Y\le1$. All corresponding $y_i=0$ follow simultaneously and (23) excludes strictness. Unlike an exact balanced law, this test allows positive surplus $C$ to absorb adverse predecessor terms.

**An unbounded irregular application.** Put $m=qD+2$ for any integer $D\ge1$. On the core take the cyclic interval of width $D$ with optional arc deletions. Add any positive number of independent suppliers, each sending to exactly the core labels $0,\ldots,D$. They receive only from guards. Guards have no core successors, receive from core label $m-1$ only, and may send to suppliers and have arbitrary legal mutual arcs. Take the arcs from $m-1$ to all guards. A return through the core from a supplier target to $m-1$ requires at least $q$ interval steps, so the construction is legal. Take $\nu=\pi$ uniform on the core, zero outside. Directly,
\[
 \begin{array}{c|cc}
 &d&C\\ \hline
 \text{core}&\le-1/m&\ge q/(hm)\\
 \text{supplier}&h/m&(q/h)(1-(D+1)/m)\\
 \text{guard}&-1&(q/h)(1-(q-1)/m)
 \end{array}
\]
In the core bound use both degrees at most $D$. For each supplier $i$ take $\theta_i=e_0,\ \lambda_i=1/[m(q-1)]$. The vector $b_i$ is nonnegative on the core, at least $q-1$ on suppliers and at least $-q$ on guards. These bounds give (24) since $hq\le m(q-1)$ and $(m-q+1)(q-1)>h$. When every supplier receives from a guard, none has its predecessor set contained in that of any successor. The original simple arc domination argument therefore misses these suppliers. The uniform core is strictly packed and the core has no balanced tight probability, since its column sums are at most $qD+1<m$. This gives a class beyond balanced cores.

**OPEN.** The experiment realizes the signs, the strictness and even the six separate strict faces in larger systems. A genuine survivor of the first batch of original graph tests would have to evade the other forced labels as well. Neither a legal second round nor a universal one-round theorem follows here.

### Theorem 12 · PROVED · Why all 36 substitutions terminate in one round

On the quotient drop the upper coordinate bounds $t\le\mathbf1$ in (21). Call the resulting polytope the uncapped system. Suppose a set of labels $D$ satisfies
\[
 s_i>t_i\quad(i\in D)
\]
throughout the uncapped system, and $y_D=0$ excludes $Y<1$ there. Then the original round suffices after **arbitrary complete substitutions by graphs carrying balanced tight probabilities**, with different graphs at every label.

To prove this, aggregate the input and price by sums within each cell. Average each slack and stationarity equation inside the cell against its balanced law $\nu$. Internally $B\nu=B^T\nu=L\nu=\mathbf1$, and all external terms are constant on the cell. The resulting equations are exactly the uncapped quotient equations, with slacks given by the indicated averages. On a cell of $D$ the exterior contribution to every covering score is $1+s_i-t_i>1$. Every individual slack-zero face in the cell is therefore impossible. One simultaneous batch sets all its prices to zero, and the second quotient hypothesis finishes. Balanced laws compose by multiplying each outer mass by the inner probability, so the statement permits arbitrary depth.

For the eight-label seed use $D=\{1\}$. The exact uncapped bound is $s_1-t_1\ge1/2$. Here is a direct certificate. Order the inequalities as $(1,t,y,s,1-Y)$, and let $E=Lt-B^Ty=0$ with the threshold homogenized when needed. Numbering inequality rows from zero, give rows $10,17,19,20,21,22,24,25$ respective multipliers
\[
 4800,9360,588,588,588,588,2712,3684 .
\]
Add the signed equation multipliers $(5640,-6480,-291,-291,-291,-291,-3108,-192)$. The sum is $3580(2s_1-2t_1-1)$. Equality is attained at $t=y=a/16$ with $a=(4,0,1,1,1,1,4,4)^T$. Directly $16(Y-1)=a^Ts-8y_1$ on the equations. Thus all 36 graphs, including all 30 mixed examples, have a common one-round proof regardless of the triple. No enumeration of their post-batch faces is needed.

The argument also applies to Theorem 11 if in (24) one strengthens the first sign to $C+\lambda_i(b_i-e_i)>0$. On $s_i\le t_i$ add $\lambda_i[b_i^T(t+hy)-t_i]\le0$ in (23) to get a contradiction even without caps. Its supplier family satisfies the stronger sign, since the supplier lower bound $q-1$ loses at most one. This extends the nonbalanced-core proof through the same heterogeneous substitutions.

## 8. Reproduction and scope

Run from the research directory with the existing offline environment.

~~~sh
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn33_trackA_lab.py
~~~

The script imports the existing graph constructors, transport and rational certificate routines read-only. All new searches have fixed seeds. Floating optimization proposes moves, supports and certificates only. Acceptance uses integer or rational identities, including the signs of the cubic and quartic coefficients, exact matrix inverses, primal rays, exclusion multipliers and both sides of zero games. The game census identifies a graph and its reverse with fixed labels. The surgery search enumerates extensions of selected parents, without asserting exhaustive coverage of orders. The exact replay exited 0.

The principal unresolved implication is from an arbitrary strict forward CH failure to a legal strict game. The finite lift resolves a comparable two-law case and supplies a distinct route from unbalanced tight laws. The principal unresolved radius case is a first failure with cyclic global geometry, no sparse support as in Theorem 6 and no applicable local certificate. The packing and conditioning results impose necessary tests on such research directions. They do not establish unrestricted whole-plane closure.

