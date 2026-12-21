# Turn 39 · Track A · Filling prices, active rows and incidence

**PROVED.** The joint game lift admits a subprobability in place of the normalized price. This gives a stronger dual and a simultaneous theorem for every slack support. At a global covering failure both neighborhood inclusion orders are constrained.

**KILLED / PROVED.** The unsigned threshold certificate fails on strongly connected graphs with acyclic outgoing neighborhoods at every cutoff from four on. The threshold inequality itself holds on the entire counterexample family. At every cutoff from five on the radius-$h$ assertion holds on the earlier fixed-shipment obstruction, even with branching and merging in layers.

**BARRIER.** A fractional oriented model passes the zero diagonal, positive inverse, two hyperplane families and all proper threshold tests while retaining the comparison obstruction. Integral arcs give additional transport bounds.

**PROVED / OPEN.** The short-cycle results dispense with clique exclusion and separate exit groups. Regular graphs admit an exact strict-column criterion. A single pair with both faces empty is unnecessary for one-round termination. Unrestricted CH, general game exclusion, all acyclic neighborhoods and universal one-round termination remain open.

## 1. Setup

A legal graph is nonempty, finite, loopless, oriented and has no directed cycle of length at most the integer $q\ge3$. Adjacency $A$ uses tail rows. Write $O_i,I_i,F_i$ for the outgoing, incoming and nonadjacent distinct labels. Use $\mathbf1$ for the ones vector, $J=\mathbf1\mathbf1^T$, and $x(D)=\sum_{j\in D}x_j$. Set
\[
 k=q-1,\quad h=q-2,\quad m_g=qh=k^2-1,\quad
 F=J-I-A-A^T,\quad B=I+qA,\quad K=B-J,\quad L=I+(q/h)F.
\]
Then $hL=qJ-B-B^T$. For $x,b\ge0$ the threshold assertion is
\[
 V_A(x;b)=\|(b\mathbf1-qAx)_+\|^2+(q/h)x^TFx\ge b^2 .
\]
It implies $Q(z)=z^TLz\ge1$ for covers $z\ge0,Bz\ge\mathbf1$, by bounding the clipped residual by $z$. Since $hQ(z)\le qZ^2-2Z$ for $Z=\sum z_i$, it excludes covers of mass below one. Minimum outdegree $r\ge n/q$ would provide such a cover at constant weight $1/(1+qr)$.

The strict game asks for $t,p\ge0$, of masses $T,P$, with
\[
 M\binom t p>0,\qquad M=\begin{pmatrix}I+A-J&kA\\ kA^T&I+A^T-J\end{pmatrix}.
\]
Put $u=t+kp$, $v=p+kt$. The two scores are $Au+t-T\mathbf1$, $A^Tv+p-P\mathbf1$. Complete substitution uses all arcs between cells on a quotient arc and a legal interior in each cell. A short cycle crossing cells would project after contractions to a forbidden short closed walk.

## 2. PROVED · The price normalization can be removed

Fix any set $S$ of labels and write $W=\bar S$. For $x\ge0$, $0\le y\le qx$ put
\[
 \sigma=Bx-\mathbf1,\qquad w=B^Ty-Lx,\qquad
 g=h w-\sigma+k(x-y)_S ,
\]
where a restricted vector is extended by zero. Turn 37's joint lift requires
\[
       \sigma>0,\qquad g>0,\qquad h w_i>(k/q)y_i\ (i\in S),
                       \qquad \sum y=1 .                         \tag{1}
\]

**Theorem 1.** Replace $\sum y=1$ by $\sum y\le1$ in (1). The two tests are equivalent, even at fixed $x$. For sufficiency one may start with $\sigma\ge0$ if all the other displayed vector signs are strict, and increase $x$ slightly. A solution constructs a strict game on a finite legal substitution.

**Filling lemma.** Start at total below one. Let $U=\{i:y_i<qx_i\}$. This is nonempty since $Bx\ge\mathbf1$ implies $q\sum x\ge1$. On $W$ the row $g$ is increasing in every price. On $S$ its change for an increment $\xi$ is $qh A^T\xi-\xi$. The last strict block in (1) is nondecreasing since $h>k/q$. If $U$ contains a directed cycle, increase all its prices equally until a cap or total one is reached. No strict sign decreases. Otherwise take a sink $j$ in the induced $U$ and increase just its price to the next event. During the whole increase, even at the endpoint,
\[
  1+\sigma_j=x_j+qx(O_j)=x_j+y(O_j)\le x_j+1-y_j.
\]
Thus $x_j-y_j\ge\sigma_j\ge0$. If marked, $g_j\ge h w_j+(k-1)\sigma_j>0$ by the last strict block. No other row can lose. Each step finishes or removes a label from $U$. If needed, first scale $x$ up by $1+\epsilon$ to make $\sigma$ strict. This proves the claim.

**Finite realization.** For completeness take $t=y,p=(qx-y)/k$, so $T=1,u=qx,v=(q/k)(x+h y)$. The scaled base margins are $f=Bu-qT\mathbf1=q\sigma$, $R=B^Tv-qP\mathbf1=(q/k)(h w-\sigma)$. Put $D=k(p-t)=q(x-y)$. In a cell of size $N=1+qj$ with uniform inputs and internal steps $1,\ldots,j$ on a circle the scaled scores are $f-D/N,R+D/N$. No walk of at most $q$ steps wraps. Large sizes handle $R>0$. Else the cell is marked, $G=-R\ge0$, $D>G$ and $f>k(G+t)$ by (1), suppressing the index. If $G/D<1/(q+1)$ choose $G/D<1/N<f/D$. For $G>0$ consecutive size ratios from $q+1$ on are at most $k$, and at zero take a large size.

In the remaining case put only second mass $r$ in an earlier singleton sending to a large interval carrying the rest. Choose
\[
                (v+G)/q<r<\min(p,f/k).
\]
Indeed $qp-v=D>G$ and $q(G+t)-(v+G)=kG-(p-t)\ge0$ since $G\ge k(p-t)/(q+1)$. The two internal scaled contributions are $q(u-kr),qr$ at the singleton and tend to $u-kr,v+kr$ below. They exceed the requirements $u-f,v+G$ because $r<p\le v$ and $kr<f$. All sizes can be made finite independently.

### 2.1 PROVED · A signed restriction on the obstructing dual

Failure of (1) is now equivalent to nonnegative $a,b,c$, not all zero, $c$ supported on $S$, satisfying
\[
 \begin{split}
 D&=\mathbf1^T(a-b)\ \boldsymbol{\ge0},\\
 C_x&=B^T(a-b)-hL(b+c)+k b_S\le0,\\
 C_y&=-D\mathbf1+hB(b+c)-k b_S-(k/q)c,\qquad C_x+q C_y\le0 .
 \end{split}                                                     \tag{2}
\]
The extra sign on $D$ is essential. Homogenize the threshold one to $\sum y+\theta$ with $\theta\ge0$. The weighted sum of the three strict blocks is $C_x^Tx+C_y^Ty-D\theta$. Substitute $qx=y+r$, $r\ge0$, and separate the resulting finitely generated cone from the open orthant. A strict input cannot have $y=0$ since then $w\le0$. Hence it can be scaled to threshold one and filled. The sign on $D$ is guaranteed for **some** obstruction if the LP fails.

Consider complementary data
\[
 z>0,\quad Bz=\mathbf1+s,\quad s\ge0,\quad S=\operatorname{supp}s,\quad
 Lz=B^T\mu,\quad\mu\ge0,\quad\mu_S=0,\quad
 Q(z)=\sum\mu=1-\delta<1 .
\]
Put $N=-C_x-q(C_y)_+\ge0$. Without a cap assumption there is an exact balance
\[
 \boxed{\ \delta D+s^Ta+(kz-s)^Tb_S+z^TN+
       (qz-\mu)^T(C_y)_++\mu^T(C_y)_-=0.\ }                    \tag{3}
\]
Indeed $C_x^Tz+C_y^T\mu=\delta D+s^Ta+(kz-s)^Tb_S$ since the $B^T\mu$ terms cancel. Here $v_-=(-v)_+$. Thus a negative contribution is possible only on the actual price excess or marked slack excess. For every $X\ge0$, in particular $X=z+rB^{-1}e_i$ on the protected line or $X=z+h\mu$, the exact expression $-X^TC_x=X^TN+qX^T(C_y)_+$ also holds. The following primal version makes these extra tests constructive.

### 2.2 PROVED · Arbitrary slack support, including propagation past the local cutoff

**Theorem 2.** If $\mu<qz$ and $s_i\le k z_i$ on $S$, the joint lift succeeds. At a global minimum below one it suffices that $\mu\le qz$ and $s_S\le k z_S$. No lower bound on the mass of tight labels, packing hypothesis or bound on $|S|$ is needed.

Take $x=z,y=(1+\epsilon)\mu$ for sufficiently small $\epsilon>0$. Then $w=\epsilon Lz>0$, $g_W>0$, and $g_S=h w_S+kz_S-s_S>0$. The filling lemma applies. At a minimum the cap equality is excluded by §3. In dual terms, under the weak inequalities every term of (3) is nonnegative. When caps are strict, $N=(C_y)_+=0$ and $D=0$. Thus $C_x=0$, while $C_y|_W=h[B(b+c)]_W\le0$. Pairing with $\mu$ gives $(Lz)^T(b+c)=0$, forcing $b=c=0$, then $a=0$.

**General signed test.** Write $X=z+d\ge0$, $\rho=\sum d$, $y=\mu+\xi$, allowing signed $d,\xi$. Require $0\le y\le qX$, $\sum\xi\le\delta$, $s+Bd\ge0$. Put
\[
 P=B^T(h\xi+d)-q\rho\mathbf1 .
\]
Then it suffices that
\[
 P_W>0,\qquad P_i>s_i-k(X_i-y_i),\qquad
 P_i+(Bd)_i>(k/q)y_i\quad(i\in S).                              \tag{4}
\]
These signs follow exactly from $h w=P+Bd$. Thus this test is itself equivalent in feasibility to (1). For $d=r U e_i$, $U=B^{-1}$, one has $Bd=r e_i$, $\rho=r(U^T\mathbf1)_i$, so every endpoint and interior point uses just affine rows. For $d=h\mu$ the input is the reversed column $v=z+h\mu$ and $P=h B^Ty-qh(1-\delta)\mathbf1$. In the other orientation $B^Tv=(q\sum z-1)\mathbf1-s$ and $Lv=q(1-\delta)\mathbf1-B\mu$, by the same identity for $L$. These formulas distinguish moving the input from formally transposing the stationary data.

**Beyond the cap.** Set $r=(\mu-qz)_+$, $c=(qz-\mu)_+$. If there is $\eta\ge0$ on $W$ with $\eta\le c$, $\sum\eta\le\delta+\sum r$, such that
\[
 h B^T(\eta-r)_j>
 \begin{cases}0&j\in W,\\ (s_j-kz_j)_+&j\in S,\end{cases}          \tag{5}
\]
then use $d=0,\xi=\eta-r$ in (4). This permits a loss at an overpriced row if its predecessors pay the closed-score loss. There is no need to spend all the available mass.

**A propagation test.** Suppose $\mu<qz$. Assign nonnegative increments $\xi$ on $W$ of total strictly below $\delta$, strictly within the caps $qz-\mu$ there and positive on $W$. Initialize all marked increments to zero. A marked vertex can be processed if
\[
              k z_i-s_i+qh\,\xi(I_i)>0 .
\]
Assign it any nonnegative increment strictly below that quantity and below $qz_i$, keeping the total at most $\delta$. If all marked vertices can be processed, (4) follows. In fact the marked $g$ is the displayed quantity minus $\xi_i$, and each marked vertex has a tight predecessor because $(Lz)_i>0$. All previously paid lower bounds persist. For a single slack $t$ this gives
\[
       t<kz_i+qh\min\{\delta,\ (qz-\mu)(I_i)\}
\]
by spending on its predecessors first. For multiple slacks the same increment pays all downstream contacts, and prices on previously processed slack labels can themselves pay later rows. These implications are sufficient. Failure of the propagation order alone does not certify (2).

## 3. PROVED · Both neighborhood orders at a covering minimum

Assume failure of $Q$ and minimize first the order, then the cost $m<1$ across all legal graphs and covers at that order. Compact sublevels follow from $Q\ge\|z\|^2$ on the orthant. The input is positive by deletion. The graph is strong by restriction to a terminal component and saturated since every legal arc addition would lower the cost. First variations in slack coordinates give the complementary data of §2 with $\mu=U^TLU(\mathbf1+s)$. Work modulo $d_0=q/\gcd(q,h)>1$ with rational denominators coprime to $d_0$. The matrices $B,U,L,U^TLU$ and every principal block of the last matrix reduce to identity. Solving $\mu_S=0$ gives
\[
 s_S\equiv-\mathbf1,\quad z_S\equiv0,\qquad
 \mu_W\equiv z_W\equiv\mathbf1 \pmod {d_0}.                      \tag{6}
\]
In particular weak price caps are strict here and the input determines the tight set even under cost-neutral rewiring.

**Theorem 3.** On any saturated legal graph and distinct labels $i,j$, the following are equivalent.
\[
 I_i\subseteq I_j
 \quad\Longleftrightarrow\quad O_j\subseteq O_i
 \quad\Longleftrightarrow\quad
 i\to j\text{ lies on no directed }(q+1)\text{-cycle}.           \tag{7}
\]
For example if $O_j\subseteq O_i$, then $j$ cannot send to $i$, and any path from $j$ to $i$ of length at most $q$ would give a closed walk of the same length from $i$ by replacing its first edge. Hence saturation forces $i\to j$, with no return of length $q$. Conversely if $i\to j$ has no such return, any $v\to i$ must send to $j$. A reverse arc gives a triangle, and a gap would imply a path from $j$ to $v$ of length at most $q-1$, impossible after appending $v\to i$. Transposition proves the other implications.

At a global minimum either inclusion forces **$i$ slack**. In particular both collections indexed by the tight vertices are antichains. Write $X=z_i$, $w=z_j$,
\[
 D=I_j\setminus(I_i\cup\{i\}),\qquad E=O_i\setminus(O_j\cup\{j\}).
\]
Delete $i$ and split $j$ into two consecutive duplicates with common exterior incidences, earlier mass $X$, later $w$. All old predecessors of $i$ still have the same target mass, other surviving rows can only gain, and the pair covers. The change is $(2q/h)X[z(E)-z(D)]$. Indeed an exit in $E\setminus D$ becomes a gap, a gap in $D\setminus E$ becomes an entrance, and $E\cap D$ contributes zero. If $X>w$, balancing the pair preserves coverage and saves $(X-w)^2/2$. Thus
\[
 \begin{split}
 s_i-s_j&=X+kw+qz(E),\\
 z(E)-z(D)&\ge h(X-w)_+^2/(4qX),\\
 \mu_j+k\mu_i+q\mu(D)&=w-X+(q/h)[z(E)-z(D)].                   \tag{8}
 \end{split}
\]
The last line subtracts the two stationarity rows. The first line alone forces slack, without any multiplier sign. Every tight arc tail therefore has a shortest allowed return on every exit.

**A stronger restriction for one slack.** If $i$ is the only slack, every exception $j$ in (7) is tight. If $t=s_i\le kX$ then $z_j<X$, and (8) forces $z(E)>z(D)$. In a $K_4$-free graph two adjacent members of $O_i$ cannot both be exceptions since any predecessor of $i$ would complete a four-clique with them and $i$. More generally all exceptional targets are common targets of every predecessor of $i$. Let $J_*$ denote their set. For every probability $\rho$ on $I_i$,
\[
 \mu(J_*)+\rho^T\mu/q\le\sum_j\rho_j[\mu(O_j)+\mu_j/q]
              <m(1-qX)+\frac{t}{2q^2}Q(\rho).                   \tag{9}
\]
Indeed $B^Tv=\gamma\mathbf1-t e_i$, $\gamma=q\sum z-1>0$, and $Q(v)=m(1+qh m)=m\gamma^2-2qmXt$. Compare the reversed cover $(v+t\rho/q)/\gamma$ with $m$. Equality would give another minimizer of rational mass $M'$ regular modulo $d_0$, impossible since $q\gamma M'=q\sum v+t\equiv-1$. Expanding gives (9).

**Exit expansion and the lift.** At a singleton slack remove nonempty $P\subset O_i$ with $qz(P)\le t$. In $G-i$ let $D_P$ be all labels outside $I_i$ not reachable in at most $h$ steps from $O_i\setminus P$, including distance zero. Add arcs from all $D_P$ to $i$. The reach condition excludes every short return. Coverage persists and the change of cost is $(2q/h)X[z(P)-z(D_P)]$. Equality is impossible by (6) since a nonempty $D_P$ would create new slacks. Thus $z(D_P)<z(P)$. In particular every source $j$ of $O_i$ at three has $3z_j>t$. If $a$ such sources exist, $(a-1)t<1-X$ by summing.

For $j\to i$ let $N=I_j\setminus I_i\subset F_i$ and let $P$ be all first steps of length-$q$ paths from $i$ to $j$. By (7) it is nonempty. A path to $N$ of length at most $h$ in $G-i$ starting outside $P$ among the exits would extend through $j$ to a forbidden return or another shortest return starting outside $P$. Hence $N\subseteq D_P$. If $qz(P)\le t$, the modified graph has $I_j\subseteq I_i^{\rm new}$. Deleting $j$ and duplicating $i$ as above costs exactly $-2z_j[kX+z_j+t-qz(P)+qd]/h$, where $d=z((I_i\cup D_P)\setminus(I_j\cup\{j\}))$. Indeed the new row at $j$ is still tight before duplication. Subtract the two gap masses using $z(F_v)=\sum z-z_v-z(O_v)-z(I_v)$ and the two covering rows. This needs no saturation of the modified graph. Consequently
\[
 qX[z(P)-z(N)]\ge z_j[kX+z_j+t-qz(P)] .                         \tag{10}
\]
These restrictions apply together with (3). For example, if $\mu\le qz$ and no strict game is possible on legal lifts, then $t\ge kX+qh\min\{\delta,(qz-\mu)(I_i)\}$. Every source of $O_i$ at three must exceed that lower bound divided by three. Every set of first steps in (10) must either exceed $t/q$ in mass or pay the displayed return cost. If all exits have mass at most $kX/q$ at three, $O_i$ must be cyclic under these hypotheses. The neighborhood equivalence and price comparisons are unconditional at the minimum. The last game implications are conditional on game exclusion.

## 4. KILLED · The raw certificate on strongly connected acyclic neighborhoods

Use the following unsigned test from Turn 37.
\[
 a,b\ge0,\qquad \mathbf1^Ta=q,\qquad F b\ge h A^Ta,\qquad
                          a/q+Ab\le\mathbf1 .                    \tag{11}
\]
Its exact alternative is
\[
 x,y\ge0,\qquad qAx+y\ge\mathbf1,\qquad Fx\le h A^Ty,\qquad
                              Y=\sum y<1.                         \tag{12}
\]
Indeed minimize $Y$ subject to the first two vector inequalities. The dual maximizes $\sum u$ over $u,v\ge0$ with $Fv\ge q A^Tu$, $u+hAv\le\mathbf1$. The primal is feasible and bounded below. At dual value at least one normalize to mass one and take $a=q u,b=h v$. The pairings in (11) also exclude the strict game. For its scores $s,s'$ one has $Fu+s+ks'=qh A^Tt$ with $u=t+kp$, so $x=u/(qT),y=t/T$ give strict vector signs and $Y=1$. Pairing with $a,b$ gives $1<a^Ty/q+b^TFx/h\le Y$.

For the threshold question use a first failing induced graph. Minimize at threshold one, possible by capping inputs at $1/q$. Deleting any zero input would preserve failure. Thus $x>0$ at the minimum, which is interior in the original orthant. Differentiation and pairing with $x$ give
\[
 y=(\mathbf1-qAx)_+,\quad Fx=hA^Ty,\qquad V_A(x;1)=Y<1 .         \tag{13}
\]
The graph is strong by restriction to a terminal component. Thus a certificate on the whole graph alone need not suffice for this argument. One may use different certificates on the possible first supports.

**Theorem 4.** At every $q\ge4$ the following strong legal graph has acyclic outgoing neighborhoods, fails (11), excludes the direct strict game, and satisfies $V_A(x;b)\ge b^2$ on every induced subgraph.

Use two directed cycles $c_0,\ldots,c_q$ and $t_0,\ldots,t_q$ in that order with wraparound. Add $c_0\to t_0$, and exactly these further exits to the first cycle.
\[
 \begin{array}{ll}
 t_j\to c_1,\ldots,c_{j+2} &0\le j\le q-2,\\
 t_{q-1},t_q\to C\setminus\{c_2\}.&
 \end{array}                                                     \tag{14}
\]
A mixed simple cycle leaves the first cycle at $c_0$, and on returning via $t_j\to c_u$ has used $j+2$ steps. For $j\le q-2$ the remaining distance is $q+1-u\ge q-1-j$. Later returns already use at least $q+1$ steps. All outgoing neighborhoods are paths or subsets of a broken cycle with one extra vertex. Only the row at $t_q$ needs care. Its extra vertex $t_0$ receives from $c_0$ and hits only $c_1$ among the retained first-cycle vertices, and $c_1$ has no successor there.

Give mass $1/q$ to each $c$ and zero elsewhere. Put all prices on the $t$-cycle, in order with common denominator $qh$,
\[
                      (h,h-1,\ldots,1,1,1,h).
\]
Every row sees input at least $1/q$, so the actual clipped prices would all be zero. At $t_0$ the gap mass is $h/q$, at $t_j$ for $1\le j\le q-2$ it is $(q-1-j)/q$, and at the last two labels it is $1/q$. Each is paid by the preceding price times $h$. Each $c$ has gap mass $h/q$ and receives price at least $1/q$, using $t_q$ except at $c_2$, which receives from $t_0$. Some inequalities are strict. The total is $[q(q-1)/2+1]/(qh)<1$. Thus (11) fails despite all input caps. Arbitrarily large minimum degree is possible at fixed cutoff by replacing every label with a transitive tournament of any common size. Concentrate input and price on one copy per label, keeping the same total. Internal extra arcs only help the two signs, and every outgoing neighborhood remains acyclic. The threshold conclusion below also passes to these substitutions.

### 4.1 PROVED · Two sets suffice for a direct game dual

In any graph take sets $C,T$ each of size at least $q+1$, satisfying
\[
               |I_j\cap C|\le1,\qquad |O_j\cap T|\le1
                       \quad\text{for every }j.
\]
Put $x,z$ uniform respectively on $C,T$. Both $x+A^Tx+kAz$ and $z+Az+kA^Tx$ are bounded by $(2+k)\mathbf1/(q+1)=\mathbf1$. Thus $M^T(x,z)^T\le0$. The large, unrestricted set of arcs from $T$ to $C$ in (14) never enters either neighbor sum. Take $C$ to be the first cycle and $T$ the second.

For disjoint sets the same proof survives complete substitutions if each $C$ cell admits a probability with all internal incoming masses at most $1/k$ and each $T$ cell admits one with all internal outgoing masses at most $1/k$. Distribute the corresponding mass by those probabilities. At a $C$ cell the internal term in the first block is at most the cell mass since it counts a vertex and its predecessors. In the second block the internal term is $k$ times the incoming mass, again at most the cell mass. The $T$ cells interchange the two arguments, and no internal mass is used elsewhere. Each external contribution is at most $(1+k)/(q+1)$. In particular one can use a sink in every first transitive cell and a source in every second transitive cell. This proves direct exclusion even for the unbounded minimum degree examples defeating (11).

### 4.2 PROVED · Active rows and a signed kernel

Choose the positive minimizer in (13) with fewest positive slacks $s=(qAx-\mathbf1)_+$. Write $R=\{j:s_j=0\}$. Necessarily
\[
                  (q/h)F+q^2 A_R^TA_R\succ0 .                    \tag{15}
\]
Indeed minimize $\|\mathbf1+s-qAx\|^2+(q/h)x^TFx$ jointly for $x,s\ge0$. On the free coordinates $x,s_{\bar R}$ the quadratic part is positive semidefinite by two-sided variations. A null line could be followed at constant value until an input vanishes or a positive slack disappears, both impossible. Eliminating the free slacks gives (15).

There are three useful exclusions of unrestricted order.

* If $O_j$ contains two disjoint nonempty outgoing rows $O_r,O_s$, then $q x(O_j)\ge2-y_r-y_s>1$. Hence $j\notin R$. If all predecessors of a label are so excluded, (13) is impossible. Every label in a nontrivial strong legal graph has a gap, since otherwise there is no way from its successors to its predecessors without a triangle.
* On any underlying clique $D$, the columns of $A_R$ indexed by $D$ must be independent, since $F[D,D]=0$ and (15) holds. This rule uses a signed combination of columns, and zero residuals at exactly tight scores are retained in $R$.
* No proper nonsingleton set can have identical exterior predecessor sets in a first failure. Keep one member with maximum exterior exit mass $a$, move all set mass to it, and erase the others. Exterior residuals do not change. Cross-gap cost cannot increase because exterior predecessor mass is common. The original internal cost including the set's rows is at least $(1-qa)_+^2$ by proper validity at that threshold. This pays the surviving row.

**Proof of the threshold part of Theorem 4.** A strong induced failure on just one cycle is impossible. A directed $(q+1)$-cycle passes (11) with $a=b=q\mathbf1/(q+1)$ and a path has a sink. A mixed strong support consists of $c_0$, a suffix $c_r,\ldots,c_q$ with $1\le r\le q+1$, and a prefix $t_0,\ldots,t_j$ with $0\le j\le q$. This follows by following successors on the first cycle and predecessors on the second. The empty suffix means $r=q+1$. Write $m=j+2-r$, necessarily nonnegative since the first surviving first-cycle label must be reached.

If $m\ge3$ then $t_{j-1}$ contains two disjoint outgoing rows, whereas it is the only predecessor of $t_j$. For $j\le q-1$ take the singleton exits from $c_r,c_{r+1}$, since $r+2\le j+1$. For $j=q$ and $r\le q-1$ take the exits from $c_{q-1},c_q$. This rules out the support.

For $m=0$ what remains is a directed $(q+1)$-cycle. For $m=1$ the pair $t_j,c_r$ has identical exterior predecessors, using $c_{q+1}=c_0$ when the suffix is empty. The common exterior predecessor is $t_{j-1}$ or $c_0$ when $j=0$. For $m=2$ put $r=j$, so $j\ge1$. The clique $t_{j-1},t_j,c_j$ has the column relation
\[
             A_R[:,c_j]=A_R[:,t_{j-1}]+A_R[:,t_j].
\]
Indeed $t_j$ is excluded from $R$ because its row contains the two singleton exits of $c_j,c_{j+1}$, interpreting the next label cyclically when $j=q$ (then $O_{c_0}=\{t_0\}$). The other predecessors of $c_j$ are $t_{j-1}$ and $t_{j-2}$, using $c_0$ for $t_{-1}$. These are exactly the two single predecessors on the right. This contradicts (15).

For complete substitutions, apply the internal threshold assertions at $(b-q(A_{\rm out}X)_j)_+$ where $X$ lists the cell masses, then add the cross-gap term and use the outer assertion. Arc deletion only increases $V$. This proves an unrestricted class where the raw certificate fails and the stronger tests settle the threshold.

**Control at three.** The zero-based masks of Relax14 are
$(7686,15884,15896,16176,16224,16321,16259,16135,2561,1024,10240,4096,8704,256)$.
A witness for (12) has $6x=(0,0,0,0,0,0,0,0,2,1,2,1,2,1)$ and $6y=2e_4+2e_7$. There is strict slack in the gap inequalities and a positive price on an overcovered row. No input exceeds $1/3$. This example is separate from the acyclic-neighborhood family (14).

## 5. PROVED · Radius $h$ on branching and merging layers

For probabilities $x$ and prices $v\ge0$ the radius assertion $D_{q,h}\ge0$ means
\[
 \left(\sum_i x_i\min_{d(i,j)\le h}(Ax+v)_j\right)^2
       \le \|v\|^2+x^TFx/(qh),
\]
including holds. It implies $V$ by scaling and taking $v=(b\mathbf1-qAx)_+/q$. It also gives a price-independent adaptive shipment, as shown below.

**Theorem 5.** Let $q\ge5$. Take three hubs $a,B_*,i$, edges $B_*\to a,i\to a$, and two collections of layered graphs, first from $a$ to $B_*$, second from $B_*$ to $i$. Each has length at least $q$, with disjoint interior layers shared with no other graph. Allow arbitrary subsets of all consecutive forward joins, with no other interior arcs. Send $i$ to every first interior, and every second interior to $a$. There are no further edges. Every such graph satisfies $D_{q,h}\ge0$, and (11) holds on every induced subgraph. This includes the fixed-shipment obstruction with one path of length $q$ on each side. All outgoing neighborhoods are acyclic. A cycle must traverse $B_*$ and either a complete first or complete second route, hence is legal.

### 5.1 Move test and the acyclic base

Write $y=qv$, $\ell_i=\min_{d(i,j)\le h}(qAx+y)_j$, $W=\sum x_i\ell_i$. A violation gives a negative minimum at some fixed $b>0$ of
\[
       (q/h)x^TFx+\|y\|^2-2bW+b^2 .
\]
Take an induced-minimal failing support. A minimum exists by coercivity on prices and compactness on inputs. A zero input would allow deletion since remaining balls only shrink. One may minimize over real prices, as clipping negatives cannot hurt. The expression is the maximum over deterministic choices of a destination per row of smooth quadratics. At a minimum a convex combination of the active gradients vanishes on the simplex tangent space and price space, by separation. Otherwise a common strict descent direction would lower the maximum. Multiply the row probabilities of this mixture by $x_i$ to obtain a move law $f$ with destination marginal $Y$. Then $y=bY$ and, with $K_b$ indexed by allowed moves,
\[
 (K_b)_{ij,rl}=(q/h)F_{ir}-qb(A_{jr}+A_{li})+b^2(1-[j=l]),
 \qquad K_b f\le\gamma\mathbf1,\quad f^TK_b f=\gamma<0.          \tag{16}
\]
Indeed half the input gradient is constant, $(q/h)(Fx)_i-b(\ell_i+q(A^TY)_i)$. Adding $b^2$ gives the used-move rows, other rows only decrease them. Averaging gives exactly the objective. Consequently a test move law of marginals $w,\eta$ excludes failure if
\[
 qh(\eta(I_r)+w(O_j))^2\le4w(F_r)(1-\eta_j)
                   \quad\text{for every move }r\leadsto j.       \tag{17}
\]
This is the quadratic discriminant giving nonnegative output against (16), impossible by symmetry. For $b\ge q$ the uniform holds already have nonnegative output since $I_r,O_j$ are disjoint and omit $r$ by girth. Thus minimize jointly on $0\le b\le q$ to obtain $b=W>0$, $(q/h)x^TFx+\|y\|^2<b^2$. In particular at any source $r$,
\[
                  \ell_r>b+q x(F_r)/(hb).                       \tag{18}
\]

Uniform holds on an induced cycle of length $l\ge q+1$ pass (17) if every outside vertex has at most one contact each way with the cycle. Indeed $w(F_r)\ge(l-3)/l$ and $(l-1)(l-3)\ge qh$.

For a DAG call each move's starting vertex its root, whether or not it is a source. Let $a_0$ be the input mass of roots unable to reach a sink within $h$ steps, $M_0$ the largest $Y$ at a sink and $P_0=1-(1-a_0)M_0$. Then $M_0\le1-a_0$ and $a_0>0$, since otherwise $b=W\le bM_0$ would give $\|y\|\ge b$. From each such root follow the latest successor in a topological ordering. The first $h+1$ tails are nonsinks with disjoint exits in successive intervals, the last $h$ exit sets in forward gaps of the root. Their prices total at most $(1-M_0)b$. If $u_j$ denotes mass after the root $j$ and $g_j$ its forward gap mass, summation gives
\[
 (h+1)\ell_j\le q u_j+(1-M_0)b,\qquad h\ell_j\le qg_j+(1-M_0)b.
\]
Weight by $x_j$, using the upper bound $a_0(1-a_0)+a_0^2/2$ on the selected sum of $x_j u_j$ and $2\sum x_j g_j=x^TFx$. The other roots pay at most $bM_0$. Hence
\[
 b[(h+1)P_0-a_0(1-M_0)]\le qa_0(2-a_0)/2,\quad
 (q/h)x^TFx\ge(2b/h)[hP_0-a_0(1-M_0)] .
\]
Since $a_0(1-M_0)\le P_0$ and $P_0^2-a_0(2-a_0)(1-M_0^2)=(1-a_0-M_0)^2$, we obtain
$b(1-M_0^2)\le qP_0/(2h)\le2(h-1)P_0/h$. The gap bound and $\|y\|\ge bM_0$ contradict failure.

### 5.2 A complete second route

Work on the putative first induced failure. If $i$ is absent, any cycle supplies a complete first route and $B_*\to a$ giving a cycle with at most one outside contact each way per label. If $a$ is absent use a complete second route and $i\to v\to B_*$ through a last first-layer vertex. In either case (17) applies. A cycle requires $B_*$. Assume all hubs present.

Suppose a complete second route survives, with positions $B_0=B_*,B_1,\ldots,B_d=i$. Put test mass $1/(q+1)$ at positions $0,\ldots,h-1$ and $3/[2(q+1)]$ at $h,h+1$. This gives the test root probability $w$. All its labels send to $a$. Use destination law $\eta$ uniform on positions $0,\ldots,h-1$ of a surviving first prefix beginning at $a$, or concentrate at a sink reached along such a prefix if no prefix that long exists. The product coupling is supported on radius-$h$ moves.

If $w(O_j)>0$ then $\eta_j=0$. At $r=a$ both terms on the left of (17) vanish since no first route reaches $B_*$ in $h+1$ steps. If $\eta(I_r)>0$, $r$ is in a first layer at position $t\le h$, $w(F_r)=1$, $\eta(I_r)\le1/h$. In $h+1$ steps from there a hit on the selected second route can reach at most position $t-1$, so $w(O_j)\le1/(q+1)$. Use $q(2q-1)^2\le4h(q+1)^2$ when this term is positive and $q\le4(h-1)$ otherwise. For all remaining $r\ne a$, the closed neighbors meet at most three consecutive charged positions with at most two heavy ones. Thus $w(F_r)\ge(q-3)/(q+1)$, $\eta(I_r)=0$, $w(O_j)\le3/[2(q+1)]$. Use $9qh\le16(q-3)(q+1)$. All three polynomial signs follow by expansion in $h-3\ge0$.

### 5.3 Broken second routes and a general source exclusion

If all second routes are broken, cyclicity forces a complete first route. If $i$ has a predecessor, follow a surviving second suffix backwards to a source $r$. Its exits are in the next layer and at $a$. The first $h$ tails of a complete first route are reachable from $r$ with disjoint exit sets in $F_r$. Thus $h\ell_r\le qg+b$ for $g=x(F_r)$. By (18), $(h-1)b<qg(1-1/b)\le q(1-1/b)$, contrary to $q\le4(h-1)$.

It remains that $i$ is a source. Use the last $q$ tails $u_1,\ldots,u_q$ of a surviving first route ending at $B_*$. They are reachable in one step from $i$. Their exit groups $T_j$ are disjoint and nonempty with no adjacency between nonconsecutive groups. The last group $\{B_*\}$ is in $F_i$. If the first tail is $a$, its group may include starts of other routes, which preserves these properties. The following argument works for **any** source with $q$ reachable tails having these exit-group properties.

Write $L_*=\ell_i/b=1+t$, $m=Y_{u_q}$, $p=Y_{u_1}$, $s=\sum Y_{u_j}\le1$, $\rho=\sum Y_{u_j}^2$. Then
\[
 qx(T_j)\ge b(L_*-Y_{u_j}),\quad 1/b\ge L_*-s/q,\qquad
 ht>q x(T_q)/b^2\ge(L_*-m)(L_*-1/q).
\]
For $d=1-m$, expansion gives $(h-1+1/q)t>(1-1/q)d$, so $t>d/h$. Substituting again gives $ht>d+(1-1/q)t-d/q+dt+t^2>d+d^2/h$.

Lower-bound products across nonconsecutive groups by their mass bounds. Subtracting the consecutive products via $2uv\le u^2+v^2$ gives
\[
\begin{split}
 0&>q^2 x^TFx/b^2+qh(\|Y\|^2-1)\\
 &\ge(qL_*-s)^2-3\sum_j(L_*-Y_{u_j})^2
               +(L_*-p)^2+(L_*-m)^2+qh(\rho-1).
\end{split}                                                       \tag{19}
\]
Set $r=s-m$, $Q_0=qh-3$, $D=h^2+3h-2$. Expand the last expression to
\[
 h(h+1)L_*^2-2(h-1)L_*s-2L_*(p+m)+s^2-qh+Q_0\rho+p^2+m^2.
\]
Use $\rho\ge m^2+r^2/(h+1)+(h+1)(p-r/(h+1))^2/h$, discard $p^2$, then minimize freely first at $p=(r+hL_*/Q_0)/(h+1)$ and next at $r=(h^2 L_*-(h+1)m)/D$. The lower bound becomes $A L_*^2-2V m L_*+C m^2-qh$, where
\[
 A=h(h+1)-\frac h{(h+1)Q_0}-\frac{h^4}{(h+1)D},
 \quad V=h-h^2/D,\quad C=qh-1-(h+1)/D .
\]
Here $A-h^2=\frac h{h+1}[(4h^2+h-2)/D-1/Q_0]\ge(3/4)(13/6-1/12)>3/2$, $V\le h-1/2$ and $C\ge qh-5/4$. The resulting lower form increases for $L_*\ge1$. Substitute $1+d/h+d^2/h^2$, bound its square below by $1+2d/h+3d^2/h^2$ and the linear factor in the negative term above by $1+(1/h+1/h^2)d$. This gives $M-Nm+Pm^2$ with
\[
 M=9/2+3/h+9/(2h^2),\quad N=4h+7+4/h+8/h^2,\quad
 P=h^2+2h+15/4+1/h+7/(2h^2).
\]
Finally $4MP-N^2=2h^2-8h+57/2-21/h+29/(2h^2)-4/h^3-1/h^4>0$, as seen after multiplying by $2h^4$ and expanding in $h-3$. This contradicts (19).

### 5.4 The linear certificate and actual adaptive shipment

For (11) a sink suffices with $a=q e_{\rm sink},b=0$. At a source $r$ choose a sink $j$ of its nonempty outgoing neighborhood and set $a=q e_j,b=qh e_r$ since $O_j\subseteq F_r$. The sparse cycles above admit $a=(q/l)\mathbf1_C,b=(1-1/l)\mathbf1_C$. With all hubs and complete routes of both types use as $a$ the indicator of the first $q$ first-route tails and as $b$ the indicator of second positions $2,\ldots,q-1$. The former have disjoint exit sets, all gaps to the latter. The latter have disjoint predecessor sets avoiding the chosen tails. If the first route cannot be completed, following a branch from $a$ ends at a sink. If the second cannot be completed then $i$ or a predecessor along a suffix is a source. This proves the assertion on all induced subgraphs.

For an actual price-independent shipment at input $x$ let $c=Ax$, $C=x^TFx/(qh)$. Minimize $(p^Tc)^2+C\|p\|^2$ over destination marginals $p$ of transports with row sums $x$ supported on the radius balls. The minimum is at most $C$. Indeed at a larger minimum $a=p^Tc>0$ and first variation makes $p$ minimize the linear cost $c+Cp/a$. The radius inequality at that price would give $[(a^2+C\|p\|^2)/a]^2\le C+C^2\|p\|^2/a^2$, a contradiction. Conversely a marginal passing this quadratic bound pays every price by Cauchy. Thus the minimizing transport supplies the requested adaptive rule even when all fixed linear shipments fail.

## 6. PROVED / BARRIER · Integral transport costs and a fractional countermodel

In this section take a least weighted failure $Kx>0,x\ge0$. It has positive inputs by deletion. A kernel direction or a negative entry of an inverse column would allow movement to a zero without losing strictness. Thus $H=K^{-1}\ge0$. Write
\[
 e=(1+\mathbf1^TH\mathbf1)^{-1},\quad p=eH\mathbf1,\quad
 \lambda=eH^T\mathbf1,\quad \Delta=p-\lambda,\qquad D=\|\Delta\|_1/2.
\]
Then $p,\lambda>0$, their masses equal $1-e$, and $Kp=K^T\lambda=e\mathbf1$. The equal-order branch also assumes the threshold assertions on all proper induced graphs in both orientations. The graph is strong by restriction to a terminal component.

### 6.1 PROVED · Comparison pays a separate incidence charge

The comparison obstruction consists of probabilities $x,z$ with
\[
       U=K^Tx,\qquad V=Kz,\qquad U+kV\le0,\quad kU+V\le0.         \tag{20}
\]
It is the alternative to $\min K u+\min K^Tv>0$ for $u=t+kr,v=r+kt$, $t,r\ge0$. Separate all pairwise sums and take the two marginals, or conversely couple the probabilities by their product.

For any $c,d>0$ put $P=(cp-kd\lambda)_+$, $Q=(d\lambda-kcp)_+$. Necessarily
\[
 \boxed{\ k(c+d)e+z^TB^TP+x^TBQ\le\mathbf1^T(P+Q).\ }            \tag{21}
\]
Indeed $k(cp_i U_i+d\lambda_i V_i)\le-P_i V_i-Q_i U_i$. On each extreme ratio this reduces to one of (20), and in the middle to a nonnegative combination. Sum and use $p^TU=\lambda^TV=e$. Both extreme ratio sets for $c=d=1$ need not individually be inferred from (21). Independently, with $a=-(U+kV),b=-(kU+V)$, the identities $p^T(a-kb)=\lambda^T(b-ka)=m_g e$ force the maximum divided by the minimum of $p_i/\lambda_i$ to exceed $k^2$.

Since $U,V\ge-\mathbf1$, (20) gives $B^Tx,Bz\le(q/k)\mathbf1$. On a graph, the unit arcs and nonzero degrees force $x_i,z_i\le1/k$ everywhere. Each charge on the left in (21) is therefore at least the mean of the $k$ smallest entries of its cost vector. One can retain the full respective closed-score constraints in two independent minimizations. At $c=d=1$ the right side equals
\[
 2D-\sum_i\min(|\Delta_i|,h\min(p_i,\lambda_i)).
\]
This strictly strengthens $D>ke$ when the discrepancy is nonzero. The arc caps use integrality. In particular each unit arc also has the pair-support value $(e_i+e_j)^TK(e_i+e_j)=h$, whereas a gap has value $-2$.

### 6.2 PROVED · A directed transport test for the direct game

In the equal-order branch define costs
\[
 \mathcal C_{ij}=\begin{cases}
 0&i=j,\\
 1&i\to j,\\
 2-1/q&d(i,j)=2,\\
 2&\text{otherwise}.
 \end{cases}
\]
If the strict game fails, for **every** $c,d\ge\mathbf1$ and nonnegative transport $\pi$ with marginals $Hc,H^Td$,
\[
                         \langle\pi,\mathcal C\rangle>k .         \tag{22}
\]
Thus feasibility of the opposite weak inequality in those variables is a single sufficient LP for the direct game. Taking $c=d=\mathbf1$, match the common part diagonally and transport $\Delta_+$ to $\Delta_-$, scaling everything by $1/e$. If masses $W_1,W_2$ in the unscaled discrepancy move at distances one and two, failure requires
\[
                 2D-W_1-W_2/q>ke .
\]
This recovers the $D>e$ obstruction at three, improves it from four on and gives $D>ke$ if all discrepancy can travel on arcs.

**Proof.** First $M$ is nonsingular. Set $\alpha=k/h$, $C=J-I$, $M_H=I-J/(n-1)-\alpha(H+H^T)$. The ordinary threshold excess $\|b\mathbf1-qAz\|^2+(q/h)z^TFz-b^2$ minimized over signed $b$ has matrix $L_0=K^TM_HK$, by expanding with $b-\sum z$ as scalar. This form is nonnegative on coordinate hyperplanes. To see this for signed $z$ with a zero, choose simultaneous sign with $b\ge0$, and use a positive threshold minimizer $x_*$ at threshold one. Its residual $y_*$ satisfies (13), with value $1-\delta_*<1$ since $p$ has negative excess. Take $\rho=\max_i(-z_i/(x_*)_i)_+$. Then $z+\rho x_*$ is nonnegative with a zero. At threshold $b+\rho$ its clipped excess is nonnegative by deletion. The translated clipped residuals are bounded in square by $(\rho y_*+b\mathbf1-qAz)^2$ coordinatewise. The mixed weight terms cancel by (13), giving original ordinary excess at least $\delta_*(\rho^2+2\rho b)$. Thus the hyperplanes are nonnegative. The negative direction $H\mathbf1$ for $L_0$ then excludes a kernel, since one could add a multiple of a nonzero kernel vector to that direction to zero a coordinate. Consequently $M_H$ is nonsingular. A game kernel with transformed inputs $U,V$ would satisfy $KU=-\alpha C(U-V)$ and $K^TV=\alpha C(U-V)$, hence $M_H C(U-V)=0$ using $C^{-1}=J/(n-1)-I$. This forces both inputs zero.

Now separate the game to get $x,y\ge0$, masses $X+Y=1$, $M^T(x,y)^T=-(u,v)^T\le0$. At least one slack is nonzero. Put $r=(Y-X)\mathbf1+(I+A^T)x-(I+A)y$. Expansion gives $K^Tx=r-v$, $Ky=-r-u$, so
\[
 r^T(Hc-H^Td)=x^Tc+y^Td+v^THc+u^TH^Td>1 .
\]
The dual rows give $x_i+x(I_i)+k y(O_i)\le X$ and $y_i+y(O_i)+k x(I_i)\le Y$. Hence $x(I_i)\le Y/k$ and $y(O_i)\le X/k$. Testing any outgoing arc and any incoming arc also gives $x_i\le Y/k,y_i\le X/k$. Thus $r_i-r_j\le2/k$. On $i\to j$ the singleton terms $x_i,y_j$ are canceled by the opposite neighbor sums, leaving at most $1/k$. On $i\to a\to j$ the rows at $a$ give $x_i+k y_j\le X$ and $y_j+k x_i\le Y$. Hence $x_i+y_j\le1/q$ and $r_i-r_j\le1/k+1/q$. Integrate all these bounds against $\pi$ to obtain (22).

### 6.3 KILLED · Zero diagonal and fractional orientation do not remove (20)

Here is an exact oriented model at three. Specify $N=3A$ by the following **integer entries of $1000N$**, with all unlisted entries zero.

| Arcs | Entry |
|---|---:|
| $0\to1\to2\to3\to0$ | 2999 |
| $4\to0,\ 3\to4,\ 5\to2,\ 1\to5$ | 3000 |
| $4\to1,\ 0\to5$ | 1067 |
| $2\to4,\ 5\to3$ | 1056 |
| $4\to5$ | 600 |

Thus $A_{ii}=0$, $0\le A_{ij}\le1$, $A_{ij}A_{ji}=0$. The support contains $1\to2\to4\to1$, so girth and integrality are both absent. The permutation $(0\,1)(2\,3)(4\,5)$ conjugates to the transpose. The following are exact rational certificates, with the complete reproducer in the lab.

* $H=(I+N-J)^{-1}>0$, $H_{4*}>2H_{5*}$ and $H_{*5}>2H_{*4}$. Normalize $H^T(e_4-2e_5)$ and $H(e_5-2e_4)$ by their equal positive masses. Equation (20) holds with the outputs negative multiples of $e_4,e_5$ respectively.
* $G=3(J-I)-N-N^T$ is nonnegative. In each orientation $L_0=N^TN+G-(N^T\mathbf1)(N^T\mathbf1)^T/5$ has negative determinant, every one-coordinate deletion positive definite by leading principal minors, and $-L_0^{-1}>0$. The congruences $L_0=K^TM_HK$ and the reversed identity give five positive and one negative eigenvalue for $M_H$ and positivity on all row and column hyperplanes of $H$.
* The full $p$ has $Bp=\mathbf1$, $\sum p<1$, $Q(p)<1$. The actual direct game succeeds since $M^{-1}\mathbf1>0$.
* The clipped threshold assertion holds on **every proper induced support in both orientations**. For a reproducible finite proof take any proper set $D$ of size at least two, $T\subseteq D$, and form
\[
 R=G[D,D]+N[T,D]^TN[T,D],\qquad z=R^{-1}N[T,D]^T\mathbf1
\]
when $R\succ0$. Keep $z>0$ and residuals $\mathbf1-N[D,D]z$ nonnegative on $T$, negative off $T$. The smallest retained cost over both orientations is
\[
 \frac{51841668443785809118082125918}{51840463397318029836574221511}>1.
\]
This exhausts any possible first proper failure by (15), which uses only the quadratic and nonnegativity of the gap costs. A finite cap exists by using the reciprocal of the smallest positive $N$ entry. Singletons pay one at threshold one. For every retained candidate the lab checks the cost directly and by summing the clipped residuals.

There is a continuum of models. Decreasing the positive entries sufficiently little preserves all proper threshold assertions by monotonicity and all strict signs by continuity. Without the symmetry use $\tau=(r_4+2l_4)/(l_5+2r_5)$ where $r=H\mathbf1,l=H^T\mathbf1$. The inequalities $H_{4*}>2\tau H_{5*}$ and $\tau H_{*5}>2H_{*4}$ persist, and the inputs with $e_5$ replaced by $\tau e_5$ again have equal masses. Thus the zero diagonal alone cannot settle comparison. **OPEN** whether girth alone suffices for fractional orientation or the full graph hypotheses exclude (20).

## 7. PROVED / BARRIER · Cyclic predecessors with no clique assumption

Here $q=3$, $O_i=C$ is an induced directed cycle of length $\ell=4$ or $5$, $I_*=I_i$ and $D=F_i$. No member of $C$ can send to $I_*$. If $I_*=\varnothing$ the reverse score at $i$ precludes the game.

### 7.1 PROVED · Optimized sparse dual under proper CH

Use a probability $\beta$ on $I_*$ satisfying $B[I_*]\beta\le\mathbf1$. With tail rows this is the **forward** matrix for bounding $\beta(O_j)$. The transposed packing controls incoming mass instead. Separation supplies the required law from absence of a strict weighted CH witness in the reversed predecessor graph, automatic under proper covering or threshold validity in both orientations. Indeed infeasibility gives a probability $\lambda$ with $K[I_*]^T\lambda>0$. The local bound used below is $\beta(O_j)\le(1-\beta_j)/3\le1/3$.

Let $b_f=|C\cap I_f|\le B_0$, where $B_0=2$ for either cycle or $3$ for a pentagon. A sufficient test for **no direct strict game** is
\[
 \boxed{\quad \beta(O_f)\le
       \frac{8(\ell-1)+6(B_0-b_f)}{27B_0}\quad(f\in D).\quad}     \tag{23}
\]
There is no bound on $O_f\cap C$ or on contacts from $I_*$ to $C$. The thresholds at the maximum parent count are $4/9,16/27,32/81$ for $(4,2),(5,2),(5,3)$ respectively.

Use $x=\mathbf1_C/\ell+d e_i$, $z=e e_i+a\beta$ in $M^T(x,z)^T\le0$. Put
\[
 a=9 B_0/(4\ell),\quad d=(1-4/\ell)/3+4a/9,\quad
 e=2(\ell-1)/(3\ell)-a/9.
\]
The rows ask for $x+A^Tx+2Az\le(1+d)\mathbf1$ and $z+Az+2A^Tx\le(e+a)\mathbf1$. At $i$ they are immediate. At $C$ and $I_*$ the nontrivial tests are $2/\ell+2d\le e+a$ and $2e+2a/3\le1+d$, both tight. At $f$ the upper bound is the smaller of $(1+d-b_f/\ell)/(2a)$ and $1+(e-2b_f/\ell)/a$. They agree at $b_f=B_0$ and the first is smaller below it. This proves (23). For this ansatz using only the uniform $1/3$ bound, the displayed $d,e$ simultaneously maximize both for fixed $a$. At $b=B_0$ the first decreases and the second increases with $a$ since $B_0>(\ell-1)/3$. Thus the worst-parent threshold is sharp for that optimization.

**KILLED · Half contacts alone for this support of the dual.** Take directed cycles $D',C$ both of length $\ell$, all $D'\to i\to C$, and for every $B_0$-subset $P$ of $C$ insert $P\to f_P\to D'$ with complete indicated joins. No other arcs are used. All crossing cycles need at least four steps. Allow even nonuniform weights of total one on $C$ in $x$, with $x_i=d,z_i=e,z(D')=a$ and no other support. Averaging over subsets yields $e\ge2B_0/\ell$ and $2a\le1+d-B_0/\ell$. The predecessor and cycle rows give $2e\le1+d$, $2/\ell+2d\le e+a$. Thus
\[
             4B_0/\ell-1\le d\le1-2/\ell-B_0/(2\ell),
\]
impossible in all three cases. With zero cycle mass the corresponding homogeneous bounds force zero weights. At half contacts ($B_0=2$) this graph does admit a full dual, $x=\mathbf1_C/\ell$, $z=\mathbf1_C/(2\ell)+e_i/2$, by the same row tests. The obstruction is to the restricted support.

### 7.2 PROVED · Removing the separate groups of exits

Call a cycle vertex a nonparent if it has no exit to $D$. In a first induced threshold failure the following configurations are impossible, with completely arbitrary predecessor graph.

* Two consecutive nonparents, with **all** exterior contacts otherwise arbitrary.
* Two nonparents and no arc from $D$ to $C$, with arbitrary overlap of cycle exit sets, arbitrary arcs within $D$ and arbitrary links with $I_*$ subject to legality.

More generally only the particular proper subgraphs used below need their threshold assertions. Let $J(s)=(1-3s)_+^2$, $H(s)=1-(1-s)_+^2$. Then $J(t)+6st\ge H(s)$ by minimization in $t$, $J(s)+H(s)\ge1/2$ by completing a square, and $H(s+t)+2st\ge H(s)+H(t)$ by the $2$-Lipschitz derivative of $H$.

For consecutive nonparents $r,a$ followed by $b$, their rows give $J(x_a)+J(x_b)$. Every exit of $b$ is a gap to $a$ by triangle exclusion and $O_a=\{b\}$. The row at $b$ and these gaps give $H(x_a)$. Every exterior exit from $O_b$ is a gap to $b$, so the proper threshold on $O_b$ at $(1-3x(F_b))_+$ and the gaps to $b$ give $H(x_b)$. The two charges are disjoint. This finishes by the two half bounds.

Otherwise take isolated nonparents $r,s$ with nonadjacent successors $a,b$. Their rows give $J(x_a)+J(x_b)$. For $j=a,b$ let $S_j=O_j\cap D$, nonempty, and let $T_j$ be all exits from $S_j$ outside $S_j$. With no return to $C$ these are gaps to $j$ in $I_*\cup D$ by triangle exclusion. Write $M_j=x(T_j)$. The rows and internal gaps of the **union** $S_a\cup S_b$ pay at least $J(M_j)$ for each $j$ by the separate proper assertions at the shifted thresholds. Use only their maximum $J(\min M_j)$. The gaps from $j$ to $T_j$ supply at least $6(x_a+x_b)\min M_j$. Together this gives $H(x_a+x_b)$. The separate gap between $a,b$ supplies $6x_ax_b$, enough to reach $H(x_a)+H(x_b)$. This argument allows $S_a=S_b$ and unrestricted intersections of their exit sets. It also works with reverse contacts whenever the two chosen $T_j$ still consist of gaps to $j$ and avoid the other target, with $S_a,S_b$ as above.

Thus up to two or three global cycle parents respectively are allowed, with no partition of the exterior. **OPEN** whether the separate per-gap half-contact bound with completely arbitrary contacts suffices.

## 8. PROVED · Symmetry and one-round conditioning

The weak relaxation has
\[
 0\le t\le\mathbf1,\quad y\ge0,\quad Y=\sum y\le1,\quad
 s=Bt-\mathbf1\ge0,\qquad Lt=B^Ty.                              \tag{24}
\]
A strict column has $Y<1$. An original parallel round tests $s_i=0$ and $y_i=0$ separately at every vertex in this weak system. Each empty face forces the other partner to zero. Impose all forced equations together, then test strictness. A strict column with every face weakly feasible stalls permanently under this rule. A strict column remaining after the first batch would also be a one-round survivor, even if a second batch could kill it. A full split intersects the convex hulls of the two faces for every pair and therefore retains every original implication.

### 8.1 PROVED · Vertex transitivity cannot supply a strict column

For any graph with both degrees equal to $d$, in any cutoff, set $b=1+qd$, $l=1+(q/h)(n-1-2d)$. Summation gives
\[
                   Y=(l/b)\sum t_i\ \ge nl/b^2 .
\]
Equality holds with $t=\mathbf1/b,\ y=l\mathbf1/b^2$, feasible when $nl\le b^2$. Since $h(nl-b^2)=(n-b)(qn+hb)$ by expansion, strict feasibility is **equivalent to $n<1+qd$**. In that event the displayed $t$ is already a deficient cover. Thus a general theorem for regular legal graphs would require the corresponding regular CH assertion.

Here is a self-contained order argument for vertex-transitive graphs, following the boundary method of Track C Turn 28. Induct on order, the case $d=0$ immediate. Use closed forward neighborhoods $N(S)$ and minimize $|N(S)|-|S|$ over nonempty sets with $N(S)$ proper. The exterior is a candidate in reverse with boundary at most the original, hence the two minima agree, say $\kappa$. Choose a smallest minimizing set over both orientations, of size $a$, working in its orientation. Its exterior has size at least $a$, so $n\ge2a+\kappa$. Two intersecting translates coincide. Indeed the boundary is submodular by the union rule. The intersection has boundary at least $\kappa$ and the union, if covering everything, has boundary at least $n-2a+1>\kappa$. Therefore the intersection minimizes and has size at least $a$. The translates partition the vertices. Their stabilizers act transitively inside each part, and counting membership in exterior boundaries gives $\kappa/a$ at every vertex. Thus $a\mid n,\kappa$.

The first $q-1$ closed expansions from a vertex miss every predecessor by girth, giving $1+(q-1)\kappa+d\le n$. If $\kappa=d$ we are done. Otherwise the internal degree $d_0\ge d-\kappa$ gives $q(d-\kappa)\le a-1$ by induction. If $n\le qd$ then $q\kappa\ge n-a+1$, hence $q\kappa\ge n$ by divisibility, contradicting expansion. This proves the order bound and excludes strict columns. For the regular graphs satisfying the bound, uniform measures also pass (11).

### 8.2 PROVED · A layer theorem with missing joins and no common exit

At three, take a partition $d,H,R,U,C$, with $d$ a singleton and other parts nonempty. The arcs out of $d$ are exactly all of $H,R$. Elsewhere allow arbitrary subsets of
\[
                 H\to R,\quad R\to U,\quad U\to C,\quad C\to H,\quad C\to d,
\]
and legal interiors in the four parts. In particular no vertex of $R$ need receive from all of $H$. For an induced block $J$ call $\alpha_J,\beta_J$ testing probabilities if
\[
 B_J^T\alpha_J\le\mathbf1,\qquad B_J\beta_J\le\mathbf1,\qquad
 L_J\beta_J\ge\mathbf1 .
\]
Require testing probabilities on $R,U$. On $H$ require only $B_H^T\psi\le\theta\mathbf1$ for a probability $\psi$. Use the testing conditions on $C$ with its last lower bound reduced to $\kappa\mathbf1$. Either $(\theta,\kappa)=(1,1)$ or $(1/2,3/4)$ suffices. Two sinks in $H$ give $\theta=1/2$. Any doubly packed law on a block is a testing pair by $L=3J-B-B^T$. The testing conditions compose under complete substitutions by multiplying the outer and inner probabilities and using the constant cross terms. This permits heterogeneous modules of arbitrary depth.

**Conclusion.** The face $s_d=0$ is empty. On $y_d=0$ there is no strict column, and in the second case even this weak face is empty. No input caps are needed. The argument still works with $Lt\le B^Ty$.

Use $D,T,R,U,X$ for the input totals in the five parts and $y_d,W,P,Q,V$ for their price totals, reusing two part names as scalars. Define
\[
\begin{array}{lll}
 A_1=\theta T+3R-1,& A_2=R+3U-1,& A_3=U+3X-1,\\
 A_4=X+3(T+D)-1,& A_5=V+3Q-\kappa X-3R,& A_6=3V-D-3U.
\end{array}
\]
The first four are nonnegative by averaging covering rows, and $A_5\ge0$ by testing the core inequality with $\beta_C$. Testing the two middle blocks with their $\beta$ gives
\[
            R+3X\le P+3(W+y_d),\qquad U+3(T+D)\le Q+3P .
\]
For example all of $R$ misses $C$, and the external price reaching $R$ is at most $W+y_d$. Missing joins can only improve these estimates. If $s_d=0$ then $D+3T+3R=1$, so $A_1\ge0$ forces $D=T=0,R=1/3$. Now $X\ge1$ by $A_4$, contradicting $R+3X\le3Y$.

On $y_d=0$ the row at $d$ gives $A_6\ge0$. Put $E_1=R+3X-P-3W$, $E_2=U+3(T+D)-Q-3P$, both nonpositive. The respective identities for the two parameter choices are
\[
\begin{split}
 324(Y-1)&=(99,63,123,39,84,80)\cdot A-108E_1-72E_2+179D,\\
 324Y-328&=(96,68,108,56,84,80)\cdot A-108E_1-72E_2+4R+7X+128D .
\end{split}                                                       \tag{25}
\]
The dot products use the six displayed scalars. Coefficient comparison proves both identities. This extends the earlier partition proof to whole blocks, arbitrary missing exterior joins as specified, and weak stationarity inequalities.

### 8.3 KILLED · A double-empty pair is not the general mechanism

Take a sink $u$ with every other vertex sending to it, and any legal interior on the remaining vertices. The point $t=y=e_u$ satisfies (24) and hits every nonsink price-zero face and the sink slack-zero face. Therefore no pair has both faces empty. But $t_u\ge1$ in every weak column, so every nonsink slack is positive. The first round forces all their prices to zero and $y_u\ge1$ follows. This argument works at every cutoff.

In a transitive tournament of arbitrary order $n\ge3$ **every one of the $n-1$ implications is necessary among the nonsink price equations** to rule out strictness. For any unforced predecessor $j$ put $y_j=\epsilon,\ y_u=1-q\epsilon$ with other prices zero, and $t=B^Ty$ since $L=I$. For sufficiently small $\epsilon>0$ these are capped, $t_u=1$ and all nonsink rows cover via $u$. This strict point obeys every other nonsink price equation. The sink price-zero face is also feasible by $\epsilon=1/q$. Thus no bounded number of individual price implications replaces the parallel round. This is a structural obstruction to searching only for a single blocking vertex.


## 9. PROVED · Exact computational checks and their scope

The standalone [verification lab](dag_turn39_trackA_lab.py) uses integer masks with bit $j$ of row $i$ indicating $i\to j$. Replay in this directory with

```bash
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn39_trackA_lab.py
```

**Certificate protocol.** All LP signs are certified after reconstruction. In homogeneous variables $u=(b,x,y)\ge0$ the stored constraints are $Lu\ge0, Eu=0$ with local row arrays $L,E$. A primal answer supplies integers with $b>0$, all required row signs, and $b-\sum y>0$ when requested. For a negative answer the lab checks nonnegative multipliers $\alpha$ and signed $\beta$ with $\alpha^TL+\beta^TE\le-d^T$ componentwise. Here $d^Tu=b$ for weak feasibility and $d^Tu=b-\sum y$ for strict feasibility. This proves the required impossibility even for unbounded auxiliary variables. Numerical optimization and pivot selection only propose certificates. Failure to reconstruct stops the run. The raw test also accepts an explicitly checked uniform certificate. The seeds fix graph proposals and the search scores use the certified decisions.

**Frontier of (11).** Across the named and constructed controls at cutoffs three through six there are 71 distinct labeled graph/cutoff inputs. These include Mirror14, Relax14, Z31, Z31edit, Z31binary, Z63extra, the short-cycle control and 14 prime examples of order at most 110 with a nonempty sinkless outgoing neighborhood. The only failure in that collection is Relax14. A separate search saturates cycles and thinned interval powers, breaks directed cycles inside outgoing sets, then also tests thinned versions. Of 599 distinct inputs, 335 are strong and 11 fail (11), none of the failures at three. For example at four an independently generated failure has masks

$(1022,100,488,1008,2016,448,384,768,512,1024,2050,4198,495)$

and a witness for (12) with
\[
\begin{split}
64x&=(0,12,0,0,0,16,0,0,16,16,14,0,0),\\
64y&=(6,0,0,0,8,0,0,0,0,8,16,15,7).
\end{split}
\]
Here $Y=15/16$, the cap holds, some gap rows are strict and a positive price sits on an overcovered row. The proof at all cutoffs from four on is the family (14), independent of this search.

**Radius and identities.** At five and six the lab minimizes the actual §5.4 objective on 36 inputs to the original two-path obstruction, including sparse and highly skewed inputs. It maintains a convex mixture of deterministic assignments. For gradient cost $g$ a minimizing assignment independently picks a cheapest reachable head in each row. Equality of this linear minimum with $g^Tp$ certifies quadratic optimality by convexity. For $C=0$ a zero cost suffices. Every minimum passes. Additional checks cover branching routes, the symbolic lower polynomial in (19), the support exclusions for (14), the short-cycle inequalities, and the layer identities. The cover checks include exact complementary columns of both signs of deficiency, using an algebraic control when necessary. The filling example is an algebraic test with a triangle. No legal deficient cover is asserted.

**Original round.** The search tests 727 different labeled legal graphs at three, of orders 10 through 20. It includes circulants, two and three orbits under a shift, random saturations, edits, substitutions, partially deleted lifts and an annealing search rewarding strictness and few forced equations. The last part starts from variable blowups of both previous crossing examples. Each accepted graph passes a Boolean reachability girth check. Pair closure under exterior incidence differences tests primeness. There are 192 primes, two admitting strict columns. Across all graphs 273 admit a strict column. On every one of those graphs the lab tests both weak faces at **every** vertex and certifies absence of a strict column after imposing the simultaneous implications. Only 37 have a pair with both faces empty. On 118 at least one individual implication already suffices, so 155 require multiple implications. For example the masks
$(6,4,0,23,103,455,391,271,15,511)$
give a strict column, no double-empty pair and no individually conclusive implication. The universal-sink theorem explains why the parallel mechanism can require arbitrarily many equations. The search supplies no one-round survivor for a second-round or full-split follow-up.

**OPEN.** These computations are reproducible stress tests. They leave the all-graph game and CH assertions, the full threshold or radius theorem for acyclic outgoing neighborhoods at higher cutoffs, the raw test on that class at three, general half contacts on short cycles and universal one-round conditioning unresolved. For a complementary minimum with no game on legal lifts, (3) now requires an actual excess of price or slack, subject simultaneously to (6)–(10). For comparison in the equal-order branch, any exclusion using only fractional orientation and the inverse tests must also address the countermodel in §6.3.

