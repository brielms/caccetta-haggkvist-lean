# Turn 23 · Track A · Two fiber bounds and the covering quadratic

**PROVED.** The radius-one inequality holds on every DAG and every admissible cyclic interval at four. In fact, at **both three and four**, a least-order radius-one failure needs a sinkless nonempty out-neighborhood. This is a statement about arbitrary residual prices. Two extensions handle genuine sinkless neighborhoods, including families with unboundedly many exceptional roots. The supporting Euclidean ball needs no coordinate caps.

**PROVED.** The covering quadratic has a symmetric matrix in the row slacks. Every principal minor of that matrix is nonzero by congruence. This gives strict complementarity, one rational candidate per slack set, an exact reversal formula and an explicit curvature test. For both positive-support moment problems I give first-column dual prices with an exact criterion for the need to go beyond that column. The paired Rayleigh equations admit a linear necessary test that does not assume simplicity or definiteness.

**KILLED.** Even strict local minimality with positive coordinates does not make the reversed vector a cover. The exact six-label example below has value above one. On Relax14 the two bare column LPs have different optima, both strictly below one.

**OPEN.** I have neither a proof nor a counterexample for unrestricted CH, the threshold inequality, the covering quadratic or the two radius-one inequalities at their respective cutoffs. I do not settle the entire common-neighborhood sink class or even the entire class where every exceptional neighborhood is a four-cycle. No admissible false moment was found. The finite tests and their quantifiers are in §7 and [the offline lab](dag_turn23_trackA_lab.py).

## 1. Notation and the exact implications

Use a finite nonempty oriented graph of directed girth greater than the integer $q\ge3$, adjacency $A$ with rows indexed by tails, and
\[
 h=q-2,\quad F=J-I-A-A^T,\quad B=I+qA,\quad L=I+(q/h)F .
\]
Write $O_i,I_i,F_i$ for successors, predecessors and gaps. The letter $\mathbf1$ always has the required dimension. Put $G=x^TFx$, $T=G/2$, so $T$ counts each unordered gap once. All weight vectors are nonnegative unless marked signed. We study
\[
 V(x;b)=\|(b\mathbf1-qAx)_+\|^2+(q/h)G,\qquad
 Q(z)=z^TLz,\quad Bz\ge\mathbf1.
\]
For mass-one $x$ put $v=y/q$, $r=Ax+v$, $l_i=\min_{j\in\{i\}\cup O_i}r_j$, $W=x^Tl$ and $\kappa=2/(qh)$. The exact radius-one statement is
\[
 D_{q,1}/q^2=\|v\|^2+\kappa T-W^2\ \ge0.                         \tag{1}
\]
In an arbitrary mass $X$, multiply the first two terms by $X^2$. This follows by scaling $x,v$ together. Thus (1) implies $V(x;b)\ge b^2$ by using the actual residual, also at zero mass by direct inspection. On a cover the residual at one is at most $z$, so $V$ implies $Q\ge1$. This comparison can be strict at a point. The logical converse as a universal theorem is not established here.

The identity $hL=qJ-B-B^T$ gives $hQ(z)=qZ^2-2z^TBz$ for $Z=\mathbf1^Tz$. Thus a cover with $Z<1$ has $hQ(z)\le qZ^2-2Z<h$. A digraph of minimum outdegree $d\ge n/q$ supplies exactly such a cover at $z=\mathbf1/(1+qd)$. A positive equalizer $p=B^{-1}\mathbf1$ has $hQ(p)=qP^2-2P$ for $P=\sum p$. These are direct implications for arbitrary cutoffs.

## 2. PROVED · Two bounds from one choice of fibers

### Theorem 1 · Radius one at three and four

Let $q=3$ or $4$. Choose a sink $\sigma(i)$ of each nonempty induced $O_i$, and put $\sigma(i)=i$ at an actual sink. If each nonempty proper fiber $S_j=\sigma^{-1}(j)$ satisfies (1), then the whole graph satisfies (1).

Consequently (1) holds whenever every nonempty induced subgraph has local sinks, in particular on graphs with acyclic out-neighborhoods, every DAG and $C_N^{1,\ldots,k}$ for $N\ge qk+1$. In the interval each outgoing window is transitive. A least-order failure of (1) has a nonempty sinkless out-neighborhood. There is no regularity, permutation or activity assumption.

**Proof.** If one fiber is the entire graph, its head holds and is a sink. All rows see its price, so $W\le v_j$. Otherwise use the following notation, including zeros for empty fibers.
\[
 p_j=x(S_j),\quad m=\|p\|,\quad K=(1-m^2)/2,\quad
 T_S=\sum_j T(S_j),\quad \Delta=T-T_S,\quad
 w_j^2=\|v|_{S_j}\|^2+\kappa T(S_j).
\]
Here $T(S)$ is unordered internal gap mass. The total mass of all unordered pairs across fibers is $K$, so $0\le\Delta\le K$. For $i\in S_j$ define
\[
 U_i=\bigcup_{k\in(\{i\}\cup O_i)\cap S_j}(O_k\setminus S_j),\qquad
 X_j=O_j,\qquad M=\sum_i x_i x(U_i),\quad R=\sum_i x_i x(X_{\sigma(i)}).
\]
The two bounds are
\[
 W\le p^Tw+M,\qquad W\le p^Tv+R.                                \tag{2}
\]
Indeed the internal minimum in a fiber, plus $x(U_i)$, bounds $l_i$ from above. Sum and use the homogeneous induction hypothesis there. The other bound just tests the chosen head.

For every $i\in S_j$, $X_j$ is disjoint from $S_j$ by orientation and from $U_i$ by the sink choices at **all** the internal candidates $k$. Its members are gaps of $i$ by the sink choice and exclusion of a return in at most three steps. Every pair charged in $M+R$ is external to the fiber and directed along a walk of length one or two. An adjacent pair can be charged in only one direction. A gap can be charged in both directions only if a directed four-cycle is allowed. This gives
\[
 \begin{array}{c|cc}
 &R&M+R\\ \hline
 q=3&\le2\Delta&\le K+\Delta\\
 q=4&\le\Delta&\le K .
 \end{array}                                                     \tag{3}
\]
Set $u^2=\|v\|^2+\kappa T_S$. By (2), $W\le mu+\min(M,R)$. At four the minimum is at most both $\Delta$ and $K/2$, so its square is at most $K\Delta/2$. At three use
\[
 \min(M,R)\le\min(2\Delta,(K+\Delta)/2),\qquad
 \min(M,R)^2\le4K\Delta/3.
\]
For $\Delta\le K/3$ take the first bound. Above that split the second follows from $(3\Delta-K)(\Delta-3K)\le0$. Both cutoffs therefore give
\[
 W\le m u+\sqrt{1-m^2}\sqrt{\kappa\Delta}
 \le\sqrt{\|v\|^2+\kappa T}.
\]
This proves (1), including zero-mass fibers. $\square$

The coefficient at four is exact in this argument. The path obstruction in [Turn 20, §3](dag_turn20_trackA.md) prevents extending the radius-one DAG conclusion to any larger integer cutoff. No optimization over $y$ was used in Theorem 1.

### Theorem 2 · Disjoint terminal sets in place of sinks

Choose pairwise disjoint nonempty target sets $C_j$, allowed to omit vertices, and assign every row $i$ to one of them, with fibers $S_j$. Require $C_j\subseteq O_i$ and no exit from $C_j$ into $O_i\setminus C_j$ for $i\in S_j$. An actual sink can instead hold its singleton. Suppose the nonempty proper fibers and the target sets satisfy (1). A sufficient condition is
\[
 \sum_j T(C_j)\le\sum_j T(S_j).                                  \tag{4}
\]
In particular it is enough that each target set be contained in some source fiber. There is no requirement that it be a module. Under these hypotheses (1) holds at three and four.

**Proof.** The single-fiber case again forces a held singleton. Use the same $U_i$ and now $X_j=O(C_j)\setminus C_j$. Orientation excludes $X_j\cap S_j$. Terminality and exclusion of short returns give the same disjointness and gap facts as before. All members of $X_j$ are still reachable from every $i\in S_j$ within two steps. Hence (3) is unchanged. The second bound in (2) becomes
\[
 W\le \sum_j p_j\sqrt{\|v|_{C_j}\|^2+\kappa T(C_j)}+R.
\]
Every member of $C_j$ is available, and the least internal row price is at most the indicated square root by (1) on $C_j$. With zero mass there, use $\min v_k\le\|v|_{C_j}\|$. Disjointness and (4) bound the displayed sum before $R$ by $mu$. The rest of the proof is identical. $\square$

There is a useful extension when (4) fails. Write $\Delta'=T-\max(T_S,\sum T(C_j))$. It is enough to check (3) with $\Delta'$ in the gap terms. Indeed take $u^2=\|v\|^2+\kappa(T-\Delta')$ in both bounds. At four, for example, it suffices that $X_j$ avoid every target block meeting $S_j$. Then $R$ charges no gap internal to either partition and the other bound still uses only $K$.

**PROVED · Explicit sinkless prime examples.** Start with a root, a directed $k$-cycle $C$ ($k\ge q+1$), labels $g,a_0,a_1$, and labels $h_0,h_1$. The root sends to the entire cycle. Cycle vertex $i$ sends externally to $g,a_{i\bmod2}$. Send $g$ to both $h$'s and $a_j$ to $h_j$. Both $h$'s return to the root at three, or to a common new label returning to the root at four. The layer projection and the internal cycle prove the girth condition. Use the entire cycle as the root's target, $g$ for the cycle, $h_0$ for $g$, and the indicated singletons elsewhere. The only nontrivial target is itself a fiber. The fibers are a cycle or DAGs. This proves the assertion at every stated size. The lab checks strong connectivity, primeness and exactly one exceptional row at $k=q+1,\ldots,q+8$ for each cutoff. Only those finite primeness claims are needed.

**PROVED · Arbitrary nesting.** At either cutoff substitute certified graphs at the labels of any certified graph. In block $i$ use total mass $X_i$ and price $V_i=(\|v|_i\|^2+\kappa T(i))^{1/2}$. The internal weighted mean of local minima is bounded by $V_i$ plus the outer outgoing mass. For a neighboring block its least internal row price is likewise bounded by that block's $V_j$. The complete cross arcs make every such row available. Apply the outer inequality to $X,V$ and split the gaps. This is [Turn 20's substitution argument](dag_turn20_trackA.md) at radius one. It now covers arbitrary trees with the new factors at four, including graphs with all outgoing neighborhoods sinkless. In particular a radius-one first failure is prime, since a proper module and its quotient are smaller and preserve girth. No arc-deletion monotonicity for (1) is assumed.

### Theorem 3 · A second sinkless class using only first moments at three

Suppose every $O_i$ is acyclic or is exactly a directed cycle $C$ of length $\ell\ge4$. For each root of the latter kind assume the following.

* The induced $I_i$ is acyclic and sends no arc to $C$.
* Consecutive members of $C$ have disjoint outgoing rows.
* For every $r\in I_i$ and $j\in I_r\cap F_i$, $|O_j\cap C|\le\ell-2$.

Then $V(x;b)\ge b^2$ for all weights, hence also $Q\ge1$. There is no bound on the number of exceptional roots. A simple special case has every outgoing neighborhood independent or a directed four-cycle, with no arc between cycle roots. Indeed a predecessor of a root has independent exits, as does each cycle member. It follows that $I_i$ is independent and avoids sending into $C$. For $j\to r\to i$, an independent $O_j$ meets $C$ at most twice. If $O_j$ is a four-cycle, $r$ is on it and its two cyclic neighbors are outside $C$, since $r$ has no incidence with $C$. This proves the last condition.

**Proof.** The hypotheses are hereditary. A proper induced subset of a directed cycle is acyclic. Take a smallest failing induced graph. Restriction to a terminal component shows it is strong. By [Turn 20, Theorem 1](dag_turn20_trackA.md) it has such a cycle root $i$. At threshold one a positive minimum gives $Fx=A^Ty$, $3Ax+y\ge\mathbf1$ and $Y=\sum y_i<1$ by differentiating, as recalled in §5.

Let $c=y_i$, $d=y(C)$, $e=y(I_i)=x(F_i)$, $m=x(C)$ and $d_j=|O_j\cap C|$. Choose a source $r$ of the nonempty $I_i$. There is no arc between $r$ and $C$ by the first condition and triangle exclusion. Also $I_r\subseteq F_i$, so
\[
 m\le x(F_r)=y(I_r).
\]
Every external exit from $C$ hits $F_i$. Its head receives from at most $\ell/2$ cycle members by the second condition. Summing coverage over $C$ gives $\ell\le d+3m+3\ell e/2$. For consecutive $t,t^+$ the same condition gives $O_{t^+}\subseteq F_t$, hence $1\le3y(I_t)+y_{t^+}$. Summing this yields $\ell\le4d+3\ell c+3\sum_{F_i}d_jy_j$. Combining the lower bounds for $e,c$ gives
\[
 Y\ge1+(1-2/\ell)d+
       \sum_{j\in F_i}(1-d_j/\ell)y_j-2m/\ell\ \ge1 .
\]
Only predecessors of $r$ need the multiplicity restriction in the last step. This contradicts $Y<1$. $\square$

The lab checks an unbounded-family construction at even lengths $4$ through $20$. Let the cycle members send externally to one of two labels according to parity. Both labels send to a predecessor of the root, which sends only to the root. All other outgoing neighborhoods are independent. The proof above applies at every even length. This class and Theorem 2 use different hypotheses.

**OPEN.** For an arbitrary sinkless $O_i$ the terminal sets can overlap, consume an internal gap twice across the two bounds, or intersect singleton targets required elsewhere. Having sinks only in adjacent intersections does not supply the disjoint terminal sets in this proof. The unweighted result of [Turn 19, §2](dag_turn19_uhp_datg.md) has different hypotheses and conclusion.


## 3. PROVED · The Euclidean ball and the type limit

### Theorem 4 · Removing the cap and strengthening the test

Take $x$ of mass one, $\rho=\|x\|^2$, $a=Ax$, and write $\Phi_0$ for the minimum of $a^Tu$ over probabilities with $\|u\|^2\le\rho$. For (1) restrict also to marginals of shipments from $x_i$ into $\{i\}\cup O_i$. For $V$ impose no shipment constraint. In either case, **at any strict violation**,
\[
 qG<h(1-\rho),\qquad
 \boxed{\quad \Phi_0>\sqrt{\frac{G(1-\rho)}{qh}}\ \ge G/h .\quad}       \tag{5}
\]
The second comparison is strict if $G>0$. This uses neither stationarity nor a coordinate cap.

Indeed, for (1), any allowed shipment gives $W\le u^T(a+v)$. For the threshold problem take $v=(b\mathbf1-qAx)_+/q$ and use $b/q$ in place of $W$. Cauchy gives the desired bound as soon as
\[
 (u^Ta)^2\le (G/(qh))(1-\|u\|^2).                               \tag{6}
\]
This follows by pairing $(\|u\|,\sqrt{1-\|u\|^2})$ with $(\|v\|,\sqrt{G/(qh)})$. The identity shipment gives $x^Ta=(1-\rho-G)/2$. If $qG\ge h(1-\rho)$ this is at most $(1-\rho)/q$ and satisfies (6). Otherwise (6) applied to a ball minimizer proves (5). In particular **all** permutations of $x$ and all doubly stochastic images are now available in the threshold test.

Here is a precise sense in which the ball bound can still be insufficient. With the unrestricted simplex, optimizing (6) over the radius recovers [Turn 12, (11)](dag_turn12_trackA.md), with a closed endpoint allowed when $u^Ta=0$ and $\|u\|=1$. For the radius-one shipment polytope it is likewise exact for nonnegativity at fixed $x$ for **all** prices $v$. Sufficiency was just proved. Conversely minimize $\|v\|^2-W^2$ at fixed $x$. The point-mass sink case is immediate. Otherwise a shipment of norm less than one gives coercivity. The maximum of the individual convex quadratics over the shipment polytope has a minimizing price $v=Wu$ for some minimizing shipment $u$ by [Turn 20, (9)](dag_turn20_trackA.md). Then $u^Ta=W(1-\|u\|^2)$, and nonnegativity implies (6). A single fixed radius need not attain that optimizer.

### Exact capped minimum

For the original capped test take $h_i=1-x_i$ in this subsection only. For the uncapped version take $h_i=1$. The following finite formulas include ties. For $n\ge2$ a cyclic derangement of $x$ is feasible. If $n=2$ the caps force $u_i=h_i$ in the capped case. At $\rho=1/n$ the answer is the uniform average.

First fill the cheapest cost levels up to their total capacities. Within the last level distribute the remaining mass equally, freezing any coordinates that reach capacity and iterating on the rest. This is the minimum-norm linear minimizer by pairwise averaging. If its norm fits, return its cost. Otherwise the sphere binds. On a minimizing face let $C$ denote capped coordinates, $J_0$ the free positive coordinates and the remainder zeros. Put
\[
 M=1-\sum_C h_i,\quad R=\rho-\sum_C h_i^2,\quad m=|J_0|,\quad
 S=\sum_{J_0}a_i,\quad H=m\sum_{J_0}a_i^2-S^2,\quad D=mR-M^2 .
\]
For $D,H>0$, set $\lambda=\sqrt{D/H}$ and $\alpha=(M+\lambda S)/m$. Test $0\le\alpha-\lambda a_i\le h_i$ on $J_0$, $\alpha-\lambda a_i\ge h_i$ on $C$, and $\alpha-\lambda a_i\le0$ at zeros of positive capacity. Then
\[
 u_i=\min(h_i,\max(0,\alpha-\lambda a_i)),\qquad
 \boxed{\ \Phi_{\rm ball}=\sum_C h_i a_i+(MS-\sqrt{DH})/m.\ }     \tag{7}
\]
For completeness, a flat free cost or $D=0$ can be handled by setting the free coordinates to $M/m$ and solving the same affine inequalities for a positive $\lambda$. This also covers a single free label. Zero-capacity labels can always be discarded.

To justify completeness, the minimum-norm point of the capped simplex fills equally up to caps. Unless the sphere has exactly that minimum radius, the convex multiplier rule applies on its relative interior. The sphere multiplier must be positive if the linear minimizer did not fit, giving the displayed clipped affine formula. Substituting the sum and squared norm yields (7). At the minimum possible radius simply use the minimum-norm point. There is at most one positive capped coordinate in the non-greedy case with positive free mass, since $h_i+h_j\ge1$ for distinct labels. After that choice the positive free set is a cheapest prefix among the remaining labels. The lab checks candidates by integer signs in one square root. It uses the nondegenerate formula only when all its inequalities hold.

### Residual consequences at a threshold minimum

Normalize the positive total input mass to one, scaling the threshold and residual with it. Write $y=(b\mathbf1-qAx)_+$, $s=qAx+y-b\mathbf1$, $Y=\sum y_i$, $S_y=\|y\|^2$, $M_y=\max y_i$. At an unshifted violating minimum radial stationarity gives $Y<b$ and
\[
 H_0=qG/h=bY-S_y,\quad H_0<1-\rho,\quad
 \max_{\substack{u\ \mathrm{probability}\\\|u\|^2\le\rho}}
          u^T(y-s)<b-\sqrt{H_0(1-\rho)}=:D_0.                   \tag{8}
\]
The first equality follows from $G=h y^TAx$. At a least failure $G>0$ since the graph is strong with positive weights and has a gap. Equation (8) is (5) applied to $qAx=b\mathbf1-y+s$.

* If $S_y\le\rho Y^2$, test $u=y/Y$. Since $q u^TAx=H_0/Y$, necessarily $Y<\sqrt{H_0/(1-\rho)}<1$. Thus $Y\ge1$ forces $M_y\ge S_y/Y>\rho Y$.
* If $y_{(1)}\ge\cdots\ge y_{(k)}>0$ are the positive residuals, each $j\le k$ with $j\rho\ge1$ gives $\sum_{i\le j}y_{(i)}/j<D_0$. For $j>1$ strengthen this to
\[
 \eta M_y+(1-\eta)\frac{\sum_{i\le j}y_{(i)}}j<D_0,\qquad
 \eta=\sqrt{(j\rho-1)/(j-1)}.
\]
Mix the uniform law on that prefix with the largest-residual point mass. The squared norm is exactly $\rho$ and the slack vanishes there.
* For $k>1$, $k\rho\ge1$, try $\mathbf1/k+\theta(y-Y\mathbf1/k)$ on the active support, zero elsewhere. If $S_y>Y^2/k$, take $\theta=\sqrt{(\rho-1/k)/(S_y-Y^2/k)}$. When the coordinates are nonnegative this gives
\[
 Y/k+\sqrt{(\rho-1/k)(S_y-Y^2/k)}<D_0 .
\]
A flat residual uses the uniform test. For too few active rows the full sorted test (7) keeps the slack penalty on the other rows.

**BARRIER.** In 225 positive profiles on graphs with a sinkless outgoing neighborhood, both ball variants gave $h\Phi<G$ in 200, equality in seven, and $h\Phi>G$ in 18. The stronger square-root test discharged 212 profiles in each variant. Thus 13 profiles in each pass still satisfy the strict obstruction. They are samples, with no claim of threshold stationarity. In particular the numerical coincidence of counts is not an assertion that the two minima always agree.

### PROVED · Continuous radius-one functional

Use $N$ labels per type, biregular cross incidences of densities $C_{ij}$, and regular cyclic interiors of density $C_{ii}$ as in [Turn 20, (19)](dag_turn20_trackA.md). Give each label of type $i$ mass $x_i/N$, with $\sum x_i=1$. Let $C\to K$, $0\le K_{ii}\le1/q$, and suppose the off-diagonal nonempty incidence pattern is eventually $A$. Define
\[
 L_i(K)=\min_{j\in\{i\}\cup O_i}(Kx)_j.
\]
The limit of the infimum over all nonnegative label prices $y$ of the original $D_{q,1}$ is
\[
 \boxed{\quad (q/h)x^T(J-K-K^T)x-q^2(x^TL(K))^2 .\quad}         \tag{9}
\]
For zero prices the minima give exactly the indicated expression with $C$ and the finite correction $-I/N$ inside the gap matrix. For arbitrary prices, at each type choose one minimizing type of the zero-price scores. For the self option use the label itself. For a nonself choice, average over the neighbors in that type. Biregularity gives a uniform marginal there, so the increase of the overall weighted minimum is at most $\|y\|/\sqrt N$. With $w=q x^TL(C)\le q$, the price-dependent difference is bounded below by $(1-1/N)\|y\|^2-2w\|y\|/\sqrt N\ge-w^2/(N-1)$ for $N>1$. This proves convergence even with nonuniform prices. A vanishing density with nonempty incidences can retain an available type in the minimum. One must keep the actual eventual pattern or pass to a subsequence.

At fixed pattern, increasing densities decreases the first term and increases the nonnegative minimum in (9). The worst case is $K_*=A+I/q$, where the result becomes
\[
 Q(x)-\left(\sum_i x_i\min_{j\in\{i\}\cup O_i}(Bx)_j\right)^2 .    \tag{10}
\]
This is precisely the finite radius-one expression at $y=x$. Thus every theorem above for (1) covers all the corresponding continuous systems. The fixed-pattern proviso matters since introducing a new available neighbor can lower the minimum.

## 4. PROVED · Exact structure of the covering problem at every cutoff

### Theorem 5 · Strict complementarity and rational candidates

At a least-order covering failure minimize $Q$ subject to $Bz\ge\mathbf1,z\ge0$. A minimum exists since $Q\ge\|z\|^2$ on the orthant. Deleting a zero coordinate preserves the remaining cover and cost. Restricting to a terminal component retains a cover and does not increase cost, so $z>0$ and the graph is strong. Adding a permitted arc strictly decreases cost there, so one can also choose a saturated graph by minimizing over graphs at this order. No primeness of a covering minimum is assumed.

The independent covering rows follow from $\det B\equiv1\bmod q$. First order optimality and multiplication by $z$ give
\[
 s=Bz-\mathbf1\ge0,\quad Lz=B^T\mu,\quad \mu\ge0,\quad
 \mu_i s_i=0,\qquad m=\mathbf1^T\mu=Q(z)<1.                    \tag{11}
\]
The factor of two in the gradient has been absorbed into $\mu$. An exact homogeneous copositivity formulation for the graph is nonnegativity of $z^TLz-b^2$ on $b,z\ge0,\ Bz-b\mathbf1\ge0$. Equivalently use $z=U(b\mathbf1+s)$ with
\[
 U=B^{-1},\quad p=U\mathbf1,\quad \lambda=U^T\mathbf1,\quad P=\sum p=\sum\lambda,
 \quad T_B=U^TLU=(q\lambda\lambda^T-U-U^T)/h .
\]
The test is $(b\mathbf1+s)^TT_B(b\mathbf1+s)\ge b^2$ for $b,s\ge0$ **with** $U(b\mathbf1+s)\ge0$. Removing the last constraint is not an equivalence.

Write
\[
 v=T_B\mathbf1=((qP-1)\lambda-p)/h,\qquad m_0=\mathbf1^Tv=(qP^2-2P)/h .
\]
Then $\mu=v+T_Bs$. For $S=\{i:s_i>0\}$ we have
\[
 T_B[S,S]s_S=-v_S,\qquad
 m=m_0+v^Ts=m_0-s^TT_Bs .                                       \tag{12}
\]
The face curvature $T_B[S,S]$ is positive semidefinite because its slack coordinates vary freely in both directions near a positive minimum.

**Arithmetic improvement.** Put $g=\gcd(q,h)$ and $d=q/g>1$. Work modulo $d$ in the rationals with denominator coprime to $d$. Both $B$ and $U$ reduce to $I$. Since $q/h=d/(h/g)$ with denominator coprime to $d$, so do $L,T_B$. Every principal minor of $T_B$ is a unit modulo $d$. Hence the face curvature is actually **positive definite**. For every choice of $S$ there is exactly one signed rational solution of the face equations. It satisfies
\[
 s_S\equiv-\mathbf1,\quad z\equiv\mu\equiv\mathbf1_{\bar S}
          \pmod d,\qquad m\equiv |\bar S|\pmod d.                 \tag{13}
\]
In particular no tight row has zero multiplier, and no designated slack can vanish, even at a signed face solve. This is strict complementarity for every full-positive KKT point without any genericity assumption.

These conditions give a finite exact test at each order. For each support and each $S$, solve (12), check the strict signs, positive face curvature and $m<1$. Any retained candidate is itself a counterexample. A smallest counterexample necessarily appears. For $S\ne\varnothing$, $m<m_0$ and some $v_i<0$ on $S$. Thus **nonnegative $v$ alone forces every positive local minimum to have all rows tight**. If also $P\ge1$, the bare first column already suffices. For an individual graph include all nonempty induced supports when using this as a sufficient test.

A further deletion test uses the inverse columns. Let $\delta=1-m$ and $w$ be supported in $S$. Along $z+tUw$ the linear term vanishes and the cost is $m+t^2w^TT_Bw$. If the first boundary encountered is a zero coordinate of $z+tUw$ with $s+tw\ge0$, then
\[
 t^2w^TT_Bw\ge\delta .
\]
In particular for $w=e_i$, $i\in S$, every negative $U_{ji}$ forces $z_j^2(T_B)_{ii}\ge\delta U_{ji}^2$, by taking the first vanishing coordinate in that direction. This uses only smaller-order validity.

### Theorem 6 · Reversal and the exact cost of restoring a cover

Set $a=z+h\mu$, $Z=\sum z_i$ and $B_0=qZ-1$. Using $hL=qJ-B-B^T$ twice yields
\[
 \boxed{\quad B^Ta=B_0\mathbf1-s,\qquad La=qm\mathbf1-B\mu .\quad}    \tag{14}
\]
For the second relation use $\sum a=Z+hm$ and $Ba=\mathbf1+s+hB\mu$. Thus
\[
 B_0^2=1+qh m+2qz^Ts,\qquad Q(a)=m(1+qh m),
 \qquad Q(a)-m B_0^2=-2qm z^Ts.                                \tag{15}
\]
The first formula follows from $hQ(z)=qZ^2-2Z-2z^Ts$. The second follows by pairing the second relation in (14) with $a$ and using $(B^Ta)^T\mu=B_0m$. In particular $B_0>0$ by the positive diagonal and $a>0$.

If $S=\varnothing$, $z=p$ and $a=B_0\lambda>0$. Then $P<1$ and $Q(\lambda)=m$ in the reverse orientation. If $m$ was chosen least over graphs of this order, the reverse point is also optimal. Applying (13) in each orientation gives
\[
 B_0\lambda>p,\qquad B_0p>\lambda,\qquad
 1<B_0<q-1,\quad 2/q<P<1 .
\]
Here the lower bound follows also from (15). The two strict comparisons are entrywise, with no inverse-positivity assumption on $U$.

If $S\ne\varnothing$, (14) gives a reverse **packing** after division by $B_0$. For every forward cover $w$ one gets the exact price identity
\[
 B_0\mathbf1^Tw=Z+hm+s^Tw+a^T(Bw-\mathbf1).
\]
For a reverse correction $r$ with $a+r\ge0$, $B^Tr\ge s$, the normalized reverse value minus $m$ is exactly
\[
 \frac{Q(r)+2(qm\mathbf1-B\mu)^Tr-2qm z^Ts}{B_0^2}.             \tag{16}
\]
At the least value over both orientations the numerator is nonnegative for **every** such correction. In particular one may use $r=s$, or the signed $r=U^Ts$ if $\lambda\ge0$. Formula (16) isolates the remaining optimization. It does not assume the initial packing is feasible for the reverse covering problem.

### KILLED · Positive strict local minima need not reverse to covers

At three use zero-based outgoing bit masks $(14,28,16,16,32,1)$. With common denominator 767 take
\[
 z=(197,90,50,50,239,176)/767,\quad
 \mu=(206,0,110,110,170,236)/767,\quad s=340e_1/767.
\]
This strong 3-free graph satisfies (11) except for the desired strict failure sign. The value is $64/59>1$. All tight multipliers are positive, and $(T_B)_{11}=9971/7442>0$. These give a strict local minimum. Indeed in slack coordinates the positive first derivatives off the free face dominate all mixed terms in a small neighborhood, and the remaining quadratic on that face is positive definite. Yet the reverse row at 1 misses $B_0$ by $340/767$. This refutes automatic reversal from stationarity and strict local minimality. It leaves open what the additional sign $m<1$ and global extremality might force.


## 5. PROVED · Positive-support columns, prices and conditioning

At a threshold-one minimum we may truncate each input to $1/q$ without increasing cost. A least-order failure has all input coordinates positive by deletion. Differentiate on the original orthant, with the positive-part square differentiable also at zero. In variables $t=qx$ this gives $Ft=qhA^Ty$ and pairing with $t$ gives $V=Y$. For the cover use (11), with the bound $z_i\le1$ from $Q<1$. Here is a common notation, now homogenizing the threshold to $b$.

| Problem | Input $t$ | Price $y$ | Slack $s$ | Stationarity $f$ |
|---|---|---|---|---|
| $V$ | $qx$ | residual | $At+y-b\mathbf1$ | $Ft-qhA^Ty$ |
| $Q$ | $z$ | $\mu$ | $Bz-b\mathbf1$ | $hLz-hB^T\mu$ |

Let $Y=\sum y_i$, $c=b\mathbf1-t$, $d=b-Y$. On $Z=(b,t,y)$ use the positive forms $L_+=(b,t,y,s,c,d)$. For a symmetric moment matrix $\mathcal M$ write $[uv]$ for evaluation of products of linear forms. The exact relaxation tested is
\[
 \mathcal M\succeq0,\quad [b^2]=1,\quad L_+\mathcal M L_+^T\ge0
 \text{ entrywise},\quad f\mathcal M=0,\quad [y_i s_i]=0.           \tag{17}
\]
The obstruction would have $[bY]<1$. Pairing stationarity and the diagonal complementary products gives $[bY]=[y^Ty]+[t^TFt]/(qh)$ for $V$ and $[bY]=[z^TLz]$ for $Q$. For $Q$ one may eliminate both $z,\mu$ by $z=U(b\mathbf1+s)$ and $\mu=T_B(b\mathbf1+s)$. In particular it needs just an $(n+1)$-square moment matrix in $(b,s)$ with the indicated transformed signs and products. The lab uses the redundant forms so every linear certificate can be checked in the original integer coordinates.

### Theorem 7 · Exact first-column boundary

Take the $b$-column, normalize $b=1$ and temporarily omit $c,d$. Minimize $Y$ over $t,y,s\ge0$, $f=0$. The dual maximizes $\mathbf1^T\beta$ over $\beta\ge0$ and unrestricted $\alpha$ subject to
\[
 \begin{array}{c|cc}
 V&F\alpha+A^T\beta\le0&\beta-qhA\alpha\le\mathbf1\\
 Q&hL\alpha+B^T\beta\le0&-hB\alpha\le\mathbf1 .
 \end{array}                                                       \tag{18}
\]
Indeed $\beta^Ts+\alpha^Tf\le Y-b\sum\beta$. In either case one may demand $\sum\beta=1$ for a proof of the unit bound, by scaling. Equivalently the cone of signed score differences
\[
 \{At+y-Y\mathbf1:t,y\ge0,\ Ft=qhA^Ty\}
\]
for $V$, or $\{Bz-Y\mathbf1:z,y\ge0,\ Lz=B^Ty\}$ for $Q$, must miss the open positive orthant. A strictly positive difference scales to a bare-column violation and conversely. A separating probability is $\beta$, with the equality multipliers supplied by the linear alternative. This statement includes singular systems and infeasible columns.

There is a more explicit description for irregular graphs. In the threshold case put
\[
 H=F+qh A^TA,\qquad R=qh H^{-1}A^T,\qquad C=I-AR
\]
when $H$ is invertible, as it is at the positive definite extremal choice of [Turn 14, §1](dag_turn14_trackA.md). In the covering case put $R=U,C=T_B$ unconditionally. Both $C$ are symmetric. The response to row scores $\xi=\mathbf1+s$ is exactly $t=R\xi,\ y=C\xi$. Thus
\[
 Y=Y_0+v^Ts,\quad v=C\mathbf1,\quad Y_0=\mathbf1^Tv,\qquad
 \boxed{\ \beta=v-R^Tr-C\ell,\quad r,\ell\ge0.\ }                 \tag{19}
\]
The exact structural test is whether this translated cone meets $\{\beta\ge0:\sum\beta\ge1\}$. In particular if $v\ge0$ and $Y_0\ge1$, no correction is necessary. More generally the negative entries must be repairable by the input and price rows while retaining total at least one. An equivalent obstruction is a nonnegative slack direction satisfying
\[
 R(\mathbf1+s),\,C(\mathbf1+s)\ge0,\qquad v^Ts<1-Y_0.
\]
This matrix criterion makes the signed prices and the cost of repairing them explicit. A purely combinatorial classification remains open.

For verification, assign deficits $r,\ell$ to the two column inequalities of (18). For $V$ the multipliers are
$\alpha=-H^{-1}(r+A^T(\mathbf1-\ell))$, $\beta=\mathbf1-\ell+qh A\alpha$.
For $Q$ they are $\alpha=-U(\mathbf1-\ell)/h$, $\beta=T_B(\mathbf1-\ell)-U^Tr$. Substitution gives (19) in both directions. For the bare threshold solve on a graph with both degrees $d_0>0$ and gap degree $g_0=n-1-2d_0$, the constant response gives $v=g_0\mathbf1/(g_0+qh d_0^2)$. Its total reaches one exactly when $n-1\ge qd_0$, since $(n-1)g_0-qh d_0^2=(n-1-qd_0)(n-1+hd_0)$. These constant dual prices can be checked without inverting $H$. A simpler feasible price when $g_0\ge hd_0$ is $\beta=\mathbf1/(1+qd_0)$, $\alpha=-\beta/h$. Regularity alone would not justify the degree inequality.

### A simultaneous certificate in both orientations

Suppose there is a probability $w$ with
\[
 Bw\le\mathbf1,\qquad B^Tw\le\mathbf1 .                           \tag{20}
\]
Then $Fw=\mathbf1-w-Aw-A^Tw\ge h A^Tw$ and also $Fw\ge hAw$. The same $(\alpha,\beta)=(-w/h,w)$ works in **both** rows of (18) and in reverse. This covers, for example, a common nonnegative equalizer of mass at least one after scaling, and maximum in- and out-degree at most $(n-1)/q$ by the uniform law. Section 6 also excludes the paired system using (20).

**BARRIER.** The double packing is genuinely stronger than the two independent price searches. Among the 84 named entries of order at most 44, it exists on 40 and fails on 44, including Mirror14. On that graph both bare columns are excluded. For a negative packing test the lab supplies a nonnegative covering law on the rows of $\binom B{B^T}$ of total below one and checks its equality of objective with a primal maximizer. Counts here include repeated fixtures.

### KILLED · The bare column on Relax14

On the zero-based [Turn 17 fixture](dag_turn17_trackA_lab.py) the exact bare $V$ optimum is $2/3$. For example take $t$ the indicator of $\{3,8,9,10,11,12,13\}$ and $y=(e_5+e_7)/3$. Take $\beta=2e_9/3$ and $\alpha=(-e_8+e_{10}-e_{12})/3$ in (18). The bare $Q$ optimum is $25627/34536$. In common units of $1/69072$ its primal and dual vectors are

~~~
z      0 6300 0 7872 5572 1596 3256 0 18312 19617 16485 19617 16485 14136
mu     0 0 5880 0 6832 0 6376 21204 0 0 0 0 0 10962
beta   0 0 0 0 0 0 0 0 0 28328 0 0 0 22926
alpha  -31752 -66528 48384 -27216 -18144 54432 -63504 104328 -14112 23593 21207 9429 -21285 -26736
~~~

The two primal examples even satisfy the input caps. They violate complementary products. For instance in the covering example $\mu_7>0$ and the row-7 score exceeds one. The lab recovers matching optima and checks every primal and dual inequality in integers.

**PROVED · From a column to degree two.** Retain all the signs and $f=0$. If imposing $s_i=0$ makes the homogeneous column cone trivial, the column conditioned on $y_i$ must vanish. Indeed every sign on that column follows from the products in (17), and $[s_i y_i]=0$. Use $y_i=0$ as an additional equality in every subsequent column test. Interchange the two factors freely. A strict certificate gives a nonnegative combination of sign rows plus signed equality rows strictly negative in every coordinate. A weak certificate gives a combination at most $-d$ coefficientwise, sufficient on the $b$-column. This explains why a scalar bare-column obstruction can disappear at degree two. The lab's particular pivot order needs three implications on Relax14 for $V$ and one for $Q$. The shorter direct two-form proof for $V$ in [Turn 20, §4](dag_turn20_trackA.md) still applies. These are not minimum lengths.

**OPEN.** These certificates suffice for the reported graphs. If they stop without a certificate, that alone would say nothing about feasibility with PSD. Excluding $[bY]<1$ in (17) on a graph rules out a full-positive first failure there. It need not certify smaller supports of that graph.

## 6. PROVED · Two unsigned laws and the spectral equation

Use $b_1,b_2$ for the two scalars called $B,B'$ in [Turn 20, §5](dag_turn20_trackA.md), reserving $B=I+qA$ for the matrix. Assume $0<c<1$, $\epsilon=1-c$, $b_1,b_2>0$ and probabilities $p,p'$ satisfying
\[
 b_1b_2=1+qh c,\quad u=p+b_1p',\quad v=p'+b_2p,\qquad
 Au+cp=\mathbf1,\quad A^Tv+cp'=\mathbf1.                        \tag{21}
\]
These are the paired equations alone, with no simplicity assumption. Directly,
\[
 (F+\epsilon I)u=qh A^T(cp),\qquad (F+\epsilon I)v=qh A(cp').
                                                                    \tag{22}
\]
For example $b_1v=u+qh c p$, so $A^Tu=b_1(\mathbf1-cp')-qh c A^Tp$. Substitute this and $Au$ into $Fu$. Pair (22) with $u$ to see $V(u/q;1)=c-\epsilon\|u\|^2/(qh)<1$. Thus an admissible solution would already break the threshold inequality. The same calculation applies to nonnegative fractional arc entries with zero diagonal and $F=J-I-A-A^T$.

### Theorem 8 · Obstruction from simultaneous packing, every cutoff

No solution of (21) can have (20). Orient so $b_1\ge b_2$ and put $a=w^Tp$, $a'=w^Tp'$, $k=qc-1$. Testing the two equations against $w$ gives
\[
 b_1 a'-ka\le 1+b_1-q,\qquad b_2 a-ka'\le1+b_2-q .
\]
Since $b_2\le\sqrt{1+qh c}<q-1$, the second inequality is impossible for $k\le0$. Otherwise multiply the first by $k$, the second by $b_1$ and add. The result is
\[
 q^2c(1-c)a\le q(1-c)(1-b_1)<0 ,
\]
since $b_1\ge\sqrt{1+qh c}>1$. This excludes the whole system, including nonsimple singular values.

More generally let $w,\lambda$ be separate probabilities with $Bw\le\mathbf1$, $B^T\lambda\le\mathbf1$. Use $\lambda$ in the first test and $w$ in the second. The same addition requires, when $k>0$,
\[
 b_1(w-\lambda)^T(kp'-b_2p)\ge
 q(1-c)(b_1-1)+q^2c(1-c)\lambda^Tp .                            \tag{23}
\]
The two distinct prices therefore face a signed separation requirement for **every** choice from their respective polytopes. No existence of such prices on an arbitrary graph is presumed.

### Pairings, girth and second neighborhoods

Put $U=p^TAp,\ V'=p'^TAp',\ C=p^TAp',\ D=p'^TAp$, $a=\|p\|^2,\ a'=\|p'\|^2,\ r=p^Tp'$. Direct testing gives
\[
 U+b_1C=1-ca,\quad V'+b_2C=1-ca',\quad
 D+b_2U=D+b_1V'=1-cr .
\]
Hence $b_2/b_1=(1-ca')/(1-ca)$. Also $C+D\le1-r$ from orientation, so
\[
 (1+b_1b_2)U\ge1-ca+b_1(1-c)r
\]
and the reversed counterpart follows by swapping. The diagonal norm asymmetry is forced by the orientation of the scalar pair.

For the next claims only, take the weighted SNC input in [Turn 16, §3](dag_turn16_uhp_datg.md) as supplied. At three it gives a positive-mass center with $(F-A)u\ge0$ on that row, by applying it on the support and excluding triangles. The exact relation
\[
 (F-hA)u=h(cB^Tp-\mathbf1)-\epsilon u
\]
and its reverse show that some center has $c(B^Tp)_i\ge1+\epsilon u_i$ and some reverse center has $c(Bp')_j\ge1+\epsilon v_j$. If $b_1\ge b_2$, put $t=1+b_1-3c>0$, since $1+\sqrt{1+3c}>3c$ for $0<c<1$. Substitution of $Au=\mathbf1-cp$ into the reverse test gives
\[
 ((1+b_1)I+3A)(p'-p)\big|_j
 \ge\{t(1-cp_j)+\epsilon(1+b_1)v_j\}/c .                       \tag{24}
\]
Thus identical laws are impossible. The right side divided by $\max(3,1+b_1)$ is a lower bound on $\|p'-p\|_1/2$ since the row coefficients are nonnegative, bounded by that maximum, and the difference sums to zero.

One can exclude a whole class without assuming identical laws. Suppose a nonnegative doubly stochastic projection $P_0$ satisfies $P_0A=AP_0=A^TP_0=P_0A^T$. This holds for averaging over parts when the numbers of incoming and outgoing neighbors in each part agree and are constant within each source part. Set $t=\sqrt{b_1b_2}$, $k=b_1/t$ and $m=P_0(p+kp')/(1+k)$. Adding the projected equations with weights $1,k$ gives $(1+t)Am+cm=\mathbf1$, $Am=A^Tm$. At three
\[
 (F-A)m=(t-2)(\mathbf1+(t+1)m)/(1+t)<0,
\]
contrary to the same supplied SNC input.

### An exact linear filter and the forbidden controls

At least one orientation has $b_1\le\sqrt{1+qh c}$. For that orientation set $t=u,\ y=cp,\ d=1-\sum y_i=\epsilon,\ f=Ft-qh A^Ty$. Necessarily
\[
 \begin{gathered}
 At+y=\mathbf1,\quad t\ge y\ge0,\quad f=-dt\le0,\quad
 -\mathbf1^Tf\le qd,\\
 2(q-1)(q-\mathbf1^Tt)\ge qh d .                               \tag{25}
 \end{gathered}
\]
Indeed $\sum t=1+b_1\le1+\sqrt{(q-1)^2-qh d}$ and the last inequality follows by rationalizing. In the linear test drop the bilinear equality but keep all the displayed linear consequences. If every column of a binary graph has an incoming arc, then $t_i\le1$ by a predecessor row, so also $-f_i\le d$. Exclude $d>0$ for **both possible smaller orientations**. This method does not require $F+qh A^TA$ to be invertible.

**PROVED · Finite results.** All 97 entries from the named generator pass this two-orientation test, including the legal controls, the positive-support moment families, all listed killer supports and the path and DAG controls. There are repetitions. At orders through 44 the lab also uses $19/20$ on every arc, and an independent integer in $13,\ldots,20$ divided by 20 on every arc. All 168 fractional entries pass without the binary column cap. These are fractional **zero-diagonal** equations (21). The diagonal holding density in (9) has a different meaning.

**KILLED · Dropping girth.** At three let $A=aA(C_3)$ and take the uniform pair. For $a=37/44$ use $c=11/16$, $b_1=b_2=7/4$. For $a=1$ use $c=(7-\sqrt{37})/2$, $b_1=b_2=2-c$. Both give $a(1+b_1)+c=3$. In the matrix of [Turn 20, (18)](dag_turn20_trackA.md), the constant plane has eigenvalues $b_1$ and $-3a-b_1$, while the nonconstant plane has squared singular value $1+3a+9a^2>4$. The two examples thus have the required simple smallest singular value as well. The algebraic example is verified with exact radicals.

**PROVED · Marked13 behaves differently.** This forbidden fixture does not solve (21). With $H=F+3A^TA$, $k=A^T\mathbf1$, the candidate $\epsilon$ must be a root of
\[
 \det\begin{pmatrix}H+\epsilon I&-3k\\-k^T&n-1+\epsilon\end{pmatrix}=0
\]
by (22) and $\sum y=1-\epsilon$. The lab counts exactly one root in $(0,1)$, in $(576/1000,577/1000)$. The top block is invertible throughout that interval. At $u=3(H+\epsilon I)^{-1}k$ the numerator and denominator of $(\mathbf1-Au)_0$ have opposite signs throughout, by exact polynomial root counts and an endpoint test. This excludes even a nonsimple unsigned solution.

**OPEN.** Neither (23), (24) nor the linear filter has been shown to exclude every admissible support. Weighted SNC is used only where stated. An inactive Rayleigh extremizer is a separate alternative.


## 7. PROVED · Finite scope and reproduction

Run from this directory, using the offline venv.

~~~sh
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn23_trackA_lab.py
~~~

The lab uses one HiGHS thread. It reads earlier constructors and transport routines without changing their files. Floating proposals choose LP bases, search points and annealing moves. Strict certificates are replayed as coefficientwise integer inequalities. For weak certificates the lab either verifies scaled integers or solves a proposed rational basis, clears denominators and checks all coefficients. Every displayed Relax14 vector is separately checked against the original rows. Root counts use exact polynomials. The irrational triangle identity is also checked modulo its integer quadratic. Feasible samples in the radius-one search are evaluated with exact transport optimality checks at the final mass vector.

### Positive-support moments

Each row below is deduplicated by cutoff and labeled adjacency within its own batch. Different rows can overlap. The first-column counts combine strict and weak exclusions before the input cap. The conditioned counts use one or more implications from complementary products. A separate analytic sink test accounts for 460 entries in each system in the extra batch.

| Batch | Entries | $V$ column | $V$ cap | $V$ conditioned | $Q$ column | $Q$ cap | $Q$ conditioned |
|---|---:|---:|---:|---:|---:|---:|---:|
| Named controls and supports | 79 | 78 | 0 | 1 | 73 | 0 | 6 |
| Turn 20 Relax14 mutations | 35 | 9 | 2 | 24 | 24 | 0 | 11 |
| Turn 20 prime searches | 258 | 258 | 0 | 0 | 258 | 0 | 0 |
| New primes and edits | 173 | 169 | 1 | 3 | 172 | 0 | 1 |
| Block and mutation stress | 529 | 398 | 1 | 130 | 429 | 0 | 100 |
| Extra Turn 20 inputs | 602 | 141 | 0 | 1 | 140 | 0 | 2 |
| Turn 17 annealer | 3,889 | 3,859 | 0 | 30 | 3,866 | 0 | 23 |
| **Total** | **5,565** | **4,912** | **4** | **189** | **4,962** | **0** | **143** |

At an actual sink the threshold residual covers $b$ directly. In the $Q$ moment system its input is at least $b$ in the product signs, so $[z_i^2]\ge[bz_i]\ge1$. All other terms of $[Q]$ are nonnegative. Including the 460 analytic cases, **all 5,565 entries exclude a strict false moment in each system**. The longest implication chains used six steps for $V$ and ten for $Q$. No feasibility inference uses an SDP solver.

For calibration the first five forbidden controls in [dag_controls.py](dag_controls.py) have strict rank-one witnesses for both systems. For their constant in- and out-degree $d_0$ and gap degree $g_0$, take constant $t=qh d_0/(g_0+qh d_0^2)$ and $y=g_0/(g_0+qh d_0^2)$ for $V$, or $z=1/(1+qd_0)$ and $\mu=(h+qg_0)/(h(1+qd_0)^2)$ for $Q$, at $b=1$. The lab checks signs, stationarity, zero slack and the outer-product matrices.

The named generator includes every legal standard control, the Turn 17 small fixtures and seeded primes, the Turn 20 cases, the order-76 product, the $12r+6$ primes at $r=8,9,10,12,16$, and all Turn 20 killer-support constructors. The order-102 input occurs twice before deduplication. The original annealer is replayed with its score function captured in a local function namespace. All 2,225 and 1,682 scored graphs and the finalists are included before deduplication. These finite replays concern generated graph inputs, not every possible member of an infinite family.

The new prime search uses seed 23073, cutoffs 3 through 5 and orders 15 through 39 in steps of four. Among saturated proposals it keeps primes without a Turn 17 single-arc transfer, favoring sinkless rows and many transitive triangles. It also edits Z31, Edited31, Z63extra, the Paley subgraphs, a four-cycle substitution and Relax14. Seed 23017 tests transitive and cyclic block insertions, mutations of Relax14 and its transpose, two inserted four-cycles, and heterogeneous products. A separate 120 signed face solves check (13)–(15) at cutoffs 3 through 8. Those signed checks are algebra tests, with no feasibility claim.

### Radius one and the continuous limit

| $q$ | Finite trials | Finite with sinkless row | Finite zeros | Continuous trials | Continuous with sinkless row | Continuous zeros | Strict negatives |
|---|---:|---:|---:|---:|---:|---:|---:|
| 3 | 1,694 | 1,113 | 317 | 1,284 | 618 | 10 | 0 |
| 4 | 1,164 | 525 | 138 | 1,007 | 141 | 5 | 0 |

With seed 23031 the lab uses integer dense profiles, heavy tails, uniform weights, a pair of heavy adjacent coordinates, and a block contrast of $10^5$ to one. The deterministic trials include the Turn 15 supports at every applicable cutoff, partial densities, several cyclic widths, nested products, the 76- and 102-vertex controls, and new sinkless primes. Each projected descent is replayed at its endpoint and again with one integer unit added everywhere. For each cutoff there are 26 annealing runs of 58 evaluated moves, alternating runs targeting the exact finite price minimum and runs targeting (10). Graph changes are resaturated and the proposals also change mass ratios and transfer mass between coordinates. Counts include rejected moves. No minimum over all $x$ is inferred.

**OPEN · What remains.** At three a radius-one first failure must defeat the local and terminal-set arguments. A threshold first failure must also defeat the residual tests at its own minimum, and an all-active shifted extremizer faces (21)–(25). A covering first failure has the independent rational face reduction (11)–(16). These choices of graph and optimizer need not coincide. In particular it would be invalid to impose the clipped stationarity equation at a covering optimum, or to apply the paired equations to an arbitrary inactive threshold minimum.

