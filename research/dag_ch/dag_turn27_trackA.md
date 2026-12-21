# Turn 27 · Track A · Stochastic shipments past overlapping neighborhoods

**PROVED.** The full radius-one inequality holds on Z31 at three and Z31binary at four, including every weight and every residual price. The proofs use local incidence conditions and therefore apply at arbitrary orders. They give the corresponding threshold and covering inequalities, and exclude paired laws throughout the fractional support boxes. At four a separate walk argument removes the diamond hypothesis from the no-shortcut theorem. It gives radius two on sinkless graphs under that hypothesis.

**KILLED.** Optimizing the old capacities cannot handle all weights on any of the five requested overlapping controls. Even the two bounds before the capacity step can both be too high. The longest historical conditioning examples tested here collapse in a single parallel round. Their serial lengths do not measure chains of logical dependence.

**PROVED / BARRIER.** There is a structural obstruction to false conditioning stalls in terms of two distinct slack coordinates. The covering problem has a stricter spectral restriction, alternating deletion minors and a signed Schur bound. A one-slack failure splits into a pure weighted CH failure or a local separation of two packing polytopes. Exact global reverse minima on light-slack controls show why signed reversal alone needs the failure hypotheses.

**OPEN.** This does not establish unrestricted CH at three or all cutoffs, the unrestricted functionals, universal conditioning termination, or impossibility of one slack. The unrestricted common-neighborhood and $K_4$-free paired cases also remain open. The [offline lab](dag_turn27_trackA_lab.py) verifies the finite claims. All infinite statements have arguments below.

## 1. Notation and a way around the two charges

Let $A$ be the tail-row adjacency of a finite nonempty oriented graph of directed girth greater than $q\ge3$. Write $O_i,I_i,F_i$ for successors, predecessors and gaps. Set
\[
 h=q-2,\quad F=J-I-A-A^T,\quad B=I+qA,\quad L=I+(q/h)F,\quad
 \kappa=2/(qh).
\]
For $x\ge0$ of mass one set $\rho=\|x\|^2,\ K=(1-\rho)/2,\ T=x^TFx/2,\ E=K-T,\ \tau=\sqrt T$. Thus $T$ counts unordered gaps once and $E=x^TAx$. For $v\ge0$ and radius $r$, put $W_r=\sum x_i\min_{j:\,\mathrm{dist}(i,j)\le r}(Ax+v)_j$, allowing the root. The desired assertion is
\[
 W_r^2\le\|v\|^2+\kappa T.                                       \tag{1}
\]
At mass $N$ multiply the right side by $N^2$. Using $v=(b\mathbf1-qAx)_+/q$ gives $V_A(x;b)=\|(b\mathbf1-qAx)_+\|^2+(q/h)x^TFx\ge b^2$ by homogeneity, with the zero input immediate. Since the residual of a cover $z\ge0,\ Bz\ge\mathbf1$ is at most $z$, this implies $Q(z)=z^TLz\ge1$. Finally $hL=qJ-B-B^T$ gives $hQ(z)\le qZ^2-2Z$ at mass $Z=\sum z$. A cover of mass below one violates $Q$. Minimum outdegree $d\ge n/q$ provides such a constant cover at $1/(1+qd)$.

**Shipment test.** Send the mass at each root according to a probability $u_i$ supported within the allowed radius. Write $u=\sum x_i u_i$. A sufficient condition for (1) at every price is
\[
 (u^TAx)^2\le \kappa T(1-\|u\|^2).                               \tag{2}
\]
Indeed $W_r\le u^TAx+u^Tv$, and Cauchy with $(\sqrt{1-\|u\|^2},\|u\|)$ proves the claim. Holding at the roots gives $u=x$, which works when $T\ge hK/q$ by substitution. The shipment may depend on $x$.

### KILLED · Optimized capacities and the two original bounds

Labels are zero-based. A row mask has bit $j$ set for an arc to $j$. Mirror14 has masks
$(1638,7612,4440,12320,8320,6480,4752,10504,13312,6554,6232,12292,8208,1)$.
The two cyclic graphs of order 31 are specified under Theorems 1 and 2. Z31edit adds $0\to5$ to Z31 and removes $5\to14,22\to0$. Z63extra has steps $1,2,4,8,16,32,3,17,33$ modulo 63. Use cutoff three for Mirror14, Z31 and Z31edit, and four for Z31binary and Z63extra.

For clarity, recall the exact objects being tested. For the five controls every $O_i$ has one terminal strongly connected component $C(i)$. Group equal components into targets $C_j$ with source fibers $S_j$ and write $g(i)=j$. Define
\[
 U_i=\bigcup_{k\in (\{i\}\cup O_i)\cap S_{g(i)}}(O_k\setminus S_{g(i)}),
 \quad X_j=O(C_j)\setminus C_j,\quad p_j=x(S_j),
 \quad M=\sum x_i x(U_i),\quad R=\sum p_j x(X_j).
\]
Write $T(H)=x_H^TF[H,H]x_H/2$, $T_S=\sum T(S_j)$, $\Delta=T-T_S$, $K_f=(1-\sum p_j^2)/2$. The left side of [Turn 25, (2)](dag_turn25_trackA.md) is at least $(\sum p_j^2/\theta_j-\sum p_j^2)/2$ with capacities $\sum_{j:k\in C_j}\theta_j\le1$. The right side is at most $\Delta-R/(5-q)$.

On **each** of Mirror14, Z31, Z31edit, Z31binary and Z63extra, labels $0\to1$ have distinct intersecting targets. Set $x_0=x_1=1/2$, all other entries zero. The two positive capacities sum to at most one. Cauchy gives $\sum p_j^2/\theta_j\ge1$, attained with equal halves when zero-mass targets are omitted. All gap terms vanish. The optimum left side is $K_f=1/4$, while the right side is at most zero. With $v=0$ the actual (1) is equality. This also gives the general obstruction for a charged overlapping gap pair, since there $\Delta=K_f=1/4$ and the second upper bound in Turn 25 is $[K_f+(4-q)\Delta-M-R]/(5-q)<K_f$.

The loss occurs even earlier. Write $P(H)=\sqrt{\|v_H\|^2+\kappa T(H)}$. Before either Cauchy or capacities, the old two upper estimates are
\[
 M+\sum p_j P(S_j),\qquad R+\sum p_j P(C_j).
\]
Both strictly exceed $N P(V)$ on each line below. Use unnormalized inputs, $N=\sum x_i$, with unlisted coordinates zero. Entries are given as label followed by mass in parentheses.

| Control | $x$ | $v$ |
|---|---|---|
| Mirror14 | 0(4), 1(3), 2(6), 12(4), 13(5) | 0(1), 1(1), 2(2), 4(2), 12(1), 13(1) |
| Z31 and Z31edit | 17(4), 24(1), 25(4) | 2(2), 17(1), 25(1) |
| Z31binary | 20(4), 24(6), 26(5) | 20(1), 24(2), 26(1), 28(3) |
| Z63extra | 18(2), 33(2), 34(5) | 34(1), 35(2) |

The lab rounds each local square root **down** to an integer multiple of $10^{-6}$ by integer square root, then squares the resulting lower bound and compares integers. It separately evaluates the true minimum expression and verifies (1) on the same inputs. These strict counterexamples apply to the indicated SCC assignment and estimates.

### Theorem 1 · PROVED · Four selected exits at three

For each $i$ select four distinct successors $L_i=(j_1,j_2,j_3,j_4)$. Let $D_{il}=O_i\cap O_{j_l}$. Assume the following.

1. Within each row the four $D_{il}$ are disjoint.
2. The products $D_{i1}\times D_{i3}$ and $D_{i2}\times D_{i4}$ describe gaps. Across all these products each unordered pair occurs at most once.
3. Different $L_i$ intersect in at most one label.
4. For each unordered gap there are at most five two-step paths in both directions combined whose first exit is selected at their root.

Then $D_{3,1}\ge0$ for every input and price.

**Proof.** Holding handles $T\ge K/3$. Uniform shipment to each list costs at most $E/4+5T/4=K/4+T$. Indeed internal paths use each outgoing endpoint at most once, and an external two-step endpoint is a gap by triangle exclusion. Its squared norm is at most $\rho/4+(1-\rho)/16$ by the intersection condition. Thus (2) holds if
\[
 K/4+\tau^2\le \tau\sqrt{(5-\rho)/8}.
\]
This is true throughout $(1-\sqrt\rho)/(2\sqrt2)\le\tau\le\sqrt{K/3}$ by convexity of the difference. At the lower endpoint the left side equals $\tau/\sqrt2$. At the upper one it suffices that $49K\le6(5-\rho)$, which follows from $K=(1-\rho)/2$.

For smaller $\tau$, call the internal costs $a,b,c,d$ in list order, so $a=x(D_{i1})$ and similarly. Put $T_i=ac+bd$. Send half the row to each opposite pair. On costs $r,s$ choose conditional probabilities $s/(r+s),r/(r+s)$, using halves at zero denominator. If $C$ is the conditional cost and $P$ the sum of squared probabilities, then
\[
 C^2\le(4/3)rs(1-P/2).
\]
Indeed the difference of right and left is $2rs(r-s)^2/[3(r+s)^2]$ off the zero case. Cauchy combining the pairs gives the internal row cost $C_i^2\le(2/3)T_i(1-\|u_i\|^2)$. Every coordinate is at most $1/2$.

Set $B_x=\sum x_i^2(1-\|u_i\|^2)\le3\rho/4$. Cross inner products are at most $1/4$, hence $1-\|u\|^2\ge B_x+3K/2$. Since $\sum T_i\le T$, the total internal cost is at most $\sqrt{(2/3)B_xT}$. External cost is at most $2T$, because each directed gap receives at most a full row probability. The remaining budget suffices by
\[
 \sqrt{2/3}\big(\sqrt{B_x+3K/2}-\sqrt{B_x}\big)
 \ge(1-\sqrt\rho)/\sqrt2\ge2\tau.
\]
The first inequality substitutes the largest allowed $B_x$ into a decreasing difference. This proves (2). $\square$

**Z31.** On $\mathbb Z/31$ take outgoing steps $1,2,3,4,8,9,16,17$. Select $3,4,9,17$ in that order, translated at each root. Internal exit offsets are $\{4\},\{8\},\{17\},\{2,3\}$. The charged gaps have distinct absolute cyclic differences $13,6,5$. The six positive differences of the list are $1,6,14,5,13,8$, distinct up to sign. At gap offsets $5,6,7,10,11,12,13$ the combined external counts are $4,4,2,3,5,5,4$. These are integer incidence checks. Thus Z31 satisfies radius one **despite all 403 charged intersecting source pairs**.


### Theorem 2 · PROVED · Five-cycles at four

Suppose each $O_i$ induces a directed five-cycle, distinct rows have at most one common exit and each directed gap admits at most three two-step paths. Then $D_{4,1}\ge0$ for all weights.

**Local proof.** The five costs internal to $O_i$ are the five masses shifted cyclically. The gap graph on these costs is itself a five-cycle. Write $T_i=T(O_i)$. There exists a row law of coordinate cap $1/3$ with internal mean $C_i$ satisfying
\[
 4C_i^2\le T_i(1-\|u_i\|^2).                                    \tag{3}
\]
Sort costs $a\le b\le c\le d\le e$. If $c=0$ use the cheapest three uniformly. Otherwise scale to $c=1$ and set $r=(a+b)/2,\ s=d+e-2$. Then
\[
 T_i\ge 1+4r+2rs.
\]
Indeed, after flattening $d,e$ to one the gap cost is $1+2a+2b$ if the two cheapest are nonadjacent in the gap cycle and larger by $(1-a)(1-b)$ otherwise. Each restored increment has coefficient at least $a+b$.

Uniform on the cheapest three works when $1+4r+2rs\ge(2/3)(2r+1)^2$. Otherwise $r>2/3$ and $0\le s<(8r^2-4r-1)/(6r)\le1/2$. Give each of the two cheapest mass $z=\min(1/3,1-4r/(2r+3+s))$ and each other label $(1-2z)/3$. Here $1/5\le z\le1/3$. Without clipping,
\[
 4C_i^2/(1-\|u_i\|^2)=(2r+3+s)^2-4\big(2r^2+3(1+s/3)^2\big).
\]
The lower bound on $T_i$ exceeds this expression by $4(1-r)^2+2(1-r)s+s^2/3$. When clipped the required sign reduces to
\[
 5(1+4r+2rs)-3(2r+1+s/3)^2=-12r^2+8r+2+(6r-2)s-s^2/3\ge0 .
\]
The right side increases in $s$ on this range. At the lower endpoint $\max(0,4r-3)$ use the unclipped formula if $r\ge3/4$. Otherwise evaluate at zero, where the concave quadratic is positive at both ends of $[2/3,3/4]$. This proves (3).

**Global proof.** Uniform on all five costs at most $(E+3T)/5=(K+2T)/5$, since opposite two-step paths on a gap would make a four-cycle. Its squared norm is at most $1/5$ by convexity. If it and holding both fail (2), then $\tau^2<K/2\le1/4$ and $K+2\tau^2>\sqrt5\,\tau$. The larger root lies above $1/2$, so
\[
 \tau<2K/(\sqrt5+\sqrt{5-8K}).
\]
Use the local laws (3). A gap belongs to at most one $O_i$, so $\sum T_i\le T$. Now $B_x=\sum x_i^2(1-\|u_i\|^2)\le4\rho/5$. Cross inner products are at most $1/9$, giving $1-\|u\|^2\ge B_x+16K/9$. The internal cost is at most $\sqrt{B_xT}/2$ by Cauchy. The external cost is at most $T$ by return exclusion. To finish it suffices that $2\tau\le\sqrt{B_x+16K/9}-\sqrt{B_x}$. Rationalize this difference and use
\[
 \sqrt{B_x+16K/9}+\sqrt{B_x}
 \le (4/9)(\sqrt5+\sqrt{5-8K}).
\]
Indeed $B_x+16K/9\le4/5+8K/45\le8/9<80/81$ and $B_x\le4(1-2K)/5\le16(5-8K)/81$. This proves (2). $\square$

**Z31binary.** The steps $1,2,4,8,16$ modulo 31 give the internal five-cycle by doubling. The positive ordered differences are distinct even up to sign by their binary strings, and an off-diagonal sum of two distinct powers has at most two ordered representations. The repeated-power sums are arcs. A sum of at most four steps cannot be zero modulo 31, since the only positive multiples in range are 31 and 62, of binary weight five. The hypotheses hold. This proves radius one despite 310 charged intersecting pairs.

**Unbounded order.** Both results pass to arbitrary nested substitutions of certified graphs at the same cutoff. For a block of mass $x_i$ use price $\sqrt{\|v_{\rm block}\|^2+\kappa T(\mathrm{block})}$. Its weighted mean of internal minima is at most this price by homogeneity, and its least row cost is also at most this price, including at zero mass. Every row of an adjacent block is available at an outer exit. Thus after adding external masses, the mean of the minima in the source block is at most the outer local minimum with these prices. Apply (1) to the quotient and split internal from external gaps. A short directed cycle crossing blocks would project to a short closed walk, so girth is preserved. This gives, for example, arbitrarily deep vertex-transitive products with sinkless outgoing neighborhoods.

## 2. Why the long conditioning traces terminate

Use the homogeneous column with coordinates $(b,t,y)$, putting $d=b-\mathbf1^Ty$ and $Y=\mathbf1^Ty$. Retain $b,t,y,s,b\mathbf1-t,d\ge0$ and $f=0$, where
\[
\begin{array}{c|cc}
 &s&f\\\hline
 V&At+y-b\mathbf1&Ft-qhA^Ty\\
 Q&Bt-b\mathbf1&hLt-hB^Ty .
\end{array}                                                       \tag{4}
\]
For the threshold use $t=qx$ and the residual $y$. A first failure has positive input by deletion, so differentiation gives $f=0$. One may first truncate at $t_i=1$ without increasing cost. For the cover use $t=z$ and multipliers $y=\mu$ with the factor two absorbed. There $Q<1$ gives the input cap. In each case pairing stationarity with $t$ gives value $Y$ at $b=1$ under $y_is_i=0$.

A nonzero column has $b>0$. Normalize it to one. For two columns, symmetry yields
\[
 Y+y^Ts'=Y'+(y')^Ts .                                             \tag{5}
\]
Use $y^T(At'+y')=t^TFt'/(qh)+y^Ty'$ or $y^TBt'=t^TLt'$. In the pure linear rule, infeasibility of $s_i=0$ forces $y_i=0$ and conversely. Indeed the column conditioned by $y_i$ has the same signs by the entrywise products, the same equations and zero $s_i$ by $[s_i y_i]=0$. A trivial cone kills that column. This reasoning uses no PSD inequalities.

A stall requires a deficient column and separate witnesses to both zero faces of each unassigned pair, all on the same assigned face. This is sufficient too, since no pivot can remove any member of that subcone. We may additionally assign any side identically zero there. A stall need not give a degree-two feasible matrix.

### Theorem 3 · PROVED · Eliminate rows by packing, then price the remaining rows

Let $P$ contain all labels still allowed positive price. For $V$ eliminate $i$ from $P$ if there are $\xi\ge0,\ a\ge0$ with
\[
 A^T\xi\le A_{i,:}^T,\qquad \xi_j-\mathbf1_{j=i}\le a\quad(j\in P),
 \qquad \sum\xi_j>1+a .                                          \tag{6}
\]
For $Q$ the corresponding test is $B^T\xi\le B_{i,:}^T$ and $\sum\xi_j>1$. In the first case $s_i=0$ would imply $\sum\xi_j\le t(O_i)+\xi^Ty\le1+aY$. In the second, $\sum\xi_j\le(Bt)_i=1$. Both are impossible. These are simultaneous implications in the pre-round cone. In particular three disjoint open rows contained in $O_i$ suffice for $V$. Two disjoint closed rows there suffice for $Q$, since each takes at least $1/q$ of the input in $O_i$.

After any such round, for nonnegative tokens $X,D$ with $\sum D=N>0$ use the respective test
\[
\begin{array}{c|cc}
 V&FX\ge hA^TD &(qAX+D)_P\le N\mathbf1\\
 Q&hLX\ge hB^TD &(BX)_P\le N\mathbf1 .
\end{array}                                                       \tag{7}
\]
Indeed $hD^Ts-X^Tf+hN d\le0$ coefficientwise after suppressing the deleted price coordinates. This proves termination. The $Q$ price also allows signed $X$. In particular with a probability $\eta$, $\xi=B^{-1}B^T\eta$ and $w=((q-1)\xi+\eta)/q$, use $D=\eta,\ X=w,\ N=1$. Writing $r=(L-B)\xi,\ u=(L-B^T)\eta$ gives $1-Bw=hu/q$ and $Lw-B^T\eta=((q-1)r+u)/q$. Only $u_P\ge0$ is needed with the full combined margin. The reduction to $P$ is the point of the conditioning step.

**The recorded serial extremes.** The lab retains the outgoing bit masks for representative maxima in the two adaptive searches at three, the adaptive covering searches at four and five, and the block threshold search at three. The three nineteen-step graphs are relabelings of the transitive tournament of order 20. For **any** graph with a sink $j$, the $Q$ cap forces $t_j=1$, so every predecessor has $s_i\ge q-1$ and is killed immediately. Then $y_j=(Lt)_j\ge1$. For $V$ a sink already costs one. In a transitive tournament this accounts for all nineteen nonsink prices at once.

The six-step threshold examples have orders 14 and 20. In the original serial pivot order the killed prices are respectively $(4,3,6,7,2,1)$ and $(9,8,10,13,12,11)$. Every one of these implications already holds in the original cone. Test (6) kills labels 0 through 7 on the former and 4 through 13 on the latter. The lab verifies (7) afterwards, including the corresponding covering tests. Thus these long traces conceal a single round of parallel eliminations.

For reproduction, the two six-step inputs in the same order have masks
~~~
16142 16140 16152 16176 16192 16336 16259 16135 512 1024 10240 12544 512 4352
491570 491572 491576 491569 1015904 1016000 1032576 1032960 1048079 1047583 1034303 1036351 1040447 1033279 163855 65536 655360 262144 557056 16384
~~~

**An arbitrary substitution with strict deficient columns for both problems.** Use the graph with row masks
\[
 (7686,15884,15896,16176,16224,16321,16259,16135,2561,1024,10240,4096,8704,256).
\]
This is Relax14. Replace label 0 by **any** nonempty three-free graph using complete joins. Under $V$, rows 9, 10 and 11 have disjoint exit sets $\{10\},\{11,13\},\{12\}$ contained in every row 1 through 7. Under $Q$ the disjoint closed rows 9 and 11 lie also in every replacement row. Thus the seven prices are killed for $V$, and all eight original positions including the entire replacement are killed for $Q$. The tokens for (7) have support on 8 through 13 only.
\[
\begin{array}{c|r|c|c}
 &N&X&D\\\hline
 V&12&(2,0,1,0,3,0)&(0,5,0,3,0,4)\\
 Q&70&(21,3,9,0,0,7)&(0,24,0,30,0,16).
\end{array}
\]
The inequalities on a replacement row copy the old zero-token row, and the other labels acquire only zero tokens. The lab checks the coefficients directly.

Both initial columns are genuinely deficient. For $V$ put $t=1$ on $3,8,9,10,11,12,13$, zero elsewhere, and $y=(e_5+e_7)/3$. For $Q$ the following numerators use denominator 69072 in the original ordering.
~~~
t    0 6300 0 7872 5572 1596 3256 0 18312 19617 16485 19617 16485 14136
y    0 0 5880 0 6832 0 6376 21204 0 0 0 0 0 10962
~~~
Repeat the two initial zeros at every replacement label. The equations and signs persist for exactly the same reason. This proves a one-round termination result with an arbitrary induced core and strict witnesses against both initial column tests. It excludes a full positive failure on these graphs. It makes no assertion about threshold validity on an arbitrary core by itself.


### Theorem 4 · PROVED · A false stall needs two distinct slack directions to repair every failed sign

Consider any surviving face of (4). Let $I_0$ be the labels assigned $y_i=0$, $J_0$ those assigned $s_i=0$, and $R_0$ the remaining labels, resolving double zeros to either assigned side. For a stall assume the two face witnesses at every remaining label. Here is a graph-only obstruction to a **false** stall, meaning one without an actual complementary deficient point on that face.

For $Q$ let $U=B^{-1},\ T_B=U^TLU$ and $v_0=T_B\mathbf1$. Then
\[
 t=U(\mathbf1+s),\qquad y=v_0+T_Bs,\qquad
 s_{I_0}=-T_B[I_0,I_0]^{-1}\big(v_{0,I_0}+T_B[I_0,R_0]u\big),
 \quad s_{J_0}=0,\quad s_{R_0}=u.                               \tag{8}
\]
All inverses in (8) exist. Indeed $B\equiv I\bmod q$, and over the rationals localized away from $d_q=q/\gcd(q,h)$ the matrices $B,U,L,T_B$ reduce to the identity modulo $d_q$. Each indicated determinant is therefore a unit there. For $V$ the same conclusion below holds when the restricted linear equations have a unique signed solution for each $u$. Equivalently one can solve $Ft=qh A^Ty,\ At+y=\mathbf1+s$ with the displayed zeros directly. Uniqueness is a hypothesis for this version of the $V$ test.

Write all column signs including the deficit as $c+Mu\ge0$, with $u\ge0$. At $u=0$ denote the signed solution by superscript zero. Then
\[
 Y=Y^0+(y^0_{R_0})^Tu.                                           \tag{9}
\]
Indeed (5) also holds for signed solutions, and $s^0$ is supported on $I_0$. A false stall must have some negative entry in $c$. Otherwise the baseline is complementary and feasible. If its deficit is positive we have an actual failure. If zero, (9) rules out any strict deficit.

For **every** $\alpha\ge0$ with $\alpha^Tc<0$, the row $\alpha^TM$ must be strictly positive in at least two distinct coordinates. Otherwise the witness setting the sole repairing coordinate to zero is impossible. More precisely, let $b_j$ be any valid finite upper bounds on $u_j$, for example $|O_j|$ for $V$ or $q|O_j|$ for $Q$ by the caps. Then
\[
 -\alpha^Tc\le\sum_j b_j(\alpha^TM)_j^+
                     -\max_j b_j(\alpha^TM)_j^+.                  \tag{10}
\]
Use the witness omitting the largest term. This is simultaneous over all nonnegative combinations, including combinations of input and price signs. In fact the two-positive-coordinate test over all combinations is **exact for the collection of slack-zero faces** when $R_0\ne\varnothing$. Infeasibility with $u_i=0$ gives by Farkas a nonnegative combination of negative intercept and all coefficients outside $i$ nonpositive. Price-zero faces require their own test, obtained by appending the opposite price sign. The strict deficit still requires a separate witness.

For instance if $Y^0\ge1$, some flexible price must start negative by (9). Its row in the Schur complement of $T_B[I_0,I_0]$ on $R_0$ needs a positive off-diagonal coefficient, and at least two if its diagonal is nonpositive. A symmetric Schur block with all off-diagonals nonpositive thus rules out this kind of stall regardless of rank or order. More generally no false stall with at most one flexible pair is possible. This last conclusion also holds for singular $V$ systems: take the one slack-zero witness as the baseline in (5). It is complementary and minimizes $Y$ on that face.

**Singular systems.** More generally choose any signed baseline over $u=0$ if one exists and parameterize the equations with additional free coordinates. Equation (9) persists. For the sign test, allow nonnegative combinations annihilating the free columns. Equivalently apply the linear alternative before eliminating the equations. The invertible graph formula (8) is specific to the nonsingular case.

**OPEN.** None of these statements shows that two or more repairs must be jointly incompatible in general. The lab's hunter actually tries both zero faces in each surviving cone. It would retain the common equations, strict point and the separate exact face witnesses on a stall. The tested strong inputs without adjacent transitive twins all terminated, as detailed in §5.

## 3. Covering curvature and signed corrections

Choose a least-order failure and minimize $Q$ over its covers and all legal graphs of that order. Existence follows from $Q(z)\ge\|z\|^2$ on the nonnegative orthant. A zero coordinate permits deletion, and restriction to a terminal component preserves coverage without increasing cost. Hence $z>0$ and the graph is strong. With $S=\{i:s_i>0\},\ H=\bar S$ write
\[
 s=Bz-\mathbf1,\quad Lz=B^T\mu,\quad \mu\ge0,\quad\mu^Ts=0,\quad
 m=Q(z)=\mathbf1^T\mu=1-\delta<1.
\]
The covering rows are independent. The equations follow from first variations in their coordinates and pairing with $z$. Put
\[
 p=U\mathbf1,\quad \lambda=U^T\mathbf1,\quad P=\mathbf1^Tp,\quad
 T_B=(q\lambda\lambda^T-U-U^T)/h,\quad
 v_0=((qP-1)\lambda-p)/h,\quad m_0=(qP^2-2P)/h .
\]
Then $m_0=Q(p),\ \mu=v_0+T_Bs$. Set $C=T_B[S,S]$. Free variations give $C\succeq0$ and the modular argument of (8) gives $C\succ0$. Therefore
\[
 Cs_S=-v_{0,S},\qquad m=m_0-s_S^TCs_S,\qquad
 s_S\equiv-\mathbf1,\quad \mu,z\equiv\mathbf1_H,\quad m\equiv |H|
 \pmod{d_q}.                                                       \tag{11}
\]
In particular $\mu_H>0$. Here and below the corresponding empty-block formulas are allowed. Since $m_0\ge m>0$, $P\notin[0,2/q]$.

### Theorem 5 · PROVED · A centered spectral and minor obstruction

[Track C Turn 24, §7](dag_turn24_uhp_datg.md) tests signed directions through a boundary point, and [Turn 26, §§1–2](dag_turn26_uhp_datg.md) gives the singular-value formulation. For the cover the relevant space includes **one more dimension** than the free slack space.
\[
 \mathcal W=\{x:(Bx)_H\text{ is constant}\}
 =\operatorname{span}\{z\}\oplus U\mathbb R^S
 =\operatorname{span}\{p\}+U\mathbb R^S .
\]
Here $\mathbb R^S$ is extended by zero. The first direct sum is $L$-orthogonal since $z^TLUe_j=\mu_j=0$ on $S$. Its two forms are $m>0$ and $C\succ0$. Consequently
\[
 |S|+1\le n_+(L),\qquad |S|\le n_-(B+B^T)
     =\#\{\text{eigenvalues of }A+A^T<-2/q\}.                     \tag{12}
\]
Indeed on the $|S|$-dimensional centered part of $\mathcal W$, $hL=qJ-B-B^T$ gives $x^TBx<0$ for $x\ne0$. Hence
\[
 q^2\|Ax\|^2=\|Bx-x\|^2>\|Bx\|^2+\|x\|^2 .
\]
At least $|S|$ singular values of $A$ exceed $1/q$, so $\operatorname{rank}A\ge |S|$. A complex eigenvector in this part of the space has $\Re\lambda_A<-1/q$, equivalently $\Re\lambda_B<0$, by testing its real and imaginary parts. No invariance of the space under $A$ is assumed. The unrestricted threshold singular floor does not follow here.

Define $D=U-p\lambda^T/P$. For $w$ supported on $S$, $x=Dw$ is centered and $Bx=w-\mathbf1\lambda^Tw/P$. This map is injective there since $H$ is nonempty. Hence $\operatorname{sym}D[S,S]\prec0$ by $x^TBx=w^TDw$. For every $J_0\subseteq S$, let $B_0=B[\bar J_0,\bar J_0],\ P_0=\mathbf1^TB_0^{-1}\mathbf1$. Then
\[
 \det D[J_0,J_0]=\frac{\det B_0}{\det B}\frac{P_0}{P},\quad
 \operatorname{sgn}(\det B_0\,P_0)=(-1)^{|J_0|}\operatorname{sgn}(\det B\,P),
 \quad P_0\notin[0,2/q].                                          \tag{13}
\]
To see this, subtract $U[:,J_0]U[J_0,J_0]^{-1}p_{J_0}$ from $p$. The result is the zero-extended deletion equalizer. Its mass is $P-\lambda_{J_0}^TU[J_0,J_0]^{-1}p_{J_0}$. Apply the determinant lemma and Jacobi's complementary minor identity. The sign follows from the negative definite symmetric part, by deforming the skew part to zero without singularity. The deletion equalizer belongs to $\mathcal W$ and has positive cost $(qP_0^2-2P_0)/h$, proving the last test.

For one slack $i$ these give $P_i=P-p_i\lambda_i/U_{ii}$ and $P U_{ii}P_i<0$. In particular when $P>0$ one needs $\lambda_i p_i>P U_{ii}$. Also $t=s_i=-v_{0,i}/C$, where now $C=(T_B)_{ii}>0$, and $m=m_0-v_{0,i}^2/C\equiv n-1\bmod d_q$. Thus these tests require just signed graph solves.

### A full signed boundary ellipsoid

**PROVED.** An auxiliary choice separates the threshold-style principal-minor test from global KKT. On a least-order failing graph choose a violating cover with as few positive slacks as possible and minimize on that closed face. Its fixed tight multipliers might be signed. The free equations, positive free curvature, (11) apart from positivity of tight multipliers, and the spectral conclusions above still hold. With $U_S=U[:,S]$,
\[
 r^TCr<\delta\quad\Longrightarrow\quad s_S+r>0,\quad z+U_Sr>0.      \tag{14}
\]
Follow the line to the first equality. Its cost is $m+\theta^2r^TCr<1$ for $0\le\theta\le1$. Losing an input contradicts proper validity and losing a slack contradicts the minimal choice. If $D_0$ stacks $I$ above $U_S$ and $b_0$ stacks $s_S$ above $z$, then
\[
 \delta(D_0 C^{-1}D_0^T)_{jj}\le b_{0j}^2,\qquad
 D_0 C^{-1}D_0^T\le b_0b_0^T/\delta\quad\text{entrywise}.
\]
These follow by the support function of an ellipsoid and Cauchy. The homogeneous matrix
\[
 G=\begin{pmatrix}m_0-1&v_{0,S}^T\\v_{0,S}&C\end{pmatrix},\qquad
 G^{-1}=\begin{pmatrix}-1/\delta&-s_S^T/\delta\\
                  -s_S/\delta&C^{-1}-s_Ss_S^T/\delta\end{pmatrix}
\]
has exactly one negative eigenvalue and entrywise nonpositive inverse. Every proper principal submatrix of $G$ is PSD. In fact the form is $r^TCr-\delta b^2$ after writing the free scores as $bs_S+r$. Fixing any one free score or input to zero gives nonnegativity by (14), and fixing $b=0$ gives positive free curvature. For a **global** one-slack minimum with $m_0\ge1$ the same argument works directly since a zero slack gives cost $m_0$. In particular
\[
 C z_j^2\ge\delta U_{ji}^2
\]
for either sign of the inverse entry.


### Theorem 6 · PROVED · Signed Schur test and the packing split

Return to the genuine global minimizer. For any score direction $w$ with $w_H\ge0$ and $w_S$ signed, put
\[
 x=\mu^Tw,\quad a_*=\max(0,\max_{i\in S}(-w_i/s_i)),\quad
 \alpha=\max(0,\max_j[-(Uw)_j/z_j]).
\]
If $\alpha\ge a_*$ and $\alpha>0$, then $z+Uw/\alpha$ is a cover with a zero input. Deleting zeros gives $w^TT_Bw+2\alpha x-\delta\alpha^2\ge0$. At $\alpha=0$ use $Uw\ge0$. If $\alpha<a_*$ the first boundary is a slack and global minimality gives $w^TT_Bw+2a_*x\ge0$. Thus
\[
 w^TT_Bw+\max(x^2/\delta,\,2a_*x)\ge0.                          \tag{15}
\]
For nonnegative $w$ this proves copositivity of $T_B+\mu\mu^T/\delta$.

With $S=\{i\}$, put $w_H=d\ge0,\ w_i=-u,\ x=\mu_H^Td,\ b=(T_B)_{iH}d,\ a=d^TT_B[H,H]d$ and $B_*=Ctx/(2\delta)$. Minimizing the left side of (15) over **all real** $u$ gives
\[
 a\ge
 \begin{cases}
 b^2/C-x^2/\delta & b\le B_*,\\
 btx/\delta-Ct^2x^2/(4\delta^2)-x^2/\delta & B_*\le b\le B_*+x/t,\\
 (b-x/t)^2/C & b\ge B_*+x/t .
 \end{cases}                                                      \tag{16}
\]
Indeed the two quadratics join at $u=tx/(2\delta)$ and have unconstrained minima at $b/C$ and $(b-x/t)/C$ respectively. This includes positive mixed entries that the nonnegative Schur substitution misses.

**Deletion constraints used with (16).** For a vertex $j$ and a signed input correction $r_j=0$, require $z_{-j}+r_{-j}\ge0$ and $(Br)_{-j}\ge qz_j\mathbf1_{I_j}-s_{-j}$. The exact necessary test on that deletion is
\[
 -\delta+z_j^2-2z_j(Lz)_j+2\mu^TBr-(2q/h)z_j r(F_j)+Q(r)\ge0 .  \tag{17}
\]
Expand $Q(z-z_je_j+r)-1$. In particular with no correction the cost is at least $(1-qz_j)_+^2$ by testing that threshold. For one slack $i$, it has a tight predecessor since $(Lz)_i=q\mu(I_i)>0$. Thus $qz_i<1$. Every predecessor of $i$ is tight, and the unrepaired tests at $i$ and its predecessors are
\[
 \delta+(q^2-1)z_j^2+2z_j(Lz)_j\le 2qz_j+(qz_j-1)_+^2.
\]
The positive part vanishes at $i$ and throughout $I_i$, since the only possible exception has sole predecessor $i$.

To see uniqueness of the exception, put $Z=\sum z$, $\gamma=qZ-1$, $a=z+h\mu$. Directly
\[
 B^Ta=\gamma\mathbf1-s,\quad La=qm\mathbf1-B\mu,\quad
 \gamma^2=1+qhm+2qz^Ts,\quad Q(a)=m(1+qhm).                      \tag{18}
\]
The first two use $hL=qJ-B-B^T$. The third follows by expanding $hQ(z)$ and the last by pairing $La$ with $a$. A label $j$ without a tight predecessor has $\mu_j=(Lz)_j\ge z_j$ and $(q-1)\mu_j\ge a_j=\gamma-qz_i>\gamma-1$. Two such labels contradict $1+qhm>(1+(q-1)m/2)^2$, using $4qh-4(q-1)-(q-1)^2=(q-3)(3q-1)$ and $m<1$. Summing the deletion tests gives
\[
 (n-2)\delta+(q^2-1)\|z\|^2\le2\gamma+(qz_j-1)_+^2
\]
with only that possible exceptional term. In particular this bound and (16) constrain the same deficit.

**Pure branch.** If $m_0<1$, moving from $z$ to $p$ has cost $m+\theta^2(m_0-m)<1$ for $0\le\theta\le1$. A first vanishing input would contradict proper validity. Thus $p>0$ and $2/q<P<1$. This is a strict weighted CH failure on the same graph. Every proper graph in either orientation satisfies weighted CH, since scaling a witness to a cover of mass below one would violate the corresponding $Q$.

For completeness put $K_B=B-J$. If $K_Bw>0$ for some $w\ge0$, then $w>0$ by proper validity. Any nonzero kernel direction could be followed with one sign to a zero, so $K_B$ is invertible. A negative entry in $K_B^{-1}$ would similarly allow adding a positive multiple of an inverse column up to a first zero. Hence $H_B=K_B^{-1}\ge0$, and normalizing $H_B\mathbf1,H_B^T\mathbf1$ by one plus their common total gives $p,\lambda>0$ of mass below one. This argument works in either orientation.

In fact all off-diagonal entries of $H_B$ are positive using only the proper **covering** assertions. For $k\ge0$ put $w=H_B k,\ \sigma=\sum w$. Then $Bw=\sigma\mathbf1+k$ and $h(Q(w)-\sigma^2)=-2w^Tk$. If any input is zero this forces $w^Tk=0$. A zero $(H_B)_{ij}$ for $i\ne j$ gives $(H_B)_{jj}=0$ by $k=e_j$ and $(H_B)_{ii}=0$ by reversal. Taking $k=e_i+e_j$ then gives $(H_B)_{ji}=0$. Both columns vanish on $\{i,j\}$ and elsewhere are proportional to the same principal equalizer, contradicting independence.

**Packing branch.** If $m_0\ge1$, the preceding inverse argument excludes strict weighted CH witnesses in both orientations. The linear alternative gives probabilities $w,\eta$ with $Bw\le\mathbf1,\ B^T\eta\le\mathbf1$. For **every** such pair (18) and $Bz=1+s$ give
\[
 s^Tw\ge(q-1)(Z-1)+h\delta,\qquad s^T\eta\le Z-1.                 \tag{19}
\]
The first follows by testing $Bw$ against $a$ and the second by testing $B^T\eta$ against $z$. If $S\ne\varnothing$ then $Z>1$. Equality would force $B^T\eta=\mathbf1$ by $z>0$, with $\eta_S=0$, impossible since $\lambda\equiv\mathbf1\bmod q$. For one slack,
\[
 \boxed{\ \min_{w:\,Bw\le\mathbf1} w_i >
       (q-1)\max_{\eta:\,B^T\eta\le\mathbf1}\eta_i\ }               \tag{20}
\]
where both domains are probabilities. The gap is at least $h\delta/t$. Thus even a single pair with the opposite local ratio excludes this slack label, without a shared packing. Also $2z_it=(qZ+h)(Z-1)+h\delta$ by (18), so $(Z-1)/t<z_i/(q-1)$. If $m_0=1$, the segment to $p$ gives $p\ge0$, with zeros excluded modulo $q$, so $P=1$. Testing the reverse pack against $p$ forces it to equal $\lambda$, also positive. Both packing polytopes are then singletons.

### Signed reverse repair, including the light range

For a signed $r$ with $a+r\ge0,\ B^Tr\ge s$, (18) gives the exact numerator
\[
 N(r)=Q(a+r)-m\gamma^2=Q(r)+2(La)^Tr-2qm z_i t                 \tag{21}
\]
at one slack. It must be nonnegative by the choice across both orientations. For $r\ge0$ the best correction is supported on a transitive clique in $\{i\}\cup I_i$. Indeed strict coordinatewise monotonicity removes all other labels and forces $\sum B_{ji}r_j=t$. Two occupied gap predecessors have equal coefficients here and negative second derivative $4(1-q/h)$ at fixed sum. On each clique $C_0$, $L$ restricts to $I$, so the only interior candidate has
\[
 r_j=\theta B_{ji}-(La)_j,\qquad
 \theta=(t+\sum_{C_0} B_{ji}(La)_j)/\sum_{C_0} B_{ji}^2 .
\]
Ignore negative candidates and include smaller cliques. This recovers [Turn 25, (8)](dag_turn25_trackA.md).

Signed repairs have a simple exact parametrization. Put $a+r=\gamma(\lambda+U^Tw)$ with $w\ge0$ and $\lambda+U^Tw\ge0$. Test the reverse cost
\[
 m_0+2(UL\lambda)^Tw+w^TULU^Tw\ge m .                            \tag{22}
\]
On each axis $w=\tau e_j$ the signs cut out an explicit interval and the test uses its endpoints and any convex stationary point. This includes repairs reducing individual input coordinates. It does not require $\lambda\ge0$.

**KILLED / BARRIER · Exact controls.** In all three examples below the original point is a strict positive local minimum with one slack, and
$z_i\le [1-(1-1/q)^{q-2}](q-1)\gamma/(q^2 h m)$, the light range of Turn 25. Each has $m>1$. The lab checks the positive multipliers on every tight row and $C>0$, which suffice for strict local minimality in slack coordinates. The best nonnegative correction has strictly positive numerator on each.

| $q$ | Outgoing masks | $i$ | $m$ | Reverse result |
|---:|---|---:|---:|---|
| 3 | 6,4,8,48,3,3 | 0 | $64775/57529$ | global minimum $29216/25921>m$ |
| 4 | 2,4,8,48,65,65,3 | 6 | $9252174/8725217$ | global minimum $4453790/4198401>m$ |
| 5 | 2,4,8,112,224,128,128,1 | 4 | $441960646/429355333$ | signed repair achieves $1<m$ |

At three the minimizer is $(41,0,38,47,20,20)/161$, and at four it is $(0,413,397,461,205,205,409)/2049$. At five use $y=(1,1,1,1,1,0,0,1)/6$ and $r=\gamma y-a$. This $r$ has a negative entry and $N(r)=\gamma^2(1-m)<0$. Thus a signed correction can do strictly more, while the first two cases defeat every signed correction under the local hypotheses alone.

**Completeness of the two global checks.** Choose a reverse optimum on a face of minimum dimension, with positive support $X$. Select independent tight covering rows on those columns, forming $G$. Tangent stationarity gives $(hL)_{XX}y_X=G^T\nu,\ Gy_X=\mathbf1$. Every occupied column must be hit because the left side is positive. The tangent form is PSD and nonsingular. A null direction would have zero first and second variation and could be followed to a smaller face with unchanged cost, using boundedness of the sublevel set. The bordered linear system is therefore nonsingular. Enumerating supports and all independent tight-row bases, retaining feasible solutions, includes this optimum. The lab uses exact integer systems and permits extra candidates with signed multipliers, which are still covers. No floating pruning is used for either global minimum.

**OPEN.** Equations (11)–(22) leave the pure branch and a local packing-separation branch. The examples above do not have the strict failure sign and do not decide these branches.


## 4. Paired laws and walks with repeated two-step endpoints

Let $0\le D\le A$ be any fractional matrix on the binary support. Suppose there are probabilities $p,p'$, $0<c<1$, $b_1,b_2>0$ with
\[
 b_1b_2=1+qhc,\quad u=p+b_1p',\quad v=p'+b_2p,\quad
 Du+cp=\mathbf1,\qquad D^Tv+cp'=\mathbf1.                         \tag{23}
\]
In this section $v$ is the reverse input. Put $y=cp,\ \epsilon=1-c,\ F_D=J-I-D-D^T$. Since $b_1v=u+qh y$, substitution gives $(F_D+\epsilon I)u=qhD^Ty$. Pairing with $u$ yields
\[
 V_D(u/q;1)=c-\epsilon\|u\|^2/(qh)<1 .
\]
Increasing entries to the binary support decreases both terms. Thus any all-weight threshold proof on a binary graph rules out the entire box. In particular Theorems 1 and 2 and their substitutions exclude (23). A proof at cutoff four also gives the threshold assertion at three on the same support, since decreasing $q$ decreases $qAx$ and increases $q/(q-2)$.

### Theorem 7 · PROVED · Charging the selected sink price

For the binary graph use $s=Au+y-\mathbf1,\ s'=A^Tv+cp'-\mathbf1$. Expanding the missing arcs gives
\[
 Fu-qhA^Ty+s=-\epsilon u-b_1s',\qquad s,s'\ge0,\quad u\ge y.      \tag{24}
\]
A certificate in **either** orientation suffices to exclude the fractional system. Choose a probability $a$ and nonnegative parent weights $\pi$, of arbitrary total, with
\[
 D_0=F\pi-A^Ta\ge0,\qquad a+qh A\pi-D_0\le\mathbf1.               \tag{25}
\]
In fact (24) gives the exact accounting
\[
\begin{split}
 1&=a^Ty+a^TAu-a^Ts\\
  &=(a+qh A\pi-D_0)^Ty
     -D_0^T(u-y)-(a+\pi)^Ts-b_1\pi^Ts'-\epsilon\pi^Tu .
\end{split}                                                       \tag{26}
\]
All subtracted terms are nonnegative, and $\sum y=c<1$. This contradicts (25). The $-D_0$ credit uses $u\ge y$ and can be essential for the chosen prices. This also works without selecting the smaller scalar orientation.

**Connection with variable sink differences at three.** For a binary solution put $o=Au,\ i=A^Tu,\ d=i-o,\ m=3o+u-(\sum u)\mathbf1$. On an arc $j\to k$ put $U=O_j\cap O_k,\ E^-=F_k\setminus I_j$. The local score $s_{jk}=o_j-o_k+u(U)-u(E^-)$ has weighted sum
\[
 \sum_{j\to k}u_j u_k s_{jk}=\sum_j u_j(d_j^2+i_jm_j).
\]
Indeed $u(E^-)=(Fu)_k-i_j+u(I_j\cap I_k)$, and the weighted common predecessor and successor sums both count the transitive triples. Substitute $Fu=o-d-m$. A sink $b$ of $U$ gives $O_b\subseteq(O_k\setminus U)\cup E^-$ and hence $s_{jk}\le c(p_b-p_j)$. If $U$ is empty take $b=k$. The difference need not vanish in a general weighted sum.

There is a second containment that allows a different averaging. At a common sink $O_b\subseteq F_j\cup F_k$ by terminality and triangle exclusion. At an empty intersection $O_k\subseteq F_j$. Take any probability on such selected arcs. Use $a$ for the law of $b$ and $\pi$ for the sum of endpoint laws, omitting the second endpoint on empty intersections. The first inequality of (25) is automatic by containment. Its surplus counts the unused gap incidences, including double counts. Formula (26) pays the selected $y_b$ prices and both missing-arc slacks before aggregation. This avoids assuming that the variable differences telescope. It gives a graph-only sufficient test beyond the former peak-weight conditions. The second inequality of (25) still needs proof on any new class.

**An unbounded $K_4$-free application with no clean arc.** Take $d\ge2$ copies of the five-step Z31binary graph. In each copy label 0 sends additionally to
\[
 J_0=\{1,2,4,5,7,8,11,16,19\}
\]
in every other copy. Only 0 has cross exits and 0 is never a cross target. A return using two or more cross arcs requires an intervening internal step after each. The graph is strong and three-free. The set $J_0$ is the union of the internal outgoing neighborhoods of 0 and 3. It induces a triangle-free graph with minimum outdegree at least one, checked on the nine labels. Each outgoing neighborhood is an internal five-cycle or a disjoint union of that cycle and these nine-label graphs. Thus all are sinkless, all adjacent common neighborhoods are nonempty and independent, and the underlying graph is $K_4$-free. The last implication uses the fact that an oriented clique without a cyclic triangle is transitive. Both degree and order are unbounded.

Use the uniform law on the 155 internal arcs of one copy. Each internal arc of step $r$ has the unique common successor at the doubled step. Hence $31a$ is the indicator of that copy and $31\pi$ is twice the indicator. In that copy $31D_0=40-5=35$ and $31(a+3A\pi)=31$. An external 0 has $31D_0=44$ and $31(a+3A\pi)=54$. Every remaining external label has $31D_0\ge59$ and no exit to the distinguished copy. Thus the surplus in (25) pays a charge actually exceeding the old unit cap. This rules out (23) even for arbitrary real thinnings, without a bound on $\max(u,v)$. More generally the same prices work with any legal external graph if each external vertex has $l$ exits to and $r$ entries from the distinguished copy with $2l+3r\le62,\ 8l+3r\le93$. Indeed $31D_0=62-2l-3r$ there. The matrix proof of (25) requires no other change in this generalization.

**All-cutoff clean windows.** On any distribution of directed closed walks with a uniformly random starting position, let $\eta$ be the stationary position law. Suppose in every window $i_0,\ldots,i_h$ the outgoing sets of the last $h$ labels are disjoint subsets of $F_{i_0}$. Averaging gives $h A^T\eta\le F\eta$. In (25) set $a=\eta,\ \pi=\eta/h$. In particular $B\eta\le\mathbf1$ suffices. For one $m$-cycle the latter test is $q|O_j\cap C|+\mathbf1_{j\in C}\le m$ for every $j$. This permits arbitrary complicated cores. Start with a $(q+1)$-cycle, send its label 0 to a label of any disjoint strong legal graph, and return from the core to 0 through $q$ new chain vertices, with no other joins. The cycle windows and counts pass. This is a paired-law exclusion on the whole support, without any threshold hypothesis on the core.

### Theorem 8 · PROVED · Parallel two-paths at four, and an all-cutoff walk class

At four assume no arc is parallel to a directed path of length two or three. There is **no restriction** on the number of directed two-step paths with the same endpoints. Then $V$ and $Q$ hold, and (23) is impossible throughout the fractional box. If sinkless, the graph satisfies the stronger radius-two functional. At every cutoff the same conclusions, with radius $h$, hold if any two walks of lengths between 1 and $q-1$ with the same endpoints have the same length. In particular this allows arbitrarily many equal-length paths. The four-cutoff assertion drops the diamond condition of [Turn 14, Theorem 1](dag_turn14_trackA.md) even when paths of lengths two and three coexist between a nonadjacent pair.

**Proof.** A sink proves $V$ directly, so assume none. Select any successor $\sigma(i)$. For each $i$ the outgoing sets at $i,\sigma i,\ldots,\sigma^h i$ are disjoint. A shared exit would shortcut the selected path plus its last edge. All sets after the first are in $F_i$ by girth and the shortcut rule. Define
\[
 G=x^TFx,\quad U_i=F_i\setminus\bigcup_{s=1}^h O_{\sigma^s i},
 \quad E_*=\sum_i x_i x(U_i),\quad w_s=(\sigma^s)_*x,\quad
 w=h^{-1}\sum_{s=1}^h w_s .
\]
The pushforward $w_s$ sums weights by destination. This is a radius-$h$ shipment and $h w^TAx=G-E_*$. It suffices that
\[
 h(\|w\|^2-\rho)\le q E_* .                                      \tag{27}
\]
In fact holding works for $qG\ge h(1-\rho)$. Otherwise
$q(G-E_*)^2\le qG(G-E_*)\le hG(1-\rho)-qGE_*\le hG(1-\|w\|^2)$, which is (2).

Under the equal-length assumption, two distinct labels $i,k$ with $\sigma^s i=\sigma^s k=z$ satisfy $k\in U_i$ and conversely. Adjacency would give paths of lengths $s,s+1$ to $z$. An arc $\sigma^a i\to k$ for $1\le a<s$ would give paths of lengths $s-a,s+1$ from $\sigma^a i$ to $z$. For $a\ge s$ it closes a walk of length $a+1\le q-1$. Thus $\|w_s\|^2-\rho\le E_*$ for every $s$, and convexity proves (27). At three this recovers the entire triangle-free underlying case, since the only competing lengths are one and two.

At four let $p=w_1,\ r=w_2$, and write $P_z=\{l:\sigma l=z\},\ C_z=\{i:\sigma^2 i=z\}$. Write $G_z,A_z$ for the unordered gap and adjacent mass within $C_z$. Let $\beta_z$ be the least weight of a vertex cover of its underlying graph. Then
\[
 E_*\ge 2\sum G_z+\sum p_z\beta_z .                               \tag{28}
\]
For a gap $i,k\in C_z$ an arc $\sigma i\to k$ would give the length-three shortcut $\sigma i\to k\to\sigma k\to z$ over $\sigma i\to z$. An arc $z\to k$ closes a triangle. Thus each is in the other's unused set. Now fix $l\in P_z$. It lies outside $C_z$. It cannot send to $i\in C_z$ by the length-three shortcut over $l\to z$. It cannot be an exit of $\sigma i$ by a length-two shortcut or of $z$ by orientation. Consequently every $i\in C_z$ failing to send to $l$ has $l\in U_i$. Those sending to $l$ are independent by triangle-freeness, so the non-senders form a vertex cover. These charges are distinct since the first endpoint determines $z$ and $P_z,C_z$ are disjoint.

Put $D_s=(\|w_s\|^2-\rho)/2$. Two labels with common selected head are nonadjacent and have the same second head, so $D_1\le\sum G_z$. Also $D_2=\sum(G_z+A_z)$. We have
\[
 A_z\le r_z\beta_z,\qquad A_z\le r_z^2/4,\qquad
 A_z\le 2p_z\beta_z+(r_z-p_z)^2/4 .
\]
For the first inequality charge every edge to an endpoint in a cover. For the second, merge two nonadjacent positive masses to the one with greater neighbor mass until only a clique remains. That clique has size at most two. For the third use the first if $p_z\ge r_z/2$. Otherwise $A_z-2p_z\beta_z\le(1-2p_z/r_z)A_z\le r_z^2/4-p_zr_z/2$. Therefore
\[
 \|w\|^2-\rho=D_1+D_2-\|p-r\|^2/4
 \le2\sum G_z+2\sum p_z\beta_z\le2E_* .
\]
This is (27) at four. $\square$

**OPEN.** The walk proof leaves three-step shortcuts at four and longer competing paths at larger cutoffs. Condition (25) is a sufficient way to pay variable sink prices. Neither the existence of a sink in every nonempty adjacent intersection nor minimum internal outdegree at most one has been shown to supply those prices in general.


## 5. Reproduction, counts and limits

Run in the research directory with the existing offline environment.

~~~sh
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn27_trackA_lab.py
~~~

**PROVED · Finite replay.** Search proposals can use floating linear programs. Each accepted triviality certificate is an integer combination of the sign and equality rows with sign coefficients nonnegative and all resulting entries strictly negative. Each weak certificate instead gives a row bounded above by a negative multiple of the deficit, coefficientwise. The original coordinates are nonnegative. Exact basis reconstruction is used when rounding does not certify the claim. A positive deficit is accepted only after reconstructing a rational ray and multiplying out all signs and equations. The projection tests do not require a moment PSD oracle.

The strong search rejects adjacent transitive twins, defined by identical incoming and outgoing incidences outside their pair. It includes Cayley and Paley perturbations, vertex deletions, glued Relax14 blocks, saturated Hamilton cycles, and edits of transitive blocks. A second search favors mutations retaining low stationary columns. The two generators remove identical labeled inputs within their own runs. They may overlap. There were 1,492 and 403 graph trials respectively, each tested for both functionals. Among the **3,790** graph/problem trials, 38 threshold and 29 covering columns were strictly deficient before conditioning. All 67 were at three and had a sinkless nonempty neighborhood. Twenty of these graph/problem trials were prime. Every strict case was excluded by a single parallel batch. At four and five these strong generators gave only first-column exclusions. The separate transitive tournament controls have strict covering columns at all three cutoffs. These are conditioned-cone results with the caps present. No stalled subcone was found, so there is no purported false moment or PSD rescue to report.

The shipment checks verify the local incidence assumptions, the five cost lemma on the full integer cube from zero through five, its rational-function identities and the final rational shipment inequalities on both Cayley controls. The proof for continuous weights is the calculation in §1. The two original bounds are tested independently by directed integer rounding. The walk checks include independent blowups with multiple parallel paths and a four-cutoff example with two unequal paths to one target. The arc and price identities, including the fractional signs on a forbidden triangle control, are evaluated with exact numbers. The signed repair checks use the modular face equations, the centered inverse, all deletion directions specified in the lab, the piecewise Schur polynomials and the two complete rational reverse minimizations.

**OPEN.** The two new Cayley certificates do not settle radius one on Mirror14, Z31edit or Z63extra. The gap between a common face witness and separate face witnesses remains essential in the conditioning problem. For the covering problem the two branches of Theorem 6 are necessary conditions. No CH counterexample, legal paired-law example, or proof of the full conjecture is claimed.

