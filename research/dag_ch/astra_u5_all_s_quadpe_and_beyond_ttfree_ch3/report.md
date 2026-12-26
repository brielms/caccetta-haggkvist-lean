# All-parameter quadratic envelopes and prime escape certificates

## Results and limits

The proposed overlap conjecture **W17-Q1 is false**. Its third inequality fails on weighted trees of arbitrarily large order. The same trees defeat the large-parameter branch of the switch and the smooth witness. They satisfy the optimized inequality. This distinction matters because the three assertions in W17-Q1 concern specified witnesses.

| Question | Verdict |
|---|---|
| W17-Q1(i),(ii) at $\alpha=1/2$ | Proved on three layers, open here in general |
| W17-Q1(iii), the full switch, and the smooth rule | Refuted by exact rational examples in §2 |
| $F_1(y_A)\le0$ on every TT-free oriented graph | Proved in §3 by a degree comparison that counts each pair only once |
| W15-Q1 on arbitrary directed paths and cycles | Proved in §4 with a stronger prescribed-sum inequality, including $P_5,C_6$ and all longer lengths |
| Dense transitive triangles | Proved for arbitrary nested substitutions from §4, and a local test for general graphs in §5 |
| General TT-free bases | Proved on three layers, on graphs branching only at sources and sinks, and under the tests below. The unrestricted statement remains open here |
| Prime irregular CH(3) | An arc identity with a source-prefix version, a degree-list escape bound, a strict separation at order $3d+3$, and a stationary entropy theorem with variable external degrees |
| Universal stationary twin inequality | Equivalent to its restriction to a prime irregular class with cyclic out-neighborhoods and dense transitive triangles. The equivalence does not prove either statement |
| Unrestricted PE, LiteralCH3 and LiteralAllQCH 4 | **Open here** |

All positive results are independent of graph order. All quadratic results use arbitrary real $s\ge1$ unless explicitly evaluating a coefficient of the identity at $s=1$. Examples and regression checks do not serve as proofs of universal statements. The two files are a mathematical report and an exact Python verifier. No formal proof assistant was run.

## 1. Normalization

Take a finite loopless oriented graph with adjacency matrix $A$. Write $N$ for the zero-one matrix of ordered pairs joined by a directed two-step walk but neither equal nor joined by a forward arc. A TT is a transitive triangle. A TT-free graph sends every two-step walk to $N$. The other condition, QFree(3), forbids directed triangles. These conditions have different uses below. Directed triangles are allowed in the TT-free quadratic results, so $C_3$ is covered there.

For weights $w\ge0$ write
\[
 d=Aw,\quad \ell=A^\top w,\quad n=(N+N^\top)w,\quad
 h=w^\top(A-N)w,\quad D=sd-\ell-\tfrac{s-1}{2}n.
\]
The objective and its minimum are
\[
 F_s(y;w)=sh-y^\top D+\tfrac12\|y\|^2,\qquad
 Q_s(w)=\min_{-sw\le y\le w} F_s(y;w).
\]
The minimizer is the coordinatewise clip of $D$. Every added ordered $N$-pair $ij$ changes the objective by
$-s w_iw_j+(s-1)(y_iw_j+w_i y_j)/2\le-w_iw_j$.
Consequently one may delete zero-weight vertices, solve on the induced graph and extend by zero. Any extra two-step pairs through the deleted vertices help.

**Link to PE.** Put $U_i=w_i(d_i-\ell_i)$, $V_i=w_i(d_i+\ell_i-n_i)/2$ and $\theta=2(s-1)/(s+1)$. Then $w_iD_i=(s+1)(U_i+\theta V_i)/2$ and $\sum_i w_iD_i=(s-1)h$. Omitting the nonnegative square from the primal objective and minimizing the resulting linear function on the box gives
\[
 \min_y(sh-y^\top D)
 =\frac{(s+1)^2}{4}\left[(1+\theta^2/4)h-\sum_i|U_i+\theta V_i|\right].
\]
Thus $Q_s\le0$ implies the required PE inequality. Use the reversed graph for negative $\theta$, then continuity at the endpoints. This is a one-way implication at a fixed finite base. No term of the perturbed dual is discarded.

**Tilt.** Set $a,b\ge0$, $w=a+b/s$, $y=a-b$, $X=a+b$, $\kappa=(s^2+1)/(2s)$ and $\alpha=(\kappa-1)/2$. This parametrizes the box bijectively at fixed $w$. In the following expressions $ij$ is ordered. Direct multiplication gives
\[
\begin{split}
 G_\kappa(a,b):=F_s(y;w)
 &=\tfrac12\sum_i(a_i-b_i)^2\\
 &+\sum_{ij\in A}[a_i a_j+b_i b_j-a_i b_j+(1+2\kappa)b_i a_j]\\
 &-\sum_{ij\in N}[a_i a_j+b_i b_j+\kappa(a_i b_j+b_i a_j)]\\
 &= F_1(y;X)+\alpha B_2(y;X),\\
 B_2(y;X)&=\sum_{ij\in A}X_iX_j(1-r_i)(1+r_j)
       -\sum_{ij\in N}X_iX_j(1-r_i r_j),\qquad r_i=y_i/X_i.
\end{split} \tag{1}
\]
Ratios on zero mass may be set to zero. In particular the square in the first line is the square of $a-b$. This uses the corrected Wave 17 identity.

For $0\le c\le1$, with degrees now computed at $X$, write
\[
 r_i=\frac{d_i-\ell_i}{\max(X_i,d_i+c\ell_i,\ell_i+c d_i)},\qquad
 y_c=Xr
\]
where the last product is componentwise. Write $y_A=y_0$ and $y_B=y_1$. If a continuous choice $y(X)$ with $|y|\le X$ makes the last expression for $G_\kappa$ nonpositive for every $X$, it gives $Q_s(w)\le0$ for all $w$. Indeed the map
$X\mapsto w+(s-1)(X-y(X))/(2s)$ takes $[w,sw]$ to itself. At a Brouwer fixed point, $a=(X+y)/2$, $b=(X-y)/2$ give the desired weights. Each $y_c$ is continuous even at zeros by $|y_{c,i}|\le X_i$. Sections 4 and 5 also give arguments without a fixed point.

## 2. A counterexample to the overlap strategy

Take the tree $0\to1\to2\to z_j$ with $k$ separate leaves $z_j$. For any integer $k\ge14$ put
\[
 e=\frac3{5k},\qquad X=(1,2/5,e,e,\ldots,e).
\]
Only $0\to2$ and the $1\to z_j$ lie in $N$. The ratios for $y_B$ are
\[
 2/5,\quad (e-1)/(e+1),\quad 1/5,\quad -1\text{ at each leaf}.
\]
The leaves have total weight $3/5$. The last group of arcs contributes zero. Substitution into (1) gives
\[
 \frac{B_2}{2}
 =\frac25\frac35\frac{e}{1+e}
  +\frac25 e\frac{6/5}{1+e}
  -\frac{e}{2}(1-2/25)
  -\frac25\frac35\frac{e}{1+e}
 =\frac{e(1-23e)}{50(1+e)}>0.
\]
At $k=14$ the value of $B_2$ is $3/127750$. The cap at the separate leaves is essential. Replacing them by one leaf of the same total mass changes its ratio.

At $k=30$, $F_1(y_B)=-74639249/325125000$ and $B_2(y_B)=9/21250$. Set $s=4096$. For each of the following choices separately take $w=((s+1)X+(s-1)y_c)/(2s)$, which makes $X$ a fixed point of the displayed construction. The verifier obtains

| Rule | Exact positive $F_s(y_c;w)$ |
|---|---|
| $c=1$ | $271551321721/1331712000000$ |
| $c=4095/4097$ | $3074656047342361760946529/15002244007651309178880000$ |

This disproves the pointwise tilted guarantees, including the proposed unbounded interval for $y_B$. It does not rule out other fixed points for a particular input. Neither calculation contradicts an inequality at $\alpha=1/2$. In fact §4 proves $Q_s\le0$ on the entire family by independent substitution at the last path vertex.

## 3. A local estimate with the minimum of two degrees

Throughout this section use $w$ for the weights of the untilted calculation, so they can be any $X$ in (1). Work on positive support. Put $\phi(v,d)=(v-d)/\max(v,d)$ for positive arguments. This is antisymmetric and increasing in its first argument.

**Theorem 1.** Every weighted TT-free oriented graph satisfies $F_1(y_A;w)\le0$.

**Proof.** At a middle vertex $u$ of weight $x$, set $a=\ell_u$, $d=d_u$, $M=\max(x,a,d)$. Independently sample its predecessor $i$ and successor $j$ proportionally to their weights in the corresponding neighborhoods. Write $D'=d_i$, $L'=\ell_j$, $t=\min(D',L')\ge x$. On a missing side give its degree the value $+\infty$, with the absent term omitted. Isolates contribute zero.

Two facts justify the allocation. First, summing $x[d\phi(L',d)+a\phi(D',a)]$ in expectation over all centers gives zero, by cancellation at each arc. Second,
\[
 \sum_{i\to u\to j}\frac{w_i w_u w_j}{\min(d_i,\ell_j)}
 \le w^\top N w. \tag{2}
\]
For fixed $i,j$ the common middle vertices have total mass at most both degrees. Thus (2) also holds separately for each pair. Combining these facts, it suffices at each center to prove
\[
 2ad/t+d\phi(L',d)+a\phi(D',a)
 \ \ge\ a+d-(d-a)^2(2/M-x/M^2).
 \tag{3}
\]
Indeed $x$ times the right side sums to $2(F_1+w^\top Nw)$, and $x$ times the first term on the left sums in expectation to twice the left side of (2).

Replace $L',D'$ on the left by $t$. This reduces the expression to
\[
 a+d-\frac{(d-a)^2-(d-t)_+^2-(a-t)_+^2}{t}.
\]
For $t\ge M$ use $1/t\le 2/M-x/M^2$. For $t<M$ take $M=d$ by symmetry. The inequality
$(1-t/d)^2(d-a)^2\le(d-t)^2$ and $t\ge x$ give (3). These formulas hold with either $a$ or $d$ zero. This proves the theorem. $\square$

**Theorem 2.** Suppose no directed walk has three arcs. Equivalently here, the graph has source, middle and sink layers, with arbitrary edges from source to middle, middle to sink and source to sink. Assume TT-freeness. Then $B_2(y_c)\le0$ and $F_1(y_c)+B_2(y_c)/2\le0$ for every $0\le c\le1$. In particular all three overlap assertions hold, and $y_A$ alone works for every $\alpha\ge0$.

**Proof.** Direct source-sink arcs contribute zero to the positive sum in $B_2$ since at least one endpoint has saturated ratio. For a path $i\to u\to j$, put $p=r_i=\min(1,D'/w_i)$, $q=-r_j=\min(1,L'/w_j)$. Split the incoming arc over successors proportionally to weight and the outgoing arc over predecessors in the same way. In units $w_i x w_j/t$ the resulting positive charge is
\[
 C=t(1-p)(1+r_u)/d+t(1-q)(1-r_u)/a .
\]
If $p<1$ then $x\le D'<w_i\le a$. Therefore $1+r_u\le2d/a$, trivially for $d\ge a$, and otherwise by the denominator $a+cd$ and $c\le1$. Similarly if $q<1$ then $1-r_u\le2a/d$. Hence
\[
 C\le 2(t/a)(1-t/a)_++2(t/d)(1-t/d)_+\le1.
\]
The available charge by (2) is $1+pq$. This proves the first assertion.

For the second, repeat (3) using the denominator of $y_c$. In the gain $(d-a)^2(2/M-x/M^2)$ one may pessimistically replace $x$ by $t$ and the denominator by $\max(t,d+a)$. Indeed $2/M-x/M^2$ decreases with $M\ge x$ and decreases with $x$ at fixed $M$. Put $u_0=\min(a,d)/t$, $v_0=\max(a,d)/t$, $\lambda=u_0+v_0$. The possible excess of $F_1$ in the same units is at most
\[
 \frac{R}{2u_0v_0},\qquad
 R=z^2-(v_0-1)_+^2-(u_0-1)_+^2,\quad
 z=(v_0-u_0)(1-1/\lambda)_+ .
\]
This follows by subtracting the two sides of (3) after replacing both neighboring degrees by $t$ and dividing by $2ad/t$. Pure endpoints satisfy (3) unchanged. For $\lambda\le1$ the upper bound is zero. For $\lambda\ge2$, $z=v_0-1+u_0(2/\lambda-1)\le v_0-1$. In the remaining interval $1<\lambda<2$ one has $u_0<1$. If $v_0\le1$ then $z\le u_0$. If $v_0>1$, then $z-(v_0-1)\le u_0$ and $z+v_0-1\le v_0$ since $z\le(v_0-u_0)/2\le1$. Thus $R\le u_0v_0$ in either case. In that interval $pq\ge\min(1,1/v_0)$ and $C\le2(1-1/v_0)_+/v_0\le pq$. The available $B_2$ surplus is at least one, covering twice the possible excess. Theorem 1 and (1) now give the last claim. $\square$

## 4. Prescribed sums, paths, cycles and dense substitutions

Say that a base has property (P) if for every $w,s$ and $-sW\le T\le W$, where $W=\sum_i w_i$, some feasible $y$ has
\[
                  \sum_i y_i=T,\qquad F_s(y;w)\le T^2/2 . \tag{P}
\]
Taking $T=0$ suffices for QUAD-PE. At either extreme $T=W,-sW$ use the corresponding corner of the box. The objective there is respectively $h+\|w\|^2/2$ or $s^2(h+\|w\|^2/2)$, and orientation gives $h+\|w\|^2/2\le W^2/2$.

**Theorem 3 (subtraction lemma).** Suppose on every nonempty induced subgraph and at each $\kappa$ under consideration there is a nonzero vector $z=(a^0,b^0)\ge0$ with $\sum_i(a^0_i-b^0_i)=0$ and $\nabla G_\kappa(z)\le0$ coordinatewise. Then (P) holds.

**Proof.** Use induction on positive support and the pair monotonicity in §1. For interior $T$, let $q=a^0+b^0/s$, and take
\[
 \tau=\min\left\{\min_{q_i>0}w_i/q_i,\ 
             \frac{W-\max(T,-T/s)}{\sum_i q_i}\right\}>0 .
\]
At $w'=w-\tau q$ the target is still feasible. Either a vertex disappears or the target is an extreme, so obtain a solution represented by $z'=(a',b')$ at $w'$. Adding $\tau z$ restores $w$ and preserves $T$. By symmetry of a quadratic form,
\[
 G_\kappa(z'+\tau z)=G_\kappa(z')+
 \tau\, z'\cdot\nabla G_\kappa(z)+\tfrac{\tau^2}{2} z\cdot\nabla G_\kappa(z)
 \le G_\kappa(z').
\]
The empty support has $T=0$. This proves the lemma. Without the zero-sum condition, the same argument with just the first stopping time proves ordinary QUAD-PE if only that conclusion is wanted. $\square$

**Theorem 4.** Every disjoint union of directed paths and directed cycles has (P), including isolated vertices and cycles of length three.

**Proof.** This class is closed under taking induced subgraphs. Use $(1,1)$ on an isolate or at every vertex of a cycle. On a directed path numbered $1,\ldots,m$ with $m\ge2$ put $C=1+\kappa$ and take
\[
 (a_i^0,b_i^0)=
 \begin{cases}
 (C,0)&i=1,\\
 (1,1)&1<i<m,\\
 (0,C)&i=m.
 \end{cases} \tag{4}
\]
The sum of differences vanishes. With out-of-range slots zero, the first gradient row is
\[
 a_i^0-b_i^0+a_{i+1}^0-b_{i+1}^0+
 a_{i-1}^0+(1+2\kappa)b_{i-1}^0
 -(a_{i-2}^0+\kappa b_{i-2}^0)-(a_{i+2}^0+\kappa b_{i+2}^0).
\]
It equals $(1-\kappa^2){\bf1}_{i=m-2}$, and the second row is its reflection, $(1-\kappa^2){\bf1}_{i=3}$. For detail, divide by $C$. The five contributions in order are
\[
 [i=1]-[i=m],\quad -[i=m-1],\quad
 2[i\ge2]-[i=2],\quad -[i\ge3],\quad
 -[i\le m-2]-(\kappa-1)[i=m-2].
\]
The first four add to $[i\le m-2]$. This also handles $m=2,3,4$ without separating overlapping endpoints. For a cycle each row is $2C-C-C=0$, counting both ordered pairs when two-step neighbors coincide. Both rows on an isolate vanish. Apply Theorem 3. $\square$

**Theorem 5 (substitution).** If $H$ and all nonempty blocks $B_i$ satisfy (P), their lexicographic substitution $H[B_i]$ satisfies (P). If the outer graph satisfies only QUAD-PE, then the conclusion still holds for QUAD-PE.

**Proof.** Sum weights and witness coordinates inside each block to get $W_i,Y_i$. Because an oriented base has no digon, a two-step walk between points of one block cannot go out and come back. A cross-block pair is a new two-step pair exactly when its ordered pair of blocks is in $N(H)$. Thus
\[
 F_s^{H[B_i]}(y;w)=F_s^H(Y;W)+
 \sum_i\bigl(F_s^{B_i}(y^{(i)};w^{(i)})-Y_i^2/2\bigr).
\]
Solve first on $H$ and then use (P) in each block with the specified $Y_i$. $\square$

Consequently **arbitrary finite nesting** of paths, cycles and independent sets has (P), with no restriction on either internal or external weights. This includes transitive tournaments by repeated two-block joins and arbitrary iterated $C_4$ substitutions. For a TT block the prescription is exact. Fill the earliest coordinates to $w_i$, the latest to $-sw_i$, with at most one intermediate coordinate to achieve $T$. The identity
\[
 s w_iw_j-s y_iw_j+w_i y_j
 =y_i y_j+(w_i-y_i)(s w_j+y_j)
\]
makes the second term vanish for every $i<j$. In particular the optimized outer objective equals the optimized objective after any TT substitution. Reversal preserves all these classes, so §1 gives full PE. Use cycles of length at least four for QFree(3) examples.

### 4.1 Branching at pure endpoints

**Theorem 6.** QUAD-PE holds on every oriented graph in which each vertex having both incoming and outgoing arcs has exactly one of each. It holds after substituting any blocks with (P).

**Proof.** First merge parallel two-arc paths with the same source and sink into one by identifying their internal vertices. Those vertices are independent twins, so Theorem 5 lifts the result back. A direct source-to-sink edge may coexist with such a path, creating a TT. In that case treat the two-arc path and direct edge together as one $TT_3$. The remaining graph decomposes into directed cycles, directed paths between pure endpoints, and these triangles. Only source and sink vertices can be shared. Each arc belongs to one piece and each new ordered two-step pair belongs to exactly one piece. Indeed two walks with the same endpoints and different middles would have to begin and end at shared endpoints, precisely the merged case. A shortcut on a two-step walk likewise requires two pure endpoints.

For clarity about the interaction at a shared source, set
$g_x(z)=\max_{-sx\le u\le x}(uz-u^2/2)$.
It is convex with minimum zero at zero and hence superadditive on either half-line separately. At any source we may **require $y\ge0$** in solving a path piece. Formula (4) always adds nonnegative source increments, but a residual corner in the prescribed-sum algorithm could have the opposite sign. For ordinary QUAD-PE take $T=0$ throughout. The remaining support at an original source is always a source or isolate, with increment respectively positive or zero. Thus the construction indeed satisfies this extra restriction. At a $TT_3$ source the unconstrained optimum is nonnegative because $N$ is empty. At a shared sink all piecewise values of $D$ are nonpositive.

For a shared source the restricted gain is $g_x(z_+)$. If some piece has $D<0$ at that source, combining the gains directly could lose the gain from other pieces. Instead, in that piece **decrease the coefficient of its first two-step pair** until the source has $D=0$. The following argument verifies this operation without assuming the path theorem for a modified graph.

In a path $1\to2\to3\to\cdots$ write $w_1=x,w_2=v,w_3=b$. Negative source $D$ means $sv<(s-1)b/2$. Temporarily delete vertex 1 and solve the shorter path at the unchanged weights. Restore vertex 1 with $y_1=0$. Relative to the shorter path the new cost is
\[
 x\left[sv+y_2-\lambda\left(sb-\tfrac{s-1}{2}y_3\right)\right]
\]
if the first new pair has coefficient $\lambda$. Choose $\lambda=2sv/((s-1)b)<1$. The bracket is at most
$(s+1)v-\lambda(s+1)b/2\le0$ since $y_2\le v,y_3\le b$. This proves the claim, including the source restriction. No other shared source occurs in the piece. Its sink still has nonpositive $D$.

All source coefficients are now nonnegative and the sink coefficients are nonpositive. Sum the piecewise optimized objectives and use superadditivity at each shared vertex, since the full $D$ there is the sum of its piecewise values. This gives a nonpositive objective on the modified graph. Restore all pair coefficients to one by monotonicity. Theorem 5 gives the substitution claim. $\square$

Reversal preserves the branching hypothesis. For full PE after substitution the internal blocks must also satisfy (P) after reversal. Theorem 6 permits any orientation of paths and cycles and unlimited branching at the pure endpoints.

## 5. A weighted test with mixed branching and shortcut defects

This test works directly on the original weights for any oriented graph. For each walk $i\to u\to j$ set $a=\ell_u$, $d=d_u$, $x=w_u$, $t=\min(d_i,\ell_j)$, $m=w_i x w_j/t$. Charge $m$ at both endpoints, and define $\widehat n_i$ by dividing the total charge at $i$ by $w_i$. Count **all** walks, including shortcuts. Use positive support. For TT-free graphs (2) gives $n_i\ge\widehat n_i$. Set
\[
 z_i=\operatorname{clip}(sd_i-\ell_i,-s w_i,w_i)/w_i,\quad
 B=(sd-t)_+^2+(a-st)_+^2-(sd-a-t)_+^2-(a-sd-st)_+^2 .
\]
**Theorem 7.** QUAD-PE holds whenever
\[
 \sum_i w_i[s-(s-1)z_i](n_i-\widehat n_i)
 +\sum_{i\to u\to j} m\left[\frac B{ad}-(s-1)(z_i+z_j)\right]\ge0. \tag{5}
\]
For TT-free graphs it suffices that at each two-step walk **at least one** of the following holds.

* The last vertex is a sink.
* $d\ge t+a/2$.
* $z_i+z_j\le0$.

The same alternatives work in the presence of TTs if $n_i\ge\widehat n_i$ at every vertex. Condition (5) also permits individual deficits.

**Proof.** For $b\ge0$ put $P_c(v,b)=[b^2-(b-cv)_+^2]/(2v)$, decreasing in $v>0$ by the maximum formula $\max_{0\le q\le c}(qb-vq^2/2)$. On each arc $i\to j$ one has
\[
 P_s(d_i,\ell_j)/\ell_j+P_1(\ell_j,sd_i)/d_i=s
\]
by splitting at $\ell_j=sd_i$. Using the predecessor and successor expectations of §3 thus distributes $s w^\top A w$ to the centers as $x$ times the expectation of $P_s(d_i,a)+P_1(\ell_j,sd)$. Subtract the gain at $y_u=x z_u$, before including $N$. Per unit $x$ the gain is $P_c(x,|sd-a|)$ with $c=1$ for $sd\ge a$, $c=s$ otherwise. Replacing the three first arguments by $t$ increases the difference because $x\le t\le d_i,\ell_j$. The result is $sad/t-B/(2t)$. At a pure endpoint only one term is present and the difference is nonpositive. On summation, the expected contributions are at most $\sum m[s-B/(2ad)]$. Subtracting the actual $N$ cost at $y=wz$ gives minus one half of (5) as an upper bound. This proves the test.

The bracket $B$ is nonnegative by termwise comparison. In the growth case $X=sd-t\ge(s-1)d+a/2$, so $X^2-(X-a)_+^2\ge2aX-a^2\ge2(s-1)ad$. For a sink $j$, $z_i+z_j\le(1-t/d)_+$ since $\ell_j\ge t$, $w_j\le d$. It suffices when $d>t$ to prove $B\ge aR$ with $R=(s-1)(d-t)$. Write $X=sd-t$, $Z=st$. Then $0\le R\le X$ and $4ZR\le X^2$ by the square of $s(d-t)-(s-1)t$. When $a\le X$ the first difference is at least $aX$. Otherwise set $b=(a-Z)_+$. Now $B=X^2+b^2-(b-sd)_+^2$ and $a\le Z+b$. For $b\le sd$ use $X^2-ZR-R^2/4\ge X^2/2$ after completing the square. For $b\ge sd$ the difference $B-(Z+b)R$ has nonnegative slope $2sd-R$. This proves every alternative. $\square$

**Sharper form for the clipped optimum.** Put $H_i=sd_i-\ell_i$, $b_i=(s-1)n_i/2$ and use $g_x$ from §4.1. Define
\[
 \bar z_i=\begin{cases}
 [g_{w_i}(H_i)-g_{w_i}(H_i-b_i)]/(w_i b_i)& b_i>0,\\
 z_i & b_i=0 .
 \end{cases}
\]
Condition (5) is still sufficient with $\bar z$ throughout. Indeed the exact optimized cost differs from the minimum with $N$ suppressed by
$-s w^\top Nw+\sum_i w_i b_i\bar z_i$. This is precisely the pair term used in the proof with $\bar z$ in place of $z$. Since $g_x'$ is the clip, $-s\le\bar z_i\le z_i$. The left side of (5) therefore improves by $(s-1)\sum_i w_i n_i(z_i-\bar z_i)$. On a unit-weight directed cycle $z_i=\min(s-1,1)$ and the original left side is $-|V|z_i^2$. The improved one is exactly zero, as is $Q_s$. This is a sufficient test and does not establish that every shortcut deficit is paid.

## 6. Arc counts and escape in a general QFree(3) graph

From here on let $D$ be unweighted, $n=|V|$, $d=\delta^+$, $\epsilon=n-3d$, $I(v)$ the predecessors and $O(v)$ the successors. Write $h_v=d^-(v)-d$ and $k_v=d^+(v)-d$. The goal is $\epsilon\ge1$. None of the graph arguments in §§6–8 relies on the tilt parameter.

### 6.1 Source prefixes with arbitrary incoming leakage

**Theorem 8.** For each arc $y\to v$, put
\[
 R=I(y)\cap I(v),\quad U=O(y)\cap O(v),\quad
 r_y=|R|,\quad m_y=\delta^+(D[U])
\]
with value zero on empty $U$. Let $b_y$ count other members of $I(v)$ nonadjacent to $y$. Then
\[
 2\epsilon\ \ge\ 2+h_v+2h_y+k_y+k_v+b_y-r_y-m_y . \tag{6}
\]
For any nonempty $J\subseteq I(v)$, write $K=I(v)\setminus J$, $j=|J|$, and $b(J,K)$ for the number of nonadjacent cross pairs. Then
\[
\begin{split}
 2j\epsilon \ \ge\ &j(2+h_v+k_v)+\sum_{y\in J}(2h_y+k_y-m_y)\\
 &+j(j-1)-3e(J)+b(J,K)-e(K,J). \tag{7}
\end{split}
\]
A positive right side in either test suffices. This prices incoming leakage one arc at a time and requires no lower bound on the stationary mass of a prefix.

**Proof.** Put $L=V\setminus(\{v\}\cup I(v)\cup O(v))$ and $S=I(y)\setminus I(v)$. A vertex of $S$ in $O(v)$ would close a directed triangle, hence $S\subseteq L$. Set
\[
 \eta=|L|-|S|-|O(y)\cap L|,\quad
 \sigma=n-1-|I(v)|-|S|-|U|+m_y-d .
\]
The first is nonnegative by orientation. If $U$ is nonempty take $z\in U$ minimizing its internal outdegree. Its out-neighbors avoid $\{v\}\cup I(v)\cup S$ by orientation and triangle exclusion. It also misses $|U|-m_y$ points of $U$. Thus $\sigma\ge0$. For empty $U$ use $S\subseteq L$ and $|O(v)|\ge d$.

Now $|O(y)\cap I(v)|=d+h_v-1-r_y-b_y$ and $|S|=d+h_y-r_y$. Substitute these in
$|U|=d+k_y-1-|O(y)\cap I(v)|-|L|+|S|+\eta$.
The result is **equality** in (6) with $\eta+\sigma$ added on the right. Finally $\sum_J(b_y-r_y)=j(j-1)-3e(J)+b(J,K)-e(K,J)$ by counting internal pairs and crossing arcs. $\square$

### 6.2 A degree-list certificate for Rényi-2

Fix $v$. Write $I=I(v)$ and $S=(\bigcup_{y\in I} I(y))\setminus I$. These are disjoint from each other, $v$ and $O(v)$. The escape graph consists of the arcs from $S$ to $I$. For an edge probability law with marginals $p$ on $I$ and $q$ on $S$, and $0<\theta<1$, put
\[
 C_\theta=\theta^2\sum p_i^2+(1-\theta)^2\sum q_x^2,\qquad
 V_2(\theta)=1/\min C_\theta .
\]
Maximizing over $\theta$ gives the best sum of the two inverse collisions by elementary quadratic minimization. This is the two-marginal term of BIP-ESC-2. Cauchy gives $V_2(\theta)\le |I|+|S|$, so $V_2(\theta)\ge 2d^+(v)$ suffices for $n\ge3d+1$.

**Theorem 9.** Assume there is an escape edge. Put $i=|I|$, write the degrees on $I$ as $k_1\le\cdots\le k_i$, and those on $S$ as $h_1\ge\cdots\ge h_l$. These are local lists, unrelated to the deviations in §6.1. For $1\le t\le i$ set
\[
 F(t)=\max\left\{k_t,\ \#\{a:h_a>i-t\},\
\min\{r\in\{0,\ldots,l\}:\sum_{a\le r}\min(t,h_a)\ge\sum_{b\le t}k_b\}\right\},\quad F(0)=0 .
\]
Take any nondecreasing piecewise linear function on $[0,i]$ starting at zero and bounded by $F$ at integers, for instance the lower convex hull of the listed points. If its successive horizontal lengths and slopes are $u_j,\rho_j$, then
\[
 V_2(\theta)\ \ge\ \sum_j\frac{u_j\rho_j}{\theta^2\rho_j+(1-\theta)^2}. \tag{8}
\]
No block partition is required.

**Proof.** Every $t$-set in $I$ has at least $F(t)$ neighbors by its largest degree, the compulsory rows and its total incident edge count respectively. At a minimizing law of cost $C$, perturbing toward any one edge gives $\theta^2 p_i+(1-\theta)^2 q_x\ge C$ on that edge. Thus $a_i=\theta^2p_i/C$, $b_x=(1-\theta)^2q_x/C$ form a fractional cover of squared cost $\sum a_i^2/\theta^2+\sum b_x^2/(1-\theta)^2=1/C$. Clip the cover at one, reducing the cost. Write $T_z=\{i:a_i<z\}$ for the clipped variables. Its neighbors have $b_x>1-z$. Integrating squared coordinates by their level sets bounds the clipped cost below by
\[
 \int_0^1\left[\frac{2z(i-|T_z|)}{\theta^2}
       +\frac{2(1-z)|N(T_z)|}{(1-\theta)^2}\right]\,dz .
\]
Replace the neighborhood size by the minorant at $|T_z|$. Each segment of the minorant splits into a used initial length and unused final length. Its contribution is bounded below by $u_j$ times the smaller of $2z/\theta^2$ and $2(1-z)\rho_j/(1-\theta)^2$. Integrating at their intersection $z=\theta^2\rho_j/(\theta^2\rho_j+(1-\theta)^2)$ gives (8). $\square$

### 6.3 An infinite prime separation at $n=3d+3$

**Theorem 10.** For each integer $r\ge1$ there is a strongly connected prime irregular QFree(3) graph of minimum outdegree $d=4r+3$ and order $3d+3$ with a minimum-degree root $v$ where
\[
             \max_\theta V_\infty(\theta)<2d<V_2(1/2).
\]
Here $V_\infty$ replaces collision by the maximum atom of $\theta p\sqcup(1-\theta)q$. The separation concerns the escape graph at this root. No failure at other roots is asserted.

**Construction.** Put $M=3r+3$. Take cyclically numbered blocks $B_0,\ldots,B_3$ of sizes $(M,M,M+1,M-1)$ with all joins $B_i\to B_{i+1\bmod4}$. Within blocks use cyclic forward powers of radii $(r,r,r+1,r)$, with local indices modulo each block size. Add length-$r+1$ arcs in $B_0$ from starts $-2r-1,\ldots,-r-1$ and in $B_3$ from start 0 only. Delete the join arcs
\[
 (3,0)\to(0,-r-1),\qquad (1,0)\to(2,0).
\]
Use $v=(0,0)$. The extra arc from $(3,0)$ compensates for its deletion. Direct addition gives $d^+(v)=\delta^+=M+r$, two different outdegrees, and $n=4M$. Strong connectivity follows from the internal cycles and remaining joins. A triangle cannot cross blocks. In $B_0$ it would need three maximum steps with three starts spaced $r+1$ apart, impossible in the specified interval. In $B_3$ its length sum is at most $3r+1<M-1$. The other powers have order strictly larger than three times their radii. The out-neighborhood of $v$ contains the cycle in $B_1$, and its in-neighborhood contains $B_3$ with order-cubic many TTs as $r$ increases, for example those formed within forward intervals of length $r$.

**Primeness.** A module means a set seen uniformly (in each direction) by each outside vertex. In any of these blocks a module containing $x,x+t$, $1<t\le m/2$ for block order $m$, contains $x+1$, since $x$ sends to it and $x+t$ cannot. Repeating fills the short interval. In an ordinary radius-$a$ block a consecutive pair $x,x+1$ forces $x-a$ by distinction, hence $x-1$ by interval filling. Iteration gives the whole block. In $B_0$ the same backward step works unless $x=-r-1$. If $x-r$ has no extra arc it distinguishes the pair, and if it has an extra arc then $x-r-1$ also has one unless $x=-r-1$, so $x-r-1$ distinguishes the pair. Hence any nonsingleton internal module contains $-r-1$. In $B_3$ for $x\ne0$ a consecutive pair forces $x+r+1$ via $x+1$, hence $x+2$. Thus every nonsingleton internal module there contains 0. In each case a deleted join distinguishes the forced vertex from any other member, excluding modules lying inside one block.

If a module meets two blocks, choose one of the two whose predecessor is different from the other block. All but at most one vertex in that predecessor send to the chosen member and do not send to the other. Thus the module meets consecutive blocks in the cycle. Applying the same argument backwards to consecutive met blocks forces all but at most one in every block. An outside vertex would send to a member in its successor block and to none in the opposite block, impossible.

**Escape calculation.** The predecessors are $B_3$ and the inner indices $-1,\ldots,-r-1$. The second layer consists of $B_2$ and the indices $-r-1-t$ for $1\le t\le r$. The outer escape block is complete with sizes $(|I_1|,|S_1|)=(M-1,M+1)$. The inner one has sizes $(r+1,r)$ and row $t$ meets indices $-j$ for $t\le j\le r+1$. There are no crossing escape arcs. Both blocks support uniform marginals, since in the inner block one can give each row mass $1/r$ and split it between $j=t$ and $j=r+1$ in proportions $r/(r+1)$ and $1/(r+1)$.

For blocks of sizes $(i_j,s_j)$ with this property, Cauchy within each block followed by minimizing over block masses gives $V_2(1/2)=\sum_j4i_js_j/(i_j+s_j)$. The same argument with the maximum coordinate gives $V_\infty(\theta)=\sum_j\min(i_j/\theta,s_j/(1-\theta))$, with one-sided endpoint limits. Indeed a block's mass at atom cap $c$ is at most $c$ times that minimum, and the uniform marginals attain this bound. Here
\[
 V_2(1/2)=2d+1-\frac2M-\frac1{2r+1}>2d .
\]
The infinity capacity increases to the first breakpoint, is convex between breakpoints, and decreases after the second. At $(M-1)/(2M)$ and $(r+1)/(2r+1)$ it equals $2d-2r/(M+1)$ and $d(2r+1)/(r+1)$ respectively. Both are strictly below $2d$. This proves the separation. $\square$

## 7. Stationary twin entropy with variable degrees

For a strongly connected oriented graph on at least two vertices take its simple random walk with stationary law $\pi$. Use the actual zero-one support
\[
 \Omega={\bf1}(I+A+A^\top+A^2+AA^\top+A^\top A>0),\qquad
 \mathcal D=\sum_u\pi_u\log\frac{(\Omega\pi)_u}{\pi_u}-\log(3d+1).
\]
Since $(\Omega\pi)_u\le1$, nonnegative $\mathcal D$ implies $n\ge3d+1$ by $H(\pi)\le\log n$. All logs are natural.

**Two corrections.** On $C_5$ the entry $0,2$ is one and $2,0$ is zero, so this support need not be symmetric. A minimax transpose cannot in general be suppressed. Also, deleting one arc between consecutive blocks in a four-cycle of independent triples leaves that adjacent pair uncovered in both directions. Every deletion count is less than half the opposite block size. This disproves the general coverage assertion of Wave 17 §4.3(1). Counting surviving neighbors in the intermediate block handles opposite blocks, but the adjacent case requires separate justification.

**A useful immediate test.** For any missing entry $\Omega(u,v)=0$, the sets $\{u,v\},O(u),O(v),I(v)$ are pairwise disjoint. In particular
\[
 n\ge 2+d^+(u)+d^+(v)+d^-(v).
\]
The common-successor condition and the absence of $u\to\cdot\to v$ give the only nontrivial disjointness checks. In a putative $n\le3d$ counterexample every column with $d^+(v)+d^-(v)\ge2d-1$ is therefore full.

**Theorem 11.** Partition a strongly connected QFree(3) graph into blocks of sizes $m_a$ over a TT-free QFree(3) quotient $H$ of at least two vertices. A quotient arc indicates a nonempty join and there are no other external arcs. Assume the following conditions.

1. Each interior is in- and out-regular of degree $r_a$, with $m_a\ge3r_a+1$.
2. Vertex $u$ in block $a$ has $D_u>0$ external successors, $D_u\ge2r_a$, and the whole graph has minimum outdegree $d\ge3$.
3. Each join $a\to b$ misses at most $m_b/20$ entries in any row and $m_a/20$ in any column. For each missing pair in that join, the column misses at most $r_a$ entries or the row misses at most $r_b$ entries.

Then $\mathcal D\ge0$. Joins can have different degrees even within one source block. No assumption of modularity, primeness, equal block size, full twin support, or uniform stationarity is used.

**Coverage.** Within a block, two vertices share a successor in any next block. A quotient two-step walk covers every pair of its endpoint blocks by intersection in the middle. For a missing $u\to v$ in a join, if its column misses at most $r_a$, one of the $r_a$ internal successors of $u$ sends to $v$, since $u$ is already missing. One internal predecessor of $u$ also sends to $v$. These give a two-step walk and a common predecessor, hence both orders of the pair in $\Omega$. Under the row condition use an internal predecessor and an internal successor of $v$ instead. Thus both directions of every join are covered.

**Block flows.** Write $\pi_u=\Pi_a\rho_a(u)$ and $d_u=D_u+r_a$. Define
\[
 \widehat d_a=\left(\sum_{u\in a}\rho_a(u)/d_u\right)^{-1},\quad
 \sigma_a(u)=\rho_a(u)\widehat d_a/d_u,\quad
 \widehat D_a=\widehat d_a-r_a,\quad \tau_a=\widehat D_a/\widehat d_a\ge2/3 .
\]
Let $e(u,b)$ count successors of $u$ in $b$ and set
\[
 T_{ab}=\sum_{u\in a}\sigma_a(u)e(u,b)/\widehat D_a,\quad
 f_a=\Pi_a\tau_a,\quad
 L_{ab}=\frac{m_b}{\widehat D_aT_{ab}}\quad(T_{ab}>0).
\]
Since $\sum\sigma_a D_u=\widehat D_a$, $T$ is stochastic. Summing stationarity over each block gives $fT=f$, and $1\le L_{ab}\le20/19$. The incoming endpoint law from $a$ to $b$ and its mixture are
\[
 \eta_{ab}(v)=\frac{\sum_{u\in a:\,u\to v}\sigma_a(u)}{\widehat D_a T_{ab}},
 \qquad
 \eta_b=\sum_a(f_aT_{ab}/f_b)\eta_{ab}.
\]
All expressions involving joins sum only over positive entries. With $P_b$ the doubly stochastic walk on the interior (identity for $r_b=0$), stationarity at each vertex reads
\[
 \rho_b=\tau_b\eta_b+(1-\tau_b)\sigma_b P_b . \tag{9}
\]

**Entropy lower bound.** For any $\pi$-stationary kernel $Q$ supported in $\Omega$, nonnegativity of relative entropy against row law $\Omega_{uv}\pi_v/(\Omega\pi)_u$ gives
$\mathcal D+\log(3d+1)\ge\sum_u\pi_u H(Q_u)$.
Indeed the target log-mass terms sum to $\sum_v\pi_v\log\pi_v$. Here $H(p)=-\sum p_i\log p_i$, using $0\log0=0$. Put $K=3d+1$, $\lambda_a=3d\tau_a/K\ge3/5$. Reverse $T$ with respect to $f$ to get $T^*_{ab}=f_bT_{ba}/f_a$. Use the block transition
\[
 Q^0_{ab}=(1-\lambda_a){\bf1}_{a=b}
       +\frac{\lambda_a}{3}(T+T^*+T^2)_{ab},
\]
then sample in the target block according to $\rho_b$. This is stationary since $\Pi_a\lambda_a=(3d/K)f_a$. Its support is covered as above. The four block supports are disjoint by the two quotient restrictions. Reversal preserves total row entropy weighted by $f$ (expand the logs), and concavity gives $\sum f_a H((T^2)_a)\ge\sum f_a H(T_a)$. The entropy chain rule therefore gives the lower bound
\[
 \sum_a\Pi_a[h_2(\lambda_a)+\lambda_a\log3+\lambda_a H(T_a)+H(\rho_a)]
\]
on $\mathcal D+\log K$, where $h_2$ is binary entropy. Substitute $H(T_a)=\log\widehat D_a-\sum_b T_{ab}\log m_b+\sum_bT_{ab}\log L_{ab}$ and use stationarity of $f$. Writing $J(p)=\log m-H(p)$ for divergence from the uniform law on $m$ points and $C_a=\widehat d_a/d\ge1$, this gives
\[
 \mathcal D\ge\sum_a\Pi_a\left[
 \lambda_a\log C_a+(1-\lambda_a)\log\frac{m_a}{1+3dr_a/\widehat d_a}
 -J(\rho_a)+\lambda_a\sum_b T_{ab}\log L_{ab}\right]. \tag{10}
\]
The second term is nonnegative. We bound the distortion by the other two positive terms.

**Exact distortion bounds.** In a fixed block the ratio of smallest to largest degree is at least $19/20$ by the row assumption. Thus $19/20\le\sigma/\rho\le20/19$. Since $m_b\eta_{ab}\le20/19$, (9) gives
\[
 m_b\max\rho_b\le\frac{(20/19)\tau_b}{1-(1-\tau_b)20/19}\le40/37,\qquad
 m_b\max\sigma_b\le800/703 .
\]
A column misses at most $40/703$ of the incoming $\sigma_a$-mass. With $L=L_{ab}$, $X=m_b\eta_{ab}(v)$ therefore lies in $[(663/703)L,L]$ and has mean one under the uniform law. Hence
\[
 J(\eta_{ab})\le {\mathbb E}(X-1)^2
 \le(L-1)(1-L/2)\le\frac{L-1}{2L}\le\tfrac12\log L.
\]
The first step uses $\log X\le X-1$, the second averages $(L-X)(X-L/2)\ge0$, and the third has gap $(L-1)^3/(2L)$. Equation (9) also gives
\[
 m_b\min\rho_b\ge\frac{\tau_b(663/703)}{1-(1-\tau_b)19/20}
 \ge(40/41)(663/703),\qquad
 \max\rho_b/\min\rho_b\le779/663<6/5 .
\]
Now $\sigma_a\le C_a\rho_a$, so the total variation distance is at most $1-1/C_a\le\log C_a$ by summing the common mass. Therefore
\[
 J(\sigma_a)-J(\rho_a)
 =D_{\rm KL}(\sigma_a\Vert\rho_a)+\sum(\sigma_a-\rho_a)\log(m_a\rho_a)
 \le(6/5)\log C_a .
\]
Indeed the logarithm's range has length at most $\log(6/5)\le1/5$. Convexity in (9) and entropy increase under a doubly stochastic map (coordinatewise Jensen) give
\[
 J(\rho_b)\le J(\eta_b)+\frac{1-\tau_b}{\tau_b}\frac65\log C_b
 \le J(\eta_b)+\lambda_b\log C_b.
\]
Finally convexity of $J$ on the incoming mixture gives
\[
 \sum_b\Pi_b J(\eta_b)
 \le \sum_{a,b}\frac{\Pi_b f_aT_{ab}}{2 f_b}\log L_{ab}
 \le \sum_{a,b}\Pi_a\lambda_a T_{ab}\log L_{ab},
\]
since $\lambda_b\ge1/2$. Substitution in (10) proves the theorem. $\square$

## 8. How much of the unrestricted problem is already prime?

**Theorem 12.** The universal inequality $\mathcal D\ge0$ on strongly connected QFree(3) graphs of order at least two is equivalent to its restriction to strongly connected prime out-irregular examples where every out-neighborhood contains a directed cycle and every in-neighborhood contains an induced forward cyclic power $C_{3t+1}^{1,\ldots,t}$ for some common $t\ge2$. The same restriction is sufficient for the unweighted CH(3) order bound. The two equivalences use different arguments. In both constructions $t$ can be taken arbitrarily large at fixed base.

**Interior and joins.** Start with an arbitrary strongly connected QFree(3) graph $H$ on at least two vertices, degrees $d_a$, minimum $\delta$ and maximum $\Delta$. Take an integer $t\ge2$, $m=12t+4$, $r=4t+1$. Over each base vertex use the group $\mathbb Z/m$ with forward differences
\[
 \{j:j\equiv1\bmod4\}\ \cup\ \{4,8,\ldots,4t\}.
\]
This is a regular four-cycle substitution with cyclic powers of radius $t$ on $3t+1$ vertices in each residue class. It has degree $r$ and is QFree(3). Every out-neighborhood contains a whole next class, and every in-neighborhood a previous class with at least $(3t+1)\binom t2$ TTs. A base join $a\to b$ retains just pairs with target minus source index in a nonempty proper subset $S_a$ with distinct translates. The graph remains QFree(3), since a triangle using two blocks requires a digon of blocks and one using three requires a base triangle. It is strongly connected. Write $E_a=d_a|S_a|$.

**Primeness.** Two module members in one block force a member in every adjacent block by the distinct translates of the outgoing or incoming difference set. If a module meets blocks $a,b$, fix one member in each. Outside vertices in $a$ must see these two identically. Their relations to the member in $b$ exclude at least one of the two arc directions, so at most $2r$ can lie outside the module in $a$ (there are $r$ in each direction and $r$ nonneighbors of the local member). Thus each met block contains at least $r+1$ members. Propagation reaches all blocks. An outside vertex has at most $r$ internal nonneighbors and hence sees some internal member by an arc. A predecessor block and a successor block are both met and forbid the two possible uniform arc directions. This contradiction proves primeness.

**Stationary reduction.** Choose nonconstant $e_a\in\{1,2\}$ and take $m\ge20\Delta^2+10$. Define
\[
 B_a=\left\lfloor\frac{\delta m-4e_a\Delta^2}{d_a}\right\rfloor,\qquad
 S_a=\{0,\ldots,B_a-1\}\cup
       \{jB_a:1\le j\le\lfloor(m-1)/B_a\rfloor\}.
\]
Then $m/(2d_a)\le B_a\le m-4$, by $(\delta-1/2)m\ge8\Delta^2+d_a$. The cyclic run containing $[0,B_a]$ is uniquely longest, possibly extending across zero by one multiple. Other multiples are isolated, and the set is proper. Thus translates are distinct. Moreover
\[
 \delta m-4e_a\Delta^2-\Delta+1
 \le E_a\le\delta m-4e_a\Delta^2+2\Delta^2.
\]
The two intervals are disjoint, so outdegrees are not constant.

The lifted support is exactly blockwise $\Omega(H)$. The inclusion into that support follows by projection, allowing an internal step to project to equality. For the converse, within each block every pair shares an external successor because $S_a-S_a$ covers the whole group. In general both sums and differences of two such sets fill the group. Take the smaller $B$ and add its multiples, starting with zero, to a consecutive interval of length $B$ from the other set, or subtract that interval. This covers at least $m$ consecutive residues, and reversing a difference preserves coverage. This handles all two-step and common-neighbor pairs in the quotient. For a quotient join, choose an allowed difference in the appropriate residue class modulo four. This gives a walk via an internal successor of the tail for forward coverage and a common predecessor via an internal predecessor of the tail for reverse coverage.

Simultaneous translation of all block indices is an automorphism, so the stationary law is uniform conditionally within each block. The embedded exit walk is the simple random walk of $H$. If $\pi^H$ is its stationary law, the block law satisfies
\[
 \Pi_a\ \propto\ \pi^H_a(1+r/E_a).
\]
Indeed $\Pi_a E_a/(E_a+r)$ is stationary for the exit walk. Since $E_a/m\to\delta$, $\Pi\to\pi^H$ and $(3\min_a(E_a+r)+1)/m\to3\delta+1$. Blockwise coverage gives exactly
\[
 \mathcal D(D_m)=
 \sum_a\Pi_a\log\frac{(\Omega(H)\Pi)_a}{\Pi_a}
 -\log\frac{3\min_a(E_a+r)+1}{m}\ \longrightarrow\ \mathcal D(H).
\]
Nonnegativity on the restricted family passes to the limit. The converse is inclusion. Every limit here is at fixed $H$.

**Finite CH reduction.** If there were a counterexample with minimum outdegree $d>0$ and order at most $3d$, keep exactly $d$ outgoing arcs per vertex and restrict to a sink strongly connected component. The resulting base has outdegree $d$ throughout and order at most $3d$. Use the same interiors but take $S_a=\{1,\ldots,m-e_a\}$ for nonconstant $e_a\in\{1,2\}$. These intervals have distinct translates. Only one or two entries are missing per join row and column. The preceding primeness proof applies. Choose $r\ge2d$. Then $\delta^+(D_m)=d(m-2)+r\ge md$ whereas $|D_m|\le3md$. This is a prime out-irregular counterexample in the asserted class. The case $d=0$ is immediate for nonempty graphs. $\square$

This reduction explains why controlling stationary distortion on nearly complete joins alone cannot finish the unrestricted problem. The quotient of the last construction can still be an arbitrary out-regular QFree(3) graph. The TT-free quotient hypothesis of Theorem 11 does real work.

## 9. Reproduction and formalization notes

The definitions in §§1–2 follow the [Wave 17 report](../wave17_s6_ch3_all_s_quadpe_2root_and_om3dv/report.md), with the continuum and flow background in [Wave 16](../wave16_s6_ch3_quadpe_sion_ttsink_svb3/report.md) and the PE and substitution normalization in [Wave 15](../wave15_s5_ch3_slot7c1_pe_and_svb3/report.md). The perturbed-dual warning is in [Carbon §3.2](../cycle5_carbon_gate15_doublyreg_and_quadpe/report.md). The arguments here work on the primal or its exact clipped value. The escape normalization is the two-marginal term of [B1.1](../cycle2_carbon_ch3_and_sawtooth_immune/report.md).

Run from this directory with SymPy available.

~~~sh
/home/brielms/.venvs/dag_ch/bin/python -u -B -W error verify_astra_u5.py
python3 -u -B -W error verify_astra_u5.py
~~~

Both commands completed with exit code 0, no warnings and no bytecode cache. Measured wall times for the final verifier were 14.606 s and 10.260 s respectively. The second command dispatches to the supplied environment if the default interpreter cannot locate SymPy. No input data, solver, network or generated files are required. All certificate arithmetic uses integers, rational fractions or symbolic identities.

* The symbolic checks expand (1), the telescope in (3), the comparison of denominators, the sink square in (5), the prefix equality, the collision integral, and the rational distortion inequalities. The counterexample uses a symbolic leaf count and direct evaluation of the original box objective. It tests both the witness and the optimized value.
* The path check compares symbolic endpoint and interior rows including all short overlaps. Separately, 135 rational examples run the actual prescribed-sum recursion, checking the box, sum and objective. Other checks exercise three-layer diamonds, a shared source with negative contributions, and both versions of (5).
* For $r\in\{1,2,3,5,9,13\}$ the verifier builds Theorem 10, checks strong connectivity, triangle exclusion, degrees, primeness, both escape blocks, the uniform marginals and the two capacity formulas. It checks the equality underlying (6) on every arc.
* A nonuniform example for Theorem 11 has five blocks of size 20, radius 6, with one deleted arc per adjacent join from local index 0 to index 1. The graph is prime, with degrees 25 and 26 and 80 covered entries per row. Exact stationarity and $\sum_u\pi_u^2/(\Omega\pi)_u<1/76$ give strictly positive $\mathcal D$ by Jensen applied to $-\log$.
* The lifts have orders 196 and 528. In the second test the base is $C_6$ plus $0\to2$, with stationary weights $(2,1,2,2,2,2)/11$. The verifier checks the difference-set construction directly at $m=88$, slightly below the convenient sufficient bound $20\Delta^2+10=90$, including the resulting support and stationary law. For prime tests it closes each pair under all vertices distinguishing current members from a fixed member. Any containing module must include that closure. On translation-invariant examples the code first verifies the automorphism and then checks representatives of every pair orbit.

For formalization, (2) is a finite regrouping by ordered endpoints. The neighbor expectations can be replaced by sums with coefficients $w_i/a,w_j/d$ only when both degrees are positive, with pure endpoints separate. Theorem 3 uses induction on the cardinality of positive support. Its gradient notation abbreviates the linear coefficient in a quadratic expansion, so no differentiability lemma is needed. Theorem 4 uses only the five indicator identities. It gives a direct finite proof without Brouwer. The entropy and limiting arguments in §§7–8 are logically independent of this quadratic proof.

Target A still requires a proof for unrestricted branching at mixed vertices, even before addressing arbitrary shortcut deficits. The example in §2 removes the large-$\alpha$ guarantee of the proposed switch. In Target B, neither the sign in (7) nor the lower bound in (8) has been forced at some root of every graph. Theorem 12 preserves the full difficulty of the unrestricted problem inside the specified prime class.
