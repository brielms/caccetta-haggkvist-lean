# Turn 14 · Track A · Threshold certificates and tight commutators

**OPEN.** The threshold inequality on arbitrary $q$-free graphs, CH at three, and CH for all $q\ge3$ remain open here. No admissible threshold violation or nonzero tight commutator is found. The exact new results are a walk theorem at every cutoff, a proof for arbitrary triangle-free underlying graphs at three with equality classified, integer polynomial certificates on the two order-31 controls and other Cayley graphs, and a composition law that gives a sharp dichotomy for the diagonal of the commutator.

Throughout $D$ is a finite nonempty oriented graph with outgoing adjacency $A$. Write $O_i,I_i,F_i$ for its out-neighbors, in-neighbors and distinct non-neighbors. Put $J=\mathbf1\mathbf1^T$, $F=J-I-A-A^T$, $q\ge3$, $h=q-2$. The condition of being $q$-free forbids directed cycles of length at most $q$. All inequalities between vectors are coordinatewise. For $x\ge0$ let
$$
 y=(b\mathbf1-qAx)_+,\qquad
 V_D(x;b)=\|y\|^2+(q/h)x^TFx,\qquad Y=\mathbf1^Ty .
$$
Call $V_D(x;b)\ge b^2$ for all $b,x\ge0$ the threshold inequality. We normally set $b=1$ by homogeneity. We use the substitution identity and arc-deletion monotonicity from [Turn 12, §5](dag_turn12_trackA.md). The threshold inequality would give ordinary CH directly. At $b=n$, $x=\mathbf1$, minimum outdegree at least $n/q$ would make $y=0$ and $V\le(q/h)n(n-1-2n/q)=n^2-qn/h$.

## 1. PROVED · What deletion costs at a first failure

Assume a failure of smallest order, choose a global minimum, and among these maximize the number of rows in $S=\{i:q(Ax)_i\le1\}$. A minimizer exists by coordinatewise truncation at $1/q$. We can use a strong saturated prime graph by [Turn 12, §§5 and 10](dag_turn12_trackA.md). In the hereditary arguments below only minimality among induced subgraphs is needed. It gives $x>0$, since deleting a zero coordinate removes a nonnegative square. With $s=(qAx-\mathbf1)_+$, $U=\{i:y_i>0\}$ and $\delta=1-Y$, the first and second order conditions are
$$
 Fx=hA^Ty,\qquad V=Y<1,\qquad
 H_S=F+qh A_S^TA_S\succ0,\qquad
 H_S x=h A_S^T\mathbf1_S.                                      \tag{1}
$$
Here $A_S$ retains all columns. These are Turn 12 (15), (27). Every vertex of a nontrivial strong 3-free graph has a gap. Otherwise its nonempty outgoing side has no return to it or to its incoming side. Thus **even $U$ hits every column** by the first equation. In particular $x_i<1/q$ everywhere, and $U$ contains a cycle of length at least $q+1$. Columns of $A_S$ must be distinct, since the difference of two identical columns would give direction $e_i-e_j$ with quadratic value $-2F_{ij}\le0$. More generally on a clique $C$ of the underlying graph the columns indexed by $C$ are independent in $A_S$ because $F[C]=0$.

### PROVED · Exact deletion, including crossed thresholds

Let $T$ be nonempty and proper, $z=x\mathbf1_T$ coordinatewise, $a=qAz$. Then
$$
 V_{D-T}(x_{-T};1)-Y
 =\frac qh z^TFz+\sum_{i\notin T}(a_i-s_i)_+^2
              -\sum_{i\in T}(y_i^2+2y_i a_i).                    \tag{2}
$$
Indeed the new square before removing rows is $y_i^2+2y_i a_i+(a_i-s_i)_+^2$, including at a kink. The linear change of the gap term is $-2(q/h)z^TFx=-2y^Ta$. In particular
$$
 \boxed{\quad \delta+y_v^2\le\sum_{i\to v}(qx_v-s_i)_+^2
                       \le q^2 |I_v|x_v^2 .\quad}                \tag{3}
$$
An inactive $v$ loses no square of its own. It still has a predecessor in $U$, contributing the full $q^2x_v^2$ after linear cancellation. So inactivity alone gives no deletion contradiction. The simultaneous subset test (2) must be at least $\delta$ for every such $T$.

**PROVED · An inverse-matrix strengthening.** Put $L=(q/h)(F+qhA^TA)\succ0$, $M=L^{-1}$. A squared positive part has remainder at most the square of the increment. Thus $V(x+u;1)\le Y+u^TLu$ by (1). Choose $v$ minimizing $x_v^2/M_{vv}$ and put $u=-x_vMe_v/M_{vv}$. The coordinate $v$ vanishes and all others stay positive by strict Cauchy–Schwarz for $M$. Deleting $v$ now gives
$$
 \delta+(1-q[A(x+u)]_v)_+^2
 \ \le\ \min_j x_j^2/M_{jj}.                                   \tag{4}
$$
This also implies $\delta\,\mathrm{tr}(M)\le\|x\|^2$. It accounts for perturbations of all columns at once.

### PROVED · Pairings and the two-step split

The exact bilinear identities are
$$
 x^TFx=\frac hq(Y-\|y\|^2),\qquad
 y^TFx=\frac h2(Y^2-\|y\|^2-y^TFy),\qquad
 x^TFAx=h y^TA^2x.                                               \tag{5}
$$
For example, the middle one uses $y^TA^Ty=y^TAy$. Substituting $qAx=\mathbf1-y+s$ in the last gives
$$
 q y^T(A^2\circ F)x
 =\sum_i y_i|O_i|-y^TAy+y^TAs-q y^T(A^2\circ A)x.               \tag{6}
$$
Indeed $A^2$ has no diagonal or reverse-arc entry. The last term records exactly the transitive shortcuts. A useful rowwise version at three, valid for **every** $i\to j$, is
$$
 1\le 3y(I_i)+y_j+3x(O_i\cap O_j)-3x(F_i\setminus O_j).
                                                                    \tag{7}
$$
This follows by writing $O_j\subset O_i\cup F_i$ and $x(F_i)=y(I_i)$. In (7) one can average over successors or take the minimum. Dropping just the last, favorable term will suffice in §2 when shortcuts are absent.

**OPEN.** Equations (2)–(7) do not exclude inactive rows at a first failure or give the required sign for the shortcut contribution in general.

## 2. PROVED · A walk theorem for all weights and all cutoffs

**Theorem 1.** Suppose $D$ is $q$-free and satisfies the following two conditions.

1. No arc has the same endpoints, in order, as a directed path of length $2,\ldots,q-1$.
2. For $q\ge4$, every entry of $A^2$ is at most one.

Then $V_D(x;b)\ge b^2$ for every nonnegative $x,b$. In particular this holds whenever the underlying undirected girth is greater than $q$. At three the theorem covers every orientation of a triangle-free graph, including all crowns, with no bound on two-step multiplicity.

Both conditions pass to induced subgraphs. A short shortcut gives an undirected cycle of length at most $q$, and two distinct directed two-step paths with the same endpoints give an undirected four-cycle. The hypotheses still allow, for example, an alternating orientation of a four-cycle at $q\ge4$.

We prove the stronger statement that for *arbitrary* $x,y\ge0$,
$$
 Fx=hA^Ty,\qquad qAx+y\ge\mathbf1
 \quad\Longrightarrow\quad Y\ge1.                               \tag{8}
$$
Applying (8) on a smallest failing induced subgraph would contradict (1). A sink immediately gives (8). Otherwise choose **any** directed path $i=i_0\to i_1\to\cdots\to i_h$. The $h$ rows $O_{i_1},\ldots,O_{i_h}$ are disjoint subsets of $F_i$. A return to $i$ or an exit into $I_i$ creates a forbidden short cycle. An exit into $O_i$ or an overlap of two rows gives a forbidden shortcut. Thus
$$
 q\,y(I_i)\ge1-\frac1h\sum_{j=1}^h y_{i_j}.                     \tag{9}
$$
In particular $Y>0$. Any random walk supported on such paths gives (9) in expectation. No stationarity of the chosen walk is needed.

### PROVED · Cutoff three and the entire equality case

Here a transitive triangle would give a shortcut, so the underlying graph is triangle-free. Choose any successor $\sigma(i)$ at each row. Multiply (9) by $y_i$ and sum to get
$$
 Y\le3y^TAy+\sum_i y_i y_{\sigma(i)}\le4y^TAy\le Y^2.           \tag{10}
$$
For the last inequality, merge two nonadjacent positive masses at the endpoint with greater total neighboring mass. This never decreases $y^TAy$ and ends on at most two adjacent vertices, with product at most $Y^2/4$. This proves (8).

For $b=1$, $x=0$ gives equality precisely at order one. For $x\ne0$, equality in the threshold inequality holds exactly in the following cases on the positive support $T$ of $x$, subject in every case to $3x(O_i)\ge1$ for $i\notin T$.

* $T$ is a single vertex.
* $T$ induces a single arc, and the head has weight at least $1/3$.
* $T$ induces a directed four-cycle, with each weight $1/4$.

Indeed deletion of zero coordinates leaves a value at least one and hence removes zero residuals only. The restricted positive point is a minimizer, so (1)'s first two equalities hold with $Y=1$. If there is a sink, its square consumes the whole budget, forcing $F[T]=0$. In the sinkless case each vertex has a gap. A vertex adjacent to everyone would have independent neighbors, with every out-neighbor a sink. Thus $A^Ty>0$ on $T$. Equality in (10) holds for **every** selector. Each positive $y_i$ has at most one positive successor, and if it has one it cannot have any other successor. Every vertex needs a positive predecessor. Counting first on the positive $y$-support forces one successor there for each of its vertices, leaving no exits to other vertices. Hence $y>0$ and the support is a union of directed cycles. Equality in (9) summed without weights gives $|T|=4Y=4$. On this cycle (9) is $3y_{i-1}+y_{i+1}=1$, forcing $y_i=1/4$ and then $x_i=1/4$. Direct substitution verifies sufficiency.

### PROVED · Cutoffs $q\ge4$ by redistribution around a shortest cycle

Let $C$ be a shortest directed cycle, of length $m\ge q+1$. It has no chords. Write $d_v=|O_v\cap C|$ and $H=\{v:qd_v>m\}$. Summing (9) on the cycle in its cyclic order gives
$$
 m\le q\sum_v d_v y_v+y(C).                                     \tag{11}
$$
A vertex on $C$ has $d_v=1$. Every $v\in H$ is exterior and hits at least two vertices of $C$.

**First claim.** No vertex of $C$ enters $v\in H$. If $c\to v\to c'$ with $c,c'\in C$, shortestness forces the forward cyclic distance from $c$ to $c'$ to be one or two. The first gives a shortcut, the second two directed two-step paths. Coincidence would be a digon.

**Second claim.** If $u\to v$ with $v\in H$, then
$$
 d_u+(q-1)d_v\le m,\qquad m-qd_u\ge(q-1)(qd_v-m)>0.             \tag{12}
$$
Consecutive $v$-hits on $C$ have forward spacing at least $q-1$ by the shortcut condition. No $u$-hit is a $v$-hit. In an interval between consecutive $v$-hits containing $a\ge1$ hits of $u$, the first is at distance at least $q-2$ from the left endpoint by the path from $u$ through $v$. The last is at least two before the right endpoint by condition 2. The $u$-hits themselves are spaced at least $q-1$. The interval therefore has length at least $q+(a-1)(q-1)\ge q-1+a$. Sum the intervals, including empty ones, to obtain (12).

Suppose $Y<1$. For $v\in H$ take a path immediately entering $C$ and staying on it. From (9),
$$
 a_v=y(I_v)\ge (1-y(C))/q>0 .
$$
For each $u$ with $L_u=O_u\cap H\ne\varnothing$, choose $v\in L_u$ with smallest $a_v$. The sets $C,L_u,I_v$ are pairwise disjoint. The only extra check is $I_v\cap L_u=\varnothing$, by the forbidden shortcut from $u$ to $v$. Consequently
$$
 \sum_{w\in L_u} y_w/a_w\le y(L_u)/a_v
 \le (Y-y(C)-a_v)/a_v\le q-1 .                                  \tag{13}
$$
Distribute $(qd_v-m)y_v$ from each high vertex to its predecessors $u$ in shares $y_u/a_v$. By (12) and (13), the amount received by $u$ is at most $(m-qd_u)y_u$. No cycle vertex receives anything. On $C$ the available difference $(m-q)y(C)$ already covers $y(C)$. Thus the right side of (11) is at most $mY<m$, impossible. This proves Theorem 1.

**PROVED · A weaker local requirement.** In the proof at $q\ge4$ the exclusion of two-step diamonds is used only at the chosen shortest cycle, to exclude entry from $C$ to a high vertex and to prove (12). If those two conclusions hold directly on some shortest cycle in each sinkless induced subgraph, condition 2 may be dropped. In particular they are automatic when there are no high vertices.

**OPEN.** General short shortcuts can erase the disjointness behind (9). The order-31 examples in §4 have such shortcuts. The proof of (11) alone cannot compensate for this loss.

## 3. PROVED · The linear alternative and its exact limit

A fractional certificate for (8) is
$$
 w\ge0,\quad \mathbf1^Tw=1,\quad
 Fz\ge h A^Tw,\qquad qAz+w\le\mathbf1,\qquad z\in\mathbb R^n.     \tag{14}
$$
Indeed $1-w^Ty\le q w^TAx\le(q/h)x^TFz=q y^TAz\le Y-w^Ty$. Conversely minimize $Y$ subject to the premises of (8). The dual maximizes $\mathbf1^Tw$ with the two inequalities in (14), $w\ge0$ and $z$ free. It is feasible at zero. If the primal is infeasible the dual is unbounded by the linear alternative, and otherwise strong LP duality applies. Any dual value at least one scales down to (14). Thus (14) is equivalent to (8).

One sufficient special case is a nonnegative matrix $T$ with row sums one, $hTA\le F$, and $z\ge0$ of mass one with $qAz+T^Tz\le\mathbf1$. Take $w=T^Tz$. The mean of the $h$ positive-distance transition matrices in (9) supplies the first part, although the second is a separate requirement. Another useful case is $z=w=\mathbf1/n$ whenever $q d_i^+\le n-1$ and $d_i^++(q-1)d_i^-\le n-1$ for all $i$. For excluding an interior minimum on a specified graph it is enough to require the final vector inequality in (14) on $U$ alone. A certificate for just the full graph here need not handle the boundary faces.

**BARRIER / KILLED · Even signed $z$ cannot always work.** At three take the zero-based outgoing masks
$$
 (7686,15884,15896,16176,16224,16321,16259,16135,
   2561,1024,10240,4096,8704,256).
$$
This is a strong saturated prime. The full matrix $F+3A^TA$ has leading principal determinants
$$
 12,72,351,1359,3915,10424,13676,7896,27504,180792,
 656028,2087256,5896416,16468000.
$$
In units of $1/12000$ let
$$
 \begin{aligned}
 x&=(12,12,12,12,3907,21,12,12,3970,3979,4000,3979,4000,3991),\\
 y&=(0,12,24,12,12,12,3907,3991,0,0,0,0,0,90).
 \end{aligned}
$$
Then $Fx=A^Ty$, $3Ax+y\ge\mathbf1$, $Y=8060/12000$. But $y^T(3Ax+y-\mathbf1)=508308320/12000^2>0$. This kills (8) and (14) on the specified class. It is **not** a threshold violation. The missing condition is precisely complementarity of the residual and the surplus.

## 4. PROVED · Integer quadratic certificates that keep both complementarity equations

**Theorem 2.** The threshold inequality is strict for $b>0$ at every weight on each graph in the next two tables. These certificates do not require checking $2^n$ supports.

Set $t=qx$ and use homogeneous variables $Z=(b,t,y)$. At a global minimum with $V\le b^2$ and $b>0$, choose $0\le t\le b\mathbf1$ by truncation. Write
$$
 s=At+y-b\mathbf1,\quad f=Ft-qh A^Ty,\quad
 c=b\mathbf1-t,\quad d=b-\mathbf1^Ty .
$$
All of $s,f,c,d$ are nonnegative. In fact the gradient in $t$ is $2f/(qh)$ on the original nonnegative orthant, so $t_i f_i=0$ including at the upper truncation value. Also $y_i s_i=0$. Pairing these equations gives $V=bY$, proving $d\ge0$. These are global minimum conditions with arbitrary zero coordinates.

Form a sum of the following homogeneous quadratics, using nonnegative coefficients except on the last line.

* Products $bs_i,bd,t_i d,y_i d,t_i s_j,y_i s_j,t_i c_i$.
* In the enlarged list, $c_i s_j,y_i f_j,s_i d$ as well.
* Squares summed over rotations, $\sum_{a=0}^{n-1}(\sum_i r_{i+a}t_i)^2$, for integer vectors $r$ indexed cyclically. The lab uses rounded $100\cos(2\pi ki/n)$, $1\le k\le\lfloor n/2\rfloor$. Any integer vectors are valid.
* The identically vanishing products $t_i f_i,y_i s_i$ with **signed** coefficients.

If every coefficient of the resulting polynomial is strictly negative, it cannot be nonnegative at $Z\ge0$, $b>0$. The lab uses linear programming only to propose multipliers. It multiplies the unscaled multipliers by $10^{10}$ and rounds to integers. For a raw product matrix $M$ the checked entry is $M_{ij}+M_{ji}$ for $i\le j$, doubling the diagonal. The test verifies signs on restricted multipliers, an integer bound on absolute dot products before multiplication, and strict negativity at **every** entry. The maximum checked integer is reported below. Its scale has no extremal meaning.

| Graph | $q$ | Products and square sums | Nonzero multipliers | Largest checked integer |
|---|---:|---:|---:|---:|
| Z31 | 3 | 2,124 | 906 | $-9999681707$ |
| Edited31 | 3 | 4,077 | 990 | $-9999670304$ |
| SplitCrown18 | 3 | 1,432 | 178 | $-9999804313$ |
| Z31binary | 4 | 2,124 | 502 | $-9999761685$ |
| Product on $4\times5$ | 3 | 931 | 239 | $-9999999998$ |
| Binary on 15 | 3 | 548 | 214 | $-9999824760$ |
| Product on $5\times5$ | 4 | 1,413 | 397 | $-9999999998$ |
| Product on $6\times5$ | 5 | 1,996 | 589 | $-9999332090$ |
| Product on $7\times5$ | 6 | 2,678 | 824 | $-9999547202$ |

Here Z31 has steps $1,2,3,4,8,9,16,17$. Edited31 inserts $0\to5$ and deletes $5\to14,22\to0$. Those and SplitCrown18 are the fixtures of [dag_controls.py](dag_controls.py). The product is Cayley on $\mathbb Z_{q+1}\times\mathbb Z_5$ with steps $(1,j)$ for $0\le j\le2$.

### PROVED · Rotation reduction

On a circulant, take a product with first label zero and sum its translates. It suffices to accumulate its ordered coefficient matrix in unordered monomial orbits $b^2,bt,by,tt,ty,yy$. Within a same-vector pair use the smaller cyclic distance, and for $ty$ retain the directed offset. The coefficient on any monomial after translation is its bin total times the positive stabilizer order. This justifies using a single unshifted square per frequency in the bin calculation. No symmetry is imposed on $x$ or $y$.

| Graph | $q$ | Columns | Nonzero | Largest bin total |
|---|---:|---:|---:|---:|
| Z31 | 3 | 147 | 37 | $-9999721995$ |
| Z63extra | 4 | 291 | 26 | $-9999753903$ |
| Binary on 15 | 3 | 75 | 20 | $-9999996241$ |
| Binary on 31 | 4 | 147 | 21 | $-9999999996$ |
| Binary on 63 | 5 | 291 | 24 | $-9999999981$ |
| Binary on 127 | 6 | 579 | 60 | $-9999999998$ |
| Paley subgraph on 43 | 3 | 201 | 23 | $-9999562450$ |
| Paley subgraph on 43 | 4 | 201 | 22 | $-9999724563$ |
| Paley subgraph on 43 | 5 | 201 | 29 | $-9999999993$ |
| Paley subgraph on 43 | 6 | 201 | 33 | $-9999999990$ |

The binary graph has steps $2^j$, $0\le j\le q$, modulo $2^{q+1}-1$. Z63extra uses $1,2,3,4,8,16,17,32,33$. The Paley tournament itself has directed triangles. In increasing order of the nonzero squares modulo 43, keep a step precisely when its addition preserves $q$-freeness. The resulting step lists at three through six are $(1,4,6,9,10,11,13,14)$, $(1,4,6,9,10)$, $(1,4,6,9)$ and $(1,4,6)$.

### PROVED · A second finite method by splitting complementary pairs

The same system yields short exact proofs even on the 14-vertex graph that kills (14). Start with the matrix $L$ of linear forms $t,y,f,s,c,d$ in the variables $(b,t,y)$. At a node the rows of $M$ consist of $L$ and negatives of forms already forced to zero. A leaf supplies integers $w\ge0$ with $w^TM$ strictly negative in every coordinate, impossible for $MZ\ge0$, $Z\ge0$, $b>0$. Otherwise choose one of the pairs $(t_i,f_i)$ or $(y_i,s_i)$ and branch on which member vanishes. The two children cover the parent even at a tie. Floating-point solutions propose the split and the multipliers, with all leaf tests checked in integers after scaling by $10^8$. There is no pruning on numerical infeasibility. The following completed trees prove the strict threshold inequality for these whole graphs at $q=3$.

| Graph | Nodes | Leaves | Depth | Splits on $t_i f_i$ | Splits on $y_i s_i$ |
|---|---:|---:|---:|---:|---:|
| §3 relaxation witness | 87 | 44 | 10 | 36 | 7 |
| base10 | 37 | 19 | 7 | 17 | 1 |
| Mirror14 | 395 | 198 | 19 | 84 | 113 |
| Mirror10 | 151 | 76 | 11 | 40 | 35 |
| Arc12 | 677 | 339 | 14 | 171 | 167 |
| Inverse10 | 15 | 8 | 4 | 7 | 0 |
| Shift10 | 37 | 19 | 6 | 17 | 1 |
| SplitCrown18 | 9 | 5 | 3 | 4 | 0 |

There is also an exact completeness statement for **strictness**. At a fully split leaf, any feasible point with $b>0$ would satisfy $y=(b\mathbf1-At)_+$ and $V=bY\le b^2$. Conversely a non-strict point somewhere produces a global minimizer in some leaf. With $b=0$, bounds $0\le t\le b\mathbf1$, $0\le Y\le b$ force the zero vector. Thus for a strict graph every fully split cone intersects the nonnegative orthant only at zero. The linear alternative applied after normalizing $\sum Z=1$ gives nonnegative multipliers with $w^TM\le-\mathbf1^T$, which can be taken rational and cleared to integers. This statement concerns existence of proof trees. The lab's search has a node cap and does not presume numerical completeness.

**PROVED · Other named families.** All $S_m$ and all the bipartite square controls follow from Theorem 1 at three. The six graphs certified in Turn 12, §10 include base10. Substitution therefore gives the threshold inequality on $\mathrm{base10}[1\gets S_5]$, both successive wraps $C_2,C_1$ of that graph, the homogeneous $C_7^{1,2}[C_4^7]$, and all heterogeneous interval trees. For the entire near-tight two-price family of [Turn 10, §4](dag_turn10_trackA.md), restore all permitted exterior pairs and all heavy-to-light pairs within a layer. This is an interval of layers, each a two-vertex transitive substitution of two intervals. Their widths $t,(M+1)t$ satisfy $qt<2qt$ and $q(M+1)t<2qtM$ for $M\ge2$. Deleting the restored arcs proves the claim for every parameter and every weight. The fixture called `nested` uses the bipartite circulant with steps 1 and 3 on eight vertices inside two interval substitutions. The other interval and single-arc deletion fixtures are covered directly by Turn 12. Together the arguments prove the threshold inequality on all 20 admissible entries of `dag_controls.controls()` and every additional named input in the lab.

**OPEN.** There is no general existence proof here for the polynomial multipliers. The finite certificates above are on the specified graphs. Strictness on a graph does not establish strictness on each induced graph.

## 5. PROVED · The full Hessian, A2 and the two-sided form

Let $B=I+qA$, $p=B^{-1}\mathbf1>0$, $r=B^{-T}\mathbf1$, $P=\sum p$, $g=\mathbf1-B^Tp$, $H=F+qhA^TA$. Invertibility follows by reduction modulo $q$. For weighted A2 put $G_p=\operatorname{diag}(Fp/p)$ and $Q_p=G_p-h(A+A^T)/2$. Directly,
$$
 \begin{aligned}
 Q_p&=H+(G_p-F)-\tfrac h2(A^TB+B^TA),\\
 u^T(G_p-F)u&=\sum_{i<j}F_{ij}p_ip_j(u_i/p_i-u_j/p_j)^2,\\
 Q_p p&=(P-1)\mathbf1+g/2 .
 \end{aligned}                                                   \tag{15}
$$
The last term in the first line has no automatic favorable sign. In particular the curvature of the threshold objective is different from the weighted A2 test.

**BARRIER / KILLED · Full Hessian positivity, even with the threshold inequality.** At any $q$ substitute two independent vertices for one label of the directed $(q+1)$-cycle. This strong $q$-free graph satisfies the threshold inequality. The difference $u$ of the twin unit coordinates gives $Au=0$ and $u^THu=-2$. At three there are even saturated prime examples with positive equalizers. On Edited31 both equalizers have minimum $5539804842657220/5720592870017448007$. Take $u_i=(-1)^i$ for $0\le i<m$, zero elsewhere. On Z31 at $m=18$ and Edited31 at $m=26$, $u^THu=-2,-1$ respectively. Both graphs satisfy the strict threshold bound by §4. Z31 is regular with $p=r=\mathbf1/25$ and $G_p=14I$, so $Q_p\succeq6I$. The two-sided form is also positive definite there, since $z_i=z_i^\star=43/25$ and $\|B\|_2\le25$ in the notation below. Thus neither the threshold inequality nor A2 nor two-sided positivity requires $H\succeq0$ at general excess.

**PROVED · Tight case.** If $P=1$, the threshold inequality forces $g=0$ by stationary differentiation at $p$ as in Turn 12 (14). Conversely at this mass both $Q_p\succeq0$ and, when $r>0$, $\mathcal L\succeq0$ separately characterize $p=r$. Indeed $p^TQ_p p=0$ and (15) force $g=0$ under A2. For $\mathcal L$ use [Turn 8, §5](dag_turn8_dagt.md), with $X=\operatorname{diag}p$, $X_r=\operatorname{diag}r$, $z=(hI+qF)p$, $z^\star=(hI+qF)r$,
$$
 \mathcal L[u,v]=\sum_i r_i z_i^\star u_i^2+\sum_i p_i z_i v_i^2
                         -2h\,u^TX_r B Xv .
$$
The constant pair has zero value at tightness. If the form is positive semidefinite it must annihilate that pair, giving $z=h\mathbf1$ and hence $g=0$. When balanced, $Q_p p=0$ gives a weighted graph Laplacian after scaling by $X$. Also $\mathcal L=h\sum_{ij}p_iB_{ij}p_j(u_i-v_j)^2$.

At balanced tightness the **exact** all-weight condition is
$$
 \frac qh u^THu\ \ge\
 \|(qAu-\alpha(u)p)_+\|^2\quad (u\in\mathbb R^n),\qquad
 \alpha(u)=\max(0,\max_i(-u_i/p_i)).                             \tag{16}
$$
Indeed for $x=bp+u\ge0$ the unclipped objective minus $b^2$ is $(q/h)u^THu$ by the value and gradient at $bp$. Clipping subtracts precisely the squared norm on the right with $b$ replacing $\alpha$. The strongest test uses the smallest feasible $b$. For $\alpha=0$ it is automatic from nonnegativity of $u^TFu$ on the orthant. Thus every nontrivial test in (16) is a boundary test. Equivalently one can move out from $p$ until the first coordinate vanishes. The clipped correction per squared displacement can only increase along the ray. This identifies the term lost by testing $H$ alone. In particular the threshold inequality forces $H\succeq0$ here.

**BARRIER / KILLED · Two algebraic converses outside the girth class.** The directed $q$-cycle has $H=F+qhI\succ0$ by the gap degree $q-3$, while $V(\mathbf1/q;1)=(q-3)/(q-2)<1$. For a separate example at $q=20$, take $S_{10}$ disjoint from a singleton. The sink proves the threshold inequality. The prices in units $1/3599$ are $19$ on the left, $179$ on the right, $3599$ on the singleton, reversed on the crown for $r$. The A2 value at $(\mathbf1_{10},3\mathbf1_{10},0)$ is $-2708000/3401$. This example has directed four-cycles.

**OPEN.** At positive excess on $q$-free inputs I have no proof that the threshold inequality implies weighted A2 or $\mathcal L$. Sufficiency of full curvature alone on the admissible tight balanced class is also unresolved. A short-cycle example cannot settle either question.

## 6. PROVED · The normalized commutator adds down the substitution tree

Assume $p=r>0$, $P=1$. Put
$$
 R=BX,\qquad R^*=B^TX,\qquad
 \mathcal C=(BXB^T-B^TXB)B^{-1},\qquad
 D_{ij}=\mathcal C_{ij}/p_j .
$$
Here $R^*$ is the adjoint in $\langle u,v\rangle_p=u^TXv$. Both operators fix constants. In particular
$$
 \mathcal C=[R,R^*]R^{-1}=RR^*R^{-1}-R^*,\qquad
 \mathcal C\mathbf1=0,\qquad \mathrm{tr}(\mathcal C)=0.          \tag{17}
$$
The weighted commutator is the relevant one even when the ordinary adjacency is non-normal.

**Theorem 3.** Suppose the exterior has prices $p_i$ and the tight balanced interior at $i$ has prices $p^i_a$, with no restriction on orders. Use primes for the product. Then
$$
 p'_{ia}=p_i p^i_a,\qquad
 \boxed{\quad D'_{ia,jb}=D_{ij}+[i=j]D^i_{ab}.\quad}            \tag{18}
$$
To prove this, let $U$ copy a block constant to every label, and $Q$ average block $i$ with $p^i$. Then $QU=I$, and the weighted space splits orthogonally into the image of $U$ and the within-block mean-zero spaces. The global price formula follows by applying $B'$ and $B'^T$. On the image, $R'$ and its adjoint act as $R,R^*$. On the mean-zero space in block $i$ they act as $p_i R_i,p_i R_i^*$, since all cross terms vanish. Formula (17) therefore gives
$$
 \mathcal C'=U\mathcal C Q+\bigoplus_i p_i\mathcal C^i .
$$
The second operator already kills block constants. Dividing the $(ia,jb)$ entry by $p_jp^j_b$ proves (18).

**BARRIER / KILLED · Heterogeneity does not imply a nonzero commutator.** Every circulant tight interval is normal with uniform price. Equation (18) gives $D'=0$ on **every finite heterogeneous tight interval tree**. In particular the reverse-arc maximum for either $C_4$ or $C_7^{1,2}$ with one $C_{3r+1}^{1,\ldots,r}$ insertion is identically zero for each $r\ge1$, with limit zero. The answer is also zero on $C_4[C_7^{1,2},C_4,1,1]$, the homogeneous products, and all depths of the corresponding $q=4$ trees. The lab computes the full rational matrices, including widths $1,2,3,5,9$ and nonuniform products to depth four.

### PROVED · A diagonal dichotomy and reduction to regular exteriors

If $M(G)=\max_{j\to i}D_{ij}$, omitting maxima over empty sets, then
$$
 M(G[H_i])=\max\{M(G),\ \max_i(D_{ii}+M(H_i))\}.                 \tag{19}
$$
If any diagonal entry of $\mathcal C$ is nonzero, trace zero gives a label $a$ with $D_{aa}>0$. Nest this graph $k$ times at $a$, terminating with a directed $(q+1)$-cycle. Its innermost arcs realize $kD_{aa}$. Hence **one nonzero diagonal on an admissible example implies unbounded reverse ratios**. If all diagonals vanish on a class of factors, substitution takes only the maximum of their reverse ratios. A nonzero off-diagonal entry by itself does not prove amplification.

It suffices to resolve these questions on regular tight graphs. Indeed take $t$ clearing the denominators of $p$ and chosen so that $t\equiv1\pmod q$. Such a choice exists since $\det B\equiv1\pmod q$. Then $w_i=tp_i\equiv1\pmod q$ by $Bw=t\mathbf1$. Insert the tight interval of order $w_i$ and degree $(w_i-1)/q$ at $i$, with order one allowed. Both degrees in the product are $(t-1)/q$ by the two equalizer equations. Its normalized entries reproduce **every** old entry across distinct blocks and reproduce each diagonal on the new diagonal, by (18). This reduction preserves $q$-freeness and requires no regularity of the original exterior.

By [Turn 12, (17)](dag_turn12_trackA.md), any realized $D_{ij}>q^2/(q+2)$ on $j\to i$ yields a negative persistent bracket for a sufficiently large single interval insertion. Indeed the normalized bracket divided by $P'-1$ tends to $q^2/(q+2)-D_{ij}$. By [Turn 10, (20)](dag_turn10_trackA.md), further finite wraps then violate the third-step inequality. Unbounded ratios would in addition exclude every finite linear compensation constant. These are **conditional** implications.

**PROVED · Regression outside the admissible class.** On the switched exterior of Turn 12, §6, change $0\to1,5\to6$ to $0\to6,5\to1$ in the width-three tight interval. At $q=3$ the maximum diagonal ratio is $891/224$ at 4, and nesting there changes the maximum reverse ratio from $1269/224$ to $135/14$. At $q=4$ the diagonal ratio is $4079616/855385$ at 12 and nesting changes $6623488/855385$ to $10703104/855385$. These exact nonzero tests check both summands of (18). Both exteriors have short cycles.

**OPEN.** I have no admissible example with nonzero diagonal or with a reverse ratio above the proposed constant. Neither a universal bound nor a counterexample follows from (18).

## 7. PROVED · Tight regular graphs at small degrees

**Theorem 4.** Suppose $d\ge1$, $n=qd+1$, and both degrees are $d$ at every label of a $q$-free graph. At $q=3$, $d\le7$, the possibilities up to isomorphism are the tight cyclic interval and, at $d=5$, also $C_4[C_4,C_4,C_4,C_4]$. At $q=4$, $d\le4$, only the interval occurs. In particular every maximum in (19) in these ranges is exactly zero. The arguments below are local. They do not assume that the whole graph is vertex-transitive.

### PROVED · The case of local sinks

At three suppose every $O_i$ has a sink $\sigma(i)$ in its induced graph. Then $O_{\sigma(i)}\subseteq F_i$ by triangle-freeness in the directed sense, and the two sets have the same size $d$. At four for $d\le4$ each $O_i$ and $I_i$ is acyclic. Choose a sink $\sigma(i)$ in the former and a source $\tau(i)$ in the latter. The sets of strict distance-two successors and predecessors are disjoint by 4-freeness. They lie in the $2d$ gaps and contain $O_{\sigma(i)}$ and $I_{\tau(i)}$, respectively. Hence these are equalities and a partition.

In both cases $\sigma$ is a permutation. If $i\ne j$ have the same chosen sink $u$, the relation $i\to j$ would force $O_j\subseteq O_i\cup O_u$, and $O_j$ avoids $O_u$. Equal sizes would give $O_j=O_i$, impossible. The other orientation is identical. At three a gap pair is impossible because $F_i=F_j$. At four neither $i$ nor $j$ belongs to $O_u$, so each would have the other as a strict distance-two predecessor. This would close a forbidden walk. The argument works for any choices, so the sink is unique, since altering just one image of a permutation destroys bijectivity.

At four put $u=\sigma(i)$ and $v=\sigma(u)$. We claim $O_v$ misses $O_i$. If $v\to j\in O_i$, the acyclic graph on $O_i$ has a path from $j$ to its unique sink $u$. Its length must be at least three to avoid a short cycle through $u,v,j$. Hence $d=4$, and this path uses all of $O_i$ with no extra chord, since a forward chord shortens it and a backward one gives a cycle. Then $j$ has one internal exit and its three other exits are all of $O_u\setminus\{v\}$. None of these can enter $v$, by the triangle through $v,j$. This contradicts the unique sink $v$ of the acyclic four-vertex graph on $O_u$. Thus $O_v$ avoids $O_i$. It avoids $O_u$ by the sink choice and avoids $i,I_i$ by girth, so it equals the strict distance-two predecessor set of $i$.

Write $P_\sigma$ for the row permutation matrix and $L,R_0$ for left and right multiplication by $P_\sigma$ on matrices. In both cases
$$
 A^T=P_\sigma^{q-2} A P_\sigma,\qquad
 N A=J-I,\qquad N=\sum_{k=0}^{q-2}L^k+L^{q-2}R_0 .
$$
Indeed $(P_\sigma A)^T$ is $P_\sigma^{q-2}A$ by the preceding descriptions. This is the permutation argument of [atg3, “Partial shared labels on out-neighborhoods”](../../docs/atg3.md) extended to four. The commuting unitary maps $L,R_0$ have a simultaneous orthonormal eigenbasis over $\mathbb C$. On a mode in $\ker N$ with eigenvalues $a,b$ one has $\sum_{k=0}^{q-2}a^k+a^{q-2}b=0$. Subtract its conjugate multiplied by $a^{q-2}b$. The result is
$$
 (a-b)\sum_{k=0}^{q-3}a^k=0 .
$$
At three $a=b$. At four the exceptional $a=-1$ also gives $b=-1$ by the original equation. Thus $L=R_0$ on the kernel. Since $(L-R_0)A$ belongs to that kernel and is orthogonal to $\ker(L-R_0)$ by simultaneous diagonalization, it vanishes.

It follows that the $q$ successive outgoing rows along $\sigma$ partition the labels other than the starting label. Subtracting the shifted partition gives the indicator recurrence
$$
 O_{\sigma^q(i)}=O_i+e_i-e_{\sigma(i)}.                          \tag{20}
$$
An orbit of length $m$ has $\gcd(m,q)=1$. Otherwise summing (20) on one orbit of $\sigma^q$ gives two equal indicators of disjoint nonempty sets. Hence any outside label has constant membership on that entire $\sigma$-orbit, impossible in the partition into $q$ rows. There is just one orbit. Label it by $\sigma(i)=i+d$ modulo $qd+1$. The interval rows have the same recurrence. The difference is constant across rows by coprimality, and zero on the diagonal, proving equality.

### PROVED · The remaining sinkless neighborhoods at three

Now $q=3$. Fix a root $r$ with sinkless $O=O_r$, and write $I=I_r$, $G=F_r$. All three sets have size $d$. For $o\in O$ let $b,a$ be its internal out- and indegrees. It sends to $d-b$ vertices of $G$, so receives from at most $b$ of them. If $i\in I$ sends to $o$, the same $d-b$ gap vertices cannot send to $i$ by the forbidden triangle. Since no arc goes from $O$ to $I$, $i$ must receive at least $d-b$ edges inside $I$.

For $b=1$ there is at most one such $i$. For $b=2$ there are at most two, since any three with internal indegree at least $d-2$ would each receive an edge from the other two, forcing a directed triangle. Counting predecessors of $o$, including $r$, now gives
$$
 b=1\ \Longrightarrow\ a\ge d-3,\qquad
 b=2\ \Longrightarrow\ a\ge d-5.                               \tag{21}
$$
A shortest cycle of the sinkless neighborhood is chordless of some length $4\le m\le d$. Freeze it on $0,\ldots,m-1$ in order. The lab appends each other vertex by choosing its outgoing subset of old vertices, then any incoming subset disjoint from those targets and their successors. This is exactly the no-digon and no-new-triangle test. It checks sinklessness and (21) at the end. No further shortest-cycle pruning is required, so the enumeration covers every case. The counts are labeled extensions with this frozen cycle, not isomorphism counts.

| $d$ | $m=4$, all extra vertices send to the entire cycle | $m=4$, all internal margins two | $m\ge5$ |
|---:|---:|---:|---:|
| 4 | 1 | 0 | 0 |
| 5 | 1 | 0 | 0 |
| 6 | 3 | 0 | 0 |
| 7 | 25 | 24 | 0 |

For $d=7$ with all margins two, each $o$ would require at least two predecessors from $I$ with internal indegree at least five. There can be only two such vertices in all of $I$. Each would have to send to all of $O$ and to $r$, impossible.

In the other cases let $T$ be the frozen four-cycle. Each $t\in T$ has internal degrees $b=1,a=d-3$ in $O$. It must receive precisely one edge each from $I$ and $G$. The predecessor from $I$ is common since its internal indegree is $d-1$. If the predecessors $f_t,f_{t'}$ from $G$ differed for $t\to t'$ on the cycle, $t'$ would send to $f_t$, giving a triangle. Hence the $G$ predecessor is common too. All other external incidences are uniform, so $T$ is a four-cycle module.

Every such module has $d-1$ common external successors $H$, $d-1$ common external predecessors and $d-1$ common external gaps. Each member of $H$ must have a successor in $H$. It cannot enter the module or its external predecessors, and the gaps alone are too few. For $t\in T$, $O_t$ consists of its cycle successor and $H$. It is therefore sinkless, and the preceding argument supplies a new four-cycle module contained in $H$, since the cycle successor sends to all of $H$.

Distinct four-cycle modules are disjoint. A proper nonempty intersection is a module of each, hence a singleton by primeness of a directed four-cycle. At a singleton $u$, each $a$ of one remainder and $b$ of the other must satisfy $\mathrm{rel}(a,u)=\mathrm{rel}(a,b)=\mathrm{rel}(u,b)$, impossible as $a$ varies. Iteration therefore yields a cycle of at least four disjoint modules, since a short quotient cycle lifts. This excludes $d=4$. At $d=5$ they exhaust the graph, with one external module in each direction, giving the four-cycle product. At $d=6$ the three remaining labels each need two exits to the other two by reduction modulo four, impossible. At $d=7$ five modules would leave two labels, both needed as external successors and predecessors by each module of external degree six. Four modules leave six labels, each requiring three exits and three entrances among the other five, also impossible. This proves Theorem 4.

**OPEN.** The local enumeration does not classify regular tight graphs beyond the stated degrees.

## 8. PROVED · Reproduction and finite search scope

Run [the lab](dag_turn14_trackA_lab.py) in this directory.

~~~sh
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn14_trackA_lab.py
~~~

The final run exited 0. The lab writes no data files. It imports only the permitted local graph constructors, plus the standard library, NumPy, SciPy and SymPy. Exact matrix solves, integer polynomial tests, branching certificates and finite pattern enumeration are separate from the following search.

**PROVED · Finite evaluations.** There were 5,993 tested rational graph/weight pairs, including 1,290 joint proposals on saturated primes, with zero strict violations. Repeated proposals and isomorphic copies are counted. A zero residual includes exact threshold ties.

| $q$ | Named | Chain starts | Joint proposals scored | Saturated prime proposals | At least one zero residual, all probes | Value exactly one |
|---|---:|---:|---:|---:|---:|---:|
| 3 | 160 | 20 | 1,982 | 761 | 2,099 | 38 |
| 4 | 35 | 20 | 1,482 | 246 | 1,507 | 0 |
| 5 | 30 | 20 | 1,185 | 159 | 1,212 | 11 |
| 6 | 20 | 20 | 1,019 | 124 | 1,042 | 6 |

The named runs use five initial weights per input, including a sparse start and an equalizer or degree-based start. The two-price inputs use $(t,M,k)=(2,2,1)$ at orders $144,240,360,504$. The extra saturated prime bipartite orientations on $12,16,20,24,28$ labels have $43,118,325,655,1128$ directed four-cycles by $\mathrm{tr}(A^4)/4$. The maximum tested prime order among joint proposals is 28 at every cutoff.

For each cutoff the annealing search attempts 160 moves from each of 20 starts. These include maximal-width intervals, directed cycles with a dense transitive block and returns of length $q+1$, random completions, and crowns at three. A mutation selects a missing ordered pair, with some pools biased toward arcs reducing the current residual and gap cost. It deletes the first legs of all short returns or performs the reversed operation, optionally thins other arcs, then saturates using capped shortest distances. Every tenth step proposes a fresh saturated cycle completion. Boolean reachability checks saturation and filters out non-strong proposals. Primeness uses the least module containing each pair, adding every vertex distinguishing two current members.

The search mutates the weights jointly, repeatedly proposing sparse supports. Projected gradient steps use the full-square upper bound on residual increments. A Newton proposal solves the quadratic system on the current positive coordinates and active rows for orders at most 80. Projection and objective comparison decide whether to use that proposal. The annealing comparison uses the resulting rational score. With $T=\lfloor10^8/n\rfloor$, $w$ the rounded clipped weights in units $1/T$, the sign check is the integer comparison
$$
 h\|(T\mathbf1-qAw)_+\|^2+q w^TFw\ \ge\ hT^2 .
$$
The size cap and $w_i\le T$ keep each integer dot product below $10^{16}$. The lab separately solves (1) exactly on cycles and crowns and checks (2) for each singleton, (5), and the two-step split. Directed $q$-cycles are deliberately excluded controls for which the strict failure test fires.

**OPEN · Scope.** The rational replay certifies the sampled points only. The all-weight claims rely on the proofs and complete certificates above. Neither the random search nor the small regular classification excludes a larger prime satisfying (1)–(7) with $Y<1$. An argument controlling the shortcut term in (7) and the corresponding longer intersections in (9), or a general construction of certificates retaining both complementarity equations, is still needed for this approach to prove CH.

