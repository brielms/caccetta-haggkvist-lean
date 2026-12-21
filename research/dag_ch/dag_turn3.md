# Turn 3 · A single exceptional arc at the exact threshold

**OPEN.** CH(3) remains unresolved here. I obtain a joint reduction to at most **one** reduced arc at the minimum order, a quantitative hereditary inequality using successive score tests, and a proof that all three requested tests survive the 3,578-layer example. No test on a family is used as an induction hypothesis.

Throughout $q\ge3$, $h=q-2$, $A$ is outgoing zero-one adjacency on a finite nonempty oriented graph, $B=I+qA$, $J=\mathbf1\mathbf1^T$, $K=B-J$. Write $O_i,I_i,F_i$ for successors, predecessors and distinct nonneighbors. Let $F$ be the gap matrix. Write $v(S)=\sum_{i\in S}v_i$. A $q$-free graph has no directed cycle of length at most $q$. A strict witness means $w\ge0$, $Kw>0$. A tight pair means $Bp=B^Tr=\mathbf1$ with positive $p,r$ of sum one. It is balanced when $p=r$.

## 1. PROVED · The three tests on the wrapped crown

I use the direct auxiliary seeds from the [seven-cycle construction](../../docs/atg3.md), with a precise choice of the permitted rounding below. At **every depth** of this construction all three signs are strict in the passing direction. The proof covers **every permitted rounding** with $0.002\le u\le0.004$ at each step. It uses rational interval certificates through depth eight and a uniform analytic estimate thereafter. At depth 3,578 the selected old root has both $z<1$ and $E<0$.

### Unnormalized equations

Here $q=3$. Use masses $w$ with $Bw=t\mathbf1$, $w(V)=t+d$, prices $Z=(I+3F)w$, $D=Z-t\mathbf1$, and $M=B\operatorname{diag}w$. The normalized right equalizer is $p=w/t$ and $z=Z/t$. Put
$$
 \mathcal F=MD=t^2 E,\qquad
 b^*=t^2\big(M(1/Z)-\mathbf1\big)=-\mathcal F+M(D^2/Z).
 \tag{35}
$$
The last identity follows by expansion at $t$ and $M\mathbf1=t\mathbf1$. Define $T_{ij}=3A_{ij}w_j/(Z_i-w_i)$, $L=\{D\le0\},\ U=\{D>0\}$, $N=\operatorname{diag}Z-M$. The three tests in the lab are
$$
 b^*+Tb^*\le0,\qquad
 b^*_L+M_{LU}N_{UU}^{-1} b^*_U\le0,\qquad
 \sum_i w_i/Z_i\le1.                                           \tag{36}
$$
Here $T$ is the gap-normalized operator and $M$ is the closed transition matrix before normalization. For the first equivalence use $\operatorname{diag}(Z-w)(I-T)(1/Z)=-b^*/t^2$, then factor $I-T^2$. For the second, $N(1/Z)=-b^*/t^2$. Adding $N_{UU}^{-1}b^*_U/t^2$ on $U$ makes the extension harmonic, so the remaining residual is the negative of the middle expression divided by $t^2$. This is the first-return test $M_{\rm return}(1/z_L)\le\mathbf1$ of Turn 1. The inverse is nonnegative by the geometric series since $M_{UU}$ has row sums at most $t<Z_i$ on $U$. The last test is A3.

### The example and the rounding convention

Start with outgoing masks $(48,5,128,70,544,524,19,337,75,270)$ and replace label 1 by five left and five right labels, $L_i\to R_i$ and $R_i\to L_j$ for $j\ne i$. Bit zero is label zero. With $t=1$ the exact solve gives
$$
 d=838644/5992373,\quad Z_6=58965727/29961865,\qquad
 \mathcal F_6=-38292804145698/897713354278225 .
$$
The lab verifies positivity of both equalizers, orientation, 3-freeness and saturation by testing every ordered gap.

Use the quotient with steps 1 and 2 modulo 7 and put the old system in block 2. Take
$$
 v=(1,-27,729,-720,477,-237,78)/2107,\quad
 a=1-v_0+v_5,\quad b=1-v_0+v_2 .
$$
Choose the **largest** $W\equiv1\bmod3$ with $W+b\le500(t+ad)$. In block 0 take $W+1=3s+2$ vertices with steps $1,\ldots,s-1,s+1$. Every other block is a singleton. Define
$$
 u=(t+ad)/(W+b),\quad c=t+(1-v_0)d-v_2u,\quad
 x_j=c+v_{j-2}d+v_j u,\qquad
 t'=7c,\quad d'=(d+u)/7 .                                     \tag{37}
$$
Indices are modulo seven. The block masses are $x$, and the internal heights $y$ equal $x$ except $y_2=t=x_2-d$, $y_0=W u=x_0-u$. The auxiliary atom mass is $u$. Indeed $(I+3A_7)v=e_0$ by multiplication, so $y_j+3x_{j+1}+3x_{j+2}=7c$ and summing gives the stated excess.

The auxiliary seed is oriented and 3-free. A three-step sum could wrap only by totaling $3s+2$, requiring the unavailable deficit one from three maximum steps. Its two-step sums contain $[2,2s]$ and $2s+2$, which include the reverses of every ordered gap (the gap offsets are $s,[s+2,2s],2s+2$). Here $s\ge3$. The quotient also has both two-step directions on every gap. Projection proves 3-freeness under substitution, and these paths prove saturation.

We have $d<0.14$ initially and $1/3500\le d\le0.14$ persists by (37). The floor rule gives
$$
 1/500\le u<1/500+0.000013/t
$$
since $0\le500(t+ad)-W-b<3$. Direct substitution in (37) now gives $6t<t'<8t$, $x_j,y_j\ge0.9t$ (including $y_0$). The bounds on $d,t',x,y$ also hold with arbitrary admissible $u$ in $[0.002,0.004]$.

For the left solution the transposed quotient matrix is reduced on its diagonal by $d/x_2$ and $u/x_0$. Its unperturbed inverse has entries bounded by $7/20$ in absolute value by the cyclic shifts of $v$. The inverse times this diagonal change has maximum absolute row sum below $1/2$ by the bounds above. The geometric series changes the unperturbed constant solution by less than its value in maximum norm. The positive left block masses lift by distributing within each block proportionally to its positive left equalizer. This works because the internal left and right equalizers have equal total.

### Why the tail has a certificate

For a vertex of block $j$ its new deviation equals the inner deviation plus $y_j-y_{j+2}$, because the two exterior gap blocks are $j+3,j+4$ and the equation of row $j+2$ is $y_{j+2}+3x_{j+3}+3x_{j+4}=t'$. The auxiliary deviations inside block 0 are all $3u$. At an old vertex,
$$
 D'=D-(x_4-t),\qquad
 \mathcal F'=\mathcal F+
 \tfrac12[(x_4-t)^2+(x_3-t)^2+(x_4-x_3)^2].                    \tag{38}
$$
For the second equality the increment before simplifying is $t(t-x_4)+3x_3(x_3-x_5)+3x_4(x_4-x_6)$. Eliminate $x_5,x_6$ by subtracting the consecutive height equations at 2, 3 and 4. In particular $\mathcal F$ never decreases on old vertices.

We need a lower bound on new vertices, including block 4. Put $\epsilon_j=x_j-y_j$, and for a row in block $j$ let $V=(y_j,x_{j+1},x_{j+2})$, $W_*=(0,\epsilon_{j+1},\epsilon_{j+2})$, $W'=(0,\epsilon_{j+3},\epsilon_{j+4})$. Set $K_*(a,b,c)=(c,(a+2b)/3,(b+2c)/3)$ with invariant weights $\pi=(1,3,3)$. The new $\mathcal F$ is the inner $\mathcal F$ plus
$$
 \tfrac12\sum_{r,s}\pi_r(K_*)_{rs}(V_r-V_s)^2+
 \langle V,(I+K_*)W_*+W'\rangle_\pi.                            \tag{39}
$$
To verify, the mean inner deviation in a block is $3\epsilon_j$, from $w^TD=3(t+d)d$ applied inside that block. Put $Y=(y_j,y_{j+1},y_{j+2})$. The three entries $(y_{j+2},y_{j+3},y_{j+4})$ equal $K_*Y+W_*-W'$ by successive row subtraction. Therefore the increment is the inner product of $V$ with $Y-(K_*Y+W_*-W')+3W_*$, giving (39) by invariance. The inner product uses weights $\pi$.

For blocks $1,3,4,5,6$ one of $\epsilon_{j+1},\dots,\epsilon_{j+4}$ is $d$ or $u$. In block 0 the inner $\mathcal F$ equals $3u y_0$. Consequently **every new vertex** has
$$
 \mathcal F'\ge2.7t\min(d,u)\ge 2.7t/3500 .
$$
Block 4 has $D'=x_4-x_6=(36d+57u)/301>0$.

At depth $m\ge9$ write $t$ for the previous height. The seed has $|D|<1$, $\mathcal F>-1$. The old shift has magnitude at most $1/4$, and the new deviations have magnitude below one, by (37) and the $d,u$ bounds. Hence $|D'|\le H_m=1+m/4$. Put $C_m=1+2H_m^2$. Since $Z'\ge t'/2$, (35) gives $b^*\le C_m$ everywhere and $b^*\le C_m-2.7t/3500<-12C_m$ on every new vertex. The last comparison holds at $m=9$ with $t\ge6^8$ and persists since $t$ grows by a factor above six. All atoms have mass at most $2t$, since the old ones are at most $t+d$ and the new ones at most $\max_j x_j\le2t$. Thus $T$ has row sums below two. Each old vertex sends coefficient $3x_4/(Z'_i-w_i)>1/4$ to singleton 4. These bounds prove the first test of (36), using that one negative term at every old vertex.

For the second test take a vector $v$ vanishing except $v_4=-4C_m$ at singleton 4. Then $(N/t')v\ge b^*$ on all rows, strictly. At 4 use $Z'_4/t'<2$, on old rows use $3x_4/t'>1/4$, and all remaining new rows have negative $b^*$. Since $v_L=0$ and $N_{UU}^{-1}\ge0$, eliminating $U$ proves the middle sign of (36).

Finally $w^TD'=3(t'+d')d'$ follows from the equalizer and its transpose pairing, with $w$ the new masses. Expansion at $t'$ gives
$$
 (t')^2(1-\textstyle\sum w_i/Z'_i)
        =(2t'+3d')d'-\sum_i w_i(D'_i)^2/Z'_i>0 .
$$
The subtracted sum is at most $3H_m^2$ and $2t'd'\ge2\cdot6^m/3500>3H_m^2$ for $m\ge9$. This proves A3 independently of A2.

### Finite checks and the actual failing root

The lab represents each auxiliary seed by a constant coordinate. An old block keeps all its coordinates. A row of the compressed $M$ sends $3x_j$ to a fully reached block $j$ and has internal coefficient $Wu$ in the auxiliary class. In $T$ subtract just the individual atom $u$ there before dividing by $Z-u$. The Green solve is exact on this subspace because the data are constant within each class and the high solve is unique. The checks use integer linear solves and fractions. The table gives floors of $1000$ times the three positive margins in order, using $b^*$ in the first two and $t^2$ times the A3 margin in the third.

| Depth | Two steps | First return | A3 |
|---:|---:|---:|---:|
|0|53|327|128|
|1|33|1426|296|
|2|34|954|352|
|3|280|8235|579|
|4|2042|8904|2146|
|5|14381|53826|13115|
|6|100755|371023|89892|
|7|705374|2591311|627331|
|8|4937706|18156131|4389404|

**Uniform prefix verification.** I also checked the entire range of auxiliary choices, allowing the $u$ at each step to range independently over $[1/500,1/250]$. This relaxation includes all possible integer choices of $W$ in that range. The routine `uniform_prefix` uses closed intervals with rational endpoints. Addition uses endpoint sums, multiplication takes the extrema of the four endpoint products, and the minimum square is zero on intervals containing zero. Here are details for reproducing the certificate.

* Propagate (37) and the compressed matrix using these operations, calculating $x_i-t$ before adding $t$. For the new deviations write $j=i+2\bmod7$. On a new class the exact formula is
  $$
  (v_{i-2}-v_{j-2}+2[i=2]+[j=2])d+
  (v_i-v_j+2[i=0]+[j=0])u.
  $$
  Propagate lower bounds for $\mathcal F$ by the squares and nonnegative terms in (39).
* Use overlines and underlines for bounds. Compute
  $$
  B_i^+=\sum_j \overline{M}_{ij}\,\overline{D_j^2}/\underline Z_j-\underline{\mathcal F}_i .
  $$
  This bounds $b_i^*$ above. Bound $b_i^*+(Tb^*)_i$ by $B_i^++\sum_j T_{ij}^{\rm end} B_j^+$ using the lower endpoint of the coefficient for a negative upper bound and the upper endpoint otherwise. For A3 use the lower endpoint of $(2t+3d)d$ minus $\sum_j\overline w_j\overline{D_j^2}/\underline Z_j$. All division denominators used for these inequalities are positive.
* For the first return, start $Y=0$ and set $s_i=B_i^++\sum_{j\ne i}\underline{M}_{ij}Y_j$. If all $s_i<0$, stop. Otherwise update $Y_i=\min(0,s_i/(\overline Z_i-\underline M_{ii}))$ where $\underline D_i>0$, and set all other entries to zero. The iteration is order preserving and decreases from zero. At a successful stop we have $NY\ge b^*$. On a negative coordinate multiply the preceding update by the upper diagonal bound, then use monotonicity of $s$. At zero coordinates the claim follows directly from $s_i<0$. Since $Y_L=0$, the true first-return residual is bounded above on $L$ by $s_L$. No uncertain sign of a price is used to put a label in $U$.

Over depths one through eight, floors of the smallest certified margins multiplied by $10^4$ are respectively $327,326,2959$. No subdivision of the box is required. The concrete prefix and the interval calculation are independent checks of the signs.

For the rounding in (37), summing $x_4-t=(405d-36u)/301$ over $N$ layers gives
$$
 D_{6,N}=D_{6,0}-
 \big[(945/2)(d_0-d_N)+(63/2)\sum_{j<N}u_j\big]/301.
$$
At $N=3578$, $d_N<1/3000+10^{-6}$ by (37) and $u_j<1/500+10^{-8}$ for $j\ge5$. Thus $D_{6,N}<-24/10^6$. Also $x_3-t=(297d-207u)/301$. The quadratic increment in (38) is at most $1.46d^2+0.406u^2$ by expansion, with negative cross term. Use $d_j\le d_0/7^j+0.0021/6$ and $u_j<0.0021$ and sum the geometric series. The lab checks $\mathcal F_{6,N}<-6/1000$ exactly. This establishes the low-label failure and, by (35), $b_6>0$ at the same depth that all three tests pass.

## 2. PROVED · One exceptional arc suffices for joint induction

The joint assertion at each order is weighted CH together with balanced rigidity of tight pairs. A strict witness in any order is equivalent, as an existence statement, to failure of ordinary CH. For the less immediate direction, restrict a strict witness to its positive support and approximate a large multiple by integers $w_i\equiv1\bmod q$ with bounded rounding errors. Strictness persists. Replace $i$ by the cyclic interval on $w_i$ vertices with steps $1,\ldots,(w_i-1)/q$, using complete directed pairs on the old arcs. No internal walk of length at most $q$ can wind once. A cycle visiting distinct types projects to a closed walk after discarding internal steps, so $q$-freeness persists. The closed degree $1+q d^+$ at each copy is $w_i+qw(O_i)>w(V)$.

**Theorem F.** If the joint assertion fails, at the least failing order there exists a $q$-free support with one of the following two matrices,
$$
 C=B,\qquad \text{or}\qquad C=B-t e_k e_l^T,\quad k\to l,\quad 0<t<q.
 \tag{40}
$$
In both cases $C$ is invertible and $Cx=C^Ty=\mathbf1$ for distinct strictly positive probability vectors $x,y$. Every smaller graph satisfies both assertions. In the fractional case the original support is strict, $H=K^{-1}\ge0$, and
$$
 x=t x_l H e_k,\qquad y=t y_k H^T e_l,\qquad t=1/H_{lk}.
 \tag{41}
$$
Thus each orientation needs just **one** original inverse column. The integral case is a possible failure of rigidity alone. It cannot be silently discarded in a simultaneous induction.

**Step 1. Minimality and the inverse.** Among the two kinds of failure at that order minimize the number of arcs. The integral case is immediate if the chosen graph has a tight unbalanced pair. In the strict case every strict witness is positive by deletion. If $Kv\ge0$ with a negative coordinate of $v$, add a positive multiple of $v$ to a strict witness up to its first zero. This contradicts the previous fact. Apply this argument to both signs of any kernel vector, then to inverse columns. It proves $H$ exists and is nonnegative. Every off-diagonal entry is positive because
$$
 \operatorname{adj}K\equiv(1-n)I+J\pmod q .                     \tag{42}
$$
Indeed $K\equiv I-J$ and the displayed adjugate follows by multiplication, since $n>1$. Every arc $a\to b$ has $qH_{ba}\ge1$, since otherwise deleting it leaves the nonnegative inverse
$$
 H+\frac{q H e_a e_b^T H}{1-qH_{ba}}.
$$
Multiplication verifies the formula, and applying this inverse to $\mathbf1$ gives a strict witness with fewer arcs. A proper terminal component would itself be strict by restriction, so the support is strong.

**Step 2. One zero may remain, two cannot.** Suppose $H_{ii}=0$. Column $i$ and row $i$, separately normalized to sum one, are positive on $T_i=V\setminus\{i\}$ and vanish at $i$. The equations $KH e_i=e_i$, $K^TH^Te_i=e_i$ show that their restrictions are a tight pair on $T_i$. At the omitted label they satisfy $q x^{(i)}(O_i)>1$ and $q y^{(i)}(I_i)>1$. By smaller-order balanced rigidity they agree on $T_i$. Thus
$$
 (A_{T_i}-A_{T_i}^T)x^{(i)}=0.
$$
Since $B_{T_i}\equiv I\bmod q$, its determinant is a unit modulo $q$ and $x^{(i)}\equiv\mathbf1\bmod q$ in rationals with denominators coprime to $q$. Every vertex of $T_i$ therefore has equal in- and outdegrees **modulo** $q$ there.

For two zeros $i,j$ compare these degree congruences at any $a\ne i,j$. They give
$$
 A_{ai}-A_{ia}\equiv A_{aj}-A_{ja}\pmod q .
$$
The three possible values $-1,0,1$ have distinct residues. Hence every outside vertex has exactly the same relation to $i$ as to $j$. Merge the two, summing their strict weights. All outside scores are unchanged. The merged score is at least that of a sink of the induced pair, since the external exits agree and the diagonal mass increases. Every short cycle lifts using one fixed representative. This contradicts minimum order. The conclusion is **at most one zero**, with no full classification of smaller tight graphs assumed.

**Step 3. Selecting a genuine skew edge.** If there is no zero, some vertex has two outgoing arcs. Otherwise the graph is a directed cycle, and summing strict scores would give $q+1>n$ despite $q$-freeness. For this tail $k$, choose a head $l$ with $He_k$ and $H^Te_l$ not proportional. At most one head is excluded by independence of the rows of $H$.

If there is a zero, (42) gives $n\equiv2\bmod q$. There is an edge avoiding that vertex, since a cycle has length at least $q+1$. For **any** such edge $k\to l$, take a third index $a\ne k,l$. If $He_k$ and $H^Te_l$ were proportional, the two-coordinate minor on $k,a$ would vanish. Replacing $H$ by its determinant multiple, the minor reduces modulo $q$ to
$$
 \det\begin{pmatrix}2-n&1\\1&1\end{pmatrix}=1-n\equiv-1.
$$
This is impossible. In both cases the selected column and row are strictly positive, including their diagonal coordinates.

**Step 4. The single loss.** Put $t=1/H_{lk}\le q$. The right nullspace of $K-t e_k e_l^T$ is the line $v=t v_l H e_k$, and the left nullspace is the line through $e_l^T H$. Normalize them to get $x,y$ of (41). They are distinct. Since their sums are one, $Cx=C^Ty=\mathbf1$. If $Cv=0$, pairing with $y$ gives $\mathbf1^Tv=0$, so $v$ belongs to the right null line and must vanish. If $t=q$, deleting the arc would give a tight unbalanced pair with fewer arcs at the same order. This proves (40).

Conversely the fractional configuration implies a strict witness on its original support. If none existed, separating the convex hull of the columns of $K$ from the open positive orthant would give a probability $b$ with $b^TK\le0$. Pair with $x$ to get $b_k=0$ and $b^TK=0$, since $Kx=t x_l e_k$ and $x>0$. Then $C^Tb=\mathbf1$, contradicting uniqueness of $y>0$. The integral configuration contradicts balanced rigidity by definition. This proves equivalence with failure of the **joint** assertion.

There is also a useful distinction about the word “tight”. If $Bp=\mathbf1$ with $p>0$ a probability and no strict witness exists on this graph, separation as above gives $b^TK\le0$. Pairing with $p$ forces equality, hence $b=B^{-T}\mathbf1$. Each entry is $1\bmod q$ in the same rational ring, so $b$ is strictly positive. Thus the pair version suffices for induction starting with only a right equalizer. The arc-minimal support in the fractional branch need not be saturated.

### The arithmetic cost on a single column

For $2\le|T|<n$ let $C_0$ be any set of original common successors and set $\lambda=\mathbf1-\mathbf1_T-q\mathbf1_{C_0}$. In the fractional case,
$$
 1-x(T)-q x(C_0)=t x_l\,\lambda^T H e_k
 \ \ge\ \frac{t x_l}{|\det K|}
 \left[\operatorname{sgn}(\det K)
 \begin{cases}n-|T|& k\in T,\\ 1-|T|& k\notin T\end{cases}\right]_q. \tag{43}
$$
Brackets denote the least nonnegative residue. For $v=H d$, $d>0$, merge $T$ to one vertex of weight $v(T)$. Keep every exterior incoming arc that hits $T$ and use $C_0$ as exits. A short cycle lifts at the old member hit by the entering arc. Outside scores cannot decrease and remain strict, so the merged score is at most $v(V)$ by minimum order. This proves $\lambda^TH\ge0$ by passage to coordinate vectors. Now use (42) and (41). The reverse argument uses $l$ and $t y_k$, since $H^T\mathbf1$ is strict in the reverse graph. These are constraints on the original zero-one support.

## 3. PROVED · An exact descent by one vertex

This gives an inductive inequality for arbitrary trial masses on proper graphs. It uses no unproved A2, A3 or Green hypothesis on their equalizers. For a set $S$ put $w_S=w\mathbf1_S$ coordinatewise, extended by zero on its complement.

**Theorem G.** Suppose weighted CH holds on all $q$-free graphs through order $m$. On any such graph of order $m$, take any $w>0$ and define
$$
 W=w(V),\quad t=\min_i(Bw)_i,\quad c=(W-t)/(q-1),\quad
 \tau=W+c,\quad S_{-1}=V,\qquad
 S_j=\{i:(B w_{S_{j-1}})_i>\tau\}\quad(0\le j\le q-2).
 \tag{44}
$$
Here $c\ge0$ by hypothesis and the sets decrease by monotonicity. Weighted CH through order $m+1$ is equivalent to the following assertion for every such input,
$$
                         q\,w(S_{q-2})<W.                      \tag{45}
$$
When (45) holds by CH through order $m+1$ and $O=S_{q-2}\ne\varnothing$, a quantitative form is
$$
 W-qw(O)\ge\frac{(q-1)^2}{q}\,\beta,\qquad
 \beta=\min_{i\in S_0}\big[(B w_{S_{j(i)-1}})_i-\tau\big],
 \quad j(i)=\max\{j:i\in S_j\}.
 \tag{46}
$$

**Proof.** Write $I=V\setminus S_0$. Delete every arc from $S_j$ to $V\setminus S_{j-1}$ for $1\le j\le q-2$. The deletions at a given tail are nested, so the final old score at $i\in S_0$ is exactly $(B w_{S_{j(i)-1}})_i$. Add one vertex $*$ with incoming set $I$, outgoing set $O$, and mass $c+\beta/q$. The sets are disjoint. In at most $q-2$ old steps from $O$, every reachable label remains in $S_0$. Thus no new short cycle is possible. Every row of $I$ has excess at least
$$
 t-W+(q-1)(c+\beta/q)=(q-1)\beta/q.
$$
Every row of $S_0$ has excess at least $\tau+\beta-W-c-\beta/q=(q-1)\beta/q$. The star's excess is $qw(O)-W$. By CH through $m+1$, separation gives a probability pricing all columns of the new closed matrix at most one. Its weight $\alpha$ on the star is at most $1/q$ by any outgoing column of the star. The average excess is nonpositive, so $\alpha>0$ and
$$
 W-qw(O)\ge(1-\alpha)(q-1)\beta/(q\alpha)\ge(q-1)^2\beta/q.
$$
This proves (46) and strictness in (45). Empty $O$ is immediate.

Conversely suppose a strict graph first occurs at order $m+1$. Delete any vertex of mass $b$ from a positive strict witness. Write $w,W$ for the remaining weights and sum. The remaining scores have minimum $t>W-(q-1)b$, so $\tau<W+b$. Every nonpredecessor of the deleted vertex has score above $\tau$. More generally $S_j$ contains every vertex with no path of length at most $j$ to the predecessor set in the deletion (allow length zero). For the induction step, all successors of such a vertex lie in the previous set, and so does the vertex itself. Hence its restricted score still exceeds $\tau$. By girth the original successors of the deleted vertex lie in $S_{q-2}$. Their mass exceeds $W/q$ by the deleted row. This contradicts (45).

**At three**, the open inequality uses only two rounds,
$$
 J_0=\{i:(Bw)_i>(3W-\min Bw)/2\},\qquad
 3w\{i:(B w_{J_0})_i>(3W-\min Bw)/2\}<W.                     \tag{47}
$$
The deletion of old edges from the second set into $V\setminus J_0$ is essential. It makes a test by the restricted score possible even if these edges existed in the input.

### What is available one order below the boundary

At a least failure of order $n$, (46) is already available on every set of at most $n-2$ vertices. More generally take any nonnegative matrix $C$ with diagonal one and $0\le C-I\le qA$ there. Using $C$ in (44) gives the same bound (46) with its own $\beta$. Indeed make the old edge deletions on $A$ using the sets defined by $C$. All surviving old scores dominate those used in the proof. The star and the separation argument are unchanged.

On the boundary $Cx=\mathbf1$ let $R=C\operatorname{diag}x$. For any $0\le f\le1$ equal to one on at least two labels, take $S=\{f<1\}\ne\varnothing$, $w=x(1-f)$ on $S$, $\mu=x^Tf$ and $M_f=\max_{i\in S}(Rf)_i$. Then $W=1-\mu$, $t=1-M_f\le W$. Put $\theta=(q\mu-M_f)/(q-1)$ and $f_{-1}=f$. The rounds in (44) become
$$
 S_j=\{i\in S:(R f_{j-1})_i<\theta\},\qquad
 f_j=f+(1-f)\mathbf1_{V\setminus S_j}.
 \tag{48}
$$
This follows by writing $Cw_{S_j}=\mathbf1-R f_j$. The gap $\beta$ is the minimum of $\theta-(R f_{j(i)-1})_i$ on $S_0$. Equations (45) and (46) therefore constrain every clipped harmonic profile $f_i=\min(1,u_i/a)$, $a>0$, as soon as two labels are clipped and some mass survives. They apply equally to other profiles and impose no equalizer condition on the restricted weights.

**BARRIER.** At the very next order the same argument would be circular. In fact delete $k$ from a strict original right equalizer $p$ of sum $P<1$, writing $\eta=1-P$. The minimum in (44) is $1-qp_k$ whenever $k$ has predecessors, and $\tau=1-q\eta/(q-1)$ is independent of $k$. Every $p_i\ge\eta/(q-1)$ by the same deletion and smaller CH. Thus any loss of even one successor from a nonpredecessor makes its score at most $\tau$. The sets are exactly those with distance greater than $j$ to the predecessor set in the deletion. On a saturated support the final set is $O_k$, since a gap with no such return path would permit inserting $k\to v$. Here $q p(O_k)=W+\eta$. This explains the sharpness of the missing induction step.

## 4. PROVED · The exact separated-set obstruction with one surplus

There is a way to use both orientations to localize the open comparison. It places **one set exactly at $1/q$** and requires just one surplus coordinate, with no fractional arcs in the input graph.

**Theorem H.** The joint assertion of §2 through order $m+1$ is equivalent to the following implication on every $q$-free graph $G$ through order $m$. Let $I,O$ be disjoint, with no path of length at most $q-2$ from $O$ to $I$. Let $w>0$, $W=w(V(G))$, $b>0$, $\gamma\ge0$, and $j\in V(G)$. Then
$$
 \left.
 \begin{aligned}
 q w(O)&=W,\\
 B_G w&=(W+b)\mathbf1-q b\,\mathbf1_I+\gamma e_j
 \end{aligned}\quad\right\}
 \quad\Longrightarrow\quad
 \boxed{q w(I)\le W.}                                           \tag{49}
$$
Even allowing an arbitrary nonnegative surplus vector in place of $\gamma e_j$ gives an equivalent universal implication. A single coordinate suffices for the reverse reduction. At three the separation hypothesis says $O$ sends no arc to $I$. The other vertices separating these two sets would have mass strictly below $W/3$ in a violation.

**Proof from the joint assertion.** Add a vertex $k$ of mass $b$ with $I\to k\to O$. There is no short cycle, by the path condition. The old scores are at least $W+b$, and the new score is exactly $W+b$. Under weighted CH, a separating probability $r$ has $B^Tr\le\mathbf1$ on the enlarged graph. Pairing with the strictly positive mass vector forces equality on every column. Since $B\equiv I\bmod q$, $r$ has no zero coordinate. Consequently there is no surplus at any row. The mass vector normalized by $W+b$ is now tight and equals $r$ by balanced rigidity. Its equation at the new column gives $qw(I)=W$.

**Reverse reduction.** Choose the first joint failure. If it is a tight unbalanced pair $x,y$ on a zero-one graph, the nonzero vector $B^Tx-\mathbf1$ has $x$-mean zero. Pick a positive coordinate $k$, take $I=I_k$, $O=O_k$, $b=x_k$ and delete $k$. The remaining weights give (49) with $\gamma=0$ and $qw(I)>W$.

In the strict case use $H=K^{-1}\ge0$ at minimum order. Write
$$
                        M=K^T H,\qquad M^{-1}=K H^T .
$$
At least one of $M,M^{-1}$ has a **positive off-diagonal entry**. Indeed if $M$ has nonpositive off-diagonals, then $M^{-1}\ge0$. To see this, $M^T H\mathbf1=H^T\mathbf1>0$, so scaling the columns of $M^T$ by the positive entries of $H\mathbf1$ gives positive row sums and nonpositive off-diagonals. Such a matrix has positive diagonal and nonnegative inverse by factoring out the diagonal and summing the geometric series. If both matrices had nonpositive off-diagonals, $M^{-1}$ would be diagonal and the same argument gives positive diagonal entries. This would imply $K^T=M K$ with positive diagonal $M$, impossible since the two entries on an arc in opposite directions have opposite signs.

Reverse the graph if needed, which interchanges $M$ and its inverse and preserves minimum order. Choose $k\ne j$ with $M_{kj}>0$. Then $H_{jj}>0$. Otherwise the two normalized deletion vectors at $j$ agree by smaller-order rigidity as in §2. This makes $He_j$ proportional to $H^Te_j$, so $M e_j$ is supported only at $j$. We may therefore take $x=He_j>0$, with
$$
               Kx=e_j,\quad (Kx)_k=0,\quad (K^Tx)_k>0 .
$$
Delete $k$, set $w=x|_{V\setminus\{k\}}$ and $b=x_k$. The equalities give precisely (49) with $\gamma=1$ and the strict reverse violation. The disjointness and distance condition are consequences of girth. This completes the proof in both branches.

**Additional arithmetic at the separator.** The equation $qw(O)=W$ and the first score level also force the following explicit alternatives. Write $p=B_G^{-1}\mathbf1$, $R=B_G^{-1}$, with no sign requirement on these two quantities. Applying the inverse to (49) and summing at the two indicated sets gives
$$
 \begin{aligned}
 w&=(W+b)p-q b R\mathbf1_I+\gamma R e_j,\\
 (W+b)(p(V)-1)&=b(q r(I)-1)-\gamma r_j,\qquad r=B_G^{-T}\mathbf1,\\
 W&=q(W+b)p(O)-q^2 b\,\mathbf1_O^T R\mathbf1_I+
                      q\gamma\,\mathbf1_O^T R e_j.
 \end{aligned}
$$
At a first strict failure the displayed $w$ is the restriction of a positive original inverse column, so the contraction inequalities of §2 apply directly with $H e_j$ in place of $x$ and coefficient one in place of $t x_l$. The proper graph $G$ need not have a positive equalizer. In particular using A3 on $p$ without checking its sign and the applicability of induction would be unjustified.

### An equivalent inequality without the exceptional coordinate

Here is another formulation for the same induction step. Assume the joint assertion through order $m$. For the same separated $O,I$ on any graph through order $m$ and positive $w$, require
$$
 \boxed{\quad q w(O)=W,\quad q w(I)>W
   \quad\Longrightarrow\quad
 \min_V(B_G w)+(q-1)\min_{V\setminus I}(B_Gw)<qW.\quad}          \tag{50}
$$
Only nonempty $O$ matters. If the conclusion fails, write $t=\min B_Gw\le W$. If $t<W$, take $b=(W-t)/(q-1)>0$. Then every score is at least $W-(q-1)b$ and every score outside $I$ at least $W+b$. Adding $k$ as above gives a weak witness which must have zero surplus and be balanced under the joint assertion at the next order, contradicting $qw(I)>W$. If $t=W$, all scores are at least $W$, so the same separation and modular argument on $G$ gives $w/W=B_G^{-1}\mathbf1$. But $q(w/W)(O)=1$ is impossible modulo $q$. Conversely (49) with $qw(I)>W$ always violates (50), by simply taking the two minima. Hence (50) gives exactly the next joint step.

**OPEN.** Equations (49) and (50) remove the problem of whether a zero diagonal survives. Neither gives an independent proof of the mass comparison. In particular (49) is a proposed target on *all* smaller inputs, not a consequence of weighted CH on that order alone.

## 5. PROVED · CH alone is the non-strict comparison

**Theorem I.** For fixed $q\ge3$, weighted CH through order $m+1$ is equivalent to the following assertion on all $q$-free $G$ through order $m$. For $O,I$ disjoint with no walk from $O$ to $I$ of length $1,\ldots,q-2$, and $w>0$, $W=w(V)$,
$$
 \boxed{\quad qw(O)=W,\quad qw(I)\ge W
 \quad\Longrightarrow\quad
 \min_V Bw+(q-1)\min_{V\setminus I}Bw\ \le\ qW.\quad}             \tag{51}
$$
The proof below makes the outgoing mass **exact**, retains heavy incoming mass, and makes the score inequality fail **strictly** on the smaller graph whenever CH first fails. No rigidity assumption is used in this theorem.

**Necessity.** Write $t=\min Bw$ and $u=\min_{V\setminus I}Bw$. Then $t\le W$ by smaller CH. If $t+(q-1)u>qW$, choose
$$
                  (W-t)/(q-1)<b<u-W.
$$
Add the vertex of mass $b$ with $I\to k\to O$. Outside $I$ old rows have excess at least $u-W-b>0$, inside $I$ at least $t-W+(q-1)b>0$. The new row is exactly tight. Increasing any one mass in $O$ by a sufficiently small positive amount preserves the old strict inequalities and makes the new row strict. This is impossible. The necessary direction did not need the size of $I$.

**Sufficiency.** Suppose a strict graph of minimum order $n\le m+1$ exists. From §2, using just strict minimality, $H=K^{-1}\ge0$ and the original support is strong. Set $p=H\mathbf1/(1+\mathbf1^TH\mathbf1)$, $P=p(V)$ and $\eta=1-P>0$. Then $p>0$ and $Bp=\mathbf1$.

No other row contains all of $O_k$, for any $k$. Otherwise if $O_k\subseteq O_j$, merge $j,k$, retain the union of incoming arcs and use $O_k$ as common exits. These are exterior since $j\notin O_j$. Any short cycle lifts, all exterior rows retain or increase their scores, and the merged score is $p_j+p_k+qp(O_k)=1+p_j>P$. This contradicts minimality.

Choose $k$ with $p(I_k)\ge p(O_k)$, which exists by averaging with weights $p_k$. Write $O=O_k$, $I=I_k$. Transfer mass $\eta/q$ from $O$ to $I$, removing a positive amount from **every** member of $O$ in proportion to its weight. This is possible since $qp(O)=1-p_k>\eta$ and $I$ is nonempty. Distribute the gain positively over $I$. Let $p'$ be the modified weights. Row $k$ loses exactly $\eta$. Every other row loses strictly less, since it misses some member of $O$ as an outgoing neighbor and pays coefficient at most one there instead of $q$. Thus
$$
                 (Bp')_k=P,\qquad (Bp')_j>P\quad(j\ne k).
$$
Delete $k$ and use $w=p'|_{V\setminus\{k\}}$, $W=P-p_k$. Then $qw(O)=W$ and $qw(I)\ge W+2\eta$. Girth gives the required separation. All remaining scores exceed $W-(q-1)p_k$ and all scores outside $I$ exceed $W+p_k$. Their two minima violate (51) strictly. This proves the result.

### A dual on the smaller graph

Scale $W=1$ and write $J_0=V\setminus I$. Assume $I,O$ nonempty. The test (51) for **all** weights on this fixed cut is equivalent to the existence of a single probability $\sigma$ with
$$
 \boxed{\sigma(I)\le 1/q,\qquad
 \max_O B^T\sigma+\max_I B^T\sigma+(q-2)\max_{V\setminus O} B^T\sigma\le q.}
 \tag{52}
$$
Indeed a probability with $\sigma(I)\le1/q$ can be written as a mixture of an arbitrary probability with weight $1/q$ and a probability supported on $J_0$ with weight $(q-1)/q$. Take the latter mass out of $J_0$ first. Thus the minimum of $\sigma^TBw$ is exactly the left score expression of (51) divided by $q$. The closure of the allowed $w$ consists of the mixtures of one probability on $O$, one on $I$, and one on $V\setminus O$ with coefficients $1/q,1/q,(q-2)/q$. Take the required mass on each set first. The closure statement follows by mixing with any strictly positive admissible distribution. Maximizing against that simplex mixture gives the maxima in (52). Finite minimax applies to the two compact convex polytopes, proving equivalence.

At $q=3$ the open price comparison is the sum of **three** maxima on a graph of one smaller order. An immediate sufficient certificate uses $\sigma$ supported on $O$ with $B_O^T\sigma\le\mathbf1$ and
$$
          \sigma(I_z\cap O)\le 2/3\quad(z\notin O\cup I).
$$
Indeed the three maxima are at most $1,0,2$, respectively, since $O$ sends no arc to $I$. Existence of a probability with the first constraint alone is guaranteed by weighted CH on $O$. In a strict violation **every** such choice has some exterior vertex receiving more than two thirds of that law. There is a stronger average obstruction. With $W=1$, set $Z=V\setminus(O\cup I)$ and $u=\min_{V\setminus I}Bw$. Pairing $Bw$ with the same $\sigma$ gives
$$
 u\le 1/3+3\sum_{z\in Z} w_z\sigma(I_z\cap O).
$$
In a first strict failure $u>1$ and $w(Z)<1/3$, so the weighted average over $Z$ strictly exceeds $2/3$. The unproved step is finding a law for (52) allowing support outside $O$. A dual feasible for ordinary CH on $G$ alone need not satisfy the mass constraint on $I$.

## 6. PROVED · The harmonic variation is determined by the high set

Work at three with (40). Put $a=(C-I)/3$, $F^a=J-I-a-a^T$, $X=\operatorname{diag}x$, $g=F^a x$, $z=x+3g$, $R=CX$, $D=z-\mathbf1$, $N=\operatorname{diag}z-R$. Then
$$
 D=\mathbf1-C^Tx=C^T(y-x),\qquad x^TD=0.
$$
Hence $D$ has both signs by invertibility and $x\ne y$. Set $U=\{D>0\}$ and $L=V\setminus U$. Let $u_L=0$, $u_U=N_{UU}^{-1}D_U$, $v=\mathbf1-u$. The inverse is nonnegative by the same row argument as in §1. Since $N_{UU}\mathbf1=D_U+R_{UL}\mathbf1$, we have $0<u_U\le1$. The harmonic equation on $U$ is
$$
       g_j v_j=\sum_k a_{jk}x_k v_k.
$$
The two equivalent scalar quantities from Turn 2 are
$$
 \mathcal E=v^TXNv=\sum_{i\in L} x_i\big[D_i+(Ru)_i\big]
             =-2\sum_{i\in U} x_iD_i u_i .                     \tag{53}
$$
Indeed $(Nv)_U=0$ and $v_L=1$, while $x^TN=2D^TX$. The desired (34) is $\mathcal E\ge0$.

For any real $f$ define
$$
 \mathcal A(f)=\sum_{ij}a_{ij}x_i x_j(f_i-f_j)^2,\qquad
 \mathcal G(f)=\tfrac12\sum_{ij}F^a_{ij}x_i x_j(f_i-f_j)^2 .
$$
Since $F^a+a+a^T=J-I$, $\mathcal A(f)+\mathcal G(f)=\operatorname{Var}_x(f)$. Let $Q=2\operatorname{diag}g-(a+a^T)X$. At $P=1$ we have $g=2ax-a^Tx$, so $Q\mathbf1=D$. Expanding the squares now gives
$$
 \frac23 f^T X N f
 = f^T X Q f
 =\mathcal A(f)+\sum_i x_iD_i f_i^2
 =\sum_i x_i z_i f_i^2-(x^Tf)^2-\mathcal G(f).                 \tag{54}
$$
Since $u^T XNu=\sum_U x_iD_i u_i$ by the harmonic equation, applying (54) to $u$ gives the additional law
$$
 \boxed{\mathcal A(u)=\sum_U x_iD_i u_i(2/3-u_i),\quad
 \mathcal G(u)=\operatorname{Var}_x(u)-\sum_U x_iD_i u_i(2/3-u_i).} \tag{55}
$$
On strong support the arc variation is positive since both sets are nonempty. Thus the mean of $u$ under weights $x_iD_i u_i$ on $U$ is strictly less than $2/3$.

There is an exact symmetric solve using the same $U$. Set $s_L=0$, $s_U=Q_{UU}^{-1}D_U$. The quadratic form of $Q$ on vectors vanishing on $L$ is positive definite by (54), since $D_U>0$. Its off-diagonal entries are nonpositive and the row sums of $Q_{UU}$ are at least $D_U$, so the same geometric-series argument gives $0<s_U\le1$. Write $\|f\|_Q^2=f^TXQf$ on this subspace. Symmetry of $XQ$ and (55) give
$$
 \sum_U x_iD_i s_i
   =\tfrac32\sum_U x_iD_i u_i+\|s-\tfrac32 u\|_Q^2.              \tag{56}
$$
Indeed expand the square using $Q_{UU}s_U=D_U$ and $\|u\|_Q^2=(2/3)\sum_U x_iD_i u_i$.

**BARRIER.** The proposed bound of the gap penalty by the first two terms in (54) at $v$ has an exact signed shortfall. The penalty exceeds them by $(4/3)\sum_U x_i D_i u_i$, by (53). This is a conditional obstruction on the supposed boundary. The identities alone use no girth and cannot rule that boundary out. Also $C_{UU}x_U=\mathbf1-C_{UL}x_L$ is generally not an equalizer equation for a constant right side. An A2 or A3 theorem restricted to the actual equalizer of the induced graph does not directly evaluate at $x_U$. The unconditional smaller-order information in (48) does apply to the harmonic profile itself.

## 7. PROVED · Fractional clocks and a conditioning barrier

For any $q$, with $C=I+qa$, $Cx=\mathbf1$ and $x>0$ of sum one, write $F^a=J-I-a-a^T$, $z=h x+q F^a x$. Assume $0\le a\le A$ with $A$ a $q$-free support. Use independent $E_i\sim\operatorname{Exp}(x_i)$ and retain $i$ exactly if
$$
          E_j>(q/h) F^a_{ij} E_i\quad\text{for every }j\ne i .
$$
Integrating against $x_i e^{-x_i t}\,dt$ gives retention probability $h x_i/z_i$. Two retained vertices cannot be a support gap since each would require the other time to exceed $q/h$ times its own. All retained pairs are therefore adjacent in the support. Any tournament without a directed triangle is transitive, since $i\to j\to k$ forces $i\to k$. This proves the record interpretation including arbitrary fractional losses. The actual retained arc weights need not be one.

At the boundary $x^Tz=h$. Expansion around $h$ gives
$$
              \mathbb E|R_{\rm records}|-1
             =\sum_i \frac{x_i(z_i-h)^2}{h z_i}.              \tag{57}
$$
The identity uses the elementary expansion $h/z_i=1-(z_i-h)/h+(z_i-h)^2/(h z_i)$. The right side is strictly positive for (40), since $z-h\mathbf1=C^T(y-x)$. An upper bound of one from the geometry of the record tournament would therefore suffice.

### BARRIER · Conditioning on the earliest clock

Even when $q=3$ and $x=y$, the expected number conditional on the first label can exceed one. Use $C_4[C_4,1,1,1]$, weights $1/16$ in the four-label block and $1/4$ at each singleton. Both closed equations hold by summing one successor block and the internal scores, so $z=1$. For an integral graph and earliest label $k$, memorylessness gives
$$
 \mathbb E(|R_{\rm records}|\mid k\text{ first})=
 \frac1{1+2g_k}+
 \sum_{i\in O_k\cup I_k}\frac{x_i}{z_i(1+2g_i)},\qquad g=Fx .
$$
Indeed the earliest time is exponential of rate one. Given this time $s$, its own survival probability is $e^{-2g_k s}$. A neighbor $i$ with residual time $t$ needs all its gaps to survive $2s+3t$ more units. A gap of $k$ cannot be retained. Integrating in $t$ and $s$ proves the formula. Taking $k$ inside the four-label block gives $8/13+(1/8)(8/13)+(1/2)(2/3)=40/39$.

### BARRIER · Removing atoms does not give a uniform price correction

There is an atomless version where balanced tight inputs do have conditional value one everywhere. Normalize the mass of each type to $p_i/P$ in the integral graph at three. Give the type a uniform unit circle, with internal forward displacement in $(0,1/3)$ and all original exterior arcs. This remains triangle-free by projection and strict internal displacement. Its gap mass at type $i$ is $\gamma_i=z_i/(3P)$. The joint law of two independent samples gives zero weight to coincident points. Write $\mu$ for this probability measure, $m=\min_i\gamma_i$, $\bar\gamma=\int\gamma\,d\mu=(3P-2)/(3P)$.

Use a rate-one Poisson arrival process with independent marks of law $\mu$. Retain an arrival at time $s$ if no gap neighbor arrives before $3s$. Conditional on the first mark $k$, the expected number is
$$
 C_k=A(\gamma_k)+\int_{\rm adjacent\ to\ k}B_*(\gamma_v)\,d\mu(v),
 \quad A(t)=\frac1{1+2t},\qquad B_*(t)=\frac1{3t(1+2t)} .
$$
Given first time $s$, the first contribution is $e^{-2s\gamma_k}$. For later adjacent marks of type $v$, integrate the intensity $e^{-\gamma_v(3t-s)}\,dt$ over $t>s$. The intensity follows by singling out an arrival in an infinitesimal time interval and using independence of the remaining gap arrivals, or by conditioning on the number of arrivals in a finite window and integrating their independent uniform times before increasing the window. It gives $e^{-2s\gamma_v}/(3\gamma_v)$. Integrate over $s$ of rate one to obtain the displayed law. Without conditioning the intensity integral is $\int_0^\infty e^{-3t\gamma_v}\,dt$, giving precisely $\sum p_i/z_i$ after averaging.

Choose $k$ with gap mass $m\le1/3$. The two functions are convex on positive arguments (for $B_*$ use $1/(3t)-2/(3(1+2t))$). Their values at $1/3$ are $3/5$, with slopes $-18/25,-63/25$. The gap set has mass $m$ and each of its members has gap mass at least $m$. Thus
$$
 \int_{\rm adjacent\ to\ k}(\gamma_v-1/3)\,d\mu(v)
 \le \bar\gamma-1/3+m(1/3-m).
$$
The two tangent bounds consequently give
$$
 C_k-1\ge\frac{12(1/3-m)-63(\bar\gamma-1/3)}{25}
        =\frac{-4D_{\min}-38d}{25(t+d)}                         \tag{58}
$$
in the units of §1. In the last expression $D_{\min}=\min_i(Z_i-t)$. At tight balance the conditional value is exactly one. In the wrapped crown the telescoping formula of §1 makes $D_{\min}$ tend to $-\infty$ at least linearly in the number of layers, while $0<d\le0.14$ remains bounded. Hence $(C_k-1)/(P-1)$ is unbounded above. **No fixed multiple of $P-1$ repairs this conditional estimate on positive-excess graphs.** The unconditional A3 inequality survives this entire family by §1.

## 8. The exact dual mass restriction and the remaining case

**BARRIER · Fixing $\sigma(I)=1/q$ on every input fails.** At three take the graph with outgoing bitmasks
$$
       (24,228,192,18,38,68,129,1),
 \quad O=\{0,7\},\quad I=\{1,6\},
 \quad w=(450,171,59,30,300,150,370,90).
$$
It is prime and triangle-free, with no $O\to I$ arc. The lab checks these facts directly. Here $W=1620$, $w(O)=540$, $w(I)=541$ and
$$
 Bw=(1440,2178,1439,1443,1440,1437,1990,1440).
$$
If the price mass were required to equal $1/3$, the minimized score in the proof of (52) would use $\min_I$ for the first term. Its numerator is $1990+2(1437)=4864>4860$. With the allowed upper bound it is $3(1437)=4311$. A valid price is uniform on $\{0,2,4,7\}$. It has zero mass on $I$ and prices every column at most one.

**PROVED · In the hard branch the mass can be fixed.** Suppose ordinary weighted CH already holds on $G$ and let
$$
 \mathcal D(G)=\{r\ge0:\ \mathbf1^Tr=1,\ B^Tr\le\mathbf1\}.
$$
It is nonempty by separation. If any member has $r(I)\le1/q$, it proves (52). Otherwise, *conditional on this second case*, a solution of (52) exists if and only if one exists with exactly $1/q$ on $I$. Indeed if a solution has less, mix it with any $r\in\mathcal D(G)$ until the exact mass is reached. The sum of the three weighted maxima is convex and both endpoints satisfy the upper bound on that sum. This proves the claim without assuming (52).

The distinction matters even on three vertices. On the path $O\to Z\to I$ with three singleton parts, the column at $I$ gives $2r_Z\le r_O$ and the column at $Z$ gives $3r_O+r_Z\le1$. Together with the simplex constraints these describe the ordinary pricing laws. Minimizing $r_I$ gives $r_O=2/7,r_Z=1/7,r_I=4/7$. In contrast the uniform law satisfies (52) with equality. This illustrates why an ordinary induced-subgraph certificate and the new price requirement are different.

## 9. Exact lab record and next strike

Run from this directory with the existing offline environment.

~~~bash
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn3_lab.py
~~~

The lab uses the local graph fixtures and the unrestricted annealer from Turn 1. It verifies the prefix, the crossing estimates, the conditional-clock example, and the fixed-mass failure. The interval code is also evaluated on degenerate input boxes from the chosen exact sequence, verifying the deviations and the square recurrence against direct multiplication. As a short-cycle control for the one-arc algebra, on $C_3$ the loss $7/4$ on arc $0\to1$ gives A3 sum $79/45$ and harmonic energy $-180/2401$. The script checks (53)–(55) and (57) exactly on it.

For (51) I tested the following numbers of **individual weighted cuts**. The script compares the two minima on each trial. It does not enumerate all laws on a cut.

| Input | Graphs | Cuts | Negative margins in (51) |
|---|---:|---:|---:|
| Named $q$-free fixtures | 20 | 427 | 0 |
| Turn 1 asymmetric prime archive | 1,982 | 1,982 | 0 |
| New unrestricted asymmetric annealing | 202 | 202 | 0 |

The named cases include the two 31-vertex examples, Mirror14, Mirror10, Arc12, nested and edited substitutions. For the archive and fresh cases I delete a vertex maximizing $p_k+qp(I_k)$, keep conditional proportions within the three sets, and normalize so $w(O)=1/q$, $w(I)>1/q$. The named cases try every applicable deletion. The fresh search uses 19,800 mutation proposals at three across eleven orders with seeds $59137+n$ and scores the same cut. No reversal symmetry is imposed. The fresh count excludes archive entries and repeated labelled adjacency matrices. Floating point guides proposals. Every counted graph is rechecked for girth, saturation, primeness and distinct positive rational equalizers in the two search groups, and every reported cut is evaluated over the rationals.

For negative controls put the forbidden regular graph in the first block $O$ of a directed path of $q$ blocks, all later blocks singleton, with the last block $I$. Use total block masses $1,1-e/5,1+e/5$ for $q=3$, where $e=(1+q d)/n-1$ on the forbidden block. At $q=4$ use $1,1-7e/41,1+5e/41,1+2e/41$. The first block has uniform internal weights. This preserves the required separation and the exact outgoing mass. The margins $qW-\min Bw-(q-1)\min_{V\setminus I}Bw$ are respectively $-1/3,-1/4,-2/29,-2/59,-1/8$ for the requested $C_3,C_8^{1,2,3},C_{29}^{1,\ldots,10},C_{59}^{1,\ldots,20}$ and $C_8^{1,2}$ at four. The short cycles are confined to $O$.

**OPEN · Single highest-leverage next step.** Prove (52) at three in the hard branch from §8. On the smaller graph with $O\to I$ forbidden and every ordinary dual placing more than $1/3$ on $I$, choose a probability $\sigma$ with $\sigma(I)=1/3$ and
$$
 \max_O B^T\sigma+\max_I B^T\sigma+
                   \max_{V\setminus O}B^T\sigma\le3 .
$$
By Theorem I and the branch argument this suffices for CH(3) without assuming balanced rigidity. Theorem F separately reduces the joint induction to at most one exceptional arc, and (48) applies to the harmonic profile on that boundary. I have not proved the displayed price bound or (34). These are paper proofs and exact Python checks, with no Lean verification.
