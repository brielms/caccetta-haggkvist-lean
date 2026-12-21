# Turn 8 · Quadratic minimax, two-sided heights and inverse transport

**OPEN.** I do not obtain CH(3) or general CH. The one-step arbitrary-weight proposal is **false for every $q\ge5$**, including on tight saturated prime intervals. At three and four the variable-minimum question remains open here. Its fixed negative-semidefinite strengthening fails at both cutoffs, even on saturated primes with positive equalizers. These are failures of proposed proofs, not failures of CH.

**PROVED.** The main positive results are an all-order interval identity for a shorter multistep replacement, an acyclic proof at four despite failure of SCC subadditivity, an exact linear description of minimum-order stationary obstructions, a finite-power equivalence between first variation and exact balance, a common mass-coordinate decomposition of the two-sided form, and strict global energy inequalities after finitely many single-block cycle wraps. At the arithmetic place the all-arc variation has one exact contraction. Turn 6's inverse-cone inequality factors into the original equations and nonnegative column slacks.

## 1. PROVED · The functional and its quantifiers

Fix an integer $q\ge3$, $h=q-2$, and a finite nonempty oriented digraph $D$ with no directed cycle of length at most $q$. Rows are tails, $B=I+qA$, $K=B-J$, $J=\mathbf1\mathbf1^T$, $F=J-I-A-A^T$. Write $O_i,I_i,F_i$ for successors, predecessors and distinct gaps. For $x\ge0$ put $W=\sum x_i$, $t=Bx$, $S_i^{(k)}=\{j:\operatorname{dist}(i,j)\le k\}$, including $i$, and
$$
 m_i^{(k)}=\min_{j\in S_i^{(k)}} t_j,\qquad
 J_{q,k}(x)=x^T(t+h m^{(k)})-(q-1)W^2 .
$$
Write $J_q=J_{q,1}$ and $m=m^{(1)}$. A stochastic selector $P$ has row support in $S_i^{(k)}$. In this part $P$ denotes a matrix. Write $\Pi$ for the common total of the equalizers $p=B^{-1}\mathbf1$, $r=B^{-T}\mathbf1$.

For all nonnegative $x$,
$$
 J_{q,k}(x)=\min_P x^TM(P)x,\qquad M(P)=(I+hP)B-(q-1)J .       \tag{1}
$$
Each row can be minimized independently. Extending the radius only decreases the value. If $Bx>W\mathbf1$, the functional is positive at every radius. Thus **any** universal nonpositive law at a chosen finite radius for each input proves CH at that cutoff. Conversely, this does not say that any positive functional gives a strict CH witness.

The universal ordinary and weighted CH assertions are equivalent by the lift in [Turn 1, §2](dag_foundation.md). At a graph of first strict order the inverse $K^{-1}$ is nonnegative, $p,r>0$, $\Pi<1$ and the game value is $\Lambda=1/\Pi$. On any positive equalizer
$$
 J_{q,k}(p)=(q-1)\Pi(1-\Pi).
$$
The strength and the risk of (1) are both in the extra quantifier over weights.

### BARRIER / KILLED · The all-$q$ one-step extension

On $0\to1\to2$ with three unit masses, $t=(q+1,q+1,1)$, $m=(q+1,1,1)$, so
$$
 \boxed{J_q=q^2-6q+6>0\quad(q\ge5).}                          \tag{2}
$$
At radius two all minima are one and the result is negative. The first vertex can use the score of its successor without seeing the sink behind it. In particular this is not an obstruction arising from poor equalizer arithmetic. The graph is acyclic.

Even requiring strong connectivity, saturation, primeness, positive equalizers and tight uniform degrees does not restore the arbitrary-weight law for these cutoffs.

* At five, on $C_{26}^{1,\ldots,5}$ use the weights $(8,9,4,4,4,4,0,5,4,4,4,1)$ followed by fourteen zeros. The integer functional is **7**.
* At $q\ge6$ use the directed $(q+1)$-cycle with unit mass on three consecutive vertices and zero elsewhere. The last weighted vertex sees a zero-score successor, giving $J_q=q^2-7q+8>0$.

In both cases continuity permits strictly positive weights. For the tight intervals $n=qr+1$ the step-one arcs give strong connectivity and every reverse gap offset lies between $r+1$ and $(q-1)r$, a sum of at most $q-1$ permitted steps. For primeness, a consecutive arc entering a proper module puts the entire module within one forward window of width $r$. If it has two members, the last member plus $r$ lies outside the window, is reached by the last and is not reached by the first. This contradicts uniform incidence. The in- and outdegrees are $r$.

### BARRIER / KILLED · A common negative-semidefinite selector

For $k=1$ a signed vector $g$ satisfies
$$
 \min_P g^TM(P)g=g^TBg+h\sum_i\min_{j\in S_i^{(1)}} g_i(Bg)_j
                             -(q-1)(\textstyle\sum_i g_i)^2 .   \tag{3}
$$
The minimum **includes** the multiplier $g_i$. At three take $\mathbb Z_8$ with steps $1,3$ and $g=(1,0,-1,0,1,0,-1,0)$. Here $Ag=0$, the sum is zero, and every successor of a nonzero coordinate has value zero. Thus (3) is 4. At four use $\mathbb Z_{11}$ with steps $1,3$ and
$$
 g=(0,2,-2,-1,2,1,-2,0,2,0,-2).
$$
The minimum in (3) is 6. The lab checks directed girth, saturation, pair closures and positive equalizers. Both are regular saturated primes.

There is an exact higher-rank alternative. For $G=UU^T$ let
$$
 \Phi(G)=\operatorname{tr}(GB^T)
 +h\sum_i\min_{j\in S_i^{(k)}}(GB^T)_{ij}-(q-1)\mathbf1^TG\mathbf1.
$$
By finite-dimensional minimax on the compact convex selector set and $\{G\succeq0:\operatorname{tr}G=1\}$,
$$
 \min_P\lambda_{\max}(\operatorname{Sym} M(P))
 =\max_{G\succeq0,\ \operatorname{tr}G=1}\Phi(G) .              \tag{4}
$$
Here $\operatorname{Sym} M=(M+M^T)/2$. For Best14 in [Turn 4, §6](dag_turn4.md) the following two columns, specified by rows, give $\Phi(UU^T)=1$ before normalization,
$$
 (1,1),(2,3),(-2,-3),(-2,4),(0,-6),(0,-1),(0,-1),(0,-4),
 (-1,-2),(2,-1),(0,0),(-3,-1),(1,0),(0,-3).
$$
These certificates rule out **every** fixed NSD choice. They say nothing adverse about (1) on the nonnegative orthant.

### PROVED · The exact cone distinction and the role of the tensor

Normalize by $\|x\|_2=1$ for sign questions. Restricting the right side of (4) to $G=xx^T$, $x\ge0$ gives precisely the variable-minimum maximum on that sphere. Replacing these rank-one matrices by their convex hull yields the trace-one completely positive cone section and tests existence of **one** $P$ with $-M(P)$ copositive. Indeed its maximum against a fixed matrix occurs at a generating rank-one point. Maximization **after** row minimization of a concave piecewise-linear function on that hull can have an interior maximizer. No interchange for the rank-one problem is justified. The probability-simplex version uses $\mathbf1^TG\mathbf1=1$ on the completely positive cone instead. The exact simplex alternative is in §4.

For a one-step selector let $R_P=M(P)+M(P)^T$. On $i\to j$, $(PA)_{ji}=0$ by orientation and triangle exclusion. The entries are
$$
 \begin{aligned}
 (R_P)_{ii}&=-2h(1-P_{ii}),\\
 (R_P)_{ij}&=h[-1+P_{ij}+q(PA)_{ij}]\quad(i\to j),\\
 (R_P)_{ij}&=hq[(PA)_{ij}+(PA)_{ji}]-2(q-1)\quad(i\sim_F j).
 \end{aligned}                                                 \tag{5}
$$
At three a positive gap entry needs both two-step directions. At four both directions are impossible but one direction alone can contribute $8-6>0$. Formula (5) leads to a rigorous LP certificate on the orthant. Keep the diagonal and replace negative off-diagonals by zero to get $R_P^+$. For a prescribed $u>0$ require $R_P^+u\le0$, linearizing each positive part by an auxiliary upper bound. Then
$$
 -x^TR_P^+x=\sum_{i<j}(R_P^+)_{ij}u_i u_j(x_i/u_i-x_j/u_j)^2
              -\sum_i (R_P^+u)_i x_i^2/u_i\ge0 .
$$
For $x\ge0$, $x^TR_Px\le x^TR_P^+x$. The lab verifies rational selectors with $u=\mathbf1$ on 14 named controls including both $\mathbb Z_{31}$ examples at three, Best14 and the crown substitution. It verifies the signed obstruction on several of those very same inputs.

**PROVED · Dense overlapping squares.** On the crown $S_m$, $m\ge4$, take $L_i\to R_i$, $R_i\to L_j$ for $j\ne i$. Choose half holding and half advancing on $L_i$, and uniform on the other left labels from $R_i$. For weights $a_i,b_i$ with totals $a,b$ and $d=1/(m-1)$ direct multiplication gives
$$
 x^TM(P)x=-a^2/2+(1-3d)\|b_\bullet\|^2+(3d-2)b^2
                 +(d-1)ab+(2-d)a_\bullet^Tb_\bullet
 \le -a^2/2-b^2+ab\le0 .
$$
Use $\|b_\bullet\|^2\le b^2$ and $a_\bullet^Tb_\bullet\le ab$. But summing (3)'s **unminimized** forms over all $g=e_{R_i}-e_{R_j}$, $i<j$, gives $m(m-4)+(m+2)\sum_iP_{R_iR_i}$ for any selector. Each pair contributes $2+P_{R_iR_i}+P_{R_jR_j}-3(P_{R_iL_j}+P_{R_jL_i})$. Thus NSD fails for $m\ge5$ even though one fixed copositive certificate works for all weights.

## 2. PROVED · An interval identity for every cutoff

Write $C_n^{1,\ldots,r}$ for steps $1,\ldots,r$ and $Z$ for the unit shift on values. Put $s=\lfloor(q-1)/2\rfloor$. For $0\le j<q$ define
$$
 w_j=\frac{q-1}{q}\begin{cases}
 2&2j<q-1,\\1&2j=q-1,\\0&2j>q-1 .
 \end{cases}
 \qquad I+hP=\sum_{j=0}^{q-1}w_j Z^{jr}.
$$
The weights sum to $q-1$, $w_0\ge1$, and $w_j+w_{q-1-j}=2(q-1)/q$. Thus $P$ is stochastic with radius at most $s$. For $n=qr+1$,
$$
 \boxed{ x^TM(P)x=-\tfrac12\sum_j w_j\|x-Z^{jr}x\|_2^2 .}      \tag{6}
$$
In the product with $qA$, the positive offsets $jr+u$, $1\le u\le r$, have coefficients $qw_j$. Reversing an offset interchanges $j$ with $q-1-j$. The symmetrized contribution is therefore $(q-1)(J-I)$. What remains is the shift sum minus $(q-1)I$, exactly the squares. Equivalently the real multiplier at a nonconstant Fourier mode $\zeta$ is $-\sum w_j(1-\Re\zeta^{jr})<0$, since $w_1>0$ and $\gcd(n,r)=1$. The constant mode vanishes.

For $n>qr+1$ extend the coefficient sequence of positive offsets by zero. It is nonincreasing, so pairing with the more distant reverse offset cannot increase the sum. This proves the same **upper bound for nonnegative weights**. In particular at three and four the one-step choices are simply
$$
 P=(I+2Z^r)/3,\qquad P=(I+3Z^r)/4
$$
respectively. At larger cutoffs (6) supplies a repaired interval theorem with $s\le q-2$. Equations (2) and the tight interval examples prevent a universal one-step extension.

## 3. PROVED · SCCs, acyclic graphs, gaps and substitution

### SCC comparison and a longer look ahead

Use topological component order. For a vertex $v$ in component $C$, let $e$ be its exit mass in later components and $z$ the remaining later mass. The score increases by $qe$. It suffices for subadditivity to pay at most $2(q-1)(e+z)$ in the combined score $t_v+h m_v^{(k)}$ relative to the internal value. If $e=0$ but later zero-weight labels are reached, the internal minimizer still gives $m_v^{(k)}\le m_v^{(k),C}+qz$. This bound alone suffices at three. For larger $q$ use the argument below **whenever there is a later successor**, even one of weight zero. If there is no such successor, a path through another internal label can still increase the minimum. This is an actual obstruction.

**BARRIER / KILLED.** At four put a source of mass 1 pointing just to the first vertex of a directed five-cycle of masses $(3,2,0,0,0)$. The whole value is $-24$, compared with $0-26$ on the two components. Thus (117) fails even though the total is negative. A sufficiently small positive replacement of the zeros preserves the strict difference. At $q\ge5$ use (2). At three the proof of [Turn 6, (117)](dag_turn6.md) uses smaller-order CH on the last hit set. This hypothesis is available at a minimum-order positive $J_3$ failure, since a smaller CH failure would give a smaller positive functional. It is not a free all-order assumption.

**BARRIER / KILLED · Even longer minima do not restore (117).** For $q\ge4$, $1\le k\le q-2$, start with a directed $(q+1)$-cycle. Give vertex $0$ mass $M=2(q-1)k$, labels $1,\ldots,k$ unit mass and all others zero. Add a separate sink of mass 1 and the sole exit from $k$ to this sink. At zero the radius-$k$ minimum rises from 1 to $q+1$. Every other positive cycle label still sees the zero score at $k+1$. The score at $k$ gains $q$. Thus the excess over the two separate values is
$$
 [hq-2(q-1)]M+q-2(q-1)k>0.
$$
This proves failure even when the exit goes to a singleton. It does not falsify the sign of the whole functional.

**PROVED · Forward ball estimate.** In a later union with total mass $e+z$, let $L_j$ be the vertices first reached in $j$ steps after starting with the later successors $L_1$. Only paths staying in the later union after the first step are used. Write $w_j=x(L_j)$, $w_1=e$. Assuming weighted CH on the proper balls $L_1\cup\cdots\cup L_j$, for $1\le j\le k$ one gets
$$
 m_v^{(k)}\le e+\sum_{i=2}^j w_i+q w_{j+1}.
$$
Indeed no exit of the ball goes beyond the next layer or back to the earlier components. Weighted CH supplies a member with internal score at most the ball mass. If that mass is zero any member works. Writing $b=(m_v^{(k)}-e)_+$ and $s_j=\sum_{i=2}^j w_i$, one gets $s_{j+1}\ge(1-1/q)s_j+b/q$ when $b>0$. Hence
$$
 m_v^{(k)}\le e+\gamma_k z,\qquad
 \gamma_k=\frac1{1-(1-1/q)^k}.                                 \tag{7}
$$
At $k=h$, $\gamma_k\le2(q-1)/h$. Indeed $(1-1/q)^{-h}\ge1+h/(q-1)$, giving $\gamma_h\le1+(q-1)/h\le2(q-1)/h$. Thus a row with any later successor pays within budget. For a source row without a later successor one cannot use (7) starting at distance one. The counterexample above exploits this exact distinction. The following acyclic result has no such issue, since a singleton component with no later successor is a sink.

**PROVED.** At every $q$ the radius-$h$ functional is nonpositive on every DAG. Apply (7) at each nonsink, using the last vertex of any induced topological order for the smaller CH fact. For sinks the row contribution is internal. Summing the cross payments proves the claim. In particular this proves the one-step result at three. There is a shorter direct proof with a better radius.

**PROVED · DAGs at radius $\lfloor q/2\rfloor$.** In a topological order let $e=x(O_v)$ and $z$ be later missed mass. Write $L=2(q-1)/h$. Expanding the functional gives $J_{q,k}/h=\sum_v x_v(m_v^{(k)}-x_v-e-Lz)$ with $e,z$ taken at each $v$. Suppose a row has positive parenthesis. Since $m_v^{(k)}\le x_v+qe$, we need $e>2z/h$. Follow the last successor successively from $v$, naming the visited vertices $j_1,\ldots,j_k$. If the chain stops early at a sink, its score is at most $e$ for the first successor and at most $z$ thereafter, impossible. Otherwise the $k$ sets $O_{j_i}$ lie in disjoint successive intervals strictly after $j_1$, hence all in the missed mass. The masses at $j_2,\ldots,j_k$ also total at most $z$. Summing their scores together with the score at $j_1$ gives
$$
 k(x_v+e+Lz)< k m_v^{(k)}\le e+(q+1)z.
$$
But $(k-1)2/h+kL\ge q+1$ exactly when $2k\ge q-1$. This contradicts the two strict row inequalities for $k=\lfloor q/2\rfloor$. At odd cutoffs this matches the radius in (6). At four the sharper one-step conclusion requires pooling rows.

### Acyclic proof at four with radius one

**PROVED.** Order topologically. Write $e_v=x(O_v)$, $z_v$ for later missed mass, $W_v=e_v+z_v$, and $C_v=m_v-x_v-e_v-3z_v$. Expanding gives $J_4/2=\sum_v x_v C_v$. A sink has $C_v=-3z_v$. For a nonsink take its last successor $j$, and put $A_v=x([v,j))$. Then
$$
 C_v\le3(e_v-z_v),\qquad C_v\le e_j-3z_j-A_v,\qquad C_v\le z_v-x_v .
$$
The first uses $m_v\le t_v$. For the second use $m_v\le x_j+4e_j$, $e_v+z_v=A_v-x_v+x_j+W_j$ and $z_v\ge W_j$. For the last use $e_v\ge x_j$ and $e_j\le z_v$. If $C_v>0$ then
$$
 A_v-x_v>W_j-x_j,\qquad A_v<e_j-3z_j .
$$
For fixed $j$ the intervals $[A_v-x_v,A_v]$ are disjoint in their interiors. Integrate $e_j-3z_j-s$ over their union, which lies between the displayed endpoints. Thus the total positive charge into $j$ is at most $(x_j-4z_j)^2/2$. A receiving $j$ is a nonsink and $x_j>4z_j$, so $-x_j C_j\ge x_j(x_j-z_j)$ pays for it. Receiving labels cannot themselves have positive charge. This proves the sign.

### Gap accounting

**PROVED.** Under smaller-order CH let $R_i=F_i\cap\operatorname{supp}(A^2)_{i,:}$ and $a_{ij}=[j\in R_i]+[i\in R_j]$ on gaps. On a nonsink choose a successor of internal score at most $x(O_i)$ in $O_i$. All its exterior successors lie in $R_i$ by orientation and triangle exclusion. Thus $m_i\le x(O_i)+q x(R_i)$. Using $m_i=x_i$ at a sink gives
$$
 J_q\le-h\sum_{i\ {\rm nonsink}}x_i^2+
 \sum_{\{i,j\}\ {\rm gap}}\big[hq\,a_{ij}-2(q-1)\big]x_ix_j.    \tag{8}
$$
The arc terms cancel by $q+h=2(q-1)$. At three this is (118). At four $a_{ij}\le1$ and the positive coefficient is 2. Each such pair has at least one nonsink, but not necessarily two. If all positive pairs form a matching of nonsinks, the squares pay them. At higher cutoffs (8) is still correct and can be weak.

### Exact substitution formula and its limitation

**PROVED.** Let $D=G[H_i]$ and $w_i$ be each block mass. Drop zero-mass blocks for a sufficient upper bound, since deleting zero labels can only increase the remaining minima. For positive block masses let $t^i,m^i$ be the internal scores and minima, $a_i=\min t^i$, $c_i=q\sum_{i\to j}w_j$ and $b_i=\min_{i\to j}(c_j+a_j)$, using infinity for an empty minimum. Then
$$
 \boxed{J_q(D,x)=\sum_i J_q(H_i,x^i)
    +(q-1)\sum_i w_i c_i-2(q-1)\sum_{i<j}w_iw_j
    -h\sum_{i,v} x_{iv}[c_i+m_v^i-b_i]_+.}                      \tag{9}
$$
This follows from $t_{iv}=c_i+t_v^i$ and $m_{iv}=\min(c_i+m_v^i,b_i)$. In comparison with $J_q(G,w)$ the extra term beyond the sum of the inner functionals is
$$
 h\sum_i\left(w_i[c_i+w_i-\min_{i\to j}(c_j+w_j)]_+
             -\sum_v x_{iv}[c_i+m_v^i-b_i]_+\right).
$$
If each inner score is constantly its block mass, (9) is exactly the quotient functional. This gives the rational uniform lift by cyclic intervals after approximating positive weights by proportional counts $1\bmod q$.

**BARRIER.** The cross correction can be positive. For the exterior arc $0\to1$, use an internal arc of weights $(1,1)$ at zero and a singleton of weight 1 at one, at three. The quotient clipping cost is $2(3+2-1)=8$, the actual cost $2(3+1-1)=6$. All three functionals are nonpositive. Thus discarding this correction would be invalid. At a smallest positive failure a proper module must have strictly positive correction exceeding the total of the quotient and inner deficits. Balanced tight internal profiles are excluded. General primeness does not follow from this calculation.

**PROVED · A module exclusion at a first failure.** Collapse just one nontrivial proper module, of mass $w$, internal weights $u$, matrix $B_H$ and minima $m_v^H$. Write $L=b_i-c_i$ for its exterior threshold in (9). Every predecessor's clipping cost can only increase relative to the quotient, since $\min B_Hu\le w$ by smaller-order CH. If $L\ge w$ the module's correction is nonpositive too. If $L<w$, using $(m-L)_+=m-L+(L-m)_+$ gives
$$
 J_q(D,x)-J_q(G,w_\bullet)
 \le u^TB_Hu-w^2-h\sum_v u_v(L-m_v^H)_+ .
$$
Consequently **every** proper nontrivial module at a first one-step failure must have $L<w$ and strictly positive right side. In particular modules with $u^TB_Hu\le w^2$ are excluded, including independent sets. For a general substitution, if each inner profile has both $J_q(H_i,x^i)\le0$ and $(x^i)^TB_{H_i}x^i\le w_i^2$, and $\min t^i\le w_i$, the same calculation block by block gives $J_q(D,x)\le J_q(G,w_\bullet)$. In the comparison replace the actual $b_i$ by its possibly larger quotient value before applying the two cases. This is a sufficient substitution theorem with an explicit hypothesis on the profiles.

## 4. PROVED · Minimum-order obstructions and the exact minimax problem

### Support, additions and first variation

Fix $q,k$ and take a smallest order admitting a positive functional. Maximize the value on the probability simplex over all qualifying graphs of this order, then maximize the number of arcs among such maximizers. There are finitely many graphs and the functional is continuous. Every coordinate of an optimal $x$ is positive, since deleting zero coordinates preserves scores on the support and can only increase the minima. At three with $k=1$, (117) implies strong connectivity by smaller-order CH. This inference fails as a general all-$q$ deduction.

For $k=1$ any safe addition $i\to j$ increases $t_i$ by $q x_j$, does not lower any other minimum, and can reduce $m_i$ by at most $(m_i-t_j)_+$. Therefore
$$
 \boxed{\qquad m_i>t_j+q x_j/h \quad\text{at every safe missing arc }i\to j.\qquad}  \tag{10}
$$
In particular no gap is safe in both directions, and every gap with equal endpoint scores is blocked in both directions. At three every gap outside the opposite-square pairs has a unique safe direction, along which scores strictly decrease. This is the precise monotonicity restriction, weaker than saturation. At $q\ge5$ even the smallest-order positive maximizer cannot be assumed saturated. Graphs of order two pass by direct substitution. A saturated acyclic graph of order three is a transitive tournament and has nonpositive functional. In any transitive tournament the last vertex of mass $c$ gives $m_i\le c$ and the score sum after cancellation is at most $h\sum_{i\ne{\rm last}} x_i(c-x_i-x(O_i))\le0$. Equation (2) gives a failure at three vertices. No unconditional primeness or saturation theorem for the three-cutoff minimum is used.

### The closed-arc state space

For a general radius let $\mathcal E=\{(i,j):j\in S_i^{(k)}\}$. On these states define the symmetric **integer** matrix
$$
 G_{(i,j),(a,b)}=B_{ia}+hB_{ja}+B_{ai}+hB_{bi}.
$$
For a probability $y$ on states write $x,w$ for its first and second marginals. Then
$$
 (Gy)_{ij}=t_i+h t_j+[B^T(x+hw)]_i,\qquad
 y^TGy/2=(x+hw)^TBx.
$$
The latter minimum over $y$ of prescribed first marginal equals $J_{q,k}(x)+q-1$. This keeps the minimizer's dependence on the maximizing law.

**PROVED · Exact finite alternative.** At an interior maximum there is a probability $y$ with first marginal $x$ such that, with $\lambda=J_{q,k}(x)+q-1$,
$$
 Gy\ge2\lambda\mathbf1,\qquad (Gy)_e=2\lambda\ \ (y_e>0).
                                                                    \tag{11}
$$
Indeed the active deterministic selectors use only row minimizers. The directional derivative of the finite minimum in (1) is the minimum of their directional derivatives. If the convex hull of their gradients on the simplex tangent space excluded zero, strict separation would give a common increasing direction. A convex combination therefore has constant gradient. It gives a stochastic selector on the active entries by taking row marginals, with $y_{ij}=x_iP_{ij}$. Euler homogeneity fixes the constant to $2\lambda$ for the unsubtracted expression. The remaining inequalities follow by increasing the chosen $t_j$ to any other allowed score.

Conversely, with positive first marginal, (11) forces the selected heads to be minimizers and gives the exact value, without assuming a maximum. Hence universal failure is equivalent to feasibility for **some** graph and state support $S$ meeting every tail of
$$
 \boxed{\ G_{SS}v=\mathbf1,\quad G_{S^cS}v\ge\mathbf1,\quad
 v>0,\quad \mathbf1^Tv<1/[2(q-1)].\ }                         \tag{12}
$$
Scale by $2\lambda$ in one direction and normalize $v$ in the other. There are only linear equations and inequalities for each support, including singular principal blocks. One can require the bipartite support to be a forest, hence to have at most $2n-1$ states. On an even alternating cycle redistribute mass with alternating signs until an edge vanishes. Both marginals, all values of $Gy$, and the equality restrictions are preserved. This gives a rational witness whenever a failure exists.

For a **single graph** including boundary maxima, choose any nonempty tail set $T$ and retain all its allowed heads even when they lie outside $T$. Replace $\mathcal E$ by these states and require every tail of $T$ to occur. The exact maximum is the largest $1/(2\mathbf1^Tv)-(q-1)$ over (12) without the final threshold, ranging over these tail sets and supports. On a fixed support all solutions of $G_{SS}v=\mathbf1$ have the same total by symmetry. This is an exact finite characterization, without a convex minimax swap on the simplex.

**BARRIER.** Dropping the support equalities in (11) changes the problem. On masks $(4,17,8,2,5)$ at three, the lexicographic state law $(3,40,0,0,43,4,39,32,11,0,0,0)/172$ has $\min Gy=349/86>4$ but fails complementarity. In particular this is not a positive functional certificate.

### Prices, equalizers and a useful exact loss

If a state probability $y^0$ satisfies $Gy^0\le2c\mathbf1$, pairing with (11) proves $\lambda\le c$ for every interior maximum. This is a single LP, checked over the rationals on all 24 named controls in §8 at $c=q-1$. A certificate on the graph of a first failure would rule it out. On a fixed graph it separately requires handling faces.

Suppose $p,r>0$ and some stochastic $P_0$ on the permitted pairs has
$$
 P_0^Tp=((q-1)r-p)/h.                                          \tag{13}
$$
Then $y^0_{ij}=p_i(P_0)_{ij}/\Pi$ gives the **constant** $Gy^0=2(q-1)\mathbf1/\Pi$. In fact for any interior maximum one has
$$
 \boxed{\ 2(q-1)-2\Pi\lambda
   =h\sum_{ij}p_i(P_0)_{ij}(t_j-m_i^{(k)}) .\ }                \tag{14}
$$
Use (11) and subtract the chosen minimum at each tail before pairing with $y^0$. Thus a minimum-order positive functional with $\Pi\ge1$ and positive equalizers must fail (13). In particular it cannot have $p=r$. Equation (13) is testable by ordinary transportation cuts. The required target must be nonnegative, and every set of heads must demand at most the $p$ mass of tails that can reach it. Necessity is summation. Sufficiency follows by a source-to-tail, allowed-edge, head-to-sink network and the minimum cut theorem.

### PROVED · Tight uniform expansion and a strict local barrier

Let $n=qd+1$, outdegree $d$, $p=\mathbf1/n$, $c_i=d_i^--d$, $\sum u_i=0$. For $\epsilon>0$ with $1+\epsilon u\ge0$, set $g_i=\min_{j\in S_i^{(k)}}(Bu)_j$. The exact polynomial on this ray is
$$
 \boxed{\quad n^2J_{q,k}((\mathbf1+\epsilon u)/n)
 =\epsilon[q c^Tu+h\sum_i g_i]
 +\epsilon^2 u^T(Bu+h g).\quad}                               \tag{15}
$$
Indeed the scores are $1+\epsilon Bu/n$ and the column sums of $B$ are $n\mathbf1+qc$. The opposite ray uses $-u$ and hence the opposite extrema.

Nonpositivity of the first coefficient in every direction is equivalent to (13). Separate the convex hull of the active gradients as for (11), noting that now every selector is active. The condition is $B^T(p+hP_0^Tp)=(q-1)\mathbf1$, and $B$ is invertible. Equivalently the column sums of $P_0$ must be $((q-1)n r_i-1)/h$. This gives the necessary entrywise lower bound $r_i\ge1/((q-1)n)$ and all the transportation cuts. For any such selector the linear term is $-h\sum_{ij}(P_0)_{ij}[(Bu)_j-g_i]$. On a zero direction the quadratic term is exactly $u^T(I+hP_0)Bu$, since the selected heads minimize. Only those directions require this second-order sign for a ray test.

**PROVED · A local barrier.** If (13) is feasible with positive mass on every closed arc of a strong graph, the linear term is strictly negative for every nonzero tangent direction. Equality would make $Bu$ constant on each closed row by the holding entry, hence constant everywhere, forcing $u=0$. Compactness of the unit tangent sphere gives a strict local maximum. Thus these derivatives can certify strict local maximality **without balance** in the absence of the girth condition.

For an exact example take $d=5$, $n=qd+1$, $q=3,4$ and replace $0\to2$ in the interval by $0\to8$. The imbalance is $e_8-e_2$. The lab constructs the transport of (13) with every allowed mass at least $1/2000$ using denominators $486734000$ and $6067040574000$ respectively. There is a forbidden $q$-cycle by following the new arc with $q-1$ steps totaling $(q-1)d-2$. To make the relative imbalance arbitrarily small, substitute the same edited graph at every vertex of any tight interval of order $N$. The equalizers in each block are $p/N,r/N$, the degree is $(Nn-1)/q$, and $c$ is repeated. Write $s=((q-1)r-p)/h$. In each block retain fraction $1-\theta$ of the original coupling divided by $N$, with $0<\theta<1$. Distribute $\theta/N$ over exterior successor blocks uniformly, using the product $p\otimes s$ on each transition. The exterior in- and outdegrees agree, so both required marginals hold. This gives strict feasibility on the full support at every finite size. These controls retain short cycles.

### PROVED · A first-order rigidity theorem under finite substitution powers

There is a stronger conclusion when the first derivative is tested on a class closed under substitution. Suppose $\Pi=1$, $p,r>0$, and the graph is strong of order at least two. For a chosen head $j$ put
$$
 v=B^{-1}e_j-r_jp,\qquad x=p+\eta v .
$$
Then $\sum v=0$, and for small positive $\eta$, $x>0$. The scores are $1-\eta r_j$ except for an extra $\eta$ at $j$. Every closed row can avoid $j$, since the row at $j$ has another successor. Thus **simultaneously at all radii $k\ge1$**,
$$
 \boxed{\ J_{q,k}(x)=\eta[p_j-(q-1)r_j]+\eta^2 v_j.\ }           \tag{15a}
$$
If the linear coefficient is positive choose, for example, half the minimum of $1$, $\min_i p_i/(1+\|v\|_\infty)$ and $[p_j-(q-1)r_j]/(1+|v_j|)$. This is an explicit rational witness with an arbitrarily small positive rational rescaling of the step also allowed.

Let $D^{[b]}$ be the $b$-fold lexicographic power. Its equalizers are $p^{\otimes b}$ and $r^{\otimes b}$. Indeed at each substitution the block totals of each inner solution are one, and the exterior row equations apply unchanged. Strong connectivity persists by lifting exterior paths and using the inner paths. A mixed short cycle would project to a forbidden closed walk, so $q$-freeness also persists. The following conditions are equivalent on the seed.

1. $p=r$.
2. The right equalizer of the power is a strict local maximum of the probability-simplex functional on every finite power, for every radius $k\ge1$.
3. At every power the right derivative is nonpositive on all the single-head directions (15a), even allowing a different radius at each size.

For $1\Rightarrow2$, on each power send a small strictly positive circulation through every arc, obtained by summing one cycle per arc and rescaling. Add holding mass to give both marginals $p^{\otimes b}$. This is a selector of (13). The strict first-variation proof applies to general $p$ as well, since the linear loss is $-h\sum p_i(P_0)_{ij}[(Bv)_j-\min_{\ell\in S_i^{(k)}}(Bv)_\ell]$ summed over both indices. Equality forces constancy along all arcs. The implication $2\Rightarrow3$ is immediate. If $p\ne r$, choose $j$ with $r_j/p_j<1$. Some finite $b$ has $(q-1)(r_j/p_j)^b<1$. Now (15a) at the repeated head contradicts 3. This is a finite obstruction even if the original graph had a strictly negative derivative in every nonzero tangent direction.

There is a distributional strengthening. Let $\omega=\sum_i\sqrt{p_ir_i}<1$ by strict Cauchy–Schwarz when $p\ne r$. For any $a>0$,
$$
 p^{\otimes b}\{r^{\otimes b}/p^{\otimes b}\ge a\}
       \le \omega^b/\sqrt a .                                   \tag{15b}
$$
Sum the geometric mean on that set. Thus an arbitrarily large fraction of the right mass can have *arbitrarily small* left-to-right price ratio. No asymptotic inequality is required. For an entirely rational choice of depth one can use $1-\omega=\frac12\sum(\sqrt p_i-\sqrt r_i)^2\ge\sum(p_i-r_i)^2/8$.

**PROVED · Prime, nearly regular version conditional on CH failure.** For any $\epsilon,\xi,a>0$, a failure of CH at the cutoff would supply arbitrarily large strong prime $q$-free tight uniform graphs with $|c_i|<\epsilon d$, $r>0$ and
$$
                  nr_j<a\quad\text{on more than }(1-\xi)n
                  \text{ vertices}.                             \tag{15c}
$$
They can still admit a simultaneous regular family of safe insertions of positive linear degree. In particular for $a<1/(q-1)$ almost every head supplies a separate ascent direction for **every** minimum radius. The small-price majority replaces the marked majority of Theorem D, whose marks have $nr_j=1$.

To prove this, start from [Turn 2, Theorem D](dag_turn2.md) with tolerance $\epsilon/2$. Nonzero imbalance follows from one of its marks, so $p\ne r$. Use (15b) with threshold $a/2$ and a finite power. Relative imbalance stays below $\epsilon/2$ because substitution of two uniform tight graphs gives $d'=n_2d_1+d_2$, $c'_{ij}=n_2c_i^{(1)}+c_j^{(2)}$, where $n_2$ is the inner order. Within each innermost copy the same positive-degree regular family of simultaneous additions is available. Denote the power's order by $N$, its adjacency by $A_0$, and this extra adjacency by $E_0$ of degree $\ell>0$ in both directions.

For a sufficiently small rational $\tau=N/(qL+1)>0$, with integer $L$, take
$$
 \alpha=(1+q\tau\ell/N)^{-1},\qquad
 C=\alpha(I+qA_0+q\tau E_0).
$$
This has row sum $N$, is invertible for small $\tau$, and $y=C^{-T}\mathbf1$ is positive and preserves all strict ratio bounds $Ny_j<a$ on the designated types, by continuity at zero. All densities $\alpha,\alpha\tau$ have denominators coprime to $q$ and are strictly between zero and one. Its support off the diagonal is $q$-free. Give every type the same arbitrarily large size $m\equiv1\bmod q$ clearing both denominators. Use density $\alpha$ on the old pairs and $\alpha\tau$ on the extra pairs by the cyclic biregular construction of Theorem D. Use internal step width $(\alpha m-1)/q$, integral since $\alpha\equiv1\bmod q$ in $\mathbb Z_{(q)}$. The order is $Nm$, the common outdegree $(Nm-1)/q$, and the imbalance is $m\alpha c_i$ on type $i$, where $c_i$ is that of the power. The left weight is $y_i/m$. Thus the degree tolerance and (15c) hold. The strong internal intervals, strictly partial incidence on all supported pairs and strong exterior give primeness by the module proof of Theorem D. The unused internal widths admit a regular safe extension of degree $(1-\alpha)m/q$. This proves the claim.

**PROVED · Exact separation on forbidden controls.** In the two edited interval examples above, $\min nr_i$ is respectively $128680/243367$ and $185952809/433360041$. Both exceed $1/(q-1)$, but their squares are smaller than that threshold. The lab verifies (15a) with positive value at orders 256 and 441, including the exact inverse column and the new minima, and checks the perturbed type equations with the extra step 6 in the inner graph. These examples contain short cycles. They test the algebra and do not furnish admissible failures.

**OPEN.** On the $q$-free class it would therefore suffice to give **any** size-independent positive lower bound on $\sum_i\min(1/n,r_i)$ on strong prime nearly regular tight inputs at fixed degree tolerance. Indeed (15c) makes this overlap less than $a+\xi$. Even a bound keeping a fixed positive fraction of heads above a fixed positive multiple of $1/n$ would suffice. No such bound is proved here. On the full substitution-closed tight class, universal first-order stationarity already forces exact balance, just as the global energies do on an individual tight input.

## 5. PROVED · Two-sided mass coordinates and the skew obstruction

Use $X=\operatorname{diag}p$, $Y=\operatorname{diag}r$, $R=BX$, $z=(hI+qF)p$, $z^\star=(hI+qF)r$, $N=\operatorname{diag}z-hR$, $D=z-h\mathbf1$, $\delta=q(\Pi-1)$. Assume $p,r>0$. The opposite orientation uses stars. The two-sided form of [Turn 7, §5](dag_turn7_dagt.md) is
$$
 \mathcal L[u,v]=\sum_i r_i z_i^\star u_i^2+\sum_i p_i z_i v_i^2
                       -2h\,u^TYBXv.
$$
Set $G_p=\operatorname{diag}(Fp/p)$, $G_r=\operatorname{diag}(Fr/r)$, $\bar G=(G_r+G_p)/2$, $E=(G_r-G_p)/2$, $S=A+A^T$, $K_a=A-A^T$. Directly,
$$
 \begin{aligned}
 v^TXNv&=q(Xv)^T(G_p-h S/2)(Xv)\\
 &=\frac h2\sum_{ij}p_iR_{ij}(v_i-v_j)^2+
                 \sum_i p_i(qD_i-h\delta)v_i^2/2,\\
 hJ_{q,k}(Xv)+v^TXNv
 &=\sum_i p_i z_i v_i^2+h^2(Xv)^Tm^{(k)}-h(q-1)(p^Tv)^2
                     \quad(v\ge0).
 \end{aligned}                                                \tag{16}
$$
The second line uses $(p^TR)_i=p_i(1+\delta-D_i)$. The last line cancels the arc energy exactly. The minimum term remains, so positivity of A2 alone does not sign the displayed right side.

Write $Yu=s+t$, $Xv=s-t$. The unscaled mass form is $h\|Yu-Xv\|^2+q[(Yu)^TG_r(Yu)+(Xv)^TG_p(Xv)-2h(Yu)^TA(Xv)]$. Hence
$$
 \frac{\mathcal L[u,v]}{2q}=s^TQ s+2t^TCs+t^TH_b t,\quad
 Q=\bar G-hS/2,\quad C=E-hK_a/2,\quad
 H_b=\bar G+hS/2+(2h/q)I .                                    \tag{17}
$$
The separate A2 forms in these coordinates have matrices $Q-E$ and $Q+E$. If $Q\succeq0$, then $t^TH_b t\ge |t|^TQ|t|+(2h/q)\|t\|^2$. Consequently
$$
 \boxed{\quad\mathcal L\succeq0\ \Longleftrightarrow\
 Q\succeq0\quad\text{and}\quad Q-C^TH_b^{-1}C\succeq0.\quad}   \tag{18}
$$
Restrict to $t=0$ for necessity of the first sign, then complete the square. Positivity of the average A2 form leaves a specific skew cost. It is not permissible to suppress it.

On $i\to j$ the tensor gives
$$
 (C^TC)_{ij}=-\tfrac h2(E_{ii}-E_{jj})
  +\tfrac{h^2}4[(AA^T+A^TA)_{ij}-(A^2)_{ij}] .                \tag{19}
$$
Expansion uses $(A^2)_{ji}=0$. The common-head and common-tail terms enter with the opposite sign from the shortcut multiplicity. A sufficient bound after $Q\succeq0$ is $s^TQs\ge(q/2h)\|Cs\|^2$ for $s\ge0$, since $H_b\succeq(2h/q)I$ and a negative witness for $\mathcal L$ can be replaced by absolute values in its original coordinates. This sufficient relaxation can itself lose substantial information.

**BARRIER / KILLED.** On the directed $C_4$ at three, $p=r=\mathbf1/4$, $Q=I-S/2$, $C=-K_a/2$. Take $s=(2,1,0,1)$, a constant plus a first Fourier mode. Then $s^TQs=2$ and $\|Cs\|^2=2$, so the proposed sufficient lower bound would require $2\ge3$. The exact two-sided form is a Dirichlet sum with zero potential here. Rectangle exclusion and the crude spectral floor of $H_b$ do not suffice for that bound.

**PROVED · Rectangle interpretation.** With $W_b=YBX$ the two margins are $r,p$. For $E_i=\{i\}\cup I_i$, $C_j=\{j\}\cup O_j$, inclusion–exclusion gives
$$
 z_i+z_j^\star=q\Pi-2+(q-1)(p_i+r_j)
          +q W_b(C_j^c,E_i^c)-q W_b(C_j,E_i).
$$
If $i\leadsto j$ has length $1$ through $q-3$, the last mass is zero. At $i=j$ it equals $r_ip_i$. At three the off-diagonal arc version is unavailable since the rectangle could complete a four-cycle. In particular (19) is a usable entrywise exclusion, while (18) needs the entire inverse on the skew component.

**OPEN.** I find no general bound on this inverse cost from the remaining tensor constraints. On the tight uniform class, $\mathcal L[\mathbf1,\mathbf1]=2\Pi\delta=0$, so positive semidefiniteness forces $D=D^\star=0$. The same argument on (16) forces $D=0$ from A2. For $\Pi=1$, these are equivalent to $p=r$. Equations (13)–(15) have a different equality condition.


## 6. PROVED · A finite positivity theorem for repeated cycle substitution

Let a seed have positive left and right equalizers of total $\Pi>1$. No girth assumption is needed for this theorem. Substitute it at zero of the directed $(q+1)$-cycle, with singleton blocks elsewhere, and repeat this operation $N$ times. It preserves $q$-freeness when present, since a mixed cycle projects to a nonempty closed walk in the exterior. We prove strict weighted A2 in **both** orientations, strict two-sided positivity, strict A1 and sharp A3 beyond an explicit finite depth. The theorem does not propagate a sign **back** to the seed.

### Unnormalized conservation and dissipation

Take units $Bw=t\mathbf1$, $\sum w=t+d$ with $t,d>0$, and the left solution at the same scale. Write
$$
 D^0=(hI+qF)w-ht\mathbf1,\qquad
 \mathcal F=B\operatorname{diag}(w)D^0,\qquad V=\sum_i w_i(D_i^0)^2 .
$$
Stars reverse the arcs. We have $w^TD^0=q(t+d)d$. Put
$$
 m=q+1,\quad a=(-q)^m,\quad \kappa=\frac{ma}{a-1},\qquad
 \lambda_j=\frac{a-(-q)^{m-j}}{a-1}\quad(0\le j<m).
$$
The new masses are $x_0=t+d$, $x_j=t+\lambda_jd$ for $j>0$. The internal closed scores are $y_j=t+\lambda_jd$ including $j=0$, since $\lambda_0=0$. Direct substitution gives $y_j+qx_{j+1}=t'$ cyclically, and summation gives
$$
             t'=mt+\kappa d,\qquad d'=d/m.                       \tag{20}
$$
Old vertex masses are unchanged. For the left solution reflect the singleton indices. Define
$$
 a_j=h\lambda_j-\sum_{s=1}^h\lambda_{j+s},\qquad U=-a_0=\sum_{s=1}^h\lambda_s
$$
with cyclic indices. The old deviations increase by $-Ud$, and the new singleton deviations are $a_jd$. Indeed a block's external height contribution after adjusting its baseline is $h(y_j-t')+q\sum_{s=2}^{m-2}x_{j+s}$, giving the formula by the row equations.

The relation $\lambda_j+q\lambda_{j+1}=\kappa-q[j=q]$ gives $a_1=U/q$, $a_2=-U/q^2$ and $a_{j+1}=1-a_j/q$ for $2\le j<q$. For $j>0$ we have $0<\lambda_j\le1+2/q$ from the geometric formula, hence $0<U<q$. Among the singleton coefficients only $a_2$ is negative, the positive sum is $(1+q^{-2})U$, and the maximum is at most $1+q^{-2}$. More explicitly, $a_1=U/q<1$, $a_3=1+U/q^3$ and all later positive coefficients are below one. Consequently
$$
 \sum_{j>0}a_j^2\le (1+q^{-2})U+(U/q^3)(1+q^{-2})+U^2/q^4
 \le (1+q^{-2})^2 U ,
$$
where $2/q+1/q^3\le1$. Expanding the squares gives
$$
 V'-V=\left(-2qU+U^2+\sum_{j>0}a_j^2\right)td^2+
       \left(-2qU+U^2+\sum_{j>0}\lambda_j a_j^2\right)d^3<0 .    \tag{21}
$$
Indeed $(1+2/q)(1+q^{-2})^2<q$ for $q\ge3$. The same holds for $V^\star$. Two individual quantities are invariant on each old row,
$$
 \boxed{\quad D_i^0-\frac{Ud}{1-m^{-1}},\qquad
 \mathcal F_i+\frac{U\lambda_1d^2}{1-m^{-2}}.\quad}              \tag{22}
$$
The latter follows from $-tUd+qx_1a_1d=U\lambda_1d^2$. These extend the single-cycle laws of [Turn 7, (1)](dag_turn7_dagt.md) to every cutoff.

### A uniform Dirichlet estimate at the outermost cycle

Write $\gamma=h/(16m^3)$. At depth $N\ge2$, normalize by $t_N$. In the outermost step the input has $d_{\rm in}/t_{\rm in}\le1/(m\kappa)$ by (20). Every normalized block mass on either side is at least $1/(2m)$, since $t_N/t_{\rm in}\le m+1/m$, and the inner equalizer totals $\Pi_i$ are at most 2. The final total $\Pi$ is less than 2.

Here and below conditional means and variances use masses within their own block, divided by the block total. For the two-sided Dirichlet form $h\sum W_{b,ij}(u_i-v_j)^2$, form the $2m$ group means $U_i,V_i$ under the conditional $r,p$ masses respectively. The diagonal block coupling has mass $x_i^\star x_i/\Pi_i$ in normalized units, with these conditional marginals, by the inner equalizer equations. Its contribution controls the squared difference of means by Jensen. Each next-block coupling is a product with mass $qx_i^\star x_{i+1}$. It contributes the squared mean difference and both conditional variances. These edges on means form an undirected cycle of length $2m$. Hence the form is at least
$$
 \frac h{8m^2}\sum_{\rm cycle}(\Delta{\rm mean})^2+
 \frac{hq}{4m^2}\sum_{\rm groups}{\rm Var}.
$$
Let $c$ be the common weighted mean and $Y_0=\sum r_i(u_i-c)^2+\sum p_i(v_i-c)^2$. The variance of group means equals the double sum of pairwise squared differences weighted by group masses and divided by twice the total mass. Each difference is bounded in square by $m$ times the sum of cycle squares along all edges, by a shortest route and Cauchy–Schwarz. Since $2\Pi<4$ and each group has mass at most 2, $Y_0$ is at most $2m$ times the cycle sum plus twice the sum of conditional variances. Thus the Dirichlet form dominates $\gamma Y_0$.

For the one-sided form $\tfrac h2\sum p_iR_{ij}(v_i-v_j)^2$ discard the inner blocks and use the $m$-cycle of product blocks, each with mass at least $q/(4m^2)$. Its mean-square coefficient is at least $hq/(8m^2)$, and each variance is counted twice. The same $\gamma$ works with the one-sided mean and variance. Reflection gives the starred estimate.

### Explicit depth and conclusion

**PROVED.** With $t,d$ the **initial** units, it suffices that $N\ge2$ and
$$
 m^N>\max\left\{\frac{4q^2(t+d)}{\gamma t},
                  \frac{q^3(t+d)^3}{\gamma d\,t^2}\right\}.       \tag{23}
$$
Indeed $t_N\ge m^Nt$, $d_N=d/m^N$, $\delta=qd_N/t_N$. Initially $|D_i^0|\le q(t+d)$ by the height formula. At subsequent births the absolute deviation is at most $2d$, and cumulative shifts have size at most $Ud/(1-1/m)$. Hence both normalized deviations are bounded by $3q(t+d)/t_N$. By (21) the combined normalized second moment satisfies
$$
 \mathcal V=\frac{V_N+V_N^\star}{t_N^3}
 \le\frac{2q^2(t+d)^3}{t_N^3},\qquad q^2\mathcal V<2\gamma\delta .
$$
The first threshold in (23) bounds the absolute potentials $D,D^\star,(qD-h\delta)/2,(qD^\star-h\delta)/2$ by $\gamma/2$, using $\delta\le qd/t_N$. Expand about the respective means, use $\sum pD=\sum rD^\star=\Pi\delta$ and Cauchy–Schwarz on the mixed terms. We get
$$
 \begin{aligned}
 \mathcal L[u,v]&\ge 2\Pi\delta c^2-2|c|\sqrt{\mathcal V Y_0}+\gamma Y_0/2,\\
 v^TXNv&\ge\Pi\delta c^2-q|c|\sqrt{\mathcal V Y_0}+\gamma Y_0/2 .
 \end{aligned}                                                  \tag{24}
$$
In the second inequality the constant part of the potential has zero mixed term by centering. Both lower bounds are positive definite by the second-moment inequality. This proves both energy laws and their scalar Green consequences on every nonempty boundary. Indeed use the extension equal to one there and harmonic on the high interior, so the interior rows vanish in the quadratic form.

For $T=h\operatorname{diag}(1/z)R$, a Perron vector gives $v^TXNv=(1-\rho(T))\sum p_i z_i v_i^2$, proving strict A1. Also $z\ge h/2$ and
$$
 h\sum p_i/z_i=\Pi-\Pi\delta/h+\sum p_iD_i^2/(h z_i)<1,
$$
since $\Pi=1+\delta/q$, the remainder is at most $2\mathcal V/h^2<4\gamma\delta/(q^2h^2)$, and $1/h-1/q=2/(qh)$. This proves strict sharp A3, likewise in reverse.

**PROVED · The deep control.** For the 3,578-layer core of [Turn 7, §2](dag_turn7_dagt.md), $q=3$, $1\le t<8^{3578}$, $1/3500\le d<1/2900$, and $\gamma=1/1024$. The second threshold is below $27\cdot8\cdot1024\cdot3500\cdot8^{3578}<4^{6000}$ and the first is smaller than $8\cdot9\cdot1024$. Thus **the full two-sided matrix is positive definite** on the 9,578-layer construction, including the joint Schur sign. This supplies an analytic certificate independent of forming the matrix. Turn 7's direct third-step bound on that construction is separate.


### PROVED · The exact third-step limit at a persistent label

With the same seed and units, define $C=R\operatorname{diag}(h/z)$, $b=C\mathbf1-\mathbf1$. Then
$$
 z_i(T^3(1/z))_i-1=[(I+C+C^2)b]_i .
$$
For a fixed seed label $i$ the following limit is an exact test for strict eventual failure or strict eventual success **at that label** when the bracket is nonzero,
$$
 \boxed{\displaystyle
 \lim_{N\to\infty} t_N^2\{z_i(T^3(1/z))_i-1\}
 =-\frac1h\left[
  \mathcal F_{i,0}+\frac{U\lambda_1d^2}{1-m^{-2}}+
  \frac{q^3}{m^2-1}\left(td+\frac{\kappa d^2}{m(1-m^{-2})}\right)
 \right].}                                                       \tag{25}
$$
This is a diagnostic, not a passage to a non-strict CH conclusion by a limiting argument.

To prove it put $Z^0=ht_N\mathbf1+D^0$. The reciprocal identity gives
$$
 t_N^2 b=-\mathcal F/h+B\operatorname{diag}(w)
                     ((D^0)^2/(hZ^0)).
$$
The last term has sup norm at most $qV_N/(h\min Z^0)$, tending to zero by (21) and the bounded unnormalized deviations. Also $t_jd_j=td+\kappa\sum_{\ell<j}d_\ell^2/m$ tends to the inner parenthesis of (25), denoted by $D_\infty$.

At the wrap from depth $j$ to $j+1$, the new labels 1 and 2 have respective birth prices
$$
 U(\lambda_1-\lambda_2)d_j^2/q,\qquad
 qt_jd_j+(\lambda_2a_2+q\lambda_3a_3)d_j^2 .
$$
These follow by multiplying the two rows and using the recurrence for $a_j$. Later increments total at most $U\lambda_1d_{j+1}^2/(1-m^{-2})$. Thus uniformly over later depths, prices of late labels 1 tend to zero and prices of late labels 2 tend to $qD_\infty$. Every other birth price is bounded as well. For the last singleton use $\sum wD^0=q(t_j+d_j)d_j$ on its successor block, and for other singletons use the explicit coefficients. The old prices are bounded by (22). Consequently replacing $C$ by $R$ in the one- and two-step averages of $\mathcal F$ costs $o(1)$, since $h/z\to1$ uniformly.

From $i$ the first step reaches only seed vertices and labels 1. Each fixed finite collection has probability $O(1/t_N)$, so the first average vanishes. From a label 1 the second step can reach itself, later labels 1, or the same layer's label 2. All contributions except the last again tend to zero. The probability of that last case is
$$
 \sum_{j=0}^{N-1}\frac{q^2(t_j+\lambda_1d_j)(t_j+\lambda_2d_j)}{t_N^2}
 \ \longrightarrow\ \sum_{\ell\ge1}q^2m^{-2\ell}=\frac{q^2}{m^2-1}.
$$
For fixed $\ell=N-j$ the ratios converge by (20), and $t_j+\lambda_s d_j\le t_{j+1}$ bounds the tail by a geometric series. This proves (25), including the extra positive term inside the bracket from the second average.

**OPEN.** Strict negativity of the bracket on a $q$-free seed would refute the universal third-step law. The proof of (24) does not control this row quantity. No such seed was certified here, and the limit makes no assertion in a zero case.


## 7. PROVED · Global adjugate transport and the exact content of Theorem S

### A common capacity budget for all arcs and paths

Let $\sigma=\operatorname{sgn}\det B$, $Q_0=|\det B|$, $U_0=Q_0B^{-1}$, $a=Q_0p$, $b_0=Q_0r$, $d_K=Q_0(1-\Pi)$, $Z_K=\sigma\operatorname{adj}K$. All are integral by the determinant lemma and the adjugate formula, including
$$
 \begin{aligned}
 Q_0 Z_K&=d_K U_0+a b_0^T,\qquad KZ_K=Z_KK=d_KI,\\
 BZ_K&=d_KI+\mathbf1 b_0^T,\qquad Z_K B=d_KI+a\mathbf1^T,\qquad
 BZ_KB=d_KB+Q_0J .
 \end{aligned}                                                  \tag{26}
$$
These are [Turn 7, (17)](dag_turn7_dagt.md) and one multiplication. They hold at singularity too. For the inequalities below assume a first strict failure, so $d_K>0$, $Z_K=d_KH\ge0$. Its row and column sums are $a,b_0$.

For $1\le s\le q-1$ put $M_s=BA^sB=A^s+2qA^{s+1}+q^2A^{s+2}$ and $N_s=\mathbf1^TA^s\mathbf1$. With entrywise absolute value we have
$$
 \boxed{\quad
 \operatorname{tr}(M_sU_0)=0,\quad
 \operatorname{tr}(M_s Z_K)=Q_0 N_s,\quad
 \sum_{i\leadsto j,\ |{\rm path}|=s}{\rm TV}_{ij}
   =\frac{d_K}{2Q_0^2}\operatorname{tr}(M_s|U_0|).
 \quad}                                                        \tag{27}
$$
Paths count with multiplicity. The first two equalities use cyclic trace, (26), $BU_0=Q_0I$ and $\operatorname{tr}(A^sB)=0$ by girth. For the third take, for each such path,
$$
 C_{kl}=B_{jk}(Z_K)_{kl}B_{li},\quad
 \alpha_k=B_{jk}a_k,\quad\beta_l=(b_0)_lB_{li}.
$$
The margins are $\alpha,\beta$ of total $Q_0$, since $B_{ji}=0$. Define $\mathrm{TV}_{ij}$ to be the total variation distance of $C/Q_0$ from $\alpha\beta^T/Q_0^2$. Then $Q_0 C-\alpha\beta^T$ has cells $d_K B_{jk}(U_0)_{kl}B_{li}$. The multiplicity of each absolute entry is $(M_s)_{lk}$ after summation, proving (27). In particular the positive and negative parts of $U_0$ have identical cost for each $M_s$. For the gap contraction, whenever $1\le s\le q-1$,
$$
 \operatorname{tr}(A^s F)=N_s-\operatorname{tr}(A^sA^T)
$$
by the same girth identities. Also $\operatorname{tr}(FZ_K)=Q_0\Pi-\operatorname{tr} Z_K-\operatorname{tr}(AZ_K)-\operatorname{tr}(A^TZ_K)$, so one cannot replace the shortcut term by a return count.

Let $\|u\|_2^2=\sum u_i^2$. Each cell of a probability coupling of margins $u,v$ is at most $\min(u_k,v_l)$. Its overlap with the product in that cell is at least the coupling cell times $\max(u_k,v_l)$. Summing gives
$$
 2Q_0^2\sum {\rm TV}_{ij}
 \le 2\sum_{i\leadsto j}
       (Q_0^2-\max\{\|\alpha\|_2^2,\|\beta\|_2^2\}).
$$
At $s=1$ the interior $k\in O_j,l\in I_i$ has a forced three-step path $l\to i\to j\to k$. Thus $(U_0)_{kl}$ is divisible by $q^{q-2}$, with quotient congruent to $\sigma(-1)^{q-2}(A^{q-2})_{kl}$ modulo $q$. This follows by truncating $Q_0\sum_{u\ge0}(-qA)^u$ modulo $q^{q-1}$, since shorter returns vanish. Writing $[u]_{\pm q}$ for distance to $q\mathbb Z$, we obtain the coupled budget
$$
 \boxed{\quad
 d_K q^q\sum_{i\to j}\sum_{k\in O_j,l\in I_i}[(A^{q-2})_{kl}]_{\pm q}
 \ \le\ d_K\operatorname{tr}(M_1|U_0|)
 \ \le\ 2\sum_{i\to j}(Q_0^2-\max\{\|\alpha\|_2^2,\|\beta\|_2^2\}).
 \quad}                                                        \tag{28}
$$
At three the first sum is exactly $\operatorname{tr}A^4$, counting each directed square four times. The omitted border digits from Turn 7 can only increase the lower bound.

### PROVED · One shared residual transportation problem

There is a common linear relaxation stronger in its bookkeeping than independent residue tables. Choose $L=q^b$ with $b\ge1$. Compute the least nonnegative residue matrix $Z^0$ of $Z_K$ modulo $L$ from (26), using $Q_0^{-1}$ modulo $L$ and the truncated inverse series. Write
$$
 u=(a-Z^0\mathbf1)/L,\quad v=(b_0-(Z^0)^T\mathbf1)/L,\qquad
 f_s=(Q_0 N_s-\operatorname{tr}(M_s Z^0))/L .
$$
These are integral. Nonnegativity of $Z_K$ requires $u,v\ge0$ and a **single** nonnegative integer table $Y_0$ with those margins and costs $\operatorname{tr}(M_sY_0)=f_s$ for all $s$, namely $(Z_K-Z^0)/L$. Even relaxing integrality, feasibility is equivalent to all tests
$$
 \alpha^Tu+\beta^Tv+\sum_s\theta_s f_s\ge0
 \quad\text{whenever}\quad
 \alpha_k+\beta_l+\sum_s\theta_s(M_s)_{lk}\ge0\quad\forall k,l .
                                                                    \tag{29}
$$
This follows by separating the target vector from the finitely generated cone of the individual cell columns. Arbitrary signed path multipliers are allowed. Keeping instead all individual equations $(BY_0B)_{ji}=(Q_0-(BZ^0B)_{ji})/L$ for forbidden pairs gives the analogous finer test. For a nonnegative **integer** residual table with the latter equations, its induced local tables have the required totals. To enforce their individual margins one must also keep the appropriate rows of $Z_KB$ and $BZ_K$ from (26). Enforcing both entire matrix equations recovers the unique candidate $Z_K$.

**BARRIER.** This is a shared capacity and cost obstruction. It does not force a contradiction uniformly in $Q_0$. In particular an unweighted count of squares on the left of (28) has no bound here that overcomes the determinant scale on the right. The linear relaxation (29) is not asserted integral.

### PROVED · Exact slack factorization of Turn 6 (101)

Specialize to three. Fix the full deletion setup of [Turn 6, Theorem S](dag_turn6.md) at $k$. Write $I=I_k$, $O=O_k$, $Z=F_k$ and let the replacement graph on $R$ have hits $H_j\subseteq Z$, exiting to $k$ and $O\setminus N(H_j)$ with $N(H_j)=\{u\in O:O_u\cap H_j\ne\varnothing\}$. The kept graph is induced on $E=\{k\}\cup O\cup Z$. For a probability $\rho$ on the new graph with $\beta=\rho(R)>0$ put
$$
 \alpha=\rho_Z/\beta,\quad\pi=\rho_R/\beta,\qquad
 s=\max\{\rho_k/(3\beta),\ \max_{j\in R}(\alpha(H_j)+(B_R^T\pi)_j/3-1)\}.
$$
Use the following linear functional of old masses $w$,
$$
 f^Tw=\sum_{v\in Z}\alpha_v w(O_v\cap I)
       +\sum_{j\in R}\pi_j w(N(H_j))-(1+s)w(I)-2w_k/3 .
$$
This is precisely the left side of (101). Let $\ell=\mathbf1-B_{\rm new}^T\rho$ be the new column slack, and let $\rho_E$ be padded by zero on the deleted coordinates. Define
$$
 c=e_k/3+\rho_E/(3\beta),\qquad
 e_i=\begin{cases}
       \ell_i/(3\beta),&i\in E,\\
       \min_{j\in R\cup\{k\}}\ell_j/(3\beta),&i\in I .
     \end{cases}
$$
Then, without a sign hypothesis on the slack,
$$
 \boxed{\qquad f=K^Tc+e,\qquad Z_K^Tf=d_Kc+Z_K^Te .\qquad}       \tag{30}
$$
For a direct proof note $3\beta c=\beta e_k+\rho_E$ has total one. On $E$, adding the slack to $3\beta K^Tc$ leaves $\beta B_{k,E}^T-(B_{\rm new})_{R,E}^T\rho_R$. These entries are $-2\beta$ at $k$, $3\beta\sum_{j:u\in N(H_j)}\pi_j$ on $O$, and zero on $Z$. On $I$ the entries of $3\beta K^Tc$ are $3\sum_{v\in Z:i\in O_v}\rho_v-1$, using triangle exclusion. The minimum new slack over $R\cup\{k\}$ is $1-3\beta(1+s)$ by the definition of $s$. This proves the first equality, and (26) proves the second.

Now stack any number of these price columns into $F_0=K^TC_0+E_0$ and reversed price columns into $F_1=KC_1+E_1$. Then
$$
 F_0^TZ_KF_1=d_K(C_0^TK C_1+C_0^TE_1+E_0^TC_1)+E_0^TZ_KE_1.     \tag{31}
$$
For valid smaller duals the last term is entrywise nonnegative at a first failure. After clearing rational price denominators on each side, its residue modulo three is exactly that of $\sigma E_0^T((1-n)I+J)E_1$ with correspondingly scaled $E_i$, by the cofactor identity at $B\equiv I$. No division by the defect modulo three is allowed.

**BARRIER.** Once the smaller duals and $Z_K\ge0$ are given, (101) in all columns is automatic from (30). Its surplus is the image of the explicit nonnegative slack. Taking both orientations, integer combinations or first digits of that very surplus cannot independently rule out those hypotheses. Any new contradiction by this route must constrain the existence or size of the slacks or the common matrix itself. Theorem S retains its force when a particular replacement makes the necessary prices impossible.


## 8. PROVED · Finite certificates and limits of the search

Run [the lab](dag_turn8_dagt_lab.py) in this directory with

~~~sh
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn8_dagt_lab.py
~~~

**PROVED · Certificate protocol.** All graph inputs are checked for the relevant girth on replay. Floating point guides the search, including eigenvector proposals, LP bases, projected active-row ascent and the constrained quadratic search with variables $(x,m)$ and inequalities $m_i\le(Bx)_j$. Retained simplex proposals are rounded to nonnegative integers at scale $10^8$ and normalized by their actual sum. The scores and minima are then recomputed exactly. A positive Gram obstruction uses an integer matrix of signed columns and the minimum over **all** allowed heads in each row. Existence of an orthant selector is recorded only after checking a rational stochastic matrix and the positive-part inequalities of (5). Price tests use rational state probabilities or the exact $p=r$ construction. Numerical failure to find a certificate has no mathematical sign.

For A2 use $D_2=XN+N^TX$ and a positive rational $w$ with $D_2w>0$. Since the off-diagonals are nonpositive, the same scaled square identity as in §1 with reversed signs proves positive definiteness. The reported margin is $\min_i(D_2w)_i/((D_2)_{ii}w_i)$, **not an eigenvalue**. On flat tight controls the constant row sums are checked to vanish. For A1 use the maximum ratio $(Tw)_i/w_i$. For $\mathcal L$ use the analogous bound on the nonnegative product
$$
 h^2\operatorname{diag}(1/z^\star)BX\operatorname{diag}(1/z)B^TY .
$$
This product is diagonally similar to the Gram matrix of the normalized two-sided operator by scaling the two diagonal blocks of $\mathcal L$ to identity. The bound therefore controls its **squared** norm. For any nonnegative matrix the upper ratio follows by diagonal scaling and the maximum row sum. The two scalar energies are evaluated by exact high-block solves with low boundary value one, checking the interior residual and the scalar identities. Chain runs use the full two-sided certificate instead of a second joint solve. Empty boundaries are omitted. Third-step and sharp A3 margins are $1-\max_i(C^3\mathbf1)_i$ and $1-h\sum p_i/z_i$ with $C$ from (25).

### Finite results

The named family consists of the 20 admissible inputs in [dag_controls.py](dag_controls.py) plus Best14, Prime10, the 19-vertex $\mathrm{base10}[1\gets S_5]$ and the 28-vertex $C_1(C_2(C))$ from Turn 7. It includes Mirror14, both three-cutoff order-31 inputs, nested substitutions and the binary-step controls. At each of three and four the graph search proposed 21,600 energy-directed mutations across five orders and six objectives, 2,580 substitution moves, and 6,300 joint graph/weight moves. The six objectives target the two energy matrices, joint Schur sign, third step, sharp A3 and A1. The substitution pool includes non-tight, independent and cyclic blocks, with up to three additional random block changes per proposal. The chains include repeated exterior widths 1, 2 and 3 to depth five and five different wraps of the 28-vertex control. Counts below are retained tests, not counts of isomorphism classes.

| Family | Graphs or retained states | Exact simplex tests | Exact zero values | Common NSD obstructions found |
|---|---:|---:|---:|---:|
| Named | 24 | 192 | 33 | 15 |
| Saturated skew primes, 3 | 112 | 112 | 0 | 63 |
| Substitutions, 3 | 92 | 92 | 0 | 53 |
| Joint search, 3 | 312 | 312 | 13 | — |
| Saturated skew primes, 4 | 90 | 90 | 0 | 90 |
| Substitutions, 4 | 74 | 74 | 1 | 71 |
| Joint search, 4 | 314 | 314 | 14 | — |

No positive variable-selector value occurred in these 1,186 simplex replays. The separate exact kills at $q\ge5$ are in §1. The named common NSD obstructions include Mirror14, Best14, both three-cutoff order-31 graphs, the crown substitution and the 28-vertex control. The orthant certificates cover Z31, Z31edit, Arc12, the edited two-block five-cycle, Inverse10, Shift10, SplitCrown18, the directed four-cycle, the width-two seven-cycle, the width-three order-13 interval at four, Z31binary, Z63extra, Best14 and the crown substitution. The state prices exclude positive **interior maxima** on all 24 named graphs. These three sets of tests have different quantifiers.

The following are **integer floors after multiplying exact margins by $10^{18}$**. The A2 column takes the smaller certified margin across the two orientations. For the two norm columns the margin is one minus the rational upper bound. The last two columns are the one-sided and joint scalar energies.

| Family | Third step | A2 | Two-sided squared norm margin | A1 | Sharp A3 | One-sided | Joint |
|---|---:|---:|---:|---:|---:|---:|---:|
| Named | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| Primes 3 | 166070612486359226 | 79790731702325696 | 162967900203753418 | 74378889476394671 | 52644222927419181 | 8110315606111098 | 20283589585951141 |
| Substitutions 3 | 258558774 | 520408317 | 945156999 | 472569896 | 315049465 | 472572961 | 945160055 |
| Chains 3, 20 inputs | 18944364 | 38648922 | 73505339 | 36752520 | 24501729 | 36752575 | implied |
| Primes 4 | 255621181977940504 | 103842551716158033 | 205976246279042396 | 103364434770605070 | 53083237368058142 | 2638130993500592 | 28441989168927169 |
| Substitutions 4 | 35438351 | 66352323 | 123835232 | 61917528 | 30958786 | 123835116 | 247670504 |
| Chains 4, 15 inputs | 831865 | 1142253 | 2910298 | 1455148 | 727574 | 2910296 | implied |

All 427 listed global replays passed. Seven named controls tied the third step. The respective numbers of empty one-sided boundaries in table order were 5, 46, 23, 0, 84, 20 and 0. The persistent-label bracket in (25) was checked strictly positive in both directions on the non-tight replays with $\Pi>1$. All five forbidden short-cycle controls have positive uniform $J_q$, negative third-step, A1 and sharp A3 margins, and negative scalar energies. Their constant vectors also violate A2 and $\mathcal L$ since $\Pi<1$.

The remaining assertions in the lab include the polynomial path witnesses, the matrix identity (6) and its longer-interval comparison, SCC failures at all tested radii, DAG checks, substitution costs, complementary supports of the short path with nonsingular state matrices, the edited tight examples and their powers, the mass-coordinate identities, the two-orientation cycle recurrences and the integer threshold comparison for the deep control. The adjugate checks include singular graphs, truncated series, costs at every length, arc digits, the square count and the simultaneous slack identity for a singleton replacement hitting all gaps at eligible roots. The slack identity is also tested with arbitrary prices, where the equality holds without a sign guarantee.

**OPEN · What remains.** The all-order problems for $J_3,J_4$ and the repaired multistep minimum are unresolved. The exact support alternative (12) still requires eliminating complementary state laws on arbitrary graphs. The two-sided question retains the inverse cost in (18), and (23) covers a family with positive starting excess. It cannot prove that every admissible seed has nonnegative excess. The small-price conclusion (15c) isolates a sufficient target that uses neither a finite transfer depth nor a fixed spectral selector. A proof of an overlap lower bound from the short-cycle exclusions is missing.

