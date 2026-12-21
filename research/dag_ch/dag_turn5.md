# Turn 5 · Ordered replacements at the first strict order

**OPEN.** I have not proved CH(3). The remaining obstruction in this approach is a blocked cut in a finite ordered list. A vertex-saving test gains the entire excess $\Lambda-1$. The largest-knot rule can be repaired without a dynamic program. Full equality is excluded at several distinguished roots. Iterating at the new source permits at most two consecutive successes. **BARRIER.** The universal FREE inequality is false, even with prime parent and prime deletion.

## 1. PROVED · A stronger threshold for Theorem L

Write $A$ for outgoing adjacency, $B=\mathrm{Id}+3A$, $K=B-\mathbf1\mathbf1^T$. A 3-free oriented graph has no directed triangle. Write $O_v,I_v,Z_v$ for successors, predecessors, and distinct nonneighbors. Use $x(S)=\sum_{v\in S}x_v$. By finite minimax on probability simplices
$$
 L(D)=\max_{x\in\Delta}\min_v(Bx)_v
     =\min_{y\in\Delta}\max_v(B^Ty)_v,\qquad
 \mathcal D(D)=\{y\in\Delta:B^Ty\le\mathbf1\}.
$$
A strict witness has $x\ge0,Kx>0$, equivalently $L(D)>1$ as an existence statement. Restrict a witness to its positive support, approximate large multiples by integers $w_i\equiv1\bmod3$ with bounded errors, and substitute the cyclic interval of order $w_i$ with steps $1,\ldots,(w_i-1)/3$ at each vertex, using complete arcs on old arcs. Three internal steps cannot wind around a block, and a mixed short cycle projects to a short closed walk. Every closed degree is $w_i+3w(O_i)>\sum w_i$. Conversely unit weights witness any ordinary failure.

Suppose $n$ is the least strict order and choose an $n$-vertex 3-free graph maximizing $L(D)=\Lambda=1+\eta>1$. Here are the relevant extremal facts.

* In any strict graph at order $n$ every strict witness is positive by restriction to its support. If $Kv\ge0$ and some $v_i<0$, add a positive multiple of $v$ to a strict witness until the first zero occurs, impossible. Apply this to both signs of kernel vectors and then to inverse columns. Thus $H=K^{-1}\ge0$. Normalizing $H\mathbf1$ and $H^T\mathbf1$ gives positive optimal laws $x,y$ with $Bx=B^Ty=L(D)\mathbf1$. Pairing with the opposite positive law forces every optimal score to be tight. The laws are unique since $B\equiv\mathrm{Id}\bmod3$. Reversal preserves the game value at this order.
* Any 3-free graph of order $n$ with scores all at least $\Lambda$ on a probability law has every score exactly $\Lambda$ by the preceding fact and maximality. In particular the maximizing graph is saturated. Each ordered gap has a reverse two-step path. A nontrivial proper module could be collapsed to its total mass. Smaller CH gives an internal row of score at most that mass, exterior contributions agree, and other scores are unchanged. The quotient is an induced representative graph. Thus the graph is prime.
* If $O_a\subseteq O_b$ for distinct vertices, merge them using their common exits and union of exterior predecessors. A short cycle lifts at the member hit by the entering arc. The merged score dominates the score of $a$ and all other scores weakly increase. This contradicts minimality. Reversal also excludes nested predecessor sets. Each $u\in I_k$ therefore has a predecessor outside $I_k$. This predecessor belongs to $Z_k$ by orientation and triangle exclusion. Likewise every $o\in O_k$ hits $Z_k$.

The simultaneous laws of Turn 4 are available at every deletion $G=D-k$. Put $E=\mathbf1-e_k$, $S=E^THE$. Restrict $HE/S,H^TE/S$ to $G$, calling the restrictions $w,\sigma$ and the omitted entries $b_0,c_0$. All are positive since $\operatorname{adj}K\equiv\mathbf1\mathbf1^T-(n-1)\mathrm{Id}\bmod3$ has nonzero off-diagonal entries, by the adjugate of $\mathrm{Id}-\mathbf1\mathbf1^T$. Both restrictions sum to one. Multiplication by $K,K^T$ gives
$$
 3w(O_k)=3\sigma(I_k)=1,\qquad
 B_Gw=(1+S^{-1}+b_0)\mathbf1-3b_0\mathbf1_{I_k},\qquad
 B_G^T\sigma=(1+S^{-1}+c_0)\mathbf1-3c_0\mathbf1_{O_k}.
$$
These are generally different from the full optimal laws used below.

### The replacement

Fix $k$, abbreviate $O,Z,I=O_k,Z_k,I_k$ and $o,z,i=x(O),x(Z),x(I)$, $b=x_k$. For $\varnothing\ne T\subseteq I$ put
$$
 \begin{aligned}
 p&=x(T),\quad W=Z\cup(I\setminus T),\quad
 r_v=x(O_v\cap T),\quad R=\max_{v\in Z}r_v,\\
 h_v&=\max(0,r_v-(p-R)[v\in I\setminus T])\quad(v\in W),\\
 H_a&=\{v\in W:h_v>a\},\\
 C_a&=\{v\in O\cup W:v\notin H_0,\ O_v\cap H_a=\varnothing\},\\
 F(a)&=o-x(C_a),\qquad Q=p+2b/3,\qquad c(a,a')=F(a)+(a+2a')/3 .
 \end{aligned}                                                   \tag{79}
$$
Here $F=F_T^*$, $0<R\le p$ by noncontainment, and all $h_v\le R$. For $0=a_0<\cdots<a_d=R$ let $M=\max_j c(a_{j-1},a_j)$.

**Theorem M.** At every root in both orientations,
$$
 \boxed{d<|T|\ \Longrightarrow\ M>Q+\eta,\qquad
              d=|T|\ \Longrightarrow\ M\ge Q .}                \tag{80}
$$
At $d=|T|,M=Q$, one has $R=p$, all costs equal $Q$, and the positive demands are exactly $a_1,\ldots,a_d$. Every $r_v=a_j$ on $W$ has $|O_v\cap T|\equiv j\bmod3$.

**Proof.** Replace $T$ by a transitive tournament $s_1,\ldots,s_d$ with all forward arcs and weights $\ell_j=a_j-a_{j-1}$. Increase $x_k$ by $p-R$. At $s_j$ use exterior predecessors $H_{a_{j-1}}$ and exterior successors $\{k\}\cup C_{a_{j-1}}$. No successor points to a predecessor for that layer, using also $O_k=O$. No exterior vertex both hits and is hit by the new tournament. This excludes all mixed triangles. The total remains one. Each old vertex in $W$ points to new mass at least $h_v$ by rounding its demand up to the first partition point at or above it. Remaining predecessors of $k$ also gain $p-R$. All old scores are at least $\Lambda$ and $k$ gains $p-R$. Each new score is
$$
 \ell_j+3(R-a_j+b+p-R+x(C_{a_{j-1}}))
 =\Lambda+3(Q-c(a_{j-1},a_j)).
$$

If $d<|T|$, take a smaller-order CH dual $\rho$, and put $\beta=\sum_j\rho_{s_j}$. Column $k$ gives $\rho_k+3\beta\le1$. Averaging gives $1\ge\Lambda-3\beta(M-Q)$, so $M-Q\ge\eta$. Equality would require $\beta=1/3$ and $\rho_k=0$. All weights are positive, so equality in the average also forces $B_{\rm new}^T\rho=\mathbf1$. In rationals with denominator coprime to three the unique solution has all entries $1\bmod3$. This excludes $\rho_k=0$.

At equal order if $M\le Q$ every score equals $\Lambda$. Thus $R=p$, $h_v=r_v$, no positive demand is rounded up and every step is tight. If an interior partition point were missing, two consecutive new vertices would have identical exterior predecessor sets and hence nested predecessor sets. The last demand occurs by definition of $R$. Both old and new right laws divided by $\Lambda$ are $1\bmod3$ entrywise by the same matrix argument. Compare $r_v/\Lambda$ with the first $j$ new masses divided by $\Lambda$ to get the congruence.

## 2. PROVED · Exact greedy reachability and a compulsory blocked cut

**Theorem N.** List the knots $0=t_0<\dots<t_e=R$ consisting of zero and the distinct positive demands. Define $P(a)=F(a)+a/3$. Keep zero, every interior knot where $P$ is strictly below all preceding values, and $R$ as terminal point. For **any** cost bound $B_*$, move to the furthest retained knot $a'>a$ with $P(a)+2a'/3\le B_*$. This finds a path with the fewest steps if one exists and detects impossibility otherwise, even allowing real partitions.

**Proof.** Round interior points down to knots. The value of $F$ at each start is unchanged, costs cannot increase, and repetitions may be deleted. Replace each point other than $R$ by the earliest minimizer of $P$ on all knots up to that point. The new indices are nondecreasing, their $P$ values do not increase, and each endpoint weakly decreases. Delete repetitions again. This gives a path on the retained list. There $P$ decreases strictly at successive possible starts. A further start can therefore reach at least as far in one more step as an earlier start, unless it has already passed the intended endpoint. Induction shows that after any fixed number of steps greedy is at least as far as every competing path.

The optimum without a step bound is
$$
 \mathcal B=\max_{1\le j\le e}
       \left\{\min_{0\le l<j}P(t_l)+2t_j/3\right\}.             \tag{81}
$$
Each knot path crosses every indicated cut. Conversely walk the successive retained points. The start of each edge minimizes $P$ at all knots strictly before its endpoint. Thus (81) suffices. For bounded steps, the same greedy test applies at any candidate cost. Under (80) even raw greedy cannot hide a successful path of at most $|T|$ steps at $Q$, since that path would have to use every knot with each step tight. Skipping a knot from such a start would strictly increase its cost. This last observation depends on extremality.

### The full set

Set $T=I$. Every gap $v\in Z$ has a two-step path to $k$ and a two-step path from $k$. Thus $H_0=Z$ and
$$
 L_{ku}=\max_{v\in O_u\cap Z}x(O_v\cap I),\qquad
 F(a)=\sum_{u\in O}x_u[L_{ku}>a]\quad(0\le a\le R).              \tag{82}
$$
Every $L_{ku}>0$ and $R=\max_u L_{ku}$. Each interior record of $P$ requires a drop in $F$, so the number of steps after compression is at most $\#\{L_{ku}:u\in O\}\le\min(|O|,|Z|)$.

**Corollary N1.** At **every** root with $|I|>\min(|O|,|Z|)$ the full-set test must have a blocked cut even at $i+2b/3+\eta$. Such a root exists in each orientation. Indeed
$$
 \sum_k x_k|I_k|=\sum_v x(O_v)=(n\Lambda-1)/3>(n-1)/3 .
$$
A vertex of largest indegree has $3|I|>n-1$, which suffices. Any feasible path there would compress to fewer than $|I|$ steps, contradicting (80). This choice removes both the equality and excessive-step alternatives in the question.

Write $w_{ku}=x(I_k\cap I_u)$ and $g_{ku}=i-w_{ku}-L_{ku}\ge0$. Each $u\to v$ with $v\in Z$ forces $O_v\cap I$ to avoid $I_u$ by triangle exclusion. At a cut blocked at the raised threshold let $r=t_j$, $a=t_{j-1}$ before record pruning. Then
$$
 \begin{aligned}
 \min_{t_l<r}\{3F(t_l)+t_l\}+2r&>3i+2b+3\eta,\\
 x\{u\in O:w_{ku}+g_{ku}\le i-r\}=F(a)&>i-r+(2b+r-a)/3+\eta .
 \end{aligned}                                                  \tag{83}
$$
The second inequality tests the last preceding knot. It also holds with $g_{ku}$ dropped from the set on the left. Excluding the first inequality at one such root in either orientation would close CH(3).

### BARRIER · Raw greedy on Mirror14

Use the forward graph, root 13, $T=\{3,8,11,12\}$. In units of $1/4630537$ the knots, starting values of $F$ and $3Q$ are
$$
 (0,324915,348890,565500,673805),\quad
 (1139741,821676,821676,821676),\quad 4137553 .
$$
Raw greedy takes $348890$, then $565500$, then stalls. The first interior record $324915$ goes straight to $673805$ with second cost exactly $Q$. The first cost is strictly smaller. This is optimal since the only retained interior start is $324915$ and going directly from zero exceeds $Q$. Mirror14 has $\Lambda=4477292/4630537<1$, consistent with (80).

For $C_{3d+1}^{1,\ldots,d}$ with uniform mass $b$, the full set has demands $b,\ldots,db$ and $F(jb)=(d-j)b$ for $0\le j<d$. The sum $F(a)+a$ equals $i$ **at the knots**. Between knots it increases with slope one. Every starting knot has step budget exactly $b$, giving exactly $d$ steps.

## 3. PROVED · Eliminate the incoming weights entirely

The blocked cut has a version which holds simultaneously for arbitrary exterior weights. It optimizes both the chain weights and their order for a prescribed exterior. It also explains why changing the order alone cannot repair a failure of (81).

**Theorem O.** Let $E=U\sqcup V$ be a 3-free graph. Give its vertices weights $w\ge0$ of sum $1-s$ with $0<s<1$. Prescribe a target $\lambda>0$ and assume $(B_Ew)_u\ge\lambda$ on $U$. Put
$$
 h_v=(\lambda-(B_Ew)_v)_+/3\quad(v\in V),\quad
 L_u=\max(\{0\}\cup\{h_v:u\to v,\ v\in V\}),\quad
 R=\max_{v\in V} h_v>0 .
$$
Consider extensions by an ordered transitive tournament $s_1,\ldots,s_d,k$ of total mass $s$, with exterior incidence restricted to $V\to\{s_j\}$ and $\{s_j,k\}\to U$. Require the successors of each $v\in V$ among $s_1,\ldots,s_d$ to form a prefix, possibly empty. Keep the old edges and require 3-freeness. Write $C(a)=\{u\in U:L_u\le a\}$.

Among extensions with at most $d$ vertices before $k$, nonnegative weights and every score at least $\lambda$, existence is equivalent to
$$
 \begin{aligned}
 R&\le s,\qquad s-R+3w(U)\ge\lambda,\\
 a+2a'&\le 3s+3w(C(a))-\lambda
       \quad\text{on a path from }0\text{ to }R
       \text{ of at most }d\text{ steps}.                       \tag{84}
 \end{aligned}
$$
Thus one may use the record rule with starting function $a-3w(C(a))$ and endpoint cost $2a'$. Only $0,R$ and the distinct positive $L_u$ below $R$ are needed. Zero weight vertices in the test may be discarded.

**Proof.** In any such extension let $a,a'$ be the cumulative masses before and through an ordered vertex. Each $v$ needs at least $h_v$ of successor mass in the ordered vertices before $k$. Therefore each $v$ with $h_v>a$ must hit the current vertex, by the prefix condition. No $u$ pointing to such a $v$ can receive from this vertex. Its score is at most
$$
       a'-a+3(s-a'+w(C(a)))=3s+3w(C(a))-a-2a'.
$$
The total mass before $k$ is at least $R$, giving the first line of (84) from the maximal possible score of $k$. Stop when the cumulative mass first reaches $R$, lower that endpoint to $R$, and discard zero steps. This preserves the upper bounds. Conversely use masses $a'-a$, give $k$ the remaining $s-R$, let each $v$ hit its shortest sufficient prefix, and send each layer to all of $C(a)$ and $k$ to all of $U$. As in §1 the construction is 3-free and the bounds are attained. Rounding down to the jumps of $C$ and applying the record argument proves the last assertion.

**Application at the first order.** Take $E=O\cup Z$, $U=O,V=Z$ at a root of Corollary N1. Put $\lambda=1$ and consider **any positive** such $w$ with all $U$ scores strictly above one. The two scalar requirements in (84) and a path cannot all hold. Indeed every gap is hit from $O$ by saturation, so the largest demand is among the $L_u$. The number of layers needed is at most $\min(|O|,|Z|)$, giving order below $n$. A smaller graph admitting a positive law with all scores at least one and at least one strict is impossible. Pair with an ordinary CH dual, which is forced to price every column at one by positivity, hence has no zero entry by reduction modulo three as in §1. Delete a zero final vertex if necessary. If $R=0$, a single final vertex suffices when $s+3w(U)\ge1$, by the same reasoning.

For the original exterior law $x|_E$ the demands at $\lambda=1$ are $r_v-\eta/3>0$. Indeed deleting any one weight $x_j$ gives all surviving scores at least $\Lambda-3x_j$ on mass $1-x_j$, so $x_j\ge\eta/2$. Every $v\in Z$ hits $I$. The last-vertex constraint holds since $s=i+b$, $R\le i$ and $b+3o=\Lambda$. This gives a direct smaller-graph interpretation of the blocked cut. Taking other $w$ permits changing the demand order as well as the size of the steps.

### PROVED · Removing the prefix restriction

The following alternative involves discrete sets but **no prescribed ordering**. It is exact for arbitrary hits from $V$ into the chain. It permits a vertex to skip a layer and resume later. Choose $d$ positive masses $l_j$ and subsets $H_j\subseteq V$ in any order. Write
$$
 N(H)=\{u\in U:O_u\cap H\ne\varnothing\},\quad
 f_j=w(N(H_j)),\quad
 D_j=s+w(U)-\lambda/3-f_j+l_j/3 .
$$
Then an extension of the indicated type exists with these data exactly when
$$
 \begin{aligned}
 L&=\sum_j l_j\le s,\qquad s-L+3w(U)\ge\lambda,\\
 &\sum_{j:v\in H_j}l_j\ge h_v\quad(v\in V),\\
 &\sum_{j:D_j\le D}l_j\le D\qquad(D\in\{D_1,\ldots,D_d\}).       \tag{85}
 \end{aligned}
$$
In an extension with the specified hits, every allowable exterior exit may be installed. In fact all such exits lie in $U$ and avoid sending to that layer's incoming set, so no triangle is created. The layer finishing at cumulative mass $t$ has maximum score $l_j+3(s-t+w(U)-f_j)$, hence needs $t\le D_j$. All layers with deadline at most $D$ must fit by $D$. Conversely ordering by increasing $D_j$ realizes every deadline under the last inequality, including ties. The first two lines are precisely the final vertex and exterior constraints. This proves (85).

For prescribed order and subsets, (85) reduces to linear inequalities in $w,l$ by writing each cumulative sum in that order and imposing its deadline. In the extremal application the old root may again be kept at mass $b+p-L$. This provides a strictly larger class of candidate constructions than prefix assignments as a matter of allowed incidences. Section 7 shows a strict gain on a subset test. The original stalled cut controls the prefix family only.

## 4. PROVED · Exact integrals, both orientations and the cost of overlap

For each root use the full set. Extend $F$ by zero up to $i$ and write $e_x(A,B)=\sum_{u\in A,v\in B}x_ux_v A_{uv}$, using the adjacency entries in the sum. Define
$$
 f_k=\sum_{\{u,v\}\text{ gap in }O_k}x_ux_v,\qquad
 G_k=\sum_{u\in O_k}x_u g_{ku}.
$$
The union of the sets $O_v\cap I$ over $v\in O_u\cap Z$ is exactly the set of $I$-vertices missing the arc to $u$. Indeed each gap $u,x$ has a path $u\to v\to x$ by saturation, and its middle vertex must lie in $Z$. Thus $g_{ku}$ is the mass of that union minus the mass of its largest member. From (82)
$$
 \boxed{\int_0^R (F(a)+a)\,da=io-e_x(I,O)-G_k+R^2/2.}          \tag{86}
$$
The sum of $x_k e_x(I_k,O_k)$ is the sum of $x_k e_x(O_k,O_k)$ since each transitive triple is counted once at its middle and once at its source, with the same weight. Also $2e_x(O,O)=o^2-\sum_{u\in O}x_u^2-2f_k$. Consequently
$$
 \boxed{
 \sum_k x_k\left[\int_0^i(F(a)+a-i)\,da-\tfrac12\sum_{u\in O_k}x_u^2\right]
 =\sum_k x_k\left[f_k-G_k-\tfrac12(i-o)^2\right].}              \tag{87}
$$
Truncating the integral at $R$ adds $(i-R)^2/2$ inside the right-hand average. The two orientations use $x$ and $y$ separately.

There is also a mixed identity. At a root the cross-gap set in $O\times I$ is the union of the rectangles $(I_v\cap O)\times(O_v\cap I)$ over $v\in Z$. Its $y\otimes x$ mass is
$$
 \sum_{u\in O}y_u(L_{ku}+g_{ku})
  =\sum_{j\in I}x_j(L^{\rm rev}_{kj}+g^{\rm rev}_{kj}),
$$
where reverse quantities use $y$. This is just summation by rows and by columns. The area of the planar union of rectangles
$[0,x(O_v\cap I)]\times[0,y(I_v\cap O)]$
is at most both $\sum_{u\in O}y_u L_{ku}$ and $\sum_{j\in I}x_j L^{\rm rev}_{kj}$. At horizontal coordinate $a$ the height is bounded by the mass of the union of all first factors with demand greater than $a$. Integrate, and transpose for the other bound.

**BARRIER.** On the step set $\{1,2,3,4,8,9,16,17\}$ modulo 31, take units of $1/31$ at root zero. The demands are $2,3,4,5$ as distinct values and the eight maxima $L_{ku}$ in step order are $2,4,4,5,4,5,4,4$. Their sum is 32. The uncorrected centered integral to $i$ is zero and (87) is $-4/961$. Yet the first step budget is one, strictly below two, and the minimum cost excess is $5/93$. Rotations and negation give the same result at every root in both orientations. The signed average (87) on Mirror14 is $114902664625822078/99287385851500264153>0$ in both orientations. On the tight product $C_7^{1,2}[C_4^7]$ it is $1/196$. The average can have either sign on positive-law primes and even zero uncorrected average does not imply reachability. These controls do not satisfy $\Lambda>1$.

## 5. PROVED · Pair tests and the structure of exact replacements

Call $u\prec v$ when $u\to v$ and $O_u\setminus\{v\}\subseteq O_v$. In a saturated graph this last inclusion is equivalent, on the arc, to $I_v\setminus\{u\}\subseteq I_u$. Indeed if $z\to v$ and $z$ misses $u$, then $u\to z$ is impossible by the outgoing inclusion. The gap requires $u\to r\to z$, and $r\ne v$ since $z\to v$. Now $v\to r\to z\to v$ is forbidden. Transpose to get the converse.

**Theorem P.** Fix $T=\{u,v\}\subseteq I_k$, write $a=x_u$, $c=x_v$, $p=a+c$, and put
$$
 S=O_u\cap O_v,\quad U=x(O_u\setminus S),\quad V=x(O_v\setminus S),
 \qquad E=x(C_0\cup\{k\})-x(S).
$$
Then $E\ge0$, and $E=0$ if $R=p$. The one-step test at a first failure forces
$$
 \boxed{U>E+(2a+3c-2R)/3+\eta,\qquad
        V>E+(3a+2c-2R)/3+\eta .}                               \tag{88}
$$
Here $R=p$ if a common predecessor lies in $Z$ and $R=\max(a,c)$ otherwise. In the latter case, if $a\le c$, the second bound is $V>E+a+\eta$.

For the first claim each common exit avoids $T$ as a successor set and cannot send to a predecessor of either member by triangle exclusion. If $R=p$, every exterior predecessor of either member belongs to $H_0$, since $O$ cannot point into $I$. A vertex in $C_0$ which is missing as an exit of a member would need a two-step path to it. The middle vertex cannot lie in $T$ since the starting vertex misses $T$ as successors. Any other middle vertex is in $H_0$ (the root has no arc to $T$), again impossible. This proves equality. Each member has a predecessor in $Z$, giving the dichotomy for $R$. Finally substitute $\Lambda=a+3x(S)+3U=c+3x(S)+3V$ and $3o=\Lambda-b$ in (80) for a single step. This proves (88).

A two-step path of cost at most $Q$ must have $R=p$ and exactly two distinct positive demands.

* **Adjacent pair.** In the order $u\to v$, success is equivalent to $u\prec v$ and just reproduces the graph. Indeed there is an exterior predecessor of $u$ missing $v$ by noncontainment. Hence the two demands are $a,p$, and the new masses are $a,c$. The first new vertex has exterior exits $S$ and the other layer as successor. Its score equality forces $U=c$, so $u\prec v$. Conversely under this nesting every exterior predecessor of $v$ also hits $u$, giving $R=p$ by the predecessor in $Z$. The old arcs into the pair already hit the required prefixes, the first has precisely the common exterior exits, and the second can retain every exit. Triangle exclusion prevents these latter exits from pointing to $u$ or to a common predecessor, and orientation prevents them from pointing to $v$. Saturation forbids any further exit, proving the converse.
* **Gap pair.** Both exclusive predecessor sets are nonempty by noncontainment. Thus $a=c$, since otherwise the distinct demands $a,c,p$ rule out equality. Write $P_1=I_u\setminus I_v,\ P_2=I_v\setminus I_u$, $A_1=O_u\setminus S,\ A_2=O_v\setminus S$. The two new scores force
$$
 x(A_1)=x(A_2)=x(C_a\setminus C_0)=a,\qquad
 x(A_1\cap P_2)+x(A_2\cap P_1)\ge a.                           \tag{89}
$$
Indeed the first new score is $4a+3x(S)$, and the second is $a+3x(S)+3x(C_a\setminus C_0)$. The extra exits include the disjoint sets $A_1\setminus P_2,A_2\setminus P_1$, since those vertices hit neither member nor a common predecessor. This proves (89). Moreover every member of $P_1\cup P_2$ must receive from an extra exit. In the new graph it points to the first layer only. To block its missing arc to the second layer a two-step return is needed. No member of $S$ can point to it by triangle exclusion in the old graph.

In particular for a gap with unequal masses the two-step test has strictly positive excess. For an adjacent pair the zero at the threshold may be entirely explained by nesting. A raw count of zero costs therefore overstates the number of useful surgeries.

### Exact classification on the cyclic interval controls

In $C_{3d+1}^{1,\ldots,d}$ with unit weights in place of probabilities, a subset $T$ of $I=\{-d,\ldots,-1\}$ of size at least two passes at $Q$ **if and only if it is consecutive**. Indeed $-d-1$ hits all of $T$, so $R=p=|T|$. As in the proof of (88), $C_0\cup\{k\}$ is exactly the common exit set, now for any $T$. This uses saturation, which here holds because every reverse gap offset in $[d+1,2d]$ is the sum of two allowed steps. If $T$ has first and last indices $u,v$, its common exits are $v+1,\ldots,u+d$, of size $d-(v-u)$. Thus $F(0)=v-u+1$. The first positive demand is at least one, so passing requires $v-u+1+2/3\le|T|+2/3$. Conversely a consecutive block already forms a transitive tournament with each exterior hit set a prefix. No exterior vertex can both send into and receive from this block, since that would require a forward distance around its complement of at most $2d$, whereas $3d+1-(v-u)>2d$. All its original exits are therefore allowed by (79), and the unit-step path attains the test. The first step is tight. This proves the count $d(d-1)/2$ per root and orientation, including arbitrarily large $d$.

### The nesting relation is a path forest

Each vertex has at most one predecessor and one successor under $\prec$, by applying the two inclusions and orientation to two competing neighbors. Along a directed cycle of this relation every exterior incidence is constant by the cyclic inclusions. Primeness therefore forces a cycle to span the graph. In that order every row is a cyclic interval. Indeed an arc to a later vertex propagates backwards in its head along the incoming inclusions until the next vertex after the tail. Write the last successor of $j$ as an integer $f(j)$ in $[j+1,j+n-1]$, lifting the cyclic order periodically. We have $f(j+1)>f(j)$, since otherwise $O_{j+1}\subseteq O_j$. The increments sum to $n$, hence are all one. The resulting common degree $r$ must satisfy $3r<n$, since otherwise $n$ is a sum of three integers in $[1,r]$, giving a triangle. The uniform law is then a CH dual. This excludes the spanning cycle too.

As a secondary extremal choice maximize the number of $\prec$ arcs among the $\Lambda$ maximizers. Any equal-order successful replacement preserves every such arc entirely outside $T$. For exterior $a\prec b'$ the masses of their old hits in $T$ satisfy $r_a\le r_{b'}$. Their new hits are therefore nested prefixes since $R=p$. The old exterior arcs are unchanged. Success introduces at least $|T|-1$ nested arcs between consecutive new vertices because the exit sets $C_a$ are increasing. A full-set success adds also $s_d\prec k$, since then $C_a\subseteq O$. Thus the old relation must have at least $|T|-1$ arcs incident to $T$, or at least $|T|$ in the full case. Two isolated vertices cannot be a successful gap pair under this choice.

In the full case every old nesting arc out of $I_k$ ends in $I_k\cup\{k\}$, by the defining inclusion at the tail. Thus at most one path start lies in $I_k\cup\{k\}$ at a successful root. If there are $P>1$ starts forming a set $A_0$, the mass of roots with at least two such starts is at least
$$
 \frac{(P\Lambda+2x(A_0))/3-1}{P-1}.
$$
Indeed the expected number of starts in the closed predecessor set under $x$ is $\sum_{a\in A_0}(x_a+x(O_a))=(P\Lambda+2x(A_0))/3$. It is at most one away from the indicated roots and at most $P$ everywhere.

## 6. PROVED · Full equality descends, and the second iteration is rigid

**Theorem Q.** After a successful full-set replacement, continue at the new source, always using full incoming sets in the same orientation. A second success must reproduce the current graph up to relabelling. A third consecutive success is impossible. These conclusions allow a change of graph in the first step.

### One success

Write $d=|I_k|$, $S=(s_1,\ldots,s_{d+1}=k)$ for the new ordered chain, $\ell_j=x_{s_j}$ in the new law and $\ell_{d+1}=b$. Use $U=O_k$, $V=Z_k$. All exterior arcs and weights are unchanged. Each $v\in V$ hits a prefix of $S$ of length $j$ with $1\le j\le d$. Call its class $V_j$. Each $u\in U$ belongs to $U_j$ when the largest class it hits is $V_j$. The two families are partitions by saturation at $k$ and noncontainment. By construction
$$
 S_l\to U_j\ \Longleftrightarrow\ l>j,\qquad
 V_j\to S_l\ \Longleftrightarrow\ l\le j,                      \tag{90}
$$
where $S_l$ denotes $s_l$, with no cross arcs in the opposite directions. Every $v\in V_j$ receives from $U_j$. Otherwise $v\to s_{j+1}$ could be added, since $s_{j+1}$ only reaches later chain members and $U_l$ with $l\le j$, of which only $U_j$ can hit $v$. All $V_j$ occur by (80), hence all $U_j$ occur.

Writing $y$ for the new left law, consecutive rows and columns give
$$
 3x(U_j)=\ell_j+2\ell_{j+1},\qquad
 3y(V_j)=2y_{s_j}+y_{s_{j+1}}.                               \tag{91}
$$
Indeed moving forward one step drops the next chain exit and gains $U_j$, and gains the preceding chain predecessor and loses $V_j$. In particular
$$
 I_{s_1}=V,\qquad O_{s_1}=S\setminus\{s_1\},\qquad
 \Lambda=3(i+b)-2\ell_1,\qquad 3y(V)=\Lambda-y_{s_1}.
$$

There is a scalar descent even across graph changes. For each vertex set
$$
 d_v=x(I_v)-x(O_v),\qquad \Phi_v=x_v+d_v.
$$
Use primes for values after a successful replacement. The old root retains its incoming and outgoing masses. With $s=s_1$, the preceding identities give
$$
 \ell_1=b+\tfrac32 d_k,\qquad
 d'_s=z-(\Lambda-\ell_1)/3=-\eta-\tfrac12d_k,\qquad
 \boxed{\Phi'_s=\Phi_k-\eta.}                                \tag{92}
$$
The middle equality substitutes $z=1-b-i-o$ and $3o=\Lambda-b$. A global minimizer of $\Phi$ over the finite family of maximizing graphs and roots therefore has **no** full-set success. In a fixed post-replacement graph the same computation in reverse gives $\Psi_k=\Psi_s-\eta$ for $\Psi_j=y_j+y(O_j)-y(I_j)$. In particular $x=y$ on that graph is impossible. The descent does not assume equality of the laws.

### Two successes

At $s$ the new incoming set is $V$, the outgoing set is $S\setminus\{s\}$, and the gaps are $U$. A successful full test requires $|V|\le d$ by record compression and minimal order. As $|V|\ge d$ by (90), all $V_j$ are singletons, denoted $v_j$ with masses $c_j$. Put $C_j=\sum_{l\le j}c_l$. The hit sets of $s_2,\ldots,k$ in $U$ are the increasing unions $U_1,\ldots,U_{\le d}$. Therefore the $d$ corresponding maxima from (82) are
$$
 m_j=\max_{u\in U_{\le j}}x(O_u\cap V)\le C_j.
$$
They must be strictly increasing, positive, and end at $x(V)$, since otherwise compression would save a vertex or $R<p$. Every one is a demand and there are exactly $d$ different positive demands by (80). Thus the new masses would be $c'_j=m_j-m_{j-1}$ with $m_0=0$. The new vertex at position $j$ hits precisely $s_1,\ldots,s_j$ outside the new tournament. Indeed $s_1$ is the root and $s_{l+1}$ avoids the current active incoming set exactly for $m_l\le m_{j-1}$.

**Rigidity of the old rows.** The original $v_j$ already had exactly these exterior exits. At $j=1$, $c'_1\le c_1$. The maximum possible original internal score is $3x(V)-2c_1$, attained only by hitting all other vertices. The new internal score is $3x(V)-2c'_1$. Both must give the same total $\Lambda$. Hence $c_1=c'_1$ and $v_1$ hits the entire remainder. Inductively, earlier vertices hit all later ones, so $v_j$ cannot hit an earlier one. The two internal scores compare by
$$
 3(x(V)-C_{j-1})-2c_j
 \ \ge\ (B_{D[V]}x_V)_{v_j}
 \ =\ 3(x(V)-C_{j-1})-2c'_j .
$$
But $m_j\le C_j$ and $m_{j-1}=C_{j-1}$ give $c'_j\le c_j$. Equality follows, proving the induction. Consequently $V$ was already transitive in this precise order.

Every $u\in U_j$ now hits all of $v_1,\ldots,v_j$. For a missing $u\to v_l$ with $l\le j$, a two-step return must go through a later member of $V$ or through $s_h$ with $h\le l$. Neither can point to $u$, so saturation forbids the omission. The old incident arcs therefore agree with the proposed new ones. This proves the second success merely relabels the graph.

### Three successes

At $v_1$ the incoming set is now all of $U$, the outgoing set is $v_2,\ldots,v_d,s_1$ and the gaps are $s_2,\ldots,k$. Since $|U|\ge d$, success would force $|U|=d$ and all $U_j$ singleton. Apply the preceding rigidity argument with the chain $(v_1,\ldots,v_d,s_1)$, whose last vertex is the previous root $s_1$. For this chain the exterior predecessor classes are exactly $U_j$ because $U_j$ hits precisely $v_1,\ldots,v_j$ there. Thus $U$ too is transitive in order. Each $s_l$ has $d+1-l$ exits in $S$ and $l-1$ in $U$. Each $v_j$ has $d-j$ in $V$ and $j$ in $S$. Each vertex of $U_j$ has $d-j$ in $U$ and $j$ in $V$. This is the interval graph in cyclic order $S,U,V$, on $3d+1$ vertices with constant outdegree $d$. Its uniform law has score one, contradicting the positive left equalizer with $\Lambda>1$. This proves Theorem Q.

### The residual case after two successes

Relabel the two transitive pieces as $S=(s_1,\ldots,s_{d+1})$ and $A=(a_1,\ldots,a_d)$ in cyclic order, and the remaining piece as $B_1,\ldots,B_d$. To match the preceding proof, use the chain $(v_1,\ldots,v_d,s_1)$ first, the old $s_2,\ldots,k$ second, and $U_j$ as $B_j$. Then
$$
 s_l\to a_j\iff j<l,\qquad a_j\to B_h\iff h\le j,\qquad
 B_h\to s_l\iff l\le h .
$$
Write $B_*=\bigcup B_j$, $p_j=x_{s_j}$, $q_j=x_{a_j}$, $q_0=p_{d+1}$, $c_j=x(B_j)$. Taking consecutive score differences along the two chains (including the transition $s_{d+1},a_1$) yields
$$
 3q_j=p_j+2p_{j+1},\qquad 3c_j=q_{j-1}+2q_j,\qquad
 (B_{D[B_*]}x_{B_*})_v=T_j=\Lambda-3\sum_{l\le j}p_l\quad(v\in B_j).
                                                                    \tag{93}
$$
The equations at $s_1,s_{d+1},a_d$ give respectively $3x(S)=\Lambda+2p_1$, $3x(A)=\Lambda-p_{d+1}$ and $3x(B_*)=\Lambda-q_d$. Hence $3\eta=p_{d+1}+q_d-2p_1$.

There is an exact signed total for the cost of replacing the remaining groups by a transitive sequence. Put $D_j=c_j+3\sum_{h>j}c_h-T_j$. Then
$$
 \boxed{D_j=-3\eta+q_j+c_j-2p_{j+1},\qquad
                  \sum_{j=1}^d D_j=-(3d+1)\eta.}              \tag{94}
$$
Indeed $3\sum_{h\le j}c_h=3\sum_{h\le j}q_h+q_0-q_j$ and $3\sum_{h\le j}q_h=3\sum_{h\le j}p_h+2(p_{j+1}-p_1)$. Substitute in $D_j$ and sum using the three mass equations. This explains why the final replacement cannot be forced just by checking its layers individually.

The induced graph on $B_*$ is saturated since no mixed triangle can use two of its vertices. Its strongly connected components form a transitive sequence with complete forward arcs. Indeed a topological ordering permits adding any omitted forward arc between components without a cycle. Every internal closed score on an earlier component strictly exceeds every one on a later component. The earlier row gets three times the whole mass of the later component and its successors as well as its own diagonal, and the later row gets at most three times that mass. Thus the components consist of consecutive labels by strict decrease of $T_j$. A nontrivial component confined to a single label would be a module, impossible. If $B_*$ were acyclic it would be transitive and its row scores would decrease strictly down the order, forcing singleton groups in order and the regular interval graph. A cyclic component spanning multiple labels remains open.

**BARRIER.** Such a cyclic remainder is compatible with saturation, primeness and positive equalizers alone. Take $d=2$, give $B_*$ a four-cycle with labels $1,2,1,2$ in order, and use the incidence above. The masks are $(6,12,24,176,480,65,131,257,35)$. The lab checks primeness, saturation and both equalizers. The right law scaled to score one is
$(2182,4,2290,730,1528,625,631,625,631)/9064$
of total $4623/4532>1$. This is a control on the structural claims, not a strict graph.

## 7. PROVED · A replacement that bypasses a blocked cut

Here is a generalization of (85) that applies to proper subsets $T$ and to the original $F_T^*$ test. It also separates the cost of varying the layer sizes from the cost of overlap.

Fix $R\le L\le p$. Give the root mass $b+p-L$, put $h_v^L=(r_v-(p-L)[v\in I\setminus T])_+$ on $W$ and let $V=\{v\in W:h_v^L>0\}$, $U=O\cup(W\setminus V)$. A layer of mass $l_j$ receives from a freely chosen $H_j\subseteq V$ and sends to $k$ and every $u\in U$ with no exit to $H_j$. The other layer arcs are all forward. Put
$$
 g(H)=o-x(U)+x\{u\in U:O_u\cap H\ne\varnothing\},
 \qquad A_j=\sum_{h\le j}l_h,\qquad A_0=0 .
$$
The requirements are
$$
 \sum l_j=L,\quad \sum_{j:v\in H_j}l_j\ge h_v^L,\qquad
 m_j=g(H_j)+A_{j-1}+2l_j/3.                                   \tag{95}
$$
All old vertices retain score at least $\Lambda$, by the coverage constraints and the root increase. The new score is $\Lambda+3(Q-m_j)$, and the mixed triangles are excluded exactly as in (85). Therefore (80) holds with $\max m_j$ in place of $M$, by the same column-$k$ argument. For fixed masses and hits an optimal order for minimizing $\max m_j$ is decreasing $g(H_j)-l_j/3$. Indeed for any trial cost $M$ the completion deadline is $M-g(H_j)+l_j/3$, so this is the order in (85) independently of $M$.

Define $L_u=\max(\{0\}\cup\{h_v^L:v\in V\cap O_u\})$ and $F_L(a)=o-x(U)+\sum_{u\in U}x_u[L_u>a]$. At $L=R$ this agrees with (79). Let $b_u$ be the total mass of layers whose incoming set meets $O_u$. Coverage gives $b_u\ge L_u$. Then
$$
 \boxed{\sum_j l_j(m_j-Q)
  =\int_0^L(F_L(a)+a-Q)\,da+\tfrac16\sum_j l_j^2
                 +\sum_{u\in U}x_u(b_u-L_u).}                   \tag{96}
$$
In fact $\sum l_jg(H_j)=(o-x(U))L+\sum x_ub_u$ by double counting, and $\sum l_j(A_{j-1}+2l_j/3)=L^2/2+\sum l_j^2/6$. All costs of a successful replacement must pass individually. Formula (96) shows exactly what the first moment misses. Non-prefix assignments can reduce the maximum despite paying more for overlap.

**A two-layer test without continuous optimization.** To keep the old demands $r_v$ even before crediting the gain at $k$, use $V=\{v\in W:r_v>0\}$ and $U=O\cup(W\setminus V)$. For fixed ordered sets $H_1,H_2$ covering $V$, let $a$ be the maximum demand of $V\setminus H_2$, $b'$ the maximum of $V\setminus H_1$, and $r$ the maximum on $V$, with empty maxima zero. The componentwise constraints are $l_1\ge a$, $l_2\ge b'$ and $l_1+l_2\ge r$. The choice
$$
                  l_1=a,\qquad l_2=\max(b',r-a)
$$
simultaneously minimizes $l_1$, total mass and $3l_1+2l_2=l_1+2(l_1+l_2)$. Thus it tests both step costs and the budget $l_1+l_2\le p$ exactly for this stronger coverage requirement. A zero layer can be dropped. When enumerating $H$, enlarge it by every $v$ whose set of predecessors in $U$ is contained in the union already excluded by $H$. This can only help and leaves the cost unchanged. The lab enumerates those unions.

**Strict gain on Mirror14.** At root 12 take $T=\{2,3,8,11\}$ in the forward graph. All following weights use denominator $4630537$. Here $p=374285$, $b=348890$, $R=324915$, $3Q=1820635$. Already $3F(0)=4128402>3Q$, so the original prefix construction cannot take a first step. The two-layer construction instead uses
$$
 \begin{array}{c|r|l|r}
 j&l_j&H_j&\text{score gain over }\Lambda\\\hline
 1&49370&\{0,1,5,10\}&324915\\
 2&324915&\{1,5,7,9,10\}&68500 .
 \end{array}
$$
The masses sum to $p$, so this is an instance of (95) with no root adjustment. The lab forms the actual twelve-vertex graph on the surviving labels in increasing order followed by the two layers. Its masks are $(1242,3500,544,3348,356,2560,2342,3348,516,1,2324,768)$. It is 3-free. Two surviving rows gain $473025$ each and the remainder retain their old scores. This is a genuine vertex saving at the control's own value $\Lambda<1$. It proves a separation between the two methods, without establishing a general replacement theorem at $\Lambda>1$.

## 8. BARRIER · FREE fails at the exact threshold

For a cut $O,Z,I$ of $G$ with no $O\to I$, minimize
$$
 M_O+M_I+M_{Z\cup I},\qquad M_X=\max_{j\in X}(B_G^T\sigma)_j,\qquad
 \sigma\in\Delta,\quad 3\sigma(I)\le1 .
$$
FREE restricts $\sigma$ to the convex hull of the seven ordinary CH families on nonempty unions of the three parts, extended by zero, and four lifted families. For each $X=O,I$ collapse $X$ to a single vertex with union of incoming arcs and common exits, or transpose before and after that operation. A lift projects to an ordinary CH law on the quotient by summing its coordinates on $X$. There is no condition on the split within $X$.

### A seven-vertex exact certificate

Take $G=C_7^{1,2}$, $O=\{1,2\}$, $Z=\{3,4\}$, $I=\{0,5,6\}$. The cyclic step sums exclude triangles and $O$ sends no arc to $I$. The only ordinary CH law is uniform since all seven inequalities must be tight by summing, and $B_G$ is invertible. Thus the ordinary incoming minimum is $3/7>1/3$.

The unrestricted optimum is three. The law $(0,1,1,1,1,1,1)/6$ gives maxima $(2/3,7/6,7/6)$. Using the same law as primal weights gives minimum row score $2/3$ and minimum outside $I$ equal to $7/6$. Since $\sigma$ can put at most one third on $I$, its expected score on those weights is at least one. Each part has primal mass one third, proving the lower bound. The zero weight is harmless for the closed LP.

**The FREE optimum is $37894/12531>3$.** Here is a separating certificate in integers. Write
$$
 v=(0,5089,3265,4267,3873,1869,6699),\qquad
 e=(27,0,0,-36,11,9,9).
$$
Direct multiplication gives
$$
 B_Gv+7267\mathbf1_I=27685\mathbf1+172e .
$$
Every FREE family has nonnegative expectation of $e$. For $G$ this follows by uniformity and for sets excluding 3 it is immediate. On the remaining induced sets and the four quotients use the following nonnegative certificates $a$. List an induced set in increasing order. In a quotient put the contracted vertex first, followed by the remaining vertices in increasing order. Price the contracted coordinate at $\min_{j\in X}e_j$ and leave all other coordinates unchanged, obtaining $\bar e$. On an induced set simply restrict $e$.
$$
 \begin{array}{c|l}
 \text{family}&a\\\hline
 Z&(0,18)\\
 OZ&(0,0,9,18)\\
 IZ&(6,0,0,21,0)\\
 @O&(9,9,18,0,27,0)\\
 @I&(18,0,0,9,0)\\
 @OR&(0,6,0,9,12,0)\\
 @IR&(0,0,8,3,22)
 \end{array}
$$
Here $R$ in a family name indicates the transpose construction. In each case $\bar e+(B_{\rm family}-J)a\ge0$ by multiplication, with $J$ the all-ones matrix. An ordinary law pairs nonpositively with the second term, and any split can only increase the first expectation. Convexity proves the claim for the hull. Since $v(O)=8354$, $v(I)\ge8354$, $\sum v=3\cdot8354$, reserve 8354 each on $O,I$, leaving the remainder on $Z\cup I$. Hence
$$
 8354(M_O+M_I+M_{Z\cup I})\ge\sigma^TB_Gv
 \ge27685-7267/3 .
$$
For attainment, use the following unnormalized summands in original coordinate order.
$$
 \begin{array}{c|rrrrrrr}
 O&0&0&927&0&0&0&0\\
 @O&301&0&301&301&0&301&0\\
 @I&0&754&906&830&0&1256&2064\\
 @IR&0&1275&0&765&2295&255&0
 \end{array}
$$
On projection each satisfies $B_{\rm family}^Ta\le(\sum a)\mathbf1$. Their sum has mass 12531, with 4177 on $I$, and unnormalized maxima $(9124,14385,14385)$. This proves the stated optimum. The lab checks every integer inequality in this certificate.

### Primeness and scope

The seven-vertex deletion is prime. Adjoining $I\to k\to O$ gives a saturated parent with module $\{0,k\}$. The obstruction also occurs with **both parent and deletion prime**. Use parent masks
$$
 (134,1036,1048,1584,96,65,131,1294,1598,1137,48)
$$
and delete label 1. The parent is saturated and 3-free. The ordinary minimum is $3/7$, the unrestricted sum is $3$, and FREE gives $4102/1353>3$. The rational LP check below verifies both sides of these optima. The examples came from adding vertices around a tight cyclic core and saturating. The parents do **not** have two positive equalizers. The right equalizer is $-301/2105$ at the added root of the eight-vertex example and $-58625/94933$ at label 1 of the eleven-vertex example. This kills the proposed universal stronger induction statement. It does not kill a version conditional on additional parent hypotheses or imply that any particular alternative method is necessary.

## 9. Exact diagnostics and reproducibility

Run from this directory with the offline interpreter.

```bash
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn5_lab.py
```

The script imports the existing fixtures, mutation routine and LP certificate checker read-only. Rational equalizers are cleared to integer weights. For the knot tests it computes the minimum maximum cost over at most $|T|$ steps by dynamic programming. Costs are integers after multiplying by three times the sum of the integer weights. Record greedy must pass at that optimum and fail one integer unit below, and its decision at $Q$ must agree with the dynamic program. Full sets are independently compared with the previous implementation.

The following table uses the minimum of $M-Q$ in probability units. Each row includes **all roots, both orientations and every subset of size at least two**. A terminal component here means a terminal strongly connected component of the graph induced by $I_k$, again of size at least two. A dash means there was none. Counts refer to labelled rooted subsets, including repeated isomorphism types.

| Control | Cases | Negative / zero / positive | Pair minimum | Full minimum | Terminal minimum |
|---|---:|---:|---:|---:|---:|
| Mirror14 | 1,586 | 6 / 26 / 1,554 | 0 | $-17125/13891611$ | $-17125/13891611$ |
| Best14 | 372 | 0 / 28 / 344 | 0 | $5924680/882952383$ | — |
| Prime10 | 170 | 0 / 24 / 146 | 0 | $2225/482429$ | $2225/482429$ |
| $Z_{31}$ | 15,314 | 0 / 0 / 15,314 | $2/31$ | $5/93$ | $5/93$ |
| $C_7^{1,2}[C_4^7]$ | 28,112 | 0 / 616 / 27,496 | 0 | $1/21$ | — |
| Edited 31 | 15,316 | 0 / 0 / 15,316 | $145011440778284993/7125590973440570953$ | $609310529546271514/21376772920321712859$ | same as full |
| Arc12 | 174 | 0 / 24 / 150 | 0 | $20129/1569978$ | $20129/1569978$ |
| Mirror10 | 170 | 0 / 24 / 146 | 0 | $2225/482429$ | $2225/482429$ |
| Intervals $d=2,\ldots,8$ | 21,008 | 0 / 3,444 / 17,564 | 0 | 0 | — |

The smallest margin on Mirror14 comes from root 12 and $T=\{3,8,11\}$, with $-68500/13891611$. The full-set minimum is at root 13. Forward zero pairs include Best14 at $k=0,T=\{3,5\}$, Prime10 at $k=0,T=\{1,3\}$ and the product at $k=0,T=\{20,21\}$. At $Z_{31}$ the full set and the seven-element subset $\{14,15,22,23,27,28,29\}$ at zero both attain $5/93$. Labels start at zero. The cyclic intervals have exactly the consecutive zero subsets proved in §5.

Across 82,222 cases raw greedy missed the optimum at its own exact bottleneck bound in 3,898 cases. At the requested threshold $Q$ it missed two feasible cases, both on Mirror14. No raw successful path required more than $|T|$ steps in this sample. Record greedy had zero discrepancies. These are tests of a proved ordering result, not evidence that a strict graph can or cannot exist.

### FREE search

The script replays Turn 4 and checks all 43 hard cuts with FREE. It also runs 1,500 mutation proposals at each of twelve orders $10,11,12,13,14,15,16,17,19,22,25,31$, using seed $75331+n$, starting at Prime10 and Best14 for their respective orders. Moves have no imposed reversal symmetry. Eligible parents are saturated primes with distinct positive left and right equalizers. Roots below $r_k<P-1$ need not be scored, where $B^Tr=\mathbf1$, $P=\sum r$. Indeed $r|_G/(P-r_k)$ is then an ordinary law with incoming mass $(1-r_k)/(3(P-r_k))\le1/3$. The search leaves a tolerance at this floating-point screen.

The 18,000 proposals plus initial states gave 238 distinct eligible labelled parents and 57 hard rooted hits, of which 49 were new relative to the replay. FREE passed all 43 replayed and 49 additional cuts, maximum $157/54$ in both groups. Separately the explicit examples in §8 disprove universality. LP search uses HiGHS, followed for reported optima by rational primal and dual reconstruction, feasibility checks, and equality of the objectives. The seven-vertex certificate also bypasses the solver entirely for the restricted value. The two negative-parent signs in §8 explain why a positive-parent filter can miss these obstructions.

As a threshold sanity check the previous path-of-blocks negative controls are replayed. Their separator margins are $-1/3,-1/4,-2/29,-2/59,-1/8$ respectively for $C_3,C_8^{1,2,3},C_{29}^{1,\ldots,10},C_{59}^{1,\ldots,20}$ at three and $C_8^{1,2}$ at four. These controls contain a forbidden cycle and are excluded from the 3-free counts.

## 10. OPEN · The next exact strike

Choose a high-indegree root from Corollary N1. Every prefix construction from the original demands faces the explicit cut (83). The next target is to **split the hitters of that cut into overlapping sets** in (95). A family using fewer than $|T|$ layers with every $m_j\le Q+\eta$ would contradict smaller-order CH, including at equality. For fixed memberships and masses (85) gives the best order. Formula (96) quantifies the added overlap. The Mirror14 surgery shows that an initial stall does not preclude this approach. What is missing is an existence argument for those memberships and masses at a first strict failure. The equality descent and the integral identities alone do not give one.
