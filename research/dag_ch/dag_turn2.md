# Turn 2 · Balanced vertices, simultaneous insertions and first returns

**OPEN.** I have no proof of CH(3). The main result below is an exact equivalence for every integer $q\ge3$. It puts almost all vertices simultaneously on the violating side of the balanced test, with the two equalizers agreeing there. It also gives a common family of safe insertions of positive linear degree at every vertex in a prime graph. The proof uses no degree bound or limit assertion about the sign of a vanishing quantity.

Write $O_i,I_i,F_i$ for successors, predecessors and distinct nonneighbors in a finite nonempty loopless oriented graph. Call it $q$-free if its directed girth exceeds $q$. The adjacency matrix $A$ has tails on rows. Write $\mathbf1$ for the all-ones vector, $J=\mathbf1\mathbf1^T$, $B=I+qA$, $K=B-J$. The determinant of $B$ is $1\bmod q$, so $p=B^{-1}\mathbf1$ and $r=B^{-T}\mathbf1$ exist. Their common sum is $P$. For a vector $x$, write $x(S)=\sum_{i\in S} x_i$.

## 1. What the three rectangle tests can see

### PROVED · Simultaneous cut identities at three

Suppose $n=3d+1$, all outdegrees are $d$, $c_v=d_v^- -d$, and $c_i=0$. Set $U=O_i$, $W=I_i$, $Z=F_i$, each of size $d$. Put $\Delta_X=c(X)$, write $e(X,Y)$ for the arc count and $g_X=\binom d2-e(X,X)$ for the number of unordered internal gaps. Assume first only that no triangle uses $i$, so $U\to W$ is empty. Subtracting total outgoing from total incoming arcs on $U$ and $W$ gives
$$
 e(U,Z)=d-\Delta_U+e(W,U)+e(Z,U),\qquad
 e(Z,W)=d+\Delta_W+e(W,U)+e(W,Z).
$$
Put $Y=e(Z,U)$, $V_0=e(W,Z)$. Counting outgoing arcs of each part separately gives
$$
 e(U,Z)=\binom{d+1}2+g_U,\quad
 e(W,U)=\binom d2+g_W-V_0,\quad
 e(Z,W)=\binom{d+1}2+g_Z-Y .
$$
Consequently
$$
 \boxed{\Delta_U=g_W-g_U+Y-V_0,\quad
 \Delta_W=g_Z-g_W-Y,\quad \Delta_Z=g_U-g_Z+V_0.}                 \tag{17}
$$
The target (16) of [Turn 1](dag_foundation.md) is exactly $\Delta_U\le0$.

Let $X=A_{UZ}$, $Q=A_{ZW}$, $T=A_{WU}$. The three forbidden-rectangle systems are
$(XQ)\circ T^T=0$, $(QT)\circ X^T=0$, $(TX)\circ Q^T=0$, where $\circ$ is entrywise multiplication. Their sums are all $\operatorname{tr}(XQT)$ by cyclic permutation. Since entries are nonnegative, **each system implies both others**. They detect all triangles with one vertex per part. The reverse orientation would need a forbidden $U\to W$ arc. This observation also holds on nonnegative weighted supports.

The first-order issue in the question is real. For the Turn 1 balanced substitution at three, the four masses are $x,x,x,(1+a)x$ with $x=1/(4+a)$. The singleton copies see the entire first block. Its total indegree excess divided by $n^2$ is $x((1+a)x-x)=ax^2$, by cancellation of internal arcs. Their other successors inside the singleton interval are balanced. Thus $\Delta_U/d^2=(n/d)^2a/(4+a)^2$. The maximum $|c|/d$ is at least this number, and is $O(a)$ for the fixed seed by the uniform dilution formula (6) of Turn 1. Indeed the inner height differences from $1$ are $O(1/M)$ with $a$ a fixed positive multiple of $1/M$, the compensating interval's height differs by $O(a)$, and the exterior masses differ from $1/4$ by $O(a)$. At uniform weights $z_i-1=-3c_i/n$. An additive error merely tending to zero cannot decide the sign.

### BARRIER · An integral obstruction to the projected system

For each integer $k\ge1$ take $d=12k$, $n=36k+1$ and the interval on $\mathbb Z/n$ with steps $1,\ldots,d$. Write
$$
 J_0=[k+1,2k],\qquad T_0=[2d+1,2d+k],\qquad z=d+2k+1.
$$
Change only row $z$. Remove its arcs to $T_0$ and add arcs to $J_0$. The removed arcs existed, and the new pairs were gaps since $d<z-j<n-d$ for $j\in J_0$. The unit step survives. The graph is strong, $d$-outregular and $c=\mathbf1_{J_0}-\mathbf1_{T_0}$.

For every root $i\in[2k+1-d,0]$ modulo $n$, the three windows are unchanged. In cyclic order after $i$ they are $U,Z,W$ of length $d$ each. Direct substitution at the two endpoints gives $J_0\subset U$, $T_0\subset W$, $z\in Z$ throughout. All three individual parts are transitive tournaments. No triangle contains the root or visits all three parts, since we removed $Z\to W$ arcs and added only $Z\to U$ arcs. The original interval was triangle-free because the sum of any three steps is at most $3d<n$. Yet
$$
 \#\{\text{displayed roots}\}=10k>n/4,\quad
 (\Delta_U,\Delta_W,\Delta_Z)=(k,-k,0),\quad
 \Delta_U/d^2=1/(12d),\qquad \max|c|/d=1/d .
$$
Restoring all deleted arcs creates no additional triangle. A return path to $z$ of length two from a restored head cannot use any changed outgoing arc of $z$.

**Exactly what fails.** Every triangle uses $z\to j$ with $j\in J_0$. The other two steps are unchanged and have the form $j\to y\to z$ with $2k+1\le y\le d+j$. This gives $\sum_{j=k+1}^{2k}(d+j-2k)=k(23k+1)/2$ triangles. Each uses just $U,Z$ at every displayed root. The counterexample concerns the projected constraints. It violates full 3-freeness. Adding both-part triangle exclusions for every pair of parts, together with the internal, root and three-part exclusions, is already full 3-freeness. I found no obstruction satisfying that full system.

**Positive left equalizer for the entire family.** Here $A_0$ denotes the original interval, $f=\mathbf1_{T_0}-\mathbf1_{J_0}$, $A=A_0-e_z f^T$, $h=(I+3A_0^T)^{-1}f$. Relabel coordinate $a$ by old index $da\bmod n$, so old index $v$ becomes $-3v\bmod n$. Let $(Xg)_a=g_{a+1}$. Then $A_0^T=\sum_{l=1}^d X^{3l}$ and
$$
 (I-X^3)(I+3A_0^T)=I+2X^3-3X^2=(I-X)^2(I+2X).
$$
On the zero-sum subspace $I-X$ is invertible. The nonzero impulses of $f$ are negative at $-3j$ for $j\in J_0$, then positive at $2-3t$ for $1\le t\le k$. They lie in $[-6k,-1]$, with cyclic separation at least three. Solve $s_a-s_{a+1}=f_a$ starting with zero before this interval. Then $s$ is nonnegative integral and zero outside it. With $\bar s$ its mean,
$$
 h=s-\bar s\mathbf1-\rho,\qquad
 \rho=X(I+2X)^{-1}f,\qquad
 \rho_a=\sum_{b\ge0}(-1)^b f_{a-b}/2^{b+1}.
$$
Indeed $(1+X+X^2)/((1-X)(1+2X))=1/(1-X)-X/(1+2X)$ on zero sums, and the last series converges absolutely. If the last impulse up to $a$ was $\ell$ steps ago, the spacing gives $|\rho_a|\le(4/7)2^{-\ell}$. Thus $s_a-\rho_a\ge-2/7$. For $s_a\ge1$ this is immediate. At $s_a=0$ a current positive impulse is impossible, a current negative impulse makes $\rho_a<0$ by the tail bound, and otherwise $\ell\ge1$. At the reindexed $z=-6k-2$ the preceding impulse is at distance $n-6k-1\ge4$, and $s_z=0$. Therefore $h_z\le1/28$ and $h_a-h_z\ge-9/28>-1/3$. Substitution in the changed transpose system gives
$$
 r_a=\frac{1+3(h_a-h_z)}{n(1-3h_z)}>0 .
$$
In fact $r=\mathbf1/n+3r_z h$, which verifies the equation directly.

### PROVED · Two ways to charge the mixed triangles

Now assume full 3-freeness. For $u\in U$ put $a_u=d_U^+(u)$ and $R_u=Z\setminus O_u$, so $|R_u|=a_u$. For $w\in W$ put $T_w=I_w\cap Z$ and $m_w=d-|T_w|=d_W^-(w)-c_w$. Then
$$
 w\to u\ \Longrightarrow\ T_w\subseteq R_u,\qquad
 z\to u,\ z\in Z\ \Longrightarrow\
 z\in\bigcap_{v\in\{u\}\cup(O_u\cap U)}R_v.                     \tag{18}
$$
The first implication excludes $w\to u\to z\to w$. The second uses orientation at $u$ and excludes $z\to u\to v\to z$ at its successors.

For $C_w=O_w\cap U$ let $\kappa_w$ be the minimum internal outdegree on $C_w$, set to zero when empty. A minimizing member has at most $d-|C_w|+\kappa_w$ successors in $U$ and at most $d-|T_w|$ in $Z$. Thus $|C_w|\le m_w+\kappa_w$, also true for the empty set. Since $\sum_w m_w=d^2-e(Z,W)=\binom d2-g_Z+Y$, (17) gives
$$
 \boxed{\Delta_U\le 2Y-g_U-g_Z+\sum_w\kappa_w.}                 \tag{19}
$$
The unused slack here is exactly $\sum_w(m_w+\kappa_w-|C_w|)$. No CH estimate on $\kappa_w$ is assumed.

If $U$ is acyclic, order it topologically as $u_1,\ldots,u_d$. For each $j$ take the greatest index $s$ of a member of $\{u_j\}\cup(O_{u_j}\cap U)$. Then $s\ge j+a_{u_j}$, and (18) bounds $|I_{u_j}\cap Z|$ by $a_{u_s}\le d-s\le d-j-a_{u_j}$. Summation gives $Y\le g_U$. Every nonempty $C_w$ has a sink. Hence
$$
 \Delta_U\le 2Y-g_U-g_Z\le g_U-g_Z.
$$
**This proves (16) for acyclic $U$ with $2Y\le g_U+g_Z$, in particular whenever $U$ is a tournament** (a tournament with no directed triangle has transitive arc relation). The obstruction above violates the second implication of (18).

For a complementary estimate allowing cyclic $U$, sort $h_z=d-|O_z\cap W|$ for $z\in Z$ as $h_0\le\cdots\le h_{d-1}$. For every $u\to z$, $I_u\cap W$ and $O_z\cap W$ are disjoint. Since $u$ has $d-a_u$ exits to $Z$, $|I_u\cap W|\le h_{a_u}$. Substitution into the first cut identity gives
$$
 \Delta_U\le Y-2g_U+\sum_{u\in U}(h_{a_u}-a_u).
$$
For example, if $Z$ is a tournament and $Y=0$, its ordered internal outdegrees are $0,\dots,d-1$ and $h_z=d_Z^+(z)$, proving (16) in this case as well.

## 2. A stronger saturation equivalence

### PROVED · Theorem D, amplification at the exact boundary

For each fixed integer $q\ge3$, failure of CH$(q)$ is equivalent to the following assertion. For **every** $\epsilon,\xi>0$ there are a constant $\gamma>0$ and arbitrarily large $q$-free graphs satisfying all the properties below together.

1. The graph is strongly connected and prime under substitution. It has order $n=qd+1$, all outdegrees $d$, and $|c_i|<\epsilon d$ everywhere, where $c_i=d_i^- -d$.
2. The left equalizer is positive. More than $(1-\xi)n$ vertices satisfy
   $$
   \boxed{\quad c_i=0,\qquad r_i=p_i=1/n,\qquad
              \sum_{j\in O_i} c_j>0.\quad}                       \tag{20}
   $$
3. A single set of missing arcs can be added simultaneously preserving $q$-freeness, giving **every** vertex at least $\gamma n$ additional successors and at least $\gamma n$ additional predecessors. One can take an exactly regular set of additions.

The converse follows just by adding this set, since $q(d+1)+1>n$. The construction below is for the forward direction. The constant $\gamma$ depends on the parameters and the seed. Even for fixed $\epsilon,\xi$, the theorem gives no minimality of the resulting graphs.

### Step 1. A strict seed with both equalizers positive

Choose a least-order $q$-free graph admitting $Ku>0$, $u\ge0$. An ordinary counterexample supplies one at $u=\mathbf1$. Any such $u$ is positive by deletion of zero coordinates. If $Kv\ge0$ and some entry of $v$ is negative, add positive multiples of $v$ to $u$ up to the first zero. This contradicts the preceding property. Applying this argument to both signs of a null vector proves invertibility. Applying it to the columns of $H_0=K^{-1}$ proves $H_0\ge0$. Set $s=\mathbf1^TH_0\mathbf1$. Then
$$
 p=H_0\mathbf1/(1+s),\quad r=H_0^T\mathbf1/(1+s),\quad
 P=s/(1+s)<1 .
$$
There are no zero rows or columns of $H_0$, giving strict positivity. A proper terminal strongly connected component would itself be strict by restricting $u$, so the seed is strong. Its order exceeds one.

### Step 2. Exact data for an integral lift

Use types of positive rational masses $w_i$ summing to one. Give each type a rational $\alpha_i\in(0,1)$ and use rational arc densities $a_{ij}$ with zero diagonal and every nonzero entry in $(0,1)$. Their directed support must be strong and $q$-free. Require
$$
 C=\operatorname{diag}(\alpha)+q a,\qquad Cw=\mathbf1,\qquad
 C^Ty=\mathbf1,\qquad y>0.                                    \tag{21}
$$
Then $\sum y_i=y^TCw=1$. Require $w_i,a_{ij}\in\mathcal R_q$, the ring of rationals whose reduced denominators are coprime to $q$. There is no such requirement on $\alpha$ or $y$. Define the signed imbalance and the successor sum by
$$
 t=(a^T-a)w,\qquad E_i=\sum_j a_{ij}w_jt_j .
$$
The two identities driving the construction are
$$
 w^Tt=0,\qquad C^T(w-y)=q t.                                    \tag{22}
$$
Mark only types with $t_i=0$, $y_i=w_i$ and $E_i>0$.

Initially set $w=p/P$, $y=r/P$, $C=P B$, so $\alpha_i=P$, $a=P A$. These solve (21). To enforce the ring condition and $t\ne0$, keep $a$ fixed ($P\in\mathcal R_q$ by the determinant of $B$), approximate $w$ in the open simplex by vectors over $\mathcal R_q$, and reset $\alpha_i=(1-q(aw)_i)/w_i$. Invertibility, strict diagonal bounds and positivity of $C^{-T}\mathbf1$ persist by continuity. The equation $(a^T-a)w=0$ cannot hold throughout the simplex since the skew matrix is nonzero and the simplex spans the vector space. Thus the perturbation can avoid it. Density follows by rounding the first coordinates at arbitrarily large denominators $1\bmod q$ and using the remainder for the last coordinate. Initially mark nothing.

### Step 3. One amplification, including the left weights

Use the directed $(q+1)$-cycle of layers indexed from $0$ to $q$. Two nonconsecutive layers $0,2$ consist of one new type each, called light. Every other layer contains a copy of the previous system, called heavy. For a small positive $e\in q\mathcal R_q$ take masses
$$
 L=\frac{1-(q-1)e}{q+1},\qquad H=\frac{1+2e}{q+1},
 \qquad 2L+(q-1)H=1,\quad H-L=e.
$$
Both $L,H$ and their inverses belong to $\mathcal R_q$. Write $\lambda=1-e^2$, $f=\lambda LH$, and
$$
 \alpha_*=\frac{1-q\lambda H}{L},\qquad
 b=\frac{1-q\lambda L}{H}.
$$
Use diagonal $\alpha_*$ on each light layer, and matrix $bC$ with mass vector $Hw$ on each heavy layer. For small $e$, $0<\alpha_*<1$ since $L+qH-1=e$ and $q e^2H<e$. Also $b\to1$ and $b\in\mathcal R_q$. Choose $e$ sufficiently small **at this step** that multiplying every old density and diagonal by $b$ keeps every positive one strictly below one. This is possible for the finite input at every step. A predetermined slow decrease of $e$ need not work.

Between consecutive layers of masses $m,m'$ use constant density $f/(mm')$. The only cases are $\lambda$ and $\lambda L/H$. Modify a light-to-heavy transition to have density
$$
                         \lambda+\tau t_j
$$
into type $j$, where $\tau>0$ is sufficiently small in $\mathcal R_q$. This keeps all densities strictly between zero and one, and $t_j\in\mathcal R_q$. There are no other exterior arcs. The support is strong. A cycle using multiple layers must make at least $q+1$ exterior steps, and each heavy support is $q$-free by induction.

Every type of a layer of mass $m$ sends exterior mass $f/m$, by $w^Tt=0$. Hence all right scores are one by the definitions of $\alpha_*$ and $b$. For a heavy layer write $\theta=\tau$ if its predecessor is light and $\theta=0$ otherwise. Take new left masses
$$
 y'_{\rm light}=L,\qquad y'_{\rm heavy}=Hy+(L\theta/b)(y-w).      \tag{23}
$$
They are positive for small $\tau$, and sum to the designated layer mass. At an unbiased incoming transition the exterior left score is $qf/m$. At a biased one the additional score is $qL\theta t_j$. The internal left correction is $L\theta C^T(y-w)=-qL\theta t$ by (22), cancelling it exactly. Thus (21) holds in both directions.

A new light type has $t'=0$. Within any heavy layer the new imbalance is
$$
 t'=s_\theta t,\qquad s_\theta=bH+L\theta>0.
$$
Indeed the unbiased interlayer mass cancels between incoming and outgoing, leaving $bHt$ internally and the incoming correction $L\theta t$. Each layer has zero total mass-weighted imbalance. A heavy row has constant density to its next layer, hence zero exterior contribution to $E'$. Thus on old marks $E'_i=bHs_\theta E_i>0$ and (23) preserves $y'_i=w'_i$. For each new light type the exact calculation is
$$
 \boxed{E'_{\rm light}
 = Hs_\tau\sum_j(\lambda+\tau t_j)w_jt_j
 = Hs_\tau\tau\sum_j w_j t_j^2>0.}                              \tag{24}
$$
This is a strict finite sign, even if all the biases are tiny.

Mark both light types and all copies of old marks. The unmarked mass is multiplied by $(q-1)H$, tending to $(q-1)/(q+1)<1$ as $e\to0$. The maximum absolute imbalance is multiplied by at most $bH+L\tau$, tending to $1/(q+1)$. At each step both factors can be kept below fixed numbers strictly less than one, for example their respective limit midpoints with one. The imbalance stays nonzero. After finitely many steps the unmarked mass is below $\xi$ and $\max|t_i|<\epsilon/(2q)$.

### Step 4. Realization, common insertions and primeness

Choose arbitrarily large $n\equiv1\bmod q$ such that every $n_i=nw_i$ is an integer divisible by all density denominators. This suffices by taking $n$ a multiple of the product of common mass and density denominators, which is coprime to $q$. Between types with density $a_{ij}=s/m>0$, partition each into $m$ equal classes. From each source class send all arcs to $s$ successive target classes beginning at the same residue modulo $m$. This gives exactly $a_{ij}n_j$ successors and $a_{ij}n_i$ predecessors at the respective endpoints.

Within type $i$ use the cyclic interval on $n_i$ vertices with steps $1,\ldots,k_i$, where
$$
 d=(n-1)/q,\qquad k_i=d-\sum_j a_{ij}n_j,\qquad
                       1+qk_i=\alpha_i n_i .
$$
The last identity follows from (21). Thus $k_i$ is integral, positive for all sufficiently large $n$, and $qk_i<n_i$. Any cycle of at most $q$ arcs within this interval has total forward displacement strictly less than $n_i$, impossible. A short cycle meeting several types projects, after removing internal steps, to a nonempty short closed walk in the support, which contains a short directed cycle. This proves $q$-freeness. Internal intervals are strong, and strong connectivity follows from that of the support.

The graph is $d$-outregular. Every vertex of type $i$ has imbalance $nt_i$ and left equalizer $y_i/n_i$ by the incoming counts and (21). Its right equalizer is $1/n$. At a marked type all internal successors are balanced and the sum of successor imbalances is $n^2 E_i>0$. The degree bound follows from $n/(n-1)\le2$.

Put $l=\min_i\lfloor(1-\alpha_i)n_i/q\rfloor$. Extend every internal step set by the next $l$ steps. Since $q(k_i+l)\le n_i-1$, the same projection proof works for the enlarged graph. These additions alone form an $l$-inregular, $l$-outregular family and $l\ge\gamma n$ for all sufficiently large $n$, for instance with $\gamma=\min_i(1-\alpha_i)w_i/(2q)>0$. All omitted arcs on supported ordered pairs of types can be inserted at the same time. At three, the arc count minus the ordered gap count increases by three per inserted arc, from zero to at least $3nl$. This counts exactly the Euler excess in unit masses.

Finally, a module is a set to which every outside vertex has one uniform relation (entering, leaving or nonadjacent). Each interval is prime. For a proper module of size at least two in it, take a consecutive arc from outside into the module. The entire module must lie within the next $k_i$ positions. From its last member in this window, the step $k_i$ reaches a vertex outside the window, unreachable from the first member in one step, contradicting uniformity. There is no wrap ambiguity since $2k_i<n_i$. A module meeting two or more types cannot meet one of them partially. A nonempty proper cut in that strong interval has crossing arcs in both directions. For vertices on the outside of the module in this type, uniformity toward one fixed foreign member would require both directions between the two types, impossible. A proper union of whole types has an incident supporting pair by connectedness. Every endpoint in the outside type sees some but not all members of the inside type by strict partial density and biregularity. This also contradicts uniformity. Theorem D follows.

**Scope for Gate 1B.** At three a safe $u\to v$ does force $I_u$ disjoint from $O_v$, leaving $d-1-c_u$ other vertices outside these sets and $\{u,v\}$. Theorem D allows the stronger target of excluding a common regular set of safe arcs at almost entirely balanced, violating vertices. It does not exclude that set. In particular primeness does not transfer least-order induction to the lifted graph.

## 3. A boundary on the original minimum number of vertices

### PROVED · Theorem E, at most two exceptional arc coefficients

There is a second exact reduction, independent of Theorem D. If CH$(q)$ fails, on the **minimum order of a strict weighted obstruction** one can obtain the following data.

* $A$ is the zero-one adjacency of an arc-minimal strict $q$-free graph of that order. All proper induced subgraphs satisfy weighted CH in both orientations.
* There are disjoint arcs $i\to j,\ k\to l$ and rational $0<s,t<q$. The number $s$ can be taken arbitrarily small. The matrix
  $$
        C=B-s e_i e_j^T-t e_k e_l^T
  $$
  is invertible. It has $Cx=C^Ty=\mathbf1$ for **distinct** positive probability vectors $x,y$.
* With $H_0=K^{-1}$ for the unmodified graph,
  $$
      x=sx_j H_0e_i+tx_l H_0e_k,\quad
      y=sy_i H_0^Te_j+ty_k H_0^Te_l .                            \tag{25}
  $$
  Thus only two columns in each orientation are needed. In particular $Kx\ge0$, with strictness precisely at $i,k$.

Conversely, even the existence of the stated positive equalizers and invertible $C$ with these two reductions on any $q$-free support implies failure. The point of this equivalence is that at total one there must now be both high and low labels, and all proper-subgraph induction remains available.

**Choice of support.** At the minimum order choose as few arcs as possible among strict graphs. The argument of Theorem D gives $H_0\ge0$. In fact every off-diagonal entry is positive. The adjugate of $I-J$ is $(1-n)I+J$, as follows by multiplication for $n>1$. Taking cofactors modulo $q$ gives $\operatorname{adj}(K)\equiv(1-n)I+J$, with all off-diagonal entries nonzero. Every arc $a\to b$ satisfies
$$
                          q(H_0)_{ba}\ge1.                     \tag{26}
$$
Otherwise $K-q e_a e_b^T$ has nonnegative inverse
$H_0+qH_0e_a e_b^T H_0/(1-q(H_0)_{ba})$, checked by multiplication. Applying this inverse to $\mathbf1$ contradicts arc minimality.

Some vertex $k$ has two outgoing arcs. Otherwise strong connectivity makes the graph a single directed cycle, and summing the strict inequalities gives $(1+q-n)\sum u_i>0$, contrary to $n\ge q+1$. Choose an outgoing head $l$ for which $H_0e_k$ and $H_0^Te_l$ are not proportional. At most one head is excluded because distinct rows of an invertible matrix are independent. A simple path from $l$ back to $k$ has length at least $q$, so it has an internal edge $i\to j$ disjoint from $k,l$.

**The perturbation.** For sufficiently small rational $s>0$ write
$$
 H_s=(K-s e_i e_j^T)^{-1}
     =H_0+\frac{s H_0e_i e_j^T H_0}{1-s(H_0)_{ji}},
 \qquad t=1/(H_s)_{lk}.
$$
The denominator is positive. The entry $(H_s)_{lk}$ increases strictly by disjointness and off-diagonal positivity. Hence $0<t<q$ by (26), even in the equality case there. Column $k$ and row $l$ of $H_s$ are strictly positive, since even their respective diagonal entries receive a strictly positive increment. Normalize these two vectors separately to sum one to obtain $x,y$. They remain distinct by the choice at $s=0$ and continuity.

The right nullspace of $C-J$ is the line through $H_s e_k$, since its equation is $v=t v_l H_s e_k$ and $t(H_s)_{lk}=1$. The left nullspace is similarly the line of $e_l^T H_s$. Hence $Cx=C^Ty=\mathbf1$. If $Cv=0$, pairing with $y$ gives $\mathbf1^Tv=0$, so $v$ is on the right null line of $C-J$ and has zero sum, forcing $v=0$. This proves invertibility. Moving the two reduced terms to the other side gives (25).

**Converse.** If no $Kv>0,\ v\ge0$ exists, separation of the convex hull of the columns from the open positive orthant gives a probability vector $a$ with $a^TK\le0$. Indeed a separating normal is nonnegative by unboundedness of the orthant in each positive direction, and its infimum there is zero. Pair with $x$ to get $a_i=a_k=0$ and $a^TK=0$ since $x>0$. Then $a^TC=\mathbf1^T$, contrary to uniqueness and positivity of $y$. A strict witness implies ordinary failure. On its positive support approximate its weights after large scaling by integers $w_i\equiv1\bmod q$ with bounded rounding errors. The strict inequalities persist. Give type $i$ a cyclic interval with steps $1,\ldots,(w_i-1)/q$ and use complete supported cross arcs. The projection argument of Theorem D proves $q$-freeness, and the closed degree at each copy is $w_i+q\sum_{j\in O_i}w_j>\sum_j w_j$.

**Which induction applies.** Every smaller $q$-free graph and its reverse satisfy weighted CH by minimal order. Lowering arc coefficients only decreases closed scores on nonnegative vectors. An arc-minimal support need not be saturated. One may also saturate it to a graph $\widehat A$ of the same minimum order. For this second support $\widehat Kx\ge Kx$ and $\widehat K^Ty\ge K^Ty$. Both inverse cones apply to the same vectors. The two-term formula (25) concerns $A$. The additional arcs in $\widehat A$ may create further nonzero terms.

### PROVED · The contraction residues survive at the new boundary

Here is the precise use of (15) from Turn 1. On any minimum-order strict support, take $2\le |T|<n$ and a set $C_0$ of common successors. Let
$$
 \lambda=\mathbf1-\mathbf1_T-q\mathbf1_{C_0},\quad
 D_0=|\det K|,\quad
 \rho_b=\left[\operatorname{sgn}(\det K)
 \begin{cases}n-|T|&b\in T,\\1-|T|&b\notin T\end{cases}\right]_q
$$
where brackets denote the least nonnegative residue. For **every** $v=H_0 d$, $d\ge0$,
$$
 v(V)-v(T)-qv(C_0)\ \ge\ D_0^{-1}\sum_b d_b\rho_b .             \tag{27}
$$
First take $d>0$. Merge $T$ into one label of mass $v(T)$, keeping all exterior incoming arcs that hit $T$ and only $C_0$ as exits. Any short cycle lifts using the member of $T$ hit by the incoming edge. All other rows stay strict, so the merged row cannot be strict by minimum order. This proves nonnegativity of $\lambda^TH_0d$, hence of each coefficient by passage to the coordinate vectors. Multiplication by $D_0$ and the adjugate formula above give exactly the indicated integral residues. The same argument works on the reverse since $H_0^T\mathbf1$ is strict there.

For $v=p$ we have $d=(1-P)\mathbf1$. At the new boundary, (25) gives the sharper explicit right side $(sx_j\rho_i+tx_l\rho_k)/D_0$ for $v=x$. In particular a pair $T$ missing both exceptional tails has strictly positive slack, however small $s$ is. For $y$ use the reverse support and the two heads. These inequalities concern the original zero-one incidences, including the two exceptional pairs.

## 4. Green energy on the minimal graph

### PROVED · Exact formulas with holding steps removed

The following calculation covers both the original equalizer and Theorem E. Let $a$ be either $A$ or $(C-I)/q$, $B_a=I+qa$, $B_a v=\mathbf1$ with $v>0$, $P_v=v(V)$ and $h=q-2$. Define
$$
 F^a=J-I-a-a^T,\quad g=F^a v,\quad o=av,\quad
 z=hv+qg,\quad D=z-h\mathbf1=q(g-ho),
 \quad R=B_a\operatorname{diag}v .
$$
Here $R$ is stochastic, $z>0$, and $F^a$ includes the unused fractions on reduced arcs. Write $\delta=q(P_v-1)$. Then
$$
 B_a^Tv=(1+\delta)\mathbf1-D,\quad
 v^TD=P_v\delta,\quad
 N=\operatorname{diag}z-hR,\quad
 (v^TN)_j=v_j[(h+1)D_j-h\delta].
$$
The first equality follows from $z=(qP_v-1)\mathbf1-B_a^Tv$, the second by pairing with $v$, and the last by multiplication.

Use $L=\{D\le0\}$ and $U=\{D>0\}$ only in this section. Set $u_L=0$, $u_U=N_{UU}^{-1}D_U$. The inverse exists and is nonnegative since $\operatorname{diag}(h/z_U)R_{UU}$ has maximum row sum less than one. Also $u_U\le\mathbf1$ since $N_{UU}\mathbf1=D_U+h R_{UL}\mathbf1$. For $j\in U$ one has $g_j>h o_j\ge0$. Removing the holding term gives exactly
$$
 u_j=1-\frac{h o_j}{g_j}+\frac h{g_j}\sum_{k\in U}a_{jk}v_k u_k .
                                                                    \tag{28}
$$
In particular $u_j>0$. Put $a_i^{\rm stop}=(Ru)_i$ and $\ell_i=1-z_i/h$ for $i\in L$. The harmonic extension of the constant one on $L$ is $\mathbf1-u$ and $N(\mathbf1-u)$ vanishes on $U$. Taking its scalar product with $v$ gives the energy of (14),
$$
 \boxed{\mathcal E=h\sum_{i\in L}v_i(a_i^{\rm stop}-\ell_i)
 =\delta(P_v+h v^Tu)-(h+1)\sum_{j\in U}v_jD_j u_j.}             \tag{29}
$$
For the original strict graph this is strictly negative even if $U$ is empty. At the two-arc boundary $v=x$, $\delta=0$ and $D=\mathbf1-C^Tx=C^T(y-x)\ne0$. Its $x$-mean is zero, so **both signs occur**. Therefore (29) is strictly negative there as well. Proving a nonnegative lower bound by independent incidence or induction arguments in this restricted setting would close CH. Simply substituting the right side of (29) is no such argument.

One can express the reciprocal target on the same data. Put $G=N_{UU}^{-1}$, $M=R_{LL}+hR_{LU}G R_{UL}$ and $S=\operatorname{diag}(z_L)-hM$. For $f=h/z_L$, its harmonic extension $w_L=f,\ w_U=hG R_{UL}f$ satisfies $(Nw)_L=Sf=h(\mathbf1-Mf)$. On our strong support $w>0$, since every high vertex has a path to $L$ and the inverse series contains that path. At $P_v=1$, $Mf\le\mathbf1$ would force $w$ constant. Indeed direct expansion and reindexing the incoming term, using $g_i=P_v-1+(h+1)o_i-(a^Tv)_i$, give
$$
 \frac1q\sum_i v_i w_i^{-h-1}(Nw)_i
 =(P_v-1)\sum_i v_i w_i^{-h}
 -\sum_{ij} a_{ij} v_i v_j w_i^{-h}
 \big[(w_i/w_j)^h+h w_j/w_i-(h+1)\big].
$$
The brackets are nonnegative by AM–GM and vanish only at equality of the endpoint values. Nonnegative residuals and strong connectivity force constancy. A positive constant has residual proportional to $D$, impossible on a strict low label. Thus the reciprocal test is also an exact open gate on these two-arc data.

### PROVED · A simultaneous lower bound for weighted gap pumping

For this paragraph use the zero-one support $A$ at minimum order. Take $v=p$ or $v=x$ from (25), $d=Kv\ge0$. Fix $i$, $W=I_i$, $T=O_i$. For $w\in W$ the gaps from $w$ into $T$ are exactly $T\setminus O_w$ since $T\to W$ is empty. With $\lambda_{iw}$ as in (27) for the pair $\{i,w\}$ and all its common successors,
$$
 qv(F_w\cap T)=d_i+v_w+\lambda_{iw}^T v
 \ \ge\ d_i+v_w+D_0^{-1}\sum_b d_b\rho_b^{iw}.                 \tag{30}
$$
Indeed $qv(T)=P_v+d_i-v_i$. For $v=p$, multiplication by $p_w$ and summation recovers the pump in the question with an explicit arithmetic remainder. For $x$ the extra terms are precisely the two impulses. In the fractional matrix unused fractions can only increase the gaps on these pairs.

Here is a version retaining overlaps for **all successor prices at once**. For nonempty $Y\subseteq W$ apply (27) to $\{i\}\cup Y$ and all its common successors. This is a proper set because $T$ is nonempty. Put
$$
 b_Y=\big(d_i+v(Y)+D_0^{-1}\sum_b d_b\rho_b^{\,\{i\}\cup Y}\big)/q .
$$
Then $v(\bigcup_{w\in Y}(F_w\cap T))\ge b_Y$ by the same subtraction. For any nonnegative prices $f_j$ on $T$, put $T_t=\{j\in T:f_j>t\}$. For **each** $t$ choose any packing $\beta_Y(t)\ge0$ with $\sum_{Y\ni w}\beta_Y(t)\le v_w$. One can take a maximizing packing separately on each interval of constant $T_t$. Then
$$
 \sum_{j\in T}v_j f_j\,v(F_j\cap W)
 \ \ge\ \int_0^\infty\sum_{\varnothing\ne Y\subseteq W}
       \beta_Y(t)\,[b_Y-v(T\setminus T_t)]_+\,dt .              \tag{31}
$$
At a fixed level the union within $T_t$ has at least the bracketed mass. Its mass is at most the sum over its members $w$ of $v(F_w\cap T_t)$. The packing constraints bound the weighted sum by $\sum_w v_w v(F_w\cap T_t)$. Interchange the finite sums and integrate to prove (31). Thus repeated use of the same predecessor is explicitly charged.

In particular take prices supported on $j\in T\cap U$ with $f_j=a_{ij}/g_j$ there. In (28) the term $g_j$ in the numerator of $(g_j-ho_j)/g_j$ contains $v(F_j\cap W)$, so (31) supplies a certified part of $(Ru)_i/q$. The other terms are exactly
$$
 \sum_{j\in T\cap U}v_j f_j
 \left[g_j-v(F_j\cap W)-h o_j+h\sum_{k\in U}a_{jk}v_k u_k\right].
$$
Some are signed. Dropping the negative contribution would invalidate the lower bound. Neither (30) nor (31) currently controls the full deficit.

### PROVED · A lower bound from proper induced subgraphs on the same harmonic extension

Continue with either choice of $v$. For nonempty $S\subseteq L$ proper in the whole graph, let $T$ be a terminal strongly connected component of the support induced on $S$. There is a probability $\sigma$ on $T$ satisfying $(B_a)_{TT}^T\sigma\le\mathbf1$. Otherwise the separation argument of Theorem E gives a nonnegative strict witness there, also strict on the zero-one induced subgraph, violating minimum order.

For $0\le t\le1$ set $H_t=\{j:u_j>t\}$, $B_t=V\setminus(S\cup H_t)$ and $P_i^-=\{j:\text{there is a path from }j\text{ to }i\text{ of length }1,\ldots,q-1\}$ in the original graph. Define
$$
 J(S,T,\sigma)=\int_0^1
 \left[1-v(T)-qv(B_t)+q\sum_{i\in T}\sigma_i v(B_t\cap P_i^-)\right]_+\,dt .
$$
Then
$$
       \max_{i\in S}a_i^{\rm stop}\ \ge\
       \sum_{i\in T}\sigma_i a_i^{\rm stop}\ \ge\ J(S,T,\sigma).
                                                                    \tag{32}
$$
Indeed the total internal closed score under $\sigma$ is at most $v(T)$. There are no exits into $S\setminus T$. A successor cannot be in $P_i^-$ by $q$-freeness. Thus the $\sigma$-average transition mass into $H_t$ is at least the bracket, and nonnegative. Integrate the indicator of $u_j>t$ to obtain (32). The same $\sigma$ works at every level.

If $U\ne\varnothing$, list $L$ by increasing $a_i^{\rm stop}$, calling its prefixes $S_m$. All are proper. With any admissible choices $J_m$ for these prefixes,
$$
 \sum_{i\in L}v_i a_i^{\rm stop}\ \ge\
     \sum_m v_{i_m}\max_{k\le m}J_k .
$$
When $L$ is nonempty the last prefix has a strictly positive bound. For $0<t<\min_{j\in U}u_j$ its bracket is $1-v(T)$, positive because $v(V)\le1$ and $T$ is proper. This uses proper-subgraph induction instead of applying it to an enlarged graph. The resulting lower bound has not been shown to reach $\sum_L v_i\ell_i$. Theorem E removes the empty-high-set issue for that next step.

## 5. BARRIER · The first high label alone does not pay

With zero-one adjacency define the two rational numbers
$$
 \mathcal B=\sum_{i\in L}p_i\ell_i,\qquad
 \mathcal A_1=q\sum_{i\in L,\, j\in U}p_i A_{ij}p_j
                    \frac{z_j-h}{z_j-hp_j}.                    \tag{33}
$$
Here the subscript denotes the first high label in (28). The fraction sums all holding steps there. Equation (28) gives $\sum_L p_i a_i^{\rm stop}\ge\mathcal A_1$. A further lower estimate for each $i\to j$ uses just one rectangle,
$$
 G_{ij}=p(F_j\setminus I_i)+
 \max_{z\in O_j\cap F_i}p(O_z\cap I_i)
 \ \le\ g_j,
$$
with empty maximum zero. In fact for $w\in O_z\cap I_i$, $j\to w$ is forbidden by $i\to j\to w\to i$, and $w\to j$ by $w\to j\to z\to w$. Thus replacing the fraction in (33) by $[1-h o_j/G_{ij}]_+$, interpreted as zero at $G_{ij}=0$, gives a lower estimate on $q$-free graphs.

**KILLED.** The inequality $\mathcal A_1\ge\mathcal B$ fails at $q=3$ even with both equalizers positive, separately under saturation and under primeness. The following exact saturated example has a module. Use the interval on seven vertices with steps $1,2$, replace vertex zero by the ten-vertex graph with outgoing bitmasks
$$
 (32,64,640,384,768,30,29,19,7,11),
$$
and retain the six singleton layers in order. Bit $j$ means an arc to $j$, with indices starting at zero. The checks in the lab give $P=1261099/1253488$, $L=\{0,1,2,3,4,12\}$, no ties, and
$$
 \mathcal B=\frac{5851529613}{1571232166144},\qquad
 \mathcal A_1=\frac{3735782473988398411893736108166673548021}
 {1077684631094477590560937080033369937735680}
 <\mathcal B.
$$
The full energy is positive,
$$
 \mathcal E=\frac{588452084737343297050851800709839680004935381}
 {42892723771384723063635741850278226711366175488}.
$$
These finite computations use integer matrix solves and rational arithmetic. The lab verifies saturation by testing all ordered gaps for a reverse two-step path. This shows exactly where the visits to further high labels matter.

**PROVED · Primeness by itself does not repair (33).** For this fixed example put $w=p/P$, take small positive $e$, and let
$$
 \beta=1/P-e,\quad a=(1-e^2)A,\qquad
 \alpha_i=(\beta-3(aw)_i)/w_i,\qquad C=\operatorname{diag}\alpha+3a.
$$
Then $Cw=\beta\mathbf1$ and $\alpha_i=1-e/w_i+3e^2(Aw)_i/w_i\in(0,1)$ for small $e$. The left solution $C^Ty=\beta\mathbf1$ is positive for small $e$ by continuity at $B$, and sums to one. Use the lift of Theorem D with $d=(n\beta-1)/3$, $n_i=nw_i$, $k_i=d-\sum_j a_{ij}n_j$. Here $P\equiv1\bmod3$ since the example has order 16 and $B\equiv I\bmod3$. Choose $e\in3\mathcal R_3$, so all mass and density denominators are coprime to three and $\beta$ is a unit. Taking $n$ divisible by the required denominators including that of $\beta$, and $n\beta\equiv1\bmod3$, is possible. For large $n$ the same support and interval proof gives primeness and 3-freeness. The right equalizer has entries $1/(n\beta)$ and the left one has entries $y_i/(\beta n_i)$.

The new heights on type $i$ are $3/\beta-1-(C^Tw)_i/\beta$. They converge to the old heights as $e\to0$, so the same types stay low or high. In (33) the intertype arc weights become $a_{ij}w_iw_j/\beta^2$ and the fraction at a high type becomes $(z'_j-1)/(z'_j-1/(n\beta))$. Internal arcs cannot cross between low and high. As $e\to0$ and $n\to\infty$ the limiting fraction is $(z_j-1)/z_j$, no larger than the original $(z_j-1)/(z_j-p_j)$. The debt converges to the original debt. The original strict failure therefore persists. The lab also verifies a finite realization by exact type counts with $e=3/10^7$ and $n=6361482751204000000000000000000000$. This graph has safe insertions. **No simultaneous saturated-prime counterexample to (33) is claimed.**

## 6. Exact lab record

Run from this directory with the existing offline environment.

~~~bash
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn2_lab.py
~~~

The script imports the read-only Turn 1 fixtures, exact solver, Green elimination and unrestricted annealer. It checks the following.

* For $k=1,2,3,5$ the projection examples have orders $37,73,109,181$, respectively $10,20,30,50$ displayed roots and $12,47,105,290$ directed triangles. Exact transpose solves give positive left weights. It also checks (17) and the acyclic estimate at every root of four tight intervals.
* The amplification identities are checked on intentionally short-cycle supports at four levels for $q=3$ and two for $q=4$. At the last levels there are 78 and 80 types, respectively. The exact marked masses exceed $937/1000$ and $639/1000$. A 124-vertex integral test is prime with positive left weights. These tests retain short cycles and check the algebra only. For the rank-two identities a directed triangle with losses $1/4,12/7$ on $1\to2,0\to1$ has $x=(7,14,4)/25$, $y=(7,4,2)/13$ and $\mathcal E=-511/8125$. Its inverse is positive, so the computation can use adjacent arcs. The disjointness in Theorem E guarantees positivity even with zero diagonal entries of the inverse.
* The margins $\mathcal A_1-\mathcal B$ on $C_3,C_8^{1,2,3},C_{29}^{1,\ldots,10},C_{59}^{1,\ldots,20}$ at three and $C_8^{1,2}$ at four are $-9/16,-12/25,-174/961,-354/3721,-16/81$.
* The 20 named $q$-free tests include both 31-vertex fixtures, Mirror14, Mirror10, Arc12, the nested and edited substitutions and $C_7^{1,2}[C_4^7]$. Eight have positive debt. The single-rectangle estimate fails on $C_6[C_7,1,1,1,1,1]$ at five, giving zero against debt $1993640/11961578161$.
* The archive contains 1,982 distinct labelled saturated prime cases with $p,r>0$, $p\ne r$. The fresh runs make 27,500 mutation proposals at $q=3$ across eleven orders, with seeds $75263+n$. They target low first-label payment relative to debt, with no reversal constraint. The fresh count excludes the archive and repeated labelled inputs. Floating point guides the proposals. Each counted graph is checked again for eligibility and its payments computed exactly.

| Test family | Cases | Positive debt | Failures of (33)'s payment test |
|---|---:|---:|---:|
| Named $q$-free | 20 | 8 | 0 |
| Archived asymmetric primes | 1,982 | 186 | 0 |
| Additional asymmetric primes | 199 | 20 | 0 |
| Single-block substitutions at three | 60 | 40 | 17 |

The last family uses each of the 15 named 3-free inputs at vertex zero of each tight interval of order $4,7,10,13$. For all 17 failures the lab solves the full Green system and verifies $\mathcal E>0$. Zero debt makes (33)'s payment test automatic. Counts on the first three rows give no evidence for a universal first-label proof after the substitution failures.

## 7. OPEN · One next strike

**Prove the full payment inequality at the two exceptional arcs of Theorem E.** Work at $q=3$, on the original minimum order, with $x$ from (25). In this form the exact target is
$$
 \sum_{i\in L}x_i\sum_{j\in U}a_{ij}x_j u_j
 \ \ge\ \sum_{i\in L} x_i(o_i-g_i),                             \tag{34}
$$
where $u$ is the full solution of (28). This is (29) divided by three on the left-hand energy expression. All the contraction charges in (27)–(31) are supported on two original inverse columns, and every prefix in (32) is proper. When $n\not\equiv2\bmod q$, the diagonal cofactor $2-n\bmod q$ is nonzero, so all diagonal entries of $H_0$ are positive. In this case the construction even permits $s=0$ and $t=1/(H_0)_{lk}\le q$, possibly deleting one arc. The same null-line argument gives distinct positive $x,y$, and (29) still forces negative energy. The scalar calculation requires only nonnegative entries and does not need strong connectivity of the reduced support. The two-arc version avoids a diagonal assumption in the remaining residue class.

What remains is to bound the signed terms following (31) with the full high-to-high transitions retained. The positive variance in (24) establishes the amplified reduction, and the negative energy in (29) specifies the contradiction needed on the minimal support. Neither sign by itself proves (34) from girth. CH(3) remains open here.
