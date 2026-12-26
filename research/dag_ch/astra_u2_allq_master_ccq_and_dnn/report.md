# A threshold separation for the row-closed clique LP and an all-$q$ DNN certificate

## Results

**Target B. The two programs are inequivalent at level one.** For every integer $q\ge46$ there is an outerplanar digraph on $q+3$ vertices of directed girth $q+1$ for which, for **each** of the two masks,
$$
 \boxed{c^*_{\rm CC\text{-}Q\text{-}LP}<1\ \le\ c^*_{\rm DNN}.}
$$
There is also a strongly connected example for every such $q$, with a forward ball requiring at least $\lfloor\lceil q/2\rceil/2\rfloor$ cliques. The separation persists at arbitrarily large minimum degree and vertex connectivity. For $q\ge126$ the strict upper bound holds even with **all positive real scales** and **every missing rectangle with row-closed sides**. The cutoffs are sufficient. No minimality is claimed.

**Target A has an unconditional family result.** Theorem 1 gives explicit rational DNN witnesses at every $q\ge3$ for graphs built around disjoint cycles of arbitrary lengths at least $q+1$, with the attachments specified below. Theorem 2 realizes arbitrary simultaneous intersections of escape cliques at genuine deficit rows in this family. The examples are strongly connected, have girth $q+1$, allow arbitrarily large transitive tournaments inside the escapes, and have unbounded missing chromatic number within each distinguished deficit row's forward ball. Every level-one DNN witness on the examples with $k$ distinguished rows needs rank at least $\lceil k/2\rceil$.

**Unrestricted $\mathrm{LiteralAllQCH}\ q$ remains open here.** The failure lies at the proposed LP step. The examples satisfy the DNN conclusion. This report gives neither a DNN counterexample nor a proof for every digraph of girth $q+1$.

The accompanying `verify_astra_u2.py` is a deterministic, zero-float check of the formulas. The arguments for unbounded parameters are below.

## 1. Conventions and certificate logic

Fix an integer $q\ge3$. All graphs are finite, oriented and nonempty. Write $O(i)$ and $I(i)$ for open out- and in-neighborhoods. The adjacency matrix has the tail as row index. Put
$$
 r=\lfloor q/2\rfloor,\quad e=q-2r,\quad h=r+e,\quad N=q+1,\quad M=I+qA.
$$
A graph is $q$-free if it has no directed cycle of length at most $q$. Let $d$ be directed distance, infinite when there is no path. Start with the Boolean relation
$$
 i=j\quad\lor\quad d(i,j)\le h\quad\lor\quad d(j,i)\le r
 \quad\lor\quad O(i)\cap O(j)\ne\varnothing .
$$
For the twin version also include $I(i)\cap I(j)\ne\varnothing$. Symmetrize its indicator by $\operatorname{Sym}D=(D+D^\top)/2$, obtaining $\Omega^+$ or $\Omega^{\rm twin}$. Write $\Omega$ for either. Its entries lie in $\{0,1/2,1\}$. A clique has all entries one. The missing graph has edges where $\Omega=0$. The lower bounds on its chromatic number below use pairwise zero entries, so they apply also if all half entries are counted as missing.

A level $c$ primal certificate consists of $Q\ge0$ entrywise and a symmetric penalty $P$ with
$$
 Q\mathbf1=c\mathbf1,\qquad R=\Omega-\operatorname{Sym}(QM)-P\ge0
 \quad\text{entrywise}. \tag{1}
$$
In MASTER-DNN, $P\succeq0$. In MASTER-CC-Q-LP, $P$ is a nonnegative combination of
$$
 \rho^{-1}(\rho\mathbf1_U-\mathbf1_V)(\rho\mathbf1_U-\mathbf1_V)^\top,
 \qquad \rho\in\{q,1,1/q\}. \tag{2}
$$
Here row classes consist of vertices with equal **symmetrized** mask rows. The Wave 17 dictionary takes row classes and row closures of $I(w)\cup\{w\}$, also of $O(w)\cup\{w\}$ in twin mode, and forms maximal missing rectangles between such cliques. In the row-seeded version, take the zero entries of one row on the other clique and then all rows vanishing there. Both conventions give sides that are unions of whole row classes. Indeed, membership in the initial cliques and every zero test are constant on a class. The same holds by maximality if all maximal rectangles are used. We prove the upper bound for the larger dictionary allowing **any** such unions with $\Omega|_{U\times V}=0$, without even imposing the clique condition.

Write $X(U,V)=\sum_{i\in U,j\in V}X_{ij}$. For a Farkas upper bound it suffices to give $X=X^\top\ge0$ entrywise and $y$ with $Y=\sum_i y_i>0$ such that
$$
 X_{ij}+q\sum_{v\in O(j)}X_{iv}\ge y_i,\qquad
 2X(U,V)\le \rho X(U,U)+\rho^{-1}X(V,V). \tag{3}
$$
Pair (1) with $X$. The first inequalities give $\langle X,QM\rangle\ge cY$, and the second give $\langle X,P\rangle\ge0$. Thus $c\le\langle X,\Omega\rangle/Y$. No numerical duality theorem is needed. For DNN the analogous test requires $X\succeq0$ as well as entrywise nonnegativity.

For completeness, (2) is PSD. Pairing a level-one DNN witness with $ww^\top$ for a probability vector $w$ gives
$$
 \min_j(Mw)_j\le (Q^\top w)^\top Mw\le w^\top\Omega w\le1.
$$
Taking $w=\mathbf1/n$ gives $\sum_{ij}\Omega_{ij}\ge n(1+q\delta^+)$. Symmetrization preserves the sum. The twin version is the uniform pair-counting assertion, which implies $n\ge1+q\delta^+$ on a $q$-free graph. Graphs with a sink satisfy this last bound directly. This explains how a universal level-one theorem would imply the literal conjecture.

## 2. A signed cycle construction at every cutoff

### Theorem 1

Take any finite collection of disjoint directed cycles of lengths $L\ge q+1$, with cyclic indices $j$ local to each cycle. For each position choose a nonempty block $B_j$ with distinguished vertex $c_j$, and an optional set $G_j$ of additional vertices. These sets partition the graph. Assume the following.

1. $O(c_j)=B_{j+1}$. Every vertex of $B_j$ points to $c_{j+1}$.
2. Every vertex in $G_j$ points to $c_j$.
3. All pairs across $B_j,B_{j+1}$, and across $G_j,B_j$, have mask one.

All other arcs are arbitrary subject to these conditions and $q$-freeness. In particular condition 3 is automatic when the blocks are singletons. It also holds if each nondistinguished member of $B_j$ points to $c_j$ in addition to $c_{j+1}$, by shared targets or direct arcs.

Then (1) holds at $c=1$. Use one signed vector per cyclic position, including positions with $G_j=\varnothing$,
$$
 f_j=\mathbf1_{G_j}+q^{-1}(\mathbf1_{B_{j-1}}-\mathbf1_{B_{j-2}}),
 \qquad P=\sum_j f_j f_j^\top. \tag{4}
$$
All columns of $Q$ outside the distinguished vertices are zero. Thus extra arcs leaving nondistinguished vertices do not alter $QM$. When $G_j\ne\varnothing$, the positive side in (4) has **two different coefficients**, and the two consecutive cycle blocks have opposite signs even though they are visible to each other. This is outside the rule (2).

**Proof.** It suffices to work within one cycle. In the calculation of $W=QM$, a row using weights $x_j$ at $c_j$ has
$$
 W_{uv}=q x_{j-1}+x_j\mathbf1_{v=c_j}\le q x_{j-1}+x_j
 \quad(v\in B_j), \qquad W_{u,G_j}=0. \tag{5}
$$
The weight notation in (5) is local to row $u$. The right side is the hit on the singleton cycle. For $2\le d\le h$, a path of length $d$ from each member of $B_j$ to each member of $B_{j+d}$ exists via the distinguished vertices. The same holds from $G_j$ to $B_{j+d-1}$. All pairs within $B_j$, within $G_j$, and across $G_j,B_{j-1}$ are full by common targets.

**Rows in $B_j$.** Set $\tau_d=2$ for $1\le d\le r$, and $\tau_h=1$ if $e=1$. Thus $\sum_{d=1}^h\tau_d=q$. Starting at $w_h=0$, use
$$
 w_{d-1}=(\tau_d-w_d)/q\quad(d=h,\ldots,2),\quad
 D=1-2/q^2,\quad A_0=2+2/q^2-w_1,
$$
$$
 a=\frac{qD-A_0}{q^2-1},\qquad b=\frac{qA_0-D}{q^2-1}.
$$
Put $a,b,w_1,\ldots,w_{h-1}$ on $c_{j-1},c_j,\ldots,c_{j+h-1}$. Induction gives $0<w_d\le2/q$ for $1\le d<h$. We have $qD-A_0\ge q-2-2/q-2/q^2>0$ for $q\ge3$, and $qA_0-D>0$. The bounds (5) at offsets $-1,0,1,2,\ldots,h$ are respectively
$$
 a,\quad qa+b=D,\quad qb+w_1=2+2/q^2-a,\quad \tau_2,\ldots,\tau_h.
$$
Their sum is $q+1$, hence the row mass is one by summing the singleton hits. The support offsets are distinct since $L\ge q+1$ and $h+2\le q+1$.

On cycle blocks (4) gives $2/q^2$ on the same block, $-1/q^2$ on adjacent blocks and zero elsewhere. Thus the diagonal bound is $D+2/q^2=1$, and the adjacent bound is $(a+2+2/q^2-a)/2-1/q^2=1$. At distances $2,\ldots,h$ the only possible two-way forward hit is the odd antipode $L=2h=q+1$, when each hit is one and the symmetrized mask is one. A single forward hit is at most $2\Omega$. This proves all block-to-block entries.

**Rows in $G_j$.** Form the $h+1$ targets
$$
 (T_1,\ldots,T_{h+1})=(2-2/q,\tau_1,\ldots,\tau_h).
$$
Set $u_{h+1}=0$, $u_i=(T_{i+1}-u_{i+1})/q$ for $i=h,\ldots,0$, and $s=\sum_{i=0}^h u_i$. Then $0<u_i\le2/q$ for $i\le h$ and
$$
 (q+1)s=u_0+\sum T_i=u_0+q+2-2/q>q+1 .
$$
Put $u_i/s$ on $c_{j-2+i}$. The hits starting at block $j-2$ are bounded by $(u_0,T_1,\ldots,T_{h+1})/s$. The final target is at $j+h-1$. In the reverse direction every hit into a $G_j$ is zero. At $B_{j-2}$ the penalty $-1/q$ absorbs half of $u_0/s$ even for a missing pair. At $B_{j-1}$ the penalty $1/q$ fits since $T_1/2+1/q=1$. The remaining bounds follow from the paths just described and condition 3. Between additional vertices the penalty is one within a group and zero across groups. Distinct cycles have no cross hits or penalties. This proves (1). $\square$

**Exact overlap accounting.** If $X$ is any nonnegative symmetric DNN dual matrix satisfying the first inequalities of (3), the certificate gives the identity
$$
 \langle X,\Omega\rangle-Y
 =\langle X,R\rangle+\sum_j f_j^\top X f_j+
 \sum_{i,j} Q_{ij}\big((XM^\top)_{ij}-y_i\big)\ge0. \tag{6}
$$
In particular, the entire sum of row deficits is covered by the sum of row surpluses. All mask entries are budgeted once in (1). The same identity proves a pure LP theorem for this class if the rational squares (4) are added as available generators. It uses no upper bound on the multiplicity of an escape vertex.

### Theorem 2. Arbitrary intersections on simultaneous deficit rows

Let $E_1,\ldots,E_k$ be any nonempty finite sets, with any repetitions and intersections. Write $J=\bigcup_i E_i$. For each symbol $j\in J$ choose a disjoint nonempty set $T_j$ of arbitrary size. There is a strongly connected graph as in Theorem 1, with a single feasible DNN dual having $k$ simultaneous strict deficits, and legitimate single-clique escape witnesses with
$$
 K_i=\{c_{i,h}\}\ \sqcup\ \bigsqcup_{j\in E_i}T_j. \tag{7}
$$
Thus every intersection of two or more of these sets is precisely the union of the corresponding common symbol sets. The private point in (7) is explicit. The sets are possible choices of witnesses, with no uniqueness assertion.

**Construction.** All cycles below have length $N=q+1$.

* Take private cycles $C_i=(c_{i,0},\ldots,c_{i,q})$ and external cycles $D_j=(d_{j,0},\ldots,d_{j,q})$. Add $s_i\to c_{i,0}$. At each $i$ add $c_{i,h-2}\to p_i$ and let $O(p_i)=K_i$. Each $T_j$ is a transitive tournament in any chosen total order, all its vertices pointing also to $d_{j,0}$.
* Add $d_{j,0}\to b_j$ and $b_j\to d_{j,1},d_{j,2}$. For every pair $j,i$, add a separate directed path
$$
 b_j\to u_1\to\cdots\to u_q\to v_1\to\cdots\to v_h\to s_i .
$$
Each $u_a$ also points to $d_{j,2}$, each $v_a$ to $c_{i,0}$. Write $V_i$ for all the $v_a$ on paths ending at $s_i$.
* For each $i,j$, add a separate path $s_i\to l_1\to\cdots\to l_{h-1}\to d_{j,0}$. Each $l_a$ also points to $c_{i,0}$. Write $F_i$ for the internal vertices of all these paths from $s_i$, and $D_0=\{d_{j,0}:j\in J\}$. There are no other arcs.

The graph is strongly connected. Every private cycle reaches some external cycle, each external cycle reaches every private one, and every symbol occurs. Every path vertex, tournament vertex, portal and root can be entered and left. A cycle traveling from an external cycle to a private one traverses the $q$ consecutive $u$'s before it can leave for that private cycle. A return from a $u_a$ to $d_{j,2}$ takes at least as many steps from $d_{j,0}$ as the ordinary two steps. The detours $c_{i,h-2}\to p_i\to c_{i,h}$ and $d_{j,0}\to b_j\to d_{j,2}$ replace two steps by two, and $d_{j,0}\to b_j\to d_{j,1}$ lengthens one step. There are no cycles internal to the tournaments or the paths. Thus the girth is exactly $q+1$.

For Theorem 1 place $p_i$ in the block of $c_{i,h-1}$, and $b_j$ in that of $d_{j,1}$. All other cycle blocks are singletons. Assign $s_i$ and all of $V_i\cup F_i$ to target $c_{i,0}$, the $T_j$ to $d_{j,0}$, and the $u_a$ to $d_{j,2}$. The two neighbors of each enlarged block see its extra member by arcs. There are no additional vertices assigned to either enlarged position. Hence Theorem 1 works even for $\Omega^+$.

**Deficits and the escape law.** In general let $S_i=\operatorname{supp}\Omega_{i,:}$. If $a\in S_i$ satisfies
$$
 X_{ia}+q X(\{i\},O(a)\cap S_i)\le X(\{i\},S_i),
$$
then (3) gives
$$
 y_i\le X(\{i\},S_i)+q X(\{i\},O(a)\setminus S_i). \tag{8}
$$
The last set is a twin clique. Weighted CH on the induced graph is one way to find $a$. Here we give it directly. For odd $q$ the first term in (8) exceeds the mask budget by $\tfrac12\sum_{x:\Omega_{ix}=1/2}X_{ix}$.

For either mask the support at $s_i$ is exactly
$$
 S_{s_i}=\{s_i,c_{i,q},p_i\}\cup\{c_{i,0},\ldots,c_{i,h-1}\}\cup V_i\cup F_i\cup D_0 .
$$
Indeed the forward paths of length at most $h$ reach the stated cycle prefix, $p_i$, the vertices of $F_i$, and exactly at distance $h$ the entrances in $D_0$. Leaving a new path early for $c_{i,0}$ only lengthens the route to that cycle. The backward paths stay in the final $h$ vertices of return paths. Common successors add $c_{i,q}$ and $V_i$, since each first $l_1$ has only $s_i$ as predecessor. Common predecessors add only $c_{i,0}$.

Define weights $w$ on every private cycle equal to $1/q$ at positions $0,\ldots,q-2$, one at $q-1$, zero at $q$. Put $w_{p_i}=0$, $w_{s_i}=1/(2q)$, $w|_{V_i\cup F_i\cup D_0}=0$, and one everywhere else. Then $Mw\ge\mathbf1$, with equality at $c_{i,q}$. The zero-weight path vertices point to $c_{i,0}$, each entrance in $D_0$ has a successor of weight one, and $p_i$ points to $c_{i,h}$ of weight at least $1/q$. Set $X=ww^\top,\ y=w$. For $\eta=1/(2q)$,
$$
 \frac{\sum_x\Omega_{s_i x}X_{s_i x}}{y_{s_i}}=\eta+\tfrac12,\qquad
 \frac{X(\{s_i\},S_{s_i})}{y_{s_i}}=\eta+h/q<1.
$$
Both deficits are strict for every $q\ge3$. Taking $a=p_i$ in (8) gives zero on the left of its local hypothesis, as $w_{p_i}=0$ and every out-neighbor lies outside $S_{s_i}$. This proves (7) with no inductive assumption. The cost of the chosen witnesses may be highly redundant. Equation (6) bounds the total deficits without summing those redundant costs.

Every forward $h$-ball of $s_i$ contains **all** of $D_0$. These vertices are pairwise missing even for the twin mask. Their in- and out-neighborhoods are disjoint across symbols and a path between external cycles has to traverse a return path. Thus each such ball needs at least $|J|$ cliques, which may equal $q$ or be arbitrarily larger. The forward two-ball of $p_i$ also contains the $|E_i|$ corresponding entrances. The transitive tournaments inside the shared sets can independently be arbitrarily large.

**Forced rank.** For each $i$, start $v$ at one everywhere, set it to zero on $\{s_i,p_i\}\cup V_i\cup F_i\cup D_0$, and use the same private cycle weights on $C_i$ as in $w$, except that the weight at position 1 is $(q-1)/q^2$. Then $Mv\ge\mathbf1$. At position 0 this uses $1/q+q(q-1)/q^2=1$, and at position 1 the next weight is at least $1/q$. Since the prefix has $q$ units of doubled mask weight, each value at most $1/q$ and one strictly smaller,
$$
 2\sum_x\Omega_{s_i x}v_x<1.
$$
For any primal (1) at $c\ge1$, pair against $Z=e_{s_i}v^\top+ve_{s_i}^\top$. The $QM$ term is at least one and the residual is nonnegative. Hence $\langle Z,P\rangle<0$, forcing the Gram vector of $s_i$ to be nonzero. Distinct roots are pairwise missing, so the corresponding Gram vectors have pairwise nonpositive inner products.

For a self-contained rank bound, normalize these $k$ vectors and let $H$ be their Gram matrix. Its off-diagonal entries are in $[-1,0]$, whence
$$
 \operatorname{tr}(H^2)\le k-\sum_{i\ne j}H_{ij}
 =2k-\mathbf1^\top H\mathbf1\le2k.
$$
The trace Cauchy inequality gives $k^2\le\operatorname{rank}(H)\operatorname{tr}(H^2)$. It follows directly by pairing $H$ with the orthogonal projector onto its range. Thus $\operatorname{rank}(P)\ge\lceil k/2\rceil$. This lower bound applies to every witness on the same graphs as (7). $\square$

## 3. The separating graphs

### Theorem 3

Let $C=(0,1,\ldots,q)$ be the directed cycle in increasing order modulo $N$. Add two vertices $s,t$ and exactly the four arcs
$$
 s\to2,\quad s\to t,\quad t\to2,\quad t\to3. \tag{9}
$$
Call the resulting graph $H_q$. It is outerplanar, obtained by gluing a triangle along boundary edge $2,3$ and another along $2,t$. Its treewidth is two, as one may triangulate the cycle by a fan then attach the two triangle bags along those edges. The cycle is its only directed cycle.

A strongly connected version $H_q^\star$ adds the following vertices and arcs to (9).
$$
 \begin{split}
 &0\to p_1\to p_2\to\cdots\to p_{2q}\to s,\\
 &p_j\to j,j+1\quad(1\le j\le h),\qquad
 p_j\to 2,3\quad(h<j\le2q),\\
 &p_{j-1}\to a_j,\qquad a_j\to j,j+1
       \quad(2\le j\le h,\ j\text{ even}).
 \end{split} \tag{10}
$$
Commas after an arrow indicate separate arcs. Every new vertex is reachable from 0 and reaches the cycle. Outside $C$ the graph is acyclic. Any excursion from 0 back into $C$ at $i\in\{1,\ldots,q\}$ has length at least $i$, so the girth is still $N$. The $\lfloor h/2\rfloor$ vertices $a_j$ are pairwise missing even for the twin mask. They have distinct predecessors, disjoint target pairs, and a path from $a_j$ to a different $a_k$ must use 0 and has length at least $N-j+k>h$. They all lie in the forward $h$-ball at 0.

For **both graphs**, both masks and every $q\ge3$, Theorem 1 gives $c^*_{\rm DNN}\ge1$. On $H_q$ assign $s,t$ to target 2. In (10) also put $p_1$ in $B_1$, assign $p_j$ for $2\le j\le h$ and each $a_j$ to target $j$, and all later $p_j$ to target 2. The extra member of $B_1$ points to 1 and 2 and is reached from 0. This checks all block conditions.

We prove that the level-one LP is infeasible on both graphs whenever $q\ge46$, and that even allowing all positive scales fails for $q\ge126$.

### 3.1. The mask and a complete reduction of the rectangle tests

For the rest of §3 assume $q\ge46$.

The cycle is a full clique. For odd $q$, two antipodal forward distances of $h$ give a full entry after symmetrizing. The following table gives all entries that will matter. A half column is present only for $e=1$.

| Row | Full columns in $C$ | Half column in $C$ if odd | Remaining columns in $C$ |
|---|---|---|---|
| $s$ | $1,\ldots,r+1$ | $r+2$ | zero |
| $t$ | $1,\ldots,r+2$ | $r+3$ | zero |

Indeed 1 shares target 2, and the forward reaches from 2 or from $2,3$ give the stated intervals. There is no short return from the cycle to $s,t$ in (10). The extra common predecessors there add only already full entries in this table. Also $\Omega_{st}=1$.

Write
$$
 L_0=\{0,h+3,\ldots,q\},\quad m=|L_0|=r-1,\quad z=h+2.
$$
All vertices of $L_0$ have identical mask rows. This follows immediately on (9). For (10) write 0 as position $N$. For $x\in L_0$ and $p_j$ or $a_j$ with $j\le h$, paths from $x$ to that vertex and back have lengths at most $N-x+j$ and $x-j$. These sum to $N$, giving a full entry also in the odd tie case. For $j>h$ there is no path of length at most $h$ from $L_0$ to $p_j$ or back. Reaching $p_j$ requires the chain from 0, and reaching $L_0$ from $p_j$ requires entering $C$ at 2 or 3 and then at least $h$ further steps. Neither common successors nor common predecessors connect $p_j$ to $L_0$. These checks apply to both masks.

We use $X$ zero on every row and column added in (10). After deleting these zero rows and columns from a missing rectangle, any nonzero cross sum must have one side inside $\{s,t\}$ and the other inside $C$, because each is a full clique. A side meeting $L_0$ contains all of it by row closure. The complete list of projected tests needed, up to transposition, is therefore
$$
 (\{s\},L_0),\quad(\{t\},L_0),\quad(\{s,t\},L_0),\quad
 (\{s\},\{z\}),\quad(\{s\},L_0\cup\{z\}). \tag{11}
$$
Allowing this entire list strengthens either dictionary convention. A rectangle with zero cross sum is automatic by nonnegativity.

### 3.2. Rational dual and row inequalities

Use the rational sequence
$$
 v_0=1,\quad v_1=0,\quad
 v_{j+1}=(1-v_j)/q\quad(1\le j<q).
$$
For $j\ge1$, $v_j=(1-(-1/q)^{j-1})/(q+1)$. For $j\ge2$,
$$
 (q-1)/q^2\le v_j\le1/q,
 \qquad v_j\le (q^2-q+1)/q^3\quad (j\ge3). \tag{12}
$$
These bounds follow by substituting the preceding upper or lower bound into the recurrence.

Use parameters $u,a$ from the following table, where
$$
 B=\frac{1+u(1+(q-1)/m)}{q}.
$$

| Dictionary | Range | $u$ | $a$ |
|---|---|---|---|
| Three scales | $q\ge46$ | $10/3$ | $2u/q^2$ |
| All positive scales | $q\ge126$ | $13/2$ | $B^2-1/q^2$ |

Set $x_0=1/q$ and $x_j=(1-u v_j)/q$ for $1\le j\le q$. The complete symmetric certificate on the original vertices is
$$
 X=
 \begin{pmatrix}
 J_N & u v & x\\
 u v^\top & a & 0\\
 x^\top & 0 & 1/q^2
 \end{pmatrix},\qquad
 y_C=N\mathbf1,\quad y_s=u,\quad y_t=(q+1-u)/q. \tag{13}
$$
The order is $C,s,t$. Pad both $X$ and $y$ by zeros for (10). Every entry is nonnegative, since $u/q<1$. Here and below $J_N$ denotes the all-ones matrix.

We check the first part of (3) by rows.

* In a core row $i$ every cycle column gives $q+1$. Column $s$ gives $u v_i+q(1+x_i)$, equal to $q+1$ for $i\ge1$ and larger for $i=0$. Column $t$ and every added column give at least $2q$.
* In row $s$ the cycle columns give $u(v_j+qv_{j+1})$ with cyclic indexing. The factor is one up to column $q-1$ and at least one at column $q$. Columns $s,t$ work because $qv_2=1$. Each added vertex points to a pair of consecutive core vertices $j,j+1$, $j\ge1$, with $q(v_j+v_{j+1})\ge1$.
* In row $t$ the cycle columns $1,\ldots,q-1$ give $x_j+qx_{j+1}=(q+1-u)/q$. Columns 0 and $q$ give $1+1/q$ and $x_q+1$. Column $s$ gives $q(x_2+q^{-2})=(q+1-u)/q$. Column $t$ and every added column give at least $2(1-u/q)>1$.
* The zero rows have zero floors.

### 3.3. Three scales

Use $u=10/3$, $a=2u/q^2$. In (11) orient the small side $U\subseteq\{s,t\}$ first and the cycle side $V$ second. Then $X(V,V)=|V|^2$ and
$qX(U,U)\le(2u+1)/q<1$.
It follows that the least of the three right sides in (3) is attained at $\rho=q$. This follows by subtracting the right side for $q$ from those for 1 and $1/q$.

For $U=\{s,t\}, V=L_0$, the cross sum is
$$
 X(U,V)=u+m/q+u(1-1/q)\sum_{j\in L_0\setminus\{0\}}v_j
 \ \le\ u+m/q+u(m-1)(q^2-2q+2)/q^3
$$
by (12). Write $q=2m+\delta$ with $\delta=2+e$. Substituting this upper bound, $q$ times the slack of (3) is at least
$$
 m^2+2u+1-2uq-2m-2u(m-1)(1-2/q+2/q^2)
 =m(m-22)+(4-2\delta)u+1+
       4u\frac{(m-1)(q-1)}{q^2}. \tag{14}
$$
Here $m\ge22$. For even $q$ the expression is positive. For odd $q$, the last term is at least
$$
 \frac{40}{3}\frac{21}{47}\frac{46}{47}>\frac{17}{3}=2u-1,
$$
since $(m-1)/(2m+3)$ increases with $m$. Thus (14) is positive in both cases.

Removing $t$ from $U$ saves at least $2m(1-u/q)/q\ge1/q$ on the left and costs $1/q$ on the right. The test with $U=\{t\}$ alone follows from $2m/q\le m^2/q$. Extending $L_0$ by $z$ for $U=\{s\}$ adds at most $2u/q$ on the left and $(2m+1)/q$ on the right. Finally $2uv_z\le 2u/q=qa$ pays for $V=\{z\}$. This checks the entire list.

### 3.4. Every positive scale

Use $u=13/2$, $a=B^2-1/q^2$ for $q\ge126$. Over any of the three cycle sides in (11), the average of $u v_j$ is at most
$$
 \frac{u}{q}\left(1+\frac{q-1}{m}\right)=B-1/q.
$$
Indeed only column 0 can exceed $u/q$, and if present it is averaged over at least $m$ columns. The average of $x_j$ is at most $1/q$. For $U=\{s\},\{t\},\{s,t\}$ the squares of the respective bounds $B-1/q,1/q,B$ are at most $a,1/q^2,a+1/q^2$. Since $X(V,V)=|V|^2$, this proves
$$
 X(U,V)^2\le X(U,U)X(V,V).
$$
Multiplying (3) by $\rho>0$ reduces the claim to a nonnegative quadratic with nonpositive discriminant. Thus even a continuum of ratios passes the dual tests.

### 3.5. Exact strict gap

Let
$$
 d=1-2\sum_{j=2}^{r+1}v_j-e v_{r+2}
  =\frac{q-1+[2-e(1+1/q)](-1/q)^r}{(q+1)^2}
  \ \ge\ \frac1q-\frac3{q^2}. \tag{15}
$$
The equality is a finite geometric sum. For the bound, the oscillating term has magnitude at most $1/q$, and replacing it by $-1/q$ gives the stated inequality after multiplication by $q^2(q+1)^2$.

The total floor is $Y=N^2+u+(q+1-u)/q$. Write $G=Y-\langle X,\Omega\rangle$. The cycle block cancels. The $s$ cross cost is $u(1-d)$, and the $t$ cross cost is
$$
 \frac{q+4}{q}-\frac{u}{q}\big[1-d+(2-e)v_{r+2}+e v_{r+3}\big].
$$
In particular **the exact Farkas upper bound is $1-G/Y$**, with
$$
 \begin{split}
 G&=u(1-1/q)d+\frac{u}{q}\big[(2-e)v_{r+2}+e v_{r+3}\big]
          -\frac3q-a-\frac1{q^2}\\
 &\ge \frac{u-3}{q}-\frac{2u}{q^2}+\frac{u}{q^3}-a-\frac1{q^2}.
 \end{split} \tag{16}
$$
The inequality uses (12) and (15). The padded vertices contribute zero to both quantities.

* At the three scales, the last line is $(q-43)/(3q^2)+u/q^3>0$. For example the **49-vertex** graph $H_{46}$ has $Y<2214$ and $G>1/2116$, so its optimum is strictly below $1-1/5{,}000{,}000$. Formula (16) gives the stronger exact ratio.
* At all scales, $q^2G\ge (u-3)q-2u-(qB)^2+u/q$. For even $q\ge126$, $qB\le1+u(3+1/60)$ since $1/m\le1/60$. For odd $q\ge127$, $qB\le1+u(3+1/30)$ since $2/m\le1/30$. The rational comparisons
$$
 13+[1+(13/2)(3+1/60)]^2<441,\qquad
 13+[1+(13/2)(3+1/30)]^2<889/2
$$
give strict positivity, using $(u-3)126=441$, $(u-3)127=889/2$.

For a concrete exact value, (13) on $H_{46}$ gives the following upper bound, also valid on the 152-vertex $H_{46}^\star$.
$$
 c^*_{\rm CC\text{-}Q\text{-}LP}\le
 \frac{615238911719405653480847964662830200540745145}
      {615239098196530931284367418915852508999974912}<1 .
$$
Equations (11)–(16) prove the separation for both graphs and masks. $\square$

### 3.6. The missing test

At the three scales take $f=e_s+(e_1-e_0)/q$. On (13),
$$
 f^\top X f=a-2u/q<0.
$$
The same strict inequality holds for the all-scale choice since $qB<21$ and $2uq>441$. This identifies a failed PSD test directly. The core block is constant, so its contrast $e_1-e_0$ has zero quadratic cost, yet the cross entries from $s$ to 1 and 0 differ by $u$. Missing rectangles average column 0 over $L_0$. Varying the scale cannot undo that averaging. Theorem 1 extends this signed difference to whole groups and accounts for its cost by the two adjacent cycle equations.

The example also explains why an individual escape bound is insufficient to justify a dictionary step. The missing pair $(s,0)$ would require $2u\le qa+1/q$ at scale $q$ if singleton tests were allowed there. This fails for both parameter choices. In (11) the side containing 0 must also contain every other member of $L_0$. Closing a set changes both its cross sum and its internal sum. The proof of (8) stays valid, including its odd half-entry correction.

## 4. Order, minimum degree and substitution

**Corollary 4.** For each $q\ge46$ the separation holds at every order $n\ge q+3$, and with strong connectivity at every order $n\ge3q+3+\lfloor h/2\rfloor$. It also holds on strongly connected graphs of arbitrarily high minimum in- and out-degree, and arbitrarily high vertex connectivity. The all-scale conclusion extends in the same way for $q\ge126$.

For the order assertion add any number of vertices pointing to $2,3$ to (9), each with no incoming arcs. In (10) add any number of copies of the branch $p_1\to a_2\to\{2,3\}$ instead. These have the same distance bounds as the original branch. In either case they preserve equality of the rows in $L_0$, and the entries on $C\cup\{s,t\}$ do not change. Give them zero dual rows and target 2 in Theorem 1. This proves the order assertions. Outerplanarity is claimed only for (9) itself.

For the degree assertion, more generally replace each vertex $i$ of a separating graph by a nonempty $q$-free graph $D_i$ admitting a probability vector $\pi_i$ with
$$
 M_{D_i}\pi_i=M_{D_i}^\top\pi_i=\mathbf1 .
$$
Insert all arcs between blocks prescribed by the base arcs. Write $B_0$ for the vertex-by-block indicator and $S$ for the block-by-vertex matrix whose row $i$ is $\pi_i^\top$ on its own block, zero elsewhere. Then $S B_0=I$. With a prime denoting the enlarged graph, we have
$$
 \Omega'=B_0\Omega B_0^\top,\qquad
 S M'=M B_0^\top,\qquad M'S^\top=B_0M. \tag{17}
$$
Within each block all pairs share an external out-neighbor. Between distinct blocks, paths project after internal steps are deleted, and every base path lifts. A common neighbor in one endpoint block implies a base arc, already full. This proves the mask equality. A short cycle would either be internal or project to a positive closed walk of no greater length. The other two identities follow by summing rows and columns within each block.

Lift the DNN certificate by $Q'=B_0QS,\ P'=B_0PB_0^\top$. Equation (17) lifts (1) exactly. Conversely, compression by $Q=S Q' B_0,\ P=S P' S^\top$ preserves any DNN level, so the DNN optimum is unchanged. For the LP upper bound use
$$
 X'=S^\top X S,\qquad y'=S^\top y .
$$
Equation (17) gives $X'M'^\top=S^\top XM^\top B_0^\top\ge y'\mathbf1^\top$. Both $Y$ and the mask objective are unchanged. Every row-closed missing rectangle upstairs is a union of blocks on each side, projecting to a row-closed missing rectangle downstairs. Its three block sums in (3) agree exactly with their projected values. This transports the obstruction even with all positive scales in the stated range. It also shows that the rank lower bound of Theorem 2 persists under these substitutions by compression.

For an explicit choice use the directed circulant of order $qd+1$ with steps $1,\ldots,d$, for any positive integer $d$. The uniform probability works by regularity. At most $q$ steps advance a positive distance at most $qd$, so there is no short cycle. With this common block size on the strong example, every vertex has at least $qd+1$ incoming and outgoing neighbors outside its block. Deleting fewer than $qd+1$ vertices leaves every block nonempty and the graph strongly connected by lifting base paths, including a positive return walk for two vertices of the same block. $\square$

## 5. Reproduction and scope

Run from the repository root.

```bash
/home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_u2_allq_master_ccq_and_dnn/verify_astra_u2.py
```

The verifier uses only standard-library integers and `fractions.Fraction`. It recomputes directed distances, girth, strong connectivity where asserted, both masks, the relevant row equalities, all row inequalities, all five projected rectangles and the full objective. For the all-scale case it checks the squared inequality. It constructs $Q$ and the signed Gram sum and compares all entries in (1) after clearing denominators. The incidence tests check the exact supports, both strict deficits, the chosen witnesses, shared sets, forward-ball independent sets and localized rank tests. It also checks (17) directly on substitutions of up to 794 vertices. The finite cases are regression checks. The unbounded ranges follow from the displayed identities and inequalities.

The source conventions are those of the local Wave 17 S2 report, §§1.1, 1.5 and 3.1, the Wave 16 S2 report, §§2–3, and Cycle 5 Carbon A, §2. The ledger entries D75 and W69 concern narrower certificate restrictions and the need for unbounded rank. No earlier numerical survival claim or unproved induction hypothesis is used. These are mathematical proofs with a Python checker. No Lean compilation or formalization is claimed.

