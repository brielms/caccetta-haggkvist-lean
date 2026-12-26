# Signed contrasts on overlapping cycles and returns between directed shells

## Results and limits

* **Bare mask.** With score matrix $I+qA$, the bare $\Omega_{q+1}$ LP has optimum **at least $5001/5000$** on every sinkless $\mathrm{QFree}(q+1)$ graph for $3\le q\le9$, at every order. The new cutoffs relative to Astra U1 are $7,8,9$. The worst optima at $q=3,4,5$ are exactly $10/9,69/64,132/125$, attained even on strongly connected graphs. At every cutoff the universal bare problem is equivalent to a one-center problem (§7.4). A genuine failure of strict closure would give a literal CH counterexample at the same cutoff (§7.5). A rational shell profile of cost $997/1000$ at $q=10$ satisfies a relaxation of the new inequalities. This is a limit of that calculation only.
* **All cutoffs with a structural hypothesis.** The optimum is strictly above one for every $q\ge3$ when the last two shells contain a sink component at each prefix, in the hereditary sense of §8. For $q\ge20000$ three shells suffice. This allows components with returns between shells. The cutoff for three shells is just a sufficient bound.
* **DNN.** Both families of Astra U1's D83, including the 1,106-vertex graph, admit explicit level-one certificates even for the shared-successor mask. The basic D84 graph has minimum penalty rank **one**. For every $q\ge3$ the construction in §3 applies to branching cores with overlapping directed cycles, arbitrary extra arcs out of the attached groups subject to the stated conditions, and entrances from the core. Strongly connected examples have minimum rank **exactly $k$** for every $k\ge1$, for both masks. Their cores cannot be represented by the distinguished disjoint cycles of Astra U2. A separate short proof covers all sinkless transitive-triangle-free graphs for $q=3,4$.
* I have neither an unrestricted DNN proof nor a PSD nonnegative counterexample. The general bare question for $q\ge10$ and unrestricted CH remain open here. All rank statements concern the PSD penalty at level one. No assertion relies on a floating-point solver.

## 1. Conventions and dual tests

Graphs are finite, nonempty and simple. $\mathrm{QFree}(l)$ excludes directed cycles of lengths at most $l$, equivalently positive closed walks of those lengths by taking a shortest nonempty closed subwalk. Write $O(v),I(v)$ for successors and predecessors, $d$ for directed distance (possibly infinite), $A$ for tail-row adjacency, $M=I+qA$, and $\operatorname{Sym}(T)=(T+T^\top)/2$.

At parameter $p$ start with the Boolean indicator of
$$
 d(i,j)\le\lceil p/2\rceil\quad\text{or}\quad d(j,i)\le\lfloor p/2\rfloor .
$$
It includes the diagonal. For $+$ add a shared successor, and for twin add both shared-successor and shared-predecessor tests, all by Boolean union. Symmetrize **after** union to obtain $\Omega_p$. A full pair has entry one. A clique has every pair full.

A certificate of level $c$ has
$$
 Q\ge0,\quad Q\mathbf1=c\mathbf1,\qquad
 \operatorname{Sym}(QM)+P\le\Omega_p. \tag{1}
$$
All inequalities except PSD are entrywise. In MASTER-DNN use $p=q$, either completed mask, and $P\succeq0$ with signed off-diagonal entries allowed. In the bare LP use $p=q+1$, no additions, $P=0$. Write $c^*$ for the maximum level.

For symmetric $X\ge0$ let $y_i=\min_j(XM^\top)_{ij}$. In the DNN test additionally require $X\succeq0$. Then (1) is feasible at a prescribed $c\ge0$ exactly when
$$
 c\sum_i y_i\le\langle X,\Omega_p\rangle \quad\text{for every such }X. \tag{2}
$$
Indeed, for $P=\sum f f^\top$ the right side minus the left is the sum of the pairing with the nonnegative residual, $\sum f^\top Xf$, and $\sum Q_{ij}((XM^\top)_{ij}-y_i)$. Conversely add the allowed penalty cone and the nonnegative symmetric cone to the compact convex set of symmetrized products at level $c$. This sum is closed. In a convergent sequence the two cone summands have bounded nonnegative diagonals, so the PSD summand is bounded by its two-by-two minors and then the other summand is bounded too. Strict separation from a missing mask gives a functional nonnegative on both cones, hence the indicated $X$ (test rank-one squares for the PSD condition). Minimizing independently on each row gives (2).

For a nonnegative vector $w$ the test $ww^\top$ at level one gives $\min_j(Mw)_j\le\sum_i w_i$ by $\Omega_p\le J$, with $J$ all ones. Call this weighted CH at $q$. Setting $w=\mathbf1$ gives $1+q\delta^+\le |V|$. A sink settles weighted CH directly and caps the bare LP at one by a singleton test. Strict bare statements assume no sinks.

The two preceding obstructions fail different PSD tests. In D83 a free entry $X_{iv}=Y>0$ with $X_{vv}=0$ gives a principal determinant $-Y^2$. In D84 the core block is $J$, so $e_1-e_0$ has squared norm zero and must pair to zero with every vector in a PSD matrix. The proposed entries give $X_{s1}-X_{s0}=-u$. In particular $(e_s+(e_1-e_0)/q)^\top X(e_s+(e_1-e_0)/q)=X_{ss}-2u/q$. Rejecting these two matrices alone would leave other duals possible. The primals below exclude **every** DNN separator on the graphs to which they apply.

## 2. Dense blocks and a certificate for both D83 families

### 2.1 A general block test

Partition a graph into cells $D_i$ with internal mask entries at least $a_i>0$. Let $\pi$ be a probability on vertices and $\beta_i=\max_{v\in D_i}(\pi^\top M)_v$. A sufficient condition at level one is
$$
 \sum_i\frac{\beta_i}{a_i}+
 \sqrt{\left(\sum_i\frac1{a_i}\right)
       \left(\sum_i\frac{\beta_i^2}{a_i}\right)}\le2. \tag{3}
$$
Take constant rows $\pi^\top$ and lift the cell matrix
$\operatorname{diag}(a)-\operatorname{Sym}(\mathbf1\beta^\top)$ to the vertices by duplicating its rows and columns. This gives (1) even allowing a zero budget on every cross pair. To see positivity, scale by $\operatorname{diag}(a_i^{-1/2})$ on both sides. The subtracted form is $(u^\top z)(v^\top z)$ with $u_i=1/\sqrt{a_i}$, $v_i=\beta_i/\sqrt{a_i}$. Its maximum on the unit sphere is at most $(u^\top v+\|u\|\|v\|)/2$, by expanding the square of the sum of the two normalized vectors and discarding the difference square. This proves (3). Partial internal budgets can thus leave room for further squares.

### 2.2 Explicit gluing at a four-cycle

Here $q=3$ and the mask hypotheses use $\Omega_3^+$. Partition the vertices into roots $R$ of size $n\ge 10$, a nonempty private set $D$ with $z\in D$, a set $E$, and a directed four-cycle $u_0,u_1,u_2,u_3$. Assume the following conditions.

* Each root points only into $D$, and each private vertex has at most one root predecessor. Distinct roots have mask at least $1/2$, and $D$ is a clique.
* The cycle vertices have exactly their cycle arcs and the additional arc $u_2\to z$. Every member of $E$ points to $u_0$. Other outgoing arcs of $D,E$ are unrestricted subject to $\mathrm{QFree}(3)$.

Use uniform rows on $R$ for all of $R\cup D$. On $u_i$ put masses $1/18,11/18,1/3$ at $u_{i-1},u_i,u_{i+1}$ respectively (cyclic indices). Each row of $E$ uses $1/3,1/9,5/9$ at $u_0,u_2,u_3$. Write $e_v$ for a coordinate vector and $\mathbf1_S$ for an indicator. Use
$$
 P=\frac2n(\mathbf1_R-\mathbf1_D)(\mathbf1_R-\mathbf1_D)^\top+
       \sum_{i=0}^3 f_i f_i^\top,\qquad
 f_i=\frac{e_{u_{i-1}}-e_{u_{i-2}}}{3}
       +[i=0](\mathbf1_E-e_z/4). \tag{4}
$$

Here and below a hit means an entry of $W=QM$. Within $R\cup D$ the hits into roots are $1/n$, those into $D$ at most $3/n$. With the first square, the symmetrized totals are at most $3/n$ on roots, zero across and $5/n$ on $D$, with $1/16$ more at $z,z$ from the last squares. They fit. No such row hits $E$ or the cycle.

Within the cycle the four hits at offsets $-1,0,1,2$ are $1/18,7/9,13/6,1$. The cycle penalty has diagonal $2/9$, adjacent values $-1/9$ and zero opposite, so all symmetrized totals are one. Rows of $E$ hit $u_0,u_1,u_2,u_3$ by $2,1,1/9,8/9$ respectively. Adding twice the cross penalty changes the last two to $1/9-2/3,8/9+2/3$. The available doubled budgets are at least $2,1,0,2$, the last by a common target. The group $E$ itself is a clique and uses its unit penalty. Finally the doubled totals against $z$ from $u_0,u_1,u_2,u_3,E$ are
$$
 0,\quad 1,\quad 11/6+1/6,\quad 1/6-1/6,\quad 1/3-1/2 .
$$
The two positive totals fit by the two-step path and direct arc. This proves (1) for $+$, hence also twin.

### 2.3 Application to D83

For clarity the following specifies the two inputs. Use $n=7g+1$ roots modulo $n$, grouping the other roots at each $i$ by offsets $pg+1,\ldots,(p+1)g$ into $G_{ip}$, $p=0,\ldots,6$. Write $p_i(j)$ for the group index. The private vertices of $i$ are $c_{ip}$, $t_{ij}$ for $j\ne i$, and $z_i$. Use $E=\{e_i\}$ and the four-cycle of §2.2 with $z=c_{00}$.

* Root $i$ points to its $c,t$ vertices. Each $t_{ij}$ points to $c_{i,p_i(j)}$ and all roots except $i,j$.
* Vertex $c_{ip}$ points to $c_{i,p+1},c_{i,p+2}$ modulo seven, to roots outside $\{i\}\cup G_{ip}$, to $e_j$ for $j\in G_{ip}$ and, when $p=0$, to $z_i$. Vertex $z_i$ points to every other root and $c_{i1},c_{i2},c_{i+1,0}$. Each $e_i$ points to $u_0$. This is the first family, $g\ge4$.
* In the second family, $g\ge7$, replace $z_i$ by $s_i$ pointing only to the other roots. Add $i\to s_i$. In the $c$ rows replace the two cyclic arcs and any arc to $z_i$ by $c_{ip}\to s_i$.

Any two private vertices share a root target since each omits at most $g+1<n/2$ roots. All distinct roots reach one another in two steps, and the root predecessor condition is immediate. Thus (4) applies. For the graph checks, roots communicate and reach all vertices, with the cycle returning via $u_2$. A cycle meeting the four-cycle uses at least four arcs, including any excursion via $e_i$. A short cycle using $z_i$ would need a return to its only predecessor $c_{i0}$ within two steps, impossible from its list. Elsewhere two roots cost at least four steps and the ordinary private steps within one owner cannot return to that owner. Without roots, $t$ has no predecessor, and the remaining private part is acyclic in the second family or advances by one or two modulo seven in the first. In particular the graphs are strongly connected and $\mathrm{QFree}(3)$. Their orders are $n(n+9)+4$.

### 2.4 Arbitrary substitution factors

For either completed mask and any sinkless base, the scalar substitution formula of Astra U6 extends to the whole PSD cone. In a complete substitution $G[H_i]$ put $t_i=\max_{w\in\Delta}\min_v(M_{H_i}w)_v$ and $\bar M=\operatorname{diag}(t_i)+qA_G$. Then the DNN optimum upstairs equals the optimum with $\bar M$ and the base mask downstairs. In particular $t_i\le1$ suffices to lift any ordinary level-one witness, including (4).

Indeed let $L$ be the vertex-by-cell indicator. The mask upstairs is $L\Omega L^\top$ since different-cell paths project and lift, a common neighbor within one endpoint cell already implies a base arc, and each cell shares an external successor. For each cell take maximizing weights and minimizing row probabilities from finite minimax, stored as columns of $U$ and rows of $S$, respectively, zero elsewhere. Then $U^\top L=SL=I$, $M' U\ge L\bar M$ and $SM'\le\bar M L^\top$, where $M'$ is the upstairs matrix. Lift by $(LQS,LPL^\top)$ and compress by $(U^\top Q'L,U^\top P'U)$. These operations preserve row sums and the required inequalities by nonnegativity and PSD congruence. Neither increases penalty rank. Short cycles crossing cells would project to short closed walks. For example the circulant on $qd+1$ vertices with steps $1,\ldots,d$ has $t_i=1$ by both uniform strategies and is $q$-free by the step sum. This covers lifts of unbounded minimum degree.


## 3. A signed construction on branching cores

### 3.1 Hypotheses

Let $q\ge3$, $h=\lceil q/2\rceil$, and let the full graph be $\mathrm{QFree}(q)$. Partition it into a core $C$ and groups $G_t$ indexed by distinct marked vertices $t\in C$. Impose the following conditions.

1. In $C$ every vertex has a predecessor and successor. No two distinct successors of the same core vertex in $C$ are joined in either direction by a core path of length $1,\ldots,h$. In particular this holds if every core arc advances one layer modulo any $L\ge q+1$, with arbitrary omissions.
2. For each mark choose $p_t\to v_t\to t$ in the core, with the triples vertex-disjoint and the first two vertices having exactly the displayed successors in the full graph. Choose a core predecessor $\tau(i)$ at each core vertex, with $\tau(t)\ne v_t$.
3. Every $g\in G_t$ points to $t$. For any entrance $z\to g$ from $C$, require $z\to t$, and require $\tau(i)=z$ only if $i=t$. There is no other condition on arcs out of the groups beyond the stated girth and target.
4. For the $+$ conclusion require that $i$ and each other core successor of $\tau(i)$ form a full pair in that mask. This is automatic for twin by common predecessor.

The assertion is (1) at level one with **one square per group**. In particular the core may contain overlapping cycles and branching ears. The proof uses no cycle decomposition.

### 3.2 Formulas

Set $T_d=2$ for $1\le d\le\lfloor q/2\rfloor$, and $T_h=1$ for odd $q$. Put $w_h=0$, $w_{d-1}=(T_d-w_d)/q$ for $d=h,\ldots,2$, and
$$
 a=\frac{q-2+w_1}{q^2-1},\quad b=1-qa,\quad
 m=\frac{2-w_1}{q},\quad n=\frac{1-m}{q+1},\quad
 s=\frac{n+a}{2},\qquad \delta=\frac{s^2}{q-1}.
$$
The needed identities are
$$
 qa+b=1,\qquad a+qb+w_1=2,\qquad
 m=b+a/q,\qquad n=a(q-1)/q,\qquad
 a+b+\sum_{d=1}^{h-1}w_d=1. \tag{5}
$$
The last follows by summing the hit equations, since $\sum T_d=q$. Backward recursion gives $0<w_d\le2/q$ for $1\le d<h$, so $0<a\le1/(q+1)$, $b>0$, and $m\ge 2(q-1)/q^2>a$. Thus $0<s<a$, $q\delta<a$.

Use the penalty
$$
 P=\sum_t f_t f_t^\top,\qquad
 f_t=\mathbf1_{G_t}+s(e_{v_t}-e_{p_t}). \tag{6}
$$
At $i\in C$ choose any forward walk $i=i_0,i_1,\ldots,i_{h-1}$ in $C$. Put $\delta_i=\delta$ at the marked $p_t,v_t$ and zero otherwise. Assign the row masses
$$
 a-\delta_i\ \text{at }\tau(i),\quad b+\delta_i\ \text{at }i,\quad
 w_d\ \text{at }i_d\quad(1\le d<h).
$$
For $g\in G_t$ put $n+a,m-a$ at $p_t,v_t$, and $w_1,\ldots,w_{h-1}$ along any core walk starting at $t$, including $t$ itself. Equations (5) give nonnegative unit rows, since $n+m=a+b$. All group columns vanish.

### 3.3 Entry check

In this entry check a forward distance denotes the length of the walk producing a hit. A shorter path can only increase the available mask budget. In a forward core walk, outgoing core sets of distinct positions used for hits through distance $h$ are disjoint. Indeed a repeated target at positions $l<d$ is either the next vertex after position $l$, giving a short return, or a distinct sibling of that next vertex reached from it in $d-l$ steps. The same disjointness holds for group targets by replacing an entrance to $G_t$ by the arc to $t$. Direct weights along the walk coincide only with the intended preceding hit. A reverse mass at $\tau(i)$ contributes directly there and by $q$ times the mass to its successors. A forward core hit cannot coincide with $\tau(i)$ by girth, nor with a distinct core sibling by hypothesis 1.

For core pairs the diagonal hit is $1-(q-1)\delta_i$, exactly paying (6). A forward hit at distance one is at most $2-a+q\delta_i$ and the opposite direct reverse hit is at most $a-\delta_j$ if $\tau(j)=i$, zero otherwise. At $p_t\to v_t$ the combined excess is $(q-1)\delta=s^2$, paid by $2P_{p_tv_t}=-2s^2$. At $v_t\to t$ there is no opposite direct reverse hit and $q\delta<a$. These are the only arcs leaving shifted vertices. At a forward distance $d=2,\ldots,h$ the bound is $T_d$. Two opposing forward hits require odd $q$ and both lengths $h$, so both are at most one and the pair is full. With one hit, its length alone pays $T_d$ in doubled budget. Reverse hits at siblings cost at most $qa<1$ each, on full pairs, with no forward overlap. This settles all core pairs.

Fix $g\in G_t$, abbreviating $p_t,v_t$ by $p,v$. Its hits at $p,v,t$ are
$$
 2s,\qquad q(n+a)+m-a,\qquad 2-qa.
$$
At $p$ the negative cross term cancels the hit. At $v$ the hit plus $2s$ is $1+qa<2$ and the pair shares target $t$. At $t$ the reverse hit from $\tau(t)$ to $g$ costs at most $qa$. Hits beyond $t$ are bounded by $T_d$ at distance $d=2,\ldots,h$ from $g$, by the same disjointness. They cannot revisit $p,v,t$, since a walk from $t$ of length at most $h-1$ to one of them gives a return of length at most $h+1\le q$ (for $t$ take positive length).

For clarity, a forward hit from a core row $i$ to $g$ gives a core path to $t$ of the same length at most $h$ ending through an entrance $z$. Its start cannot be $p$ or $v$ because those go exclusively to $t$ via the marked chain, with no entrance, and a detour would require a short return. Nor can it be $t$ or a later core hit from $g$, since the two paths would close in at most $2h-1\le q$ steps. As a lone hit it fits, since at distance one the entering vertex is unshifted and the bound is $qb<2$. Reverse hits into the group occur only at $i=t$. Finally a forward hit from $G_t$ to $G_{t'}$ gives a core walk $t\to t'$ of positive length at most $h-1$, excluding equality and opposite hits by girth. Within a group the unit square fits by the common target. This exhausts the entries and proves the theorem.

### 3.4 An exact minimum rank on strongly connected examples

Here is a useful general rank test. If $S$ is pairwise missing and a **single** $x\ge0$ satisfies
$$
 Mx\ge\mathbf1,\qquad 2(\Omega x)_s<1 \quad(s\in S), \tag{7}
$$
then every (1) with $c\ge1$ has $\operatorname{rank}P\ge|S|$. Write $P$ as a Gram matrix of $p_i$. Testing row $s$ against $x$ gives $\langle p_s,\sum x_i p_i\rangle<0$, since $(QMx)_s\ge1$ and the other direction is nonnegative. Distinct $p_s$ have nonpositive inner products by (1). In any dependence, separate positive and negative coefficients to get two equal nonnegative combinations on disjoint supports. Their common squared norm is at most zero. A nonempty positive combination cannot vanish by the strict common projection. Thus they are independent.

For any $k\ge1$ put $N=q+1$. Take cycles $E$ and $C_i$ ($1\le i\le k$) of length $N$ indexed from $0$ to $q$, and write $C_i[d]$ for a position. Include exactly the following extra arcs, using fresh vertices $a_i,b_*,z_{ij},s_i$.
$$
\begin{gathered}
 C_i[q]\to a_i,\quad a_i\to C_i[1],E[0],\qquad
 E[0]\to b_*\to E[2],\qquad E[1]\to C_i[3],\\
 E[0]\to z_{i1}\to\cdots\to z_{i,3N}=Z_i,\qquad
 z_{ij}\to E[(j+1)\bmod N],\\
 Z_i\to C_i[2],s_i,\qquad s_i\to C_i[2].
\end{gathered}
$$
Commas after arrows denote separate targets. The groups are $\{s_i\}$ with triples $C_i[0],C_i[1],C_i[2]$. The core consists of all other vertices. Label $E[j],z_{ij}$ by $j$, $b_*$ by one, $C_i[j]$ by $j-1$ and $a_i$ by $-1$ modulo $N$. Every core arc advances one. The detour through $s_i$ shortens to an existing arc, so the girth is $N$. All vertices communicate via $E$.

Use the cycle predecessors except $\tau(C_i[2])=Z_i$ and $\tau(E[2])=b_*$. Use the incoming chain arc at every new core vertex. For the plus-mask sibling condition, $C_i[0],a_i$ share $C_i[1]$ and $E[1],b_*,z_{i1}$ all share $E[2]$. The two targets at each nonterminal $z_{ij}$ share $E[(j+2)\bmod N]$. At $Z_i$ its two core targets share $C_i[3]$. No other branching predecessor is selected. This proves the rank-$k$ upper bound by (6).

For (7) start at one everywhere. Set $E[1]$, all $s_i$, the last $h$ chain vertices on each chain, and every $C_i[1]$ to zero. Give positions $2,\ldots,q$ of each $C_i$ mass $1/q$ except position 3, of mass $(q-1)/q^2$. Then $Mx\ge\mathbf1$. In particular position 2 sees $1/q+q(q-1)/q^2=1$, the earlier zero chain vertices see a nonzero unit wheel vertex, and $Z_i,s_i,C_i[1]$ see position 2. The only positive visible masses for $s_i$ even in twin are positions $2,\ldots,h+1$ of its own cycle. Indeed backward paths stay on the chain, the other predecessors of position 2 are zero, and the additional sibling $E[1]$ is zero. The forward prefix has doubled mask weight $q$ and includes the strictly lowered position 3. Distinct $s_i$ are pairwise missing. Thus (7) proves the matching lower bound even for twin.

These examples cannot have the distinguished disjoint cycles of Astra U2 Theorem 1. In that scheme every vertex points to a distinguished vertex, and a distinguished vertex has exactly one distinguished successor and exactly one distinguished predecessor among distinguished vertices. The sole targets $C_i[3]$ of $C_i[2]$ and $E[2]$ of $b_*$ must be distinguished. Hence $E[1]$ cannot be distinguished. At positions $N,2N$ of any chain the only targets are $E[1]$ and the next chain vertex. Both next vertices would have to be distinguished and both point to $E[2]$, impossible.

## 4. Two further DNN tests

### 4.1 One square on the D84 cycle

On the cycle $C$ of length $N=q+1$ add $s\to2,t$ and $t\to2,3$, with no other arcs. The cycle mask is full. Put $d=(e_1-e_0)/q$ on the cycle and use the single square on $\mathbf1_{\{s,t\}}+d$. With $B=I+qA_C$ take
$$
 Q_{CC}=J/N-dd^\top B^{-1},
$$
and zero columns at $s,t$. This gives $Q_{CC}B=J-dd^\top$ and row sums one. The inverse has absolute row sum at most $1/(q-1)$ by expanding in negative powers of the cyclic shift with ratio $1/q$. Thus each correction entry is at most $2/(q^2(q-1))<1/N$ in absolute value. For $s,t$ use the masses $n,m$ of (5) at positions $0,1$ and $w_1,\ldots,w_{h-1}$ from position 2 onward. The hit $n$ at 0 is absorbed by $-2/q$, and the doubled total at 1 is $qn+m+2/q=1-n+2/q\le2$ by the shared target. The remaining prefix has hits $T_1,\ldots,T_h$ and fits by forward paths. The added vertices are a clique and have no incoming hits. For a lower bound take the cycle weights of §3.4 and zero at $s,t$. The test (7) at $s$ is unchanged. Hence the minimum rank is exactly one at every $q\ge3$.

### 4.2 A local test for $q=3,4$

Suppose each vertex $i$ selects $f(i)\in O(i)$ such that $O(i)\cap O(f(i))=\varnothing$, and each $U_j=f^{-1}(j)$ induces no arcs. These conditions hold for **any** selection in a sinkless graph without transitive triangles. On a $q$-free graph, let $\gamma=1-2/q$ and use
$$
 Q_{i,:}=(2/q)e_i^\top+\gamma e_{f(i)}^\top,\quad
 P=\frac{\gamma}{2}\sum_j(e_j-\mathbf1_{U_j})(e_j-\mathbf1_{U_j})^\top .
$$
Include empty fibers. Diagonal totals equal one. Each arc costs two in doubled budget, with the extra $\gamma$ on the chosen arc canceled by its square. The second-step term $q\gamma=q-2$ never hits a forward arc by disjointness or a reverse arc by girth. For $q=3$ it costs one in each direction that occurs. For $q=4$ opposite second steps are forbidden and one costs two. Within a fiber there are no arc hits and no second-step hits because every member points to $j$ and $j$ cannot point back. Its positive cross penalty fits by the shared successor. This proves (1) for both masks, even with sources.


## 5. Bare balls and the induction statement

From here on assume $\mathrm{QFree}(q+1)$ and put
$$
 j=\lfloor(q+1)/2\rfloor,\qquad r=\lceil(q+1)/2\rceil,\qquad
 \rho=1-1/q,\qquad C_0=2-\rho^j-\rho^r .
$$
At root $o$ write $S_i$ for the exact forward shell of distance $i$, $B_i=S_1\cup\cdots\cup S_i$ (open at the center), $W_i=x(B_i)$, $\sigma_i=x(S_i)$ and $W_0=0$. For nonnegative weights use the local assertion
$$
 (Mx)_v\ge D\ \ (d(o,v)<r)
 \quad\Longrightarrow\quad F_o=x_o+W_j+W_r\ge D. \tag{8}
$$
We will prove strictness if $D>0$ and $o$ is not a sink. The restriction to depths below $r$ matters in the induction. For the unrestricted result at $3\le q\le9$ induct on graph order at each fixed $q$. Section 8 states the hereditary version. Smaller induced graphs satisfy weighted CH at $q$. In fact for a global floor $D=\min_v(Mx)_v$, sum (8) against $x_o$ and use
$$
 \sum_o x_o F_o=x^\top\Omega^{\rm bare}_{q+1}x\le(\sum x_o)^2 .
$$
The identity holds because the forward and backward conditions in an off-diagonal Boolean entry cannot overlap, by $j+r=q+1$. Interchange the indices of the backward sum. The same counting for a symmetric matrix $X$ gives $\langle X,\Omega^{\rm bare}_{q+1}\rangle=\sum_o F_o(X_{o,:})$.

Consequently strict (8) proves $c^*>1$ on any sinkless graph. One can even take a uniform factor for a fixed graph by minimizing $F_o$ under the local unit demands at each root. Clipping every coordinate at one preserves them, so the minimum is attained and is strictly greater than one. Take the smallest such factor, apply it to every row with $D=y_o>0$ by scaling, and use (2). Rows with $y_o=0$ cause no difficulty.

For the induction a nonpositive $D$ or a sink root is immediate, including the one-vertex base. Normalize a positive demand to one. Transfer $x_o/q$ to a successor and set $x_o=0$. This preserves the root score, cannot hurt the other required constraints by girth, and does not increase $F_o$. For all normalized rows the following inequalities hold.
$$
 \sigma_1\ge1/q,\qquad W_i+q\sigma_{i+1}\ge1\quad(1\le i<r). \tag{9}
$$
Indeed $B_i$ is nonempty and proper and an outgoing arc cannot return to $o$. Use weighted CH on $B_i$ and charge all exits to $S_{i+1}$. Thus $W_i\ge1-\rho^i$, giving $C_0=10/9,65/64$ at $q=3,4$ respectively, already giving the desired lower bounds. For $q\ge5$, $C_0\le1$. For $q=5,6$ check directly. For $q\ge7$, $(1-1/q)^q$ is increasing (differentiate its logarithm and use $\log(1+u)<u$), and $\rho^{q+1}\ge(6/7)^8>1/4$, so use arithmetic-geometric mean.

## 6. A return inequality using the local induction twice

### 6.1 Cut notation

We use (10) and (14) for $q\ge4$. The affine bound using $C_0\le1$ is only used for $q\ge5$.

Take $3\le t\le r$. First take $P=B_{t-2}$ and $L=S_{t-1}$. More generally one may intersect both with a sink strongly connected component of the subgraph on $B_{t-1}$. Write $U=P\cup L$ and
$$
 X_0=x(P),\qquad V=x(L),\qquad m=1-qV,\qquad D=1-q\sigma_t .
$$
Here $X_0$ is a scalar. Inside $U$, vertices in $P$ have demand at least one, and those in $L$ have demand at least $D$. Indeed arcs cannot leave the component inside the prefix, and arcs to the next shell start in $L$. Use the inequalities below when $X_0,V>0$. Define
$$
 H_l(a)=x\{b\in L:b\text{ reaches }a\text{ in at most }l\text{ steps inside }U\}
 \quad(a\in P),\qquad
 R=\sum_{a\in P}x_a(H_j(a)+H_r(a)).
$$
Equivalently $R$ counts the weighted incidences from centers $b\in L$ to endpoints in $P$ through the two radii. Equal radii count twice.

### 6.2 Lower bound from the last layer

For $V\le D'\le D$ let $c_0=\rho^{1-j}-1$. Then
$$
 R\ \ge\ V(D'-V)+\min\{V,c_0(D'-V)\}(2/q-D')_+ . \tag{10}
$$
Without $D\ge V$ the weaker $R\ge V(D-V)$ holds trivially. To prove (10), apply the order induction (8) in $U$ at each $b\in L$ with floor $D'$. Multiply by $x_b$ and sum. The contribution from endpoints in $L$, including the centers, is at most $V^2$ by complementary radii. Moreover, if $b$ reaches any $v\in P$ in at most $j-1$ steps, both balls contain $\{v\}\cup O(v)$, excluding $b$ by girth. That set has mass at least $1/q$ since $v$ has full demand in $U$. Such a center therefore earns the larger of $D'$ and $2/q$.

For the mass $b_l$ of centers of $L$ reaching $P$ by time $l$, put $b_0=0$. In the complement of those centers, no vertex points to $P$ or to a center reaching $P$ by time $l-1$. If nonempty, weighted CH on that complement gives
$$
 D'\le V-b_l+q(b_l-b_{l-1}).
$$
Otherwise $b_l=V$ and stays there. Iterating gives $b_l\ge\min\{V,(\rho^{-l}-1)(D'-V)\}$. This proves the extra term in (10).

### 6.3 Upper accounting inside $P$

For $a\in P$ write $F_a^P$ for the functional in (8) computed inside $P$. Put
$$
 d_a=m+q(H_j(a)+H_r(a))/2,\qquad
 K_s=\frac1q\sum_{n\in(j,r)}\sum_{h=1}^s\rho^{n-h}.
$$
Take $s=t-2-i$ for $a\in S_i\cap P$. We claim
$$
 \begin{split}
 \sum_{a\in P}x_a F_a^P&\le X_0^2,\quad
 \sum_{a\in P}x_a d_a=X_0m+qR/2,\\
 F_a^P&\ge d_a,\qquad
 F_a^P\ge K_s+(C_0-K_s)d_a,\qquad
 F_a^P\ge 2/q\quad(s\ge1). \tag{11}
 \end{split}
$$
The first line follows from complementary radii and the definitions. For a vertex reached from $a$ through $h-1$ steps inside $P$, its demand inside $P$ is at least
$$
 m+qH_{q+1-h}(a), \tag{12}
$$
since pointing to a counted $b$ would close a walk of length at most $q+1$. For $h\le s$ one can use one instead, since it cannot yet point into $L$.

For odd $q$ the local order induction in $P$ immediately gives $F_a^P\ge d_a$. For even $q$ the common floor through depth $j-1$ is $m+qH_r(a)$, but at depth $j=r-1$ only $m+qH_j(a)$ is assured. Add **one new sink** to $P$ of mass $H_r(a)-H_j(a)$, with arcs to it from precisely the vertices at distance $j$ from $a$ inside $P$. The new graph is smaller than the original, since $o$ and $L$ were both omitted. It remains $(q+1)$-free. Its local floor is at least $m+qH_r(a)$ and the added mass costs at most once, since its only possible distance is $r$. Therefore
$$
 F_a^P\ge m+(q-1)H_r(a)+H_j(a)\ge d_a.
$$
Using the average floor directly at the last depth without this argument would be unjustified.

For the affine bound in (11), assume $q\ge5$ and let $G_n$ be the open $n$-ball mass from $a$ inside $P$. If the successive demand bounds through depths $h-1$ are nonincreasing nonnegative $D_h$, then
$$
 G_n\ge q^{-1}\sum_{h=1}^n\rho^{n-h}D_h-(1-\rho^n)x_a. \tag{13}
$$
For a nonsink $G_1\ge(D_1-x_a)/q$ and $G_h\ge\rho G_{h-1}+D_h/q$ by weighted CH on the nonempty previous open ball, with no short return to $a$. The actual coefficient subtracted is only $\rho^{n-1}/q$. A sink has $x_a\ge D_1$ and satisfies (13) directly. Take $D_h=1$ through $s$ and then (12) clipped below at zero. After adding the center and both radii, the leftover center coefficient $1-C_0$ is nonnegative. For odd $q$ every later floor is at least $d_a$. For even $q$ the sole term $h=r$ using $H_j$ has weight $1/q$ and is paired with $h=j$ of weight at least $1/q$ using $H_r$. All remaining later terms use at least $H_r$. This proves the affine bound. Finally if $s\ge1$, the full first demand gives $x_a+2G_1\ge 2/q$.

### 6.4 Scalar consequences

We always have
$$
 X_0^2\ge X_0m+qR/2 . \tag{14}
$$
For $t=4,5$ let $A_1=K_1$, $A_2=K_2$, and set
$$
\begin{array}{c|ccc}
 t & \lambda & J_0 & Z\\ \hline
 3&1&0&0\\
 4&C_0-A_1&A_1&0\\
 5&C_0-A_2&A_1+(A_2-A_1)(2/q-A_1)/(C_0-A_1)&(A_2-J_0)/q
\end{array}
$$
For full prefixes put $w=W_{t-3}$. In the finite cases below,
$$
 X_0^2\ge [X_0-(1-\lambda)w]m+J_0w+Z+\lambda qR/2 . \tag{15}
$$
For $s=0$ use $F_a^P\ge\lambda d_a+(1-\lambda)m$. For $s=t-3>0$ take the affine bound in (11). For $t=5,s=1$ interpolate the $2/q$ and affine bounds with weight $\lambda/(C_0-A_1)$ on the latter, obtaining $\lambda d_a+J_0$. The $s=2$ layer has mass at least $1/q$, giving $Z$. This accounts for each center once. For $t=3$ use (14).

## 7. Closing $4\le q\le9$ and a scalar boundary at ten

### 7.1 Thresholds

Let $l_0=0$, $l_1=1/q$, $l_2=(2q-1)/q^2$, $l_3=(3q^2-2q+1)/q^3$. Use the following remaining thresholds.

| $q$ | $l_4$ | $l_5$ |
|---|---:|---:|
| 4, 5 | — | — |
| 6 | $14/25$ | — |
| 7 | $101/200$ | — |
| 8 | $451/1000$ | $55/100$ |
| 9 | $407/1000$ | $5001/10000$ |

We prove $W_t\ge l_t$ through $t=3$ and $W_t>l_t$ thereafter. The first two follow from (9). At each next step take the full prefix and abbreviate
$$
 x=X_0=W_{t-2},\quad u=W_{t-1},\quad V=u-x,\quad
 x_0=l_{t-2},\quad a=l_{t-1},\quad w_0=l_{t-3},\quad L_*=l_t .
$$
Assume $W_t\le L_*$, strictly for $t=3$. By (9)
$$
 a\le u\le b=\frac{qL_*-1}{q-1},\quad w_0\le w\le x,\quad
 x_0\le x<u,\qquad D\ge d=1-q(L_*-u).
$$
Here $V>0$ by (9) and $x\le u\le b<1$. Also $D>d$ for $t=3$. Write $v=u-x_0$, so $0<V\le v$. At $u=a$ we have $d\ge v$, hence throughout. Put $c=0$ for $t=3$ and $c=c_0$ otherwise. With
$$
 d_*=d+c(d/v-1)(2/q-d)_+
$$
we obtain from (10)
$$
 R\ge V(d_*-V).
$$
Indeed use $D'=d$ and divide the minimum in (10) by $V$. For $d<2/q$ the factor $c(d/v-1)$ is bounded by $c(2/[q(a-x_0)]-1)<1$, and $V\le v$. At $t=3$ use $R\ge V(D-V)$ to get strictness. The adjusted value lies between $d$ and $\max(d,2/q)$, so $d_*\le b$ by $d\le b$ and $b\ge2/q$.

### 7.2 Exact polynomial checks

The following details specify a finite rational proof, with every comparison implemented in `finite_cuts`. Equation (15) forces
$$
 \Phi=[x-(1-\lambda)w](1-qV)+J_0w+Z+
             \tfrac12 q\lambda V(d_*-V)-x^2\le0, \tag{16}
$$
strictly at $t=3$. For each $q,t$ it suffices to take $w=w_0$ and $w=x$ by affinity. Denote the two choices by $k=0,1$, so $w=(1-k)w_0+kx$. At fixed $u$ this is a convex quadratic in $x$, with leading coefficient $q-1-q\lambda/2$ or $q\lambda/2-1$, both positive. A lower bound on its derivative at $x=x_0$ is
$$
 (1-(1-\lambda)k)(1-q(b-x_0))
 +q[x_0-(1-\lambda)((1-k)w_0+kx_0)]+J_0k
 +\tfrac12 q\lambda(2(a-x_0)-b)-2x_0 .
$$
The smallest of these bounds is $1/8$. Thus set $x=x_0$.

Now $V=v$ cancels the only variable denominator. Split $[a,b]$ at $L_*-(q-2)/q^2$ clipped to the interval. On either subinterval $[l,h]$ the resulting $f(u)=\Phi(x_0,u)$ is quadratic. Its coefficients in the nonnegative basis $(1-z)^2,2z(1-z),z^2$, $u=l+(h-l)z$, are exactly
$$
 f(l),\qquad 2f((l+h)/2)-(f(l)+f(h))/2,\qquad f(h).
$$
For all 48 subintervals including both choices of $k$ and degenerate intervals these three numbers are nonnegative. Over $t>3$ their minimum is $297388397303/4304672100000000>0$. This contradicts (16) with the required strictness in each case. Finally $l_j+l_r\ge5001/5000$ in every row of the table. Only the individual failed threshold $W_t\le L_*$ was assumed in these steps. Thus every nonsink root has $F_o\ge(5001/5000)D$ for positive local floor $D$, including $q=3$ by §5. In particular §7 improves the preliminary $65/64$ at $q=4$ to $l_2+l_3=69/64$. This completes the order induction for (8). Applying (2) gives the same uniform lower bound for the LP on sinkless graphs.

### 7.3 What the scalar calculation loses

At $q=10$ put
$$
 (W_0,\ldots,W_6)=\frac1{10000}(0,1000,1900,2810,3704,4570,5400).
$$
Then $W_5+W_6=997/1000$. Here is the precise relaxation it passes. Impose (9), and at each full cut $t=3,\ldots,6$ take $R$ equal to the right side of (10) at $D'=D$. In (11) replace the $d_a$ by one number $d_i$ per layer, requiring $m\le d_i\le1$, the indicated weighted sum, and
$$
 \sum_{i=1}^{t-2}\sigma_i\max\{d_i,K_s+(C_0-K_s)d_i,2W_s\}\le X_0^2,
 \qquad s=t-2-i .
$$
The $2W_s$ term is an extra numerical check here, with the displayed profile used as the comparison sequence. No general claim that different centers have these same ball masses is needed. Set $d_1=m+qR/(2\sigma_1)$ and $d_i=m$ otherwise. Direct substitution works at all four cuts, as checked by `scalar_limit`. The profile places all recovered demand at the earliest layer independently at each cut. No reachability relation realizing those choices has been constructed. In particular it does **not** show that the true optimum drops at ten.


### 7.4 Exact reduction to one center, including strong connectivity

At fixed $q\ge3$, take the infimum of $F_o$ over all rooted $(q+1)$-free graphs, with nonnegative weights of local floor at least one through depth $r-1$ and **no sinks at those depths**. Call it $B(q)$. It equals the infimum of the bare optimum over all sinkless $(q+1)$-free graphs, and also over the strongly connected sinkless ones. Moreover each local instance gives a strongly connected instance with optimum at most its cost. Thus even the pointwise strict statement at all orders is equivalent to strictness in the local problem.

One direction follows from the row sum identity and (2). For the other, transfer the center weight as in §5, so $x_o=0$. Retain only the center and shells through $r$, and delete arcs out of $S_r$. This keeps every required demand and every distance from $o$ through $r$. No retained arc points back to $o$.

Add a path $H_0\to H_1\to\cdots\to H_{2q+1}\to o$. Give the last $r$ vertices among the $H$'s weight zero and an additional arc each to $H_0$. Give all other $H$'s weight one. Every original vertex at distance $r$ points to $H_0$. To give every interior vertex $v$ of depth $s<r$ an exit, add its own zero-weight path
$$
 v\to z_1\to\cdots\to z_{r-s}\to H_0.
$$
Choose an original walk from $v$ with successive vertices $v_1,\ldots,v_{r-s-1}$. It exists by the no-sink hypothesis at depths below $r$. For $1\le k<r-s$, let $z_k$ also point to $v_k$ and all its original successors. Then the score at $z_k$ is at least the score at $v_k$, and the final path vertex sees $H_0$. All scores are at least one. Every vertex is reachable from $o$ and can return via the new path.

Each excursion from an old vertex through its private path back to an old vertex projects to an old positive walk of no greater length. Thus it creates neither a short cycle nor a shorter old distance. The first possible arrival at $H_0$ takes at least $r+1$ steps from $o$. A cycle through the $H$'s traverses from $H_0$ through at least the first of the final $r$ positions, requiring more than $q+1$ steps including its exit. The backward ball of radius $r$ about $o$ contains only zero-weight vertices. Hence for the extended vector the symmetric star
$$
 X=e_o x^\top+x e_o^\top
$$
has cost exactly the transferred $F_o$ and center floor at least one, with all other floors nonnegative. This proves the upper bound by (2). In the strict direction, if every eligible local cost is greater than one, compact clipping as in §5 gives the strict LP conclusion on each fixed graph.

For a concrete upper bound use a directed path of length $r$, starting at $o$, with masses $\alpha_i=(1-(-1/q)^i)/(q+1)$ at positions $0,\ldots,r$. Its local scores are one. Applying the construction gives
$$
 B(q)\le \sum_{i=1}^j\alpha_i+\sum_{i=1}^r\alpha_i
 =1+\frac{2-(-1/q)^j-(-1/q)^r}{(q+1)^2}.
$$
At $q=3,4,5$ the lower bounds in §§5–7 coincide with these values, giving the three exact minima stated at the start. This reduction concerns the bare LP only. A star with nonzero off-diagonal entries and zero diagonal fails PSD.

### 7.5 A failure of strict closure would refute literal CH at the same cutoff

**Proposition.** For each $q\ge3$, literal CH at $q$ on all $\mathrm{QFree}(q)$ graphs implies $c^*>1$ for the bare problem on every sinkless $\mathrm{QFree}(q+1)$ graph. It suffices that weighted CH at $q$ hold on the induced positive supports of the two-part graphs constructed below. The equality case in this implication needs an additional argument.

Suppose a local unit instance as in §7.4 has $F_o\le1$, and choose one of minimum graph order. Transfer the center weight and again denote the weights by $x$. Make disjoint copies of $B_j$ and $B_r$, even when the radii agree. In the copy of $B_l$ keep the induced arcs except for all arcs **out of** $S_l$, replacing those by every arc from $S_l$ to $S_1$ of the other copy. Within each part cycles have length at least $q+2$. A crossing cycle must traverse both parts, each passage from the first shell through the crossing arc taking at least $l$ steps since distance increases by at most one. Thus the graph is $q$-free.

Use the two copies of $x$, of total $T=W_j+W_r\le1$. Every interior score is at least one by the local hypothesis, since no required arc returns to $o$. Each boundary vertex $v$ has score $x_v+q\sigma_1\ge1+x_v$. Delete all zero-weight vertices, which leaves the remaining scores unchanged. This leaves a nonempty graph, since $\sigma_1\ge1/q$. Write $B$ for its score matrix and $w$ for its positive weights. If $T<1$, weighted CH already fails.

Now suppose $T=1$ and weighted CH holds on this graph. Finite minimax gives a probability $p$ with $B^\top p\le\mathbf1$. Pairing against $w$ forces equality at every coordinate by positivity of $w$, and the strict boundary scores force $p=0$ on both boundaries. Both parts contain positive first-shell mass, so $B$ has at least two columns. A singleton support for $p$ would require a row of $B$ identically one, impossible because every off-diagonal entry is zero or $q$. Hence every $p_i<1$.

Choose a part containing some positive $p_i$ and let $S$ be the positive support within that part. No positive-$p$ row of the other part crosses to it. On the **reversed** induced graph on $S$, the vector $p|_S$ therefore has constant score one and mass at most one. The reversed graph is $(q+1)$-free, has fewer vertices than the original rooted instance, and has no sinks since all $p_i<1$. By minimality every one of its local rows has $F_i>1$ at these weights. Summing against $p_i$ gives
$$
 \Big(\sum_{i\in S}p_i\Big)^2
 \ \ge\ \sum_{i\in S}p_i F_i
 \ >\ \sum_{i\in S}p_i ,
$$
impossible. This excludes equality under weighted CH as well.

Finally any strict weighted CH violation gives a literal one. Approximate by strictly positive rational weights preserving all strict inequalities, then scale to positive integers $a_i$ with $a_i+q\sum_{i\to j} a_j\ge1+\sum_j a_j$. Substitute cells of size $qa_i$, with cyclic steps $1,\ldots,a_i-1$ internally and complete external joins. Each internal cycle has length greater than $q$ by the step sum, and a crossing cycle projects to a positive closed walk. Every outdegree is at least $\sum_i a_i$, exactly the order divided by $q$. Thus a genuine failure of strict bare closure would contradict literal CH. This direction does not deduce unrestricted CH from the bare result.

## 8. All-cutoff results with cross-shell components

Say that a graph satisfies the following condition of width $b$. In **every induced subgraph**, at every center and each nonempty prefix $B_i$, $1\le i<r$, there is a sink strongly connected component of that prefix which either misses $S_i$ or lies in its last $b$ shells. Distances are recomputed in the subgraph. A sink component is one with no arc to a different component of the induced prefix. This condition is hereditary and is preserved by adding a sink with any incoming arcs. Indeed if the new sink occurs in a prefix it alone qualifies, and otherwise the old prefix is unchanged. Thus the smaller-order calls in §6, including the even-radius extension, are valid within this class.

**Theorem.** Width two suffices for strict bare closure for every $q\ge3$. Width three suffices for $q\ge20000$ as well as the unrestricted range in §7.

These conditions allow genuine cycles meeting multiple shells. For instance take a cycle of length divisible by $b$ and larger than $2q+2$, a vertex $o$ pointing to every $b$-th position starting at zero, and a path of length $q+2$ back to $o$ from a position of residue $b-1$, with private internal vertices. The graph is strongly connected and $(q+1)$-free. In the prefix $B_b(o)$ the whole cycle is one sink component spanning $b$ shells. In any induced subgraph a prefix cannot contain a cycle through the private path. A center on the path is itself omitted, and from elsewhere reaching the last internal vertex requires at least $q+1$ steps. The only other nontrivial component possible is the entire original cycle. When contained in a prefix it is entered from outside via $o$, and all its vertices lie in $b$ consecutive shells. If it is a sink of the prefix and meets its last shell it therefore qualifies. Singleton components always qualify.

### 8.1 The error budget

Assume a failure of strict (8) at a nonsink after normalization as in §5, so $W_j+W_r\le1$ and $W_{r-1}\le1/2$. Use $\sigma_0=0$ and put
$$
 b_t=\sigma_{t-1}+q\sigma_t-1,\qquad e_t=(-b_t)_+,\qquad
 c_{r+1}=0,\quad c_t=(2-[t=r,\ q\text{ even}]-c_{t+1})/q .
$$
These $b_t$ are scalar errors. We have $1/q\le c_t\le2/q$ and $c_t\ge(2-2/q)/q$ for $t<r$. The first two errors are nonnegative by (9). With $\alpha_t=(1-(-1/q)^t)/(q+1)$, the identities $q\alpha_t+\alpha_{t-1}=1$ and $\alpha_0=0$ give
$$
 W_j+W_r=1+\Delta+\sum_{t=1}^r c_t b_t,\qquad
 \Delta=\frac{2-(-1/q)^j-(-1/q)^r}{(q+1)^2}>0. \tag{17}
$$
Indeed summing the $c_t$ against the equations for $\alpha_t$ gives the two partial sums of the geometric series.

At each negative error take the indicated sink component in $B_{t-1}$. If it misses $S_{t-1}$ it has all demands at least one internally, impossible by weighted CH and $W_{r-1}\le1/2$. Otherwise use the intersected $P,L$ of §6, and write $X_0=x(P)$, $V=x(L)$. Since $D=\sigma_{t-1}+e_t$, weighted CH on the component gives $D\le X_0+V$, whence $0<e_t\le X_0$. Weighted CH on $P$ gives $X_0\ge m=1-qV$, so $V\ge(1-X_0)/q>0$. Equations (10) and (14) give
$$
 e_t\le \frac{2X_0}{qV}(X_0-m). \tag{18}
$$

### 8.2 Width two

It remains to treat $q\ge10$. Here $X_0\le\sigma_{t-2}$ and $X_0-m\le b_{t-1}$, so each negative error has a positive predecessor. For every shell through $r-1$, (9) gives $\sigma_i\ge1/(2q)$. For even $q$, subtract the other $r-2$ shells from $W_{r-1}\le1/2$ to obtain $X_0\le1/2-(r-2)/(2q)\le3/10$. For odd $q$, $W_r\le1/2$ and $\sigma_r\ge1/(2q)$ give $X_0\le1/2-(r-1)/(2q)\le3/10$. Thus $2X_0/(qV)\le6/7<1-1/q$. In (17) charge each $c_t e_t$ to $c_{t-1}b_{t-1}$. No positive term is used twice. This contradicts failure.

### 8.3 Width three for large cutoffs

Assume $q\ge20000$. In this paragraph set $\sigma_i=0$ also for negative indices. At a negative error,
$$
 X_0\le\sigma_{t-3}+\sigma_{t-2}.
$$
Thus $\sum e_t\le2W_{r-1}\le1$, and (17) under failure forces $\sum b_t^+\le2\sum e_t\le2$. In particular $\sigma_i\le3/q$ for all shells. Hence $X_0\le6/q$ and
$$
 X_0-m\le 6/q+b_{t-1}^+,\qquad
 e_t\le(12.1/q)(6/q+b_{t-1}^+)
$$
by (18) and $qV\ge1-6/q$, since $12/(1-6/q)<12.1$. Summing using $r\le(q+2)/2$ gives $\sum e_t\le61/q$, hence $\sum b_t^+\le122/q$ and $\sigma_i\le1.01/q$. All terminating decimals here denote exact rationals.

We now have
$$
 X_0\le2.02/q,\qquad .99/q\le V\le1.01/q,\qquad
 e_t\le (4.1/q)(2.02/q+122/q)\le509/q^2 .
$$
In (10) take $D'=V+e_t\le1.04/q$. Since $c_0\ge .60$ and $V/e_t\ge .99q/509$, we obtain
$$
 R\ge1.57 V e_t . \tag{19}
$$
Indeed the multiplier is at least $1+.60\cdot .96/1.01>1.57$.

For the last estimate write $X_0=S+T$ for the masses in the earlier and later of the two possible $P$ layers, with missing layers zero. Let $A_1=K_1$ and $\lambda=C_0-A_1$. We use $A_1\ge1.19/q$ and $\lambda\ge .77$. For these constants, the first four binomial terms give
$$
 \rho^{1-j}\ge1+.499+.499^2/2+.499^3/6>100/61,
$$
since each of $(j-1),(j-2),(j-3)$ divided by $q-1$ is at least $.499$. Thus $c_0\ge .60$ and $C_0\ge .78$. Also $\rho^{r-1}\ge1-1/2+.499^2/2-1/48> .595$ by the alternating binomial expansion through its cubic term, using $(r-1)/q\le1/2$ and $(r-2)/q\ge .499$. This proves the estimates since $A_1\le2/q$.

Use (11) with the affine bound on the earlier layer and $F_a^P\ge\lambda d_a+(1-\lambda)m$ on the later. As $m\ge T-b_{t-1}^+$,
$$
 \begin{aligned}
 \lambda qR/2
 &\le X_0^2-[X_0-(1-\lambda)S]m-A_1S\\
 &\le S[X_0+(1-\lambda)T-A_1]+X_0 b_{t-1}^+\\
 &\le 1.01(2.02+.23\cdot1.01-1.19)/q^2+(2.02/q)b_{t-1}^+ .
 \end{aligned}
$$
Together with (19) this yields $e_t\le1.8/q^2+(3.4/q)b_{t-1}^+$. In (17) the constant part of the negative contribution is at most $1.8(1+2/q)/q^2<1.9/q^2$, while $\Delta\ge 2(1-q^{-2})/(q+1)^2>1.9/q^2$. The other part costs at most $(6.8/q^2)\sum b_t^+$, covered by the positive terms with coefficients at least $1/q$. This final contradiction proves the theorem.

## 9. Reproduction and provenance

Run from this directory.

```sh
/home/brielms/.venvs/dag_ch/bin/python -u -B -W error verify_astra_w2_1.py
```

The verifier uses only Python integers and rational arithmetic. It checks the interval coefficients in §7, the $q=10$ scalar profile, strongly connected path extensions, coarse constants and identities in §8, the complete plus-mask budget on both D83 samples, the one-square inverse on D84 including $q=46,126$, the small-cutoff construction, and full plus primals and simultaneous twin rank probes on the overlapping examples. The D83 check groups identical primal data and uses bit sets for the minimum mask budget on each product. Other primal checks clear denominators and include every nonzero term of $QM+(QM)^\top+2P$. No census or numerical survival claim is used. The parameterized assertions depend on the proofs above.

The local starting points are [Astra U1 §§2–4](../astra_u1_pure_linear_masterq_closure/report.md) for D83, shells and return incidence, [Astra U2 §§2–4](../astra_u2_allq_master_ccq_and_dnn/report.md) for D84 and cycle contrasts, [Astra U6 §5](../astra_u6_sovereign_datg_field_and_full_ch_synthesis/report.md) for scalar substitution, and [Wave 16 S2 §§2–3](../wave16_s2_allq_master_dnn_gram_bessel/report.md) for path weights, Gram tests and gluing. The bare induction here uses the extra forbidden return length. Dropping that hypothesis changes the complementary-radius count and does not follow from the finite or structural results.

