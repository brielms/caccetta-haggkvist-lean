# A counterexample to MASTER-Q-4on3 and a return-path bound for directed balls

## Results

**The full twin-completed linear conjecture is false.** For each integer $g\ge4$ there is a strongly connected, non-Eulerian oriented graph $H_g$ with no directed triangle, positive minimum outdegree and
$$
 c^*_{4\mid3}(H_g;\Omega_4^{\rm twin})
 \ \le\ \frac{452g-45}{459g-66}
 \ =\ 1-\frac{7(g-3)}{459g-66}<1 .
$$
At $g=4$ there are 1,106 vertices and the upper bound is $1763/1770$. Every root has both retained and dropped 4-cycle antipodes. The proof tests every column in the unrestricted dual. It also disproves the one-sided and $B_1+Q_4$ variants and, by specialization, the proposed universal assertion over $q\ge2$. A second family has **acyclic in- and out-neighborhoods**, each of directed height at most two arcs.

The graphs themselves satisfy weighted CH(3). The counterexamples rule out the proposed universal LP certificate. **Unrestricted `LiteralCH3` and `LiteralAllQCH q` remain unresolved here.** No failure at any individual $q\ge4$ is inferred.

| Separate positive result | Scope |
|---|---|
| Bare $\Omega_{q+1}$ with $c^*>1$ on $\mathrm{QFree}(q+1)$ | All orders for $2\le q\le6$, including the previously unresolved cross-shell case at $q=5,6$ |
| Inequality for returns from a shell into an earlier ball | All $q\ge2$, with the local induction hypothesis stated in §4. No complete proof for $q\ge7$ |
| One-sided $\Omega^+_{q+1}$ with a nonuniform rational $Q$ | All orders for $q\ge16$ on arbitrary digraphs mapping to the directed $(q+1)$-cycle, with $\delta^+\ge1$ |
| Bare $\Omega_5$ on `EulVar1(q=4)` | Explicit denominator-10 primal in §6 |

All proofs below are mathematical arguments. The standalone Python file checks their finite certificates and scalar arithmetic. No Lean formalization is claimed.

## 1. Definitions and the exact obstruction test

A digraph here is finite, nonempty and simple. Write $\mathrm{QFree}(k)$ for absence of directed cycles of lengths $1,\ldots,k$. This excludes closed directed walks of those lengths, since a shortest nonempty closed subwalk is a cycle. Write $O(v),I(v)$ for successors and predecessors, $A_{ij}=1_{j\in O(i)}$, $M=I+qA$, $\operatorname{Sym}(U)=(U+U^\top)/2$ and $\langle U,V\rangle=\sum_{ij}U_{ij}V_{ij}$.

Put $r=\lceil(q+1)/2\rceil$ and $\ell=\lfloor(q+1)/2\rfloor$. The bare mask has entry one at $(i,j)$ if $\operatorname{dist}(i,j)\le r$ or $\operatorname{dist}(j,i)\le\ell$, and zero otherwise. Unreachable distances are infinite. The plus mask also includes pairs with a common successor, the minus mask adds common predecessors to bare, and the twin mask includes both. Write $c^*$ for the maximum common row sum of $Q\ge0$ subject to
$$
 \operatorname{Sym}(QM)\le\operatorname{Sym}(\Omega)
$$
entrywise. With $q=3$ all four masks are symmetric. Then $K(i)=\{j:\{j\}\cup O(j)\subseteq\Omega(i)\}$ contains the support of every feasible row $i$, since a positive entry at any other column forces positive load at a forbidden pair. Put $B_1(i)=\{i\}\cup I(i)\cup O(i)$ and $Q_4(i)=\{j:\operatorname{dist}(i,j)=\operatorname{dist}(j,i)=2\}$. The restricted kernel allows only $(B_1(i)\cup Q_4(i))\cap K(i)$.

For any symmetric entrywise nonnegative $X$ define
$$
 y_i=\min_{j\in V}\left(X_{ij}+q\sum_{k\in O(j)}X_{ik}\right).
$$
Every feasible $Q$ satisfies
$$
 c\sum_i y_i
 \le \sum_{ij}Q_{ij}(XM^\top)_{ij}
 =\langle X,\operatorname{Sym}(QM)\rangle
 \le \langle X,\Omega\rangle. \tag{1}
$$
This weak-duality calculation alone certifies failure. Conversely, if $\langle X,\Omega\rangle\ge c\sum y_i$ for every such $X$, the prescribed row sum $c\ge0$ is feasible. Indeed the matrices $\operatorname{Sym}(QM)$ with those nonnegative rows form a compact convex set. Add the closed nonnegative symmetric cone. If the resulting closed convex set omits $\operatorname{Sym}(\Omega)$, a strictly separating linear functional with a finite lower bound on the set has nonnegative symmetric coefficients. Its minimum over the rows is $c\sum y_i$, a contradiction.

For $w\ge0$ with $\sum w_i=1$, feasibility at $c>0$ gives
$$
 1\ge w^\top\operatorname{Sym}(\Omega)w
 \ge (Q^\top w)^\top Mw\ge c\min_i(Mw)_i .
$$
Weighted CH($q$) means $\min_i(Mw)_i\le1$ for every such $w$, equivalently $\min_i(Mx)_i\le\sum x_i$ for $x\ge0$. At $c\ge1$, uniform weights give $|V|\ge1+q\delta^+$. Sections 2 and 3 give graphs for which the converse fails.

## 2. A strongly connected counterexample with partial drops

### 2.1 Construction

Fix $g\ge4$, set $R=7g+1$ and take roots $i\in\mathbb Z/R$. For each $i$, partition the other roots into seven groups $G_{ip}$ of size $g$ by taking cyclic offsets $pg+1,\ldots,(p+1)g$, where $0\le p<7$. Write $p_i(j)$ for the group of $j\ne i$. Use the following additional, mutually distinct vertices.

* Each root owns seven vertices $c_{ip}$ with second index modulo seven and a vertex $t_{ij}$ for each $j\ne i$.
* There are vertices $e_i,z_i$ for each root, and four vertices $u_0,u_1,u_2,u_3$.

The following list specifies the entire graph. Write $\mathcal R$ for the set of roots.

| Vertex | Exact successor set |
|---|---|
| $i$ | all $c_{ip}$ and all $t_{ij}$ of owner $i$ |
| $c_{ip}$ | $c_{i,p+1},c_{i,p+2}$, all roots except $i$ and $G_{ip}$, and $e_j$ for $j\in G_{ip}$. Include $z_i$ also if $p=0$ |
| $t_{ij}$ | $c_{i,p_i(j)}$ and all roots except $i,j$ |
| $e_i$ | $u_0$ |
| $z_i$ | all roots except $i$, and $c_{i1},c_{i2},c_{i+1,0}$ |
| $u_d$ | $u_{d+1\bmod4}$, and also $c_{00}$ if $d=2$ |

The order is $R(R+9)+4$. Every root reaches every other root in two steps via its $c$ vertices. The roots reach all vertices, and every vertex returns to the roots, using $u_2\to c_{00}$ from the four-cycle. Thus the graph is strongly connected. It has $\delta^+=1$ and is non-Eulerian since $u_0$ has $R+1$ predecessors.

**Girth check.** Any cycle meeting the $u$ vertices either runs around their four-cycle or enters at $u_0$ and exits at $u_2$, which already requires at least four arcs including the entry and exit. This covers $e_i$ as well. A short cycle through $z_i$ would have to return to its sole predecessor $c_{i0}$ in at most two steps. No successor of $z_i$ is $c_{i0}$ or points to it. With these vertices excluded, distinct roots on a cycle cost at least two arcs per root. A walk leaving $i$ cannot return within three arcs via its own $c,t$ vertices, since none points to $i$ and a different root cannot point to $i$. With roots excluded a $t$ vertex has no predecessor. Inside a single seven-vertex core, one to three steps of size one or two sum to an integer from one to six, never zero modulo seven. This proves $\mathrm{QFree}(3)$.

### 2.2 Which pairs are free, and which antipodes survive?

For a root $i$, the full twin mask vanishes on the entire set
$$
 \mathcal F_i=\{t_{ki}: k\in\mathcal R,\ k\ne i\}
                 \cup\{e_i,u_0,u_1,u_3\}. \tag{2}
$$
Indeed $t_{ki}$ has sole predecessor $k$ and no successor in $O(i)$. Its only nonroot successor is the core vertex of $k$ whose group omits $i$ from its root targets. Hence it has no path of length at most two to $i$, and $i$ cannot reach its sole predecessor in one step. The predecessors of $e_i$ are foreign core vertices which all omit $i$. They do not belong to $O(i)$, and $e_i\to u_0$ gives neither a common successor nor a short return. Finally none of the three listed cycle vertices has a directed path of length at most two in either direction to $i$, or shares a predecessor or successor with $i$. In particular $u_1\to u_2\to c_{00}$ stops short of any root. These checks address both types of twins.

Every other root $k$ is an antipode of $i$ and is dropped from $K(i)$ since $k\to t_{ki}$. In contrast $z_i$ is retained even for bare. We have
$$
 i\to c_{i0}\to z_i\to c_{i+1,0}\to i
$$
because the offset of $i$ from $i+1$ is $7g$, outside group zero. All successors of $z_i$ are other roots, own core vertices or a predecessor of $i$. Hence $\{z_i\}\cup O(z_i)$ is contained in the bare row. There are transitive triangles $i\to t_{ij}\to c_{ip}$ with $i\to c_{ip}$ whenever $j\in G_{ip}$. At $p=0$ the endpoint lies on the displayed four-cycle. The middle vertex $t_{ij}$ itself lies on $i\to t_{ij}\to k\to c_{kh}\to i$ for any third root $k$ and $h\ne p_k(i)$. This realizes the interacting motifs and partial drops in one strongly connected graph.

### 2.3 Full dual certificate

Set
$$
 a=39g-3,\qquad b=19,\qquad s=20g-3,\qquad Y=459g-66.
$$
Define $X$ symmetrically by
$$
 X_{ii}=a,\quad X_{ij}=b\quad(i\ne j\text{ roots}),\quad
 X_{i,c_{ip}}=s,\quad X_{iv}=Y\quad(v\in\mathcal F_i),
$$
where $i$ is a root throughout. All unspecified entries vanish. Only the last class is free. By (2) the ordered cost for **each** of the four masks is
$$
 \langle X,\Omega\rangle
   = R(a+7gb+14s)=R(452g-45). \tag{3}
$$
The factor 14 pays both directions of every root–core pair.

For fixed root $i$ the following are lower bounds on $X_{iv}+3X_i(O(v))$, where $X_i(S)=\sum_{w\in S}X_{iw}$. All columns are included.

| Column $v$ | Lower bound |
|---|---|
| $i$ | $a+21s=Y$ |
| other root $k$ | $3Y$ via $t_{ki}$ |
| own $c_{ip}$ | $7s+18gb=482g-21$ |
| own $t_{ij}$ | $3(s+(7g-1)b)=Y$ |
| foreign $c_{kp}$ pointing to $i$ | $3(a+(6g-1)b)=Y$ |
| foreign $c_{kp}$ omitting $i$ | $3Y$ via $e_i$ |
| $t_{ki}$ | $Y$ from its entry |
| foreign $t_{kj}$ with $j\ne i$ | $3(a+(7g-2)b)$ |
| $z_i$ | $3(7gb+2s)$ |
| foreign $z_k$ | $3(a+(7g-1)b)$ |
| every $e_k$, and $u_2$ | $3Y$ via $u_0$ or $u_3$ |
| $u_0,u_1,u_3$ | $Y$ from the entry |

Each bound is at least $Y$ for $g\ge4$, with equality at the self column. For nonroot rows the column $u_0$ gives zero. Consequently $\sum_i y_i=RY$, proving the stated bound by (1). At $g=4$ the numerator and denominator are $51127$ and $51330$. This is an upper bound on the optimum, with no assertion of equality.

**Why the drop cost is insufficient.** In row $k$, the column $t_{ki}$ dropping $k$ from row $i$ still costs exactly $Y$. It is paid by one core entry $s$ and $7g-1$ other root entries $b$. Symmetric root-pair weights contribute to both endpoints' demands. A core vertex that omits $i$ can use $e_i$ in row $i$ for free. Thus the escape constraints hold simultaneously, including those for the retained antipodes. A restriction of the primal support cannot repair (1).

### 2.4 Substitution and the literal bound

The obstruction lifts to **arbitrarily high minimum outdegree**. Replace each vertex $v$ by a nonempty $\mathrm{QFree}(3)$ block $D_v$, joining blocks completely in the indicated arc directions. Suppose $D_v$ admits a probability vector $w^v$ with $(I+3A_{D_v})w^v\ge\mathbf1$. Singletons, transitive tournaments with mass on the last vertex, and $C_{3d+1}^{1,\ldots,d}$ with uniform weights all qualify. In the last case one to three steps sum to at most $3d$, proving the girth assertion.

For $x\in D_v,\ z\in D_w$ put $\widehat X_{xz}=w^v_x X_{vw}w^w_z$. The load at column $z$ in row $x$ is at least
$$
 w^v_x\left(X_{vw}+3\sum_{h\in O(w)}X_{vh}\right).
$$
Thus the total demand does not decrease. A short path between distinct blocks projects to a short walk after erasing internal steps. A common predecessor or successor projects either to the same type of witness or to an arc between the blocks. Therefore every free rectangle stays free, and the cost does not increase. A short cycle within a block is impossible, and one crossing blocks projects to a forbidden closed walk. Taking the same circulant block everywhere gives strongly connected examples with minimum outdegree at least $d$ for unbounded $d$. In particular the obstruction is not confined to sparse vertices.

Both the original examples and the second family below satisfy weighted CH(3) directly. Put probability $1/4$ at each $u_d$. The resulting row average of $M$ has value one at each cycle vertex, $3/4$ at $c_{00}$, and zero elsewhere. Hence the minimum against any probability vector is at most one. This certificate also lifts through blocks admitting their own weighted CH row distributions, by averaging first in each block and then on the base. The displayed circulants and transitive tournaments admit such distributions by uniform averaging and the last vertex, respectively.

## 3. A version with acyclic in- and out-neighborhoods

For $g\ge7$ use the same partition and arcs as in §2, with the following changes.

* Delete $z_i$ and all its incident arcs. Replace the two cyclic steps from each $c_{ip}$ by one arc to $s_i$, a new vertex of owner $i$.
* Add $i\to s_i$. Give $s_i$ precisely the other roots as successors.

The order is unchanged for a given $g$. The same connectivity and short-cycle arguments apply, now with each private set ordered $t\to c\to s$. No private vertex points to its owner. The retained-antipode assertion from §2 is not required here. The free sets (2) remain free since $t_{ki}$ reaches the new $s_k$ only on its second step, and $s_i$ points only to roots.

In fact each open in- or out-neighborhood contains no directed walk of length three. For a root, the outgoing neighborhood is ordered $t\to c\to s$, and the incoming one is a disjoint union of restrictions of this pattern over foreign owners. For $c_{ip}$ the outgoing neighborhood consists of roots, $s_i$ and escapes, with only $s_i$ pointing to roots there. Its incoming neighborhood contains the owner and some private $t$ vertices, with the possible extra $u_2$ isolated inside it. For $t_{ij}$ the outgoing neighborhood contains one core vertex and foreign roots, and the incoming one is a singleton. For $s_i$ the outgoing neighborhood is independent and the incoming one consists of its owner and core vertices. Escape predecessors have no arcs to each other. The return cycle and its attachment give only independent or singleton open neighborhoods at the remaining vertices.

Use (2) again, now with
$$
 a=24g+3,\quad b=14,\quad s=10g+3,\quad d=30g-33,\quad Y=324g-33.
$$
Set $X_{i,s_i}=d$ symmetrically in addition to the previous assignments with the new constants. The four loads
$$
 a+3(7s+d),\quad 3(s+(7g-1)b),\quad d+21gb,\quad
 3(a+(6g-1)b)
$$
are all exactly $Y$. They cover self, own $t$, own $s_i$, and foreign cores hitting $i$. The own core load is $s+3(d+6gb)=352g-96\ge Y$. A foreign $s_k$ sees $3(a+(7g-1)b)\ge Y$. The foreign $t$ bound from §2 remains sufficient, and all free-entry arguments still apply. Thus
$$
 c^*_{4\mid3}\le\frac{a+7gb+2(7s+d)}Y
 =\frac{322g-21}{324g-33}=1-\frac{2(g-6)}{324g-33}<1.
$$
At $g=7$ this gives $2233/2235$ on 2,954 vertices. The obstruction therefore persists under local acyclicity in both directions.

## 4. Bare balls and returns from the last shell

**Theorem.** For every $q\in\{2,3,4,5,6\}$ and every $\mathrm{QFree}(q+1)$ digraph with $\delta^+\ge1$, the bare LP has $c^*>1$. In particular the cross-shell problem has a positive solution at $q=5,6$ without any assumption on the last-shell mass of a minimax distribution.

### 4.1 Induction and normalization

Fix $q$ and proceed by strong induction on graph order **within** $\mathrm{QFree}(q+1)$. Each nonempty proper induced subgraph satisfies weighted CH($q$). Indeed a sink gives it immediately, and otherwise the induction hypothesis and §1 give it. No unrestricted weighted CH hypothesis is used here.

Fix a row $i$ of $X$, with $S_t$ the vertices at directed distance exactly $t$ from $i$, $B_t=\bigcup_{1\le s\le t}S_s$, and $\sigma_t=X_i(S_t)$. Write $C_r=2$ for odd $q$, $1$ for even $q$. Then
$$
 \langle X,\Omega^{\rm bare}_{q+1}\rangle
 =\sum_i F_i,\qquad F_i=\sigma_0+2\sum_{t=1}^{r-1}\sigma_t+C_r\sigma_r. \tag{4}
$$
Indeed the forward and backward conditions in a single off-diagonal entry cannot both hold since $r+\ell=q+1$. Transpose the backward sum using symmetry of $X$. This also covers a pair with distance $r$ both ways for even $q$.

It suffices to prove $F_i>y_i$ when $y_i>0$. To see why this yields a strict LP bound, normalize $\langle X,\Omega\rangle=1$ on the support of the symmetrized mask. These entries lie in a compact simplex. Each row has a self-column supported there, so all row minima are bounded by $2q$ under this normalization. Setting all free entries to $2q$ can only increase the minima relative to any completion, since every column touching a free entry then costs at least $2q$. Thus the maximum total demand is attained and is strictly less than one. If the cost is zero, every self-column has zero load. Apply the separation statement of §1.

Divide row $i$ by $y_i$ and denote it by $x$. Thus $x_v+q x(O(v))\ge1$ at every vertex, where $x(U)=\sum_{v\in U}x_v$. Transfer $x_i/q$ to any one successor, setting $x_i=0$. This preserves the root constraint and cannot hurt any constraint at depths $1,\ldots,r-1$ since such vertices cannot point back to $i$. It does not increase the normalized $F_i$. From now on $\sigma_t=x(S_t)$ in the normalized problem.

Write $W_t=x(B_t)$, $W_0=0$, $\rho=1-1/q$. We have
$$
 \sigma_1\ge1/q,\qquad W_t+q\sigma_{t+1}\ge1
 \quad(1\le t<r). \tag{5}
$$
For the second inequality use weighted CH on the nonempty proper set $B_t$. Every outgoing arc from it ends inside or in $S_{t+1}$. Hence $W_t\ge1-\rho^t$ for $t\le r$. In particular the normalized cost is at least
$$
 2W_{r-1}+C_r\sigma_r
 \ge 2-(2-C_r/q)\rho^{r-1}.
$$
This proves the cases $q=2,3,4$ with lower bounds $5/4,10/9,65/64$. For the other two cases we need information about returns.

### 4.2 Complementary radii, valid for general $q$

For §§4.2–4.3 assume weighted CH($q$) on the nonempty proper induced subgraphs used in the proof, as furnished by the induction in §4.1 for the claimed cases. Throughout §4 the balls $B_t$ exclude the center and use forward arcs only.

Let $P$ be a nonempty proper induced vertex set of mass $W>0$. For $a\in P$ write $G_k(a)$ for the mass reached **inside $P$** in one through $k$ steps, excluding $a$. Suppose for every $1\le h\le k$ and every vertex $v$ reached from $a$ inside $P$ in zero through $h-1$ steps we have
$$
 x_v+q x(O(v)\cap P)\ \ge\ d_h(a),
 \qquad d_1(a)\ge\cdots\ge d_k(a)\ge0 .
$$
Then, for $k\le q$,
$$
 G_k(a)\ \ge\ \frac1q\sum_{h=1}^k\rho^{k-h}d_h(a)-(1-\rho^k)x_a. \tag{6}
$$
If $a$ has a successor in $P$, the first step gives $G_1\ge(d_1-x_a)/q$. At later steps apply weighted CH to the nonempty open ball through $h-1$ in $P$. Its outgoing arcs inside $P$ cannot return to $a$. Thus $G_h\ge\rho G_{h-1}+d_h/q$. Iteration gives the stronger subtraction $\rho^{k-1}x_a/q$. If $a$ is a sink in $P$, $x_a\ge d_1$ gives (6) directly.

For complementary $j+k=q+1$ with $1\le j,k\le q$, use expectation $\mathbb E$ over $a\in P$ with law $x_a/W$. A forward $j$-ball and a backward $k$-ball about $a$ are disjoint off $a$. The expected backward mass equals $\mathbb E G_k$ by exchanging the two summation indices. Hence
$$
 \mathbb E(G_j+G_k)\le W-\mathbb E x_a .
$$
If $C=2-\rho^j-\rho^k\le1$, (6) gives
$$
 W\ \ge\ \frac1q\sum_{n\in(j,k)}
       \sum_{h=1}^n\rho^{n-h}\mathbb E d_h(a). \tag{7}
$$
Here and below the outer sum counts both radii, including when they are equal. For $C>1$ add $(C-1)\mathbb E x_a$ to the left of (7).

### 4.3 An incidence bound for returns

Take $P=B_{t-1}$ and $L=S_t$ for $2\le t<r$. Write $W=x(P)$, $V=x(L)$, $m=1-qV$, $D=1-q\sigma_{t+1}$. Assume $m\ge0$ and $D>V$. Internal demands on $P$ are at least $m$ and demands within $P\cup L$ at vertices of $L$ are at least $D$.

For $1\le s\le q$ put $h_s(a)=x(\{b\in L:b\text{ reaches }a\text{ in at most }s\text{ steps inside }P\cup L\})$. We may use
$$
 d_h(a)=m+q h_{q+1-h}(a)
$$
in (7). If $b$ is counted and $a$ reaches $v$ in at most $h-1$ steps, $v\to b$ would close a walk of length at most $q+1$. We can therefore restore their mass to the lower bound. For $a\in B_{t-2}$, $d_1(a)$ can further be raised to one, since $a$ misses all of $L$.

The resulting incidence estimate is
$$
 \mathbb E h_s\ \ge\
 \frac{m}{qW}\sum_{v=1}^{s-1}\rho^{s-1-v}
 \min\{V,(\rho^{-v}-1)(D-V)\}. \tag{8}
$$
To prove it let $H_v$ be the vertices of $L$ reaching $P$ in at most $v$ steps inside $P\cup L$, and $b_v=x(H_v)$, $b_0=0$. No vertex of $L\setminus H_v$ points to $P$ or $H_{v-1}$ for $v\ge1$. If this complement is nonempty, weighted CH there gives
$$
 D\le V-b_v+q(b_v-b_{v-1}).
$$
If it is empty, $b_v=V$ and stays so. Induction yields $b_v\ge\min\{V,(\rho^{-v}-1)(D-V)\}$. For each vertex first reaching $P$ at time $v\le s$, choose an entry vertex. The closed ball there through $s-v$ steps in $P$ has mass at least $m(1-\rho^{s-v})$ by (6) with constant demand $m$, also true for zero steps. Every vertex in that ball counts the starting vertex in $h_s$. Interchanging sums gives a lower bound
$$
 \frac mW\sum_{v=1}^s(b_v-b_{v-1})(1-\rho^{s-v})
 =\frac{m}{qW}\sum_{v=1}^{s-1}\rho^{s-1-v} b_v .
$$
This proves (8), including the possibility that the entry vertex is a sink. No condition on the strongly connected components of either shell was used.

### 4.4 Closing $q=5$

Suppose the normalized cost is at most one. Use $P=S_1$, $L=S_2$, $W=\sigma_1$, $V=\sigma_2$ and $T=\sigma_3$. Write $W=1/5+e$ and $W+V=9/25+z$. From (5) and $W+V+T\le1/2$,
$$
 0\le z\le3/200,\qquad 0\le e\le5z/4,\qquad V\ge5/32 .
$$
Indeed $W+V\le3/8$ by $W+V+5T\ge1$, while $V\ge(1-W)/5$ yields the bound on $e$. Therefore
$$
 m=1/5-5z+5e,\quad m/W\ge5/8,\quad
 D-V\ge7/50+4z+e .
$$
Choose $j=k=3$, so $C=122/125$. In (7) the total allowance above the constant demand is
$$
 W-Cm\le1/5-C/8=39/500
$$
since the coefficient of $e$ is negative. Yet (8) with $\rho=4/5$ implies
$$
 2\sum_{h=1}^3\rho^{3-h}\mathbb E h_{6-h}
 \ge 2\sum_{h=1}^3\rho^{3-h}\frac{5/8}{5}
   \sum_{v=1}^{5-h}\rho^{5-h-v}
     \min\{5/32,(\rho^{-v}-1)7/50\}
 =\frac{617331}{5000000}.
$$
This exceeds the allowance by $227331/5000000$. The contradiction proves the strict row inequality.

### 4.5 Closing $q=6$

Here $r=4$. Suppose $2U+T\le1$, with
$$
 W=\sigma_1+\sigma_2,\qquad V=\sigma_3,\qquad U=W+V,\qquad T=\sigma_4 .
$$
Use $w=1/6$, $P_0=11/36$. By (5),
$$
 \sigma_1\ge w,\quad W\ge P_0,\quad U\le5/11,\quad
 W\le(6U-1)/5\le19/55,\quad V\ge(1-W)/6>1/10 .
$$
For $\rho=5/6$ and radii $(3,4)$ set
$$
 C=2-\rho^3-\rho^4=\frac{1217}{1296},\quad
 K=\rho^2+\rho^3=\frac{275}{216},\quad
 J=\rho+\rho^2=\frac{55}{36},\qquad
 B=\frac{KP_0+Jw}{6}=\frac{5005}{46656}.
$$

First $U<u=441/1000$. Otherwise apply (7) inside $B_3$ with baseline $D=1-6T\ge12U-5>0$. At $h=1$ use demand one for all starting vertices in $B_2$. At $h=2$ still use one for starting vertices in $S_1$, as one step stays inside $B_2$ and these vertices cannot have successors outside $B_3$. Thus
$$
 U\ge CD+(1-D)B/U\ge C(12U-5)+(6-12U)B/U.
$$
Here $D\le1$ and $C-B/u>0$. The last expression minus $U$ is increasing for $U\ge u$, since $12C-1-6B/u^2>0$ bounds its derivative from below. At $u$ it equals $332123/61236000>0$, a contradiction. Equivalently, the monotonicity follows by factoring the difference at two arguments and bounding the reciprocal product by $1/u^2$.

Next use $P=B_2$, $L=S_3$. Now $m=1-6V>0$. In (7) use $d_1=1$ for $S_1$, baseline $m$ elsewhere, without needing $D>V$ at this step. The result is
$$
 b(U,W):=C(1-6(U-W))+K(U-W)w/W-W\le0.
$$
This function decreases in $U$ since $6C>Kw/P_0$, and increases in $W$ since
$6C-1-Kwu/P_0^2=10787/2970>0$.
At $l=433/1000$, $b(l,P_0)=7651/1944000>0$. It follows that $l<U<u$. Consequently
$$
 D-V\ge12l-5-(u-P_0)=109/1800,\qquad
 m/W\ge(1-6(u-P_0))/P_0=843/1375 .
$$
The latter follows from $m/W=6+(1-6U)/W$ and $U>1/6$.

Use the first step of (7) as before, and add (8) only for $h\ge2$, avoiding any double count of the $S_1$ improvement. Set
$$
 H_s=\frac{843}{1375\cdot6}\sum_{v=1}^{s-1}\rho^{s-1-v}
             \min\{1/10,(\rho^{-v}-1)109/1800\}.
$$
Inequality (7) now forces
$$
 0\ge b(u,P_0)+\sum_{n\in(3,4)}\sum_{h=2}^n\rho^{n-h}H_{7-h}
 =\frac{9774305413}{4811400000000}>0.
$$
This completes the induction. These last positive differences are contradictions under a normalized row cost at most one. They are not stated as additive improvements to $c^*$.

**Boundary of the argument.** The general estimate (8) applies without any acyclicity or small-$\theta_i^*$ condition. The estimates above do not close all $q\ge7$. In particular, they use $m>0$ and $D>V$ at the chosen cuts, which cannot simply be postulated for larger radii. The counterexamples of §§2–3 have four-cycles and do not answer the separate bare-ball question.

## 5. A nonuniform one-sided construction on cyclic classes

**Theorem.** Let $q\ge16$ and let $H$ have $\delta^+\ge1$ and a map to $\mathbb Z/(q+1)$ increasing by one on every arc. There is a rational row-stochastic $Q$ with $\operatorname{Sym}(QM)\le\operatorname{Sym}(\Omega^+_{q+1})$. There is no indegree condition.

The proof uses two ways of distributing a row. Two vertices with disjoint successor sets allow extra mass to be placed at one distance without overloading the next distance. If no such pair exists at the relevant distances, a finite minimax distribution on the last layer determines how to spread the earlier layers.

### 5.1 Coefficients and reverse choices

Use $r,\ell$ as in §1 and $b=\ell-1$. Write $S_d(k)$ for the set of endpoints of length-$d$ walks from $k$. These sets are nonempty and pairwise disjoint for $0\le d\le r$ by the grading. Define
$$
 c_{r-1}=1/q,\qquad
 c_b=(q-1)/q^2\ \text{if }q\text{ is even},\qquad
 c_j=(2-c_{j+1})/q\quad(j=b-1,\ldots,1),
$$
$$
 c_0=\frac{q(2-c_1)-1}{q^2-1},\qquad
 \gamma=(1-c_0)/q,\quad e=\frac{q\gamma}{q-1},\quad
 B=1-qe,\quad T=1+qe,\quad C=\frac{2(q-1)}{q^2}.
$$
When $q$ is odd $b=r-1$. The equations
$$
 c_0+q\gamma=1,\quad qc_0+c_1+\gamma=2,\quad
 qc_{d-1}+c_d=2\ (2\le d\le b),\quad qc_{r-1}=1
$$
together with $qc_b+c_{r-1}=1$ for even $q$ sum to $(q+1)(\sum c_d+\gamma)=q+1$.
Backward recursion gives $0<c_j\le2/q$ for $j\ge1$, and
$$
 c_0\ge(2-3/q)/q,\quad
 0<\gamma\le(q^2-2q+3)/q^3,\quad B\ge(q-3)/(q(q-1))>0 .
$$
In particular $e<1/q$. For $1\le d\le b-1$,
$$
 c_d\ge C\ge\gamma+e,\qquad
 c_{b-1}\ge 2/q-1/q^2\ge 2e=\gamma+e+e/q .
$$
The two comparisons with $\gamma,e$ follow after clearing denominators from $q^2-6q+3\ge0$ and $q-5\ge0$.

For each row $i$, look for a vertex $j$ and the smallest $1\le h\le b-1$ meeting one of these tests.

1. For $h=1$, $j\to i$ and each $w\in O(j)\setminus\{i\}$ shares a successor with $i$.
2. For $h\ge2$, every $w\in O(j)$ reaches $i$ in exactly $h-1$ steps.

Call $i$ good if such a choice exists, bad otherwise. In a good row put $\gamma$ at one such $j$, called the reverse choice. This contributes $\gamma$ at column $j$ and $q\gamma$ at its successors. For $0\le d\le r-1$, start row $k$ with forward mass on $S_d(k)$ given by
$$
 u_d=c_d+1_{\{k\ {\rm bad}\}}\left(e1_{d=b}-(e/q)1_{d=b-1}\right).
$$
The combined mass is one because $e-e/q=\gamma$. For $1\le d\le b$,
$$
 q u_{d-1}+u_d\le 2-\gamma1_{d=1}. \tag{9}
$$
At level $b$ the two changes cancel, and at $b-1$ they only decrease the left side.

For the row at $k$, set $s_d=1$ if $1\le d\le b-1$ and $S_d(k)$ contains a pair with disjoint successor sets, and zero otherwise. A reverse contribution from row $i$ with $h\ge2$ to column $k$ requires $s_d=1$ at the distance $d$ from $k$ to $i$. Indeed $d=h$ when $k=j$, and $d=h-1$ when $k\in O(j)$. Take a length-$d$ path from $k$ to $i$ ending $z\to i$. Minimality rules out $z$ as an $h=1$ choice. Some $w\in O(z)$ has successors disjoint from those of $i$, and $w,i\in S_d(k)$. Each reverse contribution is at most $q\gamma$.

For $h=1$ there is a possible $\gamma$ across an arc, already reserved by (9). The $q\gamma$ terms are on the diagonal or on same-class pairs sharing a successor. These latter pairs have no positive-length forward load and can pay $q\gamma$ in each direction. Diagonal load is at most $c_0+q\gamma=1$.

### 5.2 Rows with a disjoint pair

If some $s_d=1$, let $m$ be the last such index. Use masses
$$
 v_d=u_d+\gamma(s_d-s_{d+1})+e(1_{d=m}-1_{d=r-1}).
$$
At a flagged layer divide its mass equally between a witnessing pair. At each other layer choose one vertex. The masses are nonnegative and telescope to the prescribed sum. Indeed $u_0\ge\gamma$, $u_{r-1}\ge e$ and $u_d\ge\gamma+e$ at every flagged layer, including $b-1$ by the stronger bound above.

Both the mass at a single vertex of layer $d$ and the mass sent by that layer to any one successor before multiplication by $q$ are at most $u_d-\gamma s_{d+1}$. At an unflagged layer this is immediate. At the last flagged layer it follows from $(u_m+\gamma+e)/2\le u_m$. At earlier flagged layers it follows from $u_d\ge2\gamma$ and disjointness. Thus the forward load in layer $1\le d\le b$ is at most
$$
 q u_{d-1}+u_d-q\gamma s_d.
$$
This covers every possible opposite reverse contribution as proved in §5.1. The mass reduction at $r-1$ will be used at the terminal distances.

### 5.3 Rows without a disjoint pair

Let $D$ be the bad vertices of $S_r(k)$. On $S_{r-1}(k)$ take a probability distribution $P$ minimizing
$$
 p=\max_{i\in D}P(\{v:v\to i\}).
$$
For $D=\varnothing$ take $p=0$ and arbitrary $P$. If $p>0$, the finite matrix minimax theorem gives a probability distribution $\omega$ on $D$ with $\omega(O(v))\ge p$ for every $v\in S_{r-1}(k)$. Equivalently, separate the convex hull of the incidence rows from the open orthant of vectors whose coordinates are all less than $p$. The separating coefficients are nonnegative and can be normalized to sum to one. All these choices can be rational by taking vertices of the rational feasible polytopes.

Put
$$
 t_0=r-b+2,\quad L=b-t_0=2b-r-2,\quad
 a=\frac{p(C-e/q)}{1+1/q},\qquad
 \delta=\begin{cases}(1-B/p)_+/q&p>0,\\0&p=0.\end{cases}
$$
Here $v_+=\max(v,0)$. Subtract $\delta$ at $r-1$ and use $P$ there. Add $a$ at every $t=t_0,\ldots,b-1$, and subtract $a/q$ at $t_0-1$. The two subtractions preserve nonnegativity since $\delta\le1/q$, $a\le C$ and $u_{t_0-1}\ge C-e/q$. Place other unchanged or reduced masses at single vertices unless $P$ was specified.

For each augmented $t$ with $p>0$, fix $z\in S_{t-1}(k)$ and sample $i$ according to $\omega$. Choose a successor $v$ of $z$ that cannot reach $i$ in $r-t$ steps. Otherwise $z$ would be a reverse choice for $i$ at $h=r-t+1\in[2,b-1]$. Use the resulting law of $v$ for the **whole** mass $u_t+a$. Every $w\in S_{t+1}(k)$ reaches at least $p$ of $\omega$ in $r-t-1$ steps by extending to one vertex of $S_{r-1}(k)$ and then taking its outgoing arcs. Therefore $\Pr(v\to w)\le1-p$. For $p=0$ use arbitrary single vertices.

The first augmented direct load is offset by the previous subtraction. Later loads through layer $b$ are bounded by the original (9) because
$$
 q(1-p)(u_t+a)+a\le q u_t,\qquad
 (q+1)a=qp(C-e/q)\le qp u_t .
$$
There are no opposite reverse terms with $h\ge2$, by the absence of flags. Before the subtraction of $\delta$ the net increase is $pG$, where
$$
 G=(L-1/q)(C-e/q)/(1+1/q).
$$
It covers $\delta$ since $(p-2B)^2\ge0$ gives $\delta\le p/(4qB)$ and
$$
 4qBG\ \ge\
 \frac{2(1-10/q-2/q^2)(2-3/q)(1-3/q)}{1-1/q^2}>1 .
$$
For the first inequality use $L\ge(q-10)/2$, $e\le1/q$ and the lower bound on $B$. The numerator alone exceeds one at $16$ and has increasing positive factors thereafter.

### 5.4 Terminal checks

For odd $q$ the only opposing forward distances are $r,r$. With source types as rows and destination types as columns, the load bounds at $r$ are
$$
 \begin{array}{c|cc}
 &\text{good}&\text{bad}\\\hline
 \text{good}&1&B\\
 \text{bad}&T&1
 \end{array}
$$
Rows of §5.2 lose $qe$ from their terminal cap. For §5.3 the bounds to bad endpoints use $p(1-q\delta)\le B$ and $p(T-q\delta)\le B+p(1-B)\le1$. Opposite entries sum to at most two since $T+B=2$.

For even $q$, at $\ell=r-1$ the load is at most $qu_b+u_{r-1}$, equal to one for good sources and $T$ for bad sources. At $r$ the bound is one to good destinations and $B$ to bad destinations. Thus opposite $\ell,r$ loads sum to at most two, and a lone $r$ load is at most one, the available unordered budget. The grading excludes any other overlap of opposite positive forward lengths. All loads lie on supported entries. Finally scale each row down to mass one if necessary. Nonnegativity ensures this preserves every upper bound, proving the theorem.

## 6. An exact shortcut example and reproduction

In vertex order $0,\ldots,9$, the outgoing lists of `EulVar1(q=4)` are
$$
 (\{1,3\},\{2\},\{3\},\{4,7\},\{5\},\{6\},\{0\},\{8\},\{9\},\{0\}).
$$
The parallel paths of lengths one and three from 0 to 3 violate the grading of §5. A direct nonuniform primal on the **bare** mask is
$$
 10Q=\begin{pmatrix}
0&4&0&0&0&0&0&1&3&2\\
1&4&0&0&0&0&3&2&0&0\\
0&2&1&3&2&1&0&0&1&0\\
2&3&0&0&2&0&3&0&0&0\\
2&0&2&0&3&0&3&0&0&0\\
2&0&0&0&1&3&4&0&0&0\\
3&1&0&1&0&1&4&0&0&0\\
2&0&3&0&0&0&3&2&0&0\\
0&1&4&0&0&0&0&2&0&3\\
4&1&0&2&0&0&0&3&0&0
\end{pmatrix}.
$$
For $N=10Q$, each row sums to 10 and the verifier checks $N_{ij}+4\sum_{k\to j}N_{ik}$ plus its transpose against $10(\Omega_{ij}+\Omega_{ji})$ at every pair.

From the deliverable directory run

```sh
/home/brielms/.venvs/dag_ch/bin/python -u -B -W error verify_astra_u1.py
```

The verifier uses only integers and `fractions.Fraction`. It builds the two graphs from the arc lists, checks the graph hypotheses and the unrestricted dual matrix products, independently computes all four costs, and checks weighted CH on the same examples. It verifies the affine margins, the finite rational sums in §4, the ten-vertex primal and coefficient checks for both parities in §5. These checks complement the parameterized proofs. They do not certify unrestricted CH or the open $q\ge7$ bare-ball statement.

### Local antecedents

The LP, the two smaller support obstructions, and the original drop inequality appear in Wave 16 Slot 3, §§1–2, `../wave16_s3_ch3_master_q_4on3_linear_strike/report.md`. The proposed minimal kernel and all-$q$ extension are in Cycle 5 Carbon A, §1, `../cycle5_carbon_masterq4on3_dnn_and_global_ch4/report.md`. Equations (4)–(5) and the starting coefficients in §5 are restated from Wave 17 Slot 1, §§3.5–3.6, `../wave17_s1_pure_linear_masterq_4on3_and_allq/report.md`. The negative results here concern the stronger LP conjectures proposed there.

