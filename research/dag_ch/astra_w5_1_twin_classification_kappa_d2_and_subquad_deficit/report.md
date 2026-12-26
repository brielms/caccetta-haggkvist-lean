# Twin classes near full connectivity and pure witnesses on sharp circulants

Fix $q\ge3$. A graph here is finite, oriented and **$q$-free**, meaning it has no directed cycle of length at most $q$. Equivalently it has no positive closed walk that short. A **tight** graph has constant outdegree $D>0$ and $n=qD+1$ vertices. Doubly regular means the indegrees are also $D$. A twin class has both open neighborhoods constant. We specify when a conclusion also excludes repetitions in just one neighborhood map.

## Results

* For **every $q\ge3$**, every doubly regular tight graph with $\kappa=D-2>0$ is $C_{qt+1}^{1,\ldots,t}[C_{2q+1}^{1,2}]$ with $D-2=(2q+1)t$. The minimal fragments are exactly the copies of the inner power. Both open neighborhood maps are injective.
* At $q=3$ and $\kappa=D-1>0$, any repetition of either open neighborhood forces a pair sharing both neighborhoods, with $D-1$ common predecessors and a specific pair of fragments described in §2. This nonregular case remains open.
* Without any connectivity assumption there is a cut bound in terms of the **total** indegree deficit at every cutoff. At three the regular bound improves to $b-1\le 693(D-1)/4000$. We give stationary, matrix and common-successor tests for exclusion. The asymptotic calculation below concerns a relaxation. An actual example with two twins would contradict CH at its cutoff.
* For **every $q\ge3$** every sharp circulant attachment in the question admits a pure level-one witness, with arbitrary exterior arcs subject to freeness. In particular the $2k$ restriction at three can be removed. All the new rows use rational masses on the core alone.

The arguments are mathematical proofs. Section 5 specifies the finite checks separately. We use [Wave 2 #5, §1](../astra_w2_5_grand_strategy_synthesis_and_datg_monograph_roadmap/report.md) for the distinction between these problems and literal CH. In its Corollary A′ the one-sided statement is phrased for incoming rows. The same reduction works for outgoing rows by changing the **first** edge of a walk between copies. Reversing the whole graph would require care because the outdegree assumption is one-sided. We do not prove unrestricted twin exclusion.

## 1. The regular classification at connectivity $D-2$

Write $O,I$ for open successor and predecessor sets, $\Gamma Y=Y\cup O(Y)$, $B_j(Y)=\Gamma^jY$, $\partial Y=\Gamma Y\setminus Y$, and $b(Y)=|\partial Y|$. A vertex in place of a set denotes a singleton. Write $O_Y(x)=O(x)\cap Y$, $I_Y(x)=I(x)\cap Y$ and $d^-_Y(x)=|I_Y(x)|$. A minus superscript on a ball or expansion means reversal. The connectivity is the minimum boundary over nonempty sets with proper expansion. A **fragment** realizes this minimum. Its exterior $V\setminus\Gamma Y$ is a reverse fragment, since its reverse boundary is contained in $\partial Y$ and its reverse expansion misses $Y$. Here $C_m^{1,\ldots,t}$ uses steps $1,\ldots,t$ modulo $m$, and substitution uses complete joins along all outer arcs.

**Theorem 1.** Fix $q\ge3$. Suppose both degrees equal $D$, the order is $qD+1$, there are no directed cycles of length at most $q$ and $k=\kappa=D-2>0$. For $h=2q+1$ we have $k=ht$ for an integer $t\ge1$, and the graph is
$$
                 C_{qt+1}^{1,\ldots,t}[C_h^{1,2}].
$$
In particular each open neighborhood map is injective.

The proof has three stages. Inside a smallest fragment we exclude a second small boundary near a vertex. An estimate on the growth of balls then produces a periodic sequence of internal successors. Finally the boundary of the fragment supplies new fragments, and their periodic sequence partitions the graph.

For the proof set $k=D-2$ and $h=2q+1$. We call an inclusion-minimal fragment an atom in this proof. We will use submodularity with its equality statement
$$
 b(U\cap W)+b(U\cup W)\le b(U)+b(W),\qquad
 \Gamma(U\cap W)=\Gamma U\cap\Gamma W\quad\text{in equality}.
$$
All atoms here induce strong subgraphs. A proper terminal component of an atom would have boundary at most $k$ and proper expansion. In particular they have internal predecessors, since singletons have boundary $D$.

### A propagation lemma

We record a form of the module argument in [Wave 4, §2.3](../astra_w4_1_tight_twin_free_and_sharp_face_dnn/report.md). Suppose $b(J)=a$ and all nonempty subsets of $J$ have boundary at least $a$. Call sets attaining $a$ tight in this paragraph. Suppose the minimal tight subsets $B$ have exterior rows $T_B=\partial B$ with
$$
 b(T_B)=b(\Gamma B)=a.
$$
Suppose each of $T_B$ and $\Gamma B$ has union of boundary at least $a$ with every tight subset of $J$ it meets. Suppose between distinct minimal sets every adjacency is a complete join. Then some minimal set $B\subseteq J$ satisfies $T_B=\partial J$.

Indeed intersecting tight sets in $J$ have tight intersection and union. Thus distinct minimal ones are disjoint and every tight set contains in full every minimal one it meets. Nonempty intersections of $T_B$ or $\Gamma B$ with tight sets are tight as well. For completeness suppose there is a cycle of minimal sets in $J$, and choose a minimal tight $L\subseteq J$ containing such a cycle. Use a shortest cycle $(B_i)$ there, of length $s\ge4$, and indices modulo $s$. Intersections with $L$ of the closed expansions of paths along the cycle are tight by successive overlaps. In particular
$$
 L_i=L\cap\Gamma\left(\bigcup_{j\ne i,i+1}B_j\right)
$$
is tight and contains every cycle set except $B_{i+1}$, by chordlessness. Any two distinct $L_i$ intersect and have union $L$ by minimality. The sets $E_i=L\setminus L_i$ are disjoint, contain $B_{i+1}$, and lie in $\Gamma B_i$ since the path omitting just $B_{i+1}$ expands inside $L$ to all of $L$. Thus $\Gamma L_i$ contains $L$ and $\partial L\setminus O(L_i)$ are disjoint sets of sizes $|E_i|$.

Put $N=\sum|E_i|$. If $Z=\bigcap L_i$ is nonempty, it is tight and its minimal sets induce an acyclic digraph by minimality of $L$. Take a sink $B$ among them. Then $T_B\cap Z$ is empty, since otherwise the intersection is tight and contains a minimal set. But $T_B$ misses at least $N$ vertices in $\partial L$ and must therefore contain every $E_i$, including every cycle set. Since $L$ is covered by their closed expansions, this gives a digon. Thus $Z$ is empty. For every $i$,
$$
 N-|E_{i-1}|\le |T_{B_i}\cap L|\le |E_{i-1}|+|E_i|-|B_i|.
$$
The lower bound follows from the missed boundary sets for all $L_j$ containing $B_i$. For the upper bound $T_{B_i}\cap L$ lies in every $L_j$ with $j\notin\{i-1,i\}$. Summing is impossible. Thus the digraph of minimal sets in $J$ is acyclic. For a sink $B$ one has $T_B\cap J=\varnothing$ as above, so $T_B=\partial J$ by size.

### Local setting

For now allow arbitrary $q\ge3$. Choose a smallest fragment $F$ across both directions, reversing if necessary. Then $f=|F|\le(n-k)/2$, because the exterior is a fragment in reverse. We prove the same local conclusions for any atom $F$ contained in $O(u)$, since then $f\le D$. In either setting $b(F\cup Y)\ge k$ whenever $|Y\setminus F|\le D$, even in case of full expansion, by size. More generally, whenever $b(F\cup Y)\ge k$ and $F\cap Y$ is nonempty and proper in $F$, we have
$$
 b(Y)\ge b(F\cap Y)\ge D-1.                                         \tag{A}
$$

For $x\in F$ write $P_x=F\cap B_1(x)$ and $r_x=|P_x|-1\ge 2$. For $1\le j\le q-2$, the intersection $F\cap B_j(x)$ is proper since it misses an internal predecessor of $x$. All such balls have boundary at least $D-1$. Indeed if the boundary were $k$, in the smallest-fragment setting their reverse exterior would have size at least $f$, so $|F\cup B_j(x)|\le n-k$ and (A) gives a contradiction. In the outgoing-row setting $\Gamma(F\cup B_j(x))$ misses $u$, again giving (A). Counting $B_{q-1}(x)$ against $I(x)$ shows
$$
 D-1\le b(P_x)\le b(B_1(x))\le D+q-3 .                                         \tag{B}
$$

### Excluding the second small boundary for all $q\ge3$

Let $F$ be as in the local setting. We show that for $v\in F$ every nonempty subset of $F\cap(B_2(v)\setminus\{v\})$ has boundary at least $D$. Otherwise take an inclusion-minimal such subset $H$ of boundary $D-1$. It induces a strong subgraph by the terminal-component argument, using the lower bound $D-1$ for proper subsets of $F$. It is not a singleton.

Fix $x\in H$, write $B_j=B_j(x)$ and $R_j=F\cap B_j$. For $1\le j\le q-2$ the union $H\cup R_j$ misses $v$, while the intersection misses an internal predecessor of $x$ in $H$. Hence
$$
 b(H\cup R_j)\ge D-1,\qquad b(H\cap R_j)\ge D,\qquad b(R_j)\ge D.   \tag{C}
$$
Moreover $b(B_j)\ge D$ for $1\le j\le q-3$. Indeed, otherwise uncrossing $B_j$ with $H$ gives $b(Y)\le k$ for $Y=H\cup B_j$. Its expansion misses $v$, as $v$ reaches every vertex of $H$ within two steps and $2+j+1\le q$. Thus $Y$ is a fragment. For $F$ smallest across directions the reverse exterior of $Y$ has size at least $f$, whence $|F\cup Y|\le n-k$. For $F\subseteq O(u)$ the expanded union misses $u$. Either way (A) gives $b(Y)\ge D-1$ since $F\cap Y$ misses $v$, a contradiction.

We claim $b(P_x)=D$. By (C) it cannot be smaller. If larger, then $b(B_1)\ge b(P_x)>D$. The last tested boundary $b(B_{q-2})$ is at least $D-1$, and all earlier ones are at least $D$. Counting through $B_{q-1}$ against $I(x)$ forces $q\ge4$ and
$$
 b(P_x)=b(B_1)=D+1,\qquad b(B_j)=D\ (2\le j\le q-3),
 \qquad b(B_{q-2})=D-1.                                        \tag{D}
$$
This implication uses no equality between $b(P_x)$ and $b(B_1)$ in advance.

We show that $b(F\cup B_{q-2})\ge k$, contradicting (C) by uncrossing. For $F\subseteq O(u)$ this follows by missing $u$ in the expansion. For $F$ smallest across directions and $f\le D+2$, use $|B_{q-2}|=(q-2)D+2$ from (D) and the common root, giving $|F\cup B_{q-2}|\le f+(q-2)D+2-1\le n-k$. Suppose therefore $f\ge D+3$. For $1\le j\le q-3$ we prove successively that $F\cup B_j$ is a fragment. Its size at $j=1$ is at most $f+D-2<n-k$. Whenever its size is strictly below $n-k$, its boundary is at least $k$ and equality follows by uncrossing, since $b(R_j)\ge b(B_j)$ by (C) and (D), using $R_1=P_x$. Equality then implies proper expansion. Its reverse exterior has size at least $f$. The next union has size at most $n-k-f+b(B_j)$, which is strictly below $n-k$ because each step adds at most $D+1<f$. This proves the desired size bound through the last tested union.

Now $b(P_x)=D$ and (C) give $b(H\cap P_x)=D$. Removing $x$ loses at least $x$ in the expansion, so $b(O(x)\cap H)=D$ too.

We recall explicitly how the [Wave 4, §2.1](../astra_w4_1_tight_twin_free_and_sharp_face_dnn/report.md) acyclicity lemma now gives a cycle. All proper nonempty subsets of $H$ have boundary at least $D$, so all internal outgoing rows are acyclic by that lemma. Choose $x$ minimizing their size $r$ and a sink $y$ in its internal row. Then $O(y)$ is disjoint from $H\cap B_1(x)$, hence is its boundary by size. It contains the $D-r$ exterior targets of $x$, so $y$ has the same exterior targets and internal degree $r$. Iterate and take a periodic orbit of sink choices. The union of their internal rows is successor closed inside $H$, since successors of the row at $x$ lie in $(H\cap B_1(x))\cup O(y)$ and cannot include $x$. Its exterior targets lie in the common $D-r$ targets, so $D-r\ge D-1$ and $r=1$. The cycle is all of $H$ by minimality. Write $T_H=\partial H$.

Every $x\in H$ now has all first $q-1$ increments exactly $D$. Indeed if $b(B_j(x))=D-1$ at any tested radius, then $Y=H\cup B_j(x)$ has boundary at most $k$ as above. The set $T_H$ cannot return to $H$ within $q-1$ steps, since every cycle vertex sends to every element of $T_H$. All exterior predecessors of $x$ therefore lie outside $\Gamma H$ and outside $B_{j+1}(x)$ by girth. Thus $Y$ is a fragment. Moreover since $F$ is strong, there is an arc from some $p\in F\setminus H$ to a member of $H$. Any path of length at most $q-2$ from $H$ to $p$ leaves $H$ via $T_H$ and can be closed at that member by changing the tail of the first exiting arc. This is impossible, so $Y$ misses $p$. The same uncrossing with $F$ as above gives the contradiction. Counting now forces the increment equalities, even if $b(B_1(x))$ was initially allowed to exceed $b(P_x)$.

Now $B_{q-1}(x)=V\setminus I(x)$. This ball consists of $q$ consecutive cycle vertices and $B_{q-2}(T_H)$, so the cycle has length $q+1$ and its exterior predecessors are common. From $|B_2(x)|=2D+1$ we also have $|\Gamma T_H|=2D-2$, giving $b(T_H)=b(\Gamma H)=D-1$.

Such a $(q+1)$-cycle $H$ inside $F$ cannot persist. Put $J=T_H\cap F$, nonempty since $H$ is proper and $F$ is strong. Uncrossing $F,T_H$ gives
$$
 b(J)=D-1,\qquad \Gamma J=\Gamma F\cap\Gamma T_H.
$$
Each minimal set of boundary $D-1$ inside $J$ is a $(q+1)$-cycle of the same kind, by the preceding argument with $v\in H$. Distinct such cycles have complete joins when adjacent by both common neighborhoods. The propagation lemma applies to $J$ at $a=D-1$. Indeed, for such a cycle $B\subseteq J$, any union of a subset of $J$ with $T_B$ or $\Gamma B$ misses $H$ by orientation. When it meets $F$ its boundary is at least $D-1$ by the local setting. Choose $H'\subseteq J$ with $T_{H'}=\partial J$. Put $E_H=T_H\setminus F$. The expansion equality gives $E_H\subseteq\partial J\setminus F=E_{H'}$. Iterate on a periodic orbit of these $(q+1)$-cycles. The $E_H$ coincide, and the union of the corresponding $J$ is successor closed inside $F$ with all its exterior targets in that fixed set of size at most $D-1-(q+1)<k$. This is impossible, proving the secondary cut assertion.

### Producing the orbit at every cutoff

We work in either local setting, with no additional hypothesis. Use
$$
 Z_i(x)=\Gamma_{G[F]}^i\{x\},\qquad U_i(x)=F\cup B_i(x),\qquad
 Y_i(x)=B_i(x)\setminus F .
$$
The first is an intrinsic ball. Its boundary $b(Z_i(x))$ will always be taken in the full graph.

**Sink lemma.** Every subset of $O_F(v)$ of boundary $D$, for $v\in F$, has a sink. Here and below $O_F(v)=O(v)\cap F$. We adapt [Wave 4 #4, §1](../astra_w4_4_odd_return_kappa_d2_and_c4_opposite_ch/report.md). Suppose otherwise and take a minimal sinkless such subset $A$. Each $w\in A$ has an internal predecessor since deletion of a source preserves sinklessness and cannot increase the boundary, and the secondary-cut assertion gives the floor $D$ within $A$.

We produce a proper subset $L(w)$ of $A$ containing $w$ and all its successors in $A$, with boundary $D$. If $b(P_w)=D$, intersect $P_w$ with $A$. Their union lies in $F\cap(B_2(v)\setminus\{v\})$, so the intersection has boundary $D$ by the secondary-cut assertion. Otherwise $b(P_w)>D$ by deleting $w$ and applying the same assertion at $w$. Thus $b(B_1(w))>D$ and some $b(B_l(w))=D-1$, $2\le l\le q-2$, by counting through $B_{q-1}(w)$. The expansion of $A\cup B_l(w)$ misses $v$ by girth. Its boundary is at least $D-1$, since if it were $k$ the union would be a fragment meeting $F$ but missing $v$. This is impossible by (A), using the reverse exterior size at least $f$ in the smallest-fragment setting or the common predecessor in the row setting. Uncrossing gives $b(A\cap B_l(w))=D$. Both constructions miss an internal predecessor of $w$, so $L(w)$ is proper.

Choose $w$ of minimum internal degree $r$ in $A$ and a sink $z$ in $L(w)$, available by minimality of $A$. Then $O(z)=\partial L(w)$ by size, so it contains all exterior successors of $w$ outside $A$. Thus $z$ has the same exterior row and internal degree $r$. Iterate around an orbit. The union of the corresponding sets $L(w)$ has boundary at most $D-r$, since each step's successors lie in that same exterior row or in the union. This contradicts the boundary floor $D$ within $A$.

**A size estimate for intrinsic balls.** Fix $x\in F$ and omit it from the arguments. Suppose $1\le t\le q-2$ and
$$
 |U_i|<n-k,\qquad b(Z_i)\ge D\quad(0\le i\le t),
 \qquad b(Z_j)>D\quad\text{for at least one }j\le t.                \tag{E}
$$
Put $d=q-2-t$ and $\epsilon_i=b(U_i)-k\ge0$ for $0\le i\le t$. We claim
$$
 1+\sum_{i=0}^t\epsilon_i\le C:=|B_{t+1}|-1-(t+1)D\le d,
 \qquad |U_{t+1}|<n-k.                                            \tag{F}
$$
Indeed $|\Gamma Y_i\setminus\Gamma F|=|Y_i|+\epsilon_i$ by the definition of $U_i$. These vertices and the exterior contacts of $Z_i$ with $\partial F$ are disjoint subsets of $Y_{i+1}$. Thus
$$
 |Y_{i+1}|-|Y_i|+|Z_{i+1}|-|Z_i|\ge\epsilon_i+b(Z_i).
$$
Sum and use $Z_{t+1}\sqcup Y_{t+1}\subseteq B_{t+1}$ for the lower bound. The remaining $d$ actual increments are at least $D-1$, while $B_{q-1}$ misses $I(x)$, giving the upper bound. Thus $d\ge1$ and there must be some $l$ with $t<l\le q-2$ and $b(B_l)=D-1$.

In the row setting $U_{t+1}\subseteq B_{t+2}(u)$ for the common predecessor $u$, so this union misses $I(u)$ since $t+2\le q-1$. Suppose instead $F$ is smallest across directions. Each intrinsic increment is at least $b(Z_i)-k\ge2$, with one strict, so $|Z_{t+1}|\ge2t+4$. If $|U_{t+1}|\ge n-k$, then
$$
 dD+2-d+2t+4\le n-k-|B_{t+1}|+|Z_{t+1}|
 \le f\le ((d+t+1)D+3)/2 .
$$
This implies $d\le t$, since otherwise $(d-t-1)D\le 2(d-t-1)-2t-7$ is impossible. Thus $f>dD+d$. Now take the last $s\le t$ with $\epsilon_s=0$, which exists because $U_0=F$. We have $t-s\le d-1$ by the first bound in (F). The set $U_s$ is a fragment since $|U_s|<n-k$, hence $|U_s|\le n-k-f$. The same summed growth through radius $s$ gives $|B_s|\ge1+sD$, also true for $s=0$. Consequently
$$
 |U_{t+1}|-|U_s|\le |B_{t+1}|-|B_s|\le(t+1-s)D+d\le dD+d<f,
$$
a contradiction. This proves (F).

**Passing a strict increment backwards.** A sink step $x\to y$ means $b(P_x)=D$ and $y$ is a sink in $X=O_F(x)$. Such a step is available whenever $b(P_x)=D$ by deletion of $x$ and the sink lemma. Then $O(y)=\partial P_x$ by size, so $\Gamma P_x=P_x\cup O(y)$ and $O(x)\setminus F\subseteq O(y)\setminus F$. Consequently
$$
 Z_{i+1}(x)=P_x\cup Z_i(y),\qquad U_i(x)\subseteq U_i(y)\quad(i\ge0).       \tag{G}
$$
For the first identity iterate the expansion of $P_x$ inside $F$. For the inclusion, $B_1(x)\subseteq P_x\cup B_1(y)$ and expansion gives $B_i(x)\subseteq P_x\cup B_i(y)$ inductively.

Suppose (E) holds at $y$ with the first strict index exactly $t$. Choose $l>t$ as in (F). We have
$$
 b(P_x\cup B_l(y))\ge D-1.
$$
Indeed $|B_l(y)|\le n-D-(D-1)=(q-2)D+2$, so $|P_x\cup B_l(y)|\le(q-1)D+2<n-k$ by the common vertex $y$. A boundary at most $k$ would give a fragment. But this union meets $F$ and misses an internal predecessor of $x$, since it lies in $B_{l+1}(x)$. This is impossible by (A) as in the sink lemma. In the row setting, the expanded union with $F$ misses the common predecessor $u$ because $y\in F\subseteq O(u)$ and $l\le q-2$.

Now $K=P_x\cap B_l(y)$ lies in $X$ and contains $y$, hence $b(K)=D$ by uncrossing and the secondary-cut assertion. Since $O(y)$ misses $X$, we have $\partial K=O(y)$. If $K\setminus\{y\}$ is nonempty, deleting $y$ cannot increase the boundary as $K$ contains no predecessor of $y$. By the sink lemma this smaller tight set has a sink $z$, which must satisfy $O(z)=O(y)$. This is impossible since $y$ reaches $z$ within $l$ steps, giving a short return at $z$ by replacing the first tail. Thus $K=\{y\}$.

For $1\le i\le t$, the intersection of $P_x$ with $Z_i(y)$ is therefore just $\{y\}$ and the intersection of their full expansions is exactly $\Gamma\{y\}$, since $i+1\le l$ and $\Gamma P_x=P_x\cup O(y)$. By (G) and equality in submodularity,
$$
                       b(Z_{i+1}(x))=b(Z_i(y)).
$$
Also $|U_i(x)|<n-k$ for $i\le t+1$ by (F) and (G). Thus (E) passes to $x$ with first strict index $t+1$.

**Closing the orbit.** Choose a minimal nonempty proper subset $H$ of $F$ with boundary $D-1$, available by deleting any one vertex from $F$. It is strong with internal predecessors by minimality. Choose $p\to x_0$ from $F\setminus H$ into $H$. For every $1\le i\le q-2$, the union $H\cup Z_i(x_0)$ misses $p$ and the intersection misses an internal predecessor of $x_0$ in $H$. Their boundaries are at least $D-1$ and $D$, respectively. Thus $b(Z_i(x_0))\ge D$ at every tested index.

Follow sink steps from $x_0$ as long as possible. If they stop at $w$, then $b(P_w)>D$ by the secondary-cut assertion and deletion of the root. Thus (E) holds at $w$ with $t=1$, since $|U_1(w)|\le f+D-2<n-k$. Pass (E) backwards to $x_0$. Each step is possible since (F) excludes $t=q-2$ already. At $x_0$ all the remaining intrinsic boundaries are at least $D$, so (F) extends (E) one index at a time to $q-2$, again impossible. Consequently a periodic orbit exists.

Along sink steps exterior rows are nested and internal outdegrees nonincreasing. Thus on the orbit all exterior rows coincide and the internal degrees are constant, say $r$. The union of the orbit's internal rows is successor closed inside $F$ and has boundary at most $D-r$, by the same argument as for $H$ in the secondary-cut proof. Hence $r=2$ by connectivity and the union is $F$ by minimality.

### The two possible internal orbits

Write the periodic orbit as $C=\{x_i\}$ with distinct vertices in cyclic order, each $x_{i+1}$ the chosen sink in $O_F(x_i)=\{x_{i+1},z_i\}$. Put $T=\partial F$.
Every $x_i$ sends to all $T$. Moreover $O(z_i)\cap F\subseteq\{x_{i+1},x_{i+2},z_{i+1}\}$ by the sink equality $\partial P_{x_i}=O(x_{i+1})$. Thus every vertex of $F$ has internal outdegree at most three and reaches an orbit vertex by one arc. The set $T$ cannot reach $F$ in $q-2$ or fewer steps, since one more arc reaches the orbit and one further arc closes the walk. If the orbit has $c$ vertices, $B_{q-1}(T)$ misses all $c$, so $c\le n-qk=2q+1$ and $f\le 2c$.

Also $c\ge q+1$ by girth. If $z_i=x_j$ for some $i,j$, then $x_{j+1}=z_{i+1}$ since $j\ne i,i+1$. Iteration shows every $z_i$ is on the orbit at a fixed offset. Thus $F=C$ and both internal degrees are two. A vertex cut of size one inside $F$ would leave each of its two sides containing a cycle by the two degree floors, impossible since $f\le 2q+1$. Hence the internal connectivity is two, and ball growth against the two predecessors gives $f\ge 2q+1$. Thus $f=h$. Here is a direct identification of this circulant. Write its steps as $1,a$ with $2\le a<h$. For $a\ge q+2$ one $a$ and $h-a$ ones give a forbidden return. If $3\le a\le q$, write $h=la+d$ with $0\le d<a$. Then $l(a-2)\ge d+1$, since $l\ge2$ suffices at $a\ge4$ and $a=3$ has either $l\ge3$ or $h=7,d=1$. Thus $2(l+d)\le h-1$, another forbidden return. The remaining steps $2$ and $q+1$ are equivalent by doubling labels in the latter case. The graph is $C_h^{1,2}$. All exterior rows are $T$ and $b(T)=k$ by the exact growth through $B_{q-1}(T)$.

Otherwise every $z_i$ lies off $C$. They are distinct. Each sends to at least one of $x_{i+1},x_{i+2}$, so a repetition would occur at consecutive indices by the displayed containment. But $z_i=z_{i+1}$ is impossible since $x_{i+1}$ is a sink in $O_F(x_i)$. Therefore $f=2c\ge h+1$.

For $v\in F$ put $T_v=O(v)\setminus F$, of size $k$ on $C$ and at least $k-1$ elsewhere. In this case $k\ge2$, since $2f\le n-k=(q-1)k+h$ and $f\ge h+1$. The ball $B_{q-2}(T_v)$ misses both $F$ and $I(v)$, the former since each vertex of $F$ sends to $C$, the latter by girth. Consequently
$$
 d^-_F(v)\ge D+f+|T_v|+(q-2)k-n
 \ge \begin{cases}2+f-h&v\in C,\\ 1+f-h&v\notin C.\end{cases}
$$
Summing and using the upper bounds two and three for internal outdegrees gives $c(3+2(f-h))\le5c$. Thus $f=h+1$, all inequalities are equalities, and each $z_i$ has internal outdegree three. The exact growth gives $b(T_v)=k$ for every $v$, including $b(T)=k$ from the orbit. In either case $b(\Gamma F)=k$ as well since $T$ has no arc to $F$.

### Propagation around the graph

Consider the family of atoms contained in some outgoing row. It is nonempty since $T$ is a fragment contained in the outgoing row of an orbit vertex. Every such atom satisfies the full local analysis and has size at most $D$, so distinct ones are disjoint by uncrossing since $2D\le n-k$. For any such $A$, any member meeting $T_A=\partial A$ is contained in $T_A$ by the same argument. In the exceptional size $h+1$ let $t_x$ denote the unique missed exterior target at each off-orbit vertex $x$. Further each atom $B\subseteq T_A$ also lies inside every fragment $T_A\setminus\{t_x\}$ just exhibited, by uncrossing since $|B|>1$. Thus all adjacencies between these atoms are complete joins.

For $J=T_A$ the propagation lemma at $a=k$ gives an atom $B\subseteq T_A$ with $T_B=\partial T_A$. Indeed every minimal fragment in $T_A$ is in the family by definition. Also $\Gamma^2 B$, $\Gamma T_B$, and $\Gamma T_A$ all miss the full-row orbit vertices of $A$, by girth. This guarantees the required union bounds.

Follow the resulting function to a periodic orbit $A_i$ and put $U_i=T_{A_i}$. Since $\partial U_i=U_{i+1}$ and $\Gamma^{q-1}U_i$ misses the full-row orbit vertices of $A_i$, the $q$ sets $U_i,\dots,U_{i+q-1}$ are disjoint by the growth bound. If any met $A_i$ it would contain $A_i$ by uncrossing, impossible. Thus $|A_i|\le n-qk=2q+1$, giving equality. We have
$$
 V=A_i\sqcup U_i\sqcup\cdots\sqcup U_{i+q-1},\qquad
 \mathbf1_{U_{i+q}}-\mathbf1_{U_i}=\mathbf1_{A_i}-\mathbf1_{A_{i+1}} .
$$
Let $p$ be the orbit period. Summing the difference over indices divisible by $\gcd(p,q)$ shows this gcd is one, since otherwise the right side is one on $A_0$. A vertex outside the orbit blocks would have constant membership in the $U_i$ by the $q$-shift, impossible by the partition. Thus the orbit covers the graph. Each $U_i$ is a union of blocks, so $k=th$ and $p=qt+1$. The set $U_i$ contains $A_{i+1+jq}$ for $0\le j<t$ by starting with $A_{i+jq+1}\subseteq U_{i+jq}$ and tracing back in steps of $q$ in the difference identity. No block in question coincides with a removed block since $1+jq<p$. This exhausts $U_i$. Relabeling block $i$ by $ti\bmod p$ changes these offsets into $t-j$, as required. Reversing both cyclic labels handles a reversed initial orientation.

Conversely, the displayed product has order $qD+1$, both degrees $th+2$ and no short return by projection onto the outer power or by the inner step sums. Removing fewer than $th$ vertices empties fewer than $t$ blocks, so the surviving blocks are traversable in cyclic order by complete joins. Deleting all $th$ exterior targets of one block separates it. Inside a block the two internal targets distinguish rows, and between blocks the two internal targets cannot match a full or empty block. The same argument works in reverse. The inclusion-minimal fragments of this product are exactly the individual blocks. Indeed a separating deletion of size $th$ must empty $t$ blocks completely, and they must be consecutive, since otherwise a cyclic traversal remains. After deleting such a run the last surviving block before it is the unique terminal strong component, forcing every fragment with this boundary to contain that block. Each single block itself is a fragment.

For $D=2$ a doubly regular tight graph cannot have connectivity zero. Strong components are isolated by cut balance, and each has at least $2q+1$ vertices. For the latter assertion a smaller component could have no connectivity-one cut, since both sides would contain a cycle. Connectivity two then gives the bound by ball growth. The same argument explains why a doubly two-regular substitute of order $q+2$ cannot work. At the required order $2q+1$, [Wave 2 #2, §5.2](../astra_w2_2_even_return_stationary_allq_ch/report.md) at connectivity two gives the power above even without an assumed orbit.

## 2. Nonregular graphs one below full connectivity

Now $k=\kappa=D-1>0$. Let $X$ be a set of $b\ge2$ vertices for which **either** all open incoming neighborhoods coincide **or** all open outgoing neighborhoods coincide. Put $S=I(X)$, $T=O(X)$, $s=|S|$, $U=V\setminus(X\cup S\cup T)$. The sets $X,S,T$ are disjoint. Any walk of length at most $q$ between distinct members of $X$ would close by changing its first or last edge. Thus the layers from $T$ through radius $q-2$ miss $S\cup X$. Each degree is at least $k$ by considering singletons and reversing, so
$$
 s+b+(|T|-D)\le D+q-1,\qquad b\le q .
$$
In particular the general bound gives $s\le D+q-3$ for a pair. The stronger $s\le D$ in the question does not follow from that inequality alone for $q>3$.

**Proposition.** At $q=3$ any such set $X$ has exactly two members, with **both** neighborhoods identical and $s=D-1$. Moreover some $w\in U$ has indegree $D-1$ and satisfies
$$
          |O(w)\cap T|=1+|I(w)\cap S|\ge4 .
$$
The first intersection is a forward fragment, and the second is a reverse fragment. Thus a bound of three on the number of successors in $T$ of each low vertex of $U$ suffices for exclusion. The residual case with such a contact is open here.

We use $\delta_v=d^-(v)-D$, so a low vertex has $\delta_v=-1$. Every forward fragment has at least four vertices, since it induces minimum outdegree at least one. We first treat the equality $s+b+|T|=2D+2$ and then the one remaining case.

### Three-block restrictions at three

Suppose $s+b+|T|=2D+2$, so $|U|=D-1$. Write $\alpha=|T|-D$. The possible triples $(b,s,\alpha)$ are
$$
                 (3,D-1,0),\qquad (2,D-1,1),\qquad (2,D,0).
$$
There are **no** arcs from $U$ to $T$ or from $S$ to $U$. Indeed for $w\in U$ put $j=|O(w)\cap T|$, $l=|I(w)\cap S|$. If $j>0$, the closed expansion of the first intersection misses $X\cup S$ and $\{w\}\cup I(w)$, giving
$$
 j+k\le n-(s+b)-(1+d^-(w))+l\le k+\alpha+l .
$$
If $l>0$, the reverse closed expansion of the second intersection misses $X\cup T$ and $\{w\}\cup O(w)$, so
$$
 l+k\le n-(D+\alpha+b)-(D+1)+j=D-\alpha-b+j.
$$
These force $j=l=0$ except possibly $j=1,l=0,\alpha=1$. In that case equality would give a singleton forward fragment, impossible.

Thus $T,U,S\cup X$ are three cyclically ordered blocks, and every external arc goes to the next block. For a vertex $v$ in block $A$ write $r_v,p_v,N_v$ for its numbers of internal successors, predecessors and distinct nonneighbors, $\delta_v=d^-(v)-D$. When $H=O(v)\cap B$ in the next block is nonempty, $\Gamma H$ is in $B\cup C$ and avoids $I(v)\cap C$ in the preceding block. Hence
$$
 k+D-r_v\le |B|+|C|-(D+\delta_v-p_v),
 \qquad N_v+\delta_v\le1.
$$
In equality $H$ is a forward fragment and $\Gamma H=(B\cup C)\setminus I(v)$, where only predecessors in $C$ are removed. In particular $|H|\ge4$. With no external target one has $r_v=D$ and the block has size at most $D+2$, so $N_v\le1$. Thus the complement of each underlying block has maximum degree at most two. The nonneighbor bounds persist within $S$ by restriction. In later uses of internal outdegree on $S$ we count only targets in $S$ itself.

### Descent for the first two triples and part of the third

For the first two triples set $M=X$ and $C_0=S$. In the third triple suppose for now some $z\in S$ has no predecessor in $U$. All of $S\setminus\{z\}$ must point to $z$ by the degree floor, since $T$ and $X$ cannot send to $S$. Set $M=X\cup\{z\}$ and $C_0=S\setminus\{z\}$ in this case. Thus in all three cases $|M|=3-\alpha$, $|C_0|=D-1$, there are no arcs from $M$ into $C_0$ or $U$, and none from $U$ into $M$. We only need upper bounds on the arcs from $C_0$ to $M$ and from $M$ to $T$.

Work with remainders $A\subseteq T,B\subseteq U,C\subseteq C_0$ of respective orders $d+\alpha,d-1,d-1$, initially the whole sets with $d=D$.

At every stage the deleted part of each of the three original sets has size $D-d$. Each vertex in the next remaining set receives from every deleted vertex of the preceding set, and no remaining vertex points to any deleted vertex in the next set. Here the cyclic order is $T,U,C_0$. We keep $M$ separate throughout. Furthermore no deleted vertex sends to a remaining vertex of its own original set, as each set removed below is internally closed at removal.

Within its own remainder write $r_v,p_v,N_v$ for the internal outdegree, indegree and number of distinct nonneighbors. In particular $N_v\le2$ always. Write $\eta_v$ for the number of incoming arcs from the preceding remainder, and $h_v$ for the number of targets in the next remainder. Counting the removed arcs and allowing for the $3-\alpha$ vertices of $M$ gives
$$
\begin{array}{c|cc}
 &\eta_v & h_v\\\hline
 A&\ge r_v+N_v-2+\delta_v &\ge d-r_v\\
 B&r_v+N_v+2+\delta_v &\ge d-r_v\\
 C&r_v+N_v+2+\delta_v &\ge d-3+\alpha-r_v.
\end{array}
$$
The inequalities allow missing arcs incident with $M$ and any missing arcs to the removed part of the vertex's own original set. For any cross arc $v\to w$ the $\eta_v$ incoming vertices and the $h_w$ targets are disjoint by triangle exclusion. In particular on arcs $a\to b,b\to c,c\to a$ respectively,
$$
 \eta_a\le r_b-1,\qquad \eta_b\le r_c+3,\qquad \eta_c\le r_a-1.       \tag{*}
$$
Also a nonempty remainder can miss at most four vertices of the next remainder in its combined external row. For $C$ the boundary is at most $D-d+(3-\alpha)+(d+\alpha)-m$ if $m$ vertices of $A$ are missed, forcing $m\le4$. For $A,B$ this bound holds with $D-d+(d-1)-m$ instead, giving **zero** missed vertices before any further deletion in this round. Later in the round we apply the same count after deleting four vertices of the sender, adding four to the boundary budget.

Here are elementary internal observations. The four-vertex deletions below are made only when $d\ge6$, so the next value of $d$ is positive. The minima of $r$ in $A$ and $B$ are at least one by the target capacities. Thus $d=1$ is impossible and a nonempty $B$ requires $d-1\ge4$. In any block of positive internal minimum, $r_v+N_v\ge2$ with equality only for $r_v=N_v=1$. Indeed for $1\le r_v\le3$, the internal successor set has a sink and all of that sink's internal successors are among the $N_v$ nonneighbors. Also the minimum internal outdegree is at most two. To see this, for a minimizer of degree $m$ the internal row has minimum induced outdegree at least $m-2$. The orientation bound gives $m-2\le(m-1)/2$, hence $m\le3$, and the sink argument improves this to two.

The block $C$ has no internal sink. If $c$ were one, $h_c\ge d-3>0$ and $1\le\eta_c\le3$ by the table and $N_c+\delta_c\le1$. Each $b\to c$ from $B$ has $\eta_b\le3$ by (*), so $r_b=N_b=1$. Its unique internal successor also has degree one and hence sends to all of $C$ by the capacity bound. Thus these predecessors of $c$ are internally closed with positive internal minimum, requiring at least four vertices. This is impossible. In particular $\eta_c\ge3$ for every $c\in C$.

**First cycle.** Put $K=\{a\in A:\eta_a=0\}$. Every $a$ with $r_a\le3$ belongs to $K$ by (*). Conversely $a\in K$ implies $r_a+N_a\le3$, and every internal successor has internal outdegree at most $r_a-1+N_a\le2$ by triangle exclusion. Thus $K$ is nonempty and internally closed. It has at least four vertices and at most four by the boundary count from $C$. Therefore $K$ is a chordless directed four-cycle and all its members have internal degree one. They send to all of $B$ by the capacity bound. Put $A'=A\setminus K$, which is nonempty as $d\ge5$.

**Second cycle.** Every $a\in A'$ has $\eta_a\ge2$. Otherwise $\eta_a=1$ implies $r_a+N_a\le4$. Since $r_a\ge4$, it has $r_a=4$. Its unique predecessor $c\in C$ then has $\eta_c\le3$, forcing $r_c=N_c=1$. Its unique internal successor has internal degree one too. Both send to all $d+\alpha-4$ members of $A'$ since they miss $K$, contradicting $\eta_a=1$.

Put $J=\{b\in B:\eta_b=4\}$, the vertices with no predecessor in $A'$. All vertices with $r_b\le2$ belong to $J$ by (*), and conversely $b\in J$ implies $r_b+N_b\le3$. The same internal successor argument gives a nonempty closed set. Since $\partial A'$ has size at most $D-d+4+(d-1)-|J|$, we have $|J|\le4$. Thus $J$ too is an induced directed four-cycle sending to all of $C$.

**Third cycle.** We now have $\eta_c\ge4$ for every $c\in C$. By (*) every $a\in A'$ has $r_a\ge5$, hence has a successor in $A'$. This already excludes $d=5$, as $|A'|\le2$ then. Put $B'=B\setminus J$, now nonempty. Every $b\in B'$ has $\eta_b\ge6$. Otherwise it has exactly one predecessor $a$ in $A'$ in addition to $K$. The bound $\eta_b=5$ gives $r_b+N_b\le4$, so $\eta_a\le3$ by (*). Because $K$ has no arcs to $A'$, the internal outdegree $r'_a$ and nonneighbor count $N'_a$ in $A'$ satisfy $\eta_a\ge2+\delta_a+r'_a+N'_a$. Hence $r'_a=N'_a=1$. Its unique successor in $A'$ also has degree one there. These two vertices have $r\le5$ within $A$, and both send to all $d-5$ vertices of $B'$ by the capacity bound and absence of targets in $J$. This contradicts uniqueness.

Finally $L=\{c\in C:\eta_c=4\}$ comprises precisely the vertices missed by $B'$. It contains every vertex with $r_c\le2$ by (*), and every member satisfies $r_c+N_c\le3$. The same closure and boundary argument, now using $B'$, gives an induced directed four-cycle. Each of its members sends to all $d+\alpha-4$ vertices of $A'$.

Removing $K,J,L$ therefore restores both cross-incidence invariants with $d$ reduced by four. Iteration is impossible. This excludes the first two triples and the indicated subcase of the third.

### Two equal outgoing rows with $D$ predecessors in union

It remains in the third triple to treat the case when every vertex of $S$ has a predecessor in $U$. We prove $\min_{t\in T}r_t=1$.

The minimum $a$ is positive as $|U|=D-1$. For a minimizing $v$, every successor within $T$ must send at least $a-N_v$ arcs into $O_T(v)$ by triangle exclusion. Thus $a-2\le (a-1)/2$ by orientation, so $a\le3$. As $O_T(v)$ then has a sink, all that sink's internal successors belong to the at most two nonneighbors of $v$, giving $a\le2$.

Suppose $a=2$. Every minimizer $v$ has $N_v=2$ and is low. Its two internal successors cannot be independent. Otherwise both would send to precisely the two nonneighbors of $v$ inside $T$. A sink in this common pair of targets would have to send to both nonneighbors of the first successor, including the second, a digon. Thus $O_T(v)=\{y,z\}$ with $y\to z$. The vertex $z$ is another minimizer with internal successors exactly the two nonneighbors of $v$. The other vertex $y$ can only send inside $T$ to $z$ and these same two targets. If it sends to all three, its internal row is acyclic, so the same sink argument gives $N_y=2$. In particular the set of all minimizers together with these extra degree-three vertices is closed under internal successors.

For any of these vertices $t$ of internal degree $r=2,3$ the set $H_t=O(t)\cap U$ is a forward fragment with expansion $U\cup(S\setminus I(t))$ by $N_t+\delta_t=1$. There are exactly $r$ predecessors in $S$. Each such predecessor $v$ must have $p_v\ge D-r$ since its at least $k-p_v$ predecessors in $U$ are disjoint from the $D-r$ successors of $t$ there. There are at most two vertices of $S$ with $p_v\ge D-2$. Indeed three such vertices would each need a predecessor among the three, forcing a triangle. These two vertices therefore form the same set $P$ for all minimizers. None sends to $S\setminus P$. For a pair, either its members are nonadjacent and have all other predecessors, or one points to the other, in which case every outsider points to the first and triangle exclusion gives the claim. No two outsiders can have $p_v\ge D-3$, since each would have to receive from every other outsider. Consequently for every extra degree-three vertex its predecessors in $S$ include $P$.

All these expanded fragments are therefore contained in that of a fixed minimizer $v$. Their union with $H_v$ has boundary at least $k$, so all the fragments themselves are contained in $H_v$. The internally closed set above has boundary at most $|H_v|=D-2$, a contradiction.

For every minimizer $t$ the entire $U$ is in its row. It cannot have a predecessor in $S$, since that predecessor receives from $U$. Its indegree therefore gives $N_t+\delta_t=0$ by counting $X$ and $T$. The unique successor in $T$ must send internally only to nonneighbors of $t$, hence $N_t=1$ and that successor is another minimizer. There are at least four minimizers by girth. All are missed by $S$, so $b(S)\le 2+D-4<k$, impossible.

### When the two twins have $D-1$ predecessors

The only remaining case is $s=k,b=2,|T|=|U|=D$. Every member of $X$ receives from all of $S$ and sends to all of $T$ by the degree floors. In particular the pair is now two-sided. For $w\in U$ the first bound changes to $j\le l-\delta_w$, the second to $l\le j-1$ when the respective intersections are nonempty. Thus any incidence $j+l>0$ forces $\delta_w=-1$, $j=l+1$, and $O(w)\cap T$ is a forward fragment by equality, of size at least four. Consequently $l>0$ too and $I(w)\cap S$ is a reverse fragment. In particular the three-block conclusion holds also if no low member of $U$ has at least four successors in $T$. If $T$ has a sink in this slack case, that sink sends to all of $U$. A vertex of $S$ pointing to it would therefore have no predecessors in $U$, impossible since $|S|=k$ and all its predecessors lie in $S\cup U$. Hence the sink has no predecessor in $S$.

### Slack with no exceptional contact

Assume $b=2,s=D-1,|U|=D$ and no arc from $U$ to $T$ or from $S$ to $U$. For $v$ use $r_v,p_v,N_v$ within its own block $T,U,S$, and let $\eta_v$ count its predecessors from the previous block in the cyclic order $T,U,S$. The external target counts within the next block are $D-r_t,D-r_u,D-2-r_s$ respectively. We have
$$
 \eta_t=r_t+N_t-1+\delta_t,\qquad
 \eta_u=r_u+N_u+1+\delta_u,\qquad
 \eta_s=r_s+N_s+2+\delta_s.
$$
Thus on cross arcs $t\to u,u\to s,s\to t$ respectively we have
$$
 \eta_t\le r_u-1,\qquad \eta_u\le r_s+2,\qquad \eta_s\le r_t.
$$
The three-block complement proof gives $N+\delta\le1$ whenever the external target row is nonempty and $N\le2$ throughout. In particular if $r_s=D-2$ there is no internal nonneighbor in $S$.

The block $U$ has positive internal minimum since $|S|=D-1$, whence $D\ge4$. If $s$ were a sink in $S$, $1\le\eta_s\le3$. Every $u$ pointing to $s$ has $\eta_u\le2$, so $r_u=N_u=1$ by the sink observation in the descent proof. Its unique internal successor also has degree one and sends to all $S$. This gives at least four such predecessors, impossible. Thus $S$ has positive minimum and every $\eta_s\ge3$.

Consequently $K=\{t:\eta_t=0\}$ contains all $t$ with $r_t\le2$ and its members satisfy $r_t+N_t\le2$, so it is nonempty and internally closed. From $b(S)\le2+D-|K|$ we have $m=|K|\le3$.

**The internal minimum in $U$ is one.** Suppose it is two. Then $\eta_u\ge4$ for all $u$. Indeed for $r_u=2,3$ the internal row is acyclic and its sink needs at least two nonneighbors of $u$, and for $r_u\ge4$ this is immediate. Moreover equality requires $r_u=2,N_u=2$ since $r_u=4,N_u=0$ would give internal minimum two on four vertices. Hence $S$ has minimum two too.

Every minimizer $s$ in $S$ has $N_s=2,\delta_s=-1$ and $\eta_s=5$. Its two successors cannot be independent, since then both point to exactly the two nonneighbors of $s$. A sink in that pair would have to send to both nonneighbors of the first successor, including the second. Thus the two successors are $y\to z$, with $z$ another minimizer sending to both nonneighbors of $s$. Applying the same argument at $z$ gives a third minimizer, distinct from $s,z$. The first successor $y$ can send only to $z$ and the two nonneighbors of $s$. When $r_y=3$, its row is acyclic and $N_y=2,\delta_y=-1,\eta_y=6$. All minima together with these degree-three first successors form a set closed inside $S$ since the two nonneighbors of $s$ form the row of the minimizer $z$.

Each of the five $U$ predecessors of a minimum $s$ has $\eta_u=4$ and degree two inside $U$. Its four predecessors in $T$ are precisely $T\setminus O(s)$, by triangle exclusion. It points to all but one member of $S$. Therefore the sets $T\setminus O(s)$ coincide for all minimizers since each such predecessor forces equality at all but at most one of at least three minimizers. The resulting subsets of minima intersect, and each minimum has a predecessor. Denote the common four-set by $P$.

For any extra first successor $y$ as above at least one of its six $U$ predecessors also points to a fixed minimum $s$. Indeed all members of the two predecessor sets have $\eta_u\le5$ and hence $p_u\ge D-6$. If the sets were disjoint the eleven vertices would each have at least five predecessors among the eleven, forcing a regular tournament, impossible by triangle exclusion. The common predecessor forces $O(y)\cap P=\varnothing$. The internally closed set in $S$ therefore has boundary at most $2+D-4=D-2$, impossible.

**The first three terminal sets.** Now every $u$ of degree one inside $U$ sends to all $S$ and hence has predecessors in $T$ only from $K$. As $\eta_u\ge2$, we have $m\ge2$. If $m=2$, each such $u$ has $N_u=1$ and its unique successor also has degree one, giving at least four vertices missed by $T\setminus K$. But their number is at most $m+1$ by the boundary of $T\setminus K$. Thus $m=3$.

Every $t$ of $A=T\setminus K$ has $\eta_t\ge2$. Otherwise $r_t+N_t\le3$, so $r_t=3$. Its unique predecessor $s$ in $S$ has $\eta_s\le3$, forcing $r_s=N_s=1$. Its unique successor in $S$ also has degree one. Both send to all $A$, impossible. Therefore the set $J$ of vertices of $U$ missed by $A$ includes all with $r_u\le2$. Each member of $J$ has $\eta_u\le3$, so $r_u+N_u\le3$. As in the descent proof this gives internal closure and $4\le |J|\le m+1=4$. Thus $J$ is an induced directed four-cycle pointing to all of $S$.

Now $\eta_s\ge4$ for every $s$. Every $t$ in $A$ has $r_t\ge4$, hence at least one successor inside $A$, so $D\ge7$. Write $B=U\setminus J$. No $u\in B$ can point to $s$ of internal degree at most two. Otherwise $\eta_u\le4$, but $p_u\le D-5$ as $J$ has no arcs into $B$, giving equality and $r_u\le4$. The four predecessors in $T$ must be precisely $T\setminus O(s)$, which contains $K$. Thus $u$ has just one predecessor $t$ in $A$. We have $\eta_t\le r_u-1\le3$, while $\eta_t=2+\delta_t+r'_t+N'_t$ where primes refer to $A$, since $K$ cannot reach $A$ in one step. Hence $r'_t=N'_t=1$ and its unique internal successor in $A$ also has degree one there. Both have $r\le4$ in $T$ and must send to all of $B$ as they miss $J$. This contradicts uniqueness.

The vertices $L$ of $S$ missed by $B$ therefore include all with $r_s\le2$. Each has $\eta_s=4$, so $r_s+N_s\le3$. Their internal closure and $b(B)\le4+(D-1)-|L|$ show $|L|=4$. They form an induced four-cycle pointing to all of $A$.

**Descent.** Delete $K,J,L$. The remainder sizes are $d,d-1,d-2$ with $d=D-3$. The preceding deleted parts have sizes $D-d,D-d+1,D-d+1$. No remaining vertex sends to any removed vertex in the next block. Every remaining vertex receives from all removed vertices in the preceding block except possibly for missing arcs from $K$ to $B$. The descent table at $\alpha=0$ is unchanged except that $\eta_b\ge r_b+N_b+2+\delta_b$ (an inequality in the favorable direction because of these missing arcs) and $h_b\ge d-1-r_b$ in the middle block. Since the third block is one smaller too, the inequalities (*) remain identical, as do the minimum and full-row arguments. All uses of the middle indegree formula only require this lower bound. In particular the sets $J$ in later rounds are defined by four actual predecessors from the current first block, guaranteed by the new first cycle, irrespective of the original $K$. The first boundary count uses $D-d+1$ removed vertices in $S$ and two twins, still giving $D-d+3$ possible additional targets. The middle block has $D-d+1$ removed vertices and a next remainder of size $d-2$, still totaling $D-1$. Thus exactly the same three-cycle descent applies. In the small-size case $d\le5$ the positive minimum and first two cycles give the same contradiction as there. This rules out the slack case without exceptional contacts.

### Remaining exceptional contacts

If there is an exceptional $w\in U$ with $H_w=O(w)\cap T$ and $L_w=I(w)\cap S$, the preceding counts give $j=|H_w|=|L_w|+1\ge4$ and $d^-(w)=k$. Moreover
$$
 \Gamma H_w=(T\cup U)\setminus(\{w\}\cup I(w)),\qquad
 \Gamma^- L_w=(S\cup U)\setminus(\{w\}\cup O(w)).
$$
In particular all $u\in U$ nonadjacent to $w$ receive from $H_w$ and send to $L_w$. A sink $t$ inside $T$ would send to all of $U$ and receive no arcs from $U$. Nor can it receive from $S$, since such a predecessor would have no predecessors in $U$ and at most $D-2$ in $S$. Thus $t$ would have at most two internal nonneighbors. But $t\to w\to H_w$ forbids all of $H_w$ from sending to $t$, a contradiction. So $T$ is sinkless in every remaining case.

For an additional restriction put $c_t=|I(t)\cap U|$ and retain internal notation for $T$. Reverse expansion of $I(t)\cap S$ gives $|I(t)\cap S|\le r_t$ (also true when empty), whence $N_t+\delta_t\le1+c_t$ and $c_t\le r_t$ since $t$ sends to $D-r_t$ members of $U$. Each arc $t\to w$ with $w$ exceptional forces $H_w\subseteq O_T(t)\cup N_T(t)$, where $N_T(t)$ means the set of nonneighbors. Thus $|H_w|\le 2r_t+2$. Suppose a vertex $t$ with just one internal successor sends to an exceptional $w$. Then $|H_w|=4$, $N_t=3$, and $c_t=1$. The four vertices of $H_w$ form a directed four-cycle and have the same $k$ exterior successors since this is a fragment. By equality the unique internal successor $y$ of $t$ lies in $H_w$. No member of this cycle can reach $t$ within two steps. A direct exit to $t$ would be common and give a digon at $y$. A return via an exterior successor gives a triangle through $y$, and a return via another cycle member requires a direct exit to $t$.

We may therefore add all three missing arcs from $t$ to $H_w$ simultaneously, preserving triangle exclusion and connectivity at least $k$. This contradicts $n\ge1+d^+(t)+k+d^-(t)$ in the enlarged graph, obtained by counting the two-ball against $I(t)$. Hence any $t$ with $r_t=1$ sends to no exceptional vertex. In this case there is exactly one exception $w$, since $t$ sends to $D-1$ members of $U$. If $w\to t$, then $\Gamma H_w$ already contains $H_w\cup(U\setminus\{w\})$ and equals it by size. Thus $H_w$ is closed inside $T$, $I_U(w)=\varnothing$, and all of $T\setminus H_w$ point to $w$. If $t,w$ are nonadjacent the expansion formula only guarantees an arc from $H_w$ to $t$.

In the subcase $w\to t$ we can further conclude
$$
                         1\le |O(w)\cap S|\le2 .
$$
Indeed $T\setminus H_w$ is nonempty, since otherwise $w$ is a third twin by $|L_w|=D-1$. Its reverse boundary lies in $X\cup(S\setminus O(w))$ by internal closure of $H_w$, uniqueness of the exception and the triangular obstruction through $w$. This gives the upper bound. If $O(w)\cap S$ were empty, the three blocks $T\cup\{w\},U\setminus\{w\},S\cup X$ would have all cross arcs in cyclic order, since $I_U(w)=\varnothing$. The descent for $\alpha=1$ applies verbatim. It used only these block sizes, the cyclic orientation of cross arcs and the fact that $X$ does not send to $S$. This gives the lower bound. The general exceptional case remains open.

## 3. Bounds independent of connectivity

### 3.1 A bound from consecutive distance layers

Let $X$ be a two-sided twin class of size $b$, with common open incoming and outgoing sets $S,T$ of sizes $s,D$. Put
$$
 e=D-\delta^-,\qquad E=\sum_v(D-d^-(v))_+=\sum_v(d^-(v)-D)_+,\qquad
 F=(b\max(D,s)-E)_+ .
$$
The following bounds do not require strong connectivity, though $b\le D$ itself uses $s>0$.

**Theorem 2.** Put $r=q-2$, $\epsilon=r\bmod 2$. Then
$$
 b-1\ \le\ D-s+rD-(r-\epsilon)\sqrt F-\epsilon F/D.                \tag{1}
$$
In particular for doubly regular inputs,
$$
 \frac bD\le\left(\frac{\sqrt{(r-\epsilon)^2+4(1+\epsilon)(r+1/D)}-(r-\epsilon)}
 {2(1+\epsilon)}\right)^2.
$$

Use the distance layers $L_1,\ldots,L_{q-1}$ from $X$ and put all remaining vertices except $X$ in $L_q$. Their sizes are $w_i$. We have $L_1=T$ and $S\subseteq L_q$ by girth. A prefix $P=X\cup L_1\cup\cdots\cup L_i$, $1\le i<q$, has at least $bs$ entering arcs. Its leaving arcs number the entering count plus $\sum_{v\in P}(D-d^-(v))$. The latter sum is at least $-E$ and, separating $X$, at least $b(D-s)-E$. All leaving arcs run from $L_i$ to $L_{i+1}$. Thus
$$
                    w_iw_{i+1}\ge F,\qquad Dw_i\ge F .
$$
Pair off consecutive interior layers $L_2,\ldots,L_{q-1}$ and use the second bound on the leftover layer. This gives (1). In the regular case substitute $F=bD$ and solve the quadratic in $\sqrt{b/D}$.

If $L$ is a lower bound for order divided by positive minimum outdegree on $q$-free graphs, then $w_2\ge D-D/L$ by taking a vertex of least internal outdegree in $T$. Similarly $w_{q-1}+w_q\ge s+D-e-s/L$ for $s>0$, by taking a vertex of least internal indegree in $S$. In particular at $q=4$,
$$
                b-1\le D-s+e+(D+s)/L.                             \tag{2}
$$
One may use $L=\lfloor q/2\rfloor+1$ from [Wave 4, (6)](../astra_w4_1_tight_twin_free_and_sharp_face_dnn/report.md), so (2) gives $2D/3$ in the regular case.

The leading regular bound from (1) also applies at fixed $q$ along any sequence with $E=o(n^2)$. Indeed $b|D-s|\le E$, so on any subsequence with $b/D$ bounded away from zero we have $s=D+o(D)$ and $F=bD+o(D^2)$. This conclusion needs no pointwise control on the indegrees.

**Asymptotic scope.** As $D\to\infty$ then $q\to\infty$, the coefficient of $D$ given by (1) in the regular case is $1-2/q+O(q^{-2})$. This follows by solving $(1+\epsilon)z^2+(r-\epsilon)z=r$ with $z=\sqrt{b/D}$. The first correction is sharp for the scalar layer constraints used here. Take $D=(q-1)^2$, $b=(q-2)^2$, endpoints $D,D$, all $q-2$ interior sizes $(q-2)(q-1)$, and increase one interior size by $q-1$ to make the total $qD+1$. The products are at least $bD$ and every width is at least $b$. Scaling the square parameters together and readjusting the surplus gives the same limiting ratios at fixed $q$. These tuples are **not graphs**. The sharp graph coefficient remains open here. Even one actual nontrivial twin class contradicts literal CH at that cutoff by the sharp-order argument of Wave 2 #5.

### 3.2 A different choice of vertex at three

Here $S$ can even be the **union** of incoming rows of a class with identical outgoing sets. In particular $T$ still cannot send to $S$. Set $z=s-D$ and $U=V\setminus(X\cup S\cup T)$. We replace the minimum-degree choice of [Wave 4, (2)](../astra_w4_1_tight_twin_free_and_sharp_face_dnn/report.md) by the repository's [Seymour theorem](../../../checkpoints/shen_extension/vendor/seymour/OAI/Combinatorics/SecondNeighborhood/Main.lean), used as an input with no new Lean verification. Let $c$ bound minimum outdegree divided by order from above on all nonempty triangle-free oriented graphs, and put $\lambda=1-c$. Then
$$
 b-1\le c(D-1)/2+(1+\lambda)e-\lambda z
       \le c(D-1)/2+(1+2\lambda)e.                                \tag{3}
$$

Choose $t\in T$ with at least as many strict second successors as immediate successors **within $T$**. Write $r$ for the latter count and $N$ for its number of nonneighbors in $T$ other than itself. Then $N\ge r$ and $2r\le D-1$. Its remaining $D-r$ targets lie in $U$, so $r\ge b+z-1$. At most $b$, $D-1-r-N$, and $|U|-(D-r)$ predecessors come from $X,T,U$ respectively. Thus $H=I(t)\cap S$ has size at least $N+z-e$. No predecessor of a vertex of $H$ is in $X,T$ or among those $D-r$ targets, by girth. Subtracting $|S|-|H|$ and the available part of $U$ from $D-e$ gives minimum internal indegree at least $|H|-1+b-r-e$ in $H$. The reverse order bound implies $\lambda|H|\le r+1-b+e$, also valid if $H$ is empty by $r\ge b+z-1$ and $z\ge-e$. Consequently
$$
 b-1\le r-\lambda N+(1+\lambda)e-\lambda z .
$$
Now $r-\lambda N\le cr\le c(D-1)/2$. Wave 4 §1 supplies the elementary choice $c=(3-\sqrt5)/2$, yielding coefficient $(3-\sqrt5)/4$. Using [Hladký, Kráľ and Norin, *Counting flags in triangle-free digraphs*](https://arxiv.org/abs/0908.2791), one may take $c=693/2000$ and obtain $693/4000$.

### 3.3 Stationary returns with the twin contribution retained

On a strong tight graph let $\mu$ be stationary for the uniform outgoing walk, $\sigma=\sum\mu_v^2$, and $\Phi(R)=\sum_{(x,y)\in R}\mu_x\mu_y$. Let $H$ consist of pairs with a positive even walk of length at most $q$ forward and an odd walk of length at most $q$ backward. For any disjoint classes $X$ of identical outgoing rows,
$$
 \Phi(H)\ \ge\ n\sigma-1+\frac{D-1}{3}\sigma
       +\frac23\sum_X\left(\mu(X)^2-\sum_{x\in X}\mu_x^2\right).    \tag{4}
$$
In particular $\Phi(H)\le n\sigma-1+(D-1)\sigma/3$ excludes even a single duplicate. The same test works for equal incoming rows.

Here is the additional accounting relative to [Wave 3 #1, §1.5, (8)](../astra_w3_1_odd_even_return_and_connectivity_ch/report.md). In its (4) one has $p=D\sigma$ and $1+\Phi(H)=n\sigma+E_{\rm ret}$. Write $Z$ for the ordered distinct pairs missed by both walk tests. The direct and indirect allocation there pays $(D-1)\sigma/3$ from $E_{\rm ret}$. The only use of $\Phi(Z)$ is to cover an unordered pair with neither even reach and at least one available $Z$ direction. Its cost is
$2\mu_x\mu_y |O(x)\cap O(y)|/(3D)$.
For a pair in one of our classes **both** directions belong to $Z$ since any short walk could be closed by changing its first or last edge. Its two terms supply $2\mu_x\mu_y$ and cost at most $2\mu_x\mu_y/3$. No other pair spends these terms. Retaining the difference proves (4), and positivity of the stationary law gives the exclusion. For two-sided twins $\mu$ is constant within the class by the stationary equation. Equivalently the walk can be run on the contraction with transition probability $b/D$ into a class of size $b$ from any predecessor, and its mass then split equally. Treating that graph as unweighted would lose this identity.

### 3.4 Two further exclusion tests

**A matrix obstruction at three.** On a doubly regular tight graph with $q=3$, let $A$ be its adjacency matrix. A repeated open incoming or outgoing neighborhood forces
$$
                         \det(I+2A+A^\top)=0 .                     \tag{5}
$$
In fact let $N$ denote the strict second-successor matrix. For every probability vector $w$ some row of $(A-N)w$ is nonpositive. For positive rational weights apply Seymour to the independent blowup with the given multiplicities, whose first and strict second sets are exactly the corresponding unions of fibers. Approximation suffices for the closed condition on the whole simplex. Thus there is a probability $p$ with $p^\top(A-N)\le0$ by finite minimax. Every row sum of $A-N$ is nonnegative since the strict second set lies among the $D$ nonneighbors. Consequently $p$ is supported on rows attaining all $D$ and the column inequalities are equalities. On those rows $A-N=I+2A+A^\top-J$, with $J$ the all-ones matrix. Hence $(I+2A+A^\top)^\top p=\mathbf1$. The uniform law is another solution. A duplicate pair forces a missing strict second at both endpoints, hence zero $p$ there and distinct solutions. This proves (5). Even nonsingularity modulo one prime suffices for exclusion.

In particular **normal adjacency** suffices at three. If $AA^\top=A^\top A$ then the diagonal gives degree balance and the spectral theorem gives eigenvalues $1+2z+\bar z$ for the matrix in (5), where $z$ ranges over the adjacency eigenvalues. A zero would require $z=-1/3$, impossible for an integer matrix. In fact whenever (5) fails, uniqueness forces $p$ uniform, so every nonneighbor is attained as a strict second successor at every vertex.

**An arc codegree test at three and four.** With arbitrary indegrees and $q\in\{3,4\}$, suppose
$$
             |O(x)\cap O(w)|\le\lfloor D/2\rfloor+1
                    \quad\text{for each arc }x\to w.              \tag{6}
$$
Then the graph is doubly regular and no two vertices with a common predecessor can have identical outgoing rows. In particular it is twin-free.

Use [Wave 3 #2, (1)–(4) and §8](../astra_w3_2_uniform_backward_packing_eq6_closure/report.md). Its nonnegative local allocations $B_x$ give $0\ge DU_q\ge\sum_v(d^-(v)-D)^2$ at tight order, hence regularity and $B_x=0$ for every $x$. We check strictness in a row $R=O(x)$ containing the pair. In the notation there,
$$
 B_x=J_R-\sum_{w\in R} f_w,\qquad f_w=a_w-n_w,
$$
where $J_R$ counts the unused strict-second directions among missing pairs inside $R$ (one per pair at four, two at three). Our pair cannot be reached in either direction even in the full graph, so contributes to $J_R$. In particular if all $f_w\le0$ we are done.

When there are no sinks, or at four with sinks, the bounds (18)–(19) there apply with $J_R$ retained on the right of (18), since the derivation merely drops this nonnegative term. Their remaining right side is nonnegative. At three with sinks, each positive $f_w\le2$ first uses the unused directions from sinks to $w$. When there is one sink and $f_w=2$, the reverse direction is also used if $w$ cannot reach the sink in two steps. These payments never use our pair since both are sinks or neither is. The set of remaining unpaid vertices, denoted by $R_*$ here, requires one unit per member. It supplies $|R_*|(|R_*|-1)$ more directions between distinct members by the argument of §8. Whenever nonempty it also supplies a spare unit $n_c-a_c\ge1$ at a cycle vertex pointing to the sink, as in the last paragraph there. For $|R_*|\ge2$ this gives strict excess by counting alone. For $|R_*|\le1$ both directions of our pair remain unused and the possible one-unit debt is covered. This proves strictness in every case.

## 4. A pure witness for all sharp circulant attachments

Let $C=C_m^{1,\ldots,k}$ be an induced core with $m=qk+1$, $k\ge1$. For each exterior vertex $x$ put $A_x=O(x)\cap C$ and $E_x=I(x)\cap C$. Assume $|A_x|\ge k+1$. Arcs between exterior vertices are unrestricted subject to $q$-freeness. With tail-row adjacency matrix $A$ put $M=I+qA$. The raw mask includes equality, forward distance at most $\lceil q/2\rceil$, backward distance at most $\lfloor q/2\rfloor$, a common successor or a common predecessor. Let $\Omega$ be its average with its transpose.

**Theorem 3.** For every such input there is a rational row-stochastic $Q\ge0$, supported on core columns, such that
$$
                  W=QM,\qquad W+W^\top\le2\Omega .               \tag{7}
$$
This gives level one of MASTER-DNN with $P=0$ and $R=\Omega-(W+W^\top)/2$. The proof uses the common-neighbor clauses. We make no assertion of a pure extension for the bare mask.

The probability uniform on the core and zero elsewhere has $Mw=1$ on $C$ and strictly larger scores elsewhere. This explains the sharp attachment condition. If $e\in E_x$, avoiding a return via $x$ gives $A_x\subseteq(e,e+2k]$ in cyclic positions, since otherwise at most $q-2$ core steps take an exit back to $e$. Two such windows with displacement $d\in[0,m-1]$ overlap in $(2k-d)_++(2k-m+d)_+$ positions. At least $k+1$ positions are required. Thus the shorter distance between any entrances is at most $k-1$. Lift about one entrance to $[-k+1,k-1]$ relative to it. The extremes have opposite gap larger than $k-1$, so we obtain integer lifts with $r_x-l_x\le k-1$, where $l_x,r_x$ are the least and greatest entrance. In particular $|E_x|\le k$. As in [Wave 4, §4.3](../astra_w4_1_tight_twin_free_and_sharp_face_dnn/report.md), the uniform core law is unique since its transpose loads are one on the core and strictly smaller elsewhere, and $M_{CC}$ is invertible modulo $q$.

A mass $\alpha$ at a core position $t$ contributes $\alpha$ at $t$ and $q\alpha$ on $(t,t+k]$ in the core part of its product row. It contributes $q\alpha$ at exterior $y$ exactly when $t\in E_y$. Thus adding exterior arcs does not change these products. Visibility established using only the core and its incidences is enough.

For $q=3,4$ we use [Wave 4, Theorem 4](../astra_w4_1_tight_twin_free_and_sharp_face_dnn/report.md) on its original domain. For clarity the core masses at $i-k,i,i+k$ in sixths are $(1,3,2)$ and $(1,2,3)$ respectively. With entrances and lifted exits of extremes $a,c$, use the same masses at $p,a,c$, where $p=l_x-1$ if $r_x-l_x<k-1$ and $p=l_x$ otherwise. At three without entrances in a $2k$ window $(l,l+2k]$, use $p=l$. At four without entrances, copy row $a$ for an exit interval $[a,a+k]$, and otherwise put halves on any two exits separated by more than $k$ in each direction. The cited theorem proves all required entries between these vertices. At three, adding the remaining empty-entrance vertices leaves those entries valid. We now supply their rows and check every new pair.

### Empty entrances at three

The remaining case at $q=3$ has $E_x=\varnothing$ and $A=A_x$ contained in no interval of $2k$ positions. As $m=3k+1$, consecutive elements of $A$ have forward gaps at most $k+1$. Every core position is therefore fully visible from $x$, either by the direct arc or by sharing the next member of $A$ as a successor. Both reverse contributions $W_{sx}$ and $W_{yx}$ vanish for core $s$ and exterior $y$, since all rows are supported on the core.

Call the $H=m-|A|\le 2k$ positions outside $A$ holes. In periodic integer lifts call an ordered pair $a\le b$ from $A$ **good** if $(b,a+2k]$ contains at most $k$ holes, with the interval empty when its upper endpoint is at most $b$. Suppose $E_y$ contains both positions and $b-a\le k-1$. Then $A_y\subseteq(b,a+2k]$ by intersecting the two exit windows, and $|A_y|\ge k+1$. Thus goodness forces a common successor of $x,y$. This includes the case $a=b$.

If $(a,a)$ is good, look for $c\in A\cap[a+k+1,a+2k]$. When it exists put masses $2/3,1/3$ at $a,c$. Their spike and plateau intervals are disjoint. If the search fails, $a+k$ and $c=a+2k+1$ are consecutive in $A$ by the gap bound. Then $(c,c)$ is good too, since the $k$ holes immediately before $c$ lie outside $(c,c+2k]$. Put half at each of $a,c$. The only overlap is a plateau and a spike of combined height two. In both constructions $E_y$ can take at most one atom. At mass $1/3$ the two-step path from $x$ to $y$ suffices, and every larger mass forces a common successor by goodness.

Assume henceforth that no self-pair is good. For $a\in A$ let $f(a)$ be the first lifted member $b>a$ for which $(a,b)$ is good. This map is nondecreasing and commutes with translation by $m$. The predecessor $t$ of $f(a)$ in $A$ gives a bad pair $(a,t)$ even if $t=a$. Hence $t-a\le k-1$, and the gap bound gives $f(a)-a\le2k$.

**Claim.** Some $a$ satisfies $f^3(a)\le a+m$.

Suppose instead that every third iterate is larger. Take a periodic orbit modulo $m$, with its lifted elements in increasing order $s_i$ and $s_{i+r}=s_i+m$. On this orbit $f$ is a permutation modulo $m$, so monotonicity implies $f(s_i)=s_{i+p}$ with a constant $1\le p<r$. In particular $3p>r$. Let $t_i$ be the predecessor of $s_{i+p}$ in the whole set $A$. The intervals
$$
 J_i=(t_i,s_i+2k]
$$
each contain more than $k$ holes. We have $s_{i+p-1}\le t_i\le s_i+k-1$. Applying this at index $i+r-p+1$ gives $s_{i+r-p+1}\ge s_i+m-(k-1)>s_i+2k$. Thus
$$
 J_i\subseteq(s_{i+p-1},s_{i+r-p+1}].
$$
Over one period each elementary orbit interval $(s_j,s_{j+1}]$ occurs $r-2p+2$ times in the right sides. Counting holes yields
$$
 rk<(r-2p+2)H\le 2k(r-2p+2),\qquad 4p-4<r<3p.
$$
Only $(p,r)=(1,2)$ and $(2,5)$ remain.

Write $g_i$ for the number of holes immediately preceding $s_i$, so $g_i\le k$. In the first case $J_i$ misses those $g_i$ holes, and it also misses the holes in $(s_i,t_i]$. These two omissions are disjoint. Over $i=0,1$ the latter omissions total $H-g_0-g_1$ because $t_i$ immediately precedes $s_{i+1}$ in $A$. Hence the two $J_i$ together count at most $H\le2k$ holes, a contradiction.

In the second case $J_i$ and $J_{i+2}$ must share a hole modulo $m$. Since $s_{i+2}+2k\le s_{i+1}+3k-1<t_i+m$, this implies $s_i+2k>t_{i+2}\ge s_{i+3}$. Consequently $J_i$ contains $[s_{i+2},s_{i+3}]$. The five intervals together count at least $|A|+5$ members of $A$, counting each orbit point twice. Yet
$$
 \sum_{i=0}^4 |J_i|
   =10k-2m+\sum_{i=0}^4(g_i+1)\le6k+3,
$$
since $t_i=s_{i+2}-1-g_{i+2}$ and $\sum g_i\le H$. At most $5k-3$ holes can be counted, again impossible. This proves the claim.

Take $b=f(a)$ and $c=f(b)$ for the $a$ given by the claim. The three successive pairs $(a,b),(b,c),(c,a+m)$ are good. If $c-a\le k$, replace $c$ by any member of $A$ in $[a+k+1,a+2k+1]$, available by the gap bound. This preserves goodness since $c$ increases and the final gap is at least $k$. Now each of the three cyclic gaps is at most $2k$. In particular no interval of $k+1$ positions contains all three.

Put mass $1/3$ at each of $a,b,c$. Each core coordinate takes at most two contributions, each at most one. A single hit of $E_y$ gives a two-step path. Two hits are consecutive among the three in the cyclic order, with separation at most $k-1$ along the entrance interval. Goodness forces a common successor, giving the full budget of two. This proves the pure extension in the remaining case at three.

### Core rows and nonempty entrances for $q\ge5$

Write $h=\lfloor q/2\rfloor$. Use only columns of the core. In core row $i$ put mass $T_j$ at $i+jk$, where
$$
 T_j=\frac{q+2j}{q(q-1)}\quad(-h\le j<h),\qquad
 T_h=\begin{cases}0&q\text{ even},\\1/q&q\text{ odd}.\end{cases}
$$
These nonnegative masses sum to one by summing the arithmetic progression. Write $K(d)=W_{i,i+d}$ on the core. Each mass contributes a spike $T_j$ at $jk$ and a plateau $qT_j$ on $(jk,(j+1)k]$.

**Core equality.** We have $K(0)=T_0+qT_{-1}=1$. For $jk<d<(j+1)k$, $0\le j<h$, the opposite hits sum to $q(T_j+T_{-j-1})=2$. At $d=jk$, $1\le j<h$, they sum to
$$
 q(T_{j-1}+T_{-j-1})+T_j+T_{-j}=2.
$$
At $d=hk$ the sum is $qT_{h-1}+T_h+T_{-h}=2$. For odd $q$ the remaining interval $(hk,(h+1)k]$ is invariant under negation modulo $m$ and has constant hit one. Thus $K(d)+K(-d)=2$ everywhere. Core pairs are fully visible since the two forward distances around the underlying cycle sum to $qk+1$ in positions. Either one direction costs at most $h$ steps or, at odd $q$, both cost $h+1$.

**Choosing a row.** For $E_x\ne\varnothing$ take lifts with extremes $l_x,r_x$ as above. Then $A_x\subseteq(r_x,l_x+2k]$. The $2k$ positions in $(l_x,l_x+2k]$ split into $k$ pairs at separation $k$, so at least one pair $z_x,z_x+k$ lies in $A_x$. Copy core row $z_x$ at $x$. Crucially,
$$
 r_x<z_x\le l_x+k,\qquad E_x\subseteq[z_x-k,z_x-1].
$$
For a core vertex $s$ put $z_s=s$. On the set consisting of the core and all vertices with nonempty entrances we have
$$
 W_{uv}\le K(z_v-z_u),\qquad W_{uv}+W_{vu}\le2 .
$$
Indeed on the core rows of $M$, column $v$ is bounded by column $z_v$ because every entrance to $v$ is a core predecessor of $z_v$. The second inequality follows by core equality and also handles the diagonal.

**Visibility.** Call a pair full when $2\Omega_{uv}=2$. A path of length at most $h$ in either direction suffices. For odd $q$, a single path of length $h+1$ guarantees a budget of at least one, and two such paths in opposite directions give a full pair. We check that each positive hit $W_{uv}$ on a pair that is not full has size at most one and, necessarily at odd $q$, comes with one of the following paths.

* A forward path from $u$ to $v$ of length $h+1$. When $v$ is exterior this type of hit requires $z_u+hk\in E_v$.
* A backward path from $v$ to $u$ of length $h+1$. Here $u$ is exterior and $z_v\in[z_u-hk,z_u]$ modulo $m$.

First take $v$ exterior. At most one positive atom $s=z_u+jk$ belongs to $E_v$, since the positive atom positions have cyclic gaps at least $k$ and $r_v-l_v\le k-1$. Its hit is $qT_j$. For $j\ge0$ a core $u$ can reach $s$ in $j$ steps. An exterior $u$ uses its exit $z_u$ at $j=0$ and $z_u+k$ at $j\ge1$, reaching $s$ in at most $\max(1,j)$ steps. Append $s\to v$. Only $j=h$ at odd $q$ can require $h+1$ steps, with hit one.

For $j=-d<0$ we have $s=z_u-dk$ and $s<z_v\le s+k$. If $u$ is core, $v$ reaches $u$ in at most two steps via $z_v$ when $d=1$, and at most $d$ steps via $z_v+k$ when $d\ge2$. Now suppose $u$ is exterior and $d\ge2$. Choose the larger of $z_v,z_v+k$ which is at most $l_u$. Such a choice exists because $z_v\le z_u-k\le l_u$. The chosen exit lies in $[l_u-(d-1)k,l_u]$. Indeed $z_v+k>s+k>l_u-(d-1)k$, and if it is too large then $z_v>l_u-k$. Thus $v$ reaches $u$ via that exit and $l_u$ in at most $d+1$ steps. Finally if $d=1$ and $u$ is exterior, $A_v\subseteq(z_u-k,z_u+k]$. An exit of $v$ at most $l_u$ gives a path via $l_u$ of length at most three. If there is no such exit, both exit sets lie in $(l_u,l_u+2k]$ and intersect. All the negative-index hits have $qT_{-d}<1$, including $qT_{-1}=3/4$ at five. The stated backward location bound follows from $s<z_v\le s+k$.

It remains to consider exterior $u$ and core $v$. In the lift about $z_u$, a hit from index $j$ has $v\in[z_u+jk,z_u+(j+1)k]$. For $j=0$ use the exit $z_u$ for a path of length at most two. For $j\ge1$ use $z_u+k$ for a path of length at most $j+1$. Only the final odd plateau can require $h+1$ steps, with hit one, since its starting spike at $z_u+hk$ is reached within $h$ steps. At $j=-1$ the pair has common successor $z_u$ or is adjacent. For $j=-d\le-2$ we have $v\le z_u-k\le l_u$ and $v$ reaches $u$ via $l_u$ in at most $d+1$ steps. A pair failing to be full here must be at odd $q$ with $d=h$ and $v<z_u-(h-1)k$, since the right endpoint is within $h$ steps of $u$. Only the leftmost spike or its plateau can contribute there, each of height at most one.

If both opposite hits are positive on a pair that is not full, two forward paths or two backward paths would already give full visibility. A backward hit $W_{uv}$ together with a forward hit $W_{vu}$ would require
$$
 z_v+hk\in E_u\subseteq[z_u-k,z_u-1],
 \qquad z_v+hk\in[z_u,z_u+hk],
$$
which is impossible modulo $m$. Thus at most one hit remains and its size fits the budget of one. This proves the pure inequality for all these pairs.

### Empty entrances for $q\ge5$

Let $E_x=\varnothing$, $A=A_x$, $h=\lfloor q/2\rfloor$, and put
$$
 J=\{p\in C:A\subseteq(p,p+2k]\},\qquad
 F=J\cup(A+[0,(h-2)k]),\qquad G=J\cup(A+[0,(h-1)k]).
$$
As before every reverse hit against $x$ vanishes. A mass placed at $t\in F$ gives only fully visible hits. Indeed, for a shifted exit every point of $[t,t+k]$ can be reached from $x$ in at most $h$ steps, as can $y$ if $t\in E_y$. For $t\in J$, every $s\in[t,t+k]$ shares an exit with $x$ since $(s,s+k]$ meets $A$ by pigeonhole in $(t,t+2k]$. If $t\in E_y$, both $A_y$ and $A$ have at least $k+1$ members in the same $2k$ positions, so again there is a common successor. For $t\in G$ the analogous path estimate is $h+1$, sufficient for half visibility when $q$ is odd.

Use the following preliminary densities on the core,
$$
 \rho=\begin{cases}
  2\mathbf1_F/m& q\text{ even},\\
  (\mathbf1_F+\mathbf1_G)/m& q\text{ odd}.
 \end{cases}
$$
Whenever their sum is at least one, divide by that sum to get $Q_x$. Before normalization each indicator divided by $m$ contributes at most $(1+qk)/m=1$ at any core coordinate, and at most $q|E_y|/m<1$ at $y$. Full and half visibility therefore give all required bounds.

**The density test for $h\ge3$.** For $u=(h-2)k$ or $(h-1)k$ we have
$$
 |J\cup(A+[0,u])|\ge 2k+1+u .
$$
Indeed, when $A$ lies in $2k$ positions, lift it with extremes $a,b$, $k\le b-a\le2k-1$. There are at most $k-1$ holes between the extremes, so $A+[0,u]$ covers $[a,b+u]$ and $J$ contains $[b-2k,a-1]$. Otherwise, each run of $g$ holes adds $\min(g,u)$ positions to $A$ under expansion. Two runs of at least $u$ add at least $2u$, enough since $u\ge k$. If exactly one run has at least $u$ holes, deleting the run leaves an interval of at least $2k+1$ positions, all covered, together with the first $u$ positions of the run. With no such run the expansion is full. Thus $|F|\ge hk+1$ and $|G|\ge(h+1)k+1$, as needed.

**The remaining case $q=5$.** Here $h=2$. We often use five atoms of weight $1/5$. It suffices that no $k+1$ consecutive core positions contain three atoms and that among the atoms outside $F$ no two lie in $k+1$ consecutive positions. Indeed any core coordinate then receives at most two hits, each of height at most one, and if two occur at least one gives full visibility. The same argument applies to the entrance interval of any $y$, which has at most $k$ positions. All atoms used below belong to $G$.

If $A$ fits in $2k$ positions with extremes $a,b$, write $d=b-a$. For $d=k$ the density test passes since $|F|\ge2k+1$ and $|G|\ge3k+1$. For $k<d\le2k-1$ use the five positions
$$
                   b-2k,\ a,\ a+k,\ b,\ b+k .
$$
The first belongs to $J$. Every cyclic triple of successive positions spans more than $k$, and the two shifted exits $a+k,b+k$ are more than $k$ apart in both directions.

Suppose $A$ fits in no such window. At $k=1$ we have $|A|\ge2$ and $|A+[0,1]|\ge4$, so the density test passes. It also passes whenever all successive gaps are at most $k+1$, since then $G=C$. Otherwise choose a **largest** gap, from $b$ to $a$, of length at least $k+2$. It has length at most $3k+1$ by the window assumption. Lift so that $2k\le d=b-a\le4k-1$. Since $k\ge2$, there is an exit strictly between $a,b$.

* If some exit $c$ lies strictly between $a+k$ and $b$, use $a,t,c,b,b+k$, with $t=a+k$ for $d>2k$ and $t=a+1$ for $d=2k$. The first three successive triples span $c-a>k$, $b-t>k$ and $b+k-c>k$. The two crossing the wrap gap span $m-d>k$ and $m-d-k+t-a>k$. The two shifted exits $t,b+k$ are separated by more than $k$ in both directions.
* Otherwise all interior exits lie in $(a,a+k]$. Then $d-k\le m-d$ by maximality of the chosen gap, so $d\le3k$. If an interior exit $c$ has $b-c>k$, use $a,c,c+k,b,b+k$. The first three triples span $c+k-a>k$, $b-c>k$ and $b-c>k$. The wrap gap alone is $m-d-k\ge k+1$. Again the two shifted exits $c+k,b+k$ are more than $k$ apart.
* The only remaining possibility is $d=2k$, $A=\{a,a+k,b\}$, forcing $k=2$. Translate to $A=\{0,2,4\}$ and use $0,1,3,4,6$ modulo $11$. No three lie in three consecutive positions. The shifted exits $1,3,6$ have pairwise circular distances at least two, so no entrance interval contains two of them. Their only overlap in core hits is at $3$, which is fully visible through the exit $2$. Thus this row also fits.

This proves the claimed extension for every empty entrance at $q\ge5$.

## 5. Exact verification and limits

The [standalone verifier](verify_astra_w5_1.py) uses integer sets and counts, rational arithmetic, and modular elimination. From the repository root run

```bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_w5_1_twin_classification_kappa_d2_and_subquad_deficit/verify_astra_w5_1.py
```

The recorded run exited 0 with no warnings, peak resident memory 16,776 KiB and no bytecode cache. The shell also limited virtual memory to 570,000 KiB. The script requires assertions and checks its own peak resident memory against 600,000,000 bytes on Linux. It uses no randomness, input files or numerical optimizer.

| Check | Finite coverage |
|---|---|
| Regular classification | 21 products with $3\le q\le9$, $1\le t\le3$. Both degrees, both injectivity assertions, freeness, the indicated separating deletion, one restoration and the full orbit partitions are checked. The connectivity lower bound for arbitrary deletions is proved in §1. |
| Arithmetic in §1 | 38,024 comparisons in (F) through cutoff 100 and all possible second steps modulo $2q+1$ for $3\le q\le100$. |
| Local ingredients in §2 | All 31,084 labelled triangle-free orientations of possibly incomplete graphs of orders four and five, including 660 with positive minimum outdegree and at most two nonneighbors per vertex. The script checks the sink consequences and strict second counts. A further 8,551 calculations check the three remainder sizes and cross-arc budgets through degree 80. |
| Bounds in §3 | Forward cuts on 84 cyclic examples **above tight order**, half irregular. The stationary bound is checked on these and 42 tight powers, with $1+qD$ replacing $n$ off the tight order. The matrix at $q=3$ is tested modulo 1,000,003 on three powers and three products. The scalar relaxation examples run through cutoff 200. |
| Matrix products in §4 | 361 individual attachments and 201,779 ordered pairs with relative rotation for $3\le q\le11$, $1\le k\le3$. This includes every normalized nonempty entrance pattern with every allowed exit superset, and the empty-entrance interval branch at three. Pair budgets use only core paths and common incidences, even when the two patterns together might fail freeness. |
| Entire graphs in §4 | 180 examples with multiple exterior vertices for $3\le q\le14$, $1\le k\le5$. Explicit arcs determine freeness, the raw mask and every entry of the symmetrized product. Examples include exterior cycles. |
| Empty entrances | 215,297 exit sets containing position zero with $k+1\le \lvert A\rvert\le k+3$. For $q=3,5,6,7,8,9$ the maximum $k$ is respectively $6,4,3,3,2,2$, restricting to dispersed sets at three. Checks include all core coordinates and possible simultaneous entrance hits using the corresponding window bounds. |

These checks are regressions for the proofs. They do not search all tight graphs, prove nonexistence by enumeration or constitute Lean formalizations. The regular classification and the sharp circulant extension hold at all orders by §§1 and 4. The nonregular exceptional case in §2, the optimal asymptotic graph bound in §3 and unrestricted `TightTwinFree q` remain open here. No counterexample to CH or to the full-mask pure attachment statement is claimed.

