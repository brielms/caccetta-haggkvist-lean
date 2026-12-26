# Twins at connectivity one below the degree, long cuts and the sharp-law test

Fix an integer $q\ge3$. All graphs are finite, nonempty and oriented. A positive closed walk of length at most $q$ is forbidden, equivalently a cycle of such length is forbidden. Write $O(v),I(v)$ for open neighborhoods, $\Gamma U=U\cup O(U)$, $\partial U=\Gamma U\setminus U$, $b(U)=|\partial U|$ and $B_j(U)=\Gamma^j U$. A minus superscript reverses the graph. The strong vertex connectivity $\kappa$ is the minimum of $b(U)$ for nonempty $U$ with $\Gamma U\ne V$. Indeed deleting the boundary separates these sets, and any deletion destroying strong connectivity gives such a set by taking a terminal component. Reversal preserves $\kappa$. A **tight** graph here has outdegree exactly $D>0$ and order $n=qD+1$.

The questions come from [Wave 2 #5, §§1 and 4](../astra_w2_5_grand_strategy_synthesis_and_datg_monograph_roadmap/report.md). The main conclusions are as follows.

* A **doubly regular** tight graph with $\kappa=D-1>0$ is exactly a power of a directed cycle with every vertex replaced by a directed $(q+1)$-cycle. In particular it has no duplicate open in-neighborhoods. The proof uses fragment arguments from [Wave 2 #2, §5.2](../astra_w2_2_even_return_stationary_allq_ch/report.md) and [Wave 3 #1, §3](../astra_w3_1_odd_even_return_and_connectivity_ch/report.md), followed by propagation around an orbit of cycle modules.
* For growing distance $r=o(n)$ the sharp asymptotic coefficient of $r\kappa/n$ for two separated sets of density $\eta$ is $1-\alpha_q-2\eta$ when positive. Here $\alpha_q$ is an extremal order ratio whose exact evaluation at one is equivalent to CH. There is an explicit unconditional bound. Even subquadratic total indegree deficit excludes the square-root obstruction.
* Unless a literal CH failure already exists, the polytope of sharp probabilities is empty or a singleton on **every** input. There is an exact one-column Farkas test in the latter situation. All the sharp circulant attachments below pass. At four they all have pure extensions, and at three a specified subclass does. Even an internally exact choice of core rows passing the LP can fail PSD completion.

Neither unrestricted twin exclusion nor universal level-one MASTER-DNN is established here. The construction attaining the cut coefficient when it is positive is conditional. The computations give no counterexample on a $q$-free input.

## 1. Twin anatomy and some bounds without degree balance

Let $X$ have size $b\ge2$, common incoming set $S$ of size $s$, and common outgoing set $T$ of size $D$. No arc is internal. A positive walk from one copy to another of length at most $q$ would close by changing its last target. One can therefore add any single internal arc, or even any acyclic internal graph. For the latter assertion split a mixed return at a maximal excursion outside $X$ and close that excursion by changing its last target. Contracting $X$ preserves girth as a lower bound by lifting any visit to a fixed copy. It drops the degrees in $S$ by $b-1$ and leaves every other remaining degree at $D$. In a strong graph $s>0$, so $b\le D$.

The distance from $T$ to $S$ is at least $q-1$ by closing through a copy. Hence for $0\le i\le q-2$ the sets $B_i(T), B^-_{q-2-i}(S), X$ are disjoint. Each ball increment is at least $\kappa$. In particular
$$
 (q-2)\kappa\le\sum_{j=0}^{q-3} b(B_j(T))\le(q-1)D+1-b-s,
 \qquad
 b-1\le(q-2)(D-\kappa)+D-s\le(q-1)(D-\kappa).                 \tag{1}
$$
Thus for $\kappa\ge D-c$ even irregular inputs have $b\le1+(q-1)c$. A class of density at least $\eta$ forces $\kappa/D\le1-(\eta n-1)/((q-1)D)$. This excludes linear classes at deficit $o(D)$, leaving open smaller fixed positive connectivity ratios. At $\kappa=D$, even equal incoming sets alone are impossible. For a pair $x,y$ with equal incoming sets, $B_{q-1}(x)$ misses $I(x)$ and $y$, yet contains at least $1+(q-1)D$ vertices and $|I(x)|\ge D$.

Here is another bound at three, useful further from full connectivity. Let $L=\inf |H|/\delta^+(H)$ over 3-free graphs with positive minimum outdegree. Orientation gives $L\ge2$. Prune to degree $d=\delta^+(H)$ and pick $x$ of indegree at least $d$. Some $y\in O(x)$ has at most $d/L$ successors there. Its remaining targets avoid $x,I(x)$, so $|H|\ge 1+3d-d/L$. Taking infima gives $L\ge(3+\sqrt5)/2$.

Put $e=D-\delta^-$, $z=s-D$, $\lambda=1-1/L$ and $U=V\setminus(X\cup S\cup T)$, of size $D+1-b-z$. Choose $t$ of least internal outdegree $r$ in $T$. Then $b+z-1\le r\le D/L$. Let $N$ count its nonneighbors in $T$ other than itself. The $r$ internal successors have internal minimum outdegree at least $r-N$ among themselves by triangle exclusion, so $N\ge\lambda r$ (also if $r=0$). Put $H=I(t)\cap S$. The $D-r$ targets of $t$ in $U$ cannot point back. Counting predecessors in $X,T,U$ gives $|H|\ge N+z-e$. For $v\in H$, the same $D-r$ vertices cannot point to $v$ by triangle exclusion. All predecessors of $v$ lie in $S\cup U$. Therefore
$$
 d^-_H(v)\ge D-e-(|U|-D+r)-(s-|H|)=|H|-1+b-r-e .
$$
Using $L$ in reverse gives $\lambda|H|\le r+1-b+e$, also true for empty $H$ by $r\ge b+z-1$ and $z\ge-e$. Consequently
$$
 b-1\le (1-\lambda^2)D/L+(1+\lambda)e-\lambda z
 \le(\sqrt5-2)D+(1+2\lambda)e .                                  \tag{2}
$$
The coefficient $(1-\lambda^2)/L$ decreases for $L\ge2$. In particular (2) bounds regular twins without any connectivity hypothesis.

## 2. Classification at $\kappa=D-1$ in the regular case

**Theorem 1.** Suppose both degrees equal $D$ in a tight $q$-free graph and $\kappa=k=D-1>0$. Put $h=q+1$. There is an integer $t\ge1$ with $k=th$, and the graph is
$$
                         C_{qt+1}^{1,\ldots,t}[C_h].
$$
Here the superscript lists forward steps modulo the order, and substitution uses complete joins along outer arcs. Conversely every such graph has these parameters. Thus for doubly regular strong inputs $\kappa\ge D-1$ suffices for injective open incoming neighborhoods and, by reversal, outgoing ones.

### 2.1 Fragments and an internal acyclicity argument

A fragment has nonempty vertex set, proper closed expansion and boundary $k$. For a fragment $F$, the exterior $V\setminus\Gamma F$ is a reverse fragment since its reverse boundary is contained in $\partial F$ and its reverse expansion misses $F$. We use
$$
 b(U\cap V')+b(U\cup V')\le b(U)+b(V')                         \tag{3}
$$
because $\Gamma$ preserves unions and expands an intersection into the intersection of expansions. Thus intersecting fragments with proper expanded union have fragment intersection and union. Every minimal fragment has an internal predecessor at every vertex. Otherwise deleting that vertex loses at least itself in the expansion and leaves a smaller fragment. A singleton has boundary $D$, and every vertex of a fragment has at least one internal successor.

We give the local acyclicity argument explicitly, also for reuse below. Suppose a set $F$ has boundary at least $D$ on every nonempty proper subset. Call such subsets with equality tight subsets in this paragraph. Suppose for every $v\in F$ both $P_v=\Gamma\{v\}\cap F$ and $O(v)\cap F$ are tight subsets. Then every $O(v)\cap F$ is acyclic.

Indeed otherwise choose a minimal cyclic tight subset $A$ inside some $O(x)\cap F$. For $v\in A$, $P_v\cup A$ misses $x$ by orientation, so $P_v\cap A$ is tight by (3). Unions of these intersections along paths inside $A$ are tight by successive overlaps. Take a shortest cycle $(v_i)$ in $A$ of length $s_0\ge4$, with vertex set $C$. It is chordless. Put
$$
 A_i=A\cap\Gamma(C\setminus\{v_i,v_{i+1}\}),\qquad E_i=A\setminus A_i .
$$
Each $A_i$ is tight by the path observation and contains precisely all cycle vertices except $v_{i+1}$ among those on $C$. Thus it is acyclic by minimality. Two different $A_i$ intersect and their union is tight and contains $C$, hence equals $A$. The nonempty $E_i$ are disjoint. The path omitting only $v_{i+1}$ expands inside $A$ to all of $A$ by minimality. Thus $E_i\subseteq\Gamma\{v_i\}$, and $\Gamma A_i$ contains $A$.

Write $Z=\partial A$ and $Z_i=Z\setminus O(A_i)$. Then $|Z_i|=|E_i|$ by the equal boundaries and the $Z_i$ are disjoint. Every $v\in A$ has at least $\sum_{i:v\in A_i}|E_i|$ successors in $A$ since it misses that many of the $D$ exterior targets. Set $N=\sum_i|E_i|$. If $A\setminus\bigcup E_i$ is nonempty, it is acyclic as a subset of $A_0$. A sink in it must send to all $E_i$, in particular to the cycle. But $\Gamma C$ contains $A$, a digon contradiction. Hence $|A|=N$. Since $v_i\in E_{i-1}$ and its successors in $A$ belong to $A_j$ for $j\notin\{i-1,i\}$,
$$
 N-|E_{i-1}|\le |O(v_i)\cap A|\le |E_{i-1}|+|E_i|-1.
$$
Summation gives $(s_0-1)N\le2N-s_0$, impossible.

### 2.2 Obtaining a cycle module

Choose a smallest fragment $F$ **across both directions**, reversing the graph if necessary, and write $f=|F|$. Then $2f\le n-k$. For $v\in F$ and $0\le j\le q-2$ the ball $B=B_j(v)$ has proper expansion, missing a predecessor of $v$, and $F\cap B$ is nonempty and proper in $F$ since it misses an internal predecessor. If $b(B)=k$, its reverse exterior has size at least $f$. Thus $|V\setminus B|\ge f+k$, so $b(F\cup B)\ge k$ even if the union expands to everything. Now (3) forces a fragment properly inside $F$, impossible. All increments through $B_{q-1}(v)$ are at least $D$ and hence exactly $D$ by counting that ball against the $D$ predecessors.

At $j=1$, $|F\cup B_1(v)|\le f+D-1\le n-k$, since $v$ has an internal successor. Thus $b(F\cup B_1(v))\ge k$ again. By (3), $P_v$ has boundary exactly $D$ since proper nonempty subsets of $F$ have boundary at least $D$. Deleting $v$ from $P_v$ loses at least $v$ from the expansion by orientation, so $O(v)\cap F$ has boundary $D$ as well.

The same conclusions hold for **any inclusion-minimal forward fragment with a common predecessor outside its expansion**. In that case the expanded union with each $B_j(v)$ misses this predecessor for $j\le q-2$, replacing both size arguments. In particular this applies to a minimal fragment contained in $O(x)$ since $x$ cannot be reached back in one step.

Use §2.1. Choose $x\in F$ minimizing $r=|O(x)\cap F|$ and a sink $y$ in this internal row. Then $O(y)$ misses $P_x$ and hence equals $\partial P_x$ by size. It contains all $D-r$ exterior successors of $x$, forcing the same internal degree and exterior successors at $y$. Repeat forever. The union of the internal rows along this sequence is closed under successors inside $F$. Indeed the successors of the internal row at $x$ lie in $P_x\cup O(y)$ and cannot include $x$. Their exterior successors are contained in the fixed $D-r$ targets. This union has proper expansion inside $\Gamma F$, so $D-r\ge k$ and $r=1$. A cycle in the sequence now has exactly those $k$ common exterior successors $T$, so by minimality the cycle is all of $F$.

Write $C$ for this cycle. The ball $B_{q-1}(T)$ misses $C$ since a return could be closed from any cycle vertex. Thus $n\ge |C|+qk$, forcing $|C|=h$ and all those increments equal to $k$. For $v\in C$, $B_{q-1}(v)$ consists of the $q$ consecutive cycle vertices starting at $v$ and $B_{q-2}(T)$. Its complement is precisely $I(v)$ by size. Thus besides the preceding cycle vertex, every member has the same exterior predecessors. Call such an induced $h$-cycle with both common exterior neighborhoods a **cycle module**. This property survives reversing back. We have proved existence and also that every forward fragment contained in a single outgoing row contains a cycle module.


### 2.3 Propagating the modules

For a cycle module $A$ let $T_A$ be its $k$ exterior successors. The same counting from $T_A$ gives increments exactly $k$ through $B_{q-1}(T_A)$. In particular $T_A$ and $\Gamma A$ are fragments. The module itself is a minimal fragment since every proper nonempty subset has an internal exit in addition to those $k$ targets. Different modules are disjoint. Indeed $k+1\ge h$ by the indegree at a target, so $2h-1\le n-k$. If modules intersect, their union has boundary at least $k$ even in case of full expansion, and (3) and minimality force equality of the modules. All adjacencies between modules are complete joins when present.

We prove that for every $A$ there exists a module $B\subseteq T_A$ with
$$
                         T_B=\partial T_A .                       \tag{4}
$$
There is at least one module in $T_A$ by §2.2. Consider the digraph of modules contained there, with complete joins as arcs. We show it is acyclic. Throughout this argument sets consisting of whole modules and any vertices outside all modules are closed under intersections, unions and closed expansion. For expansion, each outside vertex reaching a module reaches it in full.

If there is a cycle of modules, choose a minimal forward fragment $F\subseteq T_A$ of this form containing such a cycle. For any module $B\subseteq F$, the set $\Gamma B\cap F$ is a fragment by (3). Indeed $\Gamma F$ and $\Gamma^2 B$ both miss $A$ by $q\ge3$ and the complete joins from $A$. Unions along paths of modules are again fragments inside $F$. Choose a shortest module cycle $(B_i)$ there of length $s_0\ge4$ and let $F_i$ be the intersection with $F$ of the closed expansion of the union of the cycle modules other than $B_i,B_{i+1}$. As in §2.1, $F_i$ is a fragment missing $B_{i+1}$ and containing every other cycle module. Its module digraph is acyclic. Any two different $F_i$ intersect and have union $F$ by minimality. Thus $E_i=F\setminus F_i$ are disjoint, contain $B_{i+1}$, and are contained in $\Gamma B_i$ by the path omitting only $B_{i+1}$. Therefore $\Gamma F_i$ contains $F$. The sets $\partial F\setminus O(F_i)$ are disjoint and have sizes $|E_i|$ by the common boundary $k$.

Put $N=\sum_i|E_i|$. If $Z=\bigcap_i F_i$ is nonempty it is a fragment by successive intersections and contains a module by §2.2. Take a sink module $B$ among its modules. Then $T_B\cap Z$ is empty, since otherwise it is a fragment by (3) (both expansions miss $A$), hence contains a module, contrary to the sink choice. As $B$ lies in all $F_i$, its $k$ exterior successors miss at least $N$ of the $k$ boundary vertices of $F$. So $B$ sends to every $E_i$, including all cycle modules. But $F$ is covered by the closed expansion of those cycle modules, yielding a digon. Thus $Z$ is empty. For each $B_i$ the corresponding count and the exclusions from $F_j$ give
$$
 N-|E_{i-1}|\le |T_{B_i}\cap F|\le |E_{i-1}|+|E_i|-h .
$$
Indeed $B_i\subset E_{i-1}$ and $T_{B_i}\cap F\subseteq F_j$ for $j\notin\{i-1,i\}$. Summing is impossible. This proves acyclicity. A sink module $B$ in $T_A$ has $T_B\cap T_A=\varnothing$ by the same intersection argument with $Z=T_A$, proving (4).

Choose one such successor for each module and follow the resulting function around a periodic orbit of distinct modules $A_i$, indices modulo $r$. Put $U_i=T_{A_i}$. Since $\partial U_i=U_{i+1}$, the exact growth from $U_i$ proves the partition
$$
 V=A_i\ \sqcup\ U_i\ \sqcup\cdots\sqcup\ U_{i+q-1},
 \qquad
 \mathbf1_{U_{i+q}}-\mathbf1_{U_i}=\mathbf1_{A_i}-\mathbf1_{A_{i+1}} . \tag{5}
$$
Sum the difference over indices divisible by $\gcd(r,q)$. The left side vanishes. If the gcd exceeds one the right side is one on $A_0$, impossible. A vertex outside the orbit modules would therefore have constant membership in $U_i$ by the $q$-shift, contradicting the partition. The orbit covers the graph.

It follows that $h\mid k$ because $U_i$ is a union of modules. Set $k=th$, so $r=qt+1$. By (5), $U_i$ contains $A_{i+1+uq}$ for $0\le u<t$. Indeed $A_{i+1+uq}\subseteq U_{i+uq}$, and tracing back by steps $q$ cannot lose it since $1+vq<r$ for $0\le v<t$. This accounts for all $k$ vertices. Relabel module $i$ as $ti\bmod r$. The offsets become $t-u$ for $0\le u<t$, proving the asserted form. Reversal gives the same isomorphism type by reversing both cyclic labels.

Conversely the displayed product has the stated degrees and order. Internal returns take $h$ steps and a mixed short return would project to a positive closed walk in the outer power, impossible by its step sums. Deleting fewer than $th$ vertices empties fewer than $t$ blocks. The nonempty blocks can be traversed in cyclic order and the complete joins reach every survivor. Removing the $th$ external targets of one block separates it. Finally two vertices in the same block have different internal predecessors, and vertices of distinct blocks cannot have equal incoming sets since a single predecessor in one's own block cannot match a full or empty block. This proves Theorem 1.

## 3. The square-root cut test

Distinguish a requested distance $>r$ from a raw mask with parameter $p$. Both cross rectangles zero in that mask imply **both** distances $>\lceil p/2\rceil$ and disjoint successor sets and predecessor sets across the two shores. They need not give distance $>p$. The results below apply to either choice of $r$.

### 3.1 A finite bound and the imbalance it forces

Define
$$
 \alpha=\alpha_q=\inf_H\frac{|H|}{q\delta^+(H)+1}
                   =\inf_H\frac{|H|}{q\delta^+(H)},\qquad
 \frac{\lfloor q/2\rfloor+1}{q}\le\alpha\le1,                  \tag{6}
$$
where $H$ ranges over $q$-free graphs of positive minimum outdegree. To see equality of infima, substitute the power with steps $1,\ldots,j$ on $t=qj+1$ vertices in every vertex of $H$. Its minimum degree is $t\delta^+(H)+j$. Projection and step sums prove freeness as before. Let $j$ tend to infinity in the second ratio. The opposite inequality is immediate. Tight powers give the upper bound. In particular $\alpha=1$ is precisely literal CH at $q$.

Here is the stationary argument for the lower bound in (6), specialized from Wave 2 #2, equation (4). Prune to exact degree $d$ and take a stationary probability $\mu$ of the uniform outgoing walk, obtained for example by a subsequential limit of Cesàro averages. Put $h_0=\lfloor q/2\rfloor+1$. Let $R_j(x)$ consist of endpoints at odd lengths from $1$ to $2j-1$. For $j<h_0$, set $C=\{y\in O(x):z\in R_j(y)\}$. If nonempty, $O(z)\subseteq R_{j+1}(x)$ and $C\cap O(z)=\varnothing$ by the exclusion of returns through $2j$. If empty the common successors still contribute. In either case
$$
 |O(z)\cap R_{j+1}(x)|\ge |C|+|O(x)\cap O(z)|.
$$
Average with $\mu_x\mu_z/d$ and use $\sum_{x\in I(y)}\mu_x=d\mu_y$. The average $\sum_x\mu_x\mu(R_j(x))$ starts at $d\sum\mu_y^2$ and increases by at least that amount. Thus $1\ge h_0d\sum\mu_y^2\ge h_0d/|H|$.

For every nonempty $A$ in a tight graph,
$$
 |A|\ge\alpha(n-q b(A)),\qquad
 |B_j(A)|\ge\alpha n-(\alpha n-|A|)_+\lambda^j,\quad
 \lambda=1-1/(q\alpha).                                       \tag{7}
$$
Indeed internal minimum outdegree is at least $D-b(A)$, with the nonpositive case immediate since $\alpha\le1$. Iterate the resulting boundary bound. In particular, for a cut $A,C,B$ partitioning $V$ with no $A\to B$ and $s=|C|$,
$$
 |B|\le(1-\alpha)n+(q\alpha-1)s .
$$
If $e=D-\delta^-$, applying the same induced bound backwards on $B$ gives
$$
 (2q\alpha-1)s\ge(2\alpha-1)n-q\alpha e .
$$
Even the total deficit has a useful lower bound. Repeatedly remove a vertex of minimum internal indegree in $B$. At removal $i$ starting from zero its original indegree is at most $s+i+(|B|-i-\alpha)/(q\alpha)$ by (6) in reverse, including internal minimum zero. Therefore
$$
 \sum_v(D-d^-(v))_+\ge
 \sum_{i=0}^{|B|-1}\left(\frac{(2\alpha-1)n-(2q\alpha-1)s}{q\alpha}
                    -\lambda i\right)_+.                       \tag{8}
$$
For a sublinear cut with linear far side this is $\Omega_q(n^2)$ with a constant also depending on the side density. In all these estimates one may use the explicit lower bound in (6) in place of $\alpha$, since the entire argument works with any such lower bound above $1/2$. In particular a subquadratic total deficit excludes the directed cuts of the question, even if the maximum individual deficit is large.

### 3.2 Distance thresholds

**Theorem 2.** Let $r\to\infty$, $r=o(n)$, and $|X|,|Y|\ge\eta n$ with $\eta>0$ fixed. For $d(X,Y)>r$ one has $\limsup r\kappa/n\le1-\alpha-\eta$. If also $d(Y,X)>r$ then
$$
                         \limsup r\kappa/n\le1-\alpha-2\eta.       \tag{9}
$$
A negative right side excludes the sequence. Each strictly positive right side is the sharp supremum, also requiring disjoint cross predecessor and successor sets in the two-way case. The coefficient is expressed in terms of (6), not evaluated unconditionally.

For a finite test choose a constant $L$ with
$(h_0/q)(1-(1-1/q)^L)>1/2$.
By (7) both $L$-balls have more than half the vertices. In the two-way case their intersection $K$ is nonempty, and $B_{r-L}(K)$ avoids both shores. In the one-way case take $K=X,L=0$ and avoid just $Y$. Write $s_*$ for the total size of the avoided shores. For every integer $0\le j\le r-L$,
$$
 s_*+\alpha n-(\alpha n-|K|)_+\lambda^j+(r-L-j)\kappa\le n .    \tag{10}
$$
This uses (7) and then connectivity for each remaining expansion. Take $j=\lfloor\sqrt r\rfloor$ for large $r$ to prove the limits. One may instead iterate the integer lower bound $u\mapsto u+\max(\kappa,\lceil(\alpha n-u)/(q\alpha)\rceil)$ from $1$ for $r-L$ steps, since this map is nondecreasing. Exceeding $n-s_*$ rules out the separation.

For $r=\lfloor\sqrt n\rfloor$, connectivity exceeding $(1-h_0/q-2\eta+\epsilon)\sqrt n$ eventually suffices in the two-way case, for every fixed $\epsilon>0$. For both raw invisible rectangles at $p=\lfloor\sqrt n\rfloor$, double the coefficient because $r=\lceil p/2\rceil$. In particular $\kappa/\sqrt n\to\infty$ suffices. Just growing $B_i(X)$ also gives a separating boundary of size at most $(n-|X|-|Y|)/r$ by averaging $r$ increments. Its two sides contain the original shores, so (8) applies.

### 3.3 Matching the coefficient with a shared chain

Suppose $1-\alpha-2\eta>0$. Choose a $q$-free strong $d$-outregular $H$ of order $m$ with $a=m/(qd+1)<1-2\eta$, as near $\alpha$ as desired. Pruning and taking a terminal component can only decrease the ratio. Fix an arc $u\to v$. With $t=qj+1$, $D=td+j$, $n=qD+1=t(qd+1)$, use the substitution from (6) as an old core of $mt=an$ vertices. Set $b=\lceil\eta n\rceil$, reserve two terminal sets $X,Y$ of size $b$, and put
$$
 k=\left\lfloor\frac{n-mt-2b}{r-1+2q}\right\rfloor .
$$
For fixed $H$ and large $j$, $k\to\infty$ and $k=o(t)$. Make one chain $C_1,\ldots,C_{r-1}$ and $2q$ penultimate groups, all of size $k$, adding the remainder to $C_1$. Its size is still $o(t)$. Split each terminal set evenly into $q$ chunks, each assigned to its own penultimate group.

* In $\lfloor t/4\rfloor$ rows of the $u$ block replace $|C_1|$ targets in the $v$ block by $C_1$.
* Each chain row sends to the whole next layer, the last to all penultimate groups. Each penultimate row sends to its own chunk. Fill these rows to degree $D$ with distinct old targets in the blocks of $\{v\}\cup O_H(v)$. There are $(d+1)t\ge D$ available. The chunks have size at most $D/2+O(1)$ since $\eta<1/2$. All such rows have linearly many old targets.
* Terminal rows point only into the core, to disjoint fixed $D$-sets for the two shores. They fit since $m\ge2d+1$.

A short closed walk cannot traverse a terminal since reaching and leaving it from an old entrance costs more than $q$ for large $r$. Each shorter excursion projects to $u\to v$ or $u\to v\to w$ with $w\in O_H(v)$, at no greater cost. Old internal steps can be erased, yielding a forbidden positive base return for any mixed short walk. After fewer than $k$ deletions an unmodified representative of every old block survives. They communicate and reach all old survivors by predecessor representatives. Modified rows retain at least $3t/4$ old targets in the $v$ block and can reach a representative there since $v\ne u$. Entrances, chain layers and penultimate groups survive, reaching every surviving terminal. All new rows retain old targets. Deleting $C_2$ separates, so $\kappa=k$. Each cross direction costs more than $r$ because it must leave the terminal and enter the chain from the core. The two sets have disjoint predecessor sets and disjoint successor sets across them. Hence $r\kappa/n\to1-a-2\eta$. Taking the supremum proves sharpness. Lengthening the common chain by a fixed factor realizes any smaller positive coefficient by choosing $a$ suitably.

For one-way distance use only $Y$, $q$ penultimate groups and $b$ reserved terminal vertices. Take $X$ to be any $b$ old vertices, possible since $\eta<1-\alpha<1/2<a$. The same proof gives $1-a-\eta$. For a directed cut alone, the old core, $C_1$ and all other new vertices form a cut with far-side density tending to $1-a$ and separator $o(n)$. This matches (7) as a supremum when $\alpha<1$. The shared chain is important for (9), since separate chains would spend the connectivity budget twice. All positive-coefficient constructions presuppose a literal failure. In particular the existence of the square-root regime on actual tight inputs remains open.


## 4. The simultaneous sharp-law program

Let $A$ have tail rows, $M=I+qA$, $J=\mathbf1\mathbf1^T$. The raw mask at $p$ is the Boolean union of equality, forward distance at most $\lceil p/2\rceil$, reverse distance at most $\lfloor p/2\rfloor$, a common successor and a common predecessor. Let $\Omega$ be the average of this mask and its transpose at $p=q$. The **bare** version omits both common-neighbor clauses. Level one requires
$$
 Q\ge0,\quad Q\mathbf1=\mathbf1,\qquad
 \Omega=\tfrac12(QM+M^TQ^T)+P+R,\quad P\succeq0,\quad R\ge0,    \tag{11}
$$
where ordinary inequalities are entrywise. A pure witness has $P=0$.

Write $\mathcal W=\{w\ge0:\mathbf1^Tw=1,\ Mw\ge\mathbf1\}$. Pairing (11) with $ww^T$ gives $1\ge w^T\Omega w\ge (Q^Tw)^TMw\ge1$. Hence on $C=\operatorname{supp}w$ the mask is full, $Pw=0$ by positivity, $R_{CC}=0$, and $Q^Tw$ is supported on rows with score one. Multiplying (11) by $2w$ gives the necessary LP
$$
 M^T Q^T w^{(r)}\le h^{(r)}=2\Omega w^{(r)}-\mathbf1
 \quad\text{for all vertices }w^{(r)}\text{ of }\mathcal W,       \tag{12}
$$
with a **single** stochastic $Q$. Conversely (12) extends to every law by convexity, and pairing it with that law forces full visibility on its support and the asserted tight-row constraint. These facts alone do not produce $P$.

A Farkas certificate for infeasibility of (12) consists of nonnegative vectors $z^{(r)}$ with
$$
 \sum_i\min_j\sum_r w_i^{(r)}(Mz^{(r)})_j
             >\sum_r (h^{(r)})^Tz^{(r)}.                        \tag{13}
$$
In fact the left side minimizes the weighted left sides of (12) independently over the stochastic rows. Necessity follows by separating the compact convex image of the product of row simplexes from the downward orthant at the stacked right side, which forces a nonnegative normal. Equivalently use ordinary linear Farkas with two inequalities per row sum. All data are rational and strict separation persists under sufficiently close rational approximation in the nonnegative orthant. The verifier uses the latter LP in flattened coordinates and checks the returned primal or Farkas vector against the original coefficients.

### 4.1 Why several extreme laws are already a CH obstruction

**Theorem 3.** At fixed $q$, literal CH is equivalent to $|\mathcal W|\le1$ on every $q$-free graph. More locally, two different laws imply a strict weighted violation on the subgraph induced by the union of their supports. A strict weighted violation gives a literal counterexample by an explicit blowup.

First, if $Mv>\mathbf1$ at a probability vector, perturb to positive rational weights preserving strictness and scale to positive integers $a_i$. Replace vertex $i$ by the power on $qNa_i+1$ vertices with steps $1,\ldots,Na_i$ and use full joins. The new degree at block $i$ is at least $N(Ma)_i$, while the order is $qN\sum a_i+|V|$. For large $N$ this violates literal CH. Freeness follows by projection. Conversely a literal failure of order at most $qd$ has strict scores at the uniform law, hence on a relatively open neighborhood of it containing distinct laws.

Now average any two laws and restrict to their union $C$. Their average $w$ is positive there. If the principal game has no strict violation, there is a probability $u$ on $C$ with $M_C^Tu\le\mathbf1$, where $M_C=M_{CC}$. Indeed separate the convex hull of the columns from the open set of vectors strictly above one. Its unbounded positive directions force a nonnegative normal, which can be normalized. Pairing with $w$ forces $M_C^Tu=\mathbf1$. Since $M_C\equiv I\bmod q$, its determinant and every coordinate of $\operatorname{adj}(M_C^T)\mathbf1$ equal one modulo $q$. Thus $u$ is strictly positive. Pairing with each law separately forces all its scores on $C$ equal to one. Invertibility makes both laws equal to $M_C^{-1}\mathbf1$, proving the assertion. In particular, if the union game has no strict violation the attempted conflict between distinct laws never arises.

### 4.2 Exact description in the absence of a strict induced violation

Take a law $w$ with support $C$. Assume the induced game on $C$ has no strict violation. The preceding proof gives
$$
 w_C=M_C^{-1}\mathbf1>0,\qquad u_C=M_C^{-T}\mathbf1>0,
$$
both probabilities, extended by zero outside. For $j\notin C$ one has $(Mw)_j>1$ since its numerator over $\det M_C$ is divisible by $q$, whereas the denominator is one modulo $q$. Likewise $L_j=(M^Tu)_j\ne1$. If $L_j>1$, a strict violation already occurs on $C\cup\{j\}$. Give $j$ mass $\epsilon$ and change $w_C$ by
$$
 \epsilon M_C^{-1}((L_j-1)\mathbf1-M_{Cj}).
$$
The change sums to $-\epsilon$, all core scores increase by $\epsilon(L_j-1)$, and the exterior score at $j$ stays strict for small positive $\epsilon$.

Thus barring those explicit routes to a literal failure, $L_j<1$ off $C$. Pairing any sharp law with $u$ confines it to $C$ and forces equality there, proving uniqueness directly. In this case the **entire** joint LP is equivalent to
$$
 \Omega_{CC}=J_C,\qquad
                 2(\Omega w)_j\ge1+L_j\quad(j\notin C).          \tag{14}
$$
Indeed $Q^Tw$ must be supported on $C$ and satisfy $M_C^T(Q^Tw)_C=\mathbf1$ by the equality argument, hence equal $u$. All feasible stochastic matrices are exactly those with $Q_{C,C^c}=0$ and $w_C^TQ_{CC}=u_C^T$, with exterior rows arbitrary. Equivalently $\operatorname{diag}(w_C)Q_{CC}$ is any nonnegative coupling of $w_C,u_C$. Constant rows $u^T$ suffice for the LP.

There is even a direct separator for a failed test. If the support is not full in the mask use $z=w$ in (13) for this law. Otherwise if exterior column $j$ fails, set $z_j=1$, $z_C=K w_C-M_C^{-1}M_{Cj}$ and all other coordinates zero. For large rational $K$, $z\ge0$, $Mz=K$ on $C$ and $Mz\ge K$ elsewhere by strict exterior scores. But $(2\Omega w-\mathbf1)^Tz=K-L_j+2(\Omega w)_j-1<K$. These single-law separators also obstruct any joint solution. If a nonextreme law is used, distribute its separator over a convex decomposition into extreme laws with the corresponding coefficients.

In particular, subject to absence of a literal failure, one need only look for failures on the support alone or the support plus **one** outside vertex. Restriction preserves the law and cannot increase visibility. Empty faces impose no conditions whatsoever through (12).

### 4.3 All sharp circulant attachments pass, even with the bare mask

Let an induced core be $C=C_m^{1,\ldots,k}$, $m=qk+1$, $k\ge1$, and require $|A_x|\ge k+1$ where $A_x=O(x)\cap C$ for every outside vertex $x$. This is exactly the exterior score condition for $w$ uniform on $C$ and zero elsewhere. Put $E_x=I(x)\cap C$. For each $e\in E_x$, closing a path through $x$ gives
$$
           A_x\subseteq[e+1,e+2k]\pmod m .                       \tag{15}
$$
Indeed $A_x+[0,(q-2)k]$ avoids $E_x$. Adding an interval $[0,d]$ to any nonempty cyclic set increases size by at least $d$ until full, by repeatedly including the next position. Thus $|E_x|\le k$. Uniform $u=w$ has all exterior loads $q|E_x|/m<1$, so this is the unique law unconditionally. On $C$ the bare mask is full by the two complementary arc lengths.

For each split $t,q-t$ of the mask radii, forward $A_x+[0,(t-1)k]$ and backward $E_x+[-(q-t-1)k,0]$ are disjoint by girth. If $E_x$ is nonempty they account for at least $(q-1)k+1+|E_x|$ visible positions per raw direction. Twice this lower bound exceeds $m+q|E_x|$ by $(q-2)(k-|E_x|)+1$. If $E_x$ is empty the forward sets alone give $tk+1$ in each split, summing to $m+1$. This proves (14), with strict exterior margins, regardless of the exterior arcs. It includes overlapping entrances, separately chosen exits and external cycles, subject only to freeness and the stated sizes.

### 4.4 The two D83 controls

In the two constructions of [Wave 2 #1, §2.3](../astra_w2_1_master_dnn_signed_contrasts_allq/report.md), the $7g+1$ independent roots point only to private vertices and each private vertex has at most one root predecessor. Consequently the uniform row law on roots has maximum column load $3/(7g+1)<1$ at $q=3$. Pairing rules out **every** sharp probability. Thus these positive DNN controls exercise the empty branch of this particular LP. The verifier constructs both entire graphs at their initial parameters, checks freeness and strong connectivity and computes every load from the actual arcs. Similarly two disjoint terminal tight regular cores with no edges out have empty face by mixing their uniform row laws equally, even if other vertices enter both.


## 5. From sharp laws to the matrix inequality

### 5.1 An exact failed PSD completion, and a successful choice on the same graph

Use $q=4$, the core $C_9^{1,2}$ and one extra vertex $x$ with $A_x=\{0,1,2\}$, $E_x=\{8\}$. This is strong and 4-free since $[0,2]+[0,4]$ misses $8$. The sharp law is uniform on the core by §4.3. The same uniform choice in every core row of $Q$ solves (12) and gives exact equality on the core in (11) with zero penalty. **No extension of these fixed core rows works**, even allowing arbitrary exterior rows and PSD rank. Every core diagonal of $QM$ is one, forcing all corresponding diagonals of $P$ to be zero and hence their entire rows zero by the two-by-two principal minors. The pair $5,x$ is invisible. The core positions seen from $x$ in two steps lie in $[0,4]$, those reaching $x$ lie in $[6,8]$, and neither common-neighbor test covers 5. Yet $(QM)_{5x}=4/9$. Thus the required inequality fails regardless of the exterior row. This obstruction already holds before imposing $Pw=0$.

For comparison put masses $1/6,1/3,1/2$ at $i-2,i,i+2$ in core row $i$, and copy row zero at $x$, with no mass at $x$. The core hits at offsets $0,\ldots,8$ are
$$
              (1,4/3,11/6,2,2,0,0,1/6,2/3).
$$
The extra column on core rows is $4/3,2,2/3$ at $8,6,1$ respectively and zero elsewhere. The exterior diagonal is zero. The symmetric part fits every entry with $P=0$, as also follows below. The two choices induce the same $Q^Tw$. Thus prescribing the **action on the sharp law** and prescribing the actual core rows are different extension questions. The failed completion refutes the claim that any internally exact LP choice extends. It does not refute existence in (11).

### 5.2 Pure extensions with arbitrary connections between exterior vertices

**Theorem 4.** Use the hypotheses of §4.3 with both common-neighbor clauses. At $q=4$ a pure level-one witness always exists. At $q=3$ the same holds if each $A_x$ is contained in some interval of $2k$ consecutive positions. At three this restriction is automatic when $E_x\ne\varnothing$. No acyclicity of the exterior is required.

All rows use only columns of $C$. In units of sixths place the following masses in core row $i$.
 
| $q$ | $i-k$ | $i$ | $i+k$ |
|---|---:|---:|---:|
| 3 | 1 | 3 | 2 |
| 4 | 1 | 2 | 3 |

For $E_x\ne\varnothing$, take cyclic integer lifts with extreme positions $l,r$ of $E_x$, $0\le r-l\le k-1$. To justify the lift, the intervals in (15) for any two entrances overlap in at least $k+1$ positions. For a cyclic displacement $d\in[0,m-1]$ the overlap is $(2k-d)_++(2k-m+d)_+$. This forces the shorter displacement to be at most $k-1$. All points then lie in an interval of diameter $k-1$. Indeed lift about one point into $[-k+1,k-1]$ and use the pair of extremes, whose opposite gap is greater than $k-1$. Hence
$$
 A_x\subseteq[r+1,l+2k],\qquad
 a=\min A_x,\quad c=\max A_x,\quad c-a\ge k,\quad a\le l+k .
$$
Set $p=l-1$ if $r-l<k-1$, and $p=l$ otherwise. In the second case $A_x=[l+k,l+2k]$. In row $x$ use the same three masses as in the table, now at $p,a,c$ in that order.

For empty $E_x$ proceed as follows.

* At three choose $l$ with $A_x\subseteq[l+1,l+2k]$ and use $p=l$ and the extrema $a,c$ of $A_x$. Here there is no entrance to provide a two-step path from $l-1$.
* At four, if $A_x=[a,a+k]$, copy core row $a$, thus $p=a-k,c=a+k$. Otherwise take two members whose distances in both cyclic directions exceed $k$, putting half at each. They exist by the same extreme-gap argument, since a set with every pair at circular distance at most $k$ would fit in $k+1$ consecutive positions. This last row has no $p$.

**Core pairs.** Put $W=QM$. A mass $z$ at $i$ gives a spike $z$ there and a plateau $qz$ on $i+1,\ldots,i+k$ in the core. Thus the core offsets have the following values, with empty ranges ignored and unlisted values zero.

| $q$ | $0$ | $1,\ldots,k-1$ | $k$ | $k+1,\ldots,2k$ | $-k$ | $-k+1,\ldots,-1$ |
|---|---:|---:|---:|---:|---:|---:|
| 3 | $1$ | $3/2$ | $11/6$ | $1$ | $1/6$ | $1/2$ |
| 4 | $1$ | $4/3$ | $11/6$ | $2$ | $1/6$ | $2/3$ |

Opposite hits sum to two. This gives exact core equality.

**Core against an exterior vertex.** Suppress $x$ from the local notation. The reverse hits $W_{sx}$ for $s\in C$ are on the disjoint bands $E-k,E,E+k$. Their values in this order are $(1,3/2,1/2)$ at three and $(2,4/3,2/3)$ at four. The first band gives a two-step path, the second a direct arc, the third a common predecessor. All pairs with $s\in[l,l+k]$ are full because $[s+1,s+k]\subseteq[l+1,l+2k]$ must meet $A$. From $l+k$ up to $c$ they are also full, by the common target $c$ or the direct arc to $c$. These assertions hold for the indicated empty-entrance choice at three as well.

At four with entrances, no spike or plateau from $x$ hits $E-k$. In the chosen lift the last plateau ends at most at $l+3k$, before the wrapped band, and $p=l-1$ is used only when $r-k\le l-2$. On $E$ the hit is at most $2/3$, and on $E+k$ at most $4/3$. For the latter bound $c>r+k$ and $p+k<l+k$ except when $p=l$, in which case $a=l+k$ and the overlap there costs $2/3+1/3$. Elsewhere $W_{xs}\le2$ since $p+k<c$, $c-a\ge k$, and a spike at $c=a+k$ costs $1/2+4/3$ with the earlier plateau. Every positive hit is full, by the preceding interval observation, the path through $l$ if $p=l-1$, or a path of length at most two via $a,c$. With no entrances the copied core row fits since the negative offsets share target $a$ and all positive offsets through $2k$ are reached within two steps. For two separated points the two spike-and-plateau intervals are disjoint and visible by paths through the chosen points.

At three $W_{xs}$ is at most $1/2$ on $E$ and $3/2$ on $E+k$ by the same endpoint bounds (at $p=l$, the overlap at $a=l+k$ costs $1/2+1/2$). On $E-k$ only the last plateau can occur, of height one. If it occurs, the two opposite two-step paths give a full pair. Elsewhere on $[l,c]$ the maximum is at most two, since the first two plateaux sum to two and $c=a+k$ costs $1/3+3/2$ there. The last plateau beyond $c$ needs only half visibility via $c$. The spike at $p=l-1$, when used, has a two-step path to $x$ through $l$. If the last plateau wraps onto this spike then both directions have two-step paths and the total $1+1/6$ fits. These cases exhaust the hits. At three with no entrances $p=l$ lies in the fully visible interval and there are no reverse hits.

**Exterior pairs.** For distinct $x,y$ put $H_{xy}=Q_x(E_y)$, so $W_{xy}=qH_{xy}$. A hit at a chosen member of $A_x$ gives $x\to a'\to y$. A hit at $p_x$ gives a common successor. Indeed at least $k$ members of $A_x$ lie in $[p_x+1,p_x+2k]$ by the choice of $p_x$, and (15) places all $k+1$ or more members of $A_y$ there. At three a hit at $a_x$ also gives a common successor since at least $k$ members of $A_x$ are strictly after its minimum and within $2k$ steps. In either table $c_x$ cannot be hit together with $a_x$ or $p_x$ by one $E_y$, since both circular gaps in each such pair are at least $k$. The separated two-point row at four likewise contributes at most half.

At four, $H_{xy}\le1/2$. Both directions cannot hit via chosen members of their outgoing sets, as that gives a closed walk of length four. If both directions contribute, we may assume $p_x\in E_y$ and $E_x\ne\varnothing$. Lift about $p_x$ so that $p_y\le l_y\le p_x\le r_y$. Then $E_x\subseteq[p_x,p_x+k-1]$ and $c_y\in[p_x+k+1,p_x+2k]$. Thus $y$ can hit back only through $p_y$ or $a_y$. If $p_y\in E_x$, necessarily $p_y=p_x=l_x=l_y$, so both use the maximal-diameter case and neither $a$ can hit. Otherwise a return contribution at $a_y$ excludes any forward contribution via $A_x$, giving at most $1/6+1/3=1/2$ in total. All positive pairs are full.

At three suppose $a_x\in E_y$. Then $A_y\subseteq[a_x+1,a_x+2k]$, disjoint from $E_x$ because $a_x>r_x$ and $a_x\le l_x+k$ when $E_x$ is nonempty. Only $p_y$ can contribute back. If also $p_x\in E_y$ and $p_y\in E_x$, the same equality of the two $p$ positions forces both maximal diameters, excluding the $a_x$ hit. Thus the sum is at most $2/3$ and the pair is full. Interchange $x,y$ for the other minimum hit. With no minimum hit, each side contributes at most $1/3$. A $p$ hit gives full visibility, as do two opposing $c$ hits. A lone $c$ hit uses only the half budget. Finally on either diagonal $Q_x(E_x)$ is at most $1/6$ since only $p$ can contribute. This proves (11) with $P=0$.

The construction leaves open general $q\ge5$ attachments and unrestricted exteriors at three. It requires no simultaneous choice among different sharp laws. Its content is the entrywise extension beyond the one average forced by the sharp law.


## 6. Exact verification and limits

Run from this directory with no data files or installed solver required.

```sh
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error verify_astra_w4_1.py
```

The verifier uses integers and rational fractions. It requires assertions and disabled bytecode generation. It has no external processes, input files, randomness or file writes. On a measured run under a 570,000 KiB virtual memory limit it took 3.43 seconds, with peak resident size 30,696 KiB, exit code zero and no warnings. These are measurements of one run.

| Check | Scope |
|---|---|
| Cycle modules | 24 products at $3\le q\le8$, $1\le t\le4$. Checks degrees, order, girth, injectivity, a separating deletion, a smaller deletion and the orbit identities. |
| Corridors | Four genuine free graphs with extra room **above** tight order. Checks exact rows, both distances, twin sets, neighborhoods and selected deletions. Separately checks square-root allocation arithmetic on 27 hypothetical parameter tuples. Those tuples are not graphs. |
| Full LP | All 549 labelled 3-free oriented graphs on four vertices. There are 443 empty faces and 106 singleton faces. On all nonempty faces the full stochastic LP passes. A directed triangle at cutoff three has three extreme laws and gives a verified joint Farkas vector. This negative control violates freeness. |
| Failed completion | The actual ten-vertex graph of §5.1, its full LP, the forced zero diagonal budget and the alternative pure matrix. An additional **artificial** mask giving the extra row just six full core entries exercises infeasibility. The explicit §4.2 separator with $K=90$ has gap $1/9$ on that modified input only. |
| Attachments | At $3\le q\le9$, $1\le k\le4$ there are 84 nonempty examples with overlapping entrances and varying exits. Exterior graphs are transitive tournaments, another cycle with two entrances, or funnels. The stronger bare inequalities are checked. A further 28 examples have two terminal cores and an empty face. |
| Nonuniform laws | Seven heterogeneous substitutions in a $(q+1)$-cycle, with inner powers of degrees $i\bmod3$ (degree zero means a singleton). Give each block mass $1/(q+1)$ uniformly. The extra vertex receives from the last block and sends to the first two. Every core score and load is one. The extra score and load are $2q/(q+1)$ and $q/(q+1)$. Checks uniqueness by these equalities and strict inequalities, the joint constraints and a pure witness. |
| D83 | The two actual free, strong graphs on 1,106 and 2,954 vertices, with strict dual maxima $3/29$ and $3/50$. Computation uses their sparse neighborhoods. |
| Pure formulas | At $q=3,4$, $k=1,2,3$, tests normalized local patterns and 46,869 ordered pattern and rotation combinations. Directly checks exterior pair budgets using the indicated shared neighbors and two-step paths. In the separated two-point case the mask test uses only the chosen two exits, which gives a lower bound for any superset. |

**How the computations certify the LP.** For small graphs the routine `extremes` enumerates every support of size $s$ and $s-1$ active score rows together with normalization, solves the square system exactly, and tests positivity and all inequalities. At a vertex these equations must have a full-rank selection, since otherwise a small displacement in both directions on the support would be possible. Duplicate solutions are removed. On the large examples an explicit strict row law proves emptiness, or a pair of equalizers with strict exterior loads proves uniqueness by §4.2. This avoids exponential enumeration while certifying the entire face.

The routine `joint` uses one block of $n^2$ variables for $Q$. For inequalities $Az\le b$, $z\ge0$, the phase-I tableau adds slack columns, flips negative right sides and starts with an artificial identity basis. It minimizes the sum of artificial variables with smallest-index entering and ratio-tied leaving variables. On success it checks all original rows. On failure it takes the reduced costs of the original slack columns and checks directly that $y\ge0$, $A^Ty\ge0$, $b^Ty<0$. The checks do not rely on trusting a solver status. Where a closed-form witness is available the larger tests verify it directly, without constructing a dense tableau.

These finite checks are regression tests. The universal statements rely on the arguments above. In particular there is no computational assertion that all regular tight graphs have connectivity $D-1$ or $D$, that an actual conditional corridor exists, or that passing the sharp-law LP guarantees an unrestricted DNN extension.

