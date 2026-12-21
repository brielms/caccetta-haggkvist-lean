# Turn 36 · Track A · What a symmetrizing lift can pay for

**PROVED.** A two-row inverse test obstructs comparable CH witnesses even after mixing a graph with its converse inside a balanced quotient. A second test works through arbitrarily deep products. The direct game has a different cell alternative and a positive construction allowing opposite local margins.

**PROVED.** Weighted contact tests reach half contacts at three, even on short cycles under additional incidence hypotheses. A direct game proof needs only one orientation. An all-cutoff radius test permits fractional moves and mergers.

**PROVED / KILLED.** At one slack the discrete cell sizes leave an artificial hole. A singleton followed by a tight interval fills it. For fixed aggregate masses even arbitrary internal graphs cannot improve the upper endpoint. Redistributing reverse mass then improves the test. There are unconditional comparisons at signed deletions.

**KILLED / PROVED.** Legal Schur blocks cross the three-pair threshold even with six individually strict faces. A crossing is also possible with exactly three pairs left. Both die in one original round. A change of testing measure dispenses with even this round for the earlier common-target suppliers.

**OPEN.** These results do not establish the general lifting implication, universal game exclusion, the full local-sink or irregular clique-free conjectures, or unrestricted covering and conditioning. The labels refer to mathematical proofs and exact finite checks. There are no Lean claims.

## 1. Setup

Fix an integer $q\ge3$. A legal graph is finite, nonempty, loopless and oriented with no directed cycle of length at most $q$. Use adjacency $A$ with tail rows, outgoing, incoming and gap sets $O_i,I_i,F_i$, $x(S)=\sum_{j\in S}x_j$, all-ones vector $\mathbf1$ and matrix $J$. Set
\[
 k=q-1,\quad h=q-2,\quad m_g=qh=k^2-1,\quad
 F=J-I-A-A^T,\quad B=I+qA,\quad K=B-J,\quad L=I+(q/h)F.
\]
Then $hL=qJ-B-B^T$. For $x,b\ge0$ write
\[
 V_A(x;b)=\|(b\mathbf1-qAx)_+\|^2+(q/h)x^TFx,\qquad Q(x)=x^TLx.
\]
For a probability $x$, prices $v\ge0$ and directed distances including holds, $D_{q,r}\ge0$ means
\[
 W^2\le\|v\|^2+x^TFx/(qh),\qquad
 W=\sum_i x_i\min_{d(i,j)\le r}(Ax+v)_j .
\]
By scaling and using $v=(b\mathbf1-qAx)_+/q$ this implies $V_A(x;b)\ge b^2$. The latter gives $Q(z)\ge1$ for covers $z\ge0,Bz\ge\mathbf1$, since the clipped residual is at most $z$. Then $hQ(z)\le qZ^2-2Z$, $Z=\sum z_i$, precludes $Z<1$. Outdegree everywhere at least $n/q$ would give such a cover by the constant $1/(1+q\min d^+)$.

A weighted CH failure is $Kx>0,x\ge0$. It is equivalent in existence to ordinary failure. One direction uses the all-ones input. In the other, delete zeros, approximate large multiples of the positive masses by integers $N_i\equiv1\bmod q$ with bounded errors, and use complete joins on old arcs. Inside cell $i$ use the cyclic interval with forward steps $1,\ldots,(N_i-1)/q$. Strictness gives closed degree $1+qd^+>\sum N_i$ everywhere. No internal walk of at most $q$ positive steps wraps. Any short cycle crossing cells projects to a forbidden short closed walk. This proves legality of all complete substitutions below.

Write $t,p\ge0$, totals $T,P$, $u=t+kp,v=p+kt$, totals $U,V_0$. The game is
\[
 M=\begin{pmatrix}I+A-J&kA\\kA^T&I+A^T-J\end{pmatrix},\qquad
 s=Au+t-T\mathbf1>0,\quad s'=A^Tv+p-P\mathbf1>0.                 \tag{1}
\]
By separation its exact alternative is a nonzero stacked pair $x,z\ge0$ with $M^T(x,z)^T\le0$. The input cone is precisely $u,v\ge0,ku\ge v,kv\ge u$ since $m_g t=kv-u,m_g p=ku-v$. At a cyclic interval substitution with the masses uniform in each cell put $E_{ii}=1/N_i,c=k/h$. Multiplying the scores by $q$ gives
\[
 Ku+c(U-V_0)\mathbf1+cE(v-u),\qquad
 K^Tv+c(V_0-U)\mathbf1+cE(u-v).                                 \tag{2}
\]
Indeed $qt-u=c(v-u)$ and the internal open contribution is $(1-E_{ii})u_i/q$. Zero reciprocals are allowed in a strict test by approximation. Averaging over independent rotations proves necessity for prescribed finite sizes. In particular comparable strict CH probabilities suffice.

For orientation checks, $Fu+s+ks'=m_gA^Tt$ and its reverse follow by expansion. Pairing gives
\[
 m_g(\|t\|^2+u^TFu/m_g-T^2+\|p\|^2+v^TFv/m_g-P^2)
 =-2(u^Ts+v^Ts').
\]
The clipped residuals at $(u/q,T),(v/q,P)$ are bounded by $t,p$ respectively. Thus two valid threshold orientations exclude (1). The direct tests below do not require both.

## 2. Symmetrizing a CH failure

### 2.1 PROVED · An exact cell alternative and an inverse obstruction

For one cell $D$ put $a(u)=\min Ku$, $b(v)=\min K^Tv$, without normalization. Call a quotient balanced if it has a positive probability $w$ with $Bw=B^Tw=\mathbf1$. Exactly one of the following holds.
\[
\begin{array}{ll}
\text{(i)}& u,v\ge0,\quad ku\ge v,\ kv\ge u,\quad a(u)+b(v)>0,\\
\text{(ii)}& x,z\text{ probabilities},\quad
 K^Tx+kKz\le0,\quad kK^Tx+Kz\le0 .
\end{array}                                                     \tag{3}
\]
Indeed on substituting $u=t+kp,v=p+kt$, use all rows $(Ku)_i+(K^Tv)_j$. Separation supplies a probability on ordered pairs, and only its two marginals matter. Conversely any two marginals can be coupled by their product.

**Substitution obstruction.** If (ii) holds on every cell, no comparable pair of strict CH witnesses exists on their substitution into **any balanced quotient**, including arbitrary placements of $D,D^T$ in $C_{q+1}$. Each inner minimum contributes additively to the appropriate quotient $K$-score on the totals. Averaging the sum against $w$ cancels the two quotient terms, contradicting (ii). No equality of totals is needed. This persists under partial joins, arc deletions and further external balanced quotients. In fact (ii) passes up by multiplying each pair of probabilities by $w_i$. Balanced inner graphs satisfy (ii) themselves.

At a least weighted failure $H=K^{-1}\ge0$. A strict input must be positive by deletion, so a signed kernel direction or a nonnegative-score direction with a negative input could be followed to the first zero, impossible. This proves both claims. Put $r=H\mathbf1,l=H^T\mathbf1$. These are proportional to the usual right and left equalizers with the same proportionality factor by $B=K+J$.

Here is an explicit **two-label barrier**. For distinct $i,j$ form
\[
 \tau=\frac{r_i+k l_i}{l_j+k r_j}.
\]
It suffices for (ii) that
\[
 H_{i*}\ge k\tau H_{j*},\qquad \tau H_{*j}\ge k H_{*i}.            \tag{4}
\]
Use $x=H^T(e_i-k\tau e_j), z=H(\tau e_j-ke_i)$ and divide by their common positive mass. Invertibility prevents a zero vector. The two outputs in (3) before division are $-m_g e_i,-m_g\tau e_j$. This obstruction requires $r_i/l_i>k^2 r_j/l_j$ by strictness in the sums. When $H>0$ write $d_{ij}=\min_s H_{is}/H_{js}, f_{ji}=\min_s H_{sj}/H_{si}$. Then (4) is exactly $k/f_{ji}\le\tau\le d_{ij}/k$. Large equalizer odds alone cannot replace these lower ratios. This test concerns all comparable mixtures, including cells that spend a loss in one orientation and a gain in the other.

**An odds threshold.** For strictly positive $H$ let $\Lambda$ be the maximum divided by the minimum of the entries $H_{ab}/(r_a l_b)$. A simple sufficient condition for (4) is
\[
                  r_i/l_i\ge k\Lambda,\qquad l_j/r_j\ge k\Lambda .
\]
Indeed set $u=l_i/r_i,\ v=r_j/l_j$. The row and column ratios are bounded below by $r_i/(\Lambda r_j)$ and $l_j/(\Lambda l_i)$. Substitution of $\tau$ reduces sufficiency to $kv[\Lambda(1+ku)-1]\le1$ and the same with $u,v$ interchanged, both immediate. With strict odds there is room to replace $k$ in (4) and in $\tau$ by some $k'>k$. The resulting two outputs in (3) are strictly negative on both selected labels. Subtract a small common $\epsilon H^T\mathbf1,\epsilon H\mathbf1$ from the two constructed vectors before normalization. Their masses remain equal, positivity persists by the strict row and column bounds, and now both outputs are strictly negative **everywhere**. By continuity this excludes the direct game for all sufficiently large terminal intervals inside $D$, even after balanced outer mixing. It also tolerates a positive diagonal perturbation of $K$ in (3).

For the **direct game** replace $a,b$ in (3)(i) by the two minima of $s,s'$ and the two inequalities in (ii) by $M^T(x,z)^T\le0$, still with *both* masses one. The ordered-pair proof applies. This too passes up a balanced quotient by multiplication. For cyclic interval replacements inside $D$, an exact equal-mass dual test at given $E$ is
\[
 A_*=K^Tx+cE(z-x),\qquad B_*=Kz+cE(x-z),\qquad
 A_*+kB_*\le0,\quad kA_*+B_*\le0 .                              \tag{5}
\]
This follows by (2) and rotation averaging, or by lifting the dual uniformly. A single $x,z$ works for every choice of sizes **iff** it passes both $E=0$ and $E=I$, by coordinatewise affinity. More explicitly the two required margins on the left of (3)(ii) are at least $k(x-z)_+$ and $k(z-x)_+$ respectively. A balanced quotient of any such cells has no strict game. This distinguishes a direct-game obstruction from (4), which only controls the zero-reciprocal test. A dual with unrelated totals cannot simply be copied into a balanced quotient.

### 2.2 PROVED · Depth-independent control of products

Let $S=\sum r=\sum l$, $g=1/S$, $\rho=\max(\|r\|_\infty,\|l\|_\infty)/S<1$ and $d_*=g/(1-\rho)$. On any finite tree of substitutions with all internal quotients $D$ or $D^T$ and singleton or balanced leaves, and on any spanning arc deletion, in either orientation,
\[
 \min K_{\rm tree} u\le d_*\sum u_i \quad (u\ge0).              \tag{6}
\]
Indeed at each node average the children’s minima plus the quotient scores against $l/S$ or $r/S$. The quotient contributes $g\sum u_i$ and the inner errors at most $\rho d_*\sum u_i$. The base contributes zero or less. This handles Cartesian, strong and direct products since their arcs are subsets of the lexicographic product on the same vertices.

In particular for a root $D$, comparable strict CH witnesses at any depth require comparable aggregate vectors with
\[
 (K+d_* I)u>0,\qquad (K^T+d_* I)v>0 .                           \tag{7}
\]
They may be ruled out by the two signs of (3)(ii) with $K+d_*I$ and nonnegative dual blocks of arbitrary totals, not both zero. With an outside balanced quotient use equal totals. This is a single finite LP independent of depth. For a two-label version replace $K$ in (4) by $K+d_* I$ and $H$ by its inverse if it exists, requiring the constructed vectors nonnegative of equal positive mass. More generally any $d\ge0$ such that each possible quotient admits a probability $z$ with $B^Tz+d z\le(1+d)\mathbf1$ and a reversed probability with the analogous property works in (6). All depth bounds concern arbitrary weights on the product.

**Direct games at arbitrary depth.** In fact $d_*<k$. At a coordinate maximizing $r_i/S$, the equation $K(r/S)=g\mathbf1$ gives $g<k(1-r_i/S)$ since a positive predecessor is missed. The same argument applies to $l$ in reverse. For $L\ge0$ put
\[
                   d_L=d_*+(k-d_*)\rho^L .
\]
Suppose every child of the root $D$ has at least $L$ further levels of $D$ or $D^T$ substitutions before its leaves. The leaves can now be **arbitrary legal graphs**. If (3)(ii) holds for $K+d_L I$, then there is no strict game on this tree, its converse, any balanced mixture of such trees, or any spanning arc deletion. In particular strict negativity of both tests at $d_*$ excludes all sufficiently deep products, even with arbitrary terminal gadgets.

To prove it, bound a cell's local forward contribution
$\min_j q(Au+t)_j-U$ by $d_L U$, and similarly in reverse by $d_L V_0$. At depth zero the trivial bound $kU$ follows from $t\le u$ and the missing diagonal. Each additional level maps the previous bound $d$ to $g+\rho d$ by exactly the averaging in (6). At the root the two local contributions are therefore bounded above by the minima of $(K+d_L I)u,(K^T+d_L I)v$ on cell totals. Their sum is nonpositive by (3). Subtracting the global thresholds changes the sum by zero since $q(T+P)=U+V_0$. The ordered-pair alternative now supplies the equal-total game dual needed for any balanced outer mixture. In the special case of terminal tight intervals of sizes at least $N$ one can start the recursion at $k/N$ by averaging within the intervals. At exactly $L$ uniform levels this gives $d_*+(k/N-d_*)\rho^L$. This last expression need not decrease with depth.

### 2.3 PROVED · A construction allowing opposite local margins

Put $D$ at $0$ in the cycle of length $n=q+1$ and large tight intervals elsewhere. For any internal $t,p$ in $D$ define
\[
 a=q\min(Au+t)-U,\qquad b=q\min(A^Tv+p)-V_0.
\]
Let $C$ be cycle adjacency, $R=(I+qC)^{-1}$ and $d=R_{00}=1/(1-(-q)^n)$. Choose real constants $f,g'$ and set
\[
 U'=(f/n)\mathbf1-aRe_0,\qquad V'=(g'/n)\mathbf1-bR^Te_0.
\]
Require $U'_0=U,V'_0=V_0$, nonnegativity and comparison on $U',V'$, and
\[
 a+b>0,\qquad f-g'=q(a-b)/(2kn).                                \tag{8}
\]
Then the lifted game is strict. Indeed the least scaled scores before subtracting the global thresholds are $f,g'$ on every cell at zero reciprocals outside $0$. Since $\sum Re_0=1/n$, the total difference is $f-g'-(a-b)/n$. Subtracting $qT_{\rm tot},qP_{\rm tot}$ gives equal margins $(a+b)/(2n)$ by (8) and (2). Sufficiently large finite intervals preserve them. The inverse formula follows by the finite geometric sum. Equivalently the scalar matching condition is $U-V_0=[q/(2kn^2)-d](a-b)$ before checking the other cells. This test allows one negative local margin.

**OPEN / BARRIER.** No incidence theorem here forces (4), (5), (7) or (8) on a hypothetical pure minimum. The first alternative of (3) is necessary for comparable witnesses with a balanced outer quotient and identical or reversed cells. It alone does not fit the totals through the quotient. The direct-game test has its own diagonal terms. These distinctions prevent an inference of unrestricted CH from game exclusion at present.

## 3. One orientation suffices for these local game tests

### 3.1 PROVED · A weighted cycle and an arbitrary exterior measure at three

For a strict game take $x=(t+2p)/(3T), y=t/T$ at $q=3$. Both totals are positive since the corresponding other block cannot be strict if one input vanishes. Then
\[
 3Ax+y>\mathbf1,\qquad Fx<A^Ty,\qquad \sum y_i=1,\qquad 3x\ge y . \tag{9}
\]
For a first induced failure of $V$ at threshold one we have instead
\[
 3Ax+y\ge\mathbf1,\qquad Fx=A^Ty,\qquad Y=\sum y_i<1 .             \tag{10}
\]
Indeed truncate each weight to $1/3$ without increasing the cost and take a minimum. A zero permits deletion, hence the minimum is interior in the original orthant. Differentiation with $y=(\mathbf1-3Ax)_+$ gives stationarity. Pair with $x$ to get $V=Y$.

Fix any apex $i$, $C\subseteq O_i$ nonempty, probability $\alpha$ supported on $C$ and probability $\beta$ **anywhere**. Put $A_0=\max_{u\in I_i}\beta(O_u)$ (zero for the empty set). Choose $d\ge0$. The following conditions exclude (10), and also (9).
\[
\begin{array}{ll}
 \beta(F_j)\ge3\alpha(I_j)+3d & j\in O_i,\\
 \beta(F_f)+1-A_0+d\ge3\alpha(I_f)& f\in F_i,\\
 1-\beta(O_j)+d\ge\alpha_j& j\in C .
\end{array}                                                       \tag{11}
\]
For (9) alone one can replace $1-A_0$ in the second line by
$1-A_0+\min_{u\in I_i}\beta(F_u)/3$, taking the extra term zero for empty $I_i$.

**Proof.** Put $g=x(F_i)$, $G=y(I_i)$, $w=y(C)$. Then $G\ge g$ and $3x(O_i)>G+w$ by the score at $i$. Every exit of $C$ misses $i,I_i$ by girth. Averaging the scores on $C$ gives
\[
 1\le\alpha^Ty+3\sum_{j\in O_i\cup F_i}\alpha(I_j)x_j .
\]
But $\beta^TFx<1-(1-A_0)G-\sum_{j\in C}(1-\beta(O_j))y_j$ by (9) or (10). On its left retain the $O_i,F_i$ terms and in (9) also the indicated lower bound times $G/3$ for $I_i$. Use (11) and $3d x(O_i)\ge d(G+w)$. This gives the strict opposite inequality. No sink assumption, saturation or reverse validity enters this argument. In a threshold application require such a certificate on each potential first failing induced support.

**Nearly complete contacts.** Suppose $C$ is a terminal induced directed cycle in $O_i$ of length $l\ge6$, with no exits to the rest of $O_i$. Suppose each predecessor of $i$ sends to at most half of $C$, automatic in a $K_4$-free graph since two consecutive targets give a clique with $i$. Mark any six distinct members such that each $f\in F_i$ receives from at most one marked member. Use $\beta$ uniform on $C$, $\alpha$ uniform on the marks, $d=0$. The first line on the cycle uses $(l-3)/l\ge1/2$, and off it uses terminality. The second uses $1-A_0\ge1/2$, the last uses $1-1/l\ge1/6$. Thus **as many as $l-5$ cycle parents** at one gap label are allowed, with no bound on the reverse contacts there except legality. The marks may depend on the induced support.

**Uniform half-contact version.** If $O_i=C$ and $l\ge6$, take both measures uniform and $d=(l-6)/(3l)$. For $f\in F_i$ write $a_f=|O_f\cap C|, b_f=|I_f\cap C|$, $A_I=\max_{u\in I_i}|O_u\cap C|$. Sufficient upper bounds on $a_f+4b_f$ are
\[
 7l/3-2-A_I\quad\text{for (10)},\qquad
 (8l-4A_I)/3-2\quad\text{for (9)}.                               \tag{12}
\]
Here $\beta(F_u)\ge1-A_I/l$ on predecessors because $C$ cannot hit them. If they are absent the game is already impossible. In particular total contacts $\le l/2$ suffice when $A_I\le l/3-2$ for the threshold or $A_I\le l/2-3/2$ for the game. Higher contact counts are permitted when the direction is favorable.

**Short cycles.** Suppose $O_i=C$ is a cycle of length $l\ge4$ and $v\in I_i$ is a source in the induced $I_i$, with no adjacency to $C$. Take $\beta=e_v$, $\alpha$ uniform on $C$, $d=0$. Then $A_0=0$ and every $f$ may have $\lfloor2l/3\rfloor$ cycle parents if nonadjacent to $v$, and $\lfloor l/3\rfloor$ otherwise. Reverse contacts at $f$ are unrestricted. This reaches two parents on a square and three on a pentagon. The use of an external measure is substantial. For $\beta$ supported on the cycle, summing the first line on $C$ would require $l-3\ge3+3ld$, impossible at four and five.

There is a pentagon variant with $v$ hitting exactly two cycle labels $D$, independent in the underlying cycle, and still a source in $I_i$. Allow two cycle parents at every gap vertex and require at most one at each gap successor of $v$. Take $\alpha$ uniform on the three cycle vertices whose successor misses $D$, and $\beta=e_v,d=0$. The three vertices include $D$. A gap vertex sending to $v$ cannot receive from $D$ by girth, so it receives from at most one of the three. This proves the second line. The first and last follow by the definition of the three vertices and the absence of arcs from $C$ to $v$.

### 3.2 PROVED · A direct apex dual at every cutoff

Let $C\subset O_i$ be any induced cycle of length $l\ge q+1$, without a terminality requirement. Write $A_I$ as above and put
\[
 b_0=1-A_I/l,\qquad
 X=\frac{k}{m_g}\left(1+b_0-\frac{k^2+2}{l}\right),\qquad
 Z=b_0+X/k .
\]
Suppose $X\ge0$ and on every $f$ outside $C\cup I_i\cup\{i\}$,
\[
 |O_f\cap C|+k^2|I_f\cap C|\le l(1+Z-kX[f\in O_i]).             \tag{13}
\]
Then there is no strict game. Use dual $x,z$ of masses $k,1$ uniformly on $C$ and $X,Z$ at $i$. Their two totals are $k+X,1+Z$. The dual tests bound $x_j+(A^Tx)_j+k(Az)_j$ and $z_j+(Az)_j+k(A^Tx)_j$ by these totals. At $i$ the first is tight, the second immediate. On $C$ the expressions are $X+3k/l$ and $kX+(2+k^2)/l$. On predecessors they are at most $k(Z+A_I/l)$ and $Z+A_I/l$. Elsewhere the first is at most $k+X[f\in O_i]$ by orientation and the second is (13), including the apex contribution on its other successors. At three with $O_i=C$ this recovers the direct bound of (12) even for $l=4,5$ if $A_I\le l/2$. In particular for a square with no predecessor contacts the full two-parent case with at most two total contacts is excluded. This argument uses just one apex, regardless of degrees or other neighborhoods.

### 3.3 PROVED · Folding a set with identical exterior predecessors

In a first induced $V$ failure there is no proper nonsingleton set $C$ for which every outsider hits all or none of $C$. In fact take $c\in C$ maximizing $x(O_c\setminus C)=a$, move the whole mass of $C$ to $c$ and delete its other members. Outside residuals are unchanged. The cross-gap cost cannot increase because outside predecessor mass is common and the retained exterior exit mass is largest. Inside $C$ the original cost dominates the induced threshold cost at $(1-qa)_+$, hence is at least $(1-qa)_+^2$ by proper validity. This pays the remaining row exactly. There is no constraint on how differently members send outside.

For clarity, at three on a **$K_4$-free graph** the threshold applications give an all-input theorem if every induced subgraph with a nonempty sinkless outgoing neighborhood has a test (11) or a fold. Here is the other case of the induction. At three a first **radius-one** failure with sinks in each nonempty $O_i$ is impossible. Choose those sinks $\sigma(i)$, holding at actual sinks. Partition into fibers $S_j=\sigma^{-1}(j)$ of masses $p_j$. One fiber means a common sink. Otherwise use the internal radius bounds. Put $m=\|p\|$, $K_f=(1-m^2)/2$, $T_S$ the internal unordered gap mass, $\Delta$ the cross-fiber unordered gap mass and $D_0^2=\|v\|^2+2T_S/3$. The internal minima give $W\le mD_0+M_0$ where $M_0$ sums $x_i$ times the mass of the union of exits outside the fiber from $i$ and its same-fiber successors. Testing the selected heads gives $W\le mD_0+R_0$ with $R_0=\sum x_i x(O_{\sigma i})$. The latter exits are gaps outside the fiber and disjoint from the first union, by the sink rule for every internal candidate. A charged adjacent pair cannot be charged in reverse by girth. Thus $R_0\le2\Delta$ and $M_0+R_0\le K_f+\Delta$. Splitting at $\Delta=K_f/3$ gives $\min(M_0,R_0)^2\le4K_f\Delta/3$, and Cauchy finishes.

This last radius argument works by heredity on acyclic outgoing neighborhoods. For the mixed threshold application assume the graph is $K_4$-free. Then in the no-bad-row case each fiber lies in $I_j\cup\{j\}$, whose outgoing neighborhoods are acyclic by triangle-freeness inside $I_j$ and terminality of $j$. Thus every required internal radius hypothesis holds even if some other induced subgraphs have cyclic neighborhoods. In particular one may use these tests when every cyclic outgoing neighborhood is itself a directed cycle with the required contacts on surviving supports. An exterior witness $v$ that can disappear must be checked again on deletions. The marked-six condition for an intact cycle persists on deletions.

**OPEN.** Neither the short-cycle tests nor the fold admits completely arbitrary partial incidences. The full irregular $K_4$-free class and the general adjacent-intersection sink class remain open.

## 4. Fractional shipments and a collision test in both directions

### 4.1 PROVED · Two quadratic tests with the same stochastic matrix

Let $P$ be any row-stochastic matrix supported on moves of length at most $h$. The following assertions on the nonnegative orthant are sufficient for $D_{q,h}\ge0$. Here $G=x^TFx$, $w=P^Tx$ and $\rho=\|x\|^2$.
\[
 R=G-hx^TPAx\ge0,\qquad h(\|w\|^2-\rho)\le qR .                   \tag{14}
\]
It is enough to check the symmetrized matrices entrywise or give nonnegative plus positive semidefinite decompositions. The first condition is imposed on a quadratic form, so one direction of a pair may make up for the other. For a mass-one input a destination law $w$ works if
$qh(w^TAx)^2\le G(1-\|w\|^2)$ by Cauchy applied to $w^T(Ax+v)$. Holding works when $qG\ge h(1-\rho)$, since $2x^TAx=1-\rho-G$. Otherwise use
\[
 q(G-R)^2\le qG(G-R)\le hG(1-\rho)-qGR\le hG(1-\|w\|^2).
\]
This generalizes the walk calculation to arbitrary fractional paths.

Here is a **direct game** companion. Take $P$ doubly stochastic, without any move support restriction, and require
\[
 hPA\le F\ \text{entrywise},\qquad
 q x^T(hAP-F)x\le q\|x\|^2-2x^TPx-h\|Px\|^2\quad(x\ge0).         \tag{15}
\]
Then there is no strict game. For merely row-stochastic $P$ the conclusion holds with the following right side in (15)
\[
 q\|x\|^2-2x^TPx-h\|Px\|^2+h(\mathbf1^TPx-\mathbf1^Tx)\mathbf1^Tx .
\]
By minimax there is a probability $w$ with $qAw+P^Tw\le\mathbf1$ unless some probability $x$ has $qA^Tx+Px>\mathbf1$. In the latter case pair with $x$ and $Px$ respectively. The first pairing gives $qG<h-q\rho+2x^TPx$, and the second gives $qh x^TAPx\ge h(\mathbf1^TPx-\|Px\|^2)$. Subtracting contradicts the stated bound. For the resulting $w$ put $a=P^Tw$. Then $Fw\ge h A^Ta$ and $qAw+a\le\mathbf1$. Pairing $Au+t>T\mathbf1$ with $a$ gives
\[
 T<a^Tt+w^TFu/h\le a^Tt+q w^TA^Tt\le T,
\]
using the identity after (2).

In particular **both** (14) and (15) follow if $P$ is doubly stochastic and $hPA,hAP\le F$. Jensen gives the two norm contractions and $x^TPx\le\rho$. Only the first entrywise domination is needed for (14). For (15) with doubly stochastic $P$ the permitted error on the right equals $\|x-Px\|^2+(h+1)(\|x\|^2-\|Px\|^2)$.

**An unrestricted-order application.** Take a directed Hamilton cycle on $N>q$ labels with arbitrary additional legal arcs. Suppose in the cyclic ordering each outgoing set and each incoming set has its members mutually spaced by at least $h+1$ in cyclic distance. Average the next $1,\ldots,h$ shifts to obtain $P$. In $hPA$ the tails in a window cannot hit a common head or a head already hit by its start. In $hAP$ the translated heads of a row cannot coincide or meet the original row. Self and backward hits are forbidden by girth. This proves both tests. One can place **any** legal graph on anchors of the cycle spaced at least $q$ positions apart, with no other chords. Paths leaving an anchor along the cycle must spend at least $q$ steps before the next anchor, proving legality, and the spacings hold even with the unit cycle steps. Thus unboundedly many paths of different short lengths can meet, and the anchors may even carry sinkless neighborhoods. Choosing acyclic anchor neighborhoods gives acyclic outgoing neighborhoods throughout. No reverse threshold proof is needed.

### 4.2 KILLED · Even optimizing the ordinary local-sink selector can fail

Fix any $q\ge5$ and $N=\lfloor q/2\rfloor+1$. Take a cycle $a_j\to b_j\to a_{j+1}$ with indices modulo $N$, add $i\to a_j$ for every $j$, and a path of length $q$ from $b_0$ back to $i$ with fresh internal vertices. This is strong, legal and all outgoing sets are independent. For **every** selector of a sink in each outgoing row, $\sigma i=a_j$ and $\sigma^2 i=b_j$ for some $j$. Then $O_{\sigma^2 i}$ meets $O_i$ at $a_{j+1}$. Take $x$ half at $i$, half at $a_{j+1}$. Its gap mass vanishes. The proposed average of pushes at times $1,\ldots,h$ pays at least $1/(4h)$ at price zero, whereas shipping both inputs to $a_{j+1}$ costs zero. Thus neither the unmodified average nor a proof that merely adds a collision bound to its disjoint-window assertion can be universal. The witness input depends on the selector.

### 4.3 KILLED · Every fixed stochastic matrix in (14), even on path neighborhoods

Here is a stronger obstruction with a **single** zero-gap input for the power average and a separate universal obstruction to the first sign of (14). For any $q\ge5$ take
\[
 a_0\to a_1\to\cdots\to a_{q-1}\to b\to a_0,\qquad
 b\to c_1\to\cdots\to c_{q-1}\to i .
\]
Add $i\to a_j$ for all $j$ and $c_j\to a_0$ for all $j$. There are no other arcs. It is strong. Every cycle passes through $b$ and returns via the $a$-path. The direct return from $b$ through $a_0$ has length $q+1$, a detour to $a_0$ is longer, and the path to $i$ already takes $q$ steps. Every outgoing neighborhood is an induced path, allowing singletons. At $i$ it is the entire $a$-path. At $b$ and the $c$'s it consists of two labels joined toward $a_0$.

Thus $\sigma i=a_{q-1},\sigma^2 i=b$ are forced. At $x=(e_i+e_{a_0})/2$ the power average pays at least $1/(4h)$ although the gap mass is zero and shipping both to $a_0$ costs zero.

Now suppose a fixed row-stochastic $P$ passes $x^T(hPA-F)x\le0$ for every $x\ge0$, even with **unrestricted** destinations. Testing unit vectors and sums on adjacent pairs forces $(PA)_{ij}=0$ whenever $j\notin F_i$, since $PA$ is nonnegative. Every destination of row $i$ must therefore have its entire outgoing set in $F_i$. Only $a_{q-1}$ qualifies. Consequently $(PA)_{ib}=1$. On $e_i+e_b$ the required inequality gives $h\le2$, impossible. The same example kills the entrywise hypothesis in (15). This leaves input-dependent choices open even on this family.

**Even the actual price-zero bound cannot be proved by one fixed shipment.** Suppose only $(x^TPAx)^2\le x^TFx/(qh)$ for all probabilities. The same zero-gap tests force the identical row at $i$. At $(e_i+e_b)/2$ the shipment costs at least $1/4$, so $qh\le8$ would be necessary. In fact $qh\ge15$. This obstruction is independent of the choice of a sufficient quadratic majorant.

There is also a distinct obstruction to assuming norm contraction. Take $m$ independent labels pointing to a common next label on a directed cycle of layers of length $q+1$, all other layers singleton and all consecutive joins complete. With inputs uniform on the $m$ labels the push average has squared norm $1/h$, versus $1/m$ initially. This increase can be arbitrarily large in ratio. The remaining gaps in (14) matter.

**OPEN.** The failure of the prescribed push does not refute the radius inequality. I do not derive (14) or (15) from acyclic $O_i$ alone. In particular the all-$q$ acyclic-neighborhood threshold and the one-sided local-sink game implication are unresolved.

## 5. One slack · Exact endpoint and a better lift

Suppose a covering failure exists. Take the least order and minimize $Q$ over covers on all legal graphs of that order. The unit diagonal and nonnegative entries give compact sublevels on the orthant. The minimizer $z$ is positive by deletion, and the graph is strong by restriction to a terminal component. Assume
\[
 Bz=\mathbf1+t e_i,\quad t>0,\qquad Lz=B^T\mu,\quad
 \mu\ge0,\quad\mu_i=0,\quad m=Q(z)=\sum\mu=1-\delta<1.
\]
Here $t$ is a scalar. $B$ is invertible by reduction modulo $q$. The signs follow by varying the slack coordinates, and pairing gives the mass identity. Write $Z=\sum z$, $D=Z-1$, $X=z_i$, $\gamma=qZ-1$. Then
\[
 2Xt=(qZ+h)D+h\delta,\qquad B^T(z+h\mu)=\gamma\mathbf1-t e_i .   \tag{16}
\]
These follow from $hL=qJ-B-B^T$.

We treat the packing branch $Z>1$. Here $qX<1$ by a tight predecessor. For context, if the all-tight cost $Q(B^{-1}\mathbf1)$ is at least one, both probability packing sets $Bw\le\mathbf1$ and $B^T\eta\le\mathbf1$ are nonempty. Otherwise separation gives a strict CH witness in one direction, necessarily full-support by proper covering validity. The inverse argument of §2 then gives a positive equalizer of mass below one, with all-tight cost below one in both directions since equalizer totals agree. Pairing with $\eta$ gives $D\ge t\eta_i$. Equality $D=0$ would force $B^T\eta=\mathbf1,\eta_i=0$, impossible modulo $q$. If the all-tight cost is below one, the line segment to that equalizer stays below one by stationarity and the quadratic formula, hence cannot hit a first input zero. This gives a pure CH failure. The following endpoint theorem does not assume a sign of the deletion equalizer.

### 5.1 PROVED · What the discrete test says exactly

For $0<d<1$ suppose $\mu\le(q-kd)z$. Use in (2)
\[
 u=a z,\quad v=z+h\mu,\quad a=k-hd,\quad
 F_0=k\delta-(h+Z)d,\qquad R_0=kZd-\delta.
\]
The comparison signs follow by substitution. At zero reciprocals the margins are $F_0\mathbf1+a t e_i$ and $R_0\mathbf1-t e_i$ by (16). For $F_0,R_0>0$ all other cells can be made large. Put
\[
 x=t/X,\quad F'=F_0/X,\quad R'=R_0/X,\qquad
 l=\frac{x-R'}{k(1-d)},\qquad U=\frac{F'+a x}{k(1-d)} .
\]
The scalar test is exactly $l<E<U$ for $E=0$ or $E=1/(1+qj)$, $j\ge0$. For a specified $E$ some $d$ works iff
\[
 \max\left\{\frac{\delta}{kZ},\frac{t+\delta-kEX}{k(Z-EX)}\right\}
 <
 \min\left\{1,\frac{k\delta}{h+Z},\frac{q-\max_j\mu_j/z_j}{k},
             \frac{k\delta+kt-kEX}{h+Z+ht-kEX}\right\}.            \tag{17}
\]
Both denominators involving $E$ are positive. The weak ratio endpoint may be moved left by strictness. For fixed admissible $d$,
\[
 F'+R'>qh d,\qquad U>kl\quad(0\le l<1).                         \tag{18}
\]
Indeed $F_0+R_0=h[\delta+Dd]>hd$, and $U-kl=(F'+aR')/[k(1-d)]-hd l$. Consequently $l<1/(q+1)$ always works. For $l\le0$ use zero or a sufficiently small reciprocal. Otherwise the smallest reciprocal strictly above $l$ is at most $kl$, since successive size ratios starting at $1+q$ are at most $k$. For $1/(q+1)\le l<1$ one needs $U>1$. No reciprocal works at $l\ge1$.

There is no need to enumerate $j$ when optimizing $d$. Write $d_-=\delta/(kZ)$ and $d_+=\min(1,k\delta/(h+Z),(q-\max_j\mu_j/z_j)/k)$. Require $d_-<d_+$. Then either (17) holds for $E=1$ or one needs exactly
\[
 t<kX/(q+1)+k[Z-X/(q+1)]d_+-\delta .
\]
Indeed this is the strict $l<1/(q+1)$ test at the upper endpoint after clearing denominators, with positive slope. In particular when $t\ge X$ the single choice $E=1$ works as soon as $t<kX+k(Z-X)d_+-\delta$, because $a=k(1-d)+d$ gives $U>1$. The discrete hole can only matter for $t<X$.

### 5.2 PROVED · The exact arbitrary-cell cutoff

With the same fixed totals, and $F_0,R_0>0$, **some legal internal cell at $i$ works iff**
\[
                   t<k(1-d)X+R_0 .                              \tag{19}
\]
All other cells may remain large intervals. This equivalence permits nonuniform internal inputs. It is for complete external joins with the prescribed totals.

For sufficiency it remains to treat $1/(q+1)\le l<1$. The local masses of the original game inputs are $dX/q,(q-kd)X/q$. Put just $rX$ of the second mass at an earlier singleton, with all remaining masses uniformly on a large tight interval receiving from that singleton. Pick
\[
 \frac{1+x-R'}q<r<\min\left\{\frac{q-kd}q,\frac{F'+a x}{k}\right\}. \tag{20}
\]
The first upper bound is exactly the cutoff. For the second,
\[
 qF'+(qa-k)x+kR'
 \ \ge\ q(F'+R')+\frac{k(1-d)[1+qh(1-d)]}{q+1}>k .
\]
In the final step replace $q(F'+R')$ by $q^2 h d$. The resulting function is nondecreasing on $[0,1]$ since $q^2h(q+1)\ge k(1+2qh)$, and at zero it is $k^3/(q+1)\ge k$.

In units of $X$ the required internal scaled contributions are greater than $a-F'-a x$ and $1+x-R'$. At the earlier label they are $q(a-kr)$ and $qr$. On the lower interval they tend to $a-kr$ and $1+kr$. The first margin follows from (20) and nonnegative remaining $u$ mass. The second follows from $qr>1+x-R'$ and $r<1$. Strict inequalities give a finite size.

**Necessity.** First $d<\delta<q/(2k)$. In fact
$t=\gamma-kX-qz(I_i\cup F_i)$, so (16) yields
\[
 h\delta\le2kX(1-X)-2qXz(I_i\cup F_i).
\]
The bound $X<1/q$ suffices at $q\ge4$, since $2k^2/(hq^2)<q/(2k)$. At three if $\delta\ge3/4$, deleting any label $j$ gives $(1-3z_j)_+^2\le m$ by proper validity and threshold scaling. Hence $3z_j\ge1/2$ and a predecessor gives $\delta\le4X(1-X)-X\le5/9$, impossible.

The local second input has mass $P_c=(1-kd/q)X>X/2$, and the local $v$ has mass $X$. If (19) fails, every internal label $j$ must have $v(I_j)+p_j>P_c$ by the reverse score, using internal sets only. Every label must have a predecessor $b$. The sets $\{b\}\cup I_b$ and $\{j\}\cup O_j$ are disjoint by orientation and triangle exclusion. The first has $v$-mass above $P_c$, whence $v(O_j)+v_j<X-P_c<P_c<v(I_j)+v_j$. Pairing $A^Tv>Av$ with $v$ contradicts transposition. This proves necessity without any internal CH hypothesis.

### 5.3 PROVED · Redistributing mass removes the ratio budget in $d$

The following sufficient condition is stronger in a different direction. Write $C_I=qz(I_i)-\mu(I_i)$. A strict game on a finite legal lift follows if
\[
 \boxed{\quad \mu<qz,\qquad t<kX+qh\min\{\delta,C_I\}.\quad}      \tag{21}
\]
In particular every $t\le kX$ qualifies under the displayed coordinate sign. No lower bound on $q-\max\mu_j/z_j$ is needed.

Take $d>0$ arbitrarily small. Add $\Delta\ge0$ to $v$ off $i$ with $\Delta_j\le h[(q-kd)z_j-\mu_j]$. This preserves comparison. Choose total $\alpha=(h/k)F_0-d^2$, filling predecessors first. This is possible since the available sum tends to $h[q(Z-X)-m]>h\delta$. Thus $\Delta(I_i)\to h\min(\delta,C_I)$. The new common margins at zero reciprocals are
\[
 F_1=F_0-(k/h)\alpha,\qquad R_1=R_0+\alpha/h ,
\]
with the additional nonnegative reverse vector $B^T\Delta$. Both are positive for small $d$ since $F_1=kd^2/h$ and $R_1=d(kZ-(h+Z)/k)-d^2/h$. At $i$ use $F'=F_1/X$, $R'=(R_1+q\Delta(I_i))/X$. We still have (18), since
$F_1+R_1=h[\delta+Dd]-\alpha>hd$.
By (21), $l<1$ for all sufficiently small $d$, so the sufficiency proof applies intact. The other reciprocals are taken sufficiently small **after** this choice.

### 5.4 PROVED · A simultaneous linear test for arbitrary slack support

In fact let $z>0$, $s=Bz-\mathbf1\ge0$, $Lz=B^T\mu$, $\mu\ge0$, $s_j\mu_j=0$, $Z\ge1$ and $\delta=1-\sum\mu_j>0$. Put $S=\{i:s_i>0\}$ and $J_0=\bar S$. Assume $\mu<qz$. A sufficient test is the following **single linear feasibility problem** once the support is fixed:
\[
 0\le \xi\le qz-\mu,\quad \xi_S=0,\quad \sum\xi=\delta,\qquad
             s_i<kz_i+qh\,\xi(I_i)\quad (i\in S).                 \tag{21a}
\]
Indeed each $i\in S$ has a tight predecessor since $(Lz)_i>0$ and $\mu_i=0$, so $qz_i<1$. Feasibility implies $qz(J_0)\ge1$. The total room on $J_0$ for $\Delta/h$ is
$qz(J_0)-1+\delta-kd z(J_0)$, exceeding $\alpha/h=\delta-(h+Z)d/k-d^2/h$ for small $d>0$. At equality $qz(J_0)=1$ use $(h+Z)/k\ge1>k/q$. Clip $\xi$ to the new coordinate bounds and add or remove the vanishing difference to achieve the required total. Thus one can take $\Delta/h\to\xi$ supported on $J_0$. Formula (16) for the reverse scores holds with $s$ in place of $t e_i$. The common margins are those of §5.3, and each positive slack has its own reverse improvement $q\Delta(I_i)$. Apply (18)–(20) independently in every slack cell. Complete joins use only the unchanged totals, so all these choices work simultaneously. If $S$ is a singleton, maximizing the predecessor gain recovers (21).

**Signed changes remove the original price-ratio assumption.** Drop $\mu<qz$ altogether. It suffices to find a probability $\pi$ with
\[
 \pi_S=0,\qquad \pi<qz,\qquad B^T\pi\ge Lz,\qquad
 s_i<kz_i+qh\,(\pi-\mu)(I_i)\quad(i\in S).                       \tag{21b}
\]
Indeed $\xi=\pi-\mu$ now has sum $\delta$ but may be signed. Take $\Delta=(\alpha/\delta)\xi$. Then $B^T\Delta\ge0$ by the third test. For small $d>0$, $\mu+\Delta/h$ is a convex combination of $\mu,\pi$ tending to $\pi$, hence nonnegative and strictly below $(q-kd)z$. This gives both comparison signs, the same positive common margins, and the strict cutoffs on $S$. This argument uses the gain on the **closed** reverse scores and permits some prices initially above their input caps. The new probability need not solve the stationary equations itself.

**OPEN.** Under universal game exclusion any such singleton must have some $\mu_j\ge qz_j$ or $t\ge kX+qh\min(\delta,C_I)$, and must also defeat (21b). Neither a feasible signed adjustment nor a bound strict enough on $t$ follows here from the KKT signs. The upper obstruction in (19) only applies before changing the aggregate vectors.

## 6. PROVED · Comparisons independent of game exclusion

Continue at a global singleton minimum with all-tight cost at least one. Write $U=B^{-1}$, $e=Ue_i$, $C=e^TLe>0$, $R=\sqrt{\delta/C}$. Positivity of $C$ follows from nonnegative curvature and nonsingularity modulo $q/\gcd(q,h)>1$ of the diagonal entry of $U^TLU$ (all three factors reduce to the identity there). On $y=z+r e$ put $x=y_i$, $s=t+r$. The cost is $m+Cr^2$. We have $R\le t$ and both $r=\pm R$ are feasible, since a first input zero earlier contradicts proper validity.

Let $H$ delete $i$, $V=B_H^{-1}$, $p=V\mathbf1$, $P_H=\sum p$, $\beta=1/U_{ii}$, $b=t-\beta X$. Here $U_{ii}$ is a unit modulo $q$. At $x=0$ the line reaches the possibly signed vector $(p,0)$, with its zero at $i$. Put $c=C\beta^2$. Then
\[
 y_H=p-qxV\mathbf1_{I_i},\quad s=b+\beta x,\quad
 \Delta=cX^2=\delta+(P_H-1)(qP_H+h)/h .
\]
In particular $\Delta\ge\delta$ since both endpoints are nonnegative, so $P_H\ge1$ or $P_H\le-h/q$. Equality at the negative endpoint would give nonnegative $p$ of negative mass.

### 6.1 A comparison at every point of the protected interval

For $x>0$ set $\rho=1-X/x$, $f(a)=2u(1-u)$ with $u=\min(a,1/2)$. The component of
\[
            f((t-\rho b)/X)>c\rho^2                              \tag{22}
\]
containing zero gives feasible line points through its closure. Its upper endpoint is at most $1-qX$. Indeed the slack is positive in the open interval. At a first old zero delete that label and split $i$ into a transitive pair with earlier mass $\min(s,x/2)$. Both rows stay covered and the saving $x^2 f(s/x)$ exceeds the cost increase. A tight predecessor forces $qx<1$ before any zero. The formula $(1-\rho)y=z-\rho(p,0)$ gives the endpoint signs.

The following inequality retains the identity of the erased label and the incidences it loses. Use **any** feasible line point, including (22) and both deficit endpoints, and fix $j\ne i$. Write
\[
 w=y_j,\quad S=x+w,\quad a=[i\to j],\quad
 N=I_j\setminus(I_i\cup\{i\}),\quad
 c_1=y(N),\quad d_1=y(I_i\setminus(I_j\cup\{j\})).
\]
When $R_1=(x-s+qwa)_+\le S$, let $v=\min(S/2,S-R_1)$. Necessarily
\[
\begin{split}
 J_j(r)={}&Cr^2+2xw-2v(S-v)\\
          &+\frac{2w}{h}[-kx-w-s+qSa-q(d_1-c_1)]\\
 \ge{}& -m[1-(1-qw[N\ne\varnothing])_+^2].                        \tag{23}
\end{split}
\]
Moreover, if $y'$ denotes the new vector below, one can replace the right side by $-2u^TL'y'-Q'(u)$ for **any** $u\ge0$ with $B'u\ge qw\mathbf1_N$. Thus one may take the larger of these lower bounds. All terms with the simple correction $u=qw\mathbf1_N$ are piecewise quadratic on the line.

Delete $j$, replace $i$ by a transitive pair of masses $v,S-v$ and identical remaining exterior incidences. The later mass suffices by $R_1$. The only possible deficits are at $N$, each at most $qw$. The change in diagonal cost is $2xw-2v(S-v)$. Outside the two labels the new gap mass seen by the moved $w$ minus the old one, also subtracting $x$ for a lost internal gap if present, is
\[
 (x-w-s)/q-x[j\to i]+wa+c_1-d_1-x[i\text{ and }j\text{ are gaps}].
\]
This gives exactly (23) by comparing to $m$ at the reduced threshold, or by restoring coverage using $u$. At $r=\pm R$ its first term is exactly $\delta$, with the sign of $e$ retained everywhere else.

**Structural exclusion.** Every $j\in I_i\cup F_i$ must have a predecessor outside $I_i\cup\{i\}$. Otherwise take $r=0$, earlier mass $w$, later $X$ (the optimized choice can only help). The diagonal change is zero and the bracket is strictly negative. In particular each $j\to i$ has a predecessor in $F_i$ by triangle exclusion. This applies to either sign of $P_H$.

### 6.2 A corrected deletion that is feasible even with negative mass

For $j\in H,d\ge0$ on $H$ let
\[
 a=V(e_j+d),\quad w=a-e_j,\quad
 g=p_j-p^TL_Ha,\qquad K_*=a^TL_Ha-2w_j .
\]
For $\epsilon\ge0$ with $p+\epsilon w\ge0$ the following **strengthened** earlier-duplicate test holds:
\[
 \Delta-2g\epsilon+K_*\epsilon^2\ \ge\
 \tfrac12(\epsilon-p_j-\epsilon w_j)_+^2 .                         \tag{24}
\]
An old zero other than $j$ adds $\delta$ to the right. Indeed the old aggregate is $p+\epsilon a$ with closed scores $\mathbf1+\epsilon(e_j+d)$. Split label $j$ into an earlier duplicate and a later one. Earlier mass $\epsilon$ would cost the left side above $m$, since splitting saves $2\epsilon(p_j+\epsilon w_j)$. Moving the earlier mass down to half the aggregate whenever it exceeds half preserves coverage and saves precisely the extra square. If another old label is zero it may still be deleted. With no rebalancing an old zero at $j$ also permits deletion and the original left side must be at least $\delta$. For $K_*>0$ and feasible $\epsilon=g/K_*$ this sharpens the test $g^2\le K_*\Delta$ by $K_*/2$ times the displayed squared positive part. Breakpoints and stationary points suffice to minimize the piecewise quadratics.

The signed equalizer can make a proposed ray empty. There is a choice guaranteed to be interior at $\epsilon=X$ whenever $I_i\subseteq I_j$ on $H$. Take $d=q\mathbf1_{(I_j\cap H)\setminus I_i}$. Then $w=-qV\mathbf1_{I_i}$ and $p+Xw=z_H>0$ regardless of $P_H$. Thus (24) and its nearby variations apply even for $P_H<-h/q$. In particular
\[
 \mu_j+q\mu(I_j\setminus I_i)\ \ge\
 z_j-X+(q/h)X[j\in F_i]+\frac{(X-z_j)_+^2}{4X}.                 \tag{25}
\]
To see this directly, move $X$ from $i$ to $j$ in the original cost, using $Lz=B^T\mu$, and subtract the optimal split saving $2Xz_j+(X-z_j)_+^2/2$. If equality holds, the difference of the two sides of (24) must also have derivative zero at $X$. This is an additional exclusion at equality.

### 6.3 A reverse comparison without deleting a label

Put $v=z+h\mu$. Then $B^Tv=\gamma\mathbf1-t e_i$, $Lv=q m\mathbf1-B\mu$ and
$Q(v)=m\gamma^2-2qmXt$. The last identity follows by substituting $\sum v=Z+hm$ and (16) into $hQ(v)=q(\sum v)^2-2\gamma\sum v+2Xt$. For every signed $r$ with $v+tr\ge0,B^Tr\ge e_i$ compare the reversed cover at threshold $\gamma$ to $m$. This gives
\[
 2(qm\mathbf1-B\mu)^Tr+tQ(r)\ge2qmX .
\]
In particular every $j\to i$ satisfies
$\mu(O_j)+\mu_j/q\le m(1-qX)+t/(2q^2)$ by $r=e_j/q$. The diagonal price in this bound is essential to the exact expansion.

**OPEN.** These exclusions are unconditional at the specified minimum. The protected interval, two signed endpoints and corrected rays can be intersected. Neither entire outer range of $P_H$ has been eliminated.

## 7. Linear conditioning

Normalize the threshold to one. A column means
\[
 0\le t\le\mathbf1,\quad y\ge0,\quad Y=\sum y_i\le1,\quad
 s=Bt-\mathbf1\ge0,\qquad Lt=B^Ty.                              \tag{26}
\]
It is strict if $Y<1$. Dropping the upper caps on $t$ gives the uncapped system. At a covering minimum the first variations impose $s_i y_i=0$. One original round tests each zero face of each pair on the same starting system. If a face is empty it forces the other partner to zero. Impose all implications simultaneously. A full split instead intersects the convex hulls of the two faces for every pair, retaining all side constraints in each summand. An original-round exclusion also excludes a full-split survivor.

### 7.1 PROVED · Independent packing tests for different suppliers

For any $\nu,\pi$ with $\sum\pi=1$ put $C=L\nu-B^T\pi$, $d=B\nu-\mathbf1$. Direct substitution gives
\[
 Y-1=\pi^Ts+C^Tt-d^Ty.                                           \tag{27}
\]
The identity allows signed measures. For probabilities $\nu,\phi$ take $\pi=(k\phi-\nu)/h$. Then
\[
 h(Y-1)=(k\phi-\nu)^Ts+(\mathbf1-B\nu)^T(t+hy)
                         +k(\mathbf1-B^T\phi)^Tt.                 \tag{28}
\]
Thus forward and reverse packings $B\nu,B^T\phi\le\mathbf1$ need only the **one-sided** comparison $\nu\le k\phi$ to exclude every strict column. More generally it suffices that $B\nu\le\mathbf1$, $B\nu+kB^T\phi\le q\mathbf1$ and $\nu\le k\phi$. With nonempty packing sets a strict column always gives the separating functional
$\min_\nu \nu^Ts-k\max_\phi\phi^Ts\ge h(1-Y)$ on those sets.

For a one-round version allow the main measures to have $B\nu>1$ on a set $D$ while keeping the latter two tests. For each $i\in D$ choose **fresh** probability measures $\nu^i,\phi^i$ with
\[
 B\nu^i\le\mathbf1,\quad B\nu^i+kB^T\phi^i<q\mathbf1,\quad
 \nu^i_j\le k\phi^i_j\quad(j\ne i).                               \tag{29}
\]
On $s_i=0$, (27) has strictly positive right side since $hC=q\mathbf1-B\nu^i-kB^T\phi^i>0$ and $t\ne0$. All $y_i=0$ for $i\in D$ follow together. The main measures in (27) now exclude strictness. No proximity or common correction direction for the individual tests is required.

### 7.2 PROVED · A shift, multiple layers and heterogeneous substitutions

Start with probabilities $\nu,\pi$. If $\xi\ge0$ satisfies $B\xi\ge B\nu-\mathbf1$ and $L\xi\le L\nu-B^T\pi$, use $\nu'=\nu-\xi$ in (27). This gives a zero-round exclusion. For example $\xi$ may be any fractional cover of the excess rows with $(q/h)\sum\xi\le\min C$, since every entry of $L$ is at most $q/h$.

Take a core of $m=qD+2$ vertices with both internal degrees at most $D\ge1$, with no regularity or interval condition. Use the uniform probability on the core for both measures. Allow any number of exterior layers and arbitrary legal arcs among them. Suppose each exterior label either

* sends to at most $D+1$ core labels and receives from none, with a common target $j$ for those with $D+1$ exits, or
* has no core exits and receives from at most one core label.

The uniform measure is strictly packed on the core. On the core $C\ge q/(hm)$ by the two degree bounds. Off it $C=(q/h)(1-o-kp)$ where $o,p$ are core exit and predecessor fractions, giving $C\ge1/m$. Only the $D+1$ suppliers can have positive excess, equal to $h/m$. Choose $\xi=h e_j/(qm)$, or zero if there is no excess. Then $L\xi\le\mathbf1/m$, $B\xi$ pays every excess and $\nu'\ge0$. This includes the full earlier common-target supplier family, even with interacting suppliers.

It gives **direct game exclusion** too. With $u=\nu'$ and $U=\sum u$, the two dual tests for $(u,u)$ bound $(Bu+kB^Tu)/q$ and $(kBu+B^Tu)/q$ by $U$. On the core both are at most $1-1/m<U$, and off it at most $k/q<U$. These proofs do not impose caps on columns.

For heterogeneous substitutions it suffices in each inner graph to have probabilities $w,\psi$ with
\[
 Bw\le\mathbf1,\qquad Lw\ge\mathbf1,\qquad B^T\psi\le\mathbf1.    \tag{30}
\]
A probability packed both ways suffices, by $hL=qJ-B-B^T$. Sum input and price within cells to $T,Y'$ and set $S=B_0T-\mathbf1$, $E=L_0T-B_0^TY'$ on the quotient. Averaging covering rows with $\psi$ gives $S\ge0$. Averaging stationarity with $w$ gives
$E_i=(\mathbf1-Lw)^Tt_i-(\mathbf1-Bw)^Ty_i\le0$, using block restrictions. The quotient right side of (27) must therefore be corrected by $-\nu^TE\ge0$ for nonnegative testing $\nu$. This proves persistence of the zero-round tests with nonnegative measures. For (29) strengthen the strict difference $q\mathbf1-B\nu^i-kB^T\phi^i$ to be strictly larger than $(\nu_i^i-k\phi_i^i)_+e_i$. Now $S_i\le T_i$ is already impossible. The exterior contribution $1+S_i-T_i$ exceeds one, forcing every individual slack in that cell positive on the original system. One round suffices. The hypotheses (30) compose by multiplying probabilities and using the constant cross-cell terms. The direct game assertion above persists with doubly packed inner laws by multiplying $u$ by them in each cell, since the inner closed contributions are bounded by the cell totals.

### 7.3 KILLED · The exact three-pair threshold is crossed on legal graphs

Put $U=B^{-1}, T=U^TLU$. Then $y=T(\mathbf1+s)$. After imposing $y_J=0$ eliminate $s_J$, using
$\widehat T=T-T[:,J]T[J,J]^{-1}T[J,:]$.
Retain all side constraints, including eliminated slack signs. Set $s_K=0$ as specified. The intercept sum at remaining slacks zero is $Y^0=\mathbf1^T\widehat T\mathbf1$ and need not be feasible. In a triple with positive definite principal block normalize the diagonal to one by positive congruence. Order the entries $12,23,13$ as $a,b,-c$, all $a,b,c>0$. The Turn 33 full-split necessary test for a noncomplementary survivor with exactly three pairs is
\[
                   a^2+b^2+ab+abc+c>1 .                          \tag{31}
\]
**Why (31) is necessary.** Ignore side constraints and minimize the strictly convex quadratic with this Hessian and the partner intercept on the nonnegative orthant. Its unique solution is complementary. At any complementary choice, before rescaling every solved slack is $-1$ and each opposite free price is $1$ modulo $q/\gcd(q,h)$, since $T$ reduces to $I$. Thus the opposite partners at the solution are strictly positive. Use the partners zero there as coordinates $w$, pivoting on the set $J'$ of positive slacks. If the ordered Hessian blocks are $D,E,E^T,H_0$, the opposite partners become $c_0+Pw$ with $c_0>0$ and
\[
 P=\begin{pmatrix}D^{-1}&-D^{-1}E\\ E^TD^{-1}&H_0-E^TD^{-1}E\end{pmatrix}.
\]
Replace the positive off-diagonals of $P$ by zero to get $N$. In the split hull at $i$, $(Nw)_i<0$ whenever $w_i>0$. On the zero-coordinate face the row is nonpositive, and the opposite face, needed with positive weight, gives at most $-c_{0i}$. The principal minors of orders one and two are positive by the positive definite diagonal blocks and opposite cross signs. Thus any nonzero support requires all three negative-entry rows strongly connected. Otherwise a terminal component of size at most two would have nonnegative inverse and strictly negative output. Also $\det N<0$ since its adjugate is entrywise nonnegative with positive diagonal by expansion.

With the stated signs, no pivot links only the two outer indices, a single outer pivot leaves the middle row without a negative exit, a middle pivot leaves no exit from the outer pair to the middle, and pivoting both outers leaves none from the middle. For the remaining choices put $D_0=1-a^2-b^2-c^2-2abc$, $z_0=a^2+b^2+abc-1<0$. For the full pivot $\det(D_0N)=(z_0-ab-c)(z_0+ab+c)$ by expansion. At the pivot on $12$ the scaled rows of $(1-a^2)N$ are $(1,-a,0),(-a,1,-b-ac),(-c-ab,0,D_0)$. Their determinant is the preceding product minus $b(b+ac)z_0$, strictly larger. Interchange $a,b$ for $23$. Hence the product must be negative, exactly (31).

We test the scalar itself and independently certify actual round failure or survival. This avoids relying on sufficiency. Put $A=a^2,B'=b^2,H=c^2,G=abc$, all rational because the diagonal factors pair off. Positive definiteness is checked by positive diagonals and $A+B'+H+2G<1$, which also gives the two-index minors. Then (31) is exactly
$AB'+H+2G>(1-A-B'-G)^2$.
The lab compares maxima by rational sign tests on differences of two square roots.

Masks are zero-based integers with bit $j$ for an exit to $j$. At three take seed $(64,65,11,19,35,7,128,60)$, replacing one or two labels by directed squares with complete joins and keeping the other labels singleton. All 36 have $Y^0=2576/1681>1$ without assignments and have strict columns. The 2,652 mixed SPD triples include 88 crossings on 28 graphs. Restricting to triples with all six **separately strict** zero faces gives 560 triples on the earlier 30 graphs and **no crossing**. In each of the 36, all slack-zero faces in the cell of seed label 1 are impossible, and setting its prices to zero excludes strictness.

The following family does cross with the six faces. Use masks
~~~
64 65 779 275 35 7 128 828 19 b
~~~
where $b$ is the final mask. The displayed score intervals have exact rational endpoints.

| $b$ | $J$ | $K$ | ordered triple | $Y^0$ | determinant before scaling | score interval |
|---|---|---|---|---:|---:|---|
|283|9|empty|2,0,8|60696024/39075209|272701/312601672|(1.326,1.328)|
|273|9|empty|4,0,8|44266929/23332739|26230663/46665478|(1.004,1.005)|
|275|3,9|0,4,5,7,8|1,6,2|684419/447709|305983/71633440|(1.179,1.181)|

All three have a strict column with every input and all six partners positive. For 283 the six individual deficits in triple order, slack-zero then price-zero, are
\[
 3055/967029,\ 7903/783915,\ 113/10893,\ 113/10893,\
 3445/390439,\ 113/10893 .
\]
For 275 exactly three pairs remain. Its isolated intercept plus the first block column divided by two is $(0,4,1)^T/16$, exhibiting a complementary solution to the isolated equations. **In all three graphs $s_1=0$ is impossible and $y_1=0$ rules out strictness already before assignments.** The first original round and hence the full split suffice.

The adversarial search toggles each single arc incident to 9 starting from 275, includes the starting graph, and retains strong legal graphs. Seven of nine are strict, all killed by this same original pair. Among the four charts $J\subseteq\{3,9\}$ per strict graph, 27 have $Y^0>1$ and a strict column. With $K$ empty there are 375 mixed SPD triples, 91 crossings. Fifteen have six individually strict faces and nine of those cross. The maximum among those fifteen is 283 as displayed. For each crossing set every remaining slack outside the triple and $J$ to zero. Just one remains strict, the displayed 275 case. The counts concern labeled charts and the specified assignments only. **OPEN.** No legal second-round example or universal termination proof follows.

## 8. Exact replay and scope

Run in this directory.

~~~sh
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn36_trackA_lab.py
~~~

The [lab](dag_turn36_trackA_lab.py) uses earlier constructors and certificate routines read-only. Its final replay exited **0**. The conditioning search reconstructs rays over the rationals and substitutes them into every equation and inequality, with positive scaling coordinate. An impossible homogeneous system is certified by nonnegative multiples of its inequalities plus signed multiples of its equations giving a strictly negative row on the nonnegative coordinates. To exclude a strict deficit it suffices that this row be bounded above by a negative multiple of the deficit functional. Floating solves select candidate rays or multipliers only. The score comparisons, determinants and chart tests use exact arithmetic. The printed rays are ordered as threshold, inputs, prices.

Three types of checks should be distinguished.

* **Graph certificates.** The lab checks both cyclic score formulas, the mixed transitive-pair dual, every selector in the displayed strong obstruction at $q=5,6,7,8,11$, both window matrices on irregular anchored graphs, and the weighted contact constraints. It checks both possibilities for an arc from the apex in (13) on the sampled exterior types. It also reconstructs 66 individual replacements from two nonfailing stationary controls, including both feasible ends of each line. Their minima exceed one, so these are checks of the changes of cost and coverage. They cannot establish feasibility of a deficient stationary minimum.
* **Algebra controls.** For (4)–(5) a scaled test matrix $K=100R(2C-C^T)R^{-1}$ with $R=\operatorname{diag}(5,1/5,1)$ and $C$ the three-cycle tests the matrix signs, including all endpoint diagonals with stronger negative margins. This is **not a legal graph matrix**. The cycle-matching calculation tests the exterior equations with prescribed formal contributions $5,-2$. It does not claim a cell realizing them.
* **Scalar controls.** At $q=3$, $Z=101/100$, $X=1/5$, $\delta=1/125$, $d=3/500$, set $t$ by (16). The open reciprocal interval is $(11663/39760,489431/795200)$, strictly between $1/4$ and $1$. The lab checks every row of a singleton pointing to a tight interval of size 31. With $Z=1001/1000,X=2/25,\delta=3/100$ instead, $t=34003/160000$ exceeds the fixed-total supremum even ignoring the ratio restriction. The redistributed scalar margins pass at $d=1/10000$ with $\alpha=1494997/50000000$ directed to predecessors. These illustrate strict improvements of the local tests. Neither set of scalars is asserted to come from a graph failure.

**Remaining whole-plane questions.** The decisive missing implication is a legal strict game from every pure CH failure, or an independent elimination of the pure failures that evade comparison. The inverse barriers specify what several symmetrizations cannot overcome. The neighborhood arguments leave unrestricted one-sided locally acyclic graphs and general $K_4$-free graphs open. On the covering side (21b) poses a linear question on each complementary support, and (23)–(25) hold independently of any game conjecture. The legal threshold crossings separate the scalar condition from actual one-round survival.

