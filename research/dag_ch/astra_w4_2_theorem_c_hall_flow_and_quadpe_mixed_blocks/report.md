# Mixed trees, complementary paths and cyclic-head routing

## Results and scope

* Ordinary prescribed sums hold at **every real \(s\ge1\)** on every oriented forest of order at most 13, and on every oriented forest with no directed path of four arcs, regardless of order. More generally it suffices to exclude certain induced trees of order at least 14 described in §2. This resolves the seven-vertex example at all weights and shifts. The bounded-order result uses exact finite certificates.
* For **\(q=5,6\)** the complementary prescribed-sum inequality holds on directed paths of **every length** and directed cycles of length greater than \(q\). This rules out extending the seven-cutoff path counterexample by changing the path weights or shift. The proof has a finite rational part and a geometric tail.
* At **every \(q\ge3\)** it holds on a family of strongly connected prime subgraphs of tight circular powers with independently deleted arcs. These include irregular graphs with cubically many transitive triangles. At three and four this is the ordinary result at \(s=2,3\), respectively.
* For \(q=3,4\) the Eulerian negative chains of Wave 3 strike 2 admit an explicit **one-step** matching if every cyclic head is eligible. Following only the distinguished chain is a stricter rule. We also give a routing through the negative vertices, and a local bound at arbitrary degree. The latter gives \(dU_q\ge V\) under the respective common-successor caps \(\lfloor14d/27\rfloor,\lfloor19d/36\rfloor\).

The unrestricted intermediate-parameter TT-free problem, including unrestricted trees, and the unrestricted complementary signs for \(q=3,4,5,6\) remain open here. So do unrestricted \(U_3,U_4\) and literal CH at three and four. No counterexample to these statements was found. The finite checks below concern the indicated domains only.

The starting points are [W2 #5, Theorems B and C and Experiment 3](../astra_w2_5_grand_strategy_synthesis_and_datg_monograph_roadmap/report.md), [W2 #4, §§2–4](../astra_w2_4_quadpe_all_s_and_global_bidir_ch3_ch4/report.md), [W3 #2, §§1,3,8](../astra_w3_2_uniform_backward_packing_eq6_closure/report.md), [U5, §§1,4](../astra_u5_all_s_quadpe_and_beyond_ttfree_ch3/report.md) and [U6, §6](../astra_u6_sovereign_datg_field_and_full_ch_synthesis/report.md). The arguments restate the ingredients needed here.

## 1. The profile and a subtraction criterion

Graphs are finite, simple and oriented. Rows are tails. Write \(Q_q\) for absence of positive closed walks of length at most \(q\), \(A\) for adjacency, \(H_j\) for positive reach through \(j\) steps off the diagonal, \(N=H_2-A\). TT-free excludes a two-step walk with a forward shortcut. For nonnegative weights \(w\) set \(W=\sum w_i\). Ordinary QUAD uses
\[
 M=sA-A^\top-\tfrac{s-1}2(N+N^\top),\qquad C=s w^\top(A-N)w,\quad s\ge1.
\]
For the complementary problem on \(Q_q\) use \(s=q-1,\ a_0=\lfloor q/2\rfloor,\ c_0=q-a_0\) and
\[
 M=qA-\tfrac12(H_{a_0}+H_{a_0}^\top+H_{c_0}+H_{c_0}^\top),
 \qquad C=\tfrac{s}{s-1}w^\top Mw .
\]
The same expression for \(C\) works in the ordinary case when \(s>1\). The two problems coincide at \(q=3,4\). Put
\[
 D=Mw,\quad F=C-y^\top D+\|y\|^2/2,\quad
 g_x(z)=\max_{-sx\le u\le x}(uz-u^2/2),\quad
 E(r)=C+g_W(r)-\sum_i g_{w_i}(D_i+r).
\]
The optimum in \(g\) is the clip of \(z\). Property (P) asks for each \(T\in[-sW,W]\) for some \(-sw\le y\le w\) with \(\sum y_i=T\) and \(F\le T^2/2\). Equivalently \(E(r)\le0\) for all real \(r\). Indeed, minimize \(F-r\sum y_i+g_W(r)\) on the box. For one direction test a witness at the aggregate clip. For the other choose \(r\) making the individual clips sum to \(T\), by continuity and the two extreme tails, then use \(g_W(r)\ge rT-T^2/2\).

An extra ordered ordinary second pair lowers the cost by at least \(w_iw_j\), since its contribution is
\(-sw_iw_j+(s-1)(y_iw_j+w_i y_j)/2\). For the complementary problem a decrease in any reach-dependent matrix entry helps by \(F=(s w/(s-1)-y)^\top Mw+\|y\|^2/2\). Thus solving on positive induced support suffices. Both corners satisfy (P). In the ordinary case the costs there are \(w^\top(A-N)w+\|w\|^2/2\) and \(s^2\) times this, bounded by orientation. For complementary reach the same argument works after dropping the negative gap terms.

Set \(w=a+b/s,\ y=a-b,\ a,b\ge0,\ \kappa=(s+1/s)/2\). These coordinates parametrize the box. In ordinary QUAD the resulting quadratic \(G\) is
\[
 \tfrac12\sum_i(a_i-b_i)^2+
 \sum_{i\to j}[a_i a_j+b_i b_j-a_i b_j+(1+2\kappa)b_i a_j]
 -\sum_{ij\in N}[a_i a_j+b_i b_j+\kappa(a_i b_j+b_i a_j)].       \tag{1}
\]
This follows by substitution. In the complementary case the same formula applies with the last sum taken over ordered nonarc pairs and multiplied pairwise by
\(({\bf1}_{ij\in H_{a_0}}+{\bf1}_{ij\in H_{c_0}})/(s-1)\).

**Subtraction.** Suppose proper induced subgraphs already have (P) at the given parameter. A sufficient certificate on the current graph is a nonzero \(z=(a^0,b^0)\ge0\), with \(\sum a^0=\sum b^0\) and \(\nabla G(z)\le0\) coordinatewise. For positive weights and an interior total, subtract \(\tau(a^0+b^0/s)\) from \(w\), increasing \(\tau\) from zero until a weight vanishes or the total is an extreme of the smaller box. Solve there, retaining any beneficial reach through vanished vertices. Add \(\tau z\) to the solution \(z'\). The total stays fixed and the cost increment
\[
 \tau z'\cdot\nabla G(z)+\tfrac12\tau^2 z\cdot\nabla G(z)
\]
is nonpositive. This proves the criterion. Disjoint unions preserve (P) by splitting \(T\) into feasible totals of its sign. The sum of their squares is at most \(T^2\).

## 2. Mixed branching in forests

**Theorem 1.** Ordinary (P) holds for all \(s\ge1\) on any oriented forest in which every induced subtree satisfying the following four conditions has at most 13 vertices.

1. Every nonleaf has both kinds of neighbor.
2. No vertex has two leaf neighbors.
3. Some vertex has undirected degree at least three.
4. There is a directed path of at least four arcs.

In particular either an order bound of 13 or a directed path bound of three arcs suffices alone. The first bound can be applied after splitting at pure cut vertices. The hypothesis allows arbitrarily many mixed branches.

### 2.1 Reductions and the seven-vertex obstruction

Take an induced counterexample of minimum order at fixed \(s\). It is connected, and weights may be taken positive. A pure articulation is impossible, by the following proof of the needed part of W2 #5 Theorem B. Split the tree at a source or sink \(v\) of weight \(x\), exclusive side masses \(p,t\), scores \(d_1,d_2\) there. No cross reach arises. The profile difference from the sum of the two profiles equals
\[
 g_{x+p+t}(r)+g_x(r)-g_{x+p}(r)-g_{x+t}(r)
 + g_x(r+d_1)+g_x(r+d_2)-g_x(r)-g_x(r+d_1+d_2).
\]
The first line of four terms is nonpositive by concavity in mass, from \(2g_x(r)=r^2-(|r|-\beta x)_+^2\) with \(\beta=1\) for nonnegative \(r\), \(s\) otherwise. The other four terms are nonpositive by convexity in the argument if the scores have the same weak sign. This always holds at a sink. At a source with \(d_1<0\), necessarily \(s>1\), delete the source from side one only. All interactions removed from \(F\) sum to
\[
 (\sigma x-y_v)d_1+x\sum_{i\in G_1-v}(\sigma w_i-y_i)M_{iv}\le0,\qquad
 \sigma=s/(s-1),
\]
since the column off the diagonal is nonpositive. There is no other reach change. Solve the resulting disjoint union of smaller trees. Exchanging the sides covers the other case.

Two same-direction leaves at the same vertex can be merged. Their external scores and reach incidences agree, they have no pair term between them, and a solution on the merged weight lifts by splitting \(y\) proportionally. Its square cost can only drop. If a vertex has an incoming leaf \(i\) and an outgoing leaf \(j\), take \(a_i^0=b_j^0=1\) and all other coordinates zero. At the middle vertex both derivatives cancel. At the leaves the two derivatives are \(1-\kappa,-2\) in one order or the other. Elsewhere only nonpositive gap terms occur. Subtraction applies.

A remaining path is directed. For a singleton use \(a=b=1\). On \(m\ge2\) vertices put \(K=1+\kappa\) and use \((K,0)\) first, \((1,1)\) internally and \((0,K)\) last. In (1) the \(a\)-gradient is \((1-\kappa^2){\bf1}_{i=m-2}\) for numbering from one, and the other gradient is its reflection. Indeed after division by \(K\) the diagonal and two arc contributions sum to \({\bf1}_{i\le m-2}+{\bf1}_{i\ge3}\), canceled by the distance-two terms with the extra \(-(\kappa-1){\bf1}_{i=m-2}\).

For the stated tree \(0\to1\to2\to3\to4,\ 5\to3,\ 5\to6\), the pure articulation is **5**. In the larger piece after splitting, vertex 3 has opposite leaves 5 and 4. The theorem covers all its induced subgraphs. The lack of a single balanced direction on the original tree is compatible with this proof.

### 2.2 Arbitrarily large trees without a four-arc path

Let the tree remaining after §2.1 have no four-arc path. The nonleaves induce a connected tree with at least two vertices. No internal vertex of this smaller tree can have both an incoming and an outgoing arc there, since the two end vertices of that two-step path could extend it on both sides in the original tree. Thus the smaller tree is bipartite with all arcs \(X\to Y\). Each \(x\in X\) has just one incoming leaf and no other leaf, and each \(y\in Y\) has just one outgoing leaf.

Write \(h_v\ge1\) for the degree in the smaller tree. Use \(a_v=b_v=1\) on nonleaves. At the leaf attached to \(v\), use \(Kh_v\) in \(a\) for an incoming leaf and in \(b\) for an outgoing one, zero in the other coordinate. This is balanced because \(\sum_X h_v=\sum_Y h_v\) counts the edges once on either side.

At the incoming leaf of \(x\) the two derivatives from (1), in units \(K\), are \(0,2-2h_x\). At \(x\) put \(H_x=\sum_{y:\,x\to y}h_y\ge h_x\). Its derivatives in the same units are \(h_x-H_x,h_x-\kappa H_x\). Indeed the leaf contributes \(h_x,-h_x\) there, the internal successors contribute \(0,2h_x\) and their leaves contribute \(-H_x,-\kappa H_x\). Reversal and exchanging \(a,b\) give the remaining derivatives. Subtraction proves this case without an order bound.

### 2.3 The finite part of Theorem 1

Write \(t=\kappa-1\ge0\), with Hessian \(L_0+tL_1\) from (1). The verifier supplies a single pair \(u,v\ge0\) on each remaining tree, \(u\ne0\), both balanced, satisfying
\[
 L_0u\le0,\quad L_0v+L_1u\le0,\quad L_1v\le0.                  \tag{2}
\]
Thus \(u+tv\) works for the entire real interval. The check includes the cases of §2.2 as a redundancy.

| Order | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Trees checked up to isomorphism and reversal | 0 | 0 | 2 | 4 | 16 | 38 | 115 | 314 | 952 | 2806 |

Here is the exhaustion argument. Root at any source leaf, whose existence follows from acyclicity and condition 1. Represent a planted subtree by a sorted tuple of pairs (edge sign, child subtree), sign positive away from the parent. A leaf is empty. For a nonleaf reached by sign \(e\) at least one child edge must have that same sign, exactly the mixed condition. Enumerate all such tuples by partitioning the remaining size into positive child sizes and sorting by the pairs. Skip repeated adjacent leaf children, and finally reject two leaf neighbors anywhere, including the original root. This never loses a tree satisfying conditions 1 and 2. The minimum recursive encoding over all leaf roots and both global signs is a complete key, since matching the sorted tuples recursively gives an isomorphism. Reversal swaps the two blocks in (1). Discard paths. The cases of order below four were handled in §2.1.

The verifier lists the integer vectors \((u_a,u_b,v_a,v_b)\) in enumeration order. Each line gives a hexadecimal support mask and then the positive entries in order of increasing bit index. It checks both balance equalities, nonnegativity, nonzero constant coefficient and every inequality in (2) by direct accumulation from (1). In particular, at vertex \(i\) the first gradient is
\[
 a_i-b_i+\sum_{i\to j}(a_j-b_j)+\sum_{j\to i}(a_j+(3+2t)b_j)
 -\sum_{j:\,ij\text{ or }ji\in N}(a_j+(1+t)b_j).
\]
In a tree each such gap has a unique middle. The other block follows by swapping and reversing. Numerical searches helped select candidate supports. No numerical tolerance enters the certificate. By minimality, subtraction on each such tree finishes the proof of Theorem 1.

## 3. The complementary path threshold

**Theorem 2.** For \(q=5,6\) complementary (P) holds on all directed paths and on all directed cycles of length greater than \(q\). Combining this with the directed-path proof above at three and four and the \(q=7\) failure in W2 #4, seven is the first failing integer cutoff on directed paths.

Number the \(n\) vertices from zero and put \(s=q-1,\ c_2=1,\ c_3=(q-4)/2\). Use zero extension at the two ends. The first gradient of §1 is the following linear expression.
\[
 A_i=a_i-b_i+a_{i+1}-b_{i+1}+a_{i-1}+(s+1+1/s)b_{i-1}
 -\sum_{l=2,3}\sum_{j=i\pm l}
 \frac{c_l}{s-1}\{2a_j+(s+1/s)b_j\}.                          \tag{3}
\]
For the other gradient swap \(a,b\) and reverse the neighbor offsets. Seek \(b_i=a_{n-1-i}\), giving balance and reflecting the two gradients. A proper induced support is a disjoint union of shorter paths, so it suffices to exhibit the directions.

For \(n\le3\) use \(a=(1,0,\ldots,0)\). For \(n=4\) use \((11,1,1,1)\) at five and \((20,1,1,1)\) at six. Put \(m=q\). For \(5\le n<2m+6\) take the unique solution of all \(A_i=-1\) after the reflection substitution. These are finite rational specifications. The verifier checks all pivots, positivity in the linear systems and the two gradient signs throughout the small cases.

For \(n\ge2m+6\) put \(t=4/5,\ U=10^6,\ h=t^{n-2m-6}\). In the first \(m\) positions take the first and second halves of \((1-h)P+hR\) for \(a,b\), respectively. Reflect and swap for the last \(m\) positions. For the other positions use \(j=i-m\) and
\[
 a_i=U-\alpha t^j-\beta h t^{5-j},\qquad
 b_i=U-\beta t^j-\alpha h t^{5-j}.
\]
The data in order are as follows.

~~~text
q=5   alpha=55843   beta=226161
P 1726777 698706 802000 997425 1012807   4616 430671 519138 577693 685519
R 1662387 672329 767647 948481  949888   5367 406566 504570 564514 671073

q=6   alpha=41801   beta=241458
P 1806249 668300 776343 924374 1081989 929677   2580 357048 464197 509120 601045 704984
R 1738537 639932 739970 877814 1025663 868383    751 343963 449831 492949 567292 687318
~~~

Both powers in the interior are at most one since \(h t^{5-j}=t^{n-2m-1-j}\), and \(\alpha+\beta<U\). The reflection thus holds with all entries positive. For \(0\le i\le m+2\) the gradients use at most interior index \(j=5\), so they are affine in \(h\) with a fixed expression independent of length. The remaining interior rows have only interior arguments. Their constant part vanishes. The left exponential contributes \(t^{j-3}\) times the two values at \(j=3,h=0\), and the right exponential does the same under reflection and swap. The following are the exact checks of (3).

| \(q\) | Maximum over both left boundary gradients at \(h=0\) | At \(h=1\) | Left exponential, both gradients at \(j=3\) |
|---|---:|---:|---|
| 5 | \(-110707/24\) | \(-173015939/37500\) | \(-3639191959/375000,-1731041941/375000\) |
| 6 | \(-93313/125\) | \(-23327003/31250\) | \(-117314981/156250,-2605208077/156250\) |

Linearity proves both signs at every length. On the cycles, constant \(a=b=1\) has both gradients zero by (3) with cyclic offsets. When two opposite directions share an endpoint the two ordered incidences still count separately. Proper supports reduce to paths. This proves Theorem 2.

The verifier also evaluates the W2 #4 order-34 weights at seven, obtaining \(E(0)=5759/40\), and checks their entire profiles at five and six. This control distinguishes the two matrices and the parameter range.

## 4. Independently deleting shortcuts in prime graphs

**Theorem 3.** Let \(q\ge3,\ n=qk+1\), and \(P\) have steps \(1,\ldots,k\) on \(\mathbb Z_n\). Suppose \(S\subseteq[1,k]\) satisfies
\[
 [1,2k]\subseteq S\cup(S+S).
\]
Retain all steps in \(S\) at every vertex and independently retain or remove every other arc of \(P\). Every resulting \(G\) is strong, prime, \(Q_q\), and has complementary (P) for all weights.

For example \(b=\lfloor k/3\rfloor+1\) and \(S=[1,b]\cup[k-b+1,k]\) work. The low, mixed and high sums cover the required intervals because \(3b\ge k+1\). This permits \(\Theta(k^2)\) independent arc choices at fixed \(q\), while steps \(u,v>0,\ u+v\le b\) alone give \(n\binom b2\) transitive triangles. For a sparse alternative take \(m=\lceil\sqrt k\rceil\), \(T=[0,m-1]\cup\{jm:0\le jm\le k\}\) and \(S=(T\cup(k-T))\setminus\{0\}\). Division with remainder represents every integer up to \(k\) and reflection handles the upper half. Zero summands can be omitted.

**Linear intervals.** The conclusion about (P) also holds on any consecutive interval of at most \(a_0 k+1\) vertices with all outside vertices removed. These are dense DAGs with the same freedom to delete shortcuts. Indeed, within \(c_0\) steps the total advance is at most \(c_0 k\), while the distance around the omitted part back to the interval is at least \(qk+1-a_0k=c_0k+1\). Thus every relevant path between retained vertices stays inside. Extending weights by zero gives precisely the interval profile. The verifier checks 240 such weighted DAGs in addition to the circular cases.

### 4.1 The comparison

There is no short return by step sizes, and steps 1 and \(k\) are forced. All reaches \(H_j,\ 2\le j\le q\), are unchanged, by the sum condition and successively appending step \(k\). For \(q\ge4\) the only matrix change is the loss of \(qA\) entries, so the cost decreases pointwise. At \(q=3\) a deleted arc becomes a strict second. With \(s=2\) and \(p_i=sw_i/(s-1)-y_i\), the cost change on deleting \(i\to j\) is
\[
 -\tfrac52 p_i w_j+\tfrac12 p_j w_i\le0,
\]
since \(w_i\le p_i\le4w_i\). This proves the comparison including zero weights.

A module is a vertex set whose members are indistinguishable to each outside vertex in both directions. A module in \(G\) stays a module in \(H_2\), by redirecting the first entrance or last exit of a path. Here \(H_2\) is the power with steps \(1,\ldots,2k\). At three reverse its off-diagonal complement to get the power with steps \(1,\ldots,k\), which preserves modules as well. In each case we have a power with steps \(1,\ldots,l,\ 2l<n\). Any proper nonempty module has a run starting at \(i\) with \(i-1\) outside. That predecessor sends to every member, so the module lies in \([i,i+l-1]\) in circular notation. Two starts would have to lie in each other's such intervals, impossible. If the run contains \(i+1\), the outside vertex \(i-l\) distinguishes \(i,i+1\). Thus every proper nonempty module is a singleton.

### 4.2 The tight power inequality

For completeness here is the mass-circle argument of W2 #4 specialized to \(P\). Its two complementary windows partition all other vertices when taken in opposite directions, so \(M=I+qA-J\), where \(J\) is all ones. Normalize \(W=1\) and first take all masses positive. Lay the mass intervals in order around the unit circle. At position \(x\) in interval \(i\), let \(L(x)\) be the forward distance to the end of interval \(i+k\). It runs from \(d_i+w_i\) down to \(d_i=(Aw)_i\) with slope \(-1\), with only upward jumps between intervals. Let \(F_L(t)=\Pr(L\le t)\) for uniform \(x\).

It suffices to take \(r=1-qb,\ 0\le b\le1\), since outside this range testing the corresponding corner gives the corner excess. Substituting \(y=w-qz,\ 0\le z\le w\) and clipping \(z_i\) at \(b-d_i\) gives
\[
 -2E(1-qb)/q^2=V(b)=2\int_0^b F_L(t)\,dt+
 \frac{1-2\mathbb E L}{q(q-2)}-b^2 .
\]
Indeed the variable part of \(F-r\sum y+g_1(r)\) is \(q^2\sum_i(z_i^2/2+(d_i-b)z_i)\). The integral doubled equals \(\sum_i[(b-d_i)_+^2-(b-d_i-w_i)_+^2]\), and \(2\mathbb E L=2w^\top Aw+\sum_iw_i^2\).

For \(q\) nonnegative jumps \(t_j\) totaling 1,
\[
                         \sum_j F_L(t_j)\ge1.                 \tag{4}
\]
Otherwise some starting position permits every jump within its current \(L\), by translation invariance and the union bound. Apart from null endpoints, this gives a closed walk after deleting steps within intervals, with at least one label change since the jumps travel a full turn. This violates \(Q_q\). Use continuity for zero jumps. Thus \(F_L(1/q)\ge1/q\). Between the minimum and maximum levels of \(L\), every open range of levels is traversed downwards at least once since there are no downward jumps. Its preimage has at least its length. Hence \(F_L(t)-t\) is nondecreasing there, and above the maximum it is nonnegative up to 1. Since \(V'=2(F_L-b)\), take a minimizer \(b\le1/q\) with \(F_L(b)=b\), also valid at zero.

Write \(I=\int_0^b F_L\), \(h=1-qb\). Using one jump \(u\) and \(s\) equal remaining jumps in (4) gives \(\int_{1-sb}^1(1-F_L(u))\,du\le s^2 I\) by substitution. Use \(q-2\) jumps \(b\) and two complementary remaining jumps \(u,1-(q-2)b-u\) on the middle interval. Integration bounds its tail integral by \(h(1+(q-2)b)/2\). The bottom integral is \(b-I\). Adding yields
\[
 \mathbb E L\le b+(s^2-1)I+h(1+(q-2)b)/2
             =1/2+q(q-2)(I-b^2/2),
\]
which is \(V(b)\ge0\). Continuity removes the positivity assumption. This proves Theorem 3.

**Reuse.** All these (P) results allow complete substitutions with blocks having (P) for the same pencil, subject to the corresponding orientation or girth hypothesis. A path between blocks projects by deleting internal steps and every base path lifts. A short internal path cannot leave and return. Thus each block score is its internal score plus the outer score at its aggregate mass, and constants add. The outer and inner aggregate terms cancel to give \(E_{\rm total}(r)=E_{\rm outer}(r)+\sum_i E_i(r+D_i^{\rm outer})\).

## 5. The allocation and the Hall problem

Now \(q=3,4\), \(G\) is \(Q_q\) and every outdegree is \(d\ge1\). Write \(O,I\) for out- and in-neighborhoods, \(N(x)=H_2(x)\setminus O(x)\), \(Q(x)=\{z\in N(x):x\in N(z)\}\). For sets, \(O\) denotes union. At \(x\) put \(D=G[O(x)]\) and let \(M_D\) count missing unordered pairs there. For \(w\in D\) put
\[
 C_w=O_D(w),\quad t_w=|C_w|,\quad n_w=|N^D(w)|,\quad
 e_w=|N(x)\setminus(O(w)\cup I(w))|,\quad a_w=t_w-e_w.
\]
Here \(N^D\) uses only paths inside \(D\). Define
\[
 \lambda=2/(q-2),\quad B_x=\lambda M_D-\sum_{w\in D}a_w,\quad
 L_x=\sum_{w\in D}|N(x)\setminus(Q(x)\cup I(w))|,\quad
 k_x=|I(x)|,\quad V=\sum_x(k_x-d)^2 .
\]
For the uniform backward score use \(S_q(x)=(q-2)(|N(x)|-d)+[q=3]|N(x)\setminus Q(x)|\). Write \(T\) for ordered distinct pairs incomparable in \(H_2\) sharing a successor or predecessor. Then
\[
 \begin{split}
 dU_q&=d\sum_x S_q(x)+\sum_v |T\cap I(v)^2|\\
     &=V+(q-2)\sum_x B_x+[q=3]\sum_x L_x .                  \tag{5}
 \end{split}
\]
To verify this, start the center count at \(\sum k_v(k_v-1)=V+nd(d-1)\) with \(n=|G|\). At each arc \(x\to w\) subtract \(2(t_w+h_w)\), \(h_w=|N(x)\cap I(w)|\), to remove pairs comparable in either direction. Restore \(|Q(x)\cap I(w)|\) for reciprocal strict seconds. No other bidirectional comparisons occur. The partition of \(N(x)\) gives
\[
 |N(x)|-d=h_w-a_w,\qquad
 B_x=\lambda M_D+d(|N(x)|-d)-\sum_{w\in D}h_w.               \tag{6}
\]
Substitute in the center count and use \(d(d-1)-2\sum t_w=2M_D\) to get (5). Counting the diagonal, union of both reaches and \(T\) gives \(n^2\ge n(qd+1)+\sum S_q+|T|\ge n(qd+1)+U_q\), since a pair shares at most \(d\) successors.

Use \(D_x^-=(q-2)(-B_x)_+\) and \(P_z=(q-2)(B_z)_++(k_z-d)^2+[q=3]L_z\). For an allowed relation \(R\) the exact unmatched demand is
\[
 \max_{J\subseteq\{x:B_x<0\}}
 \left(\sum_{x\in J}D_x^--\sum_{z\in R(J)}P_z\right).        \tag{7}
\]
Indeed connect source to roots by demands, allowed pairs by capacity one above total demand, and supply vertices to sink by supplies. Any cut of minimum capacity keeps all neighbors of its chosen roots on the source side. Conversely choosing exactly those neighbors attains the associated cut cost. Integral augmentations terminate, and when no path remains the reachable vertices in the residual graph attain the bound. This also proves integrality and the cut formula directly. By (5) zero unmatched demand implies \(U_q\ge0\). Positive unmatched demand refutes that relation on that graph, without deciding the sign.

The one-step relation consists of self and all heads \(w\) with cyclic \(G[C_w]\). The multistep version permits continuing such arcs through any number of negative \(B\) vertices to a final recipient. We also test the one-step relation enlarged by all \(k_z>d\) vertices, and self plus only these excess centers. The first three use the full supply at an eligible vertex, with a single common capacity across all claims.

## 6. An arbitrary-degree bound above one half

**Theorem 4.** Each \(B_x\) is nonnegative, hence \(dU_q\ge V\), under either of these hypotheses on every arc.
\[
 \begin{array}{c|c}
 q & |O(x)\cap O(w)|\le K\\ \hline
 3 & \lfloor14d/27\rfloor\\
 4 & \lfloor19d/36\rfloor
 \end{array}
\]
These bounds improve the additive one-above-half bound for sufficiently large degrees. The previous bound remains useful at smaller degrees.

Put \(b=d-K\). Following W3 #2, write
\[
 f_w=a_w-n_w,\quad J=\lambda M_D-\sum n_w\ge0,\quad B_x=J-\sum f_w.
\]
Only missing pairs support internal strict seconds, with at most two orientations at three or one at four. For each \(u\) at distance at most \(q-2\) from \(w\) in \(D\), including \(w\), the \(d-t_u\) external successors of \(u\) lie in \(N(x)\), cannot point to \(w\) by girth and at most \(d-t_w\) of them are successors of \(w\). Hence \(a_w\le t_u\). Also
\[
 n_w+e_w\ge |O(C_w)\setminus O(w)|.
\]
The points inside \(D\) are strict seconds there. External points cannot point to \(w\) by triangle exclusion. For a nonsink \(w\), any \(c\in C_w\) has at least \(b\) successors outside \(O(w)\) by the cap on \(w\to c\). Thus \(f_w\le t_w-b\). Sinks have \(f_w\le0\). With \(z\) sinks in \(D\) this gives
\[
 B_x\ge (d-z)b-|E(D)|=M_D-d(K-(d+1)/2)-zb .                 \tag{8}
\]

**Missing pairs by peeling.** An induced subgraph on \(h\) vertices of \(D\) has maximum outdegree at most \(K\). Remove a minimum-indegree vertex \(v\) with \(r\) predecessors and \(p\) nonneighbors. No successor of \(v\) sends to a predecessor. The predecessors need at least \(r^2\) incoming arcs in total, of which at most \(\binom r2\) come from one another, and none from \(v\). Thus \(pr\ge r(r+1)/2\). In particular \(r\le2p\), including \(r=0\). Since \(h-1\le K+r+p\), at least \((h-1-K)_+/3\) missing pairs disappear with \(v\). Summing downwards gives \(M_D\ge b(b-1)/6\), also available on any subset with \(b\) replaced by the positive part of its size minus \(K\).

Assume some \(f_w>0\), else we are done. Such \(w\) has \(t_w>b\) and no sink within \(q-2\) steps.

* At three every ordered direction from a sink to such a \(w\) is an unused missing direction in \(J\). These are distinct over all the positive \(f_w\). If \(z\ge2K-d\) they cover all positive terms since \(f_w\le2K-d\). Otherwise use (8) with \(z\le2K-d\) and the peeling bound. Writing \(u=b/d\ge13/27\), the lower bound becomes
\[
 d^2\{u^2/6-(1-2u)u-(1/2-u)\}+d/2-b/6.
\]
The braces equal \(13u^2/6-1/2\), at least \(5/2187\).
* At four no vertex of \(\{w\}\cup C_w\) sends to a sink, giving at least \((b+2)z\) missing cross pairs. Add those inside the sinks and peel the nonsinks. Then
\[
 M_D-zb\ge 2z+\binom z2+
 \frac{(b-z)_+((b-z)_+-1)}6
 \ge b^2/8-b/6.
\]
For the last step minimize \(z^2/2+(b-z)_+^2/6\) at \(z=b/4\). In (8) the resulting coefficient \(u^2/8+u-1/2\) of \(d^2\) is at least \(1/10368\) for \(u\ge17/36\), with the same positive linear remainder.

This proves the claim without any in-degree or Eulerian hypothesis. The argument can also be applied row by row, requiring the cap only on arcs out of \(x\) and on arcs internal to \(D_x\) for the conclusion at \(x\).

## 7. What pays the negative chains

**Theorem 5.** On the Eulerian construction of W3 #2 Theorem 2 with the in-slots ordered by copy and then vertex, all demands can be met using only positive \(B\) at one-step cyclic heads. In particular \(dU_q\ge V\). The routing works with arbitrary choices of the chunks described below and arbitrary final attachments satisfying the stated split between copies. This includes irregular examples. A prescribed positive amount can instead follow the entire distinguished negative chain before reaching a positive recipient.

The important distinction is between a particular bad head and the set of *all* eligible heads. A long chain of negative allocations rules out a rule requiring the next designated head to have positive \(B\). It does not imply a negative Hall cut for the full incidence in Experiment 3.

### 7.1 Family

Here \(r,s,k\) are integers with \(1\le r<s,\ k\ge1\), unrelated to the profile shift. Put
\[
 c=qr+1,\qquad h=qs+1,\qquad d=c+kh,\qquad l=d-s .
\]
Write \(P_q(u)\) for the power on \(qu+1\) points with steps \(1,\ldots,u\). In each of two copies take a root \(x\), ordered heads \(w_1,\ldots,w_{kh}\), a block \(C=P_q(r)\), blocks \(A_1,\ldots,A_k=P_q(s)\), and \(l\) independent vertices \(Z\).

* The root sends to the heads and \(C\).
* Head \(w_{(j-1)h+i}\), \(1\le i\le h\), sends to every later head, all of \(C\), all earlier \(A\)-blocks and **any** \(i\) vertices of \(A_j\).
* The vertices of \(C\) send externally to all the \(A\)'s and the first \(c-r\) of \(Z\). Those of \(A_j\) send externally to all later \(A\)'s and the first \(l-(k-j)h\) of \(Z\).

Pool both \(Z\)'s consecutively. Use \(q\) more layers of size \(2l\). From the pool to layer one and between successive layers take steps \(0,\ldots,d-1\) modulo \(2l\) into the next layer. Each last-layer vertex sends to \(d\) distinct vertices in the copies, split as evenly as possible between them. This last condition is automatic for the slot ordering below. The graph is \(d\)-outregular. Any cycle using layers crosses the chain and is too long. Other cycles lie inside a power, which cannot wrap in \(q\) steps.

For the Eulerian version take the chunk of size \(i\) starting at \(i(i-1)/2\bmod h\). Inside one group the chunks concatenate, so each point occurs at most \(\lceil(h+1)/2\rceil\) times. In-degrees before completion are at most \(d\). In \(A_j\) the bound is \(s+c+(k-1)h+\lceil(h+1)/2\rceil\le d\), in \(C\) it is \(1+kh+r\le d\), at \(Z\) it is at most \(c+kh\), and it is immediate on roots and heads. There are \(ld\) unfilled in-slots per copy by counting outgoing slots. List the slots by copy and then by destination and send from last-layer vertex \(j\bmod 2l\) to the destination in slot \(j\), numbering from zero. No destination run exceeds \(d\le2l\). Each consecutive interval of \(ld\) slots uses every residue \(\lfloor d/2\rfloor\) or \(\lceil d/2\rceil\) times. Every pool vertex reaches the whole second layer since \(2d-1\ge2l\), and hence both roots. Each root reaches its copy, which gives strong connectivity. For the irregular tests start all chunks at zero and keep the first \(ld\) available slots per copy, omitting destinations already at or above capacity. There are at least \(ld\) slots since negative vacancies were clipped to zero.

### 7.2 Which vertices can be bad

Rows in the pool and in every layer except the last have independent out-neighborhood, so \(B\ge0\). For a last-layer row, \(D\) is split between two copies with no cross arc. Hence \(M_D\ge\lfloor d^2/4\rfloor\) and \(\sum t_w\le\binom d2-\lfloor d^2/4\rfloor\le M_D\). This handles the last layer.

At a row of \(C\) or any \(A\), let \(z\) count its targets in \(Z\), \(m=d-z\). At least one such target exists. Its \(d\) successors in layer one are strict seconds, none sending to \(D\). For each non-\(Z\) target all these \(d\) points contribute to \(e_w\). For \(Z\) targets \(t_w=0\). The total number of arcs in \(D\) is at most \(mz+\binom m2\), and \(Z\) contributes \(\binom z2\) missing pairs. Consequently
\[
 B\ge \lambda\binom z2+md-mz-\binom m2
   =\lambda\binom z2+m(m+1)/2\ge s^2 .                       \tag{9}
\]
Indeed even for \(\lambda=1\) the last expression is at least \((d^2-1)/4\) by completing a square, and \(d\ge3s+2\).

At the root the strict seconds are all \(A\)'s and the first \(c-r\) of \(Z\). None points into \(D\). A power \(P_q(u)\) costs \(\lambda M=(qu+1)u\). Thus (6) gives \(B_x=-khr\). For a head in group \(j\) write \(t=h-i\) for its distance in the order to the end of its group. Its strict seconds are exactly the \(t\) unselected points in \(A_j\), the later \(A\)-blocks and the first \(l-(k-j)h\) pool points of its copy. These are all reached via \(C\) or a selected point, and inspecting the target rows gives no others. The count is \(d-s+t\). The only arcs from these seconds back into \(D\) go from the unselected to the selected part of \(A_j\), at most \(ts\). In particular
\[
 B_{j,t}\ge(d-s)t-ds,\qquad
 B_{j,0}=cr+jhs-ds<0.                                       \tag{10}
\]
The equality uses the whole blocks in \(D\), with all links between successive parts complete. This recovers the distinguished negative transitive tournament.

### 7.3 A simultaneous assignment

Work in units of \(B\), multiplying every payment by \(q-2\) at the end. Treat each copy separately.

1. Pay the root from \(w_1\). Its \(t=h-1=qs\) gives \(B_{1,h-1}\ge ds\) since \(q(d-s)\ge2d\). This covers \(khr\). The common successors contain \(C\).
2. For a bad head of group \(j<k\) at position \(t\), charge the head in group \(j+1\) at position \(h-1-t\). Equation (10) bounds their sum below by \((d-s)(h-1)-2ds\ge0\). The recipient is positive, and the common successors contain \(C\). This reflection is injective between groups and never uses \(w_1\).
3. For the last group, retaining the contribution of the earlier whole blocks and of \(C\) improves the estimate. Removing \(t\) vertices from the final power loses at most \(t(h-1-2s)\) missing pairs there. After multiplying by \(\lambda\) the loss is at most \(2st\). Together with the \(ts\) return allowance in (6) this gives
\[
 B_{k,t}\ge cr+khs-ds+(d-3s)t=-c(s-r)+(d-3s)t .
\]
Since \(d-3s\ge c\), every bad last-group head has \(t<s-r\), and their combined demand is at most \(cs(s-r)\). Its selected subset of \(A_k\) contains a cycle. Indeed after fewer than \(s\) deletions, successive remaining points in circular order are at most \(s\) apart. For **every** \(v\in C\), this subset lies in the common successors of the head and \(v\). Use up to \(s^2\) per vertex of \(C\) from (9), distributing the requests consecutively. These recipients are disjoint from the preceding ones.

This pays everyone with no variance or leakage expenditure. For a genuine multistep variant, divert \(\min(khr,csr)\) of the root charge along \(x,w_h,w_{2h},\ldots,w_{kh}\) and then to \(C\). Each chain arc has \(C\) among its common successors. The final arc to any member of \(C\) has the whole \(A_k\) among its common successors. The unused capacity of \(C\) is at least \(cs^2-cs(s-r)=csr\). All intermediate vertices are negative, and no supply is spent twice. The relation has no transit capacities. This gives a positive amount traversing arbitrarily many negative roots. For fixed \(k\) with \(r,s\) proportional and \(s-r\) proportional to \(s\), the amount diverted is of order \(s^2\).

At three there is a second reason that following \(B\) alone can be misleading. If \(Q(x)=\varnothing\), then \(L_x\ge\sum_w(d-t_w)\) by counting the external successors of each \(w\). Hence
\(B_x+L_x\ge2M_D+d^2-2\sum t_w=4M_D+d\).
In the nested graphs the seconds of roots and heads cannot return to them in two steps. The local supply alone therefore pays all demands at three.

## 8. Exact audit and limits

From the deliverable directory run

~~~sh
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error verify_astra_w4_2.py
~~~

The verifier is standalone, uses only integer and rational operations, and writes no files. Run with assertions enabled and bytecode suppression. A timed run completed in 5.28 seconds at 33,268 KiB peak RSS, exit code 0, with no warnings or bytecode cache. Timing depends on machine load. The finite proofs are the tree enumeration and ray checks in §2.3, and the small systems, two boundary evaluations and two exponential signs per cutoff in §3. The other computations are regression checks. In particular an exact sweep of shifts for one weight vector does not quantify over other weights.

**Profiles.** With \(z=2r,\ v=2D_i\) the contribution \(8g_x((z+v)/2)\) is \(2u(z+v)-u^2\) for \(u=\operatorname{clip}(z+v,-2sx,2x)\). Beginning on the lower ray, add \((z-z_0)^2\) at the lower breakpoint and subtract it at the upper, using the appropriate profile sign. The code checks knots, exterior constants and all concave interior stationary maxima. It checks the prime tree on every weight vector in \(\{1,3,8\}^7\) at both ordinary cutoffs, plus 240 irregular prime profiles at \(q=3,4,5,6\), with \(k=7,10,14,22\), five deletion patterns and three positive weight vectors each. The program tests girth, reach equality and primeness independently on the dense examples. For primeness it closes every pair under outside vertices distinguishing members from a fixed member, in either direction. Any module containing the pair contains its closure.

**Hall.** The code reconstructs (5) separately from the incomparable center pairs and the row allocations. It tests cyclicity by repeatedly removing sinks and checks a residual minimum cut for each flow. In addition to the four relations of §5 it restricts each distinguished chain vertex except the last to itself and the next chain vertex, leaving the other rows unchanged. The table shows representative exact results. All three of the one-step, multistep and one-step-plus-excess relations had zero gap on all 22 runs. The last column uses the restricted chain rule.

| \(q\) | \(r,s,k\) | Chunks | \(n\) | Bad roots | Demand | \(dU_q\) | Self plus excess gap | Restricted gap |
|---:|---|---|---:|---:|---:|---:|---:|---:|
| 3 | 1,2,1 | balanced | 110 | 4 | 22 | 47782 | 0 | 0 |
| 3 | 1,2,6 | balanced | 530 | 20 | 672 | 4426068 | 0 | 0 |
| 3 | 2,4,2 | aligned | 352 | 10 | 400 | 1490668 | 0 | 0 |
| 4 | 1,2,1 | balanced | 168 | 4 | 56 | 116428 | 56 | 36 |
| 4 | 1,2,6 | balanced | 798 | 20 | 1704 | 11228880 | 1704 | 1396 |
| 4 | 1,2,6 | aligned | 798 | 20 | 1704 | 11065996 | 0 | 1396 |
| 4 | 2,4,2 | balanced | 546 | 10 | 996 | 3950452 | 996 | 616 |

For instance at four the restricted gap on an Eulerian chain is exactly twice the sum over one copy's root and nonfinal distinguished heads of \(2(-B)\). This set has zero neighboring supply, and the unrestricted payment for all other demands remains available. The verifier also runs the circular controls from W3 #2 with a root, a run of singleton heads, \(P_q(r),P_q(s)\), and \(qd+1\) singleton buffer blocks, each block of internal degree \(u\) sending to the next \(d-u\) points past its end. These are individual tests of overlap and excess centers. They do not prove an unrestricted Hall theorem.

The quantitative obstruction from W2 #5 Theorem C still requires control of instances outside these classes. In particular the routing in §7 uses the ordered groups, the complete contacts with \(C\), and the supply from the external layers. It does not bound unmatched demand on every tight sequence.
