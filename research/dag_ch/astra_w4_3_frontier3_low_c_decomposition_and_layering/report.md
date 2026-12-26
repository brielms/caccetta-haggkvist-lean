# Integral layering, small return counts and the cost of fixing the dual degrees

This addresses Experiment 4 in [Wave 2, synthesis §4](../astra_w2_5_grand_strategy_synthesis_and_datg_monograph_roadmap/report.md). All universal statements below are paper proofs. The accompanying program checks exact certificates, scalar inequalities and finite examples.

| Question | Result |
|---|---|
| Unrestricted Eulerian digraphs without cycles of lengths two through four | \(4\sum_{ij\in E}p_i p_j\le 1.118856(1-\sum p_i^2)\) for balanced probability weights. This improves the supplied P64 bound by a small amount. |
| Integral layering at factor one | An explicit binary-valued height works on three nearly equal cyclically joined blocks with arbitrary interiors and a positive quadratic allowance for wrong joins. |
| Low-count structure | A Hamming neighborhood test recovers these blocks up to a controlled exceptional set. The family has quadratically many pairs below even \(237n/2000\). Low counts alone do not imply separated clusters. |
| Degree-two dual | False. On \(P_9[P_3]\) its minimum is \(378>351\), even allowing free potentials. The unrestricted averaged optimum is \(342\). The separation persists on arbitrarily large prime irregular hosts with linearly many two-step paths in each direction. |
| Total dual weight | Tight iterated rotations of order \(9^k\) require total weight at least \(k9^k\) to meet the budget, and equality suffices. |

The unrestricted factor-one theorem and the universal averaged LP bound remain open here. The decimal \(1.118856\) is exact. For comparison \(28/25=1.12\), and the more precise prior constant in [Wave 11, §4.2](../wave11_slot5_complement_hodge_goal15/report.md) is \(4(3888+\sqrt{2864451})/19950\).

## 1. Binary setting and integer heights

All graphs are finite, loopless and simple. Write \(n=|V|\), \(m=\binom n2\). A marking \(R\) of a tournament \(T\) contains at most one arc of every directed triangle. Its two consecutive arcs \(i\to j\to k\) force \(i\to k\) in \(T\). This forbids directed cycles of lengths three and four in \(R\). Conversely, in an oriented graph without such cycles all two-step paths can be given their forward chords simultaneously. Conflicting prescriptions would make a short closed walk. Complete the remaining pairs arbitrarily to obtain a host. Call this class of oriented graphs 4-free.

Write \(H_R(h)=\sum_{ij\in R}(1+h_i-h_j)_+\). Every balanced subset \(E\subseteq R\) has \(|E|\le H_R(h)\) by telescoping. Start with the empty subset, giving each unused arc residual cost \(1\) and each reversal of a used arc cost \(-1\). Toggle along a positive-cost simple directed residual cycle while possible. Each toggle preserves balance and strictly increases size. At termination add a source with zero-cost arcs to all vertices and let \(h_i\) be the maximum cost of a walk from it to \(i\). These are finite integers since every cycle has nonpositive cost. The residual inequalities make the unused terms zero and the used terms nonnegative before taking positive parts. Hence \(H_R(h)=|E|\). This constructs the integer heights in the general bound below. Section 3 gives a direct single-pass rule on a more restricted class.

## 2. A smaller unconditional factor

**Theorem 1.** Put \(\rho=279714/1000000\). For every 4-free oriented graph \(E\) and probability vector \(p\) satisfying \(p(O_E(i))=p(I_E(i))\) at each vertex,
\[
 \sum_{ij\in E}p_i p_j\le \rho(1-\sum_i p_i^2).
\]
In particular an arbitrary marking admits integer \(h\) with \(4H_R(h)\le1.118856\,n(n-1)\).

We use the feedback and suffix argument of [Wave 11, §§3.1 and 4.2](../wave11_slot5_complement_hodge_goal15/report.md). The change is a quantitative loss in the two simultaneous suffix estimates. A minimum order with many backward arcs across a cut must have missing forward pairs inside its two sides. The weights of these two losses are different. We retain this difference in the Cauchy inequality. We include the earlier ingredients for completeness.

### 2.1. Feedback lemma

In any 4-free graph with \(M\) nonadjacent unordered pairs (gaps), some linear order has at most \(M/3\) backward arcs. Here is the two-layer counting proof.

Induct on order, the cases of zero or one vertex being immediate. If there are several strong components concatenate their inductively obtained orders in topological order. Otherwise use shortest directed distances \(d(i,j)\). Write \(L_u^+\) for distances one or two out of \(u\), and \(L_u^-\) for the corresponding incoming set. Use cuts \((V\setminus L_u^+,L_u^+)\) and \((L_u^-,V\setminus L_u^-)\), called F and B. Both are nontrivial. Count gaps crossing each cut as triples \((u,p,q)\) with \(p\) inside the indicated \(L\) and \(q\) outside, keeping the two types separate.

Let \(F\) consist of triples \((v,y,z)\) where \(y\to z\) goes backwards across the first cut, and let \(B\) use the second cut, also listing tail then head. In \(F\), the distances from \(v\) to \(y,z\) are \(2,3\), since the arc exits the two layers and cannot return to \(v\). In \(B\) the distances from \(y,z\) to \(v\) are \(3,2\). Throughout, opposite positive distances sum to at least five.

For each \((v,y,z)\in B\) charge the F gaps \((z,v,y),(y,z,v)\). For each \((v,y,z)\in F\) charge the F gap \((y,z,v)\). The following distance signatures for \((u,p,q)\) verify membership and distinguish the first image from the other two.

| Image | \(d(u,p)\) | Additional distances |
|---|---|---|
| First from \(B\) | 2 | \(d(q,u)=1,\ d(q,p)=3\) |
| Second from \(B\) | 1 | \(d(u,q)=3,\ d(p,q)=2\) |
| From \(F\) | 1 | \(d(q,u)=2,\ d(q,p)=3\) |

Each image is injective and the last two overlap exactly on \(F\cap B\) under the same permutation. Reverse the graph for the B gaps. Thus the primary images count \(3(|F|+|B|)-2|F\cap B|\) gaps with cut multiplicity.

Let \(U_b=\{u:(d(b,u),d(u,b))=(2,3)\}\), and \(W_b\) use \((3,2)\). Write \(u_b,w_b\) for the sizes and \(m_b\) for the number of pairs in \(U_b\times W_b\) without the forward arc. Then \(|F\cap B|=\sum_b(u_bw_b-m_b)\).

For each ordered pair \(x,y\in U_b\), allowing equality, if \(d(y,x)\notin\{1,2\}\) take the B gap \((x,b,y)\). Otherwise take the F gap \((y,x,b)\). In the second case \(b\) is distance three from \(y\), and in either case the endpoints of the gap have distances two and three. The images recover the base and ordered pair within each type. For the B image \(d(p,u)=2,\ d(p,q)=2\), disjoint from the reversed table. For the F image \(d(q,u)=2,\ d(p,q)=3,\ d(q,p)=2\), disjoint from the table. This adds \(\sum u_b^2\) entries before comparison with the reversed construction on \(W_b\), which contributes \(\sum w_b^2\). A common F entry \((u,p,q)\) has \(p\in U_u,\ q\in W_u\) and a gap between them. There are at most \(\sum m_u\) such entries, and likewise for B by reversal. The total gap count is therefore at least
\[
 3(|F|+|B|)+\sum_b(u_b-w_b)^2.
\]
Some cut has at most one backward arc per three crossing gaps. Apply induction on its two parts and concatenate. This proves the lemma.

### 2.2. Merging the two sides of a minimum order

Take an order minimizing the number of backward arcs, split into prefix \(A_1,\ldots,A_l\) and suffix \(B_1,\ldots,B_p\). Let \(q_A,q_B\) count pairs within the respective sides lacking the forward arc, including backward arcs. Write \(t\) for the number from \(B\) to \(A\). Then
\[
                    t\le 2(p\sqrt{q_A}+l\sqrt{q_B}).               \tag{1}
\]

Temporarily discard, at each \(B_j\), up to \(\lfloor\sqrt{q_A}\rfloor\) incoming cross arcs with largest \(A\)-indices and as many outgoing ones with smallest indices, taking all if fewer. Suppose \(A_i\to B_j,\ B_k\to A_s\) survive with \(i\ge s,\ j\le k\). Then \(j<k\) and \(B_j\to B_k\) is absent. Indeed if \(j=k\) or this arc exists, there are at least \((\lfloor\sqrt{q_A}\rfloor+1)^2\) original choices of \(i'\ge i,\ s'\le s\) with the two cross arcs. Equality of indices would give a short closed walk, as would any \(A_{s'}\to A_{i'}\). The remaining distinct pairs cannot all be among the \(q_A\) missing forward pairs.

At each \(A_i\) now discard up to \(\lfloor\sqrt{q_B}\rfloor\) surviving outgoing cross arcs with smallest \(B\)-indices and as many incoming ones with largest indices. Any surviving inversion as above would give more than \(q_B\) distinct missing forward pairs \(j'\le j\le k\le k'\) by the first step. Thus no inversions remain. Insert \(B_k\) after the first
\[
 \max(\{0\}\cup\{i:A_i\to B_j\text{ survives for some }j\le k\})
\]
vertices of \(A\), keeping the order of \(B\). All surviving cross arcs point forward. The two internal orders are unchanged. Optimality bounds \(t\) by the number discarded, proving (1).

Let \(M_A,M_B\) count actual gaps within the sides, \(M\) all gaps in this ordered graph. For \(1<c<4\), put \(u=M/3-t\ge0\) by §2.1. Internal backward counts sum to at most \(u\). Define
\[
 \Lambda=(1+1/c)u+M_A/c+M_B,\qquad K=c p^2+l^2 .
\]
Then \(q_A/c+q_B\le\Lambda-u/c\). Cauchy in (1) gives \(t^2\le4K(\Lambda-u/c)\). Also \(2M/3\le(l+p)^2/3\le4K/c\), since \(K/c\ge(l+p)^2/(1+c)\). Therefore
\[
 (M/3)^2=t^2+(M/3+t)u\le4K\Lambda,\qquad
 \Lambda\ge (2aM-a^2 K)/36                              \tag{2}
\]
for every real \(a\), by a square. This holds also if \(K=0\).

### 2.3. Census and two suffix estimates

Take a nonempty Eulerian 4-free graph on \(n\) vertices, with common in- and outdegrees \(d_v\) at each vertex. Use \(d=\sum d_v/n,\ z=d/n,\ D=\sum d_v^2,\ V=D-nd^2\). Choose a tournament completion as in §1 with scores \(t_v\). Let \(M_v\) count gaps inside the graph on \(O_E(v)\) and \(M=\sum M_v\). The sum for incoming neighborhoods is also \(M\), since each transitive triple of the graph is counted once at its source and once at its sink, and the two sums of \(\binom{d_v}2\) agree. We need
\[
                       D+2M+nd\le n(n^2-1)/12.                  \tag{3}
\]
For an arc \(ij\) of the tournament write \(c_{ij}=|O_T(j)\cap I_T(i)|,\ \tau_{ij}=|O_T(i)\cap I_T(j)|\). Then \(c_{ij}-\tau_{ij}=1+t_j-t_i\). Summed on marked arcs the score differences vanish. Each directed triangle contains at most one mark. The sum of \(\tau\) on marks counts transitive triples with a marked long edge. It includes all \((D-nd)/2-M\) fully marked triples and the \(2M\) triples consisting of two marks at a common source or sink and a gap. In the latter triples the long edge is necessarily marked. Hence the number of directed triangles is at least \(nd+(D-nd)/2+M\). It is at most \(n(n^2-1)/24\), by subtracting \(\sum\binom{t_v}2\) from \(\binom n3\) and using Cauchy. This proves (3).

We may arrange \(50\mid n\) by replacing every vertex by 50 independent copies with complete joins, preserving balance, 4-freeness by projection, and \(z\). Use
\[
 H=11/50,\quad h=Hn,\quad c=18459/5000,\quad a=1/24,\quad
 p_v=(d_v-h)_+,\quad b_v=(h-d_v)_+ .
\]
In each \(O_E(v)\) choose a minimum backward order and select the last \(p_v\) vertices. Write \(w_x\) for the number of selections of \(x\), \(P=\sum p_v=\sum w_v,\ u_v=w_v-p_v\), and
\[
 Q=\sum_v d_v(p_v-w_v)=\sum_v(d-d_v)u_v .
\]
For each selected \(v\to x\), count the successors, gaps and predecessors of \(x\) inside \(O_E(v)\), excluding \(x\). Denote the respective totals by \(S,G,L\). In a single neighborhood use \(t,M_A,M_B\) from §2.2 and set \(X_v=t-M_B,\ Y_v=t+M_v-M_A\). Then
\[
 \begin{split}
 \sum p_v(2d_v-t_v)-Q &\le S=\sum\binom{p_v}2+\sum X_v,\\
 S+G &\le\sum\binom{p_v}2+\sum Y_v,\\
 L &\le\sum_x [w_x(d_x-w_x)+\tbinom{w_x}2].
 \end{split}                                                     \tag{4}
\]
Indeed \(O_E(v)\cup O_E(x)\subseteq O_T(v)\) by the forced chords. Within the suffix each adjacent pair contributes one to \(S\), and a cross arc contributes precisely when backward. For \(S+G\) each internal suffix pair contributes one, and the extra cross gaps number \(M_v-M_A-M_B\le M_v-M_A\). At \(x\), the \(w_x\) selecting predecessors see at most all \(d_x-w_x\) other predecessors each plus the arcs among themselves. No balance of the selections was assumed.

Since \(S+G+L=\sum p_v(d_v-1)\), the last two inequalities give
\[
 Q+\tfrac12\sum(w_v^2-p_v^2)=\sum(\tfrac12u_v^2+b_v w_v)
 \le\sum Y_v.
\]
The equality uses \(d_v-p_v=h-b_v,\ b_vp_v=0,\ \sum u_v=0\). Completing the square gives
\[
 Q\le cV/2+\sum Y_v/c-\sum R_v,\qquad
 R_v=\frac{(u_v-c(d-d_v))^2}{2c}+\frac{b_vw_v}{c}.
\]
In (4) the combined local cost is
\[
 X_v+Y_v/c=(1/3+4/(3c))M_v-\Lambda_v
 \le\mu M_v+\frac{a^2}{36}\{c(d_v-h)^2+h^2\},\qquad
 \mu=1/3+4/(3c)-a/18 .                                      \tag{5}
\]
Here (2) applies with \(p=p_v,\ l=d_v-p_v\le h\). This is the improvement over bounding the two suffix errors separately.

### 2.4. Scalar inequality and weights

Apply the first inequality of (4) with the estimates above, also to the reversed graph and reversed completion, and average. Scores average to \((n-1)/2\). Drop the savings from this half-unit and from \(\binom{p_v}2\le p_v^2/2\). Write \(\overline R_v\) for the average of the two remainders and \(\phi_v(y)=y(2d_v-n/2)-y^2/2\). Then
\[
 \sum(\phi_v(p_v)+\overline R_v)\le
 \mu M+cV/2+\frac{a^2}{36}\sum\{c(d_v-h)^2+h^2\}.
\]

Suppose \(z\ge\rho\). In either orientation \(\phi_v(p_v)+R_v\ge\phi_v(d_v-h)\). For \(d_v\ge h\) this is immediate. Otherwise put \(b=h-d_v>0,\ g=d-h,\ \Delta=c(z-H)-H\). Then \(u_v=w_v\le h-b\), and
\[
 R_v=\frac{(w_v-cg-(c-1)b)^2}{2c}+b(g+b)-b^2/(2c).
\]
Since \(\Delta>0\), the absolute value inside the square is at least \(\Delta n+cb\). Subtracting \(\phi_v(-b)\) gives a lower bound
\[
 \Delta^2 n^2/(2c)+bn((c+1)z-cH-1/2)+b^2(c-1-1/c)/2\ge0 .
\]
Each coefficient is positive already at \(\rho\).

Now \(\phi_v(d_v-h)=3d_v^2/2-(n/2+h)d_v+nh/2-h^2/2\). Substitute (3), discarding its lower order savings, and \(D=V+n^3z^2\). With \(r=(3+\mu)/2-a^2c/36\) this yields
\[
 \begin{split}
 0&\ge n^3 f(z)+(r-c/2)V,\\
 f(z)&=rz^2-(1/2+H)z+H/2-H^2/2-\mu/24
             +\frac{a^2}{36}(2cHz-(1+c)H^2).
 \end{split}
\]
But \(r-c/2=274231/23627520000>0,\ 2r\rho>1/2+H\) and
\[
 f(\rho)=3017386681485359/53161920000000000000000>0 .
\]
This contradiction proves \(z<\rho\). The old polynomial \(997500z^2-388800z+30707\) is negative at \(\rho\), so its upper root is strictly larger.

For rational balanced weights replace each vertex by an independent class of size proportional to its weight, omitting zeros. This proves \(A:=\sum_{ij\in E}p_i p_j\le\rho\). Real weights follow by approximation within the positive support using Gaussian elimination on rational linear balance and normalization equations. Take repeated lexicographic products with the same weighted graph, with product weights and arcs determined by the first different coordinate. Balance follows by summing masses at the first difference, and short cycles are excluded by projection to the first nonconstant coordinate, suppressing stationary steps. For \(k\) factors the arc mass is \(A(1+s+\cdots+s^{k-1})\) where \(s=\sum p_i^2\). It is at most \(\rho\) for every \(k\). Let \(k\to\infty\), with \(s=1\) trivial. This proves Theorem 1. Uniform weights and §1 give its layering consequence.


## 3. An explicit one-bit layering on noisy cyclic joins

**Theorem 2.** Partition a tournament into three nonempty classes of sizes at most \(B\), with intended directions \(0\to1\to2\to0\). Let \(k\) be the number of wrong cross pairs. There is no condition on the interiors. For any marking \(R\) define
\[
 g_v=\deg_R^+(v)-\deg_R^-(v),\qquad h_v=\mathbf1_{\{g_v<0\}} .
\]
Then
\[
 H_R(h)\le 3\binom B2+\frac{25}{36}B^2+\frac14+2(k+n\sqrt{k}).       \tag{6}
\]
In particular \(4H_R(h)\le n(n-1)\) in either of these ranges.

* The three sizes equal \(B\), and \(k\le B^2/13000\).
* Each size lies in \([99B/100,B]\), and \(k\le B^2/400000\).

The rule uses only the marked degrees. In particular neither the partition nor an optimization over balanced subgraphs is needed to compute it.

**Proof.** For any digraph and bit-valued heights there is no truncation loss. Minimization gives
\[
 \min_{h\in\{0,1\}^V} H_R(h)=|R|-G,\qquad G=\tfrac12\sum_v|g_v| .
\]
At a vertex \(v\) let \(P,Q\) be the numbers of correctly directed incoming and outgoing cross marks. Every choice of one of each forces a wrong pair between their other endpoints, since otherwise the two marks share a directed triangle. Thus \(PQ\le k\). Drop all wrong cross marks and at each vertex the smaller of the two correct cross families, breaking ties arbitrarily. At most \(k+n\sqrt{k}\) marks are lost. Adding an arc back costs at most two for any fixed bits, so it suffices to prove (6) without the error term on the remaining graph. Pad each class to \(B\) with isolated vertices. We use \(g,G\) for this reduced graph in the rest of the proof.

Partition each class into vertices allowed only outgoing cross marks and vertices allowed only incoming ones, placing inactive vertices arbitrarily. Let \(t_i\) be the fraction of the first kind. Correct cross counts \(z_i\) from class \(i\) to \(i+1\) obey \(z_i\le B^2x_i,\ x_i=t_i(1-t_{i+1})\) with cyclic indices. Let \(M\) count missing internal marked pairs in all classes. The internal number is \(3\binom B2-M\). The divergence summed in class \(i\) equals \(z_i-z_{i-1}\), including all cancellations inside the class. Hence \(G\ge\max z_i-\min z_i\). The cross contribution after subtracting \(G\) is at most the median plus twice the minimum of the \(z_i\), a coordinatewise increasing function.

Put \(d=\max t_i-\min t_i\). For \(d\ge1/12\) we show that the median plus twice the minimum of the \(x_i\) is at most \(3/4-1/18=25/36\). Relabel cyclically with \(t_1\) largest.

* If \(t_1\ge t_2\ge t_3\), \(x_3\) is smallest. Put \(u=t_1,\ v=1-t_3\). The smaller of \(u(1-t_2),t_2v\) is at most \(uv/(u+v)\) by equalization. Thus the bound is at most \(uv/(u+v)+2(1-u)(1-v)\le3/4-3d/4+d^2/2\) by \(u+v=1+d\). The decrement is at least \(1/18\) by checking the ends of \([1/12,1]\).
* If \(t_1\ge t_3\ge t_2\), \(x_1\) is largest. The bound is at most \(3(x_2+x_3)/2\), which for \(y=t_3\) is at most \(3y(1-y)-(3/2)d\min(y,1-y)\). Its decrement from \(3/4\) is at least \(3d/4-3d^2/16\) by completing the square in \(|y-1/2|\), again sufficient.

For \(d\le1/12\) we keep the individual divergences. Write \(s_v,e_v\) for internal and external outgoing minus incoming marked degrees, so \(s_v+e_v=g_v\). We have
\[
 \sum_v s_v^2\ge B^3-B-4BM,\qquad
 \sum_v s_v^2\le\sum_v e_v^2+4BG .                               \tag{7}
\]
In one class expand the squares. Each edge contributes two and each triple twice the signed sum of incident edge pairs, positive for two of the same sign and negative for opposite signs. A full marked triple is transitive, contributing two. Any partial triple contributes at least minus two. Each missing pair removes two edge units and spoils at most \(B-2\) triples when \(B\ge2\). With no missing pairs the reference sum is \(2\binom B2+2\binom B3=(B^3-B)/3\). This proves the first inequality, including the trivial singleton case. The second follows from \(s_v^2-e_v^2=(s_v-e_v)g_v\) and \(|s_v|,|e_v|\le B\).

With \(\bar t\) the mean, \(\sum x_i=3\bar t(1-\bar t)+\sum(t_i-\bar t)^2/2\le3/4+d^2/3\). Indeed the sum of the three squared pair differences is at most \(2d^2\). The range of the \(x_i\) is at most \(d\), by bounding both factors using the extrema of the \(t_i\). The positive differences \(t_i-t_{i+1}\) sum to \(d\). Counting squared external degrees by charging each edge the absolute external degrees of both endpoints gives
\[
 \sum e_v^2\le B\sum z_i(1+t_i-t_{i+1})
       \le B^3(3/4+4d^2/3).
\]
Thus \(M+G\ge B^2(1/16-d^2/3)-1/4\) by (7). The cost above \(3\binom B2\) is at most \(B^2(3/4-1/16+2d^2/3)+1/4\), sufficient for (6).

For the equal-size range use \(1/\sqrt{13000}<1/114\), and for the other use \(1/\sqrt{400000}<1/632\). In each case \(3/2+25/36+2k/B^2+6\sqrt{k}/B\) is below the square of the stated lower bound on \(n/B\) divided by four. The linear terms suffice since \(3B/2-1/4\ge n/4\). This finishes the proof.

### 3.1. What the low-count metric detects

For the ordinary row distance \(D(u,v)=|O_T(u)\triangle O_T(v)|\), an arc \(u\to v\) satisfies
\[
 D(u,v)=2c_{uv}+t_u-t_v,\qquad
 |O_T(v)\setminus O_T(u)|=c_{uv}.
\]
Here \(t_u\) again denotes the tournament score. The directed difference \(\delta(u,v)=|O_T(v)\setminus O_T(u)|\) obeys the directed triangle inequality by set inclusion, in either orientation of the pairs. The symmetric distance is a metric since distinct tournament rows differ on an endpoint. In a regular host \(c=D/2\) on unordered pairs. For irregular hosts the score correction is essential. In a transitive tournament all \(c\)'s vanish and the extreme rows are distance \(n-1\). Even for regular \(P_{2r+1}\), the tournament on cyclic steps \(1,\ldots,r\), step \(s\) has \(c=s\). For \(n>8\) the low graph \(c<n/8\) is connected through step one and has row diameter \(n-1\). Thus taking its connected components does not in general give tight blocks.

**Proposition 3.** In either range of Theorem 2, suppose \(B\ge100\). At least \(21B^2/100\) arcs have \(c<237n/2000\). Define
\[
 \mathcal H(v)=\{w:D(v,w)\le19B/20\},\qquad
 u\sim v\quad\Longleftrightarrow\quad
 |\mathcal H(u)\cap\mathcal H(v)|>B/20 .
\]
After excluding at most \(160k/B\) vertices, this test on the original rows is exactly membership in the same class. If every vertex is incident to at most \(B/80\) wrong joins, no exclusions are needed.

**Proof.** Call a vertex good when it meets at most \(B/80\) wrong joins. At most \(160k/B\) are bad by incidence counting. Two good vertices from different classes differ on at least \((.99-2/80)B>.95B\) coordinates in the third class. Within a class the external distance for two good vertices is at most \(B/40\). Hence the good members of the same class outside \(\mathcal H(v)\), for good \(v\), differ from its internal row on more than \(37B/40\) coordinates. They are within \(3B/40\) of its internal complement and pairwise within \(3B/20\) of each other internally.

For any \(\ell\) rows, restricting to their own \(\ell\) coordinates, the sum of unordered pair distances is at least \(\binom\ell2+\binom\ell3=\ell(\ell^2-1)/6\). Each pair gives one endpoint difference, and a transitive or cyclic triple gives respectively one or three further differences. Thus there are at most \(9B/20\) such far good members. Two good vertices in the same class have at least \(.99B-160k/B-9B/10>B/20\) common neighbors in the test. Good vertices in distinct classes can share only bad neighbors, fewer than \(B/20\). This also gives a list recovery procedure when the bad vertices are unknown. Try every triple of representatives, assigning vertices related to exactly one representative to its class and resolving ambiguities arbitrarily. A triple of good representatives from the three classes exists and misclassifies at most the bad vertices. This last guarantee concerns a member of the list.

In a class of size \(b\), (3)'s tournament triangle count gives \(\sum c_{\rm int}\le b(b^2-1)/8\), counting internal returns only. At most \(25B(B+1)/64\) pairs have \(c_{\rm int}\ge 8B/25\), by dividing the preceding bound by \(8B/25\). At most \(160k\) pairs in the class meet bad vertices. Thus at least
\[
 (.99)(.98)B^2/2-25B(B+1)/64-160k>7B^2/100
\]
pairs have good endpoints and smaller internal count. Their full count is below \((8/25+1/40)B<237n/2000\). Sum over the three classes. This proves the proposition. In particular this application lies outside a vanishing-exceptions hypothesis, even at the lower cutoff from [Wave 3, Theorem 1](../astra_w3_3_frontier3_spectral_and_lpcob_closure/report.md).


## 4. The degree-two conjecture fails

For an arc vector \(x\) put \((Dx)_e=\sum_{\triangle\ni e}\sum_{f\in\triangle} x_f\) over directed triangles. In this section \(D\) is an operator. The averaged program maximizes \(2\sum x_e\) for balanced \(0\le x\le1,\ Dx\le c\). Its dual objective for nonnegative \(w\) and free vertex potentials is
\[
 J(w,\theta)=\sum c_e w_e+\sum_{ij}(2+\theta_i-\theta_j-(Dw)_{ij})_+ .
\]
The operator is symmetric by exchanging the two arcs in each triangle. Multiplying the residuals by a balanced box vector and telescoping proves, even **without** \(Dx\le c\),
\[
 J(w,\theta)\ \ge\ 2\sum x_e-\sum_e w_e((Dx)_e-c_e)
 \ \ge\ 2\sum x_e-\lambda\sum w_e
 \quad\text{if }Dx-c\le\lambda\mathbf1 .                     \tag{8}
\]
For feasible \(x\) take \(\lambda=0\). For \(\theta=0\) the first inequality also holds for unbalanced box vectors. In particular every marking is then covered by an upper certificate because each triangle has sum at most one.

The proposed restriction uses outgoing and incoming weight sums \(R_i,B_i\) with \(R_i+B_i=2,\ \theta_i=(B_i-R_i)/2\). In particular \(\sum w=n\). Define
\[
 L_{ij}(w)=\sum_{z\in O_T(i)\cap O_T(j)}w_{jz}
             +\sum_{z\in I_T(i)\cap I_T(j)}w_{zi}.
\]
Partitioning the neighbors gives \((Dw)_{ij}=c_{ij}w_{ij}+R_j+B_i-L_{ij}(w)\), while \(2+\theta_i-\theta_j=B_i+R_j\). Thus
\[
 J=\sum c_e w_e+\sum(L_e(w)-c_e w_e)_+
  =\sum w_e(n-2-\tau_e)-\sum\min(c_e w_e,L_e(w)).               \tag{9}
\]
The last equality holds because in each transitive triple the two short sides contribute their weights to each other's \(L\), and the long side contributes nothing. This also proves symmetry of \(L\). Equation (9) is [U3, Eq. (1)](../astra_u3_frontier3_lpcob_weighted_eulerian_ch4/report.md).

### 4.1. Exact separation at order 27

**Theorem 4.** In \(P_9[P_3]\), replace each vertex of the nine-vertex rotation by a directed triangle with all cross pairs following the quotient. The minimum in (9) is \(378\). The same minimum holds with the single condition \(\sum w=27\) and completely free potentials. The unrestricted averaged maximum is \(342\), below \(m=351\).

Use the following constant values on each type of arc. The column \(x\) is a witness for (8), and \(y\) is a feasible averaged vector.

| Type | \(c\) | \(x\) | \(Dx-c\) | \(y\) | Restricted \(w\) | Unrestricted \(w'\) |
|---|---:|---:|---:|---:|---:|---:|
| Internal | 1 | 1 | 2 | \(1/3\) | 0 | \(2/3\) |
| Step 1 | 3 | 1 | 0 | 1 | 0 | 0 |
| Step 2 | 6 | 1 | 2 | 1 | 0 | 0 |
| Step 3 | 9 | \(1/3\) | 2 | 0 | 0 | 0 |
| Step 4 | 12 | 0 | 2 | 0 | \(1/3\) | \(1/3\) |

Every column is balanced by translation. A directed triangle is internal or uses three blocks. In \(P_9\) the step types are \((1,4,4),(2,3,4),(3,3,3)\), since steps sum to nine. At steps \(1,2,3,4\) the multiplicities of these types before scaling are respectively \((1,0,0),(0,2,0),(0,2,1),(2,2,0)\), by choosing the next step. Each multiplicity is multiplied by three. This verifies the entries, and \(y\) has triangle sums at most one. There are 27 internal arcs and 81 per cross step. Thus \(2\sum x=432\) and (8) gives \(432-54=378\). The restricted vector has incident total two and zero prescribed potential. Its cross coverages are \(2,2,2,6\) in step order. Its linear cost is \(324\), and only the 27 internal residuals of two remain. With \(w'\) the internal residuals vanish at extra cost 18. This attains \(342=2\sum y\), proving both optima.

In particular free potentials alone cannot repair this restriction. The witness \(x\) violates some averaged constraints and proves a lower bound on restricted certificates only. Replacing \(h\) of the nine inner triangles by transitive triples and setting \(x=0\) internally there preserves balance and all cross calculations. The lower bound becomes \(378-6h>351\) for \(1\le h\le4\), giving irregular examples.

### 4.2. An unbounded cost in total weight

**Theorem 5.** On the \(k\)-fold lexicographic power of \(P_9\), of order \(n=9^k\), the minimum total weight of a nonnegative certificate with \(J\le m\), even with free potentials, is exactly \(kn\). There is also a balanced binary marking of size \(m/2\).

An arc is determined at its first different coordinate. If there are \(b=9^j\) possible suffixes after that coordinate, each vertex has \(b\) outgoing arcs per step at that level. Every directed triangle is at a single level, since two equal blocks cannot form a cycle with a third one. The multiplicities above scale by \(b\). Mark steps 1 and 2 at each level, giving half the arcs and at most one per directed triangle. For a box witness also put \(1/(3b)\) on step 3 at each level. It is balanced, increases \(2\sum x\) by \(2n/3\) per level and has \(Dx-c\le2/3\) everywhere. In fact for step 3 the excess is \(b(5/(3b)-1)\le2/3\), and for steps 2 and 4 it is \(2/3\). Apply (8) to obtain \(\sum w\ge kn\). Conversely put weight \(1/b\) on step 4 at every level and zero elsewhere. With \(\theta=0\) the coverages are \(2,2,2,6\) and the cost \(4nb\) is the entire pair budget of the level. Its total weight is \(n\) per level. This proves the claim.

### 4.3. Exact LP controls

For independent tests of (9), we solved the following LP by exact integer dictionary pivots, with free \(z\) split into two nonnegative vectors.
\[
 \max 2\sum_i z_i,\qquad
 0\le u_e\le1,\qquad z_i+z_j\le c_e(1-u_e)+L_e(u)\quad(e=ij).    \tag{10}
\]
Indeed multiply the inequalities by any degree-two weights and sum. Symmetry of \(L\) bounds the resulting right side by \(\sum c_e w_e+\sum(L_e(w)-c_e w_e)_+\). The ordinary dual has the degree equations from the free \(z_i\) and costs the positive residuals from the upper bounds on \(u\). The verifier stores only the resulting basis masks and objective values. For the basic original columns and rows whose slacks are nonbasic it solves the square submatrix against the right side and its transpose against the objective. Other original variables and other row prices are set to zero. For every row of the table the checker constructs feasible \(z,u,w\) and recomputes equal objectives using both (9) and the triangle definition of \(J\). Thus the solver's stopping rule need not be trusted.

| Host | Score range | \(m\) | Exact restricted minimum |
|---|---:|---:|---:|
| \(T_{11}^{\rm noD}\) | 5 | 55 | \(32514/661\) |
| \(T_{13}^{(2,6,5)}\) | 6 | 78 | \(2192/29\) |
| \(T_{15}^{(3,6,6)}\) | 7 | 105 | \(31731501/310583\) |
| Two bands at 13 | 4–8 | 78 | \(29462512502489080711/445302542285085305\) |
| Spike at 17 | 5–11 | 136 | \(592/5\) |
| Skew at 17 | 2–14 | 136 | \(13242869/108426\) |
| Spread at 17 | 1–15 | 136 | \(19295/156\) |

All vertices are numbered from zero. In the order-11 control let \(X=(1,2,3), Z=(4,5,6)\) be cyclic triples and \(H=(7,8,9,10)\). Use \(X\to Z\to H\to X,\ 0\to Z\cup\{9,10\},\ X\cup\{7,8\}\to0\) and \(8\to7,9\to10,7\to9,10\to7,9\to8,10\to8\). The next two controls reverse the triangles \((0,2,8)\) and \((0,3,9)\) in their rotations. For two bands reverse \(i\to i+s\bmod13\) for \(s\in\{1,2,5,6\}\) when \((i^2+3is+5s+1)\bmod11<3\). Spike expands vertex zero of the order-11 control to a transitive seven. Skew substitutes transitive blocks of sizes \(8,5,2,1,1\) into \(P_5\). Spread starts in increasing transitive order and reverses pairs \(i<j\) with \((11i+7j)\bmod23=1\). The positive tests coexist with the exact failures above.


## 5. Both questions on the same prime hosts

**Theorem 6.** There are arbitrarily large prime irregular tournaments of order \(N\), with at least \(N/15000\) two-step paths for each ordered pair of distinct vertices and \(\Omega(N^2)\) arcs below \(N/8\), such that

* every nonnegative \(w\) of total weight \(N\), with any potentials, has \(J>\binom N2\), and
* an unrestricted dual with zero potentials has \(J<\binom N2\). In particular the explicit layering \(h=0\) works for **every** marking on these hosts.

A tournament is prime if no proper subset of size at least two is a module, a set seen uniformly by each outside vertex. The construction adapts the extension idea of [U3, §6](../astra_u3_frontier3_lpcob_weighted_eulerian_ch4/report.md), keeping a strict inequality in each direction.

**Proof.** Let \(b=4d+1\) with \(d\ge1\). On \(27b\) old vertices take \(P_9[P_3[P_b]]\). Add \(q\) new vertices forming \(Z=P_q\), \(q\ge5\) odd. For now allow arbitrary joins to \(Z\). Write \(N=27b+q,\ M_0=\binom{27b}2\).

Lift the witness \(x\) of Theorem 4 to each cross copy between the 27 blocks. Within each \(P_b\) put ones on steps \(1,\ldots,d\) and zero elsewhere. This is a balanced marking there, since two such steps plus a third of size at most \(2d\) cannot sum to \(b\). It contributes exactly the internal pair budget to twice the objective. Put zero on all new pairs. Balance is preserved. On old cross arcs the old excesses scale by \(b\). Triangles meeting the new vertices have at most one nonzero entry, so can only decrease excesses. Thus \(Dx-c\le2b\) and (8) at total weight \(N\) gives
\[
 J-\binom N2\ \ge\ 27b^2-29bq-\binom q2 .                         \tag{11}
\]
Indeed before extension \(2\sum x=M_0+(432-351)b^2\).

In the other direction lift \(w'\) of Theorem 4 divided by \(b\) on cross copies. On each inner \(P_b\) put unit weight on step \(2d\) only. This inner weight has incident degree two and zero potential, with \(\tau=2d-1\) on its support, so (9) bounds its cost by \(b(2d)=\binom b2\). The old cross cost scales by \(b^2\), because coverages stay constant and multiplicities scale. The cost before extension is at most \(M_0-9b^2\). The total weight is \(27b(1+2/3+1)=72b\). Extend by zero. The old linear cost increases by at most \(72bq\), old residuals cannot increase, and new residuals are at most two each. With zero potentials this gives
\[
 \binom N2-J\ \ge\ 9b^2-99bq-\binom q2 .                          \tag{12}
\]
Both margins are positive if \(b/21\le q\le b/20\), possible for all sufficiently large \(b\). Every pair within one of the nine outer classes has at most \(3b-2+q<N/8\) returns since old outside classes see it uniformly. Even order makes the host irregular.

It remains to choose the joins. Give each old vertex an independent fair-bit row on \(Z\), with ones pointing towards \(Z\). For old-to-old paths through \(Z\) there are \(q\) independent trials of probability \(1/4\). For new-to-new paths through the old vertices there are \(27b\) such trials. For a mixed pair count paths through \(Z\), giving \((q-1)/2\) independent trials of probability \(1/2\) in either direction. For \(L\) trials with probability at least \(1/4\), the chance of at most \(L/8\) successes is bounded by
\[
 2^{L/8}(7/8)^L
\]
by taking the expectation of \(2^{-X}\) for the success count \(X\). The base is below one since \(2\cdot7^8<8^8\). Each \(L\ge q/3\), so a union bound over fewer than \(N^2\) events gives a choice with every indicated count above \(q/24\ge N/15000\).

For primeness, \(P_q\) itself is prime. If a module contains the endpoints of an arc, every strict clockwise intermediate vertex distinguishes the endpoints and belongs to it. A nonsingleton module thus contains consecutive \(i,i+1\). The vertex \(i+(q+1)/2\) forms a triangle with them and is forced in. The two remaining clockwise intervals force the whole set. Any module in the extension intersects \(Z\) in a module of \(Z\). If disjoint, it cannot contain two old vertices since their rows differ. If it contains \(Z\), every old vertex must belong since its row is nonconstant. If its intersection is \(\{z\}\), a member outside \(Z\) would have to agree with \(z\) on \(Z\setminus\{z\}\), precluded by the mixed paths through \(Z\). This proves the theorem.

**Deterministic finite instance.** Take \(b=169,\ q=15,\ N=4578\). These parameters use (11) and (12) directly, with respective margins at least \(697527\) and \(5979\). For each old vertex in lexicographic order take the next seven-subset \(F\) of \(Z\) in lexicographic order satisfying
\[
 F\setminus(O_Z(i)\cup\{i\})\ne\varnothing,\qquad O_Z(i)\setminus F\ne\varnothing
 \quad(i\in Z).
\]
There are 6,330 choices, of which 4,563 are used. Distinct rows of the same weight provide the two old-to-old directions through \(Z\). The displayed conditions give the mixed directions. For every ordered pair \(i,j\) of distinct new vertices at least 722 chosen rows omit \(i\) and contain \(j\), checked by the program. Thus the same primeness argument applies and every ordered pair has at least one path, enough at this order. The instance also has \(3b-2+q<N/8\).


## 6. Reproduction and limits

From the directory containing this report, run

~~~sh
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error verify_astra_w4_3.py
~~~

The recorded run exited 0 in 1.69 seconds with peak RSS 21,120 KiB, no warnings and no bytecode cache. The verifier uses integers and rational numbers only. It checks the scalar signs and polynomial reductions in §2, tests the merge argument on 63 ordered examples using minimum orders from subset dynamic programming, and checks all 6,912 admissible markings over the eight oriented interiors of three labelled two-vertex blocks. It recovers the three classes in a 360-vertex example with one flipped join. It verifies both sides of the seven LP optima, the explicit witnesses on 27 vertices and on \(P_9[P_9]\), and the row conditions and two margins of the 4,578-vertex construction without materializing its triangles.

Those checks do not formally verify the universal proofs. The restrictions on the three-block theorem are sufficient conditions. A positive density of low counts alone is not covered by that argument. The failure of prescribed dual degrees is compatible with the averaged bound, including on the prime family above. No claim of optimality of the unrestricted factor is made.
