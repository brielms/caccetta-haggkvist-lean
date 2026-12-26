# Sharp counting balls, one exceptional arc and simultaneous tight deletions

**Pure DATG 106 · Direct all-cutoff strike 18**

## 1. Main theorem and conventions

The degree-five counting question has an affirmative answer. In fact every radius through the cutoff is exact on the boundary. This rules out all four proposed two-cell matrices. The proof forces equality at two steps, then propagates an upper bound and uses saturation. A separate backward-path contraction works at arbitrary degree with a specified reserve of girth. The one-arc and deletion results below are restrictions on hypothetical failures. They do not prove unrestricted Caccetta–Häggkvist (CH).

The starting points are [P103, §§2, 4–6 and Final](../astra_datg103_signed_three_value_r0_and_phi_max_strike16_allq/report.md), [P100, §§2, C, A, P and Final](../astra_datg100_tight_twin_free_mincut_peeling_strike13_allq/report.md) and [P93, §§1–5](../astra_datg93_one_inverse_r0_obstruction_and_modq_zerodiag_strike9_allq/report.md). A finite nonempty digraph is **free at \(q\)** if no positive closed walk has length at most \(q\), equivalently there is no such cycle. Thus \(q\ge2\) excludes loops and digons. Use tail rows \(A_{ij}=[i\to j]\), open exits \(O_i\), entrances \(I_i\), degrees \(d_i^\pm\), minima \(\delta^\pm\), and order \(n\). Write
\[
 H_j(x)=B_j(x)=\{y:\text{there is an }x\text{-to-}y\text{ walk of length }1,\ldots,j\},
 \quad L_j=H_j\setminus H_{j-1},\quad H_0=\varnothing .
\]
These are positive balls, with the root excluded through radius \(q\). For sets, \(\Gamma X=X\cup O(X)\) includes the starting set. The boundary is \(\partial X=\Gamma X\setminus X\). An arc is legal if it can be added preserving freeness. Saturation means every missing nonloop arc is illegal. An absent \(x\to y\) is legal precisely when \(y\) does not reach \(x\) within \(q-1\) steps.

**Theorem 1 (counting boundary).** For \(q\ge3\) assume \(d\ge1\) and either \(d\le5\) or \(q\ge2d-4\). If \(\delta^+\ge d\) and \(n\le qd+1\), then
\[
 n=qd+1,\qquad d_i^+=d_i^-=d,\qquad
 |H_j(i)|=jd \quad (1\le j\le q,\ i\in V).                    \tag{1}
\]
The graph is saturated. Section 5 extends (1) also to \(h=2d-q\ge5,\ 40h^2\le d\). At \(q=2\) the same statement holds by the orientation count and regularity of the resulting tournament. Indeed a missing arc has its reverse present and regularity forces a two-step path in its direction. For sharpness take steps \(1,\ldots,d\) on \(\mathbb Z/(qd+1)\). The sums through \(j\) steps fill the interval from 1 to \(jd\).

## 2. From half radii to the two-ball

### 2.1. Order estimates

For any split \(i+l=q\) the positive \(i\)-reach relation and the transpose of positive \(l\)-reach are disjoint. Thus
\[
          \sum_x (|H_i(x)|+|H_l(x)|)+G=n(n-1),                  \tag{2}
\]
where \(G\) counts ordered pairs of different vertices in neither relation. If both ball bounds \(id,ld\) hold pointwise at the counting boundary, they bind everywhere, \(G=0\) and \(n=qd+1\).

Here is the half-radius lemma from P100 §P.2 with its proof. If \(q\ge2d-4\), then **in any order** both bounds hold for \(i=\lfloor q/2\rfloor,\ l=\lceil q/2\rceil\), as do all earlier bounds. In particular \(n\ge qd+1\).

At a first deficient radius \(j\le l\) at a root set
\[
 e=jd-|H_j|\ge1,\quad b=|L_j|\le d-e,\quad c=|L_{j-1}|,\quad a=|H_{j-1}|=jd-e-b.
\]
Then \(j\ge2,\ c+b\le2d-e\). On \(H_{j-1}\) only the last \(c\) rows can lose exits, at most \(b\) each, and every row still has an exit. For a desired floor \(D\le d\), give each deficient row as many independent additional copies of a retained head as its deficiency. Make joins between fibers complete on old arcs. Projection preserves freeness and the floor now holds. At \(D=d-1,d\) the respective orders are at most
\[
                     a+c(b-1)_+,\qquad a+cb.                    \tag{3}
\]
Different copies in a fiber have no walk of length \(1,\ldots,q\) between them. This operation also works when \(e=0,\ b<d\).

First take \(q\ge2d-2\) and induct on \(d\). Degree one follows by walking, and \(q=2\) needs only radius one. For \(b=0\), \(a\le jd-1\le (2j-1)(d-1)\le q(d-1)\). For \(b\ge1\),
\[
 a+c(b-1)\le jd-2d+b(2d-1-b)\le jd+d^2-3d\le q(d-1).
\]
For \(j\le d-1\) the last inequality uses \(q\ge2d-2\), and for \(j\ge d\) the difference below \((2j-1)(d-1)\) is \((j-d)(d-2)+1\). Both contradict the lower-degree order bound.

For \(q=2d-4,2d-3\), \(q\ge3\), we have \(l=q-d+2\) and the preceding range holds at \(d-1\). Again \(b=0\) is impossible, and
\[
 q(d-1)+1\le a+c(b-1)\le jd-2d+b(2d-e-b).
\]
For \(j<l\) the last bound is at most \(q(d-1)-(2d-q)\), and for \(e\ge2\) it is at most \(q(d-1)+1-(2d-q)\). Thus only \(e=1,j=l\) can fail. Put \(\eta=[i=l]\). By (2) all such graphs have order at least \(qd-\eta\). Now (3) at floor \(d\) builds a graph of order
\[
 qd-\eta\le m\le ld-1-b+b(2d-1-b)\le ld-1+(d-1)^2=qd .
\]
It has \(T=m-a\ge d(d-2)+1+b-\eta>0\) additional copies on at most \(c\le2d-1\) targets. For odd \(q\), (2) allows no gap. For even \(q\), \(d\ge4\) and \(T\ge d(d-2)>2d-1\). If \(t_y\) are the added multiplicities, the gaps number at least \(\sum t_y(t_y+1)\ge T^2/c+T>2T\ge qd\ge m\), whereas (2) allows at most \(m\). This proves the lemma. Any completion with at least one copy has order at least \(qd+2\) in this range.

By the same degree-\(d\) completion at a first failure,
\[
 |H_j|\ge jd \quad(1\le j\le q-d+2,\ q\ge2d-4,\ d\ge2).
                                                                    \tag{4}
\]
Indeed its order would be at most \(jd-1+(d-1)^2=d(j+d-2)\le qd\). In particular degree two has growth through the cutoff.

### 2.2. Equality descends

Suppose \(q\ge 2d-4,\ q\ge4\) and \(n\le qd+1\). At \(h=\lfloor q/2\rfloor\), (2) gives equality everywhere. If \(|H_j|=jd\) but \(|H_{j-1}|>(j-1)d\), then \(b<d,\ c+b\le2d\). By (3) we get order at most
\[
              jd-b+b(2d-b)\le jd+d(d-1).
\]
This is impossible at \(j\le q-d+1\). Thus equality descends to two when \(q\ge2d-3\).

At \(q=2d-4,\ h=d-2\), suppose a strict surplus occurs at **both** \(h-1,h-2\). Then \(c+b\le2d-1\) and (3) improves to
\[
                hd-b+b(2d-1-b)\le hd+(d-1)^2=qd+1.
\]
With an added copy this is forbidden by (2), and without a copy the order is at most \(hd<qd+1\). Consequently one of the two earlier radii is exact. For \(d\ge6\) both are at least two, and the preceding descent applies. When \(h=2\) we already have equality.

For \(d=5,h=3,q=6\), if \(|H_2|=10+t>10,\ |H_3|=15\), the graph on \(H_2\) has floor \(t\). At \(t\ge3\) its order at most 15 contradicts the floor-three order bound 19. At \(t=2\) the order 12 is too small at floor two. At \(t=1\) keep the first layer and the last three points of a topological order of the six-point second layer, which is acyclic. The first rows retain at least two exits and those three points each keep at least one. Completing to two costs at most three copies, giving order at most eleven, again impossible.

### 2.3. The complementary pair two and three

For \(d=5,\ q=5\) the first layer after trimming to five exits is acyclic. Its sink supplies five new points, so \(|H_2|\ge10\). If \(|H_3|\le14\), write \(|H_2|=10+t\). Internally its floor is \(1+t\). For \(t\ge2\) the floor-three order bound is 16. For \(t=1\) we have equality in the floor-two order bound 11, impossible since the first rows keep five exits and (4) gives indegree at most two at order 11.

For \(t=0\) both five-point layers are acyclic. Every sink of the first hits the whole second, and every sink of the second must hit the first. Any head there of a back arc must be at distance at least four from its nearest first-layer sink, or the return via that sink is too short. A shortest such path exhausts the layer and has no skip. Only its first point can receive a back arc. It sends to at least four second-layer points, and these reach a sink in that layer which returns to it. A shortest such return uses at most two second-layer points since after the first they must be nonneighbors of the starting point. This is forbidden. Thus \(|H_3|\ge15\) and (2) gives \(|H_2|=10\) everywhere. Trimming only shrinks balls, so the equality conclusion holds also before trimming.

### 2.4. A capacity bound when the first layer can cycle

Work first with exactly \(d\) exits. At the split \(1+2=3\), a first-layer sink suffices for \(|H_2|\ge2d\), automatic at \(d\le3\). The following argument handles both remaining degrees \(4,5\). Put \(L=O_x\) and \(B=L_2(x)\). A deficient two-ball requires a sinkless \(L\). A shortest cycle has length at least four and is chordless. With an extra point on five vertices, its nonempty set of cycle successors excludes those points and their successors as possible cycle predecessors by triangle exclusion. Thus the extra point has at most three incident arcs unless it sends to the entire four-cycle. In particular some cycle vertex has internal outdegree one. Consequently every two-ball has size at least \(2d-1\), giving an ambient indegree cap \(d+1\) by \(n\le3d+1\).

At deficiency \(|B|=d-1\). The omitted entries of \(L\times B\) number \(M=e(L)-d\), where \(e(W)\) counts arcs internal to \(W\). At four this is zero, and at five it is at most two except for a point sending to a whole four-cycle. In that exceptional arrangement \(M=3\), all omissions in that one row. Always \(B\) sends nothing to \(L\). Indeed if \(b\to a\in L\), the row of \(a\) and those of all its successors in \(L\) must omit \(b\). The row of \(a\) would itself have at least two internal successors. This needs three different rows with omissions, impossible.

Write \(C=V\setminus(L\cup B)\), \(R=O(B)\cap C,\ r=|R|,\ h=e(B)\). Let \(e(Y,Z)\) count arcs from \(Y\) into \(Z\) for disjoint sets. For \(z\in R\) let \(m_z\) count the members of \(B\) missing \(z\). We have
\[
 |C|\le d+2,\quad \sum_{R}m_z=(d-1)r-d(d-1)+h,\quad
 e(R,B)\le d-1+M-h,\quad
 e(R,L\cup B)\ge r(r-3)/2.                                      \tag{5}
\]
For the last inequality, at most \(r(|C|-r)+\binom r2\) exits of \(R\) stay in \(C\). At most two \(m_z\)'s are zero. Such a point cannot hit \(L\) by triangles, or \(B\) by orientation. It must send to all but at most one of the other points of \(C\). Three such points would form a directed triangle.

Suppose \(M\le2\). Every hit from \(z\) to \(a\in L\) requires the row of \(a\) to omit all \(d-1-m_z\) members of \(B\) hitting \(z\). Hence \(z\) sends to at most \((m_z-1)_+\) points of \(L\), using \(M=0\) at four and \(M\le2\) at five. Summing gives
\[
 e(R,L\cup B)\le \sum_R m_z-r+2+d-1+M-h
 \le \begin{cases}2r-7&d=4,\\3r-12&d=5.\end{cases}
\]
Both are strictly below \(r(r-3)/2\) by completing the square.

It follows that **every** deficient root would have the same remaining pattern. Four vertices forming a cycle \(D_0\) send in full to \(B\), and the remaining point \(p\in L\) hits \(D_0\) and a single \(b_0\in B\). Now \(R\) cannot send to \(D_0\). At least \(5-d^+_B(b_0)\) of its points receive from \(b_0\), where the subscript denotes internal degree. Thus
\[
 e(R,L\cup B)\le r-5+d^+_B(b_0)+7-h\le r+2 .
\]
This excludes \(r\ge6\). We have \(r\ge4\) since a four-point oriented graph has a point of outdegree at most one. If \(r=4\), every point of \(B\) needs an internal exit, so \(B\) is a chordless four-cycle and all \(m_z=0\), impossible.

For \(r=5\), some \(b\in B\) must have indegree six, since otherwise the bound \(7-h\) improves to \(3-h\), giving at most \(r-2<r(r-3)/2\). Then \(|H_2(b)|\le9\), hence its exits include a four-cycle \(D_1\) sending in full to four new points \(B_1\). If any member of \(D_1\) is in \(B\), all of \(H_2(b)=O_b\cup B_1\) lies in \(B\cup R\) minus \(b\), only eight points. Thus \(D_1\subset R\). Its common heads avoid \(D_0\) and \(B\), the latter because four new entrances together with the four from \(D_0\) exceed six. They also avoid \(p\) since at least two members of \(R\) receive from \(b_0\). This leaves only \(C\setminus D_1\), of size at most three. This finishes the capacity argument.

Applying the lower bound to a trimming gives \(|H_2|\ge2d\) in the original graph too. At this split every indegree is now at most \(d\), so both degrees are \(d\), the order is \(3d+1\), and every two-ball binds. An additional legal arc would contradict the degree conclusion, proving saturation and therefore full reach through radius three.

### 2.5. Charging cyclic first layers to distinct surplus rows

At the split \(2+2=4,\ d=5\), trim to five exits. A deficient root again requires a cycle, now a chordless five-cycle \(L\) with all arcs to a common four-set \(B\). Every \(a\in L\) has \(|H_2(a)|\ge11\). It sees its next two cycle points, all of \(B\) and the five exits of a sink in \(B\), which avoid \(L\cup B\). Two such cycles intersecting at \(a\) coincide. The successor of \(a\) is forced since a different choice in \(B\) would have to send to the old successor, contradicting orientation. Iterate around the cycle.

If \(r\) roots share this first layer, their \(r(r-1)\) ordered pairs are gaps in (2). Indeed an inter-root path of length at most two closes by replacing its first tail by its endpoint. The unit deficits of these \(r\) roots cost \(2r\) in (2), strictly less than \(10+r(r-1)\) supplied by the five surplus points and the gaps. Distinct cycles have disjoint surplus sets and the groups of roots are disjoint. Equation (2) therefore forbids any deficiency. All two-balls have size ten, also before trimming by monotonicity followed by (2).

In fact **no first layer in a trimming contains a cycle**. Otherwise it is a five-cycle \(L\) with exterior \(B\) of size five, each cycle point omitting just one of \(B\). At most one \(b\in B\) can send to \(L\), since it needs three consecutive omissions to avoid cycles of lengths two through four. Call such a point bad. The omissions cannot all be equal by the definition of \(B\). Take consecutive points \(a,a'\) with different omissions, choosing \(a\) to omit the bad point if one exists by going to the end of a run. Then \(H_2(a)\) already contains two cycle points and all five of \(B\). The four members of \(B\) hit by \(a\) avoid \(L\), so each must have at least two exits in \(B\). They each have at least one among those four, impossible at this cutoff.

### 2.6. From equality at two to every radius

For \(q\ge4\) we have proved \(n=qd+1\) and \(|H_2(x)|=2d\) everywhere, with every first layer in every trimming acyclic, by size or §2.5. If any row has an extra exit, retain \(d+1\) there and \(d\) elsewhere. Its first layer must be cyclic, since a sink gives at least \(2d+1\) endpoints. Every \(d\)-subset is acyclic, so this is a chordless cycle of length \(d+1\). Each member sends to the same exterior \(d-1\) points by two-ball equality. They have a sink since \(d-1\le q\). From any cycle point one sees the next two, these \(d-1\) points, and that sink's \(d\) exits outside both sets, too many. For \(d=1\) the proposed cycle is already forbidden. Thus every row has size \(d\). This universal conclusion also proves saturation.

Choose a sink \(f(x)\) of the row of \(x\). Then
\[
 O(O_x)\subseteq O_x\cup O_{f(x)},\qquad
 H_j(x)=\bigcup_{t=0}^{j-1}O_{f^t(x)} .
\]
Indeed the sink supplies the whole second layer. The inclusion propagates the union formula by induction, with the other inclusion following along the chosen walk. Saturation gives \(H_q(x)=V\setminus\{x\}\). If \(y\ne x\) and \(y\not\to x\) this is immediate. If \(y\to x\), choose \(a\in O_x\setminus O_y\), possible since both sizes are \(d\) and \(x\) lies only in \(O_y\). Now \(a\ne y\), and saturation gives a walk from \(a\) to \(y\) of length at most \(q-1\). This argument applies also at the end of §2.4. The \(q\) rows in the union therefore cover \(qd\) different points and are disjoint. Counting predecessors outside \(H_{q-1}(x)\) gives \(d_x^-\le d\), hence equality by summing. This proves Theorem 1.

## 3. What the multi-contraction can pay for

**Theorem 2 (a single backward path).** Let \(d\ge3,\ m=d-2\). Take a free graph at \(Q\), trimmed to exactly \(d\) exits per row, and suppose \(k\ge3\) is a first deficient horizon for the bound \(dj\) across all roots. If \(Q\ge\max(2d-3,k+d-3)\), one can erase \(m\) vertices outside the first layer, reset the last layer, and produce a \((k-1)\)-free graph of floor \(d\) and order at most \(d(k-1)+1\). In particular no such deficiency exists if (1) holds for degree \(d\) at cutoff \(k-1\).

**Proof.** Write \(L=L_1,\ F=H_{k-1},\ Z=L_k\) at a deficient root. Since \(|H_k|\le dk-1\), each \(a\in L\) misses at most \(m\) other vertices of \(H_k\) through \(k-1\) steps. The walks stay in \(F\) until possibly the last step. No row of \(F\) enters the root.

Peel **all** sources of \(F\) iteratively. Some first vertex remains, since the last first vertex peeled would miss all \(d-1\) previously peeled first vertices. Every surviving first vertex misses every peeled vertex. It also misses its first \(m\) predecessors on any backward walk in the remaining core, since \((k-1)+m\le Q\). They exist, are distinct and avoid the peeled set. Hence nothing peeled. Each \(a\in L\) misses exactly the \(m\) points of such a backward chain. On any chain \(p_m\to\cdots\to p_1\to p_0=a\), each \(p_i\), \(0\le i<m\), has just the indicated predecessor in \(F\). An additional one is necessarily among the \(m\) points and must give a forward shortcut by girth. Extend the backward chain one further step, distinct since \(m+1\le Q\). This point would then reach \(a\) in at most \(m\) steps by the shortcut, impossible.

Walk backward from one first vertex until meeting \(m\) points outside \(L\). They appear by step \(d+m-1\le Q\), since all points are distinct. Erase these \(m\) points. Each consecutive erased run ends in the forward direction at a retained first vertex. Redirect all surviving entrances to that run to its endpoint. The uniqueness just proved means only the far end of a run can have an entrance from a retained row, and the retained endpoint had no other entrance. Targets are distinct and a loop would expand to a forbidden return.

Keep only the remaining vertices of \(H_k\), resetting each row of \(Z\) to \(L\). The floor is \(d\). Cycles through \(Z\) need at least \(k\) steps by layer labels. A simple cycle elsewhere expands at total cost at most \(m\), since each redirected target occurs at most once. The new order is at most \(dk-1-m=d(k-1)+1\). If (1) holds there, \(Z\) has at most one point since distinct reset points cannot reach one another in \(k-1\) steps. An untargeted member of \(L\) has at most one old entrance and at most one reset entrance, contradicting indegree \(d\). This covers empty \(Z\) as well. \(\square\)

**Exact accounting threshold.** At a deficiency of size \(e=dk-|H_k|\), erasing \(s\) vertices meets the smaller counting boundary by order exactly when \(s\ge d-1-e\). For the expansion proof with surviving base cutoff \(k-1\), a uniform budget on extra steps of \(Q-k+1\) suffices. More precisely, a simple cycle away from the reset of length \(l\le k-1\) gives a contradiction by expansion exactly if its cost is at most \(Q-l\). For unit deficiency the aggregate estimate \(s\le Q-k+1\) and the order estimate meet precisely at \(Q\ge k+d-3\). At \(k=Q-1\) they meet only through degree four. A cycle using all three erasures at degree five could expand from length \(k-1\) to \(Q+1\), which is allowed. This obstructs that inference alone. The condition \(Q\ge2d-3\) ensures enough distinct labels on one path.

In particular three contractions work through \(k=Q-2\) at five for \(Q\ge7\). In any order, (4) covers the earlier radii and Theorem 1 applies after resetting at \(k-1\). At six the four contractions give \(k=Q-3\) for \(Q\ge12\), and for all \(d\ge5,\ Q\ge3d-5\) the same calculation gives \(k=Q-d+3\), one step beyond (4). Apply (4) after trimming and then restore the original rows. For completeness the fivefold bound through \(Q-2\) also holds for \(5\le Q\le6\). At five use §2.3. At six a first failure at four has \(a\le19-b,\ c\le9-b\). If \(b\le2\), the floor on \(H_3\) is at least three, requiring order at least 19, and at equality its earlier rows of degree five contradict (1). Otherwise \(b=3,4\), and \(c\le6\) is acyclic. Discard the first \(\min(c,2)\) points of that layer in topological order. Earlier rows retain at least three exits and the remaining last rows keep at least \(5-b\). For \(c\ge2\) completion to three costs order at most \(19-b-2+(7-b)(b-2)\le19\), with equality requiring a copy, forbidden by (2). For \(c<2\) the order is already below 19. On the counting boundary (1) gives all radii without this reserve.

## 4. Weighted consequences and the four matrices

Put \(M=I+qA,\ J=\mathbf1\mathbf1^\top,\ N=M-J\). For probability columns the finite game value is
\[
 v_q=\max_w\min_i(Mw)_i=\min_p\max_j(M^\top p)_j .
\]
For equality separate the convex hull of the columns from the open orthant above the first optimum. The separating normal is nonnegative by unboundedness of the orthant, and normalization supplies the other optimum. The reverse inequality is pairing. Failure means \(Nx>0\) for some \(x\ge0\). At two, orientation gives \(x^\top Mx\le(\sum x_i)^2\), excluding failure. A positive tight pair has strictly positive probability columns \(w,p\) and \(Mw=M^\top p=\mathbf1\). Both laws are unique since \(M\equiv I\bmod q\). Any optimum against a positive equalizer binds everywhere by pairing. In either orientation the inverse image of ones has no zero entry since each adjugate numerator is one modulo \(q\).

A minimum failure minimizes order and then arc count at the given cutoff. At the least failure order every strict witness has full support by restriction. If \(Ny\ge0\) with a negative entry in \(y\), add a multiple of \(y\) to the witness up to the first zero, impossible. Apply this to both signs of a null vector and then to inverse columns. Thus \(T=N^{-1}\) exists and is nonnegative. Its adjugate numerator matrix is \((1-n)I+J\bmod q\) by cofactors at \(I-J\), giving positive off-diagonal entries. Both \(T\mathbf1,T^\top\mathbf1\) give strict witnesses in their respective orientations. A proper terminal strong component inherits failure, so the graph is strong. Reversal preserves minimality since any earlier failure can first be reduced to a least-order one and transposed. A module is a set with identical incidences in both directions to each outsider. Prime means there is no proper nonsingleton module.

**Counting failure.** If \(r^+=n-1-q\delta^+=0\), the degree \(d=\delta^+\) is positive by strength. In the range of (1) we would have \(N\mathbf1=0\). Thus necessarily
\[
                d\ge6,\qquad n\ge6q+1,\qquad q<2d-4 .
\]
The variable window in §5 additionally gives \(40(2d-q)^2>d\). The reversed conclusion holds for \(r^-=0\). At order \(qd+1\), a uniform tight law forces degree \(d\) on that side. Apply (1) in the corresponding direction. Both degrees and both uniform laws follow throughout this range. The uniform dual here is the ordinary regular-degree certificate, always with value one and unique uniform optima. The new boundary result establishes when this familiar uniform certificate applies.

**Theorem 3.** Every strong free graph at \(q\ge3,\ n=qd+1\) with a discrepant positive tight pair and two cells equitable for exits and entrances has \(d\ge6\).

We include the reduction of P103 §6.4. Let cell sizes be \(at,bt\) with \(\gcd(a,b)=1\). Cross exits are \(bc,ae\) by double counting, and internal degrees \(r_1,r_2\) agree in both directions. The class-constant subspace is invariant for both matrices, so both laws are constant there. Equality \(c=e\) would give identical restricted maps and laws. We may orient so \(1\le c<e\). Reversal interchanges \(c,e\).

Put \(l=\lfloor q/2\rfloor,\ f=l+1\). The cross graph satisfies
\[
                         f(c+e)\le2t.                            \tag{6}
\]
Choose from either shore a uniform random exit across. Uniform input gives uniform output. Denote the transition rows by \(P_x\), and let \(R_j(x)\) be the opposite points reachable at odd lengths at most \(2j-1\) using cross edges. For \(x,z\) on shore \(X\), \(1\le j<f\), one has
\[
 P_z(R_{j+1}(x))\ge \sum_{y:z\in R_j(y)}P_{xy}+P_z(O_{\rm cross}(x)).
\]
If the sum is positive then \(z\) is reachable from \(x\) within \(2j\) steps and the left side is one. No qualifying \(y\) is a cross exit of \(z\) by girth, and the two uniform rows have the same number of entries. Otherwise the inequality is direct. Average over independent uniform \(x,z\). The mean reachable fraction from \(X\) at step \(j+1\) is at least the reversed mean at \(j\) plus the initial cross density from \(X\). Adding both recurrences gives (6) since both final fractions are at most one.

Suppose \(d\le5\). If \(t<q\), (6) gives \(2t\ge3f\), excluding \(l=1,2\). On the shore of size \(ut,\ u=a,b\), take the alternating two-step relation in the orientation with final cross degree \(ue\). It is free at \(l\) and has that degree floor. For \(u=1,2\), (1) at degree \(2u\) gives \(ut\ge2ul+1\), contradicting \(t<q\). Hence \(a+b\ge7\) and \(n\ge21(q+1)/4\), too large.

As \(q\nmid t\), it remains that \(t>q\). The two centered equations yield
\[
 (at-1-qr_1)(bt-1-qr_2)=ab(qc-t)(qe-t).                        \tag{7}
\]
All four parenthesized factors have the same sign. Indeed the restricted matrix has negative left factors on the diagonal and \(b(qc-t),a(qe-t)\) off it, with both right and left positive null vectors (use cell masses on the left). Negative signs require \(t>qe\ge2q\), forcing \(a+b=2,\ d=5\) by order and parity. Both internal degrees would be at least three, impossible by (1) on a cell. Thus \(e>c\ge2,\ t\ge5(q+1)/4\), so \(a+b\le3\).

If \(a+b=3\), take \(a=1\) by relabeling and reversing together if needed. For \(d\le4\), \(t\le(4q+1)/3\) gives \(q\ge11\), but the two-step relation gives \(t\ge3l+1>(4q+1)/3\). For \(d=5,\ e\ge4\), (6) gives \(t\ge3f\), hence \(q\ge7\). The same relation gives \(t\ge4l+1>(5q+1)/3\). Thus \(c=2,e=3\), and (7) becomes
\[
 (5q-2-3qr_1)(10q-1-3qr_2)=2(q-1)(4q-1).
\]
Positivity gives \(r_1\le1,r_2\le3\). At \(r_1=0\) the required second factor is strictly between \(q-1\) and \(4q-1\), so \(r_1=1,\ r_2=2\).

For \(a+b=2\), \(d\) is odd and at least three. Write \(A_i=d-2r_i,\ u=2c-d,\ v=2e-d\). These are positive odd integers with \(A_i\le d,\ u<v,\ u+v\le2d-2\) by (6). We need
\[
                (qA_1-1)(qA_2-1)=(qu-1)(qv-1).
\]
At three the only pair is \((1,3)\). At five the only pair with \(v>5\) is \((1,7)\), whose product lies strictly between \((q-1)(5q-1)\) and \((3q-1)^2\). The six unordered products from \(1,3,5\) are strictly ordered as \(11,13,15,33,35,55\), using concatenation for the two indices. Thus \(\{A_1,A_2\}=\{u,v\}\), forcing either all outdegrees or all indegrees equal to \(d\). At three (1) contradicts discrepancy. At five orient for uniform right law and relabel for \(c<e\).

The proposed profiles have the following degrees per vertex, including internal entrances.

| Size ratio | Exit rows | Indegrees | Decision for every \(q\ge3\) |
|---|---|---|---|
| \(1:1\) | \((2,3),(4,1)\) | \(6,4\) | impossible |
| \(1:1\) | \((2,3),(5,0)\) | \(7,3\) | impossible |
| \(1:1\) | \((1,4),(5,0)\) | \(6,4\) | impossible |
| \(1:2\) | \((1,4),(3,2)\) | \(7,4\) | impossible |

Every exit row sums to five. Each indegree pair contradicts (1) without any assumption on the laws. This proves Theorem 3.

## 5. Gate 17 and the one-arc problem

Here \(G\) is strong, free, \(D\)-outregular, \(n=qD+1\), and the proposed configuration is
\[
 I(x)=P,\quad I(y)=P\sqcup\{x\},\quad
 O(x)=R\sqcup\{y\},\quad O(y)=R\sqcup\{z\}=:T .
\]
The points \(x,y,z\) are distinct. At \(q=2\) the degree sum forces a regular tournament, contradicting the two indegrees. Take \(q\ge3\). Put \(k=\kappa(G)\), the minimum of \(b(X)=|\Gamma X|-|X|\) over nonempty sets with \(\Gamma X=X\cup O(X)\ne V\). This also equals the minimum number of deletions destroying strength, by removing a boundary in one direction and taking a terminal component after a separating deletion in the other. It is invariant under reversal. All arguments in this section allow arbitrary indegrees and do not need primeness or injectivity.

### The pair and the correct inverse

Put \(H=G-x\), and let \(G_0\) replace \(x\to y\) by \(x\to z\). The latter graph duplicates \(y\) in \(H\) with no arc between the copies. Projection to \(H\) proves freeness. No positive walk of length at most \(q\) joins the copies. Moreover \(\kappa(G_0)\ge k\). After fewer than \(k\) deletions, if both copies survive, a walk in the surviving original graph projects to one identifying the copies and suppressing \(x\to y\). To end at either copy use a surviving member of \(P\), which exists since \(|P|\ge k\). Paths from a copy can start using any original projected exit. This proves strength. If only \(x\) survives its exits have only increased, and if \(x\) is deleted there was no change.

For \(0\le i\le q-2\), the sets
\[
 \Gamma^i T,\quad (\Gamma^-)^{q-2-i}P,\quad \{x,y\}
\]
are disjoint in \(G_0\), by closing short walks through \(y\). The first two sets are identical to the corresponding ones in \(G\), because the walks cannot encounter the changed arc. Here and below a superscript minus means reverse expansion. Subtracting the two initial sizes and \((q-2)k\) from their combined size gives the excess \(e_i\ge0\). Hence exactly as in P100 (6),
\[
 |P|-k+e_i\le(q-1)(D-k)-1.                                      \tag{G1}
\]
In particular \(k<D\).

The uniform right law on \(G\) forces every passing dual to bind in every column. The matrix \(M=I+qA\) is invertible and its transpose solution at ones is nonzero in every coordinate by reduction modulo \(q\). A passing dual would therefore be positive, yet the column at \(y\) minus the column at \(x\) has load \(p_y+(q-1)p_x>0\). Thus \(v_q(G)>1\). Importantly, \(N_G=M_G-J\) kills ones. There is no centered inverse on \(G\).

**Inverse dichotomy.** Write \(B=N_H\), \(Q=B^{-1}\), \(a=\mathbf1+e_y\) on \(H\). Then
\[
 B a=e_y,\qquad Q_{:y}=a.                                         \tag{G2}
\]
In fact \(\det B\equiv1-qD\equiv1\bmod q\), and all entries of \(Q\) are nonzero since its adjugate reduces to \(I+J\bmod q\) and \(q\ge3\). The score assertion follows by counting the missing head precisely at the rows of \(P\) and giving \(y\) double mass. Thus \(H\) has a strict positive witness \(a+\epsilon Q\mathbf1\) for all sufficiently small \(\epsilon>0\). It has the following stronger alternative.

* If any entry of \(Q\) is negative, a strict weighted failure exists on an induced subgraph of \(G-x\) of order at most \(qD-1\). Indeed add a nonnegative multiple of a column with a negative entry to this witness, stopping at the first coordinate zero. All centered scores remain positive. Restrict to the support.
* Otherwise \(Q>0\). The twin graph \(G_0\) necessarily has a positive tight pair. More precisely, all \(D+1\) choices for the omitted head of \(x\) in \(T\cup\{y\}\) have explicit signed left equalizers. Normalize the entry at \(x\) to one temporarily. The remaining row, indexed by \(H\), is
\[
 r^{\rm twin}=Q_{y:}-e_y^\top,\qquad
 r^{s}=q Q_{s:}-(q-1)Q_{y:}-e_y^\top\quad(s\in T) .                \tag{G3}
\]
For the twin choice it is strictly positive with entry one at \(y\). For every other choice the entry at \(y\) is \(1-q\). Indeed the \(x\)-row of the centered matrix restricted to \(H\) is \(B_{y:}-e_y^\top\) in the twin case, plus \(q(e_y-e_s)^\top\) in the other cases. Multiplication proves the equations on \(H\), and the missing column follows since the full centered matrix kills ones. The total is nonzero by invertibility of the corresponding uncentered matrix. Dividing by it gives the load-one solution. All choices are free by projecting to \(H\) and suppressing the internal step. For each \(s\in T\), removing \(y\to s\) in \(H\) has a strictly positive dual with strict slack in column \(s\). Indeed \(Q_{s:}(B-qe_y e_s^\top)=(1-q)e_s^\top\) by (G2), and one normalizes by its sum. This is a consequence conditional on the inverse signs of the hypothetical obstruction.

The conditional dual just given precludes a positive tight pair on that arc deletion, since the strict slack pairs strictly with any positive right law. Its prerequisite is the hypothetical one-arc obstruction with positive inverse on the smaller graph.

In particular if the least weighted failure order is \(qD\), the second branch is obligatory. The following integral restriction on the same branch also applies to sets other than return cuts. For nonempty \(U\subsetneq V(H)\), put \(m=|U|\). Then some row \(i\) has
\[
 [i\in U]+q|O_H(i)\cap U|<m
\]
and another has a strict reverse inequality. Otherwise either \(B\mathbf1_U\) or \(-B\mathbf1_U\) is nonnegative and nonzero. Its image under \(Q>0\) would be strictly positive, impossible in either case. Thus, for example, every \(qt+1\) columns in a proper subset must be hit together at least \(t+1\) times by some row. Failure of this test forces the smaller induced obstruction in the first branch. None of these deductions presumes that the weighted minimum coincides with a minimum in the original order problem.

### Return cuts that charge both copies

The following strengthens the layer test in a different direction. Work in \(G_0\). Among \(F\subseteq V\setminus(\{x,y\}\cup P)\) minimize
\[
 r=\big|(T\cup O(F))\setminus F\big|,\qquad
 C=(T\cup O(F))\setminus F,\quad f=|F| .
\]
This is the cost of the boundary of \(\{x,y\}\cup F\). It is at least \(k\) since both copies have no predecessors in this set, and if the expansion is full its size cost is at least \(|P|\). All forward increments out of \(T\) in (G1) are at least \(r\), by using the preceding ball of \(T\) for \(F\). Likewise all reverse increments from \(P\) are at least \(r\). Indeed if \(W=(\Gamma^-)^jP\), \(0\le j\le q-3\), then \(V\setminus\Gamma^-W\) contains both copies, misses \(P\), and has forward boundary at most \(b^-(W)\). Also \(r\le|P|\) by using \(F=V\setminus(P\cup\{x,y\})\). Thus (G1) holds with \(r\) and the correspondingly recomputed excess, and \(r\le D-1\).

Choose \(F\) inclusion-minimal at this value. In particular \(F\ne\varnothing\), since the empty choice costs \(D\). Put \(c=D-k,\ d_0=D-r\). The internal outdegree floor on \(F\) is \(d_0\). When \(c=2,3\) this gives \(f\ge qd_0+1\) by the small-degree bounds. The same argument applies up to \(c=5\) with the counting-boundary results. If \(r=k\), then \(F\) is itself a forward fragment, since \(O(F)\setminus F\subseteq C\) and its expansion misses the copies.

Here is an additional constraint on actual short returns. Join \(s\in C\) to \(w\in F\cup\{x,y\}\) whenever \(\operatorname{dist}(s,w)\le q-1\). Each edge charges a missing exit \(w\not\to s\). For \(c\le5\) define
\[
 L(u)=u+\max\{k,D-\lfloor(u-1)/q\rfloor\},\qquad
 \eta=L^{q-1}(r)-r-(q-1)k\ge0 .
\]
The exponent denotes iteration. A maximum matching has size at least
\[
 \boxed{\ \min\{r,f+2,\ f+1-qd_0-(q-1)(r-k)+\eta\}.\ }             \tag{G4}
\]
To prove it, take any nonempty \(U\subseteq C\). If some vertex of \(F\cup\{x,y\}\) is missed by \(\Gamma^{q-1}U\), each expansion is proper. At current size \(u\) the boundary is at least \(k\). For \(u\le qc\), some row has internal outdegree at most \(\lfloor(u-1)/q\rfloor\) by the bound for degree \(1+\lfloor(u-1)/q\rfloor\le c\). Thus growth is at least \(L\). The iterates are nondecreasing with successive differences at most one. With \(R(U)\) the neighbors in the matching problem, it follows that
\[
 r-|U|+|R(U)|\ge L^{q-1}(r)-n+f+2.
\]
This is the last quantity in (G4). Full coverage and the empty set give the other two bounds. For a maximum matching start at unmatched left vertices and follow unmatched edges rightwards and matched edges leftwards. Every reached right vertex is matched, by maximal size, and its partner is reached. The reached left set \(U\) therefore gives equality of the matching size with \(r-|U|+|R(U)|\), as required.

Write \(m\) for the number of nonfull rows of \(F\), those missing at least one target of \(C\), and \(\beta=|C\setminus T|\). The right side of (G4) is at most \(m+\min(2,\beta)\). At \(r=k,\ f=qc+t\), its last entry is \(t+1+\eta\). The two copies supply two additional required matches relative to the same calculation on \(F\) alone. In particular at \(t=1\) all rows of \(F\) are full by boundary regularity.

**A stronger endpoint restriction.** If \(r=k,\ f=qc+1,\ c=2,3\), then
\[
 k\ge qc+1,\qquad
 |T\cap F|=c+\beta,\qquad
 \beta\ge\max\!\left(2,\left\lceil\frac{q(c+2)+2-k}{2}\right\rceil\right).    \tag{G5}
\]
Indeed \(\Gamma^{q-1} C\) misses \(F\) because every member sends to every point of \(C\). Its \(q\) layers starting with \(C=C_1\) have size \(k\) each by connectivity and counting. They cover \(V\setminus F\). Each predecessor outside \(F\) of a point of \(F\) belongs to \(C_q\), by the same return constraint. This includes both copies since \(|T\cap F|\ge c\). The first layer has internal minimum outdegree \(c\), so \(k\ge qc+1\). Each consecutive pair \(C_i,C_{i+1}\) admits a perfect matching of forward arcs. In fact expanding \(F\cup C_1\cup\cdots\cup C_{i-1}\cup U\) for \(U\subseteq C_i\) leaves boundary contained in \(C_i\setminus U\) together with the targets of \(U\) in \(C_{i+1}\). For the last step, if some target there is missed the boundary floor still applies, and if none is missed there is nothing to prove. Thus every \(U\) has at least \(|U|\) targets, which suffices by the alternating-path argument above.

Follow these matchings backwards from the two copies. Their distinct ancestors in \(C\) are both missed by \(T\), so \(\beta\ge2\). Their two distinct ancestors in \(C_2\) receive no arc from \(C\cap T\), since that would close within \(q\) steps. Thus all rows in \(C\cap T\) have internal degree at least \(c+2\). To bring the others to that floor add at most two independent copies of a retained successor for each deficient row in \(C\), using complete joins along internal arcs of \(C\). This is free by projection. Its order is at most \(k+2\beta\), and at least \(q(c+2)+1\) by the degree-four or degree-five bound. If any copy was added, equality is impossible. At equality the indegrees are \(c+2\), and the positive \((q-1)\)-ball at the copied vertex misses its clone as well as itself and its predecessors, contradicting the same bound. If no copy was added then \(k\ge q(c+2)+1\) and \(\beta\ge2\) suffices directly. This proves (G5).

These restrictions do not contradict all alternatives in (G1). In particular \(r=k+1\) remains a separate possibility at \(k=D-2\), and the endpoint hypothesis on \(f\) in (G5) cannot simply be dropped.

### A smaller weighted failure at a full return cut

There is a further consequence linking the inverse in (G2) to the cut, **including \(r>k\)**. If \(d_0\) is in the range of (1) and \(f=qd_0+1\), then there is a free strict weighted failure on exactly \(qr\) vertices. Indeed every row of \(F\) sends to all of \(C\) by (1) inside \(F\). These are still its common exterior exits in \(H\), since \(F\) avoids \(P\). Collapse \(F\) in \(H\), retaining every entrance that occurs. A simple cycle through the point lifts by using the member at which it enters. Apply the positive strict witness of (G2) and aggregate its coordinates on \(F\). Every outside centered score weakly increases. The score at the new point equals the mean of the old centered scores on \(F\), since the internal indegrees are \(d_0\) and \(f=1+qd_0\). It too is strict. The order is \(qD-f+1=qr\).

More generally if every row of \(F\) is full, either \(H[F]\) fails or this quotient fails. In the passing case average the old rows with a passing internal dual. The internal contribution before centering is at most the mass on \(F\), so the new centered score is at least this strictly positive average. The cut and quotient are proper since \(P\ne\varnothing\) and \(d_0\ge1\). Thus if \(qD\) is the least weighted failure order, every such \(F\) has a nonfull row, and \(f\ge q(D-r)+2\) for \(D-k\le5\). This reasoning cannot assume \(qD\) minimal on a general Gate 17 input. The quotient calculation is also an explicit alternative when the signs of the inverse alone allow the twin equalizer.

### Transferring the entire P100 degree window to the tight order

**Theorem.** The proposed arc is excluded at every connectivity for \(D\le5\) by Theorem 1, since the indegrees of the two points differ. It is also impossible for
\[
 q\ge2D-4\quad\text{or}\quad h=2D-q\ge5,\quad 40h^2\le D .        \tag{G6}
\]
In the second range, at \(n\le qD+1\) every free graph of minimum outdegree at least \(D\) has \(n=qD+1\) and \(|H_j(x)|\ge jD\) for **every** \(j\le D\). In particular at the complementary half radii there are no missing ordered pairs. This excludes \(G_0\) by the missing pair of copies. The first range follows already from the half-radius lemma in §2.

Here is a proof adapting [P100, §§P.3–P.5](../astra_datg100_tight_twin_free_mincut_peeling_strike13_allq/report.md). In the second range select a counterexample of minimum order at this fixed degree \(D\) and cutoff, trimming to \(D\) exits. Every free graph of this minimum degree has order at least the chosen \(n\), since a smaller one would violate the order assertion. Write
\[
 r_0=qD-n\ge-1,\quad p=q-D=D-h,\quad i=\lfloor q/2\rfloor,\quad
 l=\lceil q/2\rceil,\quad t=l-p,\quad s=i-p .
\]
We can assume \(r_0\le q-2\). Indeed prove the result by induction on \(D\) at the fixed cutoff. The preceding degree remains in the combined window since \(40h^2\le D\) is \(80h^2-h\le q\) for positive \(h\). Deleting one vertex leaves floor \(D-1\), so \(n-1\ge q(D-1)+1\) by that order assertion.

At a fixed root suppress its name and put \(D_j=jD-|H_j|\), \(C_j=\max_{0\le m\le j}D_m\). At a positive jump \(z=C_j-C_{j-1}\) for \(j\le D\) one has \(j\ge2,\ D_j=C_j\ge z\). Set \(b=|L_j|=D-v,\ c'=|L_{j-1}|\). Then \(v\ge z,\ b+c'\le2D-z\) by differencing against the two earlier radii. Let \(M'\) count missing arcs between these consecutive layers in the forward direction. On \(H_{j-1}\) only the last rows lose exits. As in (3), completing them by copies costs at most \(c'b-M'\), the number of lost exits. Every row retains a successor because \(b<D\). The resulting order is at least \(n\), giving
\[
 \begin{aligned}
 M'&\le(j-p-1-z)D+r_0-D_j+(z+1)v-v^2,\\
 (p+1+z-j)D&\le r_0+(z+1)^2/4 . 
 \end{aligned}\tag{G7}
\]
In particular \(z\le h+1\), since at \(z=h+2\) the left side less the square term is at least \(3D-(h+3)^2/4>2D\) and is increasing through \(z=D\). Thus the right side is less than \(3D\), so \(z\le j-p+1\). Summing the jumps, then using (2), gives
\[
 r_0+1\le\binom{t+2}2+\binom{s+2}2\le(h+3)^2/4 .
\]
Now \(r_0+(z+1)^2/4<D\), so \(z\le j-p-1\). Consequently
\[
 C_j\le\binom{(j-p)_+}2,\qquad r_0+1\le\binom t2+\binom s2\le h^2/4 .
\]
The first line of (G7) and \(v\le D\) imply \(M'+(v-1)^2\le(h-2)D+r_0\). Also \(c'\ge D-h+1\), since \(c'(D-v)\ge(D-h+1)D-r_0-v+D_j\) by the same completion and the right side exceeds \((D-h+1)(D-v)\). Hence
\[
 v\le D/16,\quad c'\ge(1-1/180)D,\quad
 M'/D^2\le 1/320+1/57600.
\]
Indeed \(D\ge360,\ 8(h-2)\le h^2,\ r_0\le D/160,\ (h-1)/D\le1/180\), and \((1/16-1/360)^2>1/320+1/57600\). In \(L_{j-1}\) keep the set \(A'\) of rows missing at most \(D/24\) cells. There are at least \(c'-24M'/D\ge11D/12\) such rows, with at least \(b-D/12\) common targets for each pair.

For each vertex \(u\) let \(m_u\) count other points not reached in either direction within \(l\) steps relative to \(u\). Set \(P_u=(-D_l(u))_+\), \(w_u=\min(D/24,m_u+P_u)\). We claim that each jump requires
\[
                      \sum_{u\in A'} w_u\ge D^2/128 .             \tag{G8}
\]
For \(u,v'\in A'\) their closed \(l\)-balls both contain all closed \((l-1)\)-balls of their common targets. Each smaller ball has at least \(1+(l-1)D-E\) points, \(E=\binom{t-1}2\le D/320\). On \(f'\) common targets, reach through \(l-1\) is oriented, so some such ball misses at least \((f'-1)/2\) targets also in the union. Thus, writing \(Z_u=\{u\}\cup H_l(u)\),
\[
 |Z_u\setminus Z_{v'}|
 \le D+E-(b-D/12-1)/2+P_u\le 7D/12-1+P_u .
\]
The last numerical estimate follows from
\((1/2+1/32+1/24+1/320)D+1/2\le7D/12-1\).
For \(0\le a<D/24\) keep \(Y=\{u\in A':m_u+P_u\le a\}\), and draw the positive \(l\)-reach relation there. Every such reach has length at most \(5D/8\). Indeed along a shortest path of length \(b'\le l\), the last \(\min(b',q-l)\) points before its endpoint lie in the displayed set difference, and \(q-l>5D/8\). As \(3(5D/8)\le q\), the relation on \(Y\) is oriented and triangle-free.

For nonempty \(Y\) take a vertex \(u\) of maximum outdegree in this relation. Each predecessor must send to all but at most \(a\) successors of \(u\) by triangle exclusion, leaving at most \(a-1\) exits among the predecessors. If the predecessor set has size \(b'>0\), its average internal degree is at least \((b'-1-a)/2\), giving \(b'\le3a\). In reverse a vertex \(v'\) of maximum indegree has outdegree at most \(3a\). Subtracting their closed reach counts on \(Y\) gives
\[
 |Y|-1-6a-m_u\le 7D/12-1+P_u,\qquad |Y|\le7D/12+7a .
\]
Integrate the step function \(|A'|-|Y|\) from 0 to \(D/24\). The lower bound is \((11D/12-7D/12)D/24-7(D/24)^2/2=D^2/128\), proving (G8).

Set \(T_a=\sum_u C_{p+a}(u)\). The pairs counted by \(m_u\) are gaps in (2), so
\[
 \sum_u w_u+n(r_0+1)\le\sum_u(D_i(u)+D_l(u)+P_u)\le2T_t .
\]
At tight order this need not itself give a positive right side. The counterexample assumption gives \(T_h>0\) directly, either from (2) at smaller order or from a deficient radius. For \(2\le a\le h\) multiply (G8) by each jump size and interchange roots with marked endpoints. Using \(z\le j-p-1\) gives
\[
 \frac{D^2}{128} T_a
 \le\sum_u w_u\sum_{b'=1}^{a-1} b'|L^-_{p+b'}(u)|
 \le\binom a2 D\sum_u w_u+3(a-1)(D/24)T_h .
\]
For the last step write \(F_j(u)=|H^-_j(u)|\), where the superscript minus on a ball or layer denotes reversal. At \(p\le j\le D\), disjointness and \(r_0\ge-1\) give \(F_j(u)\le jD+C_D(u)\). By transposition \(\sum_u(jD-F_j(u))=\sum_u D_j(u)\le T_h\), so the sum of positive parts is at most \(2T_h\). Express the inner layer sum as \(\sum_{b'=0}^{a-2}(F_{p+a-1}-F_{p+b'})\) and apply these estimates and \(w_u\le D/24\).

At \(a=h\) this gives
\[
 (1/128-(h-1)/(8D))T_h\le h(h-1)T_t/D .
\]
Thus \(0<T_h<4T_t\) by the bounds on \(h,D\). At \(a=t\) it gives
\(1/128\le t(t-1)/D+(t-1)/(2D)\le1/160+1/720<1/128\), a contradiction. This proves the sharp-order extension of (G6). The large-degree range outside (G6) at connectivity deficits two and three remains open.

**The full boundary conclusion in the second range of (G6).** The no-jump result gives the ball lower bounds through radius \(D\), also on the untrimmed graph by monotonicity. Apply (2) at the split \(p+D=q\). Equality holds at radius \(p=q-D\ge2\) at every root. The first paragraph of §2.2 now descends directly to two, since the degree-\(D\) order bound at this cutoff has just been proved and \(p\le q-D+1\). Every trimmed first layer is acyclic by size. Section 2.6 finishes (1). This argument only uses the special window to obtain the order and complementary ball bounds.

### Sharp controls one vertex above the requested order

For **all** \(q\ge3,\ D\ge5,\ c=2,3\) there is a prime, strong, free, \(D\)-outregular graph with both open maps injective, the proposed configuration and \(k=D-c\) on \(qD+2\) vertices. Every split attains \(|P|-k+e_i=(q-1)c\). These controls establish the importance of the single unit of order in (G1). They are outside the gate.

On \(m=qD+1\) circular positions use steps \(1,\ldots,D\), set \(y=0\), and add \(x\) with row \(\{0,2,3,\ldots,D\}\). At each position \(-j\) for \(1\le j\le D\), replace one head by \(x\). Remove head \(1\) for \(j\le c\), and head \(-j+1\) for \(j>c\). All other rows are unchanged. Sending \(x\) to zero and suppressing \(x\to0\) projects any return to a positive return on the original circle. This proves freeness, and \(z=1,\ P=\{-D,\ldots,-1\}\). The two split balls are exactly \([1,(i+1)D]\) and \([m-(q-1-i)D,m-1]\) on the circular labels represented in \([0,m-1]\). Indeed all forward steps before the final expansion start before \(P\), and the reverse expansions acquire all the earlier consecutive positions from unchanged rows. This proves the split equalities.

Point 1 has indegree \(D-c\). Remove fewer than \(D-c\) vertices. From any surviving circular start consider reach using the surviving circular graph alone. There cannot be two consecutive unreached survivors in circular order, since after a reached survivor the next two survivors lie within \(D\) positions and at most one arc was removed from that row. For a missed survivor other than 1, its preceding three circular survivors are within \(D\) positions. At least two are reached, the nearest one and at least one of the preceding two. Only one incoming circular arc at most was removed there. This is impossible. Point 1 if present then has a surviving circular predecessor, so is reached too. If \(x\) survives, its original entrance and exit sets both have size \(D\), so it belongs to the same component.

Every circular row retains its step \(D\), since \(c<D-1\). Thus different circular tails have different exit sets. Equality would require each of the two shifted endpoints to lie in the other's length-\(D\) interval, impossible on \(m>2D\). The same test with predecessors at step \(D\) distinguishes different circular heads. The exits of \(x\) include 0 and omit \(x\), which distinguishes them from every circular row hitting 0. Its entrance set differs from that of 0 and cannot equal that of another circular head by the same step-\(D\) test.

Finally a proper nonsingleton module has a common outside predecessor by strength. Its projection therefore lies in a cyclic interval of span at most \(D\), even if the predecessor is \(x\). If the extremal projected positions there are \(a,b\) at positive forward distance at most \(D\), the circular point \(a-D\) is outside, sees the member at \(a\) (also \(x\) if \(a=0\)), and misses the member at \(b\). This contradicts modularity. A module projecting to only one position would be \(\{x,0\}\), distinguished by 1. This proves the controls.

**Finite controls.** The verifier checks the two families above at \(D=5,\ 3\le q\le7\), including all 40 splits, module closure from every pair, and strong connectivity after every deletion of fewer than \(k\) points. For (G2)–(G3) the two signs of the inverse are exercised on explicitly **nonfree** algebraic examples at order \(qD\) before adjoining \(x\). Start with the circular steps \(1,\ldots,D\) and \(y=0\). At \(D=2\) replace the last two rows by \(\{-1,1\},\{0\}\). At \(D=3\) remove head 1 at \(-1\) and head \(-j+1\) at \(-j\) for \(j=2,3\). These test five positive and five mixed inverse matrices and 35 equalizers. The matching calculation is checked on all \(3\)-by-\(4\) bipartite graphs. The inequalities for (G6)–(G8) are checked as rational constants with 1,020 additional substitutions \(D=40h^2\). These controls supply no example at the forbidden order with the required girth.

## 6. Simultaneous zero diagonal

Throughout this section take an order-then-arc minimum with \(T_{ii}=0\) at every vertex. The excess vectors are \(u=d^+-\delta^+\mathbf1,\ v=d^--\delta^-\mathbf1\), and at equal minima \(E=\sum u_i=\sum v_i\). The starting reduction to the final excess-six profile is the result of P103 Theorem 5.1. We analyze that profile directly. The subsequent four-exception argument is independent of the excess-six analysis.

### 6.1. The excess-six residue, two further digits and prime deletions

We assume a minimum weighted failure at cutoff three with simultaneous zero diagonal, \(n=3t+2,\ \delta^+=\delta^-=t\), and exceptional excess vectors
\[
 u_S=(1,1,2,2),\qquad v_S=(2,2,1,1)
\]
on labels \(0,1,2,3\), extended by zero on \(U=V\setminus S\). Either \(S\) is independent or its arcs, after possible reversal and relabeling, are \(0\to2\to1,\ 0\to1\). In this section \(K=A-A^\top\).

**Theorem.** Every one-vertex deletion is itself strong, prime, positive tight and discrepant. With \(t=t_0+27j\) the necessary bounds are
\[
\begin{array}{c|rrr}
 S&t_0& j\text{ at least}&n\text{ at least}\\\hline
 \text{independent}&12&1&119\\
 \text{triple and isolate}&30&3&335
\end{array}
\]
Write \(C_h\) for the number of directed \(h\)-cycles up to cyclic starting point. Both cases satisfy
\[
 4 C_4-15 C_5\equiv 2-2j+3v^\top(A^2-A^3)u\pmod 9,
 \qquad C_4\equiv j+2\pmod3 .                                  \tag{R1}
\]
These tests leave the unbounded progressions open.

**Basic facts.** Write \(M=I+3A,\ N=M-\mathbf1\mathbf1^\top,\ T=N^{-1}\). To recall why the inverse is available, every strict witness \(Nx>0, x\ge0\) has full support by order minimality. Any \(Ny\ge0\) with a negative coordinate in \(y\) would let one move from \(x\) toward \(y\) by addition until some coordinate first vanished. Thus \(T\) exists and is nonnegative. Its off-diagonal entries are positive by reduction modulo three, since \(N\equiv I-J\) with inverse \(I+J/(1-n)\), where \(J\) is the all-ones matrix. The inverse row and column at \(i\), normalized, give strictly positive left and right equalizing probabilities on \(D-i\) by \(T_{ii}=0\). Reversal also preserves minimum order, since a smaller reversed failure could first be reduced to an order minimum and then transposed using its nonnegative inverse.

We give the module facts used here. Any positive tight graph of smaller order is strong, since restriction of the positive right law to a proper terminal component and renormalization would give a smaller failure. Such a graph is saturated. Indeed after a legal insertion, any passing dual would still pass before insertion. Pairing with the old positive right law forces equality in every dual constraint. Invertibility of \(M\) modulo three gives uniqueness, and positivity overloads the inserted column. A passing dual on a smaller graph exists by finite minimax. In particular **every ordered nonadjacent pair in the original graph has at least two distinct two-step intermediates**, since removing the unique one, if present, leaves a legal insertion.

A proper nonsingleton module \(W\) of a deletion has a positive tight pair internally. The normalized restrictions of the two laws have constant internal scores by common exterior incidences and those scores agree by pairing. Their value is at most one. Collapse the module to one point, with the common incidences. A cycle through that point lifts through any member. Aggregating the right law gives score one outside and at least one at the new point, strictly above one if the internal value was below one. Pairing with a passing dual forces all dual columns to bind. Such a dual has no zero coordinate since the adjugate times ones has entries one modulo three. Thus the internal value equals one. Consequently \(f=|W|=3m+1\) by summing the internal inverse applied to ones modulo three. Each internal degree sequence has positive weighted mean \(m\) by summing the opposite equalizations. Also the internal graph is strong and saturated.

In the original failure no proper nonsingleton set has common exterior exits. Otherwise aggregate the positive constant-score right law obtained from \(T\mathbf1\). The quotient retaining the union of entrances is free, as a cycle through the collapsed point lifts at the entering member. Scores outside weakly increase, and the collapsed score increases by the set mass times one minus its internal score, nonnegative by smaller-order passage. This is a smaller failure. Reversing gives the entrance statement. Thus \(i\) both sends to and receives from \(W\), and misses some member in both directions, since otherwise an internal path from the former part to the latter would cross in one step and close a triangle. Hence \(m\ge2\), as a strong free graph on four vertices is a chordless directed four-cycle. More explicitly, if \(m=1\) then every internal total degree is two. Adding the common exterior total and the adjacency bit at \(i\) gives two different residues modulo three, whereas the original totals are all \(2t\bmod 3\). The original outdegrees on \(W\) vary, since if constant the internal outdegrees would take two consecutive values, with positive weighted mean strictly between them, impossible for integer \(m\). The same holds for indegrees. In particular \(W\) meets both \(S\) and \(U\).

**Arithmetic including ordinary arcs.** Set \(H=M^{-1},\ x=H\mathbf1,\ y=H^\top\mathbf1,\ W_*=\mathbf1^\top x\). Direct multiplication gives \(T=H+xy^\top/(1-W_*)\), so
\[
 x_i y_i=(W_*-1)H_{ii}.
\]
The denominator is a unit modulo three since \(W_*\equiv n\equiv2\). Put \(g=1+3t,\ z=v^\top Au,\ L=v^\top A^2u,\ R=v^\top A^3u\). Then \(gx=\mathbf1-3Hu,\ gy=\mathbf1-3H^\top v\) and
\[
 g^2(W_*-1)=g-18+9v^\top Hu .
\]
Indeed sum the first vector equation, using the second to compute \(y^\top u\), and use \(n-g=1\). The diagonal relation modulo nine first gives \(3\mid t\) since \(u+v=3\mathbf1_S\). Work modulo \(729\), where
\[
 H_{ii}\equiv 1+81(A^4)_{ii}-243(A^5)_{ii}.
\]
This follows by truncating the geometric series and using freeness. For \(h\ge1\) put \(a_h=A^hu,\ b_h=(A^\top)^h v\), with \(a_0=u, b_0=v\), and use entrywise multiplication in
\[
 D_h=a_h+b_h+\sum_{r=0}^{h-1} a_r b_{h-1-r}-[h=1]\mathbf1_S .
\]
Expanding \((gx)(gy)\), subtracting one and dividing by nine gives the full local test
\[
 D_1-3D_2+9D_3-27D_4\equiv
 (c+9L-27R)\mathbf1+9\operatorname{diag} A^4-27\operatorname{diag} A^5
 \pmod{81},\qquad c=t/3+6-3z .                                 \tag{R2}
\]
The cross terms on the right before division are multiples of \(9\cdot81\). On \(S\), the first digit gives \(c\equiv1\) and \((Ku)_S\equiv0\) by either internal graph. On \(U\) it gives
\[
                     (Ku)_U\equiv\mathbf1\pmod 3 .              \tag{R3}
\]
The four sums of entries of \(D_h\), meaning \(\mathbf1^\top D_h\) for each successive \(h\), are
\[
 12t+20,\quad 12t^2+16t+4z,\quad
 12t^3+16t^2+2tz+5L,\quad
 12t^4+16t^3+2t^2z+2tL+6R .
\]
Indeed \(\mathbf1^\top a_h=t\mathbf1^\top a_{h-1}+v^\top A^{h-1}u\), and the reverse sum agrees. Each product contributes \(v^\top A^{h-1}u\). The sum of (R2) modulo nine and \(c\equiv1\) give \(t\equiv12,3\pmod{27}\) for \(z=0,7\) respectively. In either profile \(t=3\) is impossible by the degree-three counting ball at cutoff three. Each first layer after trimming has a sink and the two-ball has size at least six. Thus every indegree is at most \(11-1-6=4\), while some indegree is five.

Subtract \(n(c+9L-27R)\) from the signed sum, divide by nine, and reduce modulo nine. The coefficient of \(L\) is \(5-n-6t\equiv3\), that of \(R\) is \(3(n-6)\equiv-3\). The constant term is \(2-2j\) on substituting \(t=t_0+27j\). The verifier checks the nine residues in each case, sufficient because shifting \(j\) by nine changes \(t/3\) by 81 and all other integral polynomials in \(t\) by multiples of 81. Every closed walk of length four or five is simple by freeness, proving (R1). Its moment \(R=(A^\top v)^\top A(Au)\) uses ordinary arcs linearly once the incidences to \(S\) have been fixed.

**Primality of every deletion.** Suppose \(W\) as above exists in \(D-i\). Write \(P\) for the common exterior predecessors there, \(Q\) for the common exterior successors, both nonempty. Write \(a=|W\cap I_i|,\ b=|W\cap O_i|\). No arc goes from \(i\) to \(P\) or from \(Q\) to \(i\), by the contacts with \(W\) in both directions. Thus every two-step path between \(i\) and a member of \(W\) stays inside \(W\cup\{i\}\). At a member nonadjacent to \(i\), the double-intermediate observation gives \(a,b\ge2\). In particular \(|a-b|\le f-5\).

Put \(l=t-|Q|-m,\ l'=t-|P|-m\). The internal outdegrees are \(m+l+u_x-[x\to i]\), and the internal indegrees are \(m+l'+v_x-[i\to x]\). The mean condition and the presence of an ordinary point force \(l,l'\in\{-1,0\}\). For instance \(l\ge1\) would put all degrees at least at the mean and some above, while \(l\le-2\) puts all at most there and an ordinary degree below. Comparing arc totals gives
\[
 a-b=f(l-l')+\sum_{x\in W}(u_x-v_x).
\]
The last sum has absolute value at most two, so \(l=l'\). We now separate the possible sizes of \(W\cap S\).

* All four would make any exterior ordinary point in \(P\) have zero skew sum modulo three, contrary to (R3).
* For three, reverse if necessary to leave one outside exception \(h\) of weight \(u_h=1\). Write \(K_{sW}\) for the common entry at any external ordinary \(s\ne i\). Then \(K_{sh}-K_{sW}\equiv1\). Thus \(h\) sends to all of \(P\setminus\{h\}\), misses \(Q\setminus\{h\}\) and receives from all other exterior ordinary points except possibly \(i\). If \(h=i\) this contradicts the prohibition at \(P\). If \(h\in P\), its outdegree is at least \(|P|-1+f>t+1\). Otherwise it is at most \(|P|+1\le t-m+2<t+1\).
* For two of equal weight in the triple case, choosing the middle point and the isolate is impossible since each endpoint distinguishes them and at least one endpoint is exterior in the deletion. Thus the pair consists of the endpoints and the middle must be \(i\). In the independent case reverse if necessary to make both weights one. If the internal graph on \(S\) is empty and \(i\) is ordinary, saturation inside \(W\) supplies a two-step route between its exceptions. Its ordinary middle has cancelling skew terms there and no exterior exceptional incidence, impossible. Thus in all remaining equal-weight cases \(i\) is exceptional and the other outside exception \(h\) misses both \(W\) and \(i\). For exterior ordinary \(s\), (R3) gives \(K_{sW}+K_{sh}+K_{si}\equiv-1\). Hence a path \(h\to s\to i\) would have \(s\in Q\), impossible. There is no such path through \(W\) either.
* For two of different weights let the remaining exceptions be \(h,j\) of weights one and two. They must be nonadjacent. Otherwise the pair in \(W\) is an endpoint and the isolate, distinguished by each of \(h,j\), at least one of which is exterior in the deletion. Now \(K_{sh}-K_{sj}\equiv1\) for every exterior ordinary \(s\ne i\), so no such \(s\) realizes \(j\to s\to h\). At least one of the two intermediates must belong to \(W\). If \(j\ne i\), it sends to all of \(W\), impossible since it has at most one exceptional successor. Thus \(j=i\), and \(W\) sends to \(h\). This forces the triple with \(h=1, i=3, W\cap S=\{0,2\}\). There must be a path \(i\to x\to0\) inside \(W\cup\{i\}\), with \(x\) ordinary. Then \(K_{x0}=K_{x1}=1, K_{x3}=-1\), forcing \(K_{x2}=-1\) by (R3). This closes \(2\to x\to0\to2\).
* For a single exception \(h\in W\), \(l=l'=0\), since one internal excess is at most one and a shift of minus one in that orientation would make the weighted mean too small. If \(i\) is ordinary then (R3) forces all ordinary members to see \(h\) identically, contrary to internal strength. Otherwise write \(A_0=u_h, B_0=u_i\). Since \((Ku)_h\equiv0\), the ordinary members \(x\) satisfy
\[
 A_0 K_{xh}+B_0 K_{xi}\equiv1+B_0 K_{hi}.
\]
If \(i,h\) are nonadjacent, both two-step directions inside \(W\cup\{i\}\) require opposite residues to equal one. Reverse otherwise to arrange \(i\to h\). For \(K_{xh}=-1,1,0\) the counts are \(m+A_0,m+2-A_0,m-2\) respectively. The corresponding entries \(K_{xi}\) are the representatives in \(\{-1,0,1\}\) of \((1-B_0-A_0 K_{xh})/B_0\) modulo three. If \((A_0,B_0)=(1,1)\), the first is one, closing a triangle. For \((1,2),(2,1),(2,2)\) their weighted sums by these counts, less one for \(h\), are \(-4,-3,-5\) respectively. Each contradicts \(a-b=2A_0-3\).

This proves primality. Coincidence of the deletion laws would imply \(d_x^+-d_x^-\equiv K_{xi}\pmod3\) for \(x\ne i\) by expanding the deletion inverses through their linear terms modulo nine. Every surviving ordinary point would miss \(i\), impossible by its degree. This proves discrepancy.

**Lower bounds on the first possible orders.** For each ordinary vertex take the row \(r=K_{xS}\) of length four. Allow all signs in \(\{-1,0,1\}\) with \(r\cdot u\equiv1\) and no \(r_i=1,r_j=-1\) when \(i\to j\) in \(S\). There are 27 types for the independent set and 20 for the triple. Let \(m_r\) denote their multiplicities. Define \(r\leadsto s\) to mean that no index has \(r_i=-1,s_i=1\). An ordinary arc of types \(r,s\) requires this condition, by triangle exclusion. Write \(r\leadsto_d s\) for this test in direction \(d=+1\) or the transposed test for \(d=-1\), and \(p_d(r)=\#\{i:r_i=d\}\).

Let \(w_r=\sum_{r_i=1}u_i+\sum_{r_i=-1}v_i\). Enumeration gives \(w_r\in\{1,4,7\}\), with seven exactly at a fully occupied row with three signs equal. The total of \(w_r-4\) over all ordinary vertices is \(24-\sum_{i\to j\text{ in }S}(u_j+v_i)\), by counting the incidences by exceptional endpoint. This is 24 or 15. Thus seven occurs. Branch on exactly which types with three signs equal occur, among eight or six such types. Require a seven. In the independent case use permutations inside the two equal-weight pairs and reversal with exchange of the pairs to save equivalent branches.

Here is the complete finite check, allowing nonnegative **rational** counts and parameter \(t\). Require \(t=12\) in the independent case or \(30\le t\le84\) for the triple.

1. Set \(\sum m_r=3t-2\). At each exceptional vertex require the counts of both signs to give its full indegree and outdegree after adding the internal arcs. Require at least two intermediates per ordered nonadjacent exceptional pair, counting internal intermediates and every row of the two required signs. Omitted types have count zero, required types have count at least one.
2. For any required type \(r\), index \(j\) with \(r_j=0\) and direction \(d\), require
\[
 \sum_{s:\ r\leadsto_d s,\ s_j=d}m_s+
 \#\{k:r_k=d,\ k\to j\text{ in direction }d\}\ge2 .
\]
These upper bounds on the numbers of available intermediates must allow both returns.
3. For any set of types \(G\) actually representing a nonempty vertex set, in each direction some represented \(r\in G\) must satisfy
\[
 3\sum_{s\notin G:\ r\leadsto_d s} m_s + \sum_{s\in G}m_s
       \ge 3t+1-3p_d(r).                                          \tag{R4}
\]
Indeed the smaller induced graph on the represented set passes weighted CH in both directions, so by uniform input some vertex has at most \((\sum_{s\in G}m_s-1)/3\) exits there. Its ordinary exits number \(t-p_d(r)\). This proves (R4). Impose it for all required singletons.
4. Test the rational linear system. For a feasible trial, if a positive optional type violates step 2, branch on deleting it or requiring it. Otherwise test (R4) in both directions on sets of one to four positive types each having at least two signs opposite that direction. If every choice of \(r\) fails, branch on omitting all those types if possible, or on each possible witness, requiring its type and adding (R4). In these branches keep every previous inequality. A trial selects a valid split, without imposing its particular counts on future trials.

The verifier turns each infeasible system \(Ax=b,x\ge0\) into a checked multiplier with \(y^\top A\le0,\ y^\top b>0\) using integer elimination in phase I of the simplex method. A feasible trial is checked by substitution with a common denominator. No branch reaches a trial without a valid split.

| Exceptional arcs | Initial supports after symmetry | Path splits | Growth splits | Infeasible leaves |
|---|---:|---:|---:|---:|
| None | 49 | 0 | 0 | 49 |
| Triple | 48 | 12 | 9 | 71 |

The order bound follows by the progression spacing. In particular the small-order rejection is independent of any assumption that the ordinary-to-ordinary table is equitable.

**An exact remaining realization test.** For each remaining \(t\) choose integral counts as above and label the corresponding ordinary points. Up to relabeling within types, the only free arc variables are a binary loopless matrix \(B\) on \(U\). Its row and column sums are \(t-p_+(r)\) and \(t-p_-(r)\). Require orientation, absence of triangles inside \(U\), and \(r\leadsto s\) on each arc. These and the type and exceptional restrictions are precisely the freeness checks. The double-intermediate rule, (R1), (R2) and primality are further necessary filters. The following verifies all inverse and deletion conditions exactly, including every ordinary entry. Order vertices with \(U\) first and split
\[
 \begin{pmatrix} M&\mathbf1\\ \mathbf1^\top&1\end{pmatrix}
  =\begin{pmatrix} I+3B&C\\ D&F\end{pmatrix},
 \quad G=(I+3B)^{-1},\qquad H_5=(F-DGC)^{-1}.
\]
The second inverse has order five, irrespective of the number of ordinary points. Both exist, by reduction modulo three and elimination of the last scalar, since \(N\equiv I-J\) is invertible. The inverse of the bordered matrix is
\[
 \begin{pmatrix} G+GCH_5DG&-GCH_5\\-H_5DG&H_5\end{pmatrix},
\]
by multiplication. Deleting its last row and column gives \(T\), by eliminating the last scalar first. Require its diagonal zero, every off-diagonal positive, and \(3T_{ba}\ge1\) at every arc \(a\to b\). These three tests characterize the targeted local inverse conditions, including strict failure and passage after each individual arc deletion. Indeed \(T\mathbf1\) is a strict witness, and row \(T_{b:}\) passes after deleting \(a\to b\) since its centered residual is \((1-3T_{ba})e_b^\top\). If the inequality fails, the new inverse \(T+3T_{:a}T_{b:}/(1-3T_{ba})\) is nonnegative and the deletion still fails. The normalized rows and columns give all deletion equalities and use the identical common entries required in P103 (5.9).

This is an exact test of a graph in the specified residue with those local conditions. Global minimality additionally requires absence of any smaller failure and of a sparser one at this order. For each fixed order that comparison is finite by enumerating free graphs and testing their games by rational linear inequalities. The verifier checks the block identity on algebraic controls and the finite exclusions above. No graph on the surviving unbounded orders is asserted to exist.

### 6.2. Four exceptions and the remaining moment

Assume the simultaneous zero diagonal at a minimum weighted failure, with \(q\ge8\) and \(|S|=4\). Write \(u=d^+-\delta^+\mathbf1,\ v=d^--\delta^-\mathbf1\), \(S=\operatorname{supp}(u+v)\), \(U=V\setminus S\), \(K=A-A^\top\), \(h=\delta^--\delta^+\), \(n=qt+2\). The rank under discussion is the affine dimension over the rationals of the ordinary rows \(K[U,S]\).

**Theorem.** The rank is at least three. At rank three the minima are equal, and all ordinary rows lie on a **linear** hyperplane. Their differences generate the entire integral lattice perpendicular to its primitive normal \(w\), which up to sign and permutation is \((1,1,-1,-1)\). With signs taken from this normal,
\[
 B=w^\top(u-v)_S=2b,\qquad
 b=\#\{+\to-\}-\#\{-\to+\},\qquad |b|\le4 ,
\]
counting arcs of the exceptional subgraph between sign classes. This characterizes vanishing and bounds the moment independently of the order. When \(B=0\) the lift works with loss factor **4**. In all equal-minimum rank-three cases \(q\mid t\), \(E=qJ\), and
\[
 q\mid 8J+3b^2,\qquad
 32J+12b^2\ \ge\ m q
\]
where the following entries give \(m\). A dash means impossible.

| \(\lvert b\rvert\) | \(q\equiv0\) mod 4 | 1 | 2 | 3 |
|---:|---:|---:|---:|---:|
| 0 | 16 | 64 | 32 | 64 |
| 1 | — | 12 | — | 20 |
| 2 | — | 16 | 8 | 16 |
| 3 | — | 12 | — | 20 |
| 4 | 16 | 64 | 32 | 64 |

In particular \(E\ge q(q-6)/4\) for \(q\ge18\) on this rank-three equal-minimum branch. The balanced sign patterns are necessary possibilities from a relaxation. No graph attaining one is asserted.

**A missing pair of contacts.** Each one-vertex deletion is saturated and its two open neighborhood families are antichains. To recall why, normalizing the inverse row and column at the removed vertex gives a positive tight pair on the deletion since the diagonal is zero. A safe addition there would give a smaller failure. Indeed a passing dual on the enlarged deletion must be the unique old dual, by pairing with the positive right law and using the invertibility of \(I+qA\) modulo \(q\), and it overloads the added column. A containment \(O_a\subseteq O_b\) makes \(b\to a\) safe if absent, as any short return could start at \(b\) instead. Once present it contradicts equality of the two scores on a positive input. The reverse proof uses the positive left law. Consequently each deletion has diameter at most \(q\). If \(a\not\to b\) are distinct, take \(z\in O_a\setminus O_b\). The missing arc \(b\to z\) forces a return from \(z\) to \(b\) in at most \(q-1\) steps.

For any two prescribed exceptions delete a third. One distance between the prescribed two in this deletion is at least \(\lceil(q+1)/2\rceil\ge5\), and both are at most \(q\). On a shortest path in the longer direction, every vertex at least two steps from both ends misses both ends in both directions. A forward chord shortens the path and a reverse chord closes within the cutoff. There are at least two such interior vertices and only one remaining exception other than the ends. Thus **each pair of columns is simultaneously zero in some ordinary row**. The contacts to the two chosen ends are unchanged by deletion.

**The finite incidence proof.** Order the four exceptions by all paths of lengths one and two between them. Any cycle of these relations would close within eight steps. The ordinary rows belong to the 48 strings in \(\{-1,0,1\}^4\) with no \(+1\) before a \(-1\). Let \(D\) run over the 64 subsets of forward arcs inside \(S\), and let \(C_i^+\) and \(C_i^-\) be the internal predecessors and successors of \(i\). For the set \(R\) of distinct ordinary types require for both signs \(z\)
\[
\begin{aligned}
 |C_i^z|<3&\implies \exists r\in R:\ r_i=z,\\
 j\ne i,\ j\notin C_i^z,\ |C_i^z\setminus C_j^z|<2
 &\implies \exists r\in R:\ r_i=z,\ r_j\ne z .
\end{aligned}
\]
Indeed the two degree floors are at least three. Deletion of a unique exit would leave a sink in a positive tight deletion, and a vertex with two exits would, on deletion of one, have a private remaining exit by the antichain. Each exit must then enter the other by the original indegree floor two. Apply the same argument in reverse. For the second test, a single possible distinguishing vertex other than the two under comparison could be deleted, contradicting the antichain. These tests and the missing-pair test persist upon enlarging \(R\).

Here are the complete finite steps in `check_moment106`.

1. For every affinely independent triple of strings take the full set of strings in its affine plane, checking membership by three-column minors of the differences. Four generating triples pass the two incidence tests for some \(D\), none pass the missing-pair test. A lower dimensional set extends to such a plane since the alphabet contains the zero vector and four unit vectors.
2. For every independent affine quadruple, take the vector of signed three-column minors of the three differences from its first row. Divide by the gcd, normalize the first nonzero entry positive, and record the normal and common offset. There are 12,706 different hyperplanes. Intersecting with the alphabet and applying the two incidence tests leaves 51, of which five have zero offset. The missing-pair test leaves all five and just eleven with nonzero offset.
3. For each of those eleven enumerate every subset of its strings of size at least four, imposing all three tests and retaining each allowed \(D\). There are 346 pairs \((R,D)\), with counts \(4,4,8,8,16,16,20,41,41,94,94\) in increasing order. Build the directed graph of the four exceptions and one node per present type, initially using just \(D\) and its prescribed incidences with the types. Allow an ordinary transition \(r\to s\) unless some \(j\) with \(r_j=-1\) can be reached from some \(i\) with \(s_i=1\) in at most five steps in this initial graph, allowing length zero. A forbidden transition would close in at most eight steps. Every step of the initial path touches an exception and can be lifted through any representative of each present type. The check finds in every case that some exception cannot reach all nodes even after all allowed transitions are included. This contradicts strength, since an actual path projects to an allowed walk.
4. For the central hyperplanes, count subsets meeting the three tests for at least one \(D\), in the following normal order
\[
 (1,-1,-1,1),\quad (1,-1,1,-1),\quad (1,1,-1,-1),\quad
 (1,1,-2,-1),\quad (1,2,-1,-1).
\]
The counts are \(640,544,148,6,6\). In every case the gcd of **all** three-row, three-column minors of the differences from one fixed row is one. In particular if a vector \(z\) is annihilated by these differences modulo an integer \(m\), then \(z\equiv\alpha w\pmod m\). Indeed each independent triple has cross product \(g w\). Expansion of the minors, or the adjugate on deleting a column, gives \(g(w_i z_j-w_j z_i)\equiv0\) for every pair. Bézout removes \(g\) over the triples, and \(w_1=1\). The same minors give the integral lattice statement by the Smith normal form. This eliminates any additional determinant loss from the row differences.

**An overload at the last exception.** Reverse the graph and reverse the exception order to turn the fifth normal into the fourth, up to sign. In the fourth case the possible ordinary rows, with 0 denoting no incidence, are
\[
 ---0,\quad -0-+,\quad -00-,\quad -+00,\quad 0--+,\quad 0-0-,\quad
 0000,\quad 0+0+,\quad +00+,\quad +++0.
\]
Every ordinary predecessor of exception 3 also enters exceptions 1 and 2. The two incidence tests therefore force \(1\to3\) and \(2\to3\). Put \(f=(1,1,-1,-1)\) on the exceptions and zero elsewhere. At every ordinary coordinate \(M^\top f\) is nonnegative by the displayed list of rows, counting the minus signs with their coefficients in \(f\). Its first three entries are strictly positive by the order and the two forced arcs. Take the positive right law on deleting exception 4, extended by zero. This is \(z=T_{:4}/(\mathbf1^\top T_{:4})\), so \(Mz=\mathbf1+e_4/(\mathbf1^\top T_{:4})\). Pairing gives \(0<(M^\top f)^\top z=f^\top Mz<0\). This eliminates both unbalanced normals, independent of the two minima.

**Arithmetic and the lift.** Put \(H=(I+qA)^{-1}\) and use entrywise products below. The required equality of residues is
\[
 F=Hu+H^\top v-q(Hu)(H^\top v)\quad\text{constant modulo } q^q .
\]
Indeed with \(x=H\mathbf1, y=H^\top\mathbf1, W=\mathbf1^\top x\), the rank-one inverse identity \(T=H+xy^\top/(1-W)\) and the zero diagonal give \(x_i y_i=(W-1)H_{ii}\). Here \(W\ne1\) by invertibility of \(N\), and \(H_{ii}\equiv1\pmod{q^{q+1}}\) by the finite geometric expansion and freeness. Multiply by \((1+q\delta^+)(1+q\delta^-)\) and use \((1+q\delta^+)x=\mathbf1-qHu\) and its transpose counterpart. The product is \(1-qF\), as required. The same diagonal identity modulo \(q^2\) gives \(n=qt+2\) and \(d_i^++d_i^-\equiv e-t\pmod q\), where \(e\) is the number of arcs. Congruences are valid since the determinant of \(I+qA\) is a unit at the primes in \(q\).

Suppose \(p^a\parallel q\) and both excess vectors are divisible by \(p^k\), initially \(k=0\). Set \(r=\min(a(q-1),a+k)\). All ordinary entries of \(F\) vanish modulo \(p^{\min(aq,a+k)}\) since \(H-I\) is divisible by \(p^a\). Hence \(u+v\equiv0\pmod{p^r}\). On ordinary rows divide \(F\) by \(-q\) and take differences. Only \(Au+A^\top v\) remains to precision \(p^r\), since both factors of the product at ordinary rows are divisible by \(p^{a+k}\). Replacing \(v\) by \(-u\) gives
\[
 u_S\equiv\alpha w,\qquad v_S\equiv-\alpha w\pmod{p^r}.
\]
For comparison, in rank four the same argument with any nonsingular four-row minor of the differences still gives the old loss factor at most 55. Append a column of ones to the five original rows and use the product of row norms \(5^{5/2}<56\).

At \(k=0\) combine over primes to work modulo \(q\). All remaining normals have zero sum. Hence \(q\mid\sum(u_i-v_i)=nh\), so \(q\mid 2h\). The average ordinary row sum equals \(-h\), by summing the ordinary degree differences and cancelling internal arcs of \(U\). Since \(|h|<4\) (an extreme average would mean all rows identical), \(h=0\). Summing columns of \(K\) against \(w\) and using zero offset gives \(B=-d_0\), where \(d_0=\mathbf1^\top K[S,S]w\). Since \(d_0=-2b\), the sum of \(u_i-v_i\) on the two positive positions of \(w\) is precisely \(b\). Thus \(4\alpha\equiv b\pmod{p^r}\). For \(\lambda=\operatorname{ord}_p4<a\), this gives the lower bound
\[
 \max\{0,\min(a(q-1),\operatorname{ord}_p b)-\lambda\}
\]
on the common exponent, by iterating from \(k\) to \(\min(r,\operatorname{ord}_p b)-\lambda\) whenever larger and taking the valuation of zero infinite. This proves the stated lift when \(B=0\). Also \(E\equiv0\pmod q\) by summing \(u_S\equiv\alpha w\) modulo \(q\), so \(q\mid t\) by the ordinary degree congruence above.

**The next digit.** Take a common \(\alpha\) modulo \(q\), put \(\ell=(u+v)_S/q\) and \(R=K[S,S]w\). All four \(\ell_i\) are positive integers. The ordinary entries of \(F\) now vanish modulo \(q^2\) because \(K[U,S]w=0\). Expanding the exceptional entries through the same precision gives
\[
 \ell_i\equiv\alpha R_i-\alpha^2\pmod q,\qquad
 w^\top\ell\equiv0\pmod q .
\]
The latter follows by skew symmetry. Summation gives \(2J\equiv-2b\alpha-4\alpha^2\), hence \(8J\equiv-3b^2\pmod q\). To retain positivity of all four digits, put \(4\alpha=b+qz\) and
\[
 j_i=(16\ell_i-4bR_i+b^2)/q,\qquad
 j_i\equiv4z R_i-2bz-qz^2\pmod{16}.
\]
For all three normals and all 64 forward arc sets \(4bR_i-b^2<16\), so these are positive integers. Also \(q\sum j_i=32J+12b^2\). For the displayed table run through \(q\bmod32\) and \(z\bmod4\) with \(4\mid b+qz\). The right side of the digit congruence is invariant under \(z\mapsto z+4\) by this divisibility. Sum the least positive representatives of the four residues. Increase the sum by 16 if necessary to get \(q\sum j_i\equiv12b^2\pmod{32}\), discarding if both fail. Taking the minima over the 6,144 retained choices gives the table. This argument uses no bound on the order or the ordinary-to-ordinary arcs. We next give an additional incidence condition under which it must vanish.

**A further vanishing theorem from the higher ordinary equations.** Put \(P=A[U,S]\), \(R=A^\top[U,S]\), \(K_0=P-R\), and \(C=A[U,U]\). Rank three gives \(Pw=Rw\). If in fact
\[
                            Pw=Rw=0,                              \tag{M1}
\]
then **\(B=0\)**. Thus a nonzero moment requires an ordinary vertex on a directed two-step path between the two exceptions of the same sign. Indeed a row with nonzero common signed sum must have a contact of that sign in each direction, at distinct points by orientation. The claim covers, in particular, incidences with only one direction of contact per ordinary point.

Use the augmented ordinary rows \((K_0[:,2],K_0[:,3],K_0[:,4],R\mathbf1)\), with exceptional indices starting at 1. Deleting coordinate 1 is harmless since \(K_0w=0,\ w_1=1\). Take the gcd \(g\ge0\) of all four-row determinants of their differences from a base row, setting it to zero if all vanish. Within the balanced supports already tested, retain those satisfying (M1). The counts by \(g=0,2,4\) are respectively \(1,210,1\). For each support with \(g\ne2\), checking every admissible internal arc set gives \(b=0\) at \(g=0\) and \(|b|\le1\) at \(g=4\). These are the only extra incidence computations.

Let \(X=Hu,\ Y=H^\top v\). We give the argument modulo \(m=q\) and then, in the only pending case, \(m=q^2\). Suppose
\[
                    X_S\equiv a w,\qquad Y_S\equiv-a w\pmod m .
\]
This holds at \(m=q,\ a=\alpha\). The ordinary block equations give
\[
 X_U=-q(I+qC)^{-1}P X_S,\qquad
 Y_U=-q(I+qC^\top)^{-1}R Y_S .
\]
Thus both vanish modulo \(qm\), by (M1). Constancy of \(F=X+Y-qXY\) gives
\(X_S+Y_S\equiv-q a^2\mathbf1\bmod qm\).
On ordinary coordinates divide the constant equation by \(-q\) and take differences modulo \(qm\). The product term vanishes. The two inverses in the block equations can be dropped at this precision, since the vectors to which they are applied already vanish modulo \(m\). Therefore
\[
                      K_0 X_S-q a^2 R\mathbf1
              \quad\text{is constant modulo } qm .              \tag{M2}
\]
All these moduli are within the precision of \(F\), since \(q^2m\mid q^q\). Taking adjugates and a Bézout combination of the augmented determinants gives \(m\mid g a^2\).

If \(b\ne0\), then \(g=2\) or 4 and at \(m=q\) we have \(q\mid g b^2\) since \(4a\equiv b\pmod q\). Reversing the sign of \(w\) if needed, test \(1\le b\le4\) at \(g=2\) or \(b=1\) at \(g=4\), \(8\le q\le g b^2\) and \(0\le a<q\). The sole solution of \(4a\equiv b,\ ga^2\equiv0\pmod q\) is \(g=2,b=3,q=9,a=3\). Here \(q\mid a^2\). At \(m=q\), (M2) and the primitive lattice now imply \(X_S\equiv a'w\bmod q^2\), and \(Y_S\equiv-a'w\) to the same precision by their sum. Applying (M2) again gives \(81\mid2(a')^2\), impossible since \(a'\equiv3\pmod9\). This proves the vanishing theorem.

## 7. Reproduction and closure scorecard

Run the [standalone verifier](verify_astra_datg106.py) from the repository root.

```bash
OMP_NUM_THREADS=1 /usr/bin/time -v /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg106_deg5_counting_boundary_gate17_onearc_and_two_equit_d5_strike18_allq/verify_astra_datg106.py
```

The finite checks use Python integers and exact rational arithmetic. The first-layer check enumerates oriented sinkless triangle-free layers on four and five labels, giving 6 and 774 patterns and 6 and 4,344 fillings of their omitted exterior entries. The additional 3,120 words record all nonconstant omissions around a five-cycle. The contraction test verifies 33,097 possible backward path words at degrees 3 through 10. The universal counting and girth proofs do not extrapolate from these words or the 312 sharp circular examples. Polynomial coefficient comparisons and exact per-cell indegrees check the four matrix decisions.

Section 5 specifies the free and nonfree gate controls separately. Section 6 uses 120 verified infeasibility certificates on 97 starting support classes, 486 scalar carry checks and three Schur identities. Two additional **nonfree** matrices are built by integral flow with the excess-six degrees and the two prescribed exceptional subgraphs. They check the common row and column equations of the inverse and the diagonal expansion modulo 729 with the actual diagonal defect and short walks restored. The four-column enumeration tests the full alphabet without an order bound. Its determinant and carry computations are detailed in §6.2. Finite controls are tests of the proofs. They are neither a Lean formalization nor a search through all graphs at the surviving orders.

| Target | Proven | Remaining scope |
|---|---|---|
| 1. Counting boundary | Exact balls through \(q\), saturation and double regularity for \(d\le5\), \(q\ge2d-4\), or the variable range (G6). A counting-boundary minimum has \(d\ge6,\ n\ge6q+1\). | The \(d-2\) erasures have a sufficient girth reserve and a sharp aggregate cost threshold. The proof does not rule out more economical surgeries. No arbitrary-order fivefold assertion at \(q-1\) follows here. |
| 2. One arc | Excluded throughout the degree windows, without an indegree hypothesis. Outside them (G2)–(G5) constrain the inverse and both copies at the return cut. Prime examples with the prescribed deficits exist one vertex above the order. | The extra unit over (G1) in general at \(k=D-2,D-3\) remains open. The examples at \(qD+2\) do not refute it. |
| 3. Two cells | All four matrices impossible for every \(q\ge3\). Discrepancy requires \(d\ge6\). | No general prime positive-pair rigidity theorem at larger degrees. |
| 4. Zero diagonal | All deletions in the residual profile must be prime and discrepant. The independent and triple branches require \(t\ge39\) and \(t\ge111\) respectively, with a binary realization test and two further digits. At four exceptions and \(q\ge8\), rank three leaves three balanced hyperplanes, equal minima, \(\lvert B\rvert\le8\) and vanishing under (M1). | The \(q=3,E=6\) progressions remain open, so P103's \(E\ge3q\) for equal minima at \(q\ge4\) is not extended unconditionally to three. General vanishing with mixed contacts remains open. |

No conclusion here closes unrestricted literal or weighted CH.
