# Full CH, Round 2 — coherent orders beyond the half-circle

**[CONJECTURE]** The target is [LiteralAllQCH q](../../../LeanCH/DATG/Core.lean#L318) for every integer \(q\ge3\). Full CH remains unresolved here.

**[PROVED] Main result.** Let \(G_0\) be the circle of order \(2q+1\) with steps 1 and 2, and \(G_{k+1}=R(G_k)\) the maximal complete-pair construction of [Round 1, §2](../astra_full_ch_sovereign/report.md). The maximum, over probability laws on \(G_k\), of the least out-mass on the positive support is **exactly** \(2/(2q+1)<1/q\) when
\[
                           k\le 2q-1.                                  \tag{1}
\]
This includes \(G_{q+1}\) for **every** \(q\ge3\). The first possible failing depth is at least \(2q\). The proof uses the order in which connected components of sets of walk colors merge. A set with two components can have two interval hulls. On a smallest hypothetical violating support every continuation would have to put its components in the same order. A smallest support attaining the actual maximum induces the base circle with uniform weights.

**[PROVED] Further results.** Section 4 gives one dual certificate for all eligible outside columns at a level optimum, allowing positive slack in the old rows. Section 6.1 gives a necessary lower bound on the weight of arcs with nonzero winding variation at arbitrary depth. Sections 5–6 give orthogonal walk observables at every scale \(8r\le q\) and an exact identity transferring their squared differences to the parent with the same masses in both orientations. These results hold independently of (1).

**[PLAN] Reading convention.** A status tag on a heading covers the statements and proofs under it up to the next tag. Section 7 records the separate scope of the finite computations.

## 1. [PROVED] A host with explicit sets of colors

Use \(p=2q+1\) for the circumference in §§1–3. A graph is \(q\)-free if it has no positive closed walk of length at most \(q\), equivalently no directed cycle that short. A vertex of the iterated directed line graph \(L^k(F)\) is a walk of \(k\) edges, with an arrow for a one-edge shift along a longer walk.

An arrow of \(R(G)\) from \((T,U)\) to \((T',U')\) means \(U\cap T'\ne\varnothing\), where \(T\times U\) and \(T'\times U'\) are maximal complete pairs of arcs in \(G\). Choosing an intersection element on each arc gives \(L(F)\to G\) from any homomorphism \(F\to R(G)\). Conversely, a map \(L(F)\to G\) gives at each vertex the complete pair of incoming and outgoing arc colors. Enlarge both sides to a maximal pair. This proves
\[
                   F\to G_k\quad\Longleftrightarrow\quad L^k(F)\to G_0.    \tag{2}
\]
A positive closed walk lifts to a closed walk of the same length in every line iterate. Since the steps of \(G_0\) cannot complete a turn in \(1,\dots,q\) steps, either side of (2) implies \(q\)-freeness.

In §§1–3 the strict test for a probability law means out-mass \(>2/p\) on its positive support. This sharper test survives pushforward by a homomorphism. Restriction to a terminal strong component of the support and renormalization preserve it. Consequently we can take a **smallest-order** graph \(F\) passing the test with \(L^k(F)\to G_0\), if any exists. It is strongly connected with positive in- and out-degrees. The minimum ranges over all graphs with the indicated coloring, so we may change hosts during the proof.

### 1.1. [PROVED] Completing a list one component at a time

Write \(W(X)=(X-1)\cup(X-2)\) modulo \(p\). For an interval \([c,e]\) its window is \([c-2,e-1]\), using integer lifts. A component of a nonempty proper set is a maximal run of consecutive occupied points. A gap is a maximal run of missing points. Its size counts missing points.

The construction works for **all** \(k\le2q-1\). Write \(d_l=2q-l\) at level \(l\le k\). Each vertex of an auxiliary graph \(J_l\) has a set \(M\) of colors, called its mask. Equal masks need not give equal vertices.

* \(J_0=G_0\) with singleton masks.
* A vertex of \(J_l\) is a nonempty list \(T\), treated as a set of vertices of \(J_{l-1}\). Its mask \(M_T=\bigcup_{h\in T}M_h\) must be proper and have every gap of size at least \(d_l\). Require \(T\) to contain **every** lower vertex whose mask is contained in a single component of \(M_T\).
* Put \(T\to U\) when some \(h\in U\) receives an arrow from every member of \(T\).

Any map to \(J_l\) gives a map of the line graph to \(J_{l-1}\) by these witnesses. Every interval of size \(1,\ldots,l+1\) occurs as a mask, by taking all lower vertices with masks inside the interval. Singletons ensure the union is exact. No mask has more than \(l+1\) occupied points, since at least \(d_l\) points are absent.

For vertices \(X,Y\) at a common level \(l\), the first implication below holds throughout. The second is needed and asserted for \(l\le 2q-2\) only.
\[
 X\to Y\ \Longrightarrow\ M_X\subseteq W(M_Y),\qquad
 M_X\subseteq W(C)\text{ for a component }C\text{ of }M_Y
                    \ \Longrightarrow\ X\to Y.                          \tag{3}
\]
At level zero these are the step rule. For the first implication take a lower witness \(h\), so \(M_X\subseteq W(M_h)\) by induction and \(M_h\subseteq M_Y\). For the second choose a nonempty interval \(I\subseteq C\) of size at most \(l\) with \(M_X\subseteq W(I)\). Use \(C\) itself unless it has size \(l+1\). In that case the endpoints of \(W(C)\) cannot both belong to \(M_X\), since the exterior of this window would be a gap of size \(d_l-1\). Trim the corresponding endpoint of \(C\). A lower vertex with mask \(I\) belongs to \(Y\) by the list condition and receives arrows from every member of \(X\) by induction.

### 1.2. [PROVED] Using every component

Fix a coloring \(L^k(F)\to G_0\). Working upwards, suppose \(L^{k-l+1}(F)\to J_{l-1}\) has already been defined. At each vertex \(v\) of \(L^{k-l}(F)\), take the list of incoming arc labels at the lower level and let \(A_v\) be the union of their masks. Fill every gap of \(A_v\) shorter than \(d_l\), obtaining \(M_v\). Keep the incoming list and add all lower vertices with masks contained in any one component of \(M_v\).

Any outgoing lower label \(h\) receives arrows from the whole incoming list, so \(A_v\subseteq W(M_h)\). The latter is proper with gaps of size at least \(d_{l-1}-1=d_l\). A missing point of this window therefore lies in a gap of \(A_v\) of size at least \(d_l\). Thus \(M_v\subseteq W(M_h)\). Each component of \(M_v\) lies within the window of a single component of \(M_h\), since those windows are separated. The added list members still point to \(h\) by (3). They give exactly the desired union because singletons are available. Hence the original label of each arc witnesses the new adjacency. This constructs coherent labels at every level, ending in \(F\to J_k\).

For any edge \(v\to w\), each component of \(M_v\) lies inside \(W(C)\) for a **unique** component \(C\) of \(M_w\), as follows. Use the actual lower witness \(h\) on the edge. Its mask has gaps at least two, so a source component lies in one of its separated windows. That lower component lies in one target component. The windows of distinct target components are disjoint even at \(d_k=1\), when they may be adjacent. This proves existence and uniqueness. At level zero the assertion is immediate. Call this the component map of the edge. Compose these maps along walks. Every component at a vertex contains the color of a \(k\)-walk ending there. Indeed each filled component contains a component of a raw incoming label. Repeat this choice backwards at the lower level. The factorization in §2 will show that the walk sends all starting components to this prescribed terminal component.

Minimality of \(F\) gives the following restriction for distinct vertices \(u,w\).
\[
                  M_u\not\subseteq C\quad
                  \text{for every component }C\text{ of }M_w.           \tag{4}
\]
Otherwise at positive level the entire list of \(u\) is included in that of \(w\) by component completion, so every incoming witness is retained at \(w\). At level zero containment gives equal images. Send \(u\)'s mass to that image, retain the other image masses, and drop \(u\). All remaining rows keep at least their old scores. The resulting smaller supported graph maps to \(J_k\), hence has the required line coloring. This contradicts the choice of \(F\). The argument also handles coincident images.

## 2. [PROVED] Pulling orders back along walks

For \(X\subseteq W^e(Y)\), \(e\in\{0,1\}\), use a component map whenever every component of \(X\) is contained in the expansion of one component of \(Y\). This holds for all steps below by §1.2 or ordinary inclusion. Given a linear order of the target components, order the source components first by their images, then inside each block by increasing position in the interval \(W^e(C)\) of that target component. For a component of size \(p-1\) use the specified lift of its window, which has size \(p\). In this case a source component could straddle the cut in the window as a *set*. For an actual edge the lower witness prevents this. Each source component lies in the window of a lower interval contained in \(C\), which fits inside the indicated lift. A lower interval has size at most \(p-2\).

If \(X\subseteq W^e(H)\), \(H\subseteq W^f(Y)\), \(e+f\le1\), both the map and the pulled order agree with the direct operation for \(X\subseteq W^{e+f}(Y)\) when the two steps have such interval lifts. Within each target interval, the intermediate intervals after expansion are disjoint and retain their order. This proves the composition rule, including when one of the maps merges components.

### 2.1. [PROVED] Factorization through a lower level

Take a walk \(v_0,\ldots,v_t\) of length \(t\le k\). Label each contiguous subwalk \(v_i,\ldots,v_j\) with the mask \(X_{ij}\) from level \(k-(j-i)\) in §1.2. Each elementary step has the factorization
\[
 X_{ii}\subseteq W(X_{i,i+1}),\qquad X_{i,i+1}\subseteq X_{i+1,i+1}.
\]
The same relations hold between each row of subwalks and the row of one-edge extensions. The component map and order along the whole walk therefore factor through
\[
 X_{00}\ \xrightarrow{1}\ X_{01}\ \xrightarrow{1}\ \cdots\
 \xrightarrow{1}\ B=X_{0t}\ \xrightarrow{0}\ X_{1t}\
 \xrightarrow{0}\ \cdots\ \xrightarrow{0}\ X_{tt}.                      \tag{5}
\]
The labels \(1,0\) stand for one expansion and ordinary inclusion. To prove (5), factor each edge by its witness. Regroup each interior inclusion followed by an expansion into the edge between consecutive lower witnesses, using the composition rule. Apply induction to that shorter walk.

For \(t=k\), \(B\) is the singleton color of the walk. Thus the history assertion of §1.2 follows, since the nested subwalk inclusions carry this singleton into the specified final component.

At levels at most \(q\), two components would require at least \(2(q+1)>p\) points counting the intervening gaps. Consequently, if \(k>q\), **every walk of length \(K=k-q\) has constant component map**. Pulling back from an arbitrary order at its end gives the same initial order for all choices. Two initial components are compared at the first edge where their trajectories merge, by their positions in the window of the common image. Every infinite future thus induces an order at its start, determined by its first \(K\) steps. It is a cyclic order cut at a gap, since pullback preserves cyclic order.

### 2.2. [PROVED] The opposite-order argument

The following uses only the masks, (4), realization of every terminal component by incoming histories, and the bound \(K\le q-1\) on the time until components merge. In particular it does not require a bound of two on the number of components.

Suppose two futures at a vertex induce different orders. If their orders still differ after pulling them back along some incoming edge, prepend that edge to both futures and repeat. This must stop before \(K\) prepended edges, since the component map along a common prefix of length \(K\) is constant. At the resulting vertex \(v\) the two orders differ, but **every immediate predecessor pulls them back to the same order**.

The two cuts partition the cyclic list into two nonempty consecutive blocks \(I,J\), ordered \(I,J\) and \(J,I\). Each incoming edge lands entirely in one block. Otherwise two source components hitting different blocks would be compared oppositely. Both blocks are hit by §1.2 and (5). Choose predecessors \(P\to v\) landing in \(J\) and \(Q\to v\) landing in \(I\).

Rotate coordinates so the first start of \(I\) is 0 and that of \(J\) is \(c\), with \(0<c<p\). Use the positions \(0,c\) for the first order and \(c-p,0\) for the second. For the first future follow the components until they all reach one component \([s_1,e_1]\) at \(w_1\), after \(\ell_1\) steps. For the second use \([s_2,e_2]\) at \(w_2\) after \(\ell_2\) steps. Both lengths lie in \([1,K]\).

Lift \(M_P\) into the windows of the \(J\) components in the first order, and \(M_Q\) into those of \(I\) in the second. Denote the respective maxima by \(P_+,Q_+\). For suitable lifts of the two terminal intervals we have
\[
\begin{array}{lll}
 \min M_P\ge c-2, & s_1\le 2\ell_1, &
                   e_1\ge P_++1+\ell_1,\\
 \min M_Q\ge -2, & s_2\le c-p+2\ell_2, &
                   e_2\ge Q_++1+\ell_2 .
\end{array}                                                            \tag{6}
\]
Here minima refer to the specified lifts. To check the endpoints, start at the terminal interval and lift the preimage components one step at a time into the corresponding windows. Their order is the pulled order. Distinct parent intervals lifted in increasing order have at least one missing point between them, so their expanded windows remain disjoint in that order. Translate the complete lift by a multiple of \(p\) so the first component starts at the prescribed point. Subsequent components then start **at least** at their canonical positions in that order, since a further turn could only increase a start. Each inverse step extends the left endpoint by two and decreases the right endpoint by one. Applying this also to the chosen predecessor proves (6).

Take an arbitrary \(r_1=q-1-\ell_2\) step predecessor of \(P\), allowing zero steps. Its mask lies, modulo \(p\), in
\[
 [c-2-2r_1,P_+-r_1]=[c-p+1+2\ell_2,P_+-r_1].
\]
The lower endpoint exceeds \(s_2\). This predecessor is distinct from \(w_2\), since it reaches \(w_2\) in exactly \(r_1+1+\ell_2=q\) steps. By (4) its whole mask cannot lie in \([s_2,e_2]\). Thus \(P_+\ge e_2+r_1+1\). Similarly, with \(r_2=q-1-\ell_1\), compare an \(r_2\)-step predecessor of \(Q\) with \([s_1-p,e_1-p]\). The lower endpoint \(-2-2r_2=1-p+2\ell_1\) exceeds \(s_1-p\), so \(Q_+\ge e_1-p+r_2+1\). Adding and using (6) gives
\[
              0\ \ge\ 2q+2-p\ =\ 1.                                   \tag{7}
\]
This excludes conflicting future orders. Using the **opposite** continuation to choose each predecessor length is essential. The absence of a closed walk of length \(q\) is used twice, for the very vertices compared by containment.

## 3. [PROVED] Projecting the ordered hulls and closing the depth range

At each vertex take the interval from its first component start to its last component end in the common order. For \(k\le q\) the mask is already an interval. Write the resulting intervals as \(H_v\), of size at most \(k+1\) because a gap of size at least \(d_k\) was omitted.

For any edge \(v\to w\), follow it by a future from \(w\). The order at \(v\) is the pullback of that at \(w\). Thus if \(H_w=[c,e]\), the components of \(v\) fit in order in \([c-2,e-1]\), and so does their hull. This remains true when the latter window has exactly \(p\) points, by the lift observation at the start of §2. We obtain a map into the interval graph with rule
\[
             [a,b]\to[c,e]\quad\Longleftrightarrow\quad
               c\le a+2,\qquad e\ge b+1
                \quad\text{in some lifts}.                            \tag{8}
\]

Here is the full last step. No interval points to itself, since a positive translation by a multiple of \(p\) cannot be at most two. If one occupied interval is contained in another in suitable lifts, move all its mass to that container. Incoming arrows persist by (8), and the container could not have pointed to the smaller interval. This preserves the strict test. Continue to an antichain. On an edge of this antichain \(c\le a\) would give containment, hence \(a<c\le a+2\). Projection to starts gives a strict law on \(G_0\).

On that circle follow from each occupied point its farthest occupied successor within two steps. Lack of a successor already contradicts strictness. On a cycle of these choices with \(r\) steps making \(h\) turns, \(2r\ge ph\), so \(r>qh\). The successive arcs, excluding their starts and including their ends, contain all occupied out-neighbors of their starts and cover each point \(h\) times. Their total mass is \(h\), whereas strictness would give more than \(2r/p\ge h\). This proves the upper bound in (1). For attainment the uniform law on \(G_0\) has all scores \(2/p\), and the map taking a walk to its final vertex shows \(L^k(G_0)\to G_0\). Use (2) and push forward.

**Equality on a smallest support.** Repeat the proof with a smallest support with all scores \(\ge 2/p\). Its minimum order equals the minimum over graphs satisfying (2) with these scores, by pushforward in one direction and inclusion in the other. Every order-reducing argument used only preservation of the test, so it still applies. In particular the final interval map is injective and its image is already an antichain, since identifying or deleting even one point would contradict minimality. Indeed the antichain remaining after all identifications and deletions maps to the base circle. By (2) this would give a smaller admissible graph if the order had dropped.

On the circle equality forces \(2r=ph\) in the farthest-successor proof. Since \(p\) is odd and the choice cycle has at most \(p\) vertices, \(r=p\). All starts occur. The sum of scores over all starts is at most two and the lower bound already totals two. Every missing base edge would lose its positive head mass, so the support induces precisely the step-1,2 circle. The equations \(w_{i+1}+w_{i+2}=2/p\) give period two and hence uniform weights.

**[PROVED] Consequence for the word criterion.** At the depths in (1), the bound of [Round 1, Eq. 6](../astra_full_ch_sovereign/report.md) holds on **all nonempty** induced matrices for every \(m\ge0,t>0\). Reflection reverses the base graph and swapping the two reflected sides reverses every succeeding host. Thus the reverse graph also has no strict law. For nonsingular \(A\), the separation and integral argument in Round 1, §4.1 applies with this local hypothesis, producing \(y\ge0,\ Ay\le\mathbf1,\ \sum y_j=p/2\) and
\[
 |\det A|\,Z_m(A,t)\le\prod_j(1+t y_j)^{-m-1}
                         \le\big[(1+t)^q(1+t/2)\big]^{-m-1}.
\]
Indeed all \(y_j\le1\) by nonsingularity and \(Ay\le\mathbf1\). Holding the sum of two fractional coordinates fixed, their product of factors \((1+t y_j)\) is concave as a function of the first coordinate, so a minimum occurs with one coordinate at 0 or 1. Iterate to leave \(q\) ones and one half. Singular matrices give zero on the left. No all-depth estimate is used here.

### 3.1. [PROVED] What the depth theorem uses

The proof of (7) is independent of how the components were obtained. It works for a \(q\)-free graph with positive in- and out-degrees equipped with nonempty proper cyclic masks satisfying (4), with the following properties.

1. Each edge assigns source components to target components with the lifted window containment of §2.
2. Each target component is hit by some incoming edge.
3. Every walk of length \(q-1\) sends all starting components to one component.

Indeed the same pullback and two-predecessor argument applies word for word. The resulting hulls may have any size up to \(p-1\), and (8) still gives the strict-test exclusion. Thus a representation meeting these conditions suffices even if obtained from an arbitrarily deep presentation.

**[PLAN] Boundary of this route.** At \(k=2q\), the bound on the missing gap becomes zero and even if (5) extended there, level counting would only guarantee merging after \(q\) steps. For a merger at exactly \(q\), the proposed opposite predecessor length becomes \(-1\). One must deal with both the absence of a cut and the timing of the merger. A possible approach is to construct two cyclic orders directly on incoming *walks* and to show that, wherever their pullbacks first agree, the two blocks have already merged by step \(q-1\) on the relevant continuations. The unrestricted construction does not supply this.

## 4. [PROVED] Simultaneous outside-column duality

From here on \(p\) denotes a vector. A *first failing level* now refers to the first strict failure at the CH threshold \(1/q\), if one exists. At this level maximize the minimum supported out-mass over that level. This maximum \(\beta>1/q\) exists by optimizing on the closed simplex for every nonempty set and dropping zeros. Choose a smallest support attaining it and let its induced adjacency be \(A\). Write
\[
   Ax=A^Tp=\mathbf1,\quad x,p>0,\quad
   \mathbf1^Tx=\mathbf1^Tp=s=1/\beta<q.                              \tag{9}
\]
Here and below the two matrix equations mean \(Ax=\mathbf1\) and \(A^Tp=\mathbf1\).

For completeness, let \(b<\beta\) exceed the best values on all proper nonempty subsets. Then \(K=A-bJ\), with \(J\) the all-ones matrix, has \(Ku>0\) for a positive \(u\). If \(Kv\ge0\) and \(v\) had a negative coordinate, follow \(u+tv\) to its first zero coordinate. The image stays strictly positive, giving a smaller strict support. Thus \(K\) is invertible by testing both signs of a kernel vector, and \(H=K^{-1}\ge0\). For \(L=\mathbf1^TH\mathbf1\), the vectors \(H\mathbf1/(1+bL)\) and \(H^T\mathbf1/(1+bL)\) solve (9)'s equations and are positive. Also \(A=K+bJ\) is invertible, since \(Av=0\) implies \(v=-bH\mathbf1\,\mathbf1^Tv\) and hence \(\mathbf1^Tv=0\). Normalizing \(x\) attains \(1/s\), which exceeds every such \(b\), proving \(1/s=\beta\). The support is strongly connected by restriction to a terminal component.

**Rigidity.** Every homomorphism of this support into the level is an induced embedding. Indeed its pulled-back adjacency \(A'\) dominates \(A\). If row \(i\) gains an incidence, replace \(x\) by \(x-\epsilon A^{-1}e_i\). For sufficiently small positive \(\epsilon\) the weights stay positive, all the other old scores stay one, and the gain in row \(i\) pays its loss by continuity. The sum drops by \(\epsilon p_i>0\). Pushing forward would beat \(\beta\). Thus \(A'=A\), and identifications are impossible by invertibility. In particular any simultaneous replacement of the old complete pairs preserving their arcs must preserve every nonarc as well.

**One dual for the entire eligible set.** Take **all** outside vertices with score at least one against \(x\), and write the enlarged matrix as
\[
     M=\begin{pmatrix}A&B\\ C&D\end{pmatrix},\quad Cx\ge\mathbf1,\quad
     R=CA^{-1},\quad Q=D-RB,\quad \sigma^T=p^TB-\mathbf1^T.
\]
Then a single vector \(\lambda\) satisfies
\[
 \boxed{\ \lambda\ge0,\quad
 \lambda_i=0\ \text{if }(Cx)_i>1,\quad
 p^T-\lambda^TR\ge0,\quad \sigma^T+\lambda^T Q\le0.\ }              \tag{10}
\]
The inequalities are coordinatewise, including columns of deficient reverse score.

To see this, \(M\binom{x}{0}\ge\mathbf1\) in block column notation, and no law can score strictly above \(1/s\) in every row of \(M\), by level optimality. Separate the convex hull of its columns from the open orthant of scores \(>1/s\). The separating functional is nonnegative since the orthant is unbounded upwards in every coordinate. Scale it to sum \(s\) and write it as \((a^T,\lambda^T)\). It satisfies \((a^T,\lambda^T)M\le\mathbf1^T\). Pairing with the extended \(x\) gives equality of the two bounds \(s\). Thus \(a^TA+\lambda^TC=\mathbf1^T\) since \(x>0\), and \(\lambda\) vanishes on strict outside rows. Solving for \(a\) and using the outside-column inequalities proves (10). Conversely (10) gives just such a separator, including the normalization by pairing the old columns with \(x\).

The exact primal alternative to (10), for simultaneous improvement on all these rows, is
\[
  r,z\ge0,\qquad \sigma^Tz>p^Tr,\qquad
                   (Rr+Qz)_i\ge0\quad\text{whenever }(Cx)_i=1.       \tag{11}
\]
Indeed the masses \(x+\epsilon A^{-1}(r-Bz),\epsilon z\) give old scores \(\mathbf1+\epsilon r\), outside scores \(Cx+\epsilon(Rr+Qz)\), and sum \(s+\epsilon(p^Tr-\sigma^Tz)\). Conversely rescale any simultaneous strict improvement to scores at least one with total mass below \(s\), let \(r\) be its old-row slack and \(z\) its outside masses, and solve the old equations. Directly, the sum of the gain in (11) and \(\lambda^T(Rr+Qz)\) is
\[
  (\sigma^T+\lambda^TQ)z-(p^T-\lambda^TR)r\le0.
\]
The same alternative holds on any chosen subset of the eligible vertices by restricting the blocks and recomputing the dual. In particular one may choose just the positive outside support in (11) to recover the active-row convention of Round 1, Eq. 21. The all-row dual need not restrict to a dual after some rows are dropped.

**Single tie.** For a tied outside vertex with gain \(\sigma>0\), use just that vertex. Then \(D=0\) and (10) implies
\[
              CA^{-1}B\ \ge\ \sigma\max_j (CA^{-1})_j/p_j.           \tag{12}
\]
The maximum is positive since \(CA^{-1}\mathbf1=Cx=1\). Indeed \(\lambda\) is at most the reciprocal of that maximum and \(\lambda CA^{-1}B\ge\sigma\). This strengthens the zero-slack sign check in the single-tie case.

## 5. [PROVED] Many nonreal modes at every scale

On a strongly connected \(q\)-free graph assume only \(x>0,\ Ax=\mathbf1,\ s=\sum x_i\le q\), as in particular follows from (9). Write \(P=A\operatorname{diag}(x)\), and let \(\pi\) be its positive stationary law. One exists by taking a convergent subsequence of Cesàro averages of iterated laws. The difference under one more iteration tends to zero, and a stationary support is closed, hence full by strong connectivity.

For every integer \(r\ge1\) with \(8r\le q\), put \(n=\lfloor q/(8r)\rfloor\). Counting algebraic multiplicity, **more than \((n+7)/18\)** eigenvalues satisfy
\[
       |\Im\lambda|>\frac1{72(r+1)},\qquad
       |1-\lambda|<\frac5r.                                          \tag{13}
\]
The proof produces mutually orthogonal observables even when \(P\) has Jordan blocks. There is no claim that the upper radius is informative at the smallest scales.

### 5.1. [PROVED] A filtered second-moment estimate

All eigenvalues are in the unit disk since \(P\) is stochastic. In the stationary inner product \(\langle f,g\rangle_\pi=\sum_i\pi_i\bar f_i g_i\), the squared Hilbert–Schmidt norm is
\[
             \sum_{i,j}\frac{\pi_i P_{ij}^2}{\pi_j}
              =\sum_j\frac{x_j}{\pi_j}\sum_i\pi_iP_{ij}=s .
\]
Upper triangularization in an orthonormal basis gives \(\sum|\lambda|^2\le s\). The missing closed walks give \(\sum\lambda^j=0\) for \(1\le j\le q\).

Let \(T_r(z)=(1+\cdots+z^{r-1})/r\), \(\mu(z)=zT_r(z)\), and \(H_r(z)=\sum_{j=2}^{r-1}(1-j/r)z^j\). We use
\[
                   r|\mu(z)|^2\le3|z|^2+2\Re H_r(z) \quad(|z|\le1).
                                                                         \tag{14}
\]
Here are the algebraic details. For \(|w|=\rho<1\),
\[
 \left(\rho^2(1-\Re w)+(1-\rho^2)\Re\frac{w^2}{1-w}\right)|1-w|^2
                         =2(\Re w-\rho^2)^2 .
\]
Divide by \(|1-w|^2\), put \(w=ze^{i\theta}\), and average against \(r|T_r(e^{i\theta})|^2\,d\theta/(2\pi)\). Expanding the square shows that the integral of \(e^{ij\theta}\) is \((1-|j|/r)_+\). The geometric series therefore gives
\[
         (1-\rho^2)\Re H_r(z)\ge-\rho^2(1-(1-1/r)\Re z).
\]
Also \(r|T_r(z)|^2\le1+2(1-1/r)\Re z+2\Re H_r(z)\), since the difference right minus left equals
\((1-\rho^2)\sum_{j=1}^{r-1}|1+\cdots+z^{j-1}|^2/r\) by expansion. Multiply by \(\rho^2\) and use the preceding lower bound to obtain (14). Extend to the boundary by continuity. Summing over eigenvalues now gives
\[
                  \sum|\mu(\lambda)|^2\le3s/r<24(n+1).                \tag{15}
\]

### 5.2. [PROVED] Removing one Perron factor

Write \(\mu=\mu(\lambda)\) and \(\nu=\mu^8\). The power sums of \(\nu\) vanish through degree \(n\), since the corresponding polynomials in \(\lambda\) have degrees between 1 and \(8rn\le q\). Thus \(\prod_\lambda(1-z\nu)=1\bmod z^{n+1}\) by taking its formal logarithm. Removing one Perron factor \(1-z\) gives
\[
        \prod_{\lambda\ne\text{one Perron copy}}(1-z\nu)
                    =1+z+\cdots+z^n\bmod z^{n+1}.
\]
The absolute value of its coefficient of degree \(n\) is at most \((\sum_{\rm remaining}|\nu|)^n/n!\), by multinomial expansion. Therefore \(\sum|\mu|^8\ge1+(n!)^{1/n}>1+n/3\), using \(\log n!\ge\int_1^n\log u\,du\) and \(e<3\).

Set \(I_\lambda=|\Im(\mu^4)|\). Since \(\sum\mu^8=0\),
\[
      \sum I_\lambda^2=\tfrac12\sum|\mu|^8>\tfrac12+n/6 .
\]
For \(I_\lambda\le1/36\) we have \(I_\lambda^2\le|\mu|^2/216\), by writing \(I^2=I^{3/2}I^{1/2}\). By (15) these terms contribute less than \((n+1)/9\). Each term is at most one, so more than \((n+7)/18\) have \(I_\lambda>1/36\). Then \(|\mu|>1/\sqrt6\) and \(|1-\lambda||\mu|\le2/r\) by the geometric sum. Finally \(|\Im \lambda^j|\le j|\Im\lambda|\) by factoring the difference with its conjugate. The nonnegative coefficients of \(\mu^4\) sum to one with mean exponent \(2(r+1)\), giving (13).

**Distinct scales.** For \(r=1,1024,1024^2,\ldots\) up to \(q/8\) the distance bands in (13) are disjoint, since \(5/(1024r)<1/(72(r+1))\). Thus even ignoring multiplicities there are at least as many distinct conjugate pairs as these scales.

### 5.3. [PROVED] Orthogonal observables

Order a stationary orthonormal triangularization with the constant function first, followed by the selected eigenvalues with \(\Im(\mu^4)>1/36\). This is possible by choosing successive eigenvectors of the complementary compression. There are more than \((n+7)/36\) such entries by conjugacy. The associated basis functions \(f\) have mean zero, norm one and \(\langle f,P^j f\rangle_\pi=\lambda^j\) by triangularity. For a stationary walk \(X\),
\[
 \mathbb E|f(X_j)-f(X_0)|^2=2-2\Re\lambda^j\le10j/r,\qquad
 \mathbb E|f(X_j)-\lambda^j f(X_0)|^2=1-|\lambda|^{2j}.
\]
If \(T\) is the sum of four independent uniforms on \(\{1,\ldots,r\}\), independent of the walk, then
\(\Im\mathbb E[\overline{f(X_0)}f(X_T)]>1/36\).
This gives a common sign at the same random time for the whole orthogonal family.

## 6. [PROVED] A common parent law and the exact part of the energy it captures

Work with (9) at a positive level \(R(G)\), on pairs \((T_i,U_i)\). On every arc \(i\to j\) choose any witness \(v(i,j)\in U_i\cap T_j\). For every used parent vertex \(v\) put
\[
 d_{jv}=\sum_{i:v(i,j)=v}p_i,\qquad
 r_{iv}=\sum_{j:v(i,j)=v}x_j,\qquad
 c_v=\sum_j x_jd_{jv}=\sum_i p_i r_{iv}.
\]
The first two arrays are laws in \(v\) by (9), supported in \(T_j,U_i\) respectively. The common masses satisfy \(\sum c_v=s\) and \(0<c_v\le1\). Indeed the assigned arcs are contained in the rectangle \(L_v\times H_v\), where \(L_v=\{i:v\in U_i\}\) and \(H_v=\{j:v\in T_j\}\). The whole rectangle consists of arcs, so \(p(L_v),x(H_v)\le1\) by (9). The total assigned product mass is at most their product.

Set means and variances at unused vertices to zero. For any complex function \(f\) let \(g_v\) be the mean of \(f_j\) under \(x_j d_{jv}/c_v\), and let \(V_v\) be its mean squared deviation. Set \(b_{ij}=\sum_{v\in U_i}d_{jv}\), extending unused masses by zero. Since each nonzero term comes from \(U_i\cap T_j\), \(0\le b_{ij}\le A_{ij}\). For **every** row \(i\),
\[
\begin{split}
 \sum_{j\in O_i}x_j|f_i-f_j|^2
   &=\sum_{v\in U_i}c_v\big(|f_i-g_v|^2+V_v\big)\\
   &\quad+\sum_{j\in O_i}x_j(1-b_{ij})|f_i-f_j|^2.                     \tag{16}
\end{split}
\]
Expand the variance about \(f_i\) and interchange the two sums. In reverse, replace \(x,p\) by \(p,x\), \(d\) by \(r\), and use the corresponding tail means. The **same** \(c_v\) works. The stationary laws for the two walks need not coincide.

Under the stationary arc law \(\gamma_{ij}=\pi_i A_{ij}x_j\), write \(V=v(i,j)\), \(E_f=\mathbb E_\gamma|f_i-f_j|^2\). Then
\[
  \mathbb E_\gamma[c_V|f_i-g_V|^2]\le E_f,\qquad
  \mathbb E_\gamma[c_V|f_j-g_V|^2]\le4E_f.                              \tag{17}
\]
For the first inequality group by \(i,v\), use \(r_{iv}\le1\) and (16). For the second use \(|a+b|^2\le2|a|^2+2|b|^2\), \(c_v\le1\), and the first inequality. Thus (17) applies simultaneously to all the functions of §5 with \(E_f\le10/r\), for every choice of arc witnesses.

**[PROVED] What the extra arcs must pay.** Let \(\beta_-\) be the best supported out-mass at the parent level. Define the row loss \(L_i=\sum_{j\in O_i}x_j(1-b_{ij})\). For every \(u\in T_i\),
\[
  c(O_G(u))=1-L_i+c(O_G(u)\setminus U_i).                              \tag{18}
\]
This follows from \(U_i\subseteq O_G(u)\) and \(\sum_{v\in U_i}c_v=1-L_i\). The law \(c/s\) has a used row \(u\) with score at most \(\beta_-\). For this **same** \(u\), every \(i\) with \(u\in T_i\) satisfies
\[
                   L_i\ge 1-s\beta_-+c(O_G(u)\setminus U_i).
\]
Such an \(i\) exists by construction. The reverse statement holds with the same law by reflection of the tower. At a first failure \(\beta_-\le1/q\), and if the first failure is at \(2q\) then \(\beta_-=2/(2q+1)\) by (1). In that case \(1-s\beta_->1/(2q+1)\), even when the excess over \(1/q\) is arbitrarily small. Equation (16) weights this very loss by squared differences.

**[CONJECTURE] Remaining implication.** It would suffice to show that at every first failing level some assignment of witnesses, in one of the two orientations, has \(L_i<1-s/q+c(O_G(u)\setminus U_i)\) for at least one incident \(i\) at **each** used \(u\in T_i\), with the quantifier over \(u\) taken first. Then (18) would pass the strict \(1/q\) test to the parent. This implication has no proof here. Small energy in (16) permits a large loss on pairs whose observable values nearly coincide, and (17) downweights small \(c_v\). Neither argument establishes the required mass inequality.

### 6.1. [PROVED] A quantitative winding obstruction at arbitrary depth

Return to circumference \(N=2q+1\), and put \(b=2/N\). Keep (9) and **any** coloring of \(L^k(F)\) into the base circle, with \(k\ge1\) arbitrary. No proper-mask hypothesis is needed here. For a \(k\)-edge history \(h\) ending at \(v\) and a \(k\)-edge future \(f\) starting there, let \(T_v(h,f)\) be the sum of the \(k\) integer steps in \(\{1,2\}\) as the window shifts from \(h\) to \(f\). In particular
\[
       k\le T_v(h,f)\le 2k,\qquad
       T_v(h,f)\equiv c(f)-c(h)\pmod N
\]
for the given coloring \(c\). Choose one reference future \(f_v\) at each vertex freely. On an edge \(e=v\to w\) write \(f_e\) for the first \(k\) edges of \(e f_w\). Mark the edge when the following function is nonconstant over histories at \(v\).
\[
                         T_v(h,f_e)-T_v(h,f_v).                         \tag{19}
\]
Equivalently two histories give a nonzero alternating sum on the two indicated columns of the table. It is a nonzero multiple of \(N\). Let \(B\) now denote the set of marked edges.

**Unmarked edges have supported value at most \(b\) in both orientations.** Define
\[
       g_v(h)=\widehat c(f_v)-T_v(h,f_v),\qquad
       I_v=[\min_h g_v(h),\max_h g_v(h)]
\]
using any integer lifts of the reference colors. If \(h'\) is the shift of \(h\) along \(e\), write \(a(h,e)\) for the first step and \(a_e\) for the last step from \(f_e\) to \(f_w\). Counting the \(k+1\) steps in two ways gives
\[
          a(h,e)+T_w(h',f_w)=T_v(h,f_e)+a_e .
\]
Thus \(g_w(h')-g_v(h)-a(h,e)\) is a multiple of \(N\), constant in \(h\) on an unmarked edge. Translate \(I_w\) by the negative of that constant. The image of a minimizing history at \(v\) is then at most \(\min I_v+2\), and the image of a maximizing one is at least \(\max I_v+1\). This proves (8).

For this argument intervals are integer intervals modulo simultaneous translation of their two endpoints by \(N\), with their full lengths retained even beyond one turn. Rule (8), transfer to a container and projection of the antichain to starts use only comparisons of lifts, so the proof in §3 works unchanged. In particular a loop would require a multiple of \(N\) between one and two. Reversal also works. Map \([a,d]\) to \([-a,k-d]\), an interval since \(d-a\le k\). The two inequalities of (8) then hold on the reversed edge. This proves the claim.

**Mass forced onto the marked edges.** With \(\delta=1-bs>1/N\), for each of \(z=x\) and \(z=p\) one has the simultaneous bounds
\[
  \boxed{\quad
  \sum_{(i,j)\in B}z_i z_j\ \ge\ \frac{\delta^2}{2(1-b)},\qquad
  z(S)\ \ge\ \frac{\delta}{1-b}
       \quad\text{for every vertex cover } S\text{ of } B .
       \quad}                                                         \tag{20}
\]
The same marks work in both inequalities and for both vectors. Use the forward graph for \(x\) and its reverse for \(p\), so every original row has score one. For a remaining vertex set of mass \(s-u\), some row has unmarked internal score at most \(b(s-u)\). Its marked score, even counting just internal edges, is at least \(1-u-b(s-u)=\delta-(1-b)u\). Delete this row and repeat with the new \(u\). The sum of the deleted masses times the positive parts of these lower bounds is at least the integral of the decreasing function \((\delta-(1-b)u)_+\) from 0 to \(s\). The zero occurs by \(s\), since \(s\ge1\). This gives the first inequality, as each tail is charged once. For a vertex cover, deletion leaves no marked internal edge, so the lower bound at \(u=z(S)\) must be nonpositive, or the remainder is empty. This proves the second.

In fact any set meeting every nonzero alternating rectangle of histories and futures, anywhere on the four constituent walks, has the same lower bound on its mass. After deletion, if the remainder had every score above \(b\) times its mass, restrict to a terminal strong component of the remainder and renormalize. The restricted coloring has no alternating rectangle. All its edges are unmarked for any surviving reference futures, a contradiction. The same argument for reverse scores uses an initial strong component in the original orientation. In either case the component has internal incoming and outgoing arcs, as a singleton could not pass the test.

**[PLAN] Remaining quantitative problem.** Equation (20) holds for every reference choice at every depth, even when \(s\) is arbitrarily close to \(q\). A sufficient next step is to find one coloring and one choice for which either weighted marked-edge sum falls below its bound on a putative first failing support. The incidence loss in (16) and the variation in (19) are different quantities. No estimate converting one into the other is assumed.


## 7. [PROVED] Verification record and scope

The [deterministic verifier](verify_full_ch_v2.py) uses only the Python standard library. It uses integer masks, integer convolution and rational arithmetic, with no random sampling or numerical eigenvalue fits. Run from the repository root with

~~~bash
python3 -B -W error research/dag_ch/astra_full_ch_sovereign_v2/verify_full_ch_v2.py
~~~

The run printed **PASS**, exited with **code 0** and emitted **zero warnings**.

| Check | Exact finite scope |
|---|---|
| Active maximal-pair hosts | For \(q=3,4,5,6,7,8\) the final tested depths were \(5,7,8,9,10,11\), respectively. The final active orders were \(196,2232,1397,1326,1490,1700\). |
| Masks and orders | 12,871 vertices and 733,287 arcs across the positive levels. There were 5,951 repeated masks beyond the first occurrence, 369,042 nonconstant component maps and 4,881,871 order comparisons counting repeated tests. The pair-transition recursion also checks the disappearance of distinct trajectories by \(k-q\) steps when \(k>q\). |
| Opposite predecessors | All 2,646,699 pairs of lengths \(1\le\ell_1,\ell_2<q\) for \(3\le q\le200\). The cut check uses 1,148,448 combinations of masks, cuts and hit subsets for \(3\le q\le6\). |
| Base equality and coefficient rounding | All 174,714 nonempty circle supports for \(3\le q\le8\), with 5,760 completed choice cycles from the least occupied point. Two-coordinate rounding on the twelfths grid at three positive rational parameters. |
| Spectral estimates | 3,289 rational complex disk tests and 75 Perron-deleted coefficients from integer cyclic convolution. |
| Parent and outside tests | 70 paired selector trials with explicit left and right weights, and 117 Schur dual controls including old-row slack. |
| Winding | 1,476 alternating comparisons on the Round 1 marker coloring of the \(3q+1\) circle with steps 1 through 3 for \(3\le q\le10\). Three constant-step histories witness 90 distinct marked arcs in total. |

The host computation iterates maximal pairs with nonempty sides at each step, a finite family on which to test the list and mask lemmas. It does not enumerate all completed lists in §1 or all laws. The selector and Schur controls check algebra, without assuming they are first failing supports. The winding controls have \(s=q+1/3\) and \(\delta>0\), so they exercise the proof of (20) with the actual positive \(\delta\), outside the hypothetical regime \(s<q\). They give lower bounds on the marks using explicit histories. The universal conclusions rest on the proofs above. No Lean, Lake or Colab run is part of this verification.

**[CONJECTURE] Final scope.** The unresolved assertion is exclusion of a strict \(1/q\) law at **all** depths \(k\ge2q\). By the strictification and finite marker embedding in [Round 1, §§1–2](../astra_full_ch_sovereign/report.md), this remaining assertion together with (1) is equivalent to the literal all-\(q\) target. No uniform bound on the necessary marker depth is inferred from the finite checks.

