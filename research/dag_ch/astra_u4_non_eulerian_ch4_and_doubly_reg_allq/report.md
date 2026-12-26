# Bidirectional packing, short directed paths and the proposed degree bound

All graphs below are finite, simple and nonempty unless a vertex set is explicitly allowed to be empty. Write \(Q_q\) for absence of directed cycles of lengths \(1,\ldots,q\). Degrees and cut sizes are integers. All arguments are uniform in \(d\ge1\).

## Results and limits

| Question | Verdict |
|---|---|
| Uniform backward packing on all Eulerian \(Q_4\), or the full LP on every out-regular \(Q_4\) | **Open.** Theorem 1 proves the uniform certificate for arbitrary sparse links between regular blocks with internal expansion and a restricted quotient. It includes non-Eulerian shrinking buffers with zero far cut. |
| Are the two listed cases an exhaustive reduction? | **No, as stated.** Section 3 gives strongly connected non-Eulerian graphs where the deficit-supported forward and return terms jointly have negative optimal lower bound. Excess-degree centers rescue the example. |
| Transfer to unrestricted \(CH(3)\) | **Open.** Theorem 1 proves the parallel score in the same structural class at \(q=3\). Source immunity alone does not supply the missing estimate. |
| Doubly regular \(CH(3)\) as an order inequality | **Already proved for every cut size** by the repository's Seymour theorem. Section 4 gives a cut-local proof with that input. |
| \(k=3\) internal maximum and back-arc repair | **Partial.** Theorem 3 repairs the lift using residual capacity. Section 6 proves integral saturation on a family crossing \(3d/4\) with an empty far set and a unique minimum separator. Theorem 4 and §7.1 show that even the internal claim on actual minimum-cut sides would imply unrestricted \(CH(3)\). The universal maximum and Live Gate 7 remain open. |
| Single-side \((*_{Q4})\) | **False in both regimes.** Section 8 gives infinite counterexamples, including exact \(s/d=29/40\) and maximum degree exactly \(d\). Section 9 proves a replacement for ordered cores and excludes \(s\le3d/4\) under explicit local degree hypotheses. |

Throughout, \(e(P,Q)\) counts arcs from \(P\) to \(Q\), \(e(P)=e(P,P)\), and \((v)_+=\max(v,0)\). The supporting script uses only integers and `fractions.Fraction`. Its finite graph checks illustrate the proofs. Universal quantifiers are justified below, including by polynomial identities checked coefficient by coefficient. No numerical optimization or unreported computational search is needed.

## 1. The score and the certificate

Let \(O(x), I(x)\) be the successor and predecessor sets. Let \(H(x)\) denote vertices reachable in one or two steps, \(N_2(x)=H(x)\setminus O(x)\) and \(Q(x)=\{y\in N_2(x):x\in N_2(y)\}\). A new twin pair is an **ordered** pair of distinct vertices incomparable by \(H\) which share a successor or share a predecessor. Let \(T\) be the set of these pairs, and \(T[U]=T\cap U^2\).

For an out-regular \(Q_q\) graph of degree \(d\) put
\[
 \delta_x=|H(x)|-2d,\qquad
 S_4(x)=2\delta_x,\qquad
 S_3(x)=\delta_x+|N_2(x)\setminus Q(x)|,\qquad
 \Delta_q=\sum_x S_q(x)+|T|.
\]
In particular \(S_3=2|N_2|-d-|Q|\). The union of the diagonal, \(H,H^\top,T\) has size \(n(qd+1)+\Delta_q\). Indeed \(H\cap H^\top\) is empty at \(q=4\) and equals the reciprocal strict second pairs at \(q=3\). Thus \(\Delta_q\ge0\) implies \(n\ge qd+1\).

For the backward coefficient \(\Phi^-(w)=\sum_{x\in I(w)}S_q(x)+|T[I(w)]|\) write
\[
 U_q=\frac1d\sum_w\Phi^-(w)
 =\sum_x S_q(x)+\frac1d\sum_{(x,y)\in T}|O(x)\cap O(y)|\le\Delta_q. \tag{1}
\]
This follows by counting with multiplicity. It is the full packing \(\alpha=0,\ \mu_w=1/d\). Each vertex has load one and each pair has load at most one. It need not be feasible under the extra support restriction on \(\mu\) in the Wave 17 experiments.

For any \(w\), writing \(k=|I(w)|\) and \(N[w]=I(w)\cup\{w\}\cup O(w)\), the \(q=4\) identity is
\[
 \Phi^-(w)=k(k+1-2d)+2\sum_{x\in I(w)} |H(x)\setminus N[w]|.
\]
Every two members of \(I(w)\) share \(w\). A comparable unordered pair cancels two units of the internal reach sum, and every row includes \(w\) and its \(d\) successors. This identity alone does not give the required sign for \(k=d\).

## 2. Sparse inter-block arcs, including shrinking and branching buffers

**Theorem 1.** Let \(q\in\{3,4\}\), and partition a \(d\)-out-regular \(Q_q\) graph into blocks. Assume the following.

* Each block induces a doubly \(a\)-regular graph on \(M\ge qa+1\) vertices, with \(a\) allowed to vary, including zero. For every nonempty internal subset \(Z\), its closed internal out-neighborhood has size at least \(\min(M,|Z|+a)\).
* The loopless quotient, with a directed edge for any nonempty inter-block link, is \(Q_3\) and contains no transitive triangle. There is no restriction on how densely, evenly or symmetrically the links are populated.

Call the internal arcs \(A\) and all other arcs \(B\). Write \(b_x=d-a_x\) for the external out-degree and \(c_x=|I_B(x)|\) for the external in-degree. Then
\[
 \boxed{\displaystyle U_q\ \ge\ \frac{q-2}{q-1}\sum_{w:c_w=0} b_w\ \ge\ 0.} \tag{2}
\]
The internal expansion assumption holds, for example, for directed cycle powers with steps \(1,\ldots,a\). Around the circle each gap of \(g\) missing vertices adds \(\min(g,a)\) new vertices, and summing gives the assertion. Equivalently the expansion assumption is the usual vertex connectivity lower bound \(a\) when \(a>0\), by taking the open boundary as a separator whenever it does not fill the complement. The quotient condition permits transitive triangles **inside** blocks and triangles using two blocks.

### 2.1 Allocating the score to external arcs

Use \(H_A\) and \(H_A^-\) for forward and reverse internal reach in one or two steps. In a block of degree \(u\), put
\[
 e_x=|H_A(x)|-2u,\qquad f_x=|H_A^-(x)|-2u .
\]
Both are nonnegative by expanding \(\{x\}\cup O_A(x)\) and its reverse. The reverse expansion follows by applying forward expansion to the complement of a closed in-neighborhood when that complement is nonempty. On each block \(\sum e=\sum f\). For \(q=3\) write \(z_x=|N_{2,A}(x)\setminus Q_A(x)|\). The number of vertices in the same block comparable to \(x\), including \(x\) itself, is
\[
 \begin{cases}
 4u+1+e_x+f_x &(q=4),\\
 3u+1+z_x+f_x &(q=3).
 \end{cases} \tag{3}
\]
A path leaving the block cannot return in two steps. For the second line subtract the reciprocal intersection \(u+e_x-z_x\).

Fix an external arc \(x\to w\). Use the following local variables throughout this proof.
\[
 u=a_x,\quad t=d-u>0,\quad a=a_w,\quad s=d-a,\quad c=c_w\ge1,\quad
 R=qu+1,\quad p=\frac{(q-2)d}{q-1}.
\]
Let \(L=|O_B(O_B(x))|\), counting distinct endpoints, and let \(J\) be the block of \(w\). Put \(T_x=O_B(x)\cap J,\ m=|T_x|\), \(P=H(x)\cap J\), \(E=|P|-m\). Internal expansion gives
\[
 E\ge\min(a,M_J-m)\ge\min(a,(qa+1-t)_+),\qquad L\ge s.
\]
The internal reach, the \(t\) external successors, the \(L\) double-external endpoints and the \(E\) extra vertices in \(J\) are disjoint by the quotient hypotheses. Consequently
\[
 \delta_x\ge e_x+(L-s)+s-t+E. \tag{4}
\]
At \(q=3\) the \(E\) vertices cannot return to \(x\) in two steps, by absence of quotient digons and triangles. They supply another \(E\) units in \(S_3\).

For clarity, count the cost of all comparabilities in \(I_B(w)\). Begin with \(c\) possible partners for each \(x\in I_B(w)\), including itself. After same-block exclusions (3), the remaining count for this row is at least \((c-R)_+\) minus the extra terms in (3). The summed cost of those extra terms is paid from the internal terms in (4). Indeed each \(x\) occurs \(t\) times, constant on its block, and
\[
 t\sum(e+f)\le2d\sum e,\qquad t\sum(z+f)\le d\sum(z+e).
\]
Here and below we allocate \(dU_q\), giving \(dS_q(x)/t\) to each external arc from \(x\). Blocks with \(t=0\) have nonnegative rows and require no allocation.

Parents from distinct blocks cannot be directly adjacent, since both point into \(J\). Any comparability between them uses two external arcs. Its endpoint lies in \(O_B(O_B(x))\setminus O_B(w)\), a set of size \(L-s\), since an external parent of \(w\) cannot also be its successor. At \(q=4\) each costs two ordered pairs, paid by \(2d(L-s)/t\). At \(q=3\) a reciprocal pair costs one in each direction. A one-way pair costs two in its unique direction, paid by \(L-s\) and the corresponding nonreciprocal second vertex in \(S_3\), multiplied by \(d/t\ge1\). Those vertices are disjoint from the internal and \(J\)-terms. This count works after summing over the parents of each \(w\), without assigning the reverse loss twice.

There is also a disjoint credit
\[
 C_{xw}=2|I_A(w)\setminus P|.
\]
Each such predecessor shares \(w\) with \(x\), is outside \(H(x)\), and cannot reach \(x\) in two steps by the quotient hypotheses. These are pairs with one internal and one external parent at the center \(w\). All counts are per center, as required by (1).

We have proved that \(dU_q\) is at least the sum over the external arcs of
\[
 F_{xw}=\frac{(q-2)d}{t}(s-t+E)
       +{\bf1}_{q=3}\frac{dE}{t}+(c-R)_++C_{xw}. \tag{5}
\]
We prove \(F_{xw}\ge p(1-s/c)\) per arc or in aggregate over the \(m\) arcs from a fixed \(x\) to a fixed \(J\). Summation then gives (2), since
\[
 \sum_{x\to_B w}(1-b_w/c_w)=\sum_x b_x-\sum_{w:c_w>0}b_w.
\]

### 2.2 The case \((q-1)a+1\le t\)

Here \(s\ge p\). Put \(y=s-R\) and \(D=s-t+E\). Then
\[
 D\ge\max(s-t,(q-2)(t-s)-y),\qquad (q-1)D\ge-y.
\]
If \(D<0\), then \(t>s\) and \(y>0\). The first term of (5) is at least \(-py/t\). Since \(p/t\le1\), adding \((c-s+y)_+\) gives at least \(p(c-s)/t\) for \(c\le s\), and at least \(c-s\) for \(c>s\). Both suffice.

If \(D\ge0\), only \(c>s,\ y<0\) needs checking. When \(t\le s\), the first term is at least \(-py/c\). When \(t>s\), use \(D\ge-y\) and \((q-2)d/t\ge1\) for the same conclusion. Add \((c-s+y)_+\ge(p/c)(c-s+y)\).

### 2.3 The case \((q-1)a+1>t\)

Here \(E=a+h,\ h\ge0\), and \(s-t+E=u+h\). At \(q=3\) we already have \(d(u+a)/t\) from the row. If \(t\le2d/3\) this is at least \(p\). Otherwise \(R=3u+1\le d\) by integrality, and
\[
 (c-R)_+ +ps/c\ge s/2 .
\]
For \(c\le d\) use just \(ps/c\). For \(c>d\) use \(c-d\ge(s/2)(1-d/c)\). This suffices since \(d(u+a)/t\ge a\).

At \(q=4\) put \(G=2du/t\). If \(t\le3d/4\), then \(G\ge p\). Otherwise set \(\ell=p-G>0\). If any arc in this group fails the simpler bound \(G+(c-R)_++ps/c\ge p\), then
\[
 s<\max_{v\ge0}v(\ell-(v-R)_+)/p
 =\begin{cases}R\ell/p & R\ge\ell,\\ (R+\ell)^2/(4p)&R<\ell.\end{cases}
 \ \le d/3+1. \tag{6}
\]
Indeed in the first case use \(\ell/p=(d-4u)/(d-u)\), \(4u(d-4u)\le d^2/4\) and \(d-u>3d/4\). In the second case \(6u+1<p\) since \(G\ge2u\). Thus \(R+\ell\le p+2u+1\le4p/3+2/3\), giving \(8d/27+4/9+1/(6d)<d/3+1\).

To handle all \(c\)'s in this group together, let \(e(T_x)\) be its internal arc count. There are two bounds on the sum of \(|I_A(w)\cap P|\) over \(w\in T_x\).
* Since \(T_x\) sends \(ma-e(T_x)\) arcs to \(P\setminus T_x\), orientation gives the bound \(mh+2e(T_x)\).
* For each \(w\) expand \(Z=\{w\}\cup O_{T_x}(w)\) inside \(J\). Its closed out-neighborhood lies in \(P\) and misses \(I_A(w)\) by \(Q_3\). Since \(a>0\), expansion gives at least \(|Z|+a\) vertices. This yields \(mh+m(m-1)-e(T_x)\).

Combining with weights \(1/3,2/3\) gives a mean at most \(h+2(m-1)/3\). Thus the group average of \(C_{xw}+2dh/t\) is at least \(2a-4(t-1)/3\). In particular the mean of \(F_{xw}+ps/c-p\) is at least
\[
 G+4u/3+4/3-2s+\operatorname{mean}_{w\in T_x}((c-R)_++ps/c).
\]
If the first four terms are negative, then \(u<3s/5\) since \(G\ge2u\). The mean is at least \(2\sqrt{ps}-R\) by the two-term arithmetic-geometric mean inequality. The total is therefore greater than \(2\sqrt{ps}-12s/5+1/3\). For \(s\ge2\), (6) gives \(d\ge3s-2\) and the squared comparison reduces to
\[
 4ps-(12s/5-1/3)^2\ \ge\ 56s^2/25-56s/15-1/9>0.
\]
The right side has strictly positive coefficients in \(s-2\). For \(s=1\), \(u=0\), so the sharper total is at least \(2\sqrt{2d/3}-5/3>0\) for \(d\ge2\). If \(d=1\), then \(t=1\) and the condition of §2.3 forces \(a=1\), ruling out \(s=1\) here. This proves (2). \(\square\)


### 2.4 What this closes

Take \(c\ge4,\ d=5c+1\), two successive head blocks of degrees \(c-4,c+1\) and sizes \(4c-15,4c+5\), followed by any number of degree-\(c\) buffers of size at least \(4c+1\) and a terminal ring of at least five degree-\(c\) blocks of arbitrary sizes at least \(4c+1\). Use internal cycle powers and send the remaining arcs of each row to distinct vertices of the next block. The last ring block goes to the first. Then
\[
 U_4\ge \tfrac23(4c-15)(4c+5).
\]
This includes the Wave 17 split entry of size \(2(4c+1)\), with disjoint incoming halves and arbitrary shrinking thereafter. For the cut just before the ring, the far count at an entry vertex \(w\) counts ring predecessors of \(w\) outside \(\bigcup_{x\in I_{\rm buffer}(w)} H(x)\). With consecutive halves and the full buffer-to-half link, choose \(w\) at offset \(c\) in the incoming half. Its only ring predecessors are the preceding \(c\) vertices of that half, so the **minimum** far count is zero. No rate of shrinkage or minimum far count enters (2). On Eulerian inputs the same proof gives \(U_q\ge0\) even with no source term.

### 2.5 An attachment estimate without a block assumption on the source side

Let \(V=S\sqcup T_0\) with no arcs from \(T_0\) to \(S\), at \(q=4\). Here \(T_0\) is a vertex set, unrelated to the twin relation \(T\). For \(x\in S\) write \(l_x=|O(x)\cap S|\), \(t_x=d-l_x\), \(h_x=|H(x)\cap S|\). For \(w\in T_0\) let \(k_w=|I(w)\cap T_0|\). There is no condition on either induced graph beyond the standing hypotheses. One has
\[
 \frac d2\big(U_4(D)-U_4(D[T_0])\big)
 \ \ge\
 \sum_{x\in S}\left[l_x\delta_x+t_x(1+h_x)
              +\sum_{w\in O(x)\cap T_0}(k_w-d)\right]. \tag{A}
\]
Assume \(T_0\ne\varnothing\). Internal successor intersections and reachability in \(T_0\) are unchanged. For each \(x\to w\) crossing the cut, the set \(\{w\}\cup O(w)\) uses \(d+1\) of the \(2d+\delta_x-h_x\) terminal slots in \(H(x)\), none in \(I(w)\). Thus at least \(k_w-d+1-\delta_x+h_x\) terminal predecessors of \(w\) are outside \(H(x)\). Even a negative lower bound is valid here. They cannot reach \(x\), so each contributes two ordered pairs at \(w\). Add \(d\delta_x\) and sum (1), dropping only nonnegative pair terms. This proves (A). It counts separately for each incoming arc, so a union over other parents which fills the far cut does not erase the estimate.

In particular if \(k_w\ge d-1\) on entry vertices, and every deficit row in \(S\) has \(t_x\ge-\delta_x\), then \(U_4(D)\ge U_4(D[T_0])\) since \(h_x\ge l_x\). The row hypothesis holds whenever \(2(|S|-1)\le d+1\), by \(l_x\le |S|-1\) and \(\delta_x\ge-(d-1)/2\) from the minimum internal out-degree in \(O(x)\). For an Eulerian terminal component the gain in \(U_4\) is then at least \(2e(S,T_0)/d\). A terminal graph satisfying Theorem 1 gives a nonnegative starting value. This argument also works successively at several closed suffixes satisfying the displayed conditions.

### 2.6 Transfer and the remaining gap

A vertex of \(Q_3\) with \(S_3<0\) must satisfy \(|Q(x)|\ge d-2r_x+1\), where \(r_x=d-|N_2(x)|\). All of \(Q(x)\) lies in its strong component. At a source \(Q(x)=\varnothing\), and a minimum out-degree vertex of \(O(x)\) has internal degree at most \((d-1)/2\) by orientation. Its remaining successors give \(|N_2(x)|\ge(d+1)/2\), hence \(S_3(x)\ge1\) without induction. This restricts where negative rows can occur. Their total still needs a bound. The extra nonreciprocal credits in (5) are what allow the transfer on the indicated class.

For the **order problem** at either cutoff one may prune to \(d\) outgoing arcs and then take a terminal strong component, preserving those degrees. For the **global score** one cannot discard the other rows that way. No argument here constructs a partition as in Theorem 1 for an arbitrary strong graph. Singletons only give a triangle-free quotient in the transitive sense when the original graph itself has no transitive triangles.

## 3. Why the two listed cases are insufficient as a reduction

Here is a third configuration, a modification of the Wave 16 singleton example. For specificity, let \(V_-=\{x:S_4(x)<0\}\). The effective LP starts with \(\sum_{x\in V_-}S_4(x)+|T[V_-]|\). Each center buys the credit
\[
 \sum_{x\in U}\max(0,S_4(x))+|T[U]\setminus V_-^2|
\]
per unit weight, where \(U=O(v)\) for a forward center or \(U=I(w)\) for a backward center. Use nonnegative weights, with total weight covering any one positive vertex or any one twin pair at most one. The objective is a lower bound on \(\Delta_4\) because it uses each positive summand at most once. The Wave 17 restricted support allows forward centers in \(V_-\) and backward centers in \(V_-\cup\{w:d^-(w)>d\}\).

For \(r\ge1\) put \(c=4r+1,\ m=4c+1,\ d=m+c,\ z=3r+1\). Take \(u_0,\ldots,u_r\), blocks \(A,B,Z,C\) of sizes \(4r+1,m,z,m\), and a ring \(W_0,\ldots,W_4\) of size \(m\) per block. Use cycle powers of degree \(r\) on \(A\) and \(c\) on \(B,C,W_i\), and no internal arcs on \(Z\). Add exactly the following arcs.
* \(u_j\) sends to all earlier \(u_i\), all \(B\), and all except the first \(j\) vertices of \(A\).
* \(A\) sends to all \(B,Z\). Each \(Z\)-vertex sends to all \(B\), the first \(r\) vertices of \(C\), and the first \(z\) of \(W_0\).
* \(B\) sends to all \(C\), and \(C\) to all \(W_0\). Consecutive ring links are complete except the link out of \(W_4\), which replaces the first vertex of \(W_0\) by \(u_r\) in every row.

The graph is strong and \(d\)-out-regular. A cycle crossing blocks uses at least five links and the internal powers are \(Q_4\). It is non-Eulerian since \(d^-(u_0)=r\). The reaches of \(u_j\) have size \(j+d+z+m=2d+j-r\) by the earlier roots and the nonempty \(A,B\) targets. The \(A\) rows have size \(2r+m+z+m+z=2d\), the \(B,C\) rows have size \(2c+2m=2d\). Each \(Z\) row reaches at least \(B,C,W_0,W_1\) in full, and ring rows have size at least \(2d\) by the two consecutive links and internal power (at \(W_4\) use the surviving \(W_0\) targets).

Thus \(V_-=\{u_0,\ldots,u_{r-1}\}\), the only outside return vertex is \(u_r\), and its score is zero. All pairs among roots and \(A,B\) are comparable by \(H\), including the omitted \(A\) targets via \(u_0\). Consequently every center in \(V_-\) in either direction has zero effective credit. The exact LP lower bound with both supports confined to \(V_-\) is \(-r(r+1)\), from summing \(2(j-r)\). There is no proper source-trapped cut.

This does **not** refute the restricted Wave 17 LP, which also admits excess-degree backward centers. A vertex among the first \(r\) of \(C\) has in-degree \(d+z\). Giving it weight one sees all \(Z\) rows and pays at least \(2z(4m-2d)>r(r+1)\). This illustrates a separate case that a universal argument needs to cover. Nor does a merely positive far count automatically pay the deficit in Wave 17's cut estimate, which requires a quantitative comparison.

## 4. The order bound at three and the exact cut hypotheses

We use the following prior theorem only for the order conclusion in this section. The vendored Seymour theorem says that in any finite nonempty oriented graph some vertex has at least as many strict second successors as successors. The local statement is `OAI.SeymourSecondNeighborhood.exists_goodVertex` in [Main.lean](../../../checkpoints/shen_extension/vendor/seymour/OAI/Combinatorics/SecondNeighborhood/Main.lean). Its application to a doubly regular \(Q_3\) graph already appears as [regular_ch3_closed_via_OAI](../../../LeanCH/DATG/OAIAndMinimalCE.lean#L232). Indeed the root, its \(d\) predecessors, \(d\) successors and at least \(d\) strict second successors are disjoint. This proves \(n\ge3d+1\) at every cut size.

For a cut-local version, take a minimum strong vertex separator \(S\) of size \(s<d\), with sides \(X,Y\ne\varnothing\) and no arc \(Y\to X\). Reverse the whole graph if necessary to have \(x=|X|\le |Y|=y\). For \(v\in X\) set \(A_v=I(v)\cap S,\ a_v=|A_v|\). The guaranteed internal lower bound is \(d_X^-(v)=d-a_v\ge d-s\). The out-degree is \(d-|O_S(v)|-|O_Y(v)|\).

**Lemma 2.** For each \(v\in X\),
\[
 n\ \ge\ 1+2d+|N_{2,X}^-(v)|+\min(y,a_v).
\]
Indeed \(B_v=\{y'\in Y:y'\to A_v\}\) has size at least \(\min(y,a_v)\). Otherwise removing \(B_v\cup(S\setminus A_v)\) isolates a surviving \(Y\)-vertex from \(X\) with fewer than \(s\) deletions. All \(B_v\) are strict second predecessors, separate from the internal ones and from \(O(v)\). If \(y\le a_v\), the bound already contradicts \(x+s<2d\). Thus \(y>a_v\) everywhere, without a numerical cutoff. Apply Seymour inside the reversal of \(X\) to get a \(v\) with \(|N_{2,X}^-(v)|\ge d-a_v\). This proves the order bound by a second route, allowing all back-arcs. \(\square\)

This uses an existing theorem and does not prove maximum fractional packing. Also, \(y\ge a_v\) does not imply that \(a_v\) vertices in \(Y\) are far from \(A_v\). Section 6 gives exact counterexamples to that substitution.

## 5. A back-arc repair by matching residual capacity

A \(k\)-path into \(v\) uses \(k\) distinct vertices besides \(v\), in path order. Its hyperedge is that set. A fractional packing has nonnegative path weights with total load at most one at each nonroot vertex. A fractional transversal has nonnegative vertex weights summing to at least one on each path. Any packing value is at most the minimum transversal cost \(\tau^*\) by summation. The in-neighbors always form a cover. In particular exhibiting \(d\) units at a root of in-degree \(d\) certifies equality.

**Theorem 3.** In the cut notation fix \(v\in X\), write \(A=A_v,\ a=|A|,\ B=B_v,\ F=Y\setminus B\). Take any rational packing of internal 3-paths of value \(t\). On \(R=(X\setminus\{v\})\cup(S\setminus A)\) put \(h_i=1-\text{internal load}(i)\). Let \(\nu_h\) be the maximum weight of a fractional matching from \(R\) to \(B\) along actual arcs, with capacities \(h_i\) on the left and one on the right. Then
\[
 \boxed{\quad \tau^*_D(v)\ge t+\min(a,|F|+\nu_h).\quad} \tag{7}
\]
For integral input the additional paths can be integral. In particular if \(t=d-a\) and \(\nu_h\ge a-|F|\), this closes the root even when \(e(X,S)>0\).

**Proof.** Give \(Y\) and \(A\) unit vertex capacities, retain all arcs inside \(Y\) and from \(Y\) into \(A\), and use \(A\) as terminal vertices. Allow starts at all \(F\) vertices. Add the vertices of \(R\) only as starts of capacity \(h_i\) and allow them only their arcs to \(B\). Use a super source and sink and connection arcs of capacity greater than the sum of vertex capacities. Split vertices into input and output nodes.

For any cut of capacity less than \(a\), let \(D_Y,D_A\) be the cut vertices in \(Y,A\). Every surviving \(Y\)-vertex can reach a surviving \(A\)-vertex via \(Y\). Otherwise in the original graph deleting \(D_Y,D_A,S\setminus A\), fewer than \(s\) vertices, would prevent reaching \(X\). Thus all of \(F\) must be cut, and the cut must cover every \(R\)-to-\(B\) edge. The latter costs at least \(\nu_h\) by summing matching weights, disjointly from \(F\). Max-flow min-cut now gives the required value. Every path uses at least two arcs before ending in \(A\), since \(F\) misses \(A\) and the \(R\) starts must first enter \(B\). Append the arc to \(v\) and keep the last three arcs. Truncation cannot increase loads. Integer capacities give integral flow, and rational capacities can first be scaled to integers. \(\square\)

A useful sufficient condition independent of exact loads is an ordinary matching of size \(d-|F|\) from \(O_X(v)\cup O_S(v)\) into \(B\), when \(t=d-a\). An out-neighbor can occur only as the first vertex of an internal 3-path, by \(Q_3\). Restricting the matching to residual capacity loses at most \(t\).

An internal sufficient condition is that \(H=D[X]\) have a minimum in-degree vertex \(v\) whose internal one- and two-step predecessor set induces an acyclic graph. Let \(m=d_H^-(v)\). For every subset of the closed two-step in-ball containing \(v\), a source in that subset has at least \(m\) predecessors outside the subset, since \(v\) has no arcs into the other ball vertices by \(Q_3\). A cut separating the outside of this ball from \(v\) therefore costs at least \(m\), by taking the set still able to reach \(v\) after deletion. Unit vertex flow gives \(m\) paths, each of length at least three, and truncation proves the internal maximum. This is a sufficient condition only.

### 5.1 Exact residual test if (7) is inconclusive

After fixing an internal packing, ask whether one can add \(a\) paths ending via \(A\), with arbitrary first and middle vertices. Extend \(h\) by one on \(Y\) and put \(W=V\setminus(\{v\}\cup A)\). For \(Z\subseteq V\) let \(P(Z)=\{i\in W:O(i)\cap Z\ne\varnothing\}\), and write \(b(Z)\) for sums of a vector on \(Z\). An exact test is feasibility of the following linear inequalities in the **middle-vertex loads** \(b\).
\[
 0\le b\le h,\qquad b(W)=a,\qquad
 b(P(U))\ge |U|\quad(U\subseteq A),\qquad
 (h-b)(P(Z))\ge b(Z)\quad(Z\subseteq W).
\]
Indeed all \(A\)-vertices must be saturated in the last position, so none is available earlier. Actual paths give the inequalities by summing first-to-middle and middle-to-last flows. Conversely, the first family of subset conditions routes the middle loads into the unit demands in \(A\), and the second routes first-position capacities \(h-b\) into the middle demands. In each instance split a bipartite network into a supply side, an uncapacitated arc layer and a demand side. For each set of demands left on the sink side of a cut, all their suppliers must also be there, which gives exactly the displayed conditions by max-flow min-cut. At each middle vertex of positive load, take products of incoming and outgoing flows divided by that load. This joins the flows without changing either marginal. The resulting directed walks are simple by \(Q_3\). Taking \(A=I(v)\), \(h\equiv1\) and no fixed paths gives a necessary and sufficient test for full packing at any root. Equality of the fractional packing and transversal optima follows by finite linear programming duality.

## 6. A minimum-cut family with no far starts

Take \(r=d-s\ge3,\ d>3r,\ s\ge9\). This includes unbounded degrees on both sides of \(s/d=3/4\), up to \(s=d-3\). Use \(X=X_0\sqcup\cdots\sqcup X_3\) with each \(X_i=\mathbb Z_d\), an independent \(S=\mathbb Z_s\), and \(Y=\mathbb Z_{4d}\) with label \((j,k)=4j+k,\ 0\le k<4\). Use internal forward cycle powers of degree \(r\) in \(X_0\), \(r-1\) in the other \(X_i\), and \(d-2\) in \(Y\). Add the following arcs, reducing indices in their own moduli.

* From \(X_0\) to \(X_1\) use shifts \(0,\ldots,s-1\). From \(X_1\) to \(X_2\) and \(X_2\) to \(X_3\) use \(0,\ldots,s\). From \(X_3\) to \(X_0\) use shift zero.
* For each \(j\), send all of \(S\) to \(X_0(j)\) except \(j\bmod s\), whose arc goes instead to \(X_1(j)\).
* Send \(X_3(j)\) to all of \(S\) except \(8j+i,\ 0\le i<8\), and to the eight \(Y\)-vertices \((j,k),(j+1,k)\).
* Send \(Y(j,k)\) to \(8j+2k,8j+2k+1\) in \(S\).

Every vertex has both degrees \(d\). The eight omitted labels per \(X_3\) row are replaced exactly by the \(Y\) arcs, and the transfer from \(X_0\) to \(X_1\) preserves each \(S\) row. The other counts follow from the shifts. There is no directed triangle inside a block or on the quotient. We have \(e(X,S)=d(s-8)>0\).

**Cut proof.** Removing \(S\) separates \(Y\) from \(X\). Remove at most \(s\) vertices in any other way and let \(h\ge1\) members of \(S\) survive. At most \(h\) deletions are outside \(S\). The surviving \(Y\) is strong since \(d-2>s\). Each label of \(S\) occurs at least eight times among the \(8d\) consecutive labels from \(Y\), and each \(Y\) vertex covers two. When \(h\ge2\), preventing all but one surviving label from receiving a surviving \(Y\) arc costs at least \(4(h-1)>h\) deletions. Two reached labels cover all \(X_0\). When \(h=1\), that label is reached and at most one \(X_0\) vertex is lost, so the surviving \(X_0\) is strong and reached. Every surviving \(X_1\) has \(s\) predecessors from \(X_0\) and one from \(S\). If all \(s\) in \(X_0\) were deleted, all \(S\) and \(Y\) are intact. Each later layer has \(s+1\) predecessors in the preceding layer. All remaining \(S\) are then reached by their in-degree.

Conversely each surviving \(S\) vertex originally had at least \(d-2>s\) disjoint routes after its start through \(X_0,X_1,X_2,X_3,Y\), using equal indices and \(Y(j,0)\). Every \(X_3\) vertex has \(s\) exits to \(S\cup Y\). Blocking all of them leaves \(X_3\) intact and strong with another exit, since collectively it reaches all \(Y\). The same argument applies to the \(s\) exits of \(X_0\) into \(X_1\), and the intervening layers have \(s+1\) exits. This proves uniqueness of the minimum separator. The two remaining sides are strong and have equal order, so \(X\) is a minimum side.

**Packing proof.** At \(v=X_0(j)\), \(A=S\setminus\{j\bmod s\}\) and \(F=\varnothing\) since every \(Y\)-vertex hits two different labels. Use the \(r\) internal paths with indices \(j-i-2r,j-i-r,j-i,j\) in \(X_0\) for \(1\le i\le r\), plus the equal-index path through \(X_1,X_2,X_3\) to \(v\). These paths are disjoint off the root and saturate its internal in-degree. There remain \(d-1\) unused \(X_3\) starts matched into \(Y\) by \(j'\mapsto(j',0)\). Formula (7) supplies the other \(s-1\) paths. Thus \(\nu=\tau^*=d\) at every \(X_0\) root.


## 7. The strength of the proposed internal maximum

**Theorem 4.** Let \(H\) be any strong \(Q_3\) graph on \(m\) vertices with \(e\) arcs and minimum in-degree at least \(r\ge3\). For every \(d\ge\max(e,3r+1)\) it occurs unchanged as \(D[X]\) in a doubly \(d\)-regular \(Q_3\) graph with a minimum separator of size \(s=d-r\), with \(X\) the smaller side and inclusion-minimal among in-fragments. This construction has \(e(X,S)=0\).

**Construction.** Use \(X=H\), an independent \(S\) of size \(s\), and \(Y_0,Y_1,Y_2\) each a cycle power of order \(d\), degree \(r\). Use shifts \(0,\ldots,s-1\) between successive \(Y_i\) and the complete link \(Y_2\to S\).

Into each \(v\in X\) send all \(S\) except a set of size \(d_H^-(v)-r\), disjoint over \(v\), possible since \(e-mr\le s\). From each \(v\) send arcs to all \(Y_0\) except a set of size \(d_H^+(v)\), disjoint over \(v\) since \(e\le d\). Fill \(S\to Y_0\) by omitting as many entries per row as the row sends to \(X\), and as many per column as it receives from \(X\). Both lists have terms \(m\) or \(m-1\) and total \(dm-e\). Assign the row omissions consecutively on a cyclic list of \(d\) columns, then permute columns to the prescribed counts. This works since \(m\le d\). The graph is doubly regular, and a crossing cycle needs at least four links.

**Minimality.** Every subset of \(X\) of size at least two receives from all \(S\), and if proper has an additional internal predecessor by strong connectivity. Singletons have \(d>s\) predecessors. After fewer than \(s\) deletions, every surviving \(Y_i\) vertex reaches every surviving \(S\) vertex through the later layers. All surviving \(S\) vertices can reach \(Y_0\). Otherwise the nonempty set of surviving vertices trapped away from \(Y_0\) in \(S\cup X\) would have out-boundary less than \(s\). With at least two \(X\) vertices it hits all \(Y_0\), with at most one \(X\) vertex and some \(S\) vertex it has at least \(d-1\) external targets, and a singleton \(X\) vertex has \(d\). Hence all surviving \(S\) communicate. Together they reach every remaining \(X\) by the in-boundary calculation, then every remaining \(Y_0\) via its \(s\) incoming arcs from \(S\cup X\), and both later layers. Removing \(S\) does disconnect, proving the assertions. \(\square\)

### 7.1 A unique minimum separator with a back-arc

The same obstruction persists if one requires \(e(X,S)>0\), a unique minimum separator, and \(X\) to be a smallest side. Suppose in addition that \(H\) remains strong after deletion of any one vertex, \(\delta^-(H)\ge r+1\) and \(\delta^+(H)\ge2\). Choose \(x\in H\) and \(z\in S\). Make four \(Y\) layers instead of three, using the same rules and the final complete link from \(Y_3\) to \(S\).

Reuse the omission \(z\) for exactly the columns \(\{x\}\cup I_H(x)\) in \(S\to X\). Make all other omissions disjoint and outside \(z\). They fit since \(e-mr\le s\). The row omission counts for \(S\to Y_0\) can now vary, but are still at most \(m\), with the same total. The cyclic fill still works because only the column counts need differ by at most one. Pick any arc \(x\to y_0\) into \(Y_0\) and any \(y_3\in Y_3\). Replace \(x\to y_0,\ y_3\to z\) by \(x\to z,\ y_3\to y_0\). This preserves both degrees. The omissions exclude digons and triangles through \(x\to z\), and the shortest return to \(Y_3\) from \(Y_0\) needs three steps. Thus the new graph is \(Q_3\) and \(e(X,S)=1\).

Every proper nonempty \(U\subset X\) has in-boundary greater than \(s\). For a singleton this is its in-degree. Otherwise at worst \(z\) is missing from the external boundary. In that case \(U\subseteq\{x\}\cup I_H(x)\), leaving at least two out-neighbors of \(x\) in its complement. There are at least two internal predecessors outside \(U\), since removing just one would otherwise separate a remaining outside vertex from \(U\). When no label is missing, one internal predecessor suffices. For \(U=X\) the boundary is \(S\).

Remove at most \(s\) vertices while leaving at least one label of \(S\). We verify strong connectivity in detail.

1. Every surviving vertex in \(Y_0,Y_1,Y_2\) can reach a surviving vertex of \(Y_3\setminus\{y_3\}\). Indeed, if at least \(s-1\) deletions are in \(Y_3\), then \(Y_2\) loses at most one vertex and stays strong, and a surviving nonexceptional \(Y_3\) vertex has a surviving \(Y_2\) predecessor. Otherwise each surviving \(Y_2\) has a nonexceptional exit. At an earlier link, if a row loses all \(s\) exits, all deletions were in the next layer, leaving its own layer intact and strong with a surviving exit. Such nonexceptional \(Y_3\) vertices reach every surviving label. The exceptional vertex, when present, can reach a label directly unless only \(z\) survives. In that case at most one deletion is outside \(S\), and \(Y_3\) is still strong.
2. Every surviving \(S\) or \(X\) vertex can reach \(Y_0\). A nonempty trapped subset of \(S\cup X\) with at least two \(X\) vertices has at least \(d-1\) targets in \(Y_0\), since the switch removes only one arc and the original omissions were disjoint. With at most one \(X\) vertex and some \(S\) vertex it has at least \(d-1\) outside targets by that row of \(S\). A singleton of \(X\) has \(d\). All three bounds exceed \(s\).
3. Now all surviving labels communicate. They reach the surviving \(X\) by the strict in-boundary property, since at least one label remains. Every \(Y_0\) vertex originally received at least \(s-1\) arcs from \(S\cup X\) after the switch. If even one surviving vertex loses them all, at most one deletion lies in \(Y_0\), which stays strong. It still has an entry since a surviving label sends at least \(d-m>1\) arcs there. At later links the only way to lose all \(s\) incoming arcs at a vertex is to leave its whole layer intact and strong, with another entry.

Thus \(S\) is the unique minimum separator. After deleting it the four \(Y\) layers together are strong via the added arc, as is \(X\). Only \(X\) sends across. Hence \(X\) is the smaller of the only two possible sides.

### 7.2 Consequence for unrestricted \(CH(3)\)

A universal proof of the requested internal maximum even restricted to these positive-back-arc cuts at \(s=d-3\) would settle unrestricted \(CH(3)\). Indeed, from any hypothetical \(Q_3\) counterexample of minimum out-degree \(b\ge1\) and order at most \(3b\), reverse a terminal strong component. The result has minimum in-degree at least \(b\). Replace each vertex by four independent copies, joining fibers completely along arcs. The resulting \(H\) has \(m\le12b,\ \delta^-(H)\ge4b\) and \(\delta^+(H)\ge4\). It is still strong after any one deletion, since every fiber remains nonempty and a directed cycle through its base vertex connects distinct copies. At **every** root the constant \(1/3\) on the other vertices covers all 3-paths at cost
\[
 (m-1)/3\le 4b-1/3<d_H^-(v).
\]
Take \(r=3\) and arbitrarily large \(d\) in §7.1. The implication concerns the proposed universal inequality on cut sides. A version assuming that the ambient graph itself violates the order bound would have a different premise.

## 8. Counterexamples to the single-side degree inequality

Write \(g(H)=\binom{x}{2}-e(H)\), and \(C_+(v)=\binom{\max(v,0)}2\) for integer \(v\). The proposed inequality is
\[
 g(H)\ge rx-C_+(d-3r) \tag{8}
\]
for \(Q_4\) graphs of minimum in-degree at least \(r\) and both maximum degrees at most \(d\). Reversal handles minimum out-degree.

**Theorem 5.** Let \(t\ge1,\ b\ge2,\ m=4t+b,\ r=m+t\). Form \(K\) from the power \(C_{4t+1}^{1,\ldots,t}\) followed by a transitive tournament of size \(b-1\), with all arcs from the power to the tournament. Substitute \(K\) at each vertex of a directed 5-cycle with complete links to the next block. Call the result \(H_0\), of order \(x_0=5m=4r+b\).

A short cycle cannot cross blocks, cannot use a tournament vertex within a block, and cannot wrap around the inner power in four steps. Thus \(H_0\) is \(Q_4\), with minimum in-degree \(r\), both maximum degrees at most \(2m-1\), and maximum in-degree exactly \(2m-1\). Five nonadjacent block pairs and the five inner powers account for all gaps. Hence
\[
 g(H_0)=5m^2+5t(4t+1),\qquad rx_0-g(H_0)=5t(b-1)>0. \tag{9}
\]
This disproves (8) for every allowed cap \(2m-1\le d\le3r+1\) in the family. At \(d=2m-1\) the cap equals the actual maximum. For \(t=1,b=2\) the graph has \(x=30,r=7,d=11,e=230\) against a proposed ceiling of \(225\).

For \(3r+b\le d\le4r-2\), append \(L=d-3r-b\) independent sinks each receiving from the same \(d\) old vertices. There are enough vertices since \(d<x_0\), the new order is \(x=d+r\), and the old out-degrees are at most \(2m-1+L\le d\). No new cycle occurs. When \(L>0\) the maximum degree is exactly \(d\). Every new vertex counts \(d\) new arcs, so the amount **above** the proposed ceiling is
\[
 5t(b-1)+\binom{L+1}{2}-\binom{d-3r}{2}
 =(b-1)(4r-d-b/2). \tag{10}
\]
Take \(b=2\). The excess is \(4r-d-1\ge1\) throughout the given range. In particular, for \(k\ge0\), set
\[
 t=11k+4,\quad r=55k+22,\quad d=200k+80,\quad L=35k+12.
\]
Then \((d-r)/d=29/40\) exactly, and (10) is \(20k+7\). At \(d=4r-2\) the violation is one and the ratio tends to \(3/4\).

**Scope.** There are even strong examples at the high cap without appending sinks. In (9) take \(t=11k+1,\ m=9t+1,\ b=5t+1,\ d=400k+40\) for \(k\ge0\). Then \(r=110k+11\), again \((d-r)/d=29/40\), and the excess is \(25t^2-\binom{70k+7}2=575k^2+95k+4>0\). Here \(d\) is an upper bound and need not be attained.

The original outer cycle examples used transitive fibers. In (9) the minimum in-degree also counts the inner cyclic contribution. The single-side statement in the dossier allowed these graphs. A real cut would require \(d x_0-e(H_0)\le d(d-r)\), since all predecessors from outside \(H_0\) must come from \(S\) when this is the whole side (or its source component). The left side minus the right side is concave in \(d\). Its values at \(2m-1,4r\) are respectively
\[
 (b^2+12bt+b+72t^2+12t-2)/2,\qquad (b^2+5b+30t)/2.
\]
Both are positive. The additional sinks do not change \(dx-e(H)\). Thus these examples refute the proposed general inequality and do not refute a cut-specific substitute or \(CH(4)\).

## 9. A valid substitute on ordered cores

**Lemma 6.** Suppose a \(Q_4\) graph of order \(z\) contains a spanning directed cycle power of steps \(1,\ldots,r\), \(r\ge1\). Then
\[
 z\ge4r+1,\qquad d^-(v)+d^+(v)\le z-1-2r\quad\text{for all }v. \tag{11}
\]
The order follows by expressing a wrap as at most four positive steps of size at most \(r\) if \(z\le4r\). Put \(p=z-1-4r\). An additional arc must have cyclic length \(r+j\) with \(1\le j\le p\), since otherwise there is a return in at most three base steps. At each middle vertex the incoming slot \(r+j\) excludes the outgoing slot \(r+p+1-j\). Together they would advance \(z-2r\), closing by two steps of length \(r\). These are \(p\) disjoint slot pairs, proving (11).

Consequently if a graph as in (8) has a source component of size \(z\) with such an ordering, (8) holds. Indeed (11) gives at most \(\binom z2-rz\) internal arcs there, and all remaining \(l=x-z\) vertices receive at most \(ld\) arcs in total. The excess before correction is at most
\[
 l(d+r-z)-\binom l2\le l(d-3r-1)-\binom l2\le C_+(d-3r).
\]
The last expression bounds the sum of all positive successive increments. The same proof applies whenever the source component satisfies the stated order and pure edge bounds.

**Theorem 7 (conditional cut exclusion).** In a doubly \(d\)-regular \(Q_4\) digraph let \(X,S,Y\) be any cut with \(Y\nrightarrow X\), \(s=|S|\le3d/4,\ r=d-s\). Suppose some source component \(K\) of \(X\) and some sink component \(J\) of \(Y\) each satisfy the total-degree bound in (11) in their own component. Then \(n\ge4d+1\). This includes the spanning powers of Lemma 6. No assumption that every cut admits these orderings is made.

**Proof.** Suppose \(n\le4d\). We have \(\delta^-_K,\delta^+_J\ge r\), so both sizes are at least \(4r+1\) by summing (11). This already handles \(s=0\). For either size \(Z\), the relevant arcs from or to \(S\) number at least \(Z(d+r+1/2-Z/2)\) and at most \(ds\). Set \(\sigma=s/d,\ \rho=r/d,\ g=3/4-\sigma\ge0\). The concave polynomial
\[
 P(Z)=(d+r+1/2)Z-Z^2/2-ds
\]
is positive at \(4r+1\), where it is \((4r+1-d)s\), and at \((3/2+g)d\), where it is \(d^2(9g/4+g^2/2)+(3/2+g)d/2\). Thus both sizes exceed \((3/2+g)d\). Write their normalized sizes as \(z=3/2+g+h,\ w=3/2+g+k\), with \(h,k>0,\ h+k\le1/4-g\).

Let \(A=e(S,K)/d^2,\ U=e(J,S)/d^2\). Then
\[
 A+U\ge z(1+\rho-z/2)+w(1+\rho-w/2)
 \ge 3/2+5g/2-(h+k)/4-(h^2+k^2)/2
 \ge45/32+5g/2. \tag{12}
\]
For \(v\in K\) let \(a_v=d^-_S(v)/d\), and for \(y\in J\) put \(u_y=d^+_S(y)/d\). Write \(\alpha,\beta\) for the respective maxima and \(L=\alpha+\beta\). Every \(v\in K\) sends at least one arc into \(J\). In fact if \(m=d^-_K(v)\), then \(d_S^+(v)\le m-r\) and \(d_K^+(v)\le|K|-1-2r-m\). Subtracting these and the remaining \(n-s-|K|-|J|\) vertices from \(d\) gives at least \(|J|-2s+1>0\). The reverse assertion holds as well.

Pick a maximizer \(v\) and \(v\to y\in J\). On \(\{y\}\cup O_J(y)\) all \(u\)-values are at most \(\sigma-\alpha\), or a common vertex of \(S\) closes a triangle or quadrangle. As \(J\) is a sink in \(Y\), this set has at least \(d(\rho+\alpha)\) members. Apply the reverse argument at a maximizer of \(\beta\). Therefore
\[
\begin{aligned}
 A+U&\le z\alpha+w\beta-(2\rho+L)(L-\sigma)_+\\
 &\le(3/2+g)L+3/16-(1/2+L)(L-3/4)\\
 &=85/64-(L-7/8)^2+gL\le85/64+3g/2 .
\end{aligned}
\]
This contradicts (12), whose constant is \(90/64\). \(\square\)

## 10. Verification and source trail

Run from this directory with `/home/brielms/.venvs/dag_ch/bin/python -u -B -W error verify_astra_u4.py`. The script replays exact coefficient identities, local and global counts, cut and path witnesses, and the degree violations. It reads no other files. For the \(d=16,s=12\) example of §6 the script also verifies uniqueness independently. It constructs \(s+1\) internally vertex-disjoint paths in each direction between each separator vertex and every other vertex lacking the respective direct arc. Any deletion of at most \(s\) vertices leaving a separator vertex therefore leaves the graph strong. The script does not invoke a proof assistant. The flow and expansion arguments are mathematical proofs, with selected constructions independently checked by finite arithmetic.

Both the specified interpreter and `python3 -u -B -W error verify_astra_u4.py` returned exit code 0 with no warnings or bytecode cache. The measured wall times were 3.471 s and 3.157 s, respectively. Selected exact replay results follow.

| Construction | Computed certificate |
|---|---|
| Split entries on 220 and 460 vertices | \(U_4=81949/13,\ 939922/41\) |
| Arbitrary attachment to an Eulerian suffix | \(U_4\) gain \(1610/17\), floor \(410/17\) |
| Strong root chains at \(r=1,3\) | Deficit-center optima \(-2,-12\), one excess center gives \(266,1678\) |
| Empty far sets at \(s/d=18/25,3/4,20/23\) | Integral packing values \(25,16,23\), each meeting the predecessor cover |
| Embedded sides | \(s/d=35/38\) with zero back-arcs, \(49/52\) with one back-arc |
| \((x,r,d)=(30,7,11),(50,11,40),(102,22,80),(108,22,86)\) | Excess over (8) of \(5,4,7,1\) arcs respectively |

The starting definitions and earlier hypotheses are in [Wave 17 S3, §§2–4](../wave17_s3_global_bidir_conv_ch4_closure/report.md), [Wave 16 S5, §§1–3](../wave16_s5_doubly_reg_cutatom_window_closure/report.md), [Cycle 5 Carbon B, §2](../cycle5_carbon_gate15_doublyreg_and_quadpe/report.md) and [the ledger, D78, D81, W71](../LEADS_LEDGER.md). The source construction in §3 adapts [Wave 16 S1, §3](../wave16_s1_ch4_gap1_gap2_closure/report.md). The earlier Eulerian ring calculation in [Cycle 6 Carbon A, §3](../cycle6_carbon_purelinear_ccq_and_bidir_closure/report.md) assumes balanced cyclic flow. Theorem 1 uses external in-degree counts and individual common-successor multiplicities, with no such balance requirement.

