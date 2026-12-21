# Turn 40 · Relay repayment, tight laws and the two first-order branches

**OPEN · Whole-plane CH.** There is no proof here of unrestricted CH or of nonexistence of either first-order branch. The all-cut theorem in §1, the rigidity alternatives in §2, the density and concentration tests in §3 and the deletion and cap results in §§4–5 are separate statements. A barrier outside legal incidence is identified explicitly.

A legal graph is finite, loopless and oriented, with directed girth greater than the integer \(q\ge3\). Adjacency \(A\) has tail rows. Use \(O_i,I_i,F_i\) for exits, predecessors and gaps (distinct nonneighbors), \(p(S)=\sum_{i\in S}p_i\), and \(p_S\) for zero extension of the restriction. Put
\[
 k=q-1,\quad h=q-2,\quad m=qh=k^2-1,\quad N=n-1,\quad C=J-I,
 \quad F=C-A-A^T,\quad B=I+qA,\quad K=B-J .
\]
Here \(J=\mathbf1\mathbf1^T\), \(F[v]=v^TFv\), and \(r_-,r_+\) are nonnegative parts. A weighted CH failure is \(Kx>0,\ x\ge0\). The threshold test is
\[
 V_A(x;b)=\|(b\mathbf1-qAx)_+\|^2+(q/h)F[x]\ge b^2,\qquad x,b\ge0 .
\]
Use T32, T34, T35 and T38 for the previous [32](dag_turn32_uhp_datg.md), [34](dag_turn34_uhp_datg.md), [35](dag_turn35_uhp_datg.md) and [38](dag_turn38_uhp_datg.md) Track C notes. A33, A37 and A39 denote [33](dag_turn33_trackA.md), [37](dag_turn37_trackA.md) and [39](dag_turn39_trackA.md) on Track A. As in T35 §1, the least failure orders obey \(n_V\le n_{\rm CH}\), allowing infinity. All computations below are reproduced by the [exact lab](dag_turn40_uhp_datg_lab.py).

## 1. PROVED · Every cut passes under a full-neighborhood sink condition

At three let \(p>0,\ P=\sum p_i,\ 0\le L\le I/3+A,\ Lp=\mathbf1/3\). Take the actual positive off-diagonal support for \(A\). Write
\[
 w_i=P-1/3-(L^Tp)_i-(Lp_X)_i,\quad b_i=3w_i,\quad
 C(X)=\sum_{i\in X}p_i w_i,\quad T_i=O_i\cap X,\quad E_i=O_i\setminus X .
\]

**Theorem 1.** If every nonempty \(O_i\) for \(i\in X\) has a sink in \(O_i\), then \(C(X)\ge0\). In particular every cut passes on every graph with acyclic out-neighborhoods. A sink of the full neighborhood may lie outside the cut. No assumption on \(P\), proper CH, local sinks of the cut or cut minimality is required.

**Proof.** Write \(D=I/3+A-L,\ \delta=Dp,\ \delta^X=Dp_X,\ \epsilon=D^Tp\). Then
\[
 w_i=p(F_i)-p(T_i)+\delta_i+\delta_i^X+\epsilon_i .
\]
With arc capacities \(p_iL_{ij}p_j\), the cut is \(p(X)(P-1)+2\,{\rm out}-{\rm in}\). Since \({\rm in}\le(P-p(X))/3\), a negative cut has \(p(X)<1\). Thus every row in it has an off-diagonal exit, as an empty row would require \(p_i\ge1\).

Mark \(i\in X\) when \(b_i<p_i/2\). If \(j\) is a sink of \(O_i\), then \(O_j\subseteq F_i\) by orientation and triangle exclusion. Subtraction using \(p(O_j)=(1-p_j)/3+\delta_j\) gives
\[
 b_i=p_i-p_j+3Q_i,\qquad
 Q_i=p(E_i)+p(F_i\setminus O_j)+\delta_j+\delta_i^X+\epsilon_i.       \tag{1}
\]
An exterior sink would give \(b_i\ge p_i+2p_j\). Assign each marked row with a full sink to any one of its full sinks, necessarily in \(X\). Temporarily allow unassigned marked rows.

For one head \(j\) let \(S\) be its assigned children, \(v=p(S)\), \(m_i=p(O_i\cap S)\) and \(f_i=p(F_i\cap S)\). We have \(Q_i\ge f_i\). For \(i\to a\) inside \(S\) put \(u=p(O_a\cap O_i\cap S)\). Then
\[
 p_i+3m_i-p_a-3u\le3p(F_i\setminus O_j)+3\delta_i-3\delta_a\le3Q_i .
\]
Indeed \(O_a\setminus O_i\subseteq F_i\setminus O_j\) since \(j\) is a full sink also for \(a\). The opposite difference has mass at least \(m_i-u\), and \(\delta_i\le\delta_i^X+p(E_i)\). If \(m_i>0\), average over \(a\in O_i\cap S\) with probabilities \(p_a/m_i\). Counting each pair at most once gives some \(p_a+3u\le3m_i/2\). Thus \(3Q_i\ge p_i+3m_i/2\). Mix with \(3Q_i\ge3f_i\) in proportions \(2/3,1/3\). In particular
\[
 d_i=m_i+f_i/2-3Q_i\le0 ,
\]
strictly if \(m_i>0\), and also strictly for \(m_i=0<f_i\) directly from \(Q_i\ge f_i\). Counting sibling pairs gives exactly
\[
 \sum_{i\in S}p_i(p_i/2-b_i)=p_j^2/2-(v-p_j)^2/2+\sum_{i\in S}p_i d_i .
\]
With \(J_0\) the distinct assigned heads, \(U\) the unmarked rows and \(B_0\) the unassigned marked rows, this proves
\[
\begin{aligned}
 3C(X)={}&\tfrac12\sum_{X\setminus J_0}p_i^2+
 \sum_{j\in J_0}\left[(p(S_j)-p_j)^2/2-\sum_{S_j}p_i d_i\right]\\
 &+\sum_U p_i(b_i-p_i/2)-\sum_{B_0}p_i(p_i/2-b_i).                \tag{2}
\end{aligned}
\]
Only the final subtracted sum can produce negativity. Under the theorem's hypothesis \(B_0=\varnothing\), proving the claim. The calculation applies whenever all rows in \(X\) have exits.

**PROVED · Equality and rigidity.** If \(X\ne\varnothing\), every row there has an exit, \(B_0=\varnothing\) and \(C(X)=0\), then every label is an assigned head. The assignment is a permutation, all its arcs have equal endpoint masses, and (1) has \(Q_i=0\). In particular \(X\) has no outgoing cut edge. For a positive tight probability \(Bp=\mathbf1\), take \(L=B/3,\ X=V\). Then \(C(V)=0,\ b_i=-(B^Tp-\mathbf1)_i\). Consequently, if every nonempty full out-neighborhood has a sink in a nonsingleton tight graph, the law is balanced. Indeed all \(b_i=0\). The same holds if every sinkless row satisfies \(B^Tp-\mathbf1\le-p_i/2\) there. The permutation has \(O_j=F_i\) on each selected arc by (1). The following cycle argument needs only this last identity.

On a selected cycle with row shift \(S\), the principal matrices obey \(F=SA,\ A^T=SAS,\ A+SA+SAS=J-I\). In an orthonormal eigenbasis for \(S\), any off-diagonal entry of \(A\) would require \(1+u+uv=0\) for distinct unit eigenvalues \(u,v\), impossible since the summands must be the cube roots of unity and then \(u=v\). Thus \(A\) commutes with \(S\). The column recurrence gives length \(3d+1\) and the interval with steps \(1,\ldots,d\) as in T32 §2. For the whole permutation matrix the same argument works between **different** eigenvalues, since \(J-I\) commutes with it. Hence the whole adjacency commutes with the permutation. The equation \(A+SA+S^2A=J-I\) now holds on all columns. A cycle length would be divisible by three for an outside column, impossible. The graph is the spanning interval. This argument also verifies \(I_i=F_j\) a posteriori. On an acyclic-out-neighborhood graph, applying the theorem to the full cut after scaling any positive strict CH law to a cover of mass below one and scaling each row of \(B/3\) down to equality proves weighted CH. Induced restrictions inherit acyclicity.

### 1.1. PROVED · Sinkless rows and the actual cut variation

For every \(i\in B_0\), every terminal strongly connected component \(H\) of \(O_i\) contains a directed cycle and satisfies
\[
 p(H\cap X)>\tfrac5{12}p_i+\tfrac32p(E_i)
 \quad\text{or, with proper weighted CH,}\quad
 p(H\cap X)>p_i/2+2p(E_i).                                      \tag{3}
\]
Indeed for each \(a\in H\), \(p(F_i)\ge1/3-p_a/3-p(O_a\cap H)\). Use T38 §2.1's averaging lemma \(\min_{a\in H}(p_a+3p(O_a\cap H))\le6p(H)/5\), improved to \(p(H)\) by proper CH. Then \(b_i\ge p_i+3p(E_i)-6p(H)/5\), or the improved version, giving (3). When \(T_i\) is acyclic each such component must meet both sides. A single sink elsewhere in \(T_i\) does not imply this. For a negative local-sink cut the internal and crossing cycles of T38 §2 are still necessary for every local selector. Equation (2) adds a separate obstruction with explicit costs. The rows in (3) need not be the marked children for T38's transferred prices.

At a global minimum for fixed \(L\), set \(a=w-L^Tp_X\). For **every** exterior set \(Y\) and interior set \(Z\),
\[
 \sum_Y p_i a_i\ge p_Y^TLp_Y,\qquad
 -\sum_Z p_i a_i\ge p_Z^TLp_Z .                                 \tag{4}
\]
These are the two differences obtained by expanding the cut. In particular both crossing rates enter with minus signs for addition of a singleton, along with its diagonal cost. If minimizing only over local-sink cuts, each variation requires that the resulting cut stay in that family. Theorem 1 sidesteps this restriction. **OPEN** whether the remaining sinkless configurations can give negative local-sink cuts.

### 1.2. PROVED for fixed boxes · BARRIER for inference from samples

Use labels \(i,k,j,r,a,b,y,l,z,h\) in this order. Take \(i\to k\), both children \(i,k\) sending to \(j,r,a,b\), and
\[
 j\to r\to a\to b\to j,\qquad j,r\to y\to l,\quad l\to i,k,\qquad r\to z\to h\to k .
\]
There are no other arcs. An acyclic-neighborhood variant removes the four arcs from the children to \(a,b\). In \(X=V\setminus\{r\}\), choose both children to \(j\), then \(j\) to \(y\), \(y\) to \(l\), \(l\) to \(k\), and follow the displayed chains at the remaining labels. All \(T_j\)-mass returns to both children. The shared exterior exit \(r\) hits \(y,a,z\), with \(a\in Z_j,\ z\in Z_k\) in the usable-row notation of T38 §2. Thus all three kinds of loss in that argument occur in the support. The lab checks incidence and legality. The mixed construction also satisfies hereditary weighted CH. If one square label \(j,r,a,b\) is missing, outgoing neighborhoods are acyclic. If all four occur, strict failure with \(y\) present requires \(l\) present and the four scores on \(a,b,y,l\) sum to at most \(4P\). With \(z\) present use \(a,b,z,h\). Without either, sum the square scores. We use just forward CH here.

For \(p=v/d,\ d=\min_i(Bv)_i\) take integer \(M_{ij}=3L_{ij}v_j\) at a box optimum with lower bounds \(D_{ij}=0\) or \(A_{ij}\) and upper bounds \(B_{ij}v_j\). A row has sum \(d\). For indicator \(x\) let
\[
 g_i=(Dx)_i+\min\{d-(D\mathbf1)_i,((B\operatorname{diag}v-D)x)_i\}.
\]
Filling the cut first maximizes both negative terms, so the minimum over real boxes multiplied by \(3d^2\) is
\((3\sum v_i-d)v^Tx-\sum_i(1+x_i)v_i g_i\). The positive floor retains the prescribed off-diagonal support. With zero floor the numerator is nonincreasing in \(d\). The lab also fixes the optimizing positive-floor rates for the specified cut and minimizes over all cuts again, checking (4) by direct differences.

**BARRIER · Finite search.** The two displayed families and legal random augmentations preserving the crossings each used 100 sampled mass vectors. The 614,400 box evaluations include the empty and full cuts. All 300 fixed-rate target cuts were strictly above the global minimum, which occurred only at the empty cut for those rates. No negative cut or realized \(P<1\) was found. The search enforced no CH filter on the augmentations. A subunit law would already violate weighted CH. These are tests of the coupled geometry, with no assumption that the children attain a negative transferred price.

The original mixed cut has a limitation. The four rows \(a,b,y,l\) already give \(p(X)\ge1\) by their score sum. To reach the necessary range \(p(X)<1\), the lab also duplicates each vertex into two independent copies with all original joins and keeps only the original cut labels in \(X\). The original selector still works there. Any positive strict weighted failure on a duplication would project to one on the occupied quotient by adding clone weights, so the unaugmented controls retain hereditary CH. Both original and augmented graphs are used. All 128 additional positive-floor trials have \(p(X)<1\), with 64 guaranteed mixed cases. Both floors are checked. For each optimizing rate law an integer maximum-flow calculation minimizes over all cuts. Namely add source capacities \((-b_i)_+\) and sink capacities \((b_i)_+\) to the directed rates \(v_i M_{ij}\), where here \(b_i=(3\sum v-2d)v_i-(v^TM)_i\). The cut cost minus the total source capacity is \(3d^2 C\) by expansion. Matching integral flow and cut values certify the minimum, zero in each trial. There was no unassigned marked row in these 128 trials. A separate balanced square with one cell replaced by a square has one at the full cut, with equality in the total. That control is not local-sink at the full cut. 

## 2. PROVED / OPEN · Rigidity beyond balanced four-clique exclusion

A tight right law is a positive probability \(p\) with \(Bp=\mathbf1\). Balance adds \(B^Tp=\mathbf1\). A prime graph has no proper nonsingleton set with uniform external incidence in both directions. Saturation means that each missing ordered arc would create a forbidden cycle. Write \(U_{ij}=O_i\cap O_j,\ V_{ij}=I_i\cap I_j\), and \(M=\max p_i\).

### 2.1. PROVED · Negative defects localized at maxima, in each orientation

Suppose \(q=3\) and the graph is prime, saturated and underlying \(K_4\)-free. Set
\[
 g=B^Tp-\mathbf1,\quad
 D_{ij}=p_j-p_i+3[p(U_{ij})-p(F_j\setminus I_i)]
       =2(p_j-p_i)+3[p(U_{ij})-p(V_{ij})]+g_i+g_j.
\]
For a nonsingleton noninterval graph there is a maximum \(c\), \(T=I_c\), with one of the following strict tests. They apply **separately** to a positive reverse probability law \(\lambda\) if given, using \(B\lambda-\mathbf1\). The reverse maximum need not occur at the forward maximum.

* A source \(b\) of \(T\) has
\[
 -(g_b+g_c)=M-p_b+3p(U_{bc})+r_b>0,\qquad r_b=M-p_b-D_{bc}\ge0 .
\]
* Some directed cycle \(C_0\) in a source strongly connected component of \(T\) satisfies
\[
 -g_c-\frac2{|C_0|}\sum_{a\in C_0}g_a
 =\frac1{|C_0|}\sum_{a\to b\ {\rm on}\ C_0}(r_b+3p(\Delta_{ab}))>0,
 \quad \Delta_{ab}=((I_b\setminus T)\sqcup(F_b\setminus O_c))\setminus I_a .
                                                                    \tag{5}
\]

Indeed \(I_i\setminus V_{ij}\subseteq F_j\) gives the second expression for \(D\). The independent sets \(U_{bc},V_{bc}\) give the containments of T38 (1). For \(z\in U_{bc}\), \(O_z\subseteq (O_c\setminus U_{bc})\sqcup(F_c\setminus I_b)\), so \(r_b\ge M-p_z\). For empty \(U_{bc}\) it is \(3p(F_c\setminus I_b)\). For \(a\to b\) within \(T\), \(I_a\subseteq (I_b\setminus T)\sqcup(F_b\setminus O_c)\). Taking masses gives
\(p_a-p_b=g_a+g_b+g_c+r_b+3p(\Delta_{ab})\).
These prove both formulas including weak signs.

If every cycle cost in a nonsingleton source component \(H\) is zero, every internal arc has equality since it lies on a cycle. A gap in \(T\) of \(b\in H\) hits an internal predecessor of \(b\) by equality, so lies in \(H\). Thus \(H\to T\setminus H\) completely. An internal edge together with any such outsider and \(c\) would give \(K_4\), whence \(H=T\). The sets \(I_b\setminus T\) coincide along the component by inclusion. The uniform external incidence argument in §2.2 below makes \(H\) a module, impossible. If \(T\) is empty, saturation forces \(c\) to hit everyone, contradicting \(3p(O_c)=1-p_c\).

If all singleton tests are zero, follow such source predecessors through maxima. Each step has equal masses, empty common sets and \(g_b+g_c=0\). Also \(O_c\subseteq F_b\) gives \(g_b\le0\). On the resulting cycle all defects vanish, so \(O_c=F_b,\ I_b=F_c\). For every column \(x\) the three consecutive cycle gap entries sum to \(1-[i=x]\) at center \(i\), since the other two are its outgoing and incoming entries there. Summing forces a spanning cycle, and the recurrence of §1 gives the interval. In addition Theorem 1 at equality forces a sinkless outgoing neighborhood with \(g_i>-p_i/2\) in any unbalanced example, and the analogous incoming obstruction for the other law. **OPEN** whether these simultaneous obstructions are realizable.

### 2.2. PROVED · A local classification at clique number four

At three assume balance, primeness, saturation and no underlying \(K_5\). Suppose at **every maximum** \(c\), for each \(b\to c\), the nonempty \(U_{bc}\) have sinks and \(V_{bc}\) are acyclic. Then the graph is a singleton or
\(C_{3d+1}^{1,\ldots,d}\) with \(1\le d\le3\). The local hypothesis in one orientation is enough. In particular, allowing a four-clique does not by itself break the maximum argument.

**Proof.** Put \(T=I_c,\ R=O_c\). Taking a sink of \(U_{bc}\) in the first containment of §2.1 still gives \(D_{bc}\le M-p_b\). In \(T\) retain the arcs \(a\to b\) from all sources of \(V_{bc}\). For such an \(a\), the second containment of §2.1 still holds since no predecessor of \(a\) belongs to \(V_{bc}\). Thus \(p_a\ge p_b\). A singleton source component of the retained graph has \(V_{bc}=\varnothing\), hence \(p_b=M,\ U_{bc}=\varnothing\) by the first test with zero defect.

In a nonsingleton source component \(H\) masses are constant and every retained internal arc has
\[
 I_a=(I_b\setminus T)\sqcup(F_b\setminus R).                     \tag{6}
\]
Consequently the external predecessor sets \(I_b\setminus T\) coincide by inclusion around paths. Call this set \(Z\subseteq F_c\). All \(H\) hit \(F_c\setminus Z\), since a gap there would hit an internal predecessor by (6). The exits of members of \(H\) in \(R\) coincide as well. If \(b\to r\in R\) and \(a\in H\) misses \(r\), the reverse arc is forbidden through \(c\), so saturation gives \(r\to x\to a\). Here \(x\in T\cup Z\), impossible through \(c\) or through \(b\) respectively. This proves uniform incidence outside \(T\).

Choose a simple retained cycle \(C_0=(a_i)\) in \(H\). For every \(y\in T\),
\([y\to a_i]=F_{a_{i+1},y}\). In reverse cycle order and orientation this is the selector equation of §1. Hence the cycle induces \(C_{3d+1}^{1,\ldots,d}\) with \(d=1,2\) because \(T\) is \(K_4\)-free. For clarity, an outsider \(y\in T\) hits some cycle sites, each hit paired with a gap one selector step later, with all remaining sites sending to \(y\). In interval order the selector step is \(d\). If there is a received arc, the \(d\) sites immediately preceding its tail cannot be hits by triangle exclusion. Thus hits form disjoint step-\(d\) pairs with gaps and cannot both occupy sites at distance \(d\). In the remaining \(2d\) sites there are at most \(d\) hits by pairing at that distance. The hit set plus \([0,d]\) lies among hits and gaps. For a nonempty hit set enlargement adds at least \(d\) sites, by consecutive one-step enlargement until full. Thus there are exactly \(d\) hits and enlargement is minimal, forcing a consecutive interval by the first step. Without hits all sites send to \(y\), and without received arcs the tokens alternate.

For \(d=2\) alternation is impossible by parity. Receiving from three consecutive vertices gives a four-clique in \(T\), as does receiving from all. Thus \(T=C_0\), a forbidden module. For \(d=1\) use indices modulo four. A mixed label of type \(i\) hits \(a_i\), misses \(a_{i+1}\) and receives from \(a_{i-1},a_{i-2}\). An alternating label hits two opposite sites. In a nonempty alternating class hitting \(a_i,a_{i+2}\), take a source \(y\) by acyclicity in \(V_{a_i c}\). It is a source of the entire latter set. Indeed \(a_{i-1}\) is its gap and no mixed label \(x\) of type \(i\) can hit \(y\) by \(y\to a_{i+2}\to x\). These exhaust possible additional predecessors there. Thus \(y\to a_i\) was retained and \(y\in H\). Equation (6) would require \(a_{i+2}\to y\), impossible.

The masses \(p(I_{a_i}\cap T)=p(I_{a_i})-p(Z)\) agree. Hence the four mixed types have equal mass. Two mixed labels of equal or consecutive types are adjacent to both ends of a common cycle edge, ruling out adjacency within \(K_4\)-free \(T\). Opposite types cannot be adjacent by triangles through the hit sites. Likewise a mixed label cannot be adjacent to one receiving from all sites. If mixed labels exist, take \(y,z\) of types \(i,i+1\). The only exit of \(z\) in \(T\) is \(a_{i+1}\), a gap of \(y\). Saturation needs \(z\to x\to y\). Neither \(R\) nor \(c\) can hit \(y\). No \(x\in Z\) can receive from \(z\) since it hits the cycle predecessors of \(z\). No \(x\in F_c\setminus Z\) can hit \(y\) since \(y\to a_i\to x\). This contradiction leaves only outsiders receiving from the whole cycle, again making the cycle a module.

It follows that every maximum has a maximum predecessor with both common sets empty. Following these gives a spanning interval by §1, since the two containments across an equal-mass clean arc are equalities by balance. The clique bound gives \(d\le3\). **OPEN** beyond the hypothesis. The proof actually needs only a source in each nonempty \(V_{bc}\) and each nonempty alternating class in the square argument. Thus some maximum must exhibit a sinkless common exit set, a sourceless common predecessor set or a sourceless alternating class for an exceptional noninterval. All these sets are underlying triangle-free by adjoining the ends of the relevant arc. The reversed test holds independently.


### 2.3. PROVED · At four a two-sided local condition forces uniformity

At \(q=4\) assume a nonsingleton balanced law and suppose only that at every maximum \(i\), \(O_i\) has a sink \(s(i)\) and \(I_i\) has a source \(p_0(i)\). Then **every label is a maximum**, each choice is unique and both maps are permutations. The distance-one-or-two relation \(R\) is a regular tournament, and
\[
 R=(I+S)A=A(I+P),\qquad SA=AP,\qquad R+R^T=J-I,               \tag{7}
\]
where \(S\) selects row \(s(i)\) and \(P\) selects column \(p_0(i)\). Both permutations have only odd cycles. This result requires no clique hypothesis.

Indeed \(O_i,O_{s(i)},I_i,I_{p_0(i)}\) are pairwise disjoint and omit \(i\), by the choices and girth. Each mass is at least \((1-M)/4\), so they partition the complement and both selected vertices are maxima. The first two sets give exactly the outgoing radius-two ball excluding the center, since no reachable point can belong to the incoming ball. Thus (7) holds on the maximum set, with the two ball descriptions valid there even on outside columns or rows respectively. Two maxima choosing the same outgoing sink cannot reach one another within two steps. A direct arc between them would imply containment of their exit sets, since the second set is disjoint from the common sink's exit set. Equal masses would force identical exits, impossible on that arc. A shortest two-step path would put its target in the exits of its own selected sink. This contradicts the partition. Thus the choices are injective and hence permute the maxima. Any replacement of just one choice must still permute, proving uniqueness. Transpose for incoming choices.

For any fixed vertex \(y\), summing the partitions over the maximum set \(D_0\) gives
\[
 |D_0|-[y\in D_0]=2\sum_{i\in D_0}(A_{iy}+A_{yi}).
\]
Parity rules out outsiders. Now \(n=4d+1\) by uniformity and \(R\) has both degrees \(2d\). It is nonsingular since a real kernel vector would be centered by the column sums and then zero by \(R+R^T=J-I\). Equation (7) therefore forbids eigenvalue \(-1\) in either permutation.

For a normal adjacency matrix \(AA^T=A^TA\), every chosen arc automatically has both common sets empty by equality of the corresponding entries. Thus in that case even one cycle of outgoing sink choices suffices by §2.4, without assumptions at other vertices. In the underlying \(K_4\)-free case, if for one whole orbit of \(s\) we have \(p_0(s(i))=i\), the next theorem finishes the classification. **OPEN** whether this compatibility, or even the two local choices, must always hold. Disjointness on one side alone has not been substituted for the two-sided condition.

### 2.4. PROVED · A single cycle criterion for all cutoffs

In a balanced graph let \(x_i\) be a directed simple cycle of length \(l\). Suppose every \(\lceil q/2\rceil\) consecutive outgoing neighborhoods on it are pairwise disjoint and likewise for incoming neighborhoods. Then the graph is a spanning \(C_{qd+1}^{1,\ldots,d}\). For \(K_4\)-free graphs this leaves only \(d=1,2\). At four only pairwise disjointness at consecutive sites is required.

For either balanced split \(a+b=q,\ |a-b|\le1\), take the \(a\) out-sets starting at \(i\) in forward order and \(b\) in-sets starting at \(i\) in backward order. They are disjoint by hypothesis and girth and omit \(x_i\). Their masses summed over \(i\) give exactly \(\sum_i(1-p_{x_i})\), hence each partition is full. The forward and backward unions are precisely the punctured balls of radii \(a,b\) by girth. In a fixed column \(y\), counting over \(i\) yields \(a u_y+b v_y=l-[y\text{ on cycle}]\) with \(u_y,v_y\) the two incidence counts. For odd \(q\) subtraction forces \(u_y=v_y\), hence divisibility by \(q\). For even \(q=2s\) we have divisibility by \(s\ge2\). In either case there are no outsiders.

Let \(S\) advance a row by one in cycle order and \(P_j(S)=\sum_{h=0}^{j-1}S^h\). For odd cutoff \(q=2s+1\), subtract the partitions to get \(S^sA=S^{-s}A^T\), hence \(P_q(S)A=J-I\). Writing \(l=qd+1\), column zero has ones at \(q,2q,\ldots,qd\) by the consecutive-sum recurrence. Relabel by \(i\mapsto di\bmod l\) to obtain the asserted steps.

For even \(q=2s\) transpose the backward ball to get \(P_s(S)A=AP_s(S)\). Write \(l=sL+1,\ b_j=l^{-1}\sum_i A_{i,i+j},\ c_j=b_j+b_{-(s-1)-j}\) with cyclic indices. Offset averaging in the partition gives
\[
 \sum_{h=0}^{s-1}c_{j-h}=1-[j=0] .
\]
The unique solution is one on \(1,1+s,\ldots,1+s(L-1)\) and zero elsewhere, by substitution and subtraction using \(\gcd(l,s)=1\). Thus all arcs have the indicated offsets. For \(0\le h<s\), both \(S^hA\) and \(AS^h\) have possible offsets \(1+h+sj,\ 0\le j<L\), with no wrap. The lists are disjoint as \(h\) varies, so commutation of the sums gives \(SA=AS\). Write the steps \(1+sD\) with \(D\subseteq\{0,\ldots,L-1\}\). Then \(2|D|=L\) by partition counting. A two-step sum \(2+s(u+v)\) belongs to forward reachability. Before wrapping this requires \(h=1\), after wrapping \(h=0\), giving \(u+v\bmod L\in D\) in both cases. A nonempty finite subset closed under addition in a group is a subgroup, so \(D\) is the even subgroup. With \(d=L/2\) the same relabeling gives the interval.

**PROVED · Conditional deletion consequence.** For a balanced zero-diagonal deletion in Branch 1 the separated sets from T32 §4 have masses above \(1/q\) and no path of length at most \(q-2\) from the first to the second, including holds. On the interval the law is uniform by \(B\equiv I\bmod q\). Each set needs at least \(d+1\) sites and the first grows by at least \((q-2)d\) under the forward ball unless it fills the graph. At most \(d\) sites remain. Thus all the classified intervals are excluded. **OPEN** for unrestricted \(K_4\)-free deletions at \(q\ge4\). The larger intervals with \(d\ge3\) already have a four-clique on consecutive sites.


## 3. PROVED / OPEN · Branch 2

Assume \(n=n_V<n_{\rm CH}\). At threshold one take a minimizer with the largest possible number of contacts \(E=\{s=0\}\). As in T35 §3 and T38 §3 let
\[
 t=qx>0,\quad y=(\mathbf1-At)_+,\quad s=(At-\mathbf1)_+,\quad
 Y=\sum y_i=1-\delta<1,\quad W=\sum t_i,\quad b=W-1,\quad U_s=\sum s_i.
\]
Write \(D,d_0\) for maximum and minimum outdegree, \(v_i=|I_i|\). The previous first-failure bounds give \(t_i<1,\ b>1/2,\ W=O_q(1),\ \delta=O_q(1/n)\). The equations used below are
\[
 Ft=mA^Ty,\qquad t_i+(A^T(t+my))_i=b+y_i-s_i,\qquad
 1+mY-b^2+2t^Ts=\sum_i(k^2y_i^2-(t_i-y_i)^2).                 \tag{8}
\]
The first follows by stationarity, the last by expanding \(F[t]=m(Y-\|y\|^2)\). On every arc \(i\to j\), \(t_i+my_i\le b+y_j\), so \(t_i+my_i\le b+Y/d_0\). For outdegree \(d\),
\[
 (N-d)b=(1+mY)d+\delta+U_s,\qquad N\ge qd.                     \tag{9}
\]

### 3.1. PROVED · Price outside the leading coordinates and a sharper density bound at three

At \(q=3\), put \(B_*= (14+4\sqrt{55})/27\). Then
\[
 \boxed{\quad b>Y(B_*-1/d_0).\quad}                             \tag{10}
\]
Consequently a sequence of outregular failures with \(d\to\infty,\ U_s=o(d)\) would have
\[
 \limsup N/d\le 1+4/B_*<3.474 .
\]
For arbitrary slack one has \(U_s>(N-d)Y(B_*-1/d)-(1+3Y)d-\delta\). Thus the inequality also imposes a positive linear rate beyond the new endpoint.

**Proof.** Use \(p_i=y_i/Y\) temporarily, with \(a=\max p_i,\ a'\) the second largest and \(u=1-a-a'\). Let \(B_0=b/Y+1/d_0\). Suppose \(B_0\le B_*<13/8\). We claim
\[
                           u\ge (1-a)/3 .                        \tag{11}
\]
For \(a\le1/3\) this follows from \(a'\le a\). Otherwise assume the contrary, so \(u<2/9\). The two leading labels have disjoint exit sets. At any common exit \(r\), (8) gives \(3(1-u)\le b/Y+p_r\le B_0+u\), impossible. If the leaders are adjacent, denote the arc by \(i\to j\). Then \(O_j\subseteq F_i\) and \(3Yu\ge3y(I_i)=t(F_i)\ge1-y_j\ge Y(1-a)\), again impossible.

For a gap, let \(i\) be the largest label by price. Weighted CH inside \(O_i\) gives \(j\in O_i\) with \(t(O_j\cap O_i)\le(1-y_i-t_j)/3\). All its other exits are gaps of \(i\), so
\[
 3Yu\ge3y(I_i)+y_j\ge (2+y_i+t_j)/3 .
\]
Here neither leading price is charged on the left. Since \((2+a)/3\ge1-a\) for \(a\ge1/4\), this contradicts the assumption and proves (11).

The next step uses all three leaders. In fact at **every** cutoff, normalize \(p_i=y_i/Y\), and let \(H\) contain the first \(q\) positive coordinates in descending order, or the whole positive support if smaller. Pick a source \(i\) in \(H\), possible by girth. Weighted CH inside \(O_i\) gives \(j\) with \(qt(O_j\cap O_i)\le1-y_i-t_j\). Therefore
\[
 mYp(V\setminus H)\ge m y(I_i)=t(F_i)
 \ge (k+y_i+t_j)/q-y_j .
\]
In particular \(p(V\setminus H)\ge(k/q-a)/m\) where \(a=\max p_i\). At three the normalized mass outside the first three is at least \(r=(2/3-a)/3>0\) since \(3a\le B_0\).

The arc cap in (8) forces \(|t_i-y_i|/Y\ge(4p_i-B_0)_+\). With \(B=B_*\), divide (8) by \(Y^2\) to get \(4-B^2<4\sum p_i^2-(4a-B)_+^2\). If \(a\le1/3\), use \(4\sum p_i^2\le4/3<4-B^2\), impossible. Otherwise the sorted tail is majorized by
\[
 \bigl(2(1-a)/3,\ 1/9,\ r,\ 0,\ldots\bigr).
\]
Indeed its first partial sum is bounded by (11), the second by the new three-leader test, and the three entries total \(1-a\) and are decreasing. Hence the sum of tail squares is at most the sum of these squares, by summation by parts against the decreasing vector of coordinatewise sums of the two lists. Put
\[
 f(a)=4\left(a^2+4(1-a)^2/9+1/81+r^2\right).
\]
On \([1/3,B/4]\) this is convex with \(f(1/3)=4/3\). At and above \(B/4\), the difference
\[
 4-B^2-f(a)+(4a-B)^2=\frac8{81}\left(99a^2+(42-81B)a+20\right)
\]
is nonnegative by its zero discriminant. This handles the other convex endpoint as well, proving (10).

**PROVED · An all-cutoff packing alternative.** For any probability \(\eta\) with \(B^T\eta\le\mathbf1\),
\[
 k-b+q\eta^Ts+\eta^Tt\le q\eta^Ty\le qY\|\eta\|_\infty .
                                                                    \tag{12}
\]
This follows by pairing with \(t\). Thus if such packings are diffuse (\(\|\eta\|_\infty=o(1)\)), (9) gives \(\limsup N/d\le q\) for sublinear slack. On the ordinary negative face below, the same conclusion holds for diffuse packings **with no slack hypothesis** by using \(t_0,r\) and \(Y_0+R=O_q(1)\). In particular it holds for the uniform packing when \(\max v_i\le N/q\).

Here is a related exact exclusion for *all* slack sizes. For an outregular candidate, any set \(U\) of \(a>1\) vertices satisfying
\[
 md\, |I_i\cap U|\le(a-1)(N-d-v_i)\qquad\text{for every }i        \tag{13}
\]
is impossible. In A37 (14) use the vectors \(q\mathbf1_U/a\) and \((a-1)\mathbf1/(ad)\). The two certificate inequalities follow immediately. Equivalently pair the gap inequality with \(t\) and use \(Ft=mA^Ty\) and \(At\ge\mathbf1-y\) to get \(Y\ge1\). Taking \(U=V\) excludes \(\max v_i\le N(N-d)/(N+md)\), including all doubly regular hosts. Taking the complement of the union of the predecessor sets of the overloaded columns can work even when the full-set test fails.

### 3.2. PROVED · An ordinary-face bound without a small clipping assumption

Let \(S_0=-\delta_0<0\) in the notation of T35 §1. The positive ordinary minimizer \(t_0\) in rescaled units satisfies
\[
 r=\mathbf1-At_0,\quad Ft_0=mA^Tr,\quad Y_0=\sum r_i=1-\delta_0,
 \quad b_0=\sum t_{0i}-1,\quad R=\|r_-\|_1 .
\]
In particular \(0<\delta_0\le\delta,\ \|r_-\|^2\le\delta-\delta_0\), and (9) holds for \(b_0,Y_0,\delta_0,0\). No sign assumption on \(r\) is made.

**Theorem 3.** For outregular data put \(p_*=nd/[N(N-d)]\). Whenever \(p_*\le1/2\),
\[
 R\,\frac{N-d}{N}\sqrt{\frac{1-p_*}{p_*}}\le b_0-\delta_0/N.       \tag{14}
\]
For a limiting ratio \(L=N/d>3\) along a sequence with \(d\to\infty\), put \(b_L=k^2/(L-1)\), \(R_L=b_LL/[(L-1)\sqrt{L-2}]\). Necessarily
\[
 k^2-b_L^2\le \ell(1+R_L)(b_L+mR_L),\qquad
 \ell=2(1+m-\sqrt{m^2+m}).                                      \tag{15}
\]
At three this implies \(\limsup N/d<31/5\) on the ordinary negative face, **without** \(n(\delta+S_0)\to0\). It is a weaker endpoint than (10) under sublinear slack.

**Proof.** At \(t_0\), erase \(i\) and its row at unchanged threshold. The ordinary linear terms cancel. Actual clipping saves at least the negative squares on all surviving rows that do not hit \(i\), as in T34 (23). With \(R_i=\sum_{j\ne i,\ j\not\to i}(r_j)_-\) this yields
\[
 t_{0i}^2 v_i\ge\delta_0+r_i^2+\frac{R_i^2}{N-v_i}.
\]
Multiply after taking roots to obtain
\(t_{0i}(1-v_i/N)\ge R_i\phi(v_i/N)/N\), where \(\phi(x)=\sqrt{(1-x)/x}\).
All \(0<v_i<N\). We have \(\sum R_i=(N-d)R,\ \sum R_i v_i\le Rnd\). For \(z\le1/2\) the tangent at \(z>0\) minorizes \(\phi\) on \((0,1]\). Indeed \(\phi''\) has sign \(3-4x\), and the tangent's value at one is \(\phi(z)(1-1/(2z))\le0\). Use convexity through \(3/4\) and concavity thereafter. Summing the tangent at \(p_*\) and using \(v^Tt_0=N+\delta_0\) proves (14), including \(R=0\).

For positive \(r_i\), the signed arc cap gives \(t_{0i}+m r_i\le b_0+mR+(Y_0+R)/d\). Complete the square as in T38 (18),
\(m r_i^2+2t_{0i}r_i-t_{0i}^2=\ell r_i(t_{0i}+mr_i)-(t_{0i}-(1-\ell/2)r_i)^2\).
On negative rows bound the original summand by \(m(r_i)_-^2\). Thus
\[
 1+mY_0-b_0^2\le\ell(Y_0+R)(b_0+mR+(Y_0+R)/d)+m(\delta-\delta_0).
\]
Take limits using (14), (9) and \(\delta=O_q(1/n)\). An infinite ratio would force both \(b_0,R\to0\), impossible. At \(L=31/5,\ q=3\), \(b_L=10/13,\ R_L<9/20,\ \ell<27/25\), and even these upper bounds give a strict contradiction. The right side decreases and the left increases for larger \(L\). This proves the strict limsup claim.

### 3.3. PROVED · Exact cost of removing the slack coordinates

Let \(J_s=E^c,\ D_s=A_{J_s,:},\ G_E=F/m+A_{E,:}^TA_{E,:}\). T38 §3.5 gives \(G_E\succ0\) and the relative active quadratic
\[
 Q_E(z,\rho)=F[z]/m+\|(\rho\mathbf1-Az)_E\|^2-Y\rho^2
\]
is positive semidefinite with kernel \(\mathbb R(t,1)\). This also follows by minimizing over free positive slacks as in A39 (15). No inversion of \(K\) is required. When invertible, elimination of \(\rho\) gives T38's \(P_E\) after the change \(z=qK^{-1}g\).

On the ordinary negative face the following is exact, with \(s_J=s_{J_s}\) now written as a short column and \(r_J\) likewise:
\[
\begin{aligned}
 t_0-t&=G_E^{-1}D_s^T r_J,&
 r_J&=-(I+D_sG_E^{-1}D_s^T)^{-1}s_J,\\
 \delta-\delta_0&=-s_J^Tr_J=\|r_J\|^2+G_E[t_0-t],\\
 (U_s-(md-1)(\delta-\delta_0))^2
 &\le (N-d)^2(\mathbf1^TG_E^{-1}\mathbf1)
                    (\delta-\delta_0-\|r_J\|^2).                 \tag{16}
\end{aligned}
\]
Only the last line uses outregularity. Subtract the two normal equations and use \(r_J=-s_J-D_s(t_0-t)\). Expanding the ordinary objective at \(t_0\) around the active optimum gives the middle line. For the last use the two versions of (9) and Cauchy in \(G_E\). Also
\[
 U_s^2\le(\delta-\delta_0)\bigl(|J_s|+
                  \mathbf1^TD_sG_E^{-1}D_s^T\mathbf1\bigr).
\]
Thus at bounded \(N/d\) and linear slack one needs \(\mathbf1^TG_E^{-1}\mathbf1=\Omega_q(n)\) and the latter parenthesis of order at least \(n^3\), with constants depending on the slack fraction and ratio bound. In particular either respective little-oh condition forces sublinear slack and the improved endpoint at three. The test is compatible with the reverse erasure and depth bounds T35 (22)–(23), which use the same \(t,y,s\). The depth bound requires a deepest example.

For a direct price test set \(f_0=Kt_0/q,\ f=Kt/q\) when \(K\) is invertible. Eliminating the threshold in \(Q_E(t_0,1)\) gives
\[
 f_0^TP_E f_0=\delta-\delta_0-\|r_J\|^2-
 \frac{(\sum_{J_s}r_i-(\delta-\delta_0))^2}{|E|-Y}.             \tag{17}
\]
Indeed the half derivative at one is \(\sum_E r_i-Y\). For every \(\omega\perp f\) multiply the right side by \(\omega^TP_E^\dagger\omega\) to bound \((\omega^Tf_0)^2\) from above by Cauchy on \(f^\perp\). In particular use the mixture of the two opposite packing prices annihilating \(f\) from T38 (22a). This tests the signed price on the actual contact set even with large slack. **OPEN** whether these restrictions exclude all ordinary-negative failures or the remaining dense window.


### 3.4. PROVED · Almost universal targets in every superlinear sequence

Here no regularity is required. Write \(L=n/D\) and suppose along a sequence that \(L\to\infty\). There exist constants depending only on \(q\) such that for every sufficiently small \(\tau>0\) with \(L\tau\) sufficiently large, the graph contains
\[
 R=\{j:v_j\ge(1-\tau)n\},\qquad
 |R|=\Omega_q(L\tau),\qquad
 t(V\setminus R)=O_q(1/(L\tau)).
                                                                    \tag{18}
\]
Moreover, with \(a=t(V\setminus R)\),
\[
 y(V\setminus R)\ge(b-O_q(1/L))/m-2\tau,\qquad
 \|y_{V\setminus R}\|^2\le2a,\qquad
 (1-a-y(R))_+^2\le2a(|R|-1).                                    \tag{19}
\]
In particular, for \(\tau=L^{-1/2}\) there is a complete directed join from \(\Omega_q(n)\) high-slack rows to \(\Omega_q(\sqrt L)\) common targets. The rows can be required to have \(s_i\ge b-O_q(1/L)\). The first side contains an independent set of order \(\Omega_q(L)\), and a subset of order \(\Omega_q(L)\) of minimum **underlying** degree \(\Omega_q(L)\), which may be different. The target side contains an arbitrarily large independent set or transitive tournament. These conclusions concern unrestricted growing configurations.

**Proof.** Put \(B_c=((D+1)W+mDY)/b\) as in T35. By counting missed mass,
\[
 \sum_i t(V\setminus O_i)=nW-v^Tt=nb+Y-U_s\le bB_c .
\]
This gives the bound on \(a\), while \(|R|\le D/(1-\tau)<n\). At least three quarters of the rows miss at most \(\varepsilon=4bB_c/n\) in \(t\)-mass, so are high. The average of \(y(R\setminus O_i)\) is at most \(\tau\), hence some such row \(i\) misses at most \(2\tau\) there. By (8) and the gap property there is \(j\to i\) with \(y_j>0\). Triangle exclusion gives \(I_j\cap O_i=\varnothing\), and \(O_i\subseteq(O_j\setminus\{i\})\cup F_j\) gives \(m y(I_j)\ge b-\varepsilon+t_i+y_j\). This proves the first inequality in (19).

On the proper graph \(R\) use weights \(t_R\) in scaled units, threshold \(1-a+u\), \(u\ge0\). Every remaining clipped residual is at most \(y_i+u\) and \(F\) is entrywise nonnegative. Thus
\[
 (1-a+u)^2\le Y-\|y_{V\setminus R}\|^2+2u y(R)+|R|u^2 .
\]
At zero this gives the square bound. There are at least two targets for small \(a\) since \(W>3/2,\ t_i<1\). Use \(u=(1-a-y(R))_+/(|R|-1)\) for the last bound. It yields \(|R|=\Omega_q(1/a)\) since \(b>1/2\). This proves (18). The upward threshold shift forces the number of targets to diverge.

Choose a sufficiently small constant times \(\sqrt L\) targets. Their union of missed rows has size at most \(n/4\), so at least \(n/2\) high rows hit all of them. The elementary greedy average bound gives independence at least the side size divided by \(2D+1\). Conversely every independent subset has size at most \(|E|\le B_c\) by T38 (14), the contact-rank test. If every induced subgraph had a vertex of degree below \(r\), reverse greedy coloring would use at most \(r\) colors. Taking \(r< n/(2B_c)\) proves the minimum-degree assertion. Finite Ramsey growth on the targets follows by repeatedly keeping a larger neighbor or nonneighbor class and then choosing the more frequent decision among the retained pivots. Every clique is transitive by triangle exclusion.

Finally (19) with \(\tau=L^{-1/2}\) and (8) give
\[
 \liminf b\ \ge\ \frac{2k^2m}{m^2+k^2}.
\]
Indeed at a subsequential limit \(b'\), \(0<b'\le m\) and \(k^2-(b')^2\le k^2(1-b'/m)^2\). At three the lower bound is \(24/13\). In particular (18) excludes superlinear order whenever the maximum indegree stays below a fixed fraction of \(n\), or the indicated joins are uniformly forbidden. **OPEN** whether this structure is impossible in general. The unconditional upper exponent remains \(3/2\).


## 4. PROVED / KILLED · A common zero in the direct game

Use \(G=\left(\begin{smallmatrix}A-C&kA\\ kA^T&A^T-C\end{smallmatrix}\right)\).
In Branch 1, \(n_V=n_{\rm CH}<\infty\), both threshold assertions hold on every proper support. Write \(H=K^{-1}>0\) when using positive inverse tests. The canonical positive inverse matrices \(T,T'\) and the strict transposed witness \(W=G^{-T}\mathbf1>0\) are as in T35 §1. The first equality of orders alone supplies no full-graph game exclusion.

### 4.1. PROVED · Exact subtraction and the simultaneous alternative

For inputs \(t,z\ge0\) write \(u=t+kz,\ v=z+kt,\ (s,s')=G(t,z)\) in block notation. On deleting \(i\), the two scores at \(j\ne i\) become
\[
 s^{(i)}_j=s_j+t_i-A_{ji}u_i,\qquad
 s'^{(i)}_j=s'_j+z_i-A_{ij}v_i.                                 \tag{20}
\]
Thus a strict full witness survives direct erasure on a binary graph precisely when
\(s_j>kz_i\) on \(I_i\) and \(s'_j>kt_i\) on \(O_i\). This applies to every correction of T38 (31). From a positive full input, allowing any coordinatewise subtraction down to a nonnegative pair with a common zero is **equivalent** to strict feasibility on the deletion. Scale any successful deletion witness down until it fits below the full input. The entire segment is strict on the surviving output rows by linearity.

For a fixed nonnegative full input even with zero entries, set \(a=(t,z)\), \(D_i=\{i,n+i\}\) in one-based indexing, \(J_i=D_i^c\), and \(G_i=G[J_i,J_i]\). The best minimum surviving margin obtainable by subtraction is
\[
 \max_{0\le b\le a_{J_i}}\min_j(G_i b)_j
 =\min_{g\ge0,\,\sum g=1}\sum_{j\in J_i}a_j[(G_i^Tg)_j]_+ .      \tag{21}
\]
This is finite LP duality on the box, maximizing each coordinate separately after fixing the row distribution. In particular, for positive inputs, simultaneous failure on **all** single deletions is exactly feasibility for each \(i\) of
\[
 g=(x,y)\ge0,\quad x_i=y_i=0,\quad \mathbf1^Tg=1,\quad
 j_0=(U,V)=-G^Tg,\quad (j_0)_{J_i}\ge0.                          \tag{22}
\]
Use separate columns \(g^{(i)}\) for these simultaneous constraints. Write \(X=\sum x,\ Y=\sum y\). The only exceptional entries are
\[
 U_i=X-x(I_i)-k y(O_i),\qquad V_i=Y-y(O_i)-k x(I_i)
\]
for binary graphs, or the corresponding weighted sums otherwise. Thus every full strict witness satisfies
\[
 \min(s,s')\le -U_i t_i-V_i z_i-
 \sum_{j\ne i}(U_jt_j+V_jz_j),
\]
where the minimum is over all scores. In particular at least one of the two exceptional entries is negative at every deletion.

There is an exact form in the inverse coordinates of T35 (3). Let \(a,b\) denote **scaled outputs** \(qG(t,z)=(a,b)\), allow \(a_i,b_i\) unrestricted and require \(a_j,b_j\ge1\) elsewhere. With \(C^{-1}=J/N-I,\ \alpha=k/h\), form
\[
 u=T[K^TC^{-1}a+\alpha(a+b)],\quad
 v=T'[KC^{-1}b+\alpha(a+b)].
\]
A deletion game exists exactly when \(u_i=v_i=0,\ ku\ge v,\ kv\ge u\) are feasible. Indeed the input is \(((kv-u)/m,(ku-v)/m)\). This leaves both omitted scores free, even when \(T,T'>0\).

**PROVED · Combining the same column with the deletion tests.** Let \(c\ge0\) be nonzero, \(r=Hc,\ \sigma=\sum r_i\), \(g_0=K^Tr\). Define
\[
 L_a(c,\tau)=2\alpha r_a(g_0)_a-
 \left[V_{A-a}(r_{-a};\sigma-\tau)-(\sigma-\tau)^2\right],
 \qquad \tau\le\sigma .
\]
This is T35 (8) for binary incidence, defined here also for fractional controls by exact erasure. Since \(K^Tx+Ky=-U-V\), every column (22) must satisfy both
\[
 \sum_a(y_a/r_a)\sup_{\tau\le\sigma} L_a(c,\tau)
 \le-2\alpha[x^Tc+(U+V)^Tr]                                    \tag{23}
\]
and its transpose with blocks swapped. This follows by proper validity and pairing, including the signed exceptional contributions.

The boundary subtraction T38 (34) also holds without deleting these contributions. Set
\(B_0=\left(\begin{smallmatrix}kI&-I\\-I&kI\end{smallmatrix}\right)\),
\(\beta=\max_a g_a/W_a,\ (\widehat X,\widehat Z)=\beta W-g\),
\(a_0=(kU-V)/h,\ y_0=(k\widehat X-\widehat Z)/h\).
For \(J_Z=\{a:\widehat Z_a=0\}\ne\varnothing\) and \(\rho\le\sum y_0+\beta\), the exact excess on the support of \(\widehat Z\) at threshold \(\sum y_0+\beta-\rho\) is
\[
\begin{aligned}
 &\|a_0\|^2+2\rho\sum a_0+N\rho^2-\beta^2+2\beta\rho
 -\alpha(\beta^2\mathbf1^TW-2\beta)+k g^TB_0j_0/h^2\\
 &\qquad-\|(\rho\mathbf1+a_0-y_0)_+\|^2-
             \sum_{a\in J_Z}(y_{0a}-a_{0a}-\rho)_+^2\ \ge0 .     \tag{24}
\end{aligned}
\]
The reversed formula covers a first zero in the other block. Indeed \(GB_0=B_0G^T\) gives \(W^TB_0j_0=-h\). Expand the common cost \(k(\beta W-g)^TB_0(\beta\mathbf1+j_0)/h^2\) and use the residual \(y_0-a_0-\rho\mathbf1\). No positivity of the omitted scores is used.

### 4.2. PROVED · An aggregate exclusion even with negative surviving margins

Put \(H_0(a,b)=a^2-(a-b)_+^2\) and \(\mathcal R=u^Ts+v^Ts'\). Every Branch 1 graph satisfies, for **every** nonnegative input,
\[
 2(n-2)\mathcal R+
 m\sum_i\sum_{j\ne i}\bigl[H_0(t_j,s^{(i)}_j)+H_0(z_j,s'^{(i)}_j)\bigr]\le0 .
                                                                    \tag{25}
\]
Indeed on each deletion take the truncated \(u/q,v/q\) with thresholds \(\sum_{j\ne i}t_j,\sum_{j\ne i}z_j\). The sum of actual excesses times \(-m\) equals twice the deleted pairing plus its displayed correction, by expanding A33 (2). The pairing is a quadratic with no same-label terms, so its sum over deletions is exactly \((n-2)\mathcal R\). This proves (25). It permits losses on a few surviving rows while retaining all gains elsewhere. A strict deletion game is already impossible on that deletion alone.

### 4.3. KILLED · A strictly positive full game need not reach any deletion

Use the oriented control of A39 §6.3 at three. The nonzero entries of \(3000A\) are 2999 around \(0\to1\to2\to3\to0\), 3000 on \(4\to0,3\to4,5\to2,1\to5\), 1067 on \(4\to1,0\to5\), 1056 on \(2\to4,5\to3\), and 600 on \(4\to5\). This violates integrality and has a directed triangle. It has \(H,T,T'>0,\ G^{-1}\mathbf1>0\), with every proper clipped threshold assertion in both orientations. The lab replays A39's rational principal-support and active-row certificate, then constructs and checks all columns (22) by exact simplex. Thus even arbitrary subtraction and reoptimization fail. The two positive-\(H\) correction controls of T38 §5 also give full strict games and dual columns on every deletion. Legal near-tight intervals give full and deletion duals. As a positive test of the opposite LP outcome, the binary intervals with parameters \((n,d)=(6,2),(8,3)\) at three admit both a full game and a game after erasing label zero. Both have short cycles.

**BARRIER.** These tests separate the two notions of game feasibility on explicit matrices. They leave the implication for legal Branch 1 candidates **OPEN**.


## 5. PROVED / KILLED · Two-cap reversal under incidence restrictions

For \(0<c<1\) set \(M=mc,\ \gamma=1+M,\ D=F+(1-c)I,\ W=\sum w_i,\ r=b\mathbf1-Aw\), and
\[
 \Phi_c=\|r_+\|^2-\|(r-cw)_+\|^2+D[w]/m-cb^2,\qquad
 w\ge0,\quad 0\le b\le W .
\]
Let \(n_\Phi\) be the least legal order admitting a nonzero zero at some such \(c\). At that order take least \(c\) and maximize contacts as in T38 §4. At \(W=1\) the domain is compact, the initial value at \(c=0\) is strictly positive, and the endpoint values at \(b=0,W\) are \(D[w]/m,\gamma D[w]/m\). A zero input coordinate cancels its row, so all coordinates are positive and the threshold is interior.

### 5.1. PROVED · Order, saturation and forced errors

\[
                              n_\Phi\le n_V\le n_{\rm CH}.        \tag{26}
\]
At \(c=1\) one subtracts a nonnegative square from the clipped excess at \(x=w/q\). A threshold violation requires \(b<W\). Indeed if \(b\ge W>0\), put \(a=w/W\). Orientation gives \(a^T r\ge b(1+\|a\|^2)/2\ge b\|a\|\), and Cauchy suffices. Continuity proves (26).

The first graph is saturated. Adding a legal arc strictly decreases \(D[w]\), and the clipped difference is nondecreasing in its residual. It is also strong. Otherwise a sink component \(V\) receives a complete join from its nonempty complement \(U\) by saturation. For \(b\le W_V\) the value splits as \(\Phi_V(w_V;b)+D_U[w_U]/m\). For \(b\ge W_V\) expand the upper-clipped rows of \(V\) to get \(\Phi_U(w_U;b-W_V)+\gamma D_V[w_V]/m\). Both are positive.

Write
\[
 s=(-r)_+,\quad t=(r-cw)_+,\quad l=(r+s-t)/c,\quad
 d=w-l,\quad z=\gamma l+d,\quad b'=W-b .
\]
Stationarity and reversal from T38 (23) give
\[
 \sum l=b,\quad Dw=M(A^Tl-t),\quad
 b'\mathbf1-A^Tz=cd+s-\gamma t,\quad Dz=M(Ad-s).                \tag{27}
\]
Consequently every vertex has an incoming arc from \(\{l>0\}\) and outgoing arc to \(\{d>0\}\). Each support contains a directed cycle, hence has at least \(q+1\) vertices. If \(n_\Phi<n_V\), then necessarily
\[
 \|t\|^2\ge(1-c)(b^2+\|w\|^2/m),\qquad
 \|s\|^2\ge(1-c)((b')^2+\|z\|^2/m).                              \tag{28}
\]
These are exactly the two clipped validity inequalities after using \(\Phi_c=0\) forward and backward. The upper reverse error is \(s\). Thus in the strict order gap **both** errors must occur.

If a full game dual \(G^T(X,Z)=-(U,V)\le0,\ (X,Z)\ge0,\ \sum(X+Z)=1\) exists, the very same errors must also pay
\[
\begin{aligned}
 (X-kZ)^Tt+\theta(Z-kX)^Ts={}&
 (1-c)(X^Tl+\theta Z^Td)+l^TU+\theta d^TV\\
 &+(k\theta-1)X^TDz/M+(k-\gamma\theta)Z^TDw/M .
\end{aligned}
\]
This follows by pairing \(G(l,\theta d)\) using (27). For \(1/k<\theta<k/\gamma\) the right side is strictly positive, forcing an actual dominance contact on an error row. A deletion dual of §4 would carry the two signed terms at its omitted index.

### 5.2. PROVED · A common contact path at the lower limit

Set \(S=\{s>0\},\ T=\{t>0\},\ E=(S\cup T)^c,\ e=|E|\), common to the two orientations. T38 (26)–(30) give the positive semidefinite quadratic of nullity one
\[
 Q(v,\rho)=D[v]+m\|(\rho\mathbf1-Av)_E\|^2+
     2M v_T^T(\rho\mathbf1-Av)_T-Mc\|v_T\|^2-M\rho^2 ,
\]
using ordinary restriction in the product. Its kernel is spanned by \((w,b)\). It comes from releasing the cap optimizer on \(E\), with inertia \((n,e-1,1)\) for the restricted split matrix. For a gap \(i,j\), set \(g=A_{E,i}-A_{E,j},\ a=1_T(i)-1_T(j),\ u=1_T(i)+1_T(j)\). Minimizing over \(\rho\) on \(e_i-e_j\) gives
\[
 m\|g\|^2>c(2+Mu)+m(\mathbf1^Tg-ca)^2/(e-c).                     \tag{29}
\]
The reverse uses the same \(E\) and swaps \(T,S\). Equal contact columns must form a transitive clique, and so must equal contact rows. For an independent set \(I_0\), a centered vector supported there killed by \(A_E\) would give negative \(Q(v,0)\). Thus \(|I_0|\le e+1\), improving to \(e\) if the set meets \(E\) since one row vanishes. In either orientation a row in \(T\) with **zero incoming contact column** additionally requires
\[
                     1-c-mc^2-mc^2/(e-c)>0 .                     \tag{30}
\]
Use \(v=e_i\) and minimize over \(\rho\). This single-coordinate charge also applies to \(S\) with zero outgoing signature.

**Theorem 5.** One has \(e\ge q-1\). At equality \(E\) induces a directed path from \(a\) to \(b_0\) through every contact. The sets \(I_a,O_{b_0}\) are transitive cliques. Every arc exiting \(O_{b_0}\) lands in \(I_a\), and every arc entering \(I_a\) comes from \(O_{b_0}\). Such a crossing \(x\to y\) satisfies \(I_x\cap E=\{b_0\},\ O_y\cap E=\{a\}\) and lies on a directed \((q+1)\)-cycle with the whole path. At three, equality requires \(c<1/2\).

**Proof.** Suppose \(e\le q-1\). Contacts are nonempty by the threshold coefficient \(m(e-c)\ge0\). Their induced graph is acyclic with unique sink \(b_0\) since two sinks would be gaps with equal outgoing signatures. Similarly there is a unique source \(a\). Every contact reaches \(b_0\) within \(e-1\) steps. No \(x\in O_{b_0}\) hits any contact by girth. Conversely an empty outgoing signature forces adjacency to \(b_0\) by (29) in reverse, unless the label is \(b_0\) itself. Thus the empty class is exactly \(\{b_0\}\cup O_{b_0}\).

By strength an arc \(x\to y\) exits \(O_{b_0}\). The head cannot be \(b_0\) or another contact. It must hit some contact \(u\). The cycle \(b_0\to x\to y\to u\leadsto b_0\) has length at most \(e+2\), forcing \(e=q-1\) and shortest contact distance \(e-1\). This path spans and has no shortcut, so \(u=a\). Any other contact exit of \(y\) or contact predecessor of \(x\) would shorten the cycle. Reverse for arcs entering \(I_a\). At three \(a,x\) are a gap whose contact differences have squared norm one and absolute sum one in both orientations. In one orientation neither belongs to the upper error set, so \(3>2c+3/(2-c)\), equivalent here to \(c<1/2\).

### 5.3. KILLED · Fractional orientation alone does not make either error vanish

At \(q=3,\ c=11/16,\ \lambda=7/4,\ \gamma=\lambda^2\), take
\[
 A=\begin{pmatrix}
 0&11/14&4/5&0&0\\
 0&0&129/140&151/1715&0\\
 0&0&0&129/140&4/5\\
 887/1300&0&0&0&11/14\\
 76957/84500&887/1300&0&0&0
 \end{pmatrix}.
\]
It has zero diagonal, entries in \([0,1]\), disjoint opposite supports and a directed triangle. Reversing label order by \(P\) transposes it. Use zero-based labels and
\[
 l=(8,7,15,0,14)^T,\qquad d=\lambda Pl,\quad w=l+d,\quad b=44,
 \quad t=e_1/10,\quad s=7e_3/40 .
\]
Then \(W=121,\ b'=77,\ z=\lambda Pw\). Direct multiplication verifies (27), both clips and equality. The lab checks the positive definite all-row matrix and corank-one Schur complement of T38 (28) in both orientations.

**PROVED · Global certificate for this matrix.** Normalize \(W=1\). At any nonpositive minimum on its exact positive support the threshold is interior. Use the three patterns \(S,E,T\) with weak clip inequalities allowed at ties. With \(o=(\mathbf1,0)^T\), the stationary system for the corresponding matrix of \(Q=m\Phi_c\) is
\[
 \begin{pmatrix}Q&-o\\ o^T&0\end{pmatrix}
 \binom{(v,\rho)}{\mu}=\binom{0}{1}.
\]
Differentiability at the clip boundaries suffices, and \(\mu\) is the value by pairing. The two equations for \(Dv,Dz\) in (27) acquire the additive term \(\mu\mathbf1\) on each right side, by expansion. Both left sides are positive. Therefore each vertex must have an incoming arc from outside \(S\) and an outgoing arc to outside \(T\). Pruning by these necessary tests leaves 121 systems over all nonempty supports. Each is nonsingular by exact determinants. Six solutions meet the weight, threshold and pattern tests. Only the displayed full-support zero is nonpositive. Reflection proves the same result in reverse. Finally
\[
 \Phi_c/c=\max_{0\le a\le w}\{D[w]/(mc)-b^2+2a^Tr-c\|a\|^2\}
\]
strictly decreases in \(c>0\) at every nonzero input by the common strictly decreasing first term. This proves strict positivity at all smaller parameters and on proper supports at the stated parameter. **OPEN** whether legal binary incidence with the girth restriction forces vanishing or supplies a contradiction by some other route.


## 6. PROVED for the specified computations · Replay and scope

Run from this directory.

    OPENBLAS_NUM_THREADS=1 python3 -B dag_turn40_uhp_datg_lab.py

The script is standalone. It inlines the small graph, simplex and rational verification routines attributed in its source. The graph controls use exact masks, Boolean reachability and integer arrays with bounded products. The box sweeps count tests with multiplicity. Arithmetic for the identities uses rational vectors, symmetric matrices and exact algebraic numbers. Fraction-free pivots check divisibility, and primal or dual answers are checked against the input matrix. The maximum-flow computation certifies its value by the final reachable cut.

* **PROVED for the controls.** The interval checks exercise both parities, the maximum-source identities and all-cut equality. They include the \(K_5\)-free interval with a four-clique and verify the two-sided outgoing and incoming choices at four.
* **BARRIER.** The 18 signed stationary systems check the normal equations, removal of inactive rows and the eliminated price form where defined. They are algebra tests and are not asserted to be positive first failures.
* **PROVED for the controls.** The 58 deletion duals comprise 25 from the three fractional examples and 33 from legal intervals. On the six-label A39 example the lab additionally minimizes the deletion excess in (23) at the breakpoints and stationary thresholds of every piece for the indicated test column in both orientations. The proper-support verification uses the positive-definite active matrix argument of A39 §4.1. A least failing support would admit a positive minimizer with fewest strictly clipped rows. Its active Hessian must be positive definite, since a second null direction at fixed threshold would reach either a zero input or a new contact at the same value. Thus checking the positive stationary solutions of the invertible positive-definite systems suffices. Singletons pay one. The smallest retained nonsingleton value over the proper supports is \(51841668443785809118082125918/51840463397318029836574221511>1\).
* **PROVED for the control.** The five-label cap enumeration proves global minimality at the displayed parameter for that matrix, separately from the shortest-cycle tests of the contact geometry. Neither fractional control meets the legal girth condition.

**OPEN.** The remaining cases include the sinkless full neighborhoods in (2), the negative-defect alternatives in (5), existence of the required cycle or local choices at higher cutoffs, the allowed dense and superlinear Branch 2 configurations, and a contradiction using legal incidence in the two game and cap problems. No finite search is used to infer any unrestricted assertion.

