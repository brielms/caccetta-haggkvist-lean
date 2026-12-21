# Turn 42 · Terminal components, tight laws and first failures

**OPEN · Whole-plane CH.** The unrestricted conjecture and both branches remain open. No absence in a sample is used as a proof.

**PROVED · Framework.** Use finite loopless oriented graphs of directed girth greater than \(q\ge3\), with tail rows and \(O_i,I_i,F_i\) the exits, predecessors and gaps (distinct nonneighbors). Put \(p(H)=\sum_{i\in H}p_i\), use zero extension \(p_H\), and write \(M[v]=v^TMv\). Set
\[
 k=q-1,\quad h=q-2,\quad m=qh=k^2-1,\quad N=n-1,\quad C=J-I,\quad
 F=C-A-A^T,\quad B=I+qA,\quad K=B-J,
\]
where \(J=\mathbf1\mathbf1^T\). Weighted failure means \(Kx>0,\ x\ge0\). Clipped validity in units \(w=qx\) means \(\|(b\mathbf1-Aw)_+\|^2+F[w]/m\ge b^2\) for \(w,b\ge0\).
Use [T32](dag_turn32_uhp_datg.md), [T35](dag_turn35_uhp_datg.md), [T38](dag_turn38_uhp_datg.md), [T40](dag_turn40_uhp_datg.md), [A33](dag_turn33_trackA.md), [A37](dag_turn37_trackA.md), [A39](dag_turn39_trackA.md) and [A41](dag_turn41_trackA.md) for previous inputs. The [lab](dag_turn42_uhp_datg_lab.py) checks algebra and finite witnesses with exact arithmetic. Universal statements use the proofs here.

## 1. PROVED · Fractional payment for terminal components at three

Let \(p>0,\ P=\sum p_i,\ 0\le L\le B/3,\ Lp=\mathbf1/3\), taking the actual positive off-diagonal support as \(A\). Write
\[
 x=p_X,\quad b_i=3P-1-3(L^Tp)_i-3(Lx)_i,\qquad 3C(X)=x^Tb.
\]
Mark rows of \(X\) with \(b_i<p_i/2\). These include T40's sinkless debtors. The full cut gives \(C(V)=P(P-1)\) for every such \(L\). A strict weighted failure can be perturbed to positive weights, scaled to \(\min Bp=1,\ P<1\), then realized by scaling the rows of \(B/3\) down to equality without changing the arcs. Thus a weight-independent all-row certificate proves weighted CH. An empty exit row precludes strict failure. All rows inside a negative cut have exits by T40 §1.

### 1.1. PROVED · The component square

A block consists of a nonempty set \(S\) of tails sharing a terminal strongly connected component \(H\) of their respective \(O_i\). Allow singleton components and repeated blocks. Put
\[
 Z=\bigcup_{a\in H}(O_a\setminus H),\quad \theta=1-3p(Z),\quad
 e=p(H\setminus X),\quad z=(\theta-e)_+,\quad v=x(S).
\]
Every \(O_a\setminus H\) lies in \(F_i\) by terminality and triangle exclusion. Thus \(Z\) misses \(S\) and all its exits. For \(i\in S\cap X\) put \(m_i=p(O_i\cap S), f_i=p(F_i\cap S)\), with superscript \(x\) restricting the counted sites to \(X\). Define
\[
 3Q_i=b_i-p_i+\theta,\qquad c_i=3Q_i-e-m_i^x-f_i^x/2.
\]
Then
\[
 \sum_S x_i(b_i-p_i/2)=
 (v-z)^2/2-z^2/2+v(e-\theta)_++\sum_{S\cap X}x_i c_i.            \tag{1}
\]
Indeed each internal unordered pair contributes once in \(m_i^x+f_i^x/2\) after weighting. With \(D=B/3-L,\ \delta=Dp,\ \epsilon=D^Tp\),
\[
 Q_i=p(O_i\setminus X)+p(F_i\setminus Z)+(Dx)_i+\epsilon_i\ge e+f_i.
\]
For \(i\to a\) inside \(S\) and \(t=p(O_a\cap O_i\cap S)\),
\[
 3Q_i\ge p_i+3m_i-p_a-3t .                                      \tag{2}
\]
Subtract the exit masses \((1-p_i)/3+\delta_i\) and \((1-p_a)/3+\delta_a\). The part lost from \(O_i\) has mass at least \(m_i-t\), the part gained lies in \(F_i\setminus Z\), and \(\delta_i\le(Dx)_i+p(O_i\setminus X)\).
For \(m_i>0\), averaging \(p_a+3t\) with probabilities \(p_a/m_i\) gives at most \(3m_i/2\) by counting pairs. Mix (2) for the resulting choice with \(3Q_i\ge3(e+f_i)\) in proportions \(2/3,1/3\). Thus \(c_i\ge f_i^x/2\), also immediate if \(m_i=0\).

Call an arc \(i\to a\) in \(S\) eligible when \(O_i\cap O_a\cap S=\varnothing\). For this particular choice the same mixture gives
\[
 c_i\ge f_i^x/2+m_i^x+2(x_i-x_a)/3 .                            \tag{3}
\]
The unused \(2(m_i-m_i^x)\) covers the replacement of \(p_a\) by zero if \(a\notin X\). Multiplication by \(x_i\) extends the estimates by zero off the cut.

### 1.2. PROVED · Theorem 1, an overlapping block certificate

Give block \(l\) weight \(\beta_l>0\). Require \(r_i=\sum_{l:i\in S_l}\beta_l\le1\), with equality at every marked row. Choose a probability \(\lambda_l\) on \(H_l\) with \(h_l=B[H_l]^T\lambda_l\le\mathbf1\), extended by zero. This exists by finite minimax whenever weighted CH holds internally, since the game on probability columns has value at most one. Then
\[
 \theta_l\le\min_{a\in H_l}(p_a+3p(O_a\cap H_l))\le h_l^Tp,\qquad
 z_l\le h_l^Tx\le x(H_l).
\]
Split \(\beta_l=\alpha_l+\rho_l\) into nonnegative shares. The following conditions suffice for \(C(X)\ge0\).

* Require
\[
 \sum_l\alpha_l h_l h_l^T+\operatorname{diag}\left(\sum_l\rho_l\mathbf1_{H_l}\right)\preceq I.       \tag{4}
\]
* Send a nonnegative circulation on eligible arcs, retaining their block labels. Write \(y_{lia}\) for flow and \(y_{li}=\sum_a y_{lia}\le\beta_l\). Total inflow equals total outflow at each label after summing over blocks.
* For \(i\ne j\), set \(d_{ij}=\sum_{l:i,j\in H_l}\rho_l\). On \(i\to j\) require \(\sum_{l:i,j\in S_l}y_{li}\ge d_{ij}\). On a gap require \(\sum_{l:i,j\in S_l}\beta_l\ge d_{ij}\).

**Proof.** Start with \(\|x\|^2/2\) and the sum of \(x_i(b_i-p_i/2)\). Leave a nonnegative remainder with coefficients \(1-r_i\), and use (1) on the rest. For the negative squares use \(h_l^Tx\) on the first share and \(x(H_l)\) on the second. The diagonal costs and first shares are covered by (4). Apply (3) to each flow amount, and \(c_i\ge f_i^x/2\) on unused amounts. Pair terms cover the required coefficients. The difference terms sum to \(\sum_{lia}y_{lia}(x_i-x_a)^2/3\) by conservation. This leaves also the positive squares and positive-part terms in (1). No cut minimality or total mass hypothesis is used. For fixed shares (4) is exact for domination of those quadratic terms on nonnegative columns, since replacing a real column by its absolute values increases the left side.

**PROVED · Two unconditional classes.**

1. For disjoint chosen targets, assign each row one terminal component. Group rows with a common target. Suppose every nonsingleton target \(H\) lies in one downstream group \(S\) and admits a directed cycle cover whose arcs in that group are eligible. Use unit weights and second shares, circulating one unit around the covers. Each \(H\) itself has a sink in every outgoing neighborhood, namely the selected successor. T40 Theorem 1 proves its internal CH. Singletons need no flow. In an underlying \(K_4\)-free graph every group is triangle-free by adjoining one target vertex, so eligibility is automatic. This includes synchronized terminal squares and cycles of arbitrary sizes.
2. No synchronization is needed for first shares. By Cauchy it suffices to have load \(\sum_{l:i\in H_l}\beta_l\|h_l\|^2\le1\) at each vertex. For an induced directed cycle of length \(a\), uniform prices cost \(16/a\), for a singleton one. Thus a disjoint family of cycle targets of total available length at least 16 **per row** suffices, allowing an available singleton instead when disjoint from those cycles. Give each cycle capacity \(\min(1,a/16)\), split each row's unit among available targets, and realize unequal amounts at a target by nested sets of tails weighted by successive level differences. A component with maximum internal indegree \(d\) and order \(a\ge1+3d\) has uniform cost at most \((1+3d)^2/a\). These criteria apply to all cuts simultaneously. They also work on just the marked rows for a single cut.

### 1.3. PROVED · A separate local-sink theorem by splitting exterior vertices

Suppose every nonempty \(T_i=O_i\cap X\) has a sink. Choose a sink \(\sigma i\) for each marked row with nonempty \(T_i\). In a negative cut no marked row has empty \(T_i\). Indeed such a row has a full exit, and the averaging estimate in T40 §1.1 on any terminal component gives \(b_i\ge p_i+3p(O_i)-6p(O_i)/5\). Thus in the argument by contradiction below all marked rows have a choice.

Form the undirected graph \(G_\sigma\) of chosen edges on \(X\). For each exterior \(r\) let \(P_r=\{i\in X:A_{ri}=(A^2)_{ri}=0\}\). The following sufficient test applies whenever all marked rows have a choice. Choose distributions on independent sets \(J_r\subseteq P_r\) of \(G_\sigma\) such that
\[
 \sum_{r\notin X}p_r\Pr(i\in J_r)\ \ge\ \sum_{r\notin X}p_r L_{ir}
 \qquad(i\in X).                                                \tag{5}
\]
Then \(C(X)\ge0\).

**Proof.** Otherwise scale \(p\) by \(1+\varepsilon\) and divide \(L\) by that factor. For small positive \(\varepsilon\) negativity persists and marks can only disappear, since \(3P-p_i/2>0\). Replace each exterior vertex by equally weighted clones in an interval \(C_{3d+1}^{1,\ldots,d}\). Use the scaled exterior diagonal rate times the interval's \(B\) inside the cell. Row sums on the cell mass agree by interval tightness. Replicate exterior joins and exits into \(X\). For arcs from \(X\) to a cell take independent tail sets on its clones approximating the distribution in (5) by frequencies. Each positive demand now has strict spare capacity by scaling. Trim rates independently to realize exactly the required exterior mass in each row. Zero demands take zero rates. No reverse arc or triangle is introduced. A triangle crossing from \(X\) uses one new exit, forbidden by \(P_r\) on different labels, and opposite incidences at a single cell are impossible. The cut is unchanged from the scaled one since its formula uses only columns of \(X\). Each selected sink is now a full sink, since its tail and itself share no exterior exit. T40 (2) proves the claim.

Equivalently, failure requires a nonnegative price \(a\) with
\[
 \sum_{i\in X} a_i\sum_{r\notin X}p_r L_{ir}
 >\sum_{r\notin X}p_r\,\alpha_a(G_\sigma[P_r])
\]
by separation of the downward closed feasible region, with \(\alpha_a\) maximum independent weight. For example, all exterior rates at most \(2/5\) suffice. Each component of the selector graph is a tree or unicyclic, with odd cycles of length at least five. On a cycle choose a random rotation of a maximum independent set, thinning to uniform marginal \(2/5\). On a tree start with that marginal, and include a child with conditional probability \(2/3\) when its parent is absent. Restrict to \(P_r\), which contains all actual tails. Bipartite components allow \(1/2\) by choosing one color. These obstructions are simultaneous with T38 §2's crossing and internal return tests for any negative local-sink cut to which (5) applies.

### 1.4. KILLED · A local sink need not split a terminal component

Use labels \(i,j,r,H_0,H_1,H_2,H_3,a,b\) with masses in hundredths \(5,14,2,4,4,4,4,28,85\). Give \(M_{uv}=3L_{uv}(100p_v)\) diagonal \(100p_u\). The other positive entries are
\[
 i\to H_s:12,\ i\to j:42,\ i\to r:5,\ j\to r:2,\ j\to a:84,\
 r\to H_s:4,\ r\to a:82,\ H_s\to H_{s+1}:12,\ H_s\to a:84,\
 a\to b:72,\ b\to i:15
\]
with cyclic subscripts. Rows sum to 100. In \(X=\{i,j\}\cup H\), \(j\) is a local sink of \(T_i\), yet \(O_i\) is sinkless with sole terminal component \(H\subset X\). The whole cut is local-sink, \(b_i=-1/20\), and \(3\cdot100^2 C(X)=9089\). This refutes the proposed splitting premise even at a negative row. It gives no negative cut.

**PROVED · Extreme debt controls.** Substitute an interval of order \(3r+1\) at every site of an interval of order \(3d+1\), \(d,r\ge1\), with complete joins. Every outgoing neighborhood is sinkless, the last downstream cell is terminal, and the step \(r\) gives the eligible permutation inside each cell. With uniform tight weights and full rates at \(X=V\), all rows are in \(B_0\) with \(b_i=0\). The entire base square of T40 (2) is spent. Theorem 1 covers arbitrary legal rates on this support. The [lab](dag_turn42_uhp_datg_lab.py) also stresses perturbed masses and both real box optima and fixed-rate minimum cuts by T40 §1.2. **BARRIER** for extending the sampled tests to arbitrary sinkless supports.

## 2. PROVED / OPEN · Rigidity

Tight means \(Bp=\mathbf1\) for a positive probability, balanced adds \(B^Tp=\mathbf1\). A module has uniform external incidence in both directions, a prime graph has no proper nonsingleton module, and saturation means no further ordered arc is legal. Use \(M=\max p_i\). We use a useful consequence of T32 §4. On an induced set with hereditary clipped validity, \(Bv\ge\mathbf1\) for a positive probability forces equality and balance. In fact write \(w=qv\) and \(u=Bv-\mathbf1\ge0\). The clipped value at one is
\(\|(v-u)_+\|^2+1-\|v\|^2-2v^Tu/h\), so \(u=0\). The zero gradient then gives balance. Underlying triangle-free graphs have hereditary validity by the acyclic outgoing-neighborhood result of A33. In a saturated graph, identical exterior exits on a set imply identical external incidence. If an outsider hits one member and misses another, the latter reaches it in at most \(q-1\) steps. Starting at the hit member with the first exterior step of this path makes a forbidden closed walk. The dual statement holds as well.

### 2.1. PROVED · A simultaneous obstruction at the unbalanced boundary

Suppose \(q=3\), the graph is saturated, prime and underlying \(K_4\)-free. Put \(g=B^Tp-\mathbf1\). At the full cut with \(L=B/3\), \(b_i=-g_i,\ C(V)=0\). T40 (2) thus gives the exact debt \(\sum_{B_0}p_i(p_i/2+g_i)\) equal to all the retained positive terms. More strongly, **if a certificate of Theorem 1 covers the marked rows with full-support prices on each positive first share, the graph is balanced and is an interval** (with the singleton treated separately).

Indeed equality forces \(z_l=h_l^Tp\) on each positive first share, and \(z_l=p(H_l)\) on each positive second share. On a first share alone the former need not equal \(p(H_l)\) for arbitrary packings. To obtain the stated conclusion for a first share, observe that equality also forces the matrix in (4) to fix \(p\). For each such block, \(z_l>0\) and its internal scores equal the minimum on the support of \(\lambda_l\). Use **full-support first-share prices**, as in the uniform cycle criterion. Then all external exits of \(H_l\) coincide since every internal score is \(\theta_l\). On a second share the same follows from the weak equality result above since \(H_l\subset O_i\) is triangle-free. This contradicts primeness. With only singleton targets, (4) at equality forces head load one everywhere. Total tail load is at most \(n\), so every row has a full sink and T40 §1 gives the assertion.

In particular any unbalanced example must obstruct the flow and load tests even allowing fractional assignments on just its marked rows, with the stated full-support convention for first shares. Apply this independently to any positive reverse law \(\lambda\), with defect \(B\lambda-\mathbf1\). Both obstructions coexist with T40 (5) at the respective maxima. Neither the maxima nor their marked sets need coincide.

**PROVED · Local quantitative obstruction.** For a terminal \(H\subseteq O_i\) put \(d=p_i+g_i,\ z_a=p(F_i\setminus O_a)\) for \(a\in H\), and let \(\kappa\) be the minimum weight of a vertex cover of the underlying graph on \(F_i\). Then
\[
 p_a+3p(O_a\cap H)=d+3z_a,\qquad
 p(H)\ge d+3\kappa\,\tau^*_\pi(H).                              \tag{6}
\]
Here \(\pi\) is any probability packing \(B[H]^T\pi\le1\) and \(\tau^*_\pi\) is the minimum \(\pi\)-cost of a nonnegative fractional vertex cover of \(H\). The first identity uses \(3p(F_i)=1-p_i-g_i\). For \(a\to a'\) in \(H\), their common exterior exits are independent by four-clique exclusion. Thus \(z_a+z_{a'}\ge\kappa\). Average the identity against \(\pi\) and use \(z/\kappa\) when \(\kappa>0\). For a terminal square take uniform \(\pi\), giving the addition \(3\kappa/2\). Also \(p(H)>d\) for nonsingleton \(H\) by weak equality and the module argument. For \(|O_i|>1\), the same strict estimate holds with \(O_i\) itself in place of \(H\), by applying the internal score bound to all of \(O_i\). Hence \(4p_i+3g_i<1\). T35 §5.5 excludes singleton exits and predecessors in the exceptional case under its hypotheses.

**OPEN.** This does not prove automatic balance. The matrix condition must use the chosen prices. However each terminal component here admits a full-support packing. Indeed a strict packing can be perturbed to full support. If none is strict, minimax gives a probability \(v\) with \(B[H]v\ge\mathbf1\). On its support weak equality gives balance. In a triangle-free underlying graph any directed cycle then has consecutive disjoint predecessor and exit sets, so T40 §2.4 makes the support a square, or it is a singleton. In the latter case all outsiders hit the singleton, incompatible with strong connectivity. In the former each outsider must hit at least two sites of the uniform square. Its neighbors there are independent, so it cannot receive from any square vertex. Strong connectivity makes the square spanning. Use its uniform packing. The trivial one-vertex component takes unit mass. Thus the addition in (6) is strictly positive on every nonsingleton component when \(\kappa>0\) and full support is used.

### 2.2. PROVED · The tournament compatibility question at four

In T40 (7) the law is uniform, both degrees are \(d\), and the punctured outgoing two-ball of every vertex has size \(2d\). For a selected arc \(j\to s(j)\) the two exit sets are disjoint. A common predecessor \(i\) would have both sets **and** \(j\) in its punctured two-ball, impossible since \(j\) belongs to neither. Thus \(j\) is a source of \(I_{s(j)}\), so \(p_0(s(j))=j\) everywhere by uniqueness. T40 §2.4 applied to any orbit proves the spanning interval \(C_{4d+1}^{1,\ldots,d}\) without any clique assumption. Underlying four-clique exclusion gives \(d\le2\). T40 §2.3 therefore needs no extra compatibility hypothesis.

**PROVED · Without local choices at four.** In a nonsingleton balanced \(K_4\)-free graph, \(M\le1/5\). At equality the graph is a complete substitution into \(C_5\) by singletons and directed pentagons, no two expanded cells consecutive, with equal total cell masses.

For a maximum \(c\) put \(D=(1-M)/4,\ T=O_c,\ H=O(T)\setminus T,\ a=p(H)\), and use primes for the reverse. The four spheres are disjoint by girth, so \(a+a'\le2D\). Internal scores of \(T\) are at least \(1-4a\), whence \(a\ge(1-D)/4\) by triangle-free validity. Reverse and add. This gives \(D\ge1/5\). At equality both estimates bind. Every label of \(T\) hits all of \(H\), with internal balance after normalization. Its outside incoming mass is exactly \(M\), already supplied by \(c\). Reverse for \(T'\). Now \(H\) receives from all of \(T\) and can send externally only into \(H'\). Indeed \(c,T\) are forbidden and \(T'\) already has all its exits. Traffic balance across \(H\) requires the entire join \(H\to H'\) and no additional inflow, since both cell masses are \(1/5\). Thus all four cells are internally balanced and triangle-free by an adjacent common neighbor. Each nonsingleton has a cycle and all consecutive exit and predecessor sets on it are disjoint by triangle-freeness. T40 §2.4 gives a pentagon. Adjacent expansions would give a four-clique.

**KILLED · Automatic local choices without primeness.** Expanding a single pentagon cell by a pentagon gives a saturated balanced \(K_4\)-free example, with a sinkless outgoing neighborhood and a sourceless incoming neighborhood at maxima. Saturation follows by lifting the blocking paths in each pentagon. **OPEN** for primes with \(M<1/5\).

**PROVED · A one-sided propagation test.** For any \(b\to c\) with disjoint exits and any common predecessor \(z\),
\[
                         12p_b-4p_c+13p_z\le1.                    \tag{7}
\]
Indeed the forward ball contains the disjoint union \(\{b\},O_b,O_c\), and the backward ball has mass at least \(D_z+(1-D_z)/4\) for \(D_z=(1-p_z)/4\) by the triangle-free estimate. Add and compare with \(1-p_z\). Hence at \(M\ge1/8\) each maximum's outgoing sink arc automatically has disjoint predecessors, independently of choices elsewhere.

### 2.3. PROVED · At three with no five-clique, alternation needs no hypothesis

Assume balance, saturation and primeness. For a maximum \(c\) and \(b\to c\) put \(U=O_b\cap O_c,\ V=I_b\cap I_c,\ u=p(U),\ v=p(V),\ \Delta=(M-p_b)/3\), and \(e=p(F_c\setminus I_b)=v-\Delta\).

**Theorem 2.** The classification of T40 §2.2 (singleton or \(C_{3d+1}^{1,\ldots,d},\ d\le3\)) holds if at every such pair \(u\le e\) and every nonempty \(V\) has a source. In particular no assumption on alternating classes is needed. The reverse test holds independently.

**Proof.** The first inequality is exactly \(D_{bc}\le M-p_b\) in T40. The retained arcs from sources of \(V\) give T40 (6) in a nonsingleton source component, including uniform incidence outside \(T=I_c\). In the square case write the retained cycle as \(a_0,\ldots,a_3\) in interval order. Suppose \(y\in T\) hits two opposite sites and misses the others. Saturation at a missed site requires \(a_j\to x\to y\). The intermediary cannot be on the cycle since no site sends to \(y\). If outside \(T\), it receives from the whole cycle by uniform incidence, giving a triangle through a hit site. Inside \(T\) it receives from some site, so by the word analysis of T40 §2.2 it receives from two consecutive sites or all four. Again one is hit by \(y\), impossible. This removes the only remaining use of acyclicity in that proof. The mixed-class and spanning-cycle steps there now apply unchanged.

**PROVED · Restrictions on both exceptions.** When the corresponding set is nonempty,
\[
 3v-2u\ge 2M-p_b\quad(U\ne\varnothing),\qquad
 3u-2v\ge 2p_b-M\quad(V\ne\varnothing).                         \tag{8}
\]
Each is strict if its indicated set is nonsingleton. For \(z\in U\), all exits lie in \(O_c\cup(F_c\setminus I_b)\), so its internal score is at least \(M+3(u-e)\). For \(a\in V\), predecessors lie in \(I_b\cup(F_b\setminus O_c)\). Their available mass outside \(V\) is at most \((1-M)/3+2\Delta+u-v\). Thus its reverse internal score is at least \(2p_b-M+3(v-u)\). Both sets are triangle-free by adjoining \(b,c\). Weak equality forces all available external incidences, contradicting primeness for a nonsingleton. This proves (8). If \(u>e\), necessarily \(u>M,\ 3e>M+2u\), and \(U\) has no sink. If \(u=0\) and \(V\) is sourceless and nonempty, \(2(p_b+v)<M\). When both masses are positive,
\[
                     5v\ge4M+p_b,\qquad 5u\ge M+4p_b ,
\]
both strict if either common set is nonsingleton. **OPEN** whether the remaining alternatives are realizable.

## 3. PROVED / OPEN · Branch 2

Assume the first clipped failure has order \(n=n_V<n_{\rm CH}\). At threshold one use T40 §3's minimizer maximizing contacts. Write
\[
 t>0,\quad y=(\mathbf1-At)_+,\quad s=(At-\mathbf1)_+,\quad E=\{s_i=0\},
 \quad Y=\sum y_i=1-\delta,\quad b=\sum t_i-1,\quad U_s=\sum s_i .
\]
Use \(v_i=|I_i|\), \(D,d_0\) for maximum and minimum outdegree. The inputs from T35, T38 and T40 are \(0<t_i<1,\ 1/2<b=O_q(1),\ 0<\delta=O_q(1/n)\) and
\[
 Ft=mA^Ty,\quad t_i+(A^T(t+my))_i=b+y_i-s_i,\quad
 1+mY-b^2+2t^Ts=\sum_i(k^2y_i^2-(t_i-y_i)^2).                 \tag{9}
\]
In particular \(t_i+my_i\le b+Y/d_0\). For constant outdegree \(d\),
\((N-d)b=(1+mY)d+\delta+U_s,\ N\ge qd\).

### 3.1. PROVED · A packing on the leader's exits

Set \(p=y/Y,\ a=\max p_i\). For every positive-price \(i\), with \(P_i=p(I_i)\),
\[
 \begin{cases}
 mP_i\ge1-p_j,&j\text{ a sink of }O_i,\\
 (qm-1)P_i\ge q-2+2p_i,&O_i\text{ sinkless}.
 \end{cases}                                                    \tag{10}
\]
For a sink use \(1-y_j\le t(O_j)\le t(F_i)\). Otherwise choose a probability \(\eta\) with \(B[O_i]^T\eta\le\mathbf1\) by weighted CH. Every coordinate is at most \(1/q\) since each tail has an internal exit. Average \(1-y_j\le mY P_i+t(O_j\cap O_i)\) and multiply by \(q\). This gives
\(q\le qmYP_i+1-Yp_i+Y(1-P_i-p_i)\), proving (10). A source of **any** set of priced vertices charges the complement of that set.

**Theorem 3.** At three
\[
 b>Y(13/8-1/d_0),\qquad
 \limsup N/d\le45/13<3.462\quad(d\to\infty,\ U_s=o(d)).          \tag{11}
\]
For arbitrary slack \(U_s>(N-d)Y(13/8-1/d)-(1+3Y)d-\delta\).

**Proof.** Suppose \(b/Y+1/d_0\le B_*=13/8\). Then \(a\le B_*/3\). Write \(u=1-a\), let \(v,c\) be the second and third prices and \(r=u-v-c\). By the proof of T40 (11), \(v\le 2u/3\). Indeed a violation implies \(a>1/3,\ u-v<2/9\), and a common exit would give \(3(1-u+v)\le B_*+u-v\). With disjoint exits, an adjacent pair forces \(3(u-v)\ge1-a\) by the sink case. For a gap the largest row's exits give \(3(u-v)\ge(2+a)/3\) by internal CH as in T40. Neither is possible.

The top three positive labels have a source by girth, using all positive labels if fewer. Equation (10) forces a positive tail, and either \(r\ge u/3\) or \(8r\ge1+2c\). Consequently
\[
 c\le\min\{v,\max(2u/3-v,\ 4(u-v-1/8)/5)\}.
\]
This gives the following contradiction to (9) and the arc cap,
\[
 4-B_*^2<4\sum p_i^2-(4a-B_*)_+^2
 \le4\big(a^2+v^2+c(u-v)\big)-(4a-B_*)_+^2<4-B_*^2 .
\]
For reproducibility, here is an exact quadratic procedure for the last strict sign. For each of the two affine bounds \(L\) in the maximum replace \(c\) by \(\min(v,L)\). Up to \(v=L\) the expression is increasing in \(v\), afterwards convex. Hence test \(v=0,\min(a,2u/3)\), and the crossings \(u/3,4(u-1/8)/9\) when admissible, using the respective \(L\). Split at \(a=B_*/4\) and the intersections of these lines in \(0\le a\le B_*/3\). On each subinterval the upper bound minus \(4-B_*^2\) is quadratic. The lab evaluates endpoints and interior stationary points over the rationals. This is an exact sign proof on the continuum. The outregular claims follow by (9).

### 3.2. PROVED · Moving the threshold on the negative ordinary face

Let \(S_0=-\delta_0<0\) and use the ordinary stationary column \(t_0>0,\ r=\mathbf1-At_0,\ b_0=\sum t_{0i}-1,\ R=\sum (r_i)_-\). By T40 §3.2, \(Ft_0=mA^Tr,\ \sum r_i=1-\delta_0,\ \|r_-\|^2\le\delta-\delta_0,\ R=O_q(1)\). For outregular sequences \(d\to\infty\) take a limit \(L=N/d\), finite by T35 (21). Put \(b_L=k^2/(L-1)\). Then
\[
 \boxed{\quad\limsup R\le \widehat R_L=
 \frac{b_LL}{2(L-1)(1+\sqrt{L-1})}.\quad}                       \tag{12}
\]
In particular at three **\(\limsup N/d<9/2\)** without a slack assumption.

**Proof.** Erase label \(i\) and lower threshold one by \(\lambda t_{0i}\), \(\lambda=\sqrt{v_i/N}\). This is feasible eventually, since \(v_i\le N-d\) and \(t_{0i}\le1+\|r_-\|\) by any incoming arc. Write \(a=t_{0i}\) and \(R_i=\sum_{j\ne i,\ j\not\to i}(r_j)_-\). Ordinary linear terms in \(a\) cancel by stationarity. Clipping saves at least \(\sum_{j\ne i,\ j\not\to i,\ r_j<0}((r_j)_-+\lambda a)^2\ge4\lambda aR_i\). Thus
\[
 4\lambda aR_i\le a^2(v_i-2\lambda v_i+(n-2)\lambda^2)
                   +2\lambda a(\delta_0+r_i)-\delta_0-r_i^2 .
\]
Increase \(n-2\) to \(N\), divide by \(2\lambda a\), and put \(x_i=v_i/N\). This yields
\[
 (2R_i-\delta_0-r_i)_+(1+1/\sqrt{x_i})\le Na(1-x_i).
\]
Sum, using \(\sum v_i t_{0i}=N+\delta_0,\ \sum R_i=(N-d)R,\ \sum R_i x_i\le Rnd/N\). More explicitly take the nonnegative part of the tangent to \(1+x^{-1/2}\) at \(nd/[N(N-d)]\). It is a bounded minorant along this sequence. The cost of dropping the \(\delta_0+r_i\) is at most \(O_q(1)\) for fixed \(L\) since \(n\delta_0+\sum |r_i|=O_q(1)\). The negative tangent slope now gives
\[
 2(N-d)R(1+\sqrt{N(N-d)/(nd)})\le Nb_0+O_q(1).
\]
This proves (12). T40 (15), whose proof only needs an upper bound on \(R\), requires
\[
 k^2-b_L^2\le2(1+m-\sqrt{m^2+m})(1+\widehat R_L)(b_L+m\widehat R_L).
\]
At \(q=3,L=9/2\), \(b_L=8/7,\ \widehat R_L<13/50,\ 2(4-\sqrt{12})<27/25\). Even those upper bounds fail. The right decreases and the left increases thereafter.

**BARRIER · The two inverse growth tests are linked.** With \(G_E=F/m+A_{E,:}^TA_{E,:}\succ0,\ D_s=A_{E^c,:}\), one has exactly
\[
 D_s^T\mathbf1=(N-d)\mathbf1+G_E((md-1)t-m\mathbf1).            \tag{13}
\]
Use \(G_Et=A_{E,:}^T\mathbf1\) and \(mG_E\mathbf1=(N-d)\mathbf1-v+mdG_Et\). In the inverse norm the correction is \(O_q(n^{3/2})\) from crude bounds, and in fact \(O_q(n)\). Indeed \(G_E[dt-\mathbf1]=F[dt-\mathbf1]/m+\sum_E(d(1-y_i)-d)^2=O_q(n^2)\) by the mass bound and \(\|y\|\le1\), and \(G_E[t]\le |E|\). Thus in dense sequences the two large-norm requirements of T40 (16) are equivalent by the triangle inequality. If \(U_s=\Omega(n)\) on this face, the actual direction \(t-t_0\) has sum \(\Omega(1)\) but \(G_E[t-t_0]\le\delta-\delta_0=O_q(1/n)\). **OPEN** whether that is impossible. Counting the inverse requirements as independent restrictions would overstate their force.

### 3.3. PROVED · Forced return paths in every superlinear sequence

Here no regularity is used. Let \(L=n/D\to\infty,\ \tau=L^{-1/2},\ R=\{z:v_z\ge(1-\tau)n\}\). T40 (18)–(19) give \(t(V\setminus R)=O_q(L^{-1/2})\), and a set of at least \(3n/4\) rows \(u\) missing at most \(\varepsilon=O_q(1/L)\) in \(t\)-mass. These rows have **zero** \(y_u\), so a lower bound by \(m y(U)\) on the price of gaps at their common targets by itself gives nothing. Use predecessors twice instead.

Fix any such \(u\), and **any** \(j\to u\) with \(y_j>0\), which exists by \(t(F_u)=m y(I_u)>0\) (a gap-free label would contradict the first-failure gap property of T35). Let \(C_1=\{r\in I_j:y_r>0\}\). Then
\[
 t(C_1)\le\varepsilon,\qquad m y(C_1)\ge b-\varepsilon,\qquad
                         \|y_{C_1}\|^2\le2\varepsilon .           \tag{14}
\]
Use triangle exclusion and \(O_u\subseteq O_j\cup F_j\), and apply proper clipped validity to the complement at threshold \(1-t(C_1)\), as in T40 (19). This square estimate works for any proper removed set of mass at most \(\varepsilon\).

**Theorem 4.** At three, for each such \(u,j\) there are \(\Omega(L)\) different priced \(r\to j\), together carrying \(\Omega(1)\) price, each with
\[
 t(O_u\cap R\cap I_r)\ge 1/26,\qquad t(O_u\cap R\cap O_r)\ge1-o(1). \tag{15}
\]
In particular \(u\to z\to r\to j\to u\) is forced through the almost-universal set, with a positive mass of choices for \(z\). The \(r\)'s can simultaneously be required to have \(\Omega(L^2)\) incoming arcs each from the **same** set of \(O_q(D)\) rows with \(s<\varepsilon\) (enlarge \(\varepsilon\) by a constant factor if necessary).

**Proof.** For any nonempty \(C'\subseteq C_1\) choose a probability \(\eta\) on it with \(B[C']\eta\le\mathbf1\) by reverse CH. Averaging gives \(\sum_{r\in C'}\eta_r y(I_r\cap C')\le y(C')/q\). Thus some \(r\) has, by (9),
\[
 t(I_r)\ge b-\varepsilon-mY+(mk/q)y(C').
\]
At three with \(C'=C_1\) the right side is at least \(5b/3-3-o(1)\ge1/13-o(1)\) by T40 §3.4. Even after removing all rows satisfying the first part of (15), if their price were below \(1/100\) the remaining set would still give a qualifying row, since the loss is at most \(2/100\) plus \(o(1)\) for restricting to \(R\cap O_u\). The other bound follows from \(t(O_r)=1-y_r\) and (14). Among qualifying rows remove those with \(y_r/t_r<L/C\) for a sufficiently large fixed \(C\). Their total price is at most \(L\varepsilon/C\). The rest have order \(\Omega(L)\) by (14) and Cauchy. T35 (15) gives \(y_r^2\le\sum_{i\to r}(t_r-s_i)_+^2\), proving the incoming degree requirement. The number of rows with \(s<\varepsilon\) is \(O_q(D)\) by T35 (18).

**PROVED · Longer girth.** In the same setting let \(C_a\) now denote the positive-price labels reaching \(u\) within distance \(a\), \(1\le a\le q-1\), including all such labels. They miss \(O_u\) by girth, so (14)'s square estimate holds throughout. For \(a\le q-2\), all predecessors of a member of \(C_a\) miss \(O_u\) in the sense of lying outside that set. Thus \(m y(I_r)\ge b-2\varepsilon\) there. Averaging as above on \(C_a\) gives
\[
 y(C_{a+1})\ge(k/q)y(C_a)+(b-2\varepsilon)/m .
\]
With \(c_q=q(1-(k/q)^{q-2})/m\) this gives \(y(C_{q-1})\ge c_q b-o(1)\). In (9) the diffuse part contributes \(o(1)\) to the sum of squares, so
\[
 \liminf b\ge\frac{2k^2 c_q}{1+k^2 c_q^2},\qquad \limsup b\le1/c_q .
\]
The first inequality follows from \(k^2-b^2\le k^2(1-c_q b)^2+o(1)\) and \(b>1/2\).

**BARRIER / OPEN.** These are structural requirements for superlinear failure. The order bound in general remains \(O_q(D^{3/2})\). The dense window and exclusion of all linear slack also remain open.

## 4. PROVED / BARRIER · Branch 1 without a universal game assumption

In the equal-order branch all proper deletions satisfy both clipped tests. Write
\[
 G=\begin{pmatrix}A-C&kA\\kA^T&A^T-C\end{pmatrix},\
 (s,s')=G(t,z),\quad u=t+kz,\quad v=z+kt,\quad \mathcal R=u^Ts+v^Ts'.
\]
Throughout this section game inputs are nonnegative. With \(H_0(a,b)=a^2-(a-b)_+^2\), T40 (25) asserts that
\[
 \mathcal A=2(n-2)\mathcal R+
 m\sum_{i\ne j}\{H_0(t_j,s_j+t_i-A_{ji}u_i)+
                 H_0(z_j,s'_j+z_i-A_{ij}v_i)\}\le0.              \tag{16}
\]

### 4.1. PROVED · An exact loss budget and an increasing margin test

Write \(d_i=|O_i|,\ v_i^-=|I_i|\). On binary graphs let
\[
 L=\sum_i[(N-v_i^-)t_i^2+v_i^- k^2 z_i^2+(N-d_i)z_i^2+d_i k^2t_i^2].
\]
For fractional data use the sum of squares of \(t_i-A_{ji}u_i,\ z_i-A_{ij}v_i\) over \(i\ne j\) instead. Write \(J_+\) for the sum of squares of the positive parts of the second argument minus the first argument of \(H_0\) in (16). Then
\[
 L\ge J_++2(n-2)(t^Ts+z^Ts'+\mathcal R/m)
                   -(n-3)(\|s\|^2+\|s'\|^2).                    \tag{17}
\]
Indeed \(H_0(a,b)=2ab-b^2+(b-a)_+^2\). At each fixed \(j\) the shifts sum to \(-s_j,-s'_j\), giving (17) exactly.

Let \(P_{t,z}(\eta)\) be (16)'s left side replacing **all** scores \(s,s'\) by \(\eta\mathbf1\), including the pairing. It is strictly increasing for nonzero input, by monotonicity of \(H_0\) and the linear term. Its unique root is an explicit piecewise quadratic ceiling on every common score lower bound. In particular a strict witness of margin \(\eta>0\) requires
\[
 2(n-2)q\eta\sum_i(t_i+z_i)\le
 m\sum_{i\ne j}\big[
 A_{ji}(2t_j(kz_i-\eta)_++(kz_i-\eta)_+^2)
 +A_{ij}(2z_j(kt_i-\eta)_++(kt_i-\eta)_+^2)\big] .              \tag{18}
\]
Here we dropped all positive corrections and used binary incidence. The undropped root test is stronger. No strict game conjecture is being invoked.

For the positive-inverse case let \(H=K^{-1},\ e=(1+\mathbf1^TH\mathbf1)^{-1},\ p=eH\mathbf1,\ \lambda=eH^T\mathbf1,\ P=1-e,\ \Delta=p-\lambda,\ D=\|\Delta\|_1/2\). Then \(Bp=B^T\lambda=\mathbf1\) and both masses are \(P\). For T38 (31) use \(t=\lambda-d,\ z=p+d,\ R=\Delta-hd,\ \sigma=\sum d\). The scores are
\[
 U-(I+A)R,\quad V+(I+A^T)R,\qquad
 U=(e+\sigma)\mathbf1-kd,\quad V=(e-\sigma)\mathbf1+kd.
\]
In particular let \(L_0(a)\) be the smaller of the two sums of \(\min(a,\lambda_i,\Delta_i/h)\) on positive discrepancy and \(\min(a,p_i,-\Delta_i/h)\) on negative discrepancy. Fill both sides to this sum with signed corrections of the respective signs. The unconditional exclusion reads
\[
              P_{\lambda-d,p+d}(e-D+hL_0(a)-ka)\le0              \tag{19}
\]
for **each** fill, including zero. Indeed both scores dominate the argument. T38's strict positivity test by itself only guarantees a game. Here a positive floor must fit under the root. Likewise when \(G^{-1}\mathbf1\ge0\), use (16) with constant score one, with no floor loss.

**PROVED · Quantitative transport.** More generally use A41 §6.4's corrected inputs with scores \(U-(I+A)R,V+(I+A^T)R\), \(U,V\ge a\mathbf1\), and transport \(R=\pi\mathbf1-\pi^T\mathbf1,\ \pi\ge0\). Write \(T\) for its cost at A39 (22)'s distances \(0,1,2-1/q,2\). Let \(\gamma\) be the best minimum score on inputs of combined mass one. When \(a>T/k\),
\[
 \gamma\ge\frac{a-T/k}{\sum(t_i+z_i)+2T/k}>0.                    \tag{20}
\]
Indeed minimax gives a probability pair \(x,y\) with \(G^T(x,y)\le\gamma\mathbf1\). Put \(X=\sum x_i,\ Y=\sum y_i,\ A_i^*=x_i+x(I_i), B_i^*=y_i+y(O_i)\). The two rows give \(A_i^*+ky(O_i)\le X+\gamma,\ B_i^*+kx(I_i)\le Y+\gamma\). With no sources or sinks the individual masses and corresponding neighborhood masses are bounded by \((Y+\gamma)/k,(X+\gamma)/k\), respectively. Thus \(k[(A_i^*-B_i^*)-(A_j^*-B_j^*)]\) is bounded by the A39 cost times \(1+2\gamma\). On an arc cancel \(x_i,y_j\), on a two-step path use \(q(x_i+y_j)\le1+2\gamma\) at its middle vertex, otherwise sum the four bounds. Pairing the scores proves (20). In particular insert \(a=e,\ T=2D-W_1-W_2/q\) from A39. At an optimal unit input (16) and (18) must now hold with at least the floor (20). Equivalently minimize \(P_{t,z}\) at that floor over the polytope of unit pairs attaining at least the floor, requiring a nonpositive minimum. This distinction avoids assigning the guaranteed margin to a particular transport input.

### 4.2. PROVED · Inverse-weighted deletion bound

A second aggregate reoptimizes the thresholds before adding the inequalities. For \(g=B^Tp-\mathbf1,\ \delta_p=e(1+qP/h),\ V_i=\sum_j A_{ji},\ V_i^{(2)}=\sum_j A_{ji}^2\) put
\[
 a_i=(qV_i-1)p_i-e,\qquad \rho_i=a_i/(n-2),\qquad
 J_i=\sum_{j\ne i}(\rho_i-p_j-qA_{ji}p_i)_+^2.
\]
Then
\[
 \delta_p\sum_i1/p_i+NP+
 \sum_i\frac{(a_i-(n-2)p_i)^2}{(n-2)p_i}+\sum_i J_i/p_i
 \le q^2\sum_i V_i^{(2)}p_i+\frac{2}{h}(nqe+k\sum_i g_i).       \tag{21}
\]
This holds also for the transpose with \(\lambda\). Indeed the threshold excess at \(p,1\) in original units is \(-\delta_p\), with half gradient \(-(qe\mathbf1+kg)/h\) in the input. Delete \(i\) and its row and lower the threshold by \(\rho_i\), the optimal ordinary shift. This is feasible since each remaining unshifted residual is at most one and their sum is \(1+a_i\). Expansion and actual clipping give
\[
 \delta_p+p_i^2-2(qe+kg_i)p_i/h+a_i^2/(n-2)+J_i
                                      \le q^2 V_i^{(2)}p_i^2 .
\]
Divide by \(p_i\), sum and use \(\sum a_i=(n-2)P\). This is a two-orientation necessary test, independent of the existence of a game.

In particular \(\sum g_i=q\sum d_i\Delta_i\le qND\) on binary graphs, and the reverse sum is \(-q\sum v_i^-\Delta_i\). Also \(\sum V_i^{(2)}p_i\le(n-P)/q\). By Cauchy (21) first gives \(e=O_q(1/n)\), then
\[
 ne\le h/2+\min\{qD,\ k(k/q)^h-1\}+o_q(1).                    \tag{22}
\]
For the second term use A41 (16)'s \(g_i\le k(k/q)^h-1-qe-(k-(k/q)^h)p_i\). The coefficient of \(ne\) after division by \(n\) tends to \(1+q/h=2k/h\). This coefficient statement uses the Cauchy lower bound \(\sum1/p_i\ge n^2/P\).

**PROVED · A stronger absolute bound.** Put \(G_*=k(k/q)^h-1,\ A_*=h/2,\ C_p=P\sum_i(1/p_i)/n^2-1\). Then
\[
 \boxed{\quad ne\le \tfrac12(A_*+\sqrt{A_*^2+G_*})+o_q(1).\quad} \tag{22a}
\]
Indeed \(p^Tg=0,\ -1\le g_i\le G_*\), so \(\sum p_i g_i^2\le P G_*\) by expanding \((g_i+1)(G_*-g_i)\). Consequently
\[
 \left(\tfrac1n\sum g_i\right)^2
 =\left(\sum p_i g_i(1/(np_i)-1/P)\right)^2\le G_* C_p .
\]
Divide (21) by \(n\) retaining the reciprocal sum. Its coefficient on \(ne(1+C_p)\) is \(1/P+q/h\ge2k/h\), so \(ne(1+C_p)\le A_*+\sqrt{G_*C_p}+O_q(1/n)\). Maximizing the ratio gives (22a), equivalently by completing the square in \(\sqrt{C_p}\). The same calculation applies to the reverse law. At three this yields \(\limsup ne\le(3+\sqrt{21})/12<0.632\), and (22) gives \(1/2\) for \(D=o(1)\).

**KILLED / BARRIER · Controls.** At three put weight \(71/100\) on the steps \(1,2,4\) modulo seven. This is oriented and has \(H>0\), with triangles. The two all-one blocks have score \(39/100\). The aggregate (16) divided by \(2n\) is \(6129/2500>0\), so proper validity fails even using the aggregate. In contrast the oriented six-label A39 control and both positive-inverse corrections of T38 §5 survive (16) on the particular inputs checked in the lab. This says nothing about every input on the two correction controls. The three tests are the inverse unit output, swapped input and signed correction \(d=\Delta/h\) clipped to \([-p,\lambda]\) coordinatewise (still centered on these data). The lab uses the actual fractional losses and checks the deletion expansions. Both weighted excesses in (21) are positive on the three surviving controls and negative on the seven-label control. **OPEN** whether every legal Branch 1 candidate violates one of these necessary conditions.

## 5. PROVED / BARRIER · Legal two-cap geometry

Use \(W=\sum w_i,\ 0\le b\le W,\ w\ge0,\ 0<c<1,\ r=b\mathbf1-Aw,\ M=mc,\ \gamma=1+M,\ \delta=1-c,\ D=F+\delta I\), and
\[
 \Phi_c=\|r_+\|^2-\|(r-cw)_+\|^2+D[w]/m-cb^2.
\]
A first zero means minimum order, then least parameter, maximizing contacts. By T38 §4 and T40 §5, \(n_\Phi\le n_V\le n_{\rm CH}\), the graph is strong and saturated, \(w>0,\ 0<b<W\). Let
\[
 s=(-r)_+,\quad t=(r-cw)_+,\quad l=(r+s-t)/c,\quad
 d=w-l,\quad z=\gamma l+d,\quad b'=W-b .
\]
The sets \(S,T\) of positive \(s,t\) and \(E=(S\cup T)^c\) satisfy
\[
 \sum l=b,\quad Dw=M(A^Tl-t),\quad
 b'\mathbf1-A^Tz=cd+s-\gamma t,\quad Dz=M(Ad-s).                \tag{23}
\]
In particular both positive supports of \(l,d\) contain cycles. Each vertex receives from the first support and sends to the second.

### 5.1. PROVED · Theorem 5, at least \(q\) contacts

T40 Theorem 5 gives \(|E|\ge q-1\). At equality the contacts form a directed path \(a=e_1,\ldots,e_{q-1}=b_0\). The disjoint sets \(X=O_{b_0},Y=I_a\) are transitive cliques, and arcs leaving \(X\) or entering \(Y\) across their boundaries are crossings \(x\to y,\ x\in X,\ y\in Y\). Every such crossing completes an induced \((q+1)\)-cycle with the path. The cycle has no chord by girth.

Use the positive semidefinite form of T40 §5.2,
\[
 Q(v,\rho)=D[v]+m\|(\rho\mathbf1-Av)_E\|^2+
 2M v_T^T(\rho\mathbf1-Av)_T-Mc\|v_T\|^2-M\rho^2 .
\]
For a crossing put \(\rho=1,\ v_a=v_y=-(q-2)\), give the other cycle labels value one and all outsiders zero. Then \(A_Ev=\mathbf1\), and \((J-A-A^T)[v]=-(q-1)(q-3)\) by summing consecutive products. The only possibly positive term remaining is
\[
             2M(q-1)([x\in T]-(q-2)[y\in T]).
\]
Since \(-c\|v\|^2-M<0\), every crossing must have \(x\in T,\ y\in S\). Neither support in (23) can use a crossing, since \(d_x=l_y=0\). A directed cycle avoiding crossings avoids both cliques by transitivity and their boundary descriptions.

It remains to exclude cycles on the contacts and the other labels. Each other label \(z_0\) has a contact predecessor and a contact successor by the empty-signature conclusion in T40 Theorem 5. All predecessor indices precede all successor indices by girth. The largest successor index minus the smallest predecessor index is at most two, since a larger span would shorten the \((q+1)\)-cycle. In a span of two the middle contact must be adjacent to \(z_0\), since otherwise the two have identical contact predecessor signatures and are a gap, forbidden by T40 (29). Thus \(z_0\) occupies a unique position \(i\) with \(e_i\to z_0\to e_{i+1}\). Its only possible extra contact is a predecessor \(e_{i-1}\) or successor \(e_{i+2}\), never both. Between positions every arc goes forward, since going backward closes a walk of length at most \(q\) along the path. The same ordering holds relative to the contacts themselves. Within a position, labels with no extra predecessor form a transitive clique by their equal incoming signatures, and the rest form one by their equal outgoing signatures. A shortest cycle is chordless, hence has length at most four inside two cliques. This is impossible at \(q\ge4\). At three there is only one position with no extra contact possible, a single clique. This contradicts (23), proving
\[
                              |E|\ge q .                         \tag{24}
\]

### 5.2. PROVED · A strict improvement of the error tests

In the order gap \(n_\Phi<n_V\) put \(R=E\cup T\). For \(\beta\ge0,\ 0\le a\le b\) one has
\[
\begin{aligned}
 \|(t-A\beta-a\mathbf1)_R\|^2+F[\beta]/m
 \ \ge{}&2c\,t^T\beta+\delta(\|w\|^2+2w^T\beta)/m
             +(a-\delta b)^2+c\delta b^2\\
          &+\|(A\beta+a\mathbf1-cl-t)_{R,+}\|^2 .               \tag{25}
\end{aligned}
\]
Apply clipped validity to \(w+\beta,b-a\), where rows in \(S\) remain clipped to zero. Expand the other squares retaining the subtracted negative parts. The constant term uses \(\Phi_c=0\), and \(Fw/m=c(A^Tl-t)-\delta w/m\) cancels the \(l\)-cross term. The reverse uses \(A^T,z,b',d,s,E\cup S\). In particular for \(a=0,\ \beta=\tau e_j\), dropping only the last square and optimizing the ray gives
\[
 \|t\|^2\ge\delta(b^2+\|w\|^2/m)+
 \max_j\frac{((A^Tt)_j+ct_j+\delta w_j/m)^2}{|I_j\cap R|}.       \tag{26}
\]
Every denominator is positive by (23). This gives a strictly positive addition in both orientations, and holds with the corresponding quadratic denominator for every nonnegative ray. In particular a clique-supported ray pays no gap cost.

### 5.3. PROVED · Two support tests and a compression theorem

With maximum out- and indegrees \(\Delta_+,\Delta_-\), define \(H_0=n-c-\Delta_+-\Delta_-\). If \(H_0>0\), summation of (23) gives
\[
 H_0 W\le M(\Delta_+ b-\sum t),\qquad
 H_0(W+Mb)\le M(\Delta_-(W-b)-\sum s).
\]
Eliminate \(b/W\) to get
\[
 (n-c-\Delta_+)(n-c-\Delta_-)\le\gamma\Delta_+\Delta_- .       \tag{27}
\]
In particular \(n\ge q\max(\Delta_+,\Delta_-)+1\) is impossible at onset, since \(\gamma<k^2\).

A linear test uses \(R_0=\left(\begin{smallmatrix}kI&I\\I&kI\end{smallmatrix}\right)\). Then
\[
 R_0G=\begin{pmatrix}-kF&mA-F\\mA^T-F&-kF\end{pmatrix},\qquad
                         R_0G(l,d/k)>0 .                         \tag{28}
\]
Indeed \(MAd=\gamma Dl+Dd+Ms,\ MA^Tl=Dl+Dd+Mt\), and \(D=F+\delta I,\ w>0\) give strictness in each block. A nonzero nonnegative dual with nonpositive image under this symmetric matrix excludes a first zero on that support.

**KILLED · Universal availability of this last dual.** On A39's legal ramp at three (two cyclic squares \(c_i,t_i\), plus \(c_0\to t_0,\ t_0\to c_1,c_2,\ t_1\to c_1,c_2,c_3,\ t_2,t_3\to c_0,c_1,c_3\)), (28) has a strict input
\[
 (0,0,0,0,4512,3072,2592,5376\,;\,4008,2856,2280,6696,0,0,0,0).
\]
Its minimum output is 144. This only defeats a linear relaxation.

**PROVED · Compression.** Validity means \(\Phi_1\ge0\) throughout the domain. This is equivalent to strict positivity for all \(0<c<1\) on nonzero inputs since \(\Phi_c/c\) is strictly decreasing by T38 §4 (the clipped difference divided by \(c\) is nonincreasing by concavity in \(c\)). Increasing an arc rate decreases or preserves the value since the clipped difference is nondecreasing in the residual. Hence any fractional onset forces **strict** failure at \(c=1\) on its binary support. All results proving validity on a support automatically cover its fractional thinnings.

In a minimal induced binary failure there is no proper nonsingleton set \(J_0\) whose members have identical external predecessors. To see this, take a strict failure at one and merge the mass \(u=w(J_0)\) into a member with largest exterior exit mass \(h_0\). Exterior residuals are unchanged, and exterior gap terms do not increase since exterior predecessors are common. Write \(\psi(v,r)=r_+^2-(r-v)_+^2\). For the internal cost use the smaller common threshold \(a=b-h_0\). When \(0\le a\le u\), internal validity gives cost at least \(a^2=\psi(u,a)\), including the internal gap term. For \(a<0\) use nonnegativity. For \(a>u\) expansion gives \(\psi(u,a)+(1+1/m)F[w_{J_0}]\). Thus merging retains a strict failure on fewer labels, impossible. The same argument proves closure under complete substitutions of valid graphs into valid graphs by merging one cell at a time. All these uses allow zero masses since a zero row cancels.

**PROVED · All round graphs and their substitutions.** Suppose the graph has a cyclic order in which exits and predecessors are consecutive intervals immediately following and preceding each label respectively. A minimal induced failure inherits the order. Taking its first parameter gives (23) by the same compactness and stationarity argument, since every proper support is valid. In particular each consecutive pair \(i,j\) satisfies \(i\to j\). Now \(I_j\setminus\{i\}\subseteq I_i\), strictly by compression for the pair. Hence indegrees are nonincreasing around the order, so constant \(d\). This gives the interval with steps \(1,\ldots,d\), where girth forces \(n\ge qd+1\) (otherwise express \(n\) as at most \(q\) positive steps). Equation (27) rules this out. This proves both cap and clipped validity on these graphs and their complete substitutions by valid cells, including all fractional thinnings. For clipped validity at \(b>W\), use T40 §5.1's Cauchy argument or compare to binary support.

**OPEN · Fractional onset under girth.** The monotonicity reduction is one-way for nonzero errors. The finite test below checks all thresholds at each sampled column. It does not show that a global first zero with errors is impossible.


## 6. PROVED for the checked data / BARRIER for inference

Run from this directory with

```bash
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn42_uhp_datg_lab.py
```

The script is standalone. It uses integer arrays with small bounded entries for graphs and box data, unbounded integers for flows, and rational and symbolic algebra for the continuous sign tests and controls. It does not call an optimizer using floating-point tolerances.

* **Relay.** For \(p=v/d,\ d=\min(Bv)_i,\ M_{ij}=3L_{ij}v_j\), each row has total \(d\). With lower bound zero or \(A_{ij}\), upper bound \(B_{ij}v_j\), fill the cut first in each row. This maximizes \((M\mathbf1_X)_i\) and therefore minimizes the numerator
\[
 (3\sum v_i-d)v(X)-\sum_i(1+[i\in X])v_i(M\mathbf1_X)_i=3d^2C(X).
\]
For each realized matrix minimize again over all cuts by T40 §1.2's integer flow reduction, verifying a matching flow and cut. On the interval substitutions, Mirror14, Relax14 and the ten-label control the 448 realized minima were zero. The positive-floor checks and the exact special controls recorded 282 occurrences of marked sinkless rows, counting repeats. The lab verifies the old debt identity, (1)–(3) on the indicated blocks, a fractional square allocation and an explicit exterior split. The zero-floor optima need not preserve every arc.
* **Tight laws.** The seeded search deletes and adds arcs with clique and girth filters, then requires actual saturation. Of 71 distinct labeled saturated inputs keyed by cutoff, 53 passed the module test. The 106 orientation solves gave six positive tight laws, all balanced intervals, checked by the last-step permutation. The inverse exists because \(B\equiv I\bmod q\). These samples cannot decide automatic balance.
* **Density and games.** The exact maximum in the last sign calculation of (11), after subtracting \(4-B_*^2\), is \(-71/8880\). The lab also checks the moving erasure, tangent, endpoint and response identities. Each aggregate game score is independently computed by deleting each label and evaluating both clipped excesses. On the three surviving controls the three signs are all negative, on the steps \(1,2,4\) control all positive. Positive transport controls with short cycles check (20) against matched primal and dual margins.
* **Two caps.** For a fixed integer column \(w\) and \(A=B_0/D_0\), put \(r=B_0w,\ h=r+D_0w,\ u=D_0 b\). The variable part of \(D_0^2\Phi_1\) is
\[
                 \sum_i[(u-r_i)_+^2-(u-h_i)_+^2]-u^2.
\]
Sweep both sets of breakpoints and the interval endpoints, testing the stationary point in each convex piece when interior. This is global in the threshold for that column. The directed-girth search at three used 192 saturated starts on the requested orders 7 through 12, 187 distinct labeled supports, with 6,912 paired binary and oriented fractional column tests. The search perturbs the weights toward smaller normalized binary values and compares both minima exactly. There was no negative minimum. At the recorded fractional minimizing threshold 3,720 tests had both strict clips. Those are **not** first zeros. The stationary expansion of (25) was also checked on T40's two-sided triangle control, outside legal girth.

**OPEN · Remaining gaps.** A negative relay cut must escape both the overlapping certificate and, for a local selector, the exterior assignment. The unbalanced prime problem and the remaining sinkless cases of §2 persist. Neither the forced return paths nor the inverse and margin tests eliminate an entire first-order branch. No general two-cap validity theorem or girth-respecting first zero with errors is established.

