# DATG v11 · What survives Wave 10

**Astra · Proof and strategy report**  
[Deterministic verifier](verify_v11_strategy.py) · [Ledger, lines 1–200](../LEADS_LEDGER.md) · [E1–E5](../neon_wave10_eqc2_ch4/report.md) · [HR-T1–T4](../neon_wave10_mavg3_pb2_ch3/report.md) · [MR-1–7](../neon_wave10_multiroots_allq/report.md) · [Abelian Theorems 1–5](../neon_wave10_abelian_l02_allq/report.md)

## Verdict

- **[PROVED]** Weighted M-EQC2 holds on **every tournament** and **every DAG**. The first proof peels a domination poset while keeping the original scores. The second splits a rank into two parts across a moving cut. It also proves M-EQC2 for a class of cyclic digraphs containing the two D21 matching obstructions.
- **[PROVED]** At every fixed \(c>1\), the universal game \(v(E+cU)\le0\) is **equivalent** to a single explicit weighted inequality. At \(c=3/2\) the exact exchange rate is five. This supplies a finite-parameter counterpart to E1.
- **[PROVED]** Arbitrary-subset deletion works for **both** PB and L16-sym in every relevant radius. Duals from proper deletions can be combined by an exact nonnegative-matrix test. The 9-vertex obstruction admits especially short certificates outside both original cones.
- **[OBSTRUCTION]** The pointwise limiting formula in HR-T1(4) gives \(-1/12\) on D21(1,4). The true limit is \(-1/36\). The useful upper bound survives. Also, for **every** \(q=mt,\ m,t\ge2\), two separately valid stages of power descent can have disjoint dual cones.
- **[PROVED]** Two all-\(q\) coefficient choices and a game splitting the radius between the two directions survive the whole D21 family. **[CONJECTURE]** Their global nonpositivity is open. The D21 calculation gives a sharp coefficient boundary within the stated family.
- **[PROVED] (computer-assisted)** The actual weighted L02 inequality holds on **all three requested asymmetric circulants** and two additional non-tight prime examples at \(q=4,5\). The proof exhausts linear cases over the entire weight cone.
- **[CONJECTURE]** Unrestricted CH(3), weighted-Eulerian CH(4), general M-EQC2, L23, and unrestricted all-\(q\) CH remain open here. The universal proofs below are paper proofs. No Lean verification is claimed.

### Conventions and audit of the inputs

Write \(A_{ij}=1\) for \(i\to j\), \(O_i,I_i\) for out- and in-neighbors, and \(H_r\) for the Boolean union of positive walks of lengths at most \(r\), omitting the diagonal. QFree(\(q\)) forbids directed cycles of length at most \(q\). All balls used on that domain have radius at most \(q\). Set
\[
U=A-A^\top,\quad E=A+A^\top-(H_2+H_2^\top)/2,\quad M(c)=E+cU,
\quad v(M)=\max_{x\in\Delta}\min_i(Mx)_i.
\]
A dual is a nonzero \(y\ge0\) with \(y^\top M\le0\). Normalize by its mass when necessary. Use \(d=Aw,\ l=A^\top w,\ t=d-l\), and \(w(S)=\sum_{i\in S}w_i\). The **slack** tested below is
\[
\mathcal S=w^\top H_2w-2\sum_i w_i\min(d_i,l_i)
          =\sum_i w_i|t_i|-w^\top Ew.
\]
Write \(P\) for arcs on no directed triangle, and \(N\) for two-step ordered pairs that are gaps in the underlying graph. Then \(w^\top Ew=w^\top(P-N)w\). The reverse of each triangle arc accounts for the cancellation.

**[PROVED] (inherited implications)** E1 converts Eulerian EQC2 to M-EQC2 on the whole oriented class by cyclic balancing. The same construction preserves a fixed higher girth if the internal block has that girth and the outer cycle is long enough. E2's deletion and bounded KKT laws, E3's TT-free, degree, transitive-action and substitution cases, and E4's tournament game are useful controls. The actual CH bridges are
\[
M(3/2)\ge I+3A-J\quad(QFree(3)),\qquad
2M(1/2)\ge I+3A+A^\top-J\quad(QFree(4)).
\]
Indeed \(H_2-A\) lies in the gaps in the first case, and is disjoint from its transpose in the second. On a balanced weight the latter gives the coefficient four. Alternatively \(I+H_2+H_2^\top\le J\) combines directly with EQC2. These give the weighted statements with the diagonal term, hence the strict unweighted thresholds by uniform weights.

**[OBSTRUCTION] (inherited)** HR-T1 and D41 constrain the skew plane, HR-T2 supplies Fisher duals under double domination, HR-T3 supplies the TT-free, transitive-action and substitution cases, and HR-T4 gives inverse positivity and signed deletion. HR-O1 separates specific cones. HR-O2 refutes three specified responses on \(C_4\), and HR-O3 refutes sink support for PB on five vertices. None classifies all dual algorithms. The ledger's 665,074 is the reported sum of 610,941 cumulative tests and 54,133 further tests on overlapping domains. Attack D itself reports 326,752. These are inherited LP counts, neither a census of distinct graphs nor reruns here. I use the positive controls and exact witnesses below.

**[OBSTRUCTION] (W26–W28)** O-B1/B2 leave \(4h\) internal arcs competing for \(3h\) strict second pairs at \(h=7,9\). O-DEL increases \(\mathcal S\) from zero by 6 on deleting a vertex and by the cycle length on deleting a cycle in \(C_5[\overline K_3]\). For the regular \(T_5\) the increases are 3 on a vertex and 2 on a triangle. O-CS/ENT count triangular path multiplicities on interval circulants, with limiting support fractions \(3/4,\sqrt e/2\) respectively. The proofs below keep the original signed scores or the actual set of cells. W27 concerns the old dual restrictions. W28 rules out the specified root counts and the normalized moment relaxation. Sections 5 and 6 keep the actual ball and weight coordinates.

## 1. Tournament scores pay for domination

### [PROVED] A. Weighted peeling with an external score

For any oriented graph put \(i\succ j\) when \(i\to j,\ O_j\subseteq O_i,\ I_i\subseteq I_j\). This is a strict partial order by the inclusions. It implies \(U_{iz}\ge U_{jz}\) for every \(z\). For **any** real constant \(a\),
\[
\boxed{\quad \sum_{i\succ j}w_iw_j\ \le\ \sum_i w_i|t_i-a|.\quad} \tag{1}
\]
Zero weights may be discarded, keeping the inherited relation. On each nonempty remaining set \(S\), keep the original \(t_i\) and put
\(f_i=\sum_{z\notin S}U_{iz}w_z-a\). This external term is isotone. Suppose first \(\sum_S w_i f_i\ge0\). Let \(B\) consist of the maximal elements of \(S\). For \(z\in S\), let \(K_z=\{u\in B:u=z\text{ or }u\succ z\}\), which is nonempty. By skew minimax on \(K_z\), choose a probability \(\alpha_z\) there with \((U\alpha_z)_u\le0\) on \(K_z\), extending by zero. For every \(u\in B\),
\[
U_{uz}\ge {\bf1}_{u\succ z}+(U\alpha_z)_u.
\]
On \(K_z\) use the chosen sign. Outside \(K_z\), every \(b\) in the support equals or dominates \(z\), so \(U_{uz}\ge U_{ub}\). Put \(m=\sum_{z\in S}w_z\alpha_z\). Summing over \(z\), then multiplying by \(m_u\) and summing over \(u\), gives
\[
\sum_{u\in B}m_u(t_u-a-w(\{z\in S:u\succ z\}))
\ge m^\top U m+m^\top f \ge \sum_{z\in S}w_z f_z\ge0.
\]
Some maximal \(u\) can therefore pay the weight of every incident remaining comparison from \(w_u|t_u-a|\). If the external sum is negative, reverse the graph and negate \(a\), obtaining a minimal element with the analogous property. Delete the paying vertex. Each comparison is paid once. This proves (1), including the stronger version with arbitrary inherited subsets and isotone external terms.

**[PROVED] Tournament conclusion.** In a tournament an arc \(i\to j\) off all triangles has both inclusions, since either failed inclusion produces \(j\to z\to i\). Thus \(P=\succ\) and \(N=0\). Take \(a=0\), giving exactly
\[
|A_{\rm noC3}|\le\sum_i|2d_i^+-(n-1)|
\]
and its weighted version. One can even take a weighted median of the scores. On the Wave 10 tournament \(C_3[C_3,TT_2,TT_3]\to\{\mathrm{sink}\}\), the three numbers are \(12,16,18\) for comparison count, original absolute imbalance, and comparison-only absolute imbalance. The proof uses the middle number throughout.

**[PROVED] Lift and its limit.** This settles weighted M-EQC2 on the entire class \(\mathcal C_{\rm DD}\), and whenever the weight of \(P\setminus{\succ}\) is at most the weight of \(N\) plus the unused budget in (1). For a general \(i\to j\) off triangles, the only failures of score monotonicity are gaps \(i\to j\to z\) or \(z\to i\to j\) at the endpoints. A single gap can witness many failures. A local injection would run into W26. Section 2 uses complete rectangles to account for this sharing.

## 2. All DAGs, with no transitive-closure loss

**[PROVED] Poset specialization.** For an unweighted poset the positive-score set is an initial set. The maximum net outward cut is \(\sum t_i^+=\frac12\sum |t_i|\), with no backward edges for this set. To see why it also realizes the maximum *directed* cut, take an optimal partition with as few violations of initiality as possible. If \(x\prec y\) has \(x\) outside and \(y\) inside, exchanging them loses no outgoing cut pairs by the nested neighborhoods and adds \(x\to y\). Thus the poset specialization recovers [Linial and Shoshani, *Every Poset has a Large Cut*](https://arxiv.org/abs/2507.12077). In a DAG \(0\to1\to2\to3\), scores have two consecutive zeros. L-DEL1 has no applicable arc, the sign change need not cross one balanced vertex, and adding the transitive closure introduces \(0\to3\) outside \(H_2\). Both degrees and the bill change.

### [PROVED] B. A rank inequality for ordered rectangles

Let \(H\subseteq\{(i,j):i<j\}\). At each \(v\) suppose there are \(k_v\) earlier indices \(X_v\) and \(k_v\) later indices \(Y_v\) with
\[
X_v\times\{v\},\quad \{v\}\times Y_v,\quad X_v\times Y_v\ \subseteq H .
\]
Then \(\boxed{|H|\ge 2\sum_v k_v}\). No restriction is imposed on overlaps between different rectangles.

**The cut invariant.** Work over the rationals. Fix vectors \(x_t,y_t\) with coordinates \(j^{t-1}\) at distinct positive labels \(j\), \(1\le t\le n\). For a set of cells \(B\), let \(Z\) run through matrices supported on \(B\). Expose in order
\[
Zx_1,\quad y_1^\top Z,\quad Zx_2,\quad y_2^\top Z,\quad\ldots,\quad Zx_n,\quad y_n^\top Z.
\]
Let \(\Gamma(B)\) be the sum of the rank increments at right tests \(Zx_t\), and \(\Phi(B)\) the sum at left tests. Every increment is monotone under adding cells. Indeed it is the dimension of the image of the next test on the common kernel of previous tests, and this image only grows. The Vandermonde basis gives \(\Gamma+\Phi=|B|\).

**Row gain.** If \(B\) contains \(X\times Y\) with \(|X|=|Y|=k\) and has an empty row \(v\), adding \(v\times Y\) increases \(\Gamma\) by at least \(k\). For \(1\le t\le k\) take \(Z=p b^\top\). Support \(p\) on \(v\) and \(t-1\) members of \(X\), killing the first \(t-1\) left tests with \(p_v\ne0\). Support \(b\) on \(t\) members of \(Y\), orthogonal to \(x_1,\ldots,x_{t-1}\) but not \(x_t\). These choices follow from the ordinary Vandermonde minors. The new image at test \(Zx_t\) has a nonzero \(v\) coordinate, impossible in the old image.

**Column gain.** Adding \(X\times v\) to an empty column increases \(\Phi\) by at least \(k\). At left test \(t\), choose \(p\) on \(t\) members of \(X\) killing \(y_1,\ldots,y_{t-1}\) but not \(y_t\), and \(b\) on \(v\) plus \(t\) members of \(Y\) killing \(x_1,\ldots,x_t\) with \(b_v\ne0\). This accounts for the right test already exposed at stage \(t\).

**Telescope.** Just before moving \(v\) across the cut, the crossing cells are \(B^-=B\cup(H\cap\{(i,v):i<v\})\), where \(B=\{(i,j)\in H:i<v<j\}\). Just after, \(B^+=B\cup(\{v\}\times H(v))\). The rectangle is in \(B\). Hence
\[
\Phi(B^-)-\Phi(B^+)
\ge k_v-\big(|H(v)|-k_v\big).
\]
Both endpoint cuts are empty. Summing proves the theorem.

**[PROVED] DAG conclusion.** Order a DAG topologically, set \(H=H_2\), and choose any \(k_v=\min(d^+(v),d^-(v))\) incoming and outgoing neighbors at each \(v\). All the required cells are present. Integer weights follow by blowing up vertices into independent sets, rational weights by scaling and real weights by continuity. At zero weights the old ball can only contain more pairs than the ball induced on the support. The argument never charges a path of length three.

### [PROVED] C. A cyclic extension and a second proof

Give each arc a positive integer length so that all one- or two-arc walks with the same ordered endpoints have equal total length. Replace \(v\) by \((v,s)\) for \(1\le s\le T\), incrementing \(s\) by the length along each arc. This is a DAG. If the maximum length is \(L\), at least \(T-2L\) interior levels retain both degrees, while each original ball pair has at most \(T\) lifts. Divide B's inequality by \(T\) and let \(T\) grow. The weighted version follows the same way. One can also discard internal arcs of disjoint Eulerian EQC2 blocks when the remaining graph is acyclic with every interblock arc forward in block order. The two ball supports are disjoint, and adding a balanced internal degree increases the minimum by exactly that degree.

For D21 with \(h>2k\), assign length \(3s+\tau_{\rm head}-\tau_{\rm tail}\) to a shift \(s\in[0,k]\), with \(\tau(E,F,L)=(0,1,2)\). Two-step shifts are uniquely determined modulo \(h\). Thus this proof handles **arbitrary weights** on both W26 blowups. In particular the half-radius bridge gives weighted-Eulerian CH(4) on every QFree(4) graph with such lengths.

**[OBSTRUCTION]** On the Mersenne graph of order \(2^{q+1}-1\) with steps \(1,2,\ldots,2^q\) **restricted to powers of two**, no such lengths exist. Sum the shortcut identities over the group to obtain \(L_{2s}=2L_s\) around a finite doubling orbit. The graph is QFree(\(q\)) since cyclic binary carries reduce any nonempty sum of at most \(q\) powers to a nonempty proper set of distinct bits. Also a single best successor cannot replace the rank invariant. In 28 nonwrapping D21 blocks of sizes \(1,2,1\) with shifts 1 and 2, \(\sum_u\max_{v\in O_u}|O_v\setminus O_u|=816<907-90\) (empty maximum zero), whereas the true second-pair count is 865.

**[PROVED] Independent Jacobian proof of B.** Let \(X,Y\) be upper triangular matrices with independent indeterminates on the diagonal and on the column arms \(X_v\times v\) and row arms \(v\times Y_v\), respectively. Vary \(P',Q'\) on the corresponding strict arms. The map
\[
(P',Q')\longmapsto P'Y+XQ'
\]
lands in \(H\). In its kernel put \(Z=X^{-1}P'=-Q'Y^{-1}\). Among all row and column indices incident to a nonzero entry of \(Z\), choose one of minimum \(k\). If it is a column \(j\), let \(I\) be its support. For any nonempty \(S\subseteq I\), the columns \(S\) of \(X\) see at least \(|S|+k_j\) rows by their diagonals and the earlier arm of the earliest element of \(S\). Outside \(X_j\) this leaves at least \(|S|\). Hall gives a full column matching there, hence full generic column rank by the distinct determinant monomials. This contradicts \(XZ=P'\). At a row use the latest element and \(ZY=-Q'\). So the map is injective.

**[PROVED] Eulerian rank-one exclusion.** In an Eulerian graph take all arms and independent generic diagonals, so \(X,Y\) are invertible even without triangularity. A rank-one \(Z=uv^\top\) would give \(I=\operatorname{supp}u,\ J=\operatorname{supp}v,\ R=\operatorname{supp}Xu,\ S=\operatorname{supp}Y^\top v\) and complete joins \(R\to J,\ I\to S\). In \(X_{V\setminus R,I}\) a full-support dependence forces fewer than \(|I|\) neighboring rows. Indeed generic rank equals matching size. If a proper column subset attained the maximum positive Hall deficiency, removing an outside column would lower the rank, impossible for a full-support dependence. Hence \(|R|>|I^-\setminus I|\), where \(I^-=\bigcup_{i\in I} I_i\). Likewise \(|S|>|J^+\setminus J|\). Eulerian balance across \(I\) gives \(|I^- \setminus I|\ge |S|\) by counting the complete outgoing join, and across \(J\) gives \(|J^+\setminus J|\ge|R|\), a contradiction.

**[OBSTRUCTION]** Arbitrary selected arms need not work in cyclic non-Eulerian graphs. Take complete consecutive joins on layers of sizes \(q,q+1,q+1,q\), with directed \((q+1)\)-cycles in the middle two layers \(I,J\). Choose all middle cross arms, all incoming arms of \(I\) and all outgoing arms of \(J\). Take nonzero \(u,v\) in the respective nullspaces of \(X_{\rm first,I}\) and \(Y_{J,\rm last}^\top\). Then \(uv^\top\) on \(I\times J\) gives a kernel, by dimension and support. **[CONJECTURE]** Full-arm injectivity on Eulerian graphs would suffice. Indeed the domain then has dimension \(2|A|\) and the codomain has dimension \(|H_2|\). For a weighted Eulerian input, restrict to the positive support, approximate within the rational kernel of \(U\) by positive rational vectors, and use balanced independent-set blowups. Girth is preserved. Returning to the original graph can only add ball pairs on that support. W04's projected generic rank and W26's local incidence relation do not establish it. The direct-arc coordinates and independent diagonals matter.

## 3. Finite skew, deletion and genuine dual construction

### [OBSTRUCTION] D. Correct the large-skew interchange before using it

Let \(P_+=\{x\in\Delta:Ux\ge0\}\). On D21(1,4) the strictly positive uniform vector belongs to \(\ker U\), so every \(x\in P_+\) satisfies \(Ux=0\). Averaging over the four shifts forces the three type masses to be equal, by the three-by-three cyclic skew matrix. For uniform \(x\), \(Ex=(-1,1,-1)^{\times4}/12\). Thus the pointwise formula in HR-T1(4) gives \(-1/12\), since the minimum of \(Ex\) cannot decrease upon averaging. The true limit is \(-1/36\).

**[PROVED] Correct formula.**
\[
\lim_{c\to\infty}v(E+cU)=\max_{x\in P_+}\min_{y\in P_+}y^\top Ex
 \le\max_{x\in P_+}x^\top Ex .
\]
For saddle pairs \(x_c,y_c\), the values are bounded by the extreme entries of \(E\) since \(v(cU)=0\). Every accumulation pair is in \(P_+^2\) by dividing the saddle inequalities by \(c\). Test the row player against any fixed \(x\in P_+\) for a lower bound and the column player against any fixed \(y\in P_+\) for an upper bound. The skew terms have the needed signs. Passing to the limit gives the two restricted saddle inequalities and minimax gives equality. In the example the uniform vector on both sides gives the stated restricted value since every opposing feasible vector has equal type masses.

The EQC2 upper bound follows by restricting to the support of \(x\), where \(Ux=0\), and using the induced ball. E1's equivalence is a **universal** one. A fixed graph's limit alone need not certify every balanced quadratic evaluation. Likewise the HR-T1 midpoint algebra is valid at bilateral equalizers, but a derivative formula needs differentiability or a justified saddle selection.

### [PROVED] E. Exact finite-\(c\) counterpart of E1

Fix \(c>1\) and \(Q\ge2\). On the entire class QFree(\(Q\)), \(v(M(c))\le0\) for every graph **if and only if** every graph and every \(w\ge0\) satisfy, writing \(r=M(c)w\),
\[
\boxed{(c-1)\sum_i w_i r_i^+\ \le\ (c+1)\sum_i w_i r_i^-}
\quad\Longleftrightarrow\quad
w^\top Ew\le \sum_i w_i\left|(Uw)_i+c^{-1}(Ew)_i\right| . \tag{2}
\]
Here \(r^-=\max(0,-r)\). At \(c=3/2\), positive weighted row mass must be at most **five times** negative mass. The explicit response is \(y_i=w_i(c-\operatorname{sgn}r_i)\), which gives \(y^\top M(c)w\le0\). This guarantees one good row and, by minimax, a fixed dual. It uses both radius-two balls. It is outside the three HR-O2 formulas.

**Proof of necessity.** If (2) fails strictly, perturb to positive rational \(w\) and blow up to integer copies, equivalently an unweighted graph \(B\) with \(r=M(c)\mathbf1\). No new two-step returns arise inside a clone class. If all rows are positive we are done. Otherwise take a nonnegative rational array \(Z\) from positive rows \(i\) to nonpositive rows \(j\) such that
\[
(c+1)\sum_j Z_{ij}<r_i \quad(r_i>0),\qquad
(c-1)\sum_i Z_{ij}>-r_j \quad(r_j\le0).
\]
This is possible by strict total supply exceeding demand on a complete bipartite graph, allowing small strict margins even at zero. Choose an integer \(k\) with \(Z_{ij}/k\le1/4\). Make \(h=Qk+1\) cyclic layers, each an independent \(N\)-fold blowup of \(B\), clearing all denominators. At every shift \(1,\ldots,k\) join all types completely except for regular bipartite holes of degree \(NZ_{ij}/k\) in block \(i,j\). Use circulant holes. No short walk wraps. Two cross steps fill shifts \(2,\ldots,2k\) because both relevant degrees exceed \(N/2\). A shift-one hole from \(i\) is filled via any internal successor of \(i\), which exists since \(r_i>0\). Thus no cross-ball entry is lost.

The complete baseline cross contribution to \(M(c)\mathbf1\) is zero. Dividing by \(N\), the new row is exactly
\[
r_i-(c+1)(Z\mathbf1)_i+(c-1)(Z^\top\mathbf1)_i>0 .
\]
This is a counterexample on a larger graph of the same girth class. The converse and the equivalent absolute-value form follow by expanding \(w^\top M(c)w=w^\top Ew\). This proof also explains why bounding only the positive part of a deletion loses the useful rebate. At \(c=1\) the rebate vanishes. Dividing by \(c\) in the response and taking an unbounded sequence of valid \(c\)'s recovers the M-EQC2 inequality.

**[CONJECTURE]** Prove (2) at \(3/2\) on QFree(3). It suffices to treat the actual signs of \(r\). Quantifying over arbitrary sign masks changes the optimization direction. This equivalence does not infer (2) for a particular graph from the sign of its own game.

### [PROVED] F. Exact costs for an arbitrary set of arcs

Assume a positive-value counterexample minimal first in order and then in arcs across the whole chosen class. Use \(M=M(c),\ c\ge1,\ \delta=v(M)>0,\ \Pi=\delta M^{-1}\ge0,\ x=\Pi\mathbf1,\ p=\Pi^\top\mathbf1\). These are HR-T4's full-support probability equalizers. Write \(F\) also for its indicator matrix, \(D'=D-F\), and
\[
L=M-M'=(c+1)F-C,\qquad
C=(c-1)F^\top+\tfrac12(\Delta H_2+\Delta H_2^\top)\ge0 .
\]
For every nonempty \(F\), choose probabilities \(a,b\) with \(a^\top M'\le0,\ M'b\le0\). The latter follows by applying minimality to the reversed smaller graph, since \(M(D^{op})=M(D)^\top\). Put \(u^\top=-a^\top M'\), \(v=-M'b\). Then
\[
\begin{aligned}
(c+1)a^\top F\Pi&=\delta a^\top+(u^\top+a^\top C)\Pi,\\
(c+1)\Pi Fb&=\delta b+\Pi(v+Cb),\\
\delta&\le\min\{\max_i(Lx)_i,\ \max_j(p^\top L)_j\}\\
&\le(c+1)\min\{\max_i x(F^+(i)),\ \max_j p(F^-(j))\}.
\end{aligned} \tag{3}
\]
These follow by multiplication, including \(\delta=a^\top Lx-u^\top x=p^\top Lb-p^\top v\). For the cut \(S\to\bar S\) the crude bound becomes \((c+1)\min(x(\bar S),p(S))\). A matching uses the largest incident vertex masses. On an acyclic remainder a sink and source give pure \(a,b\). For \(c\ge1\) this works because the sink row and source column are nonpositive. The sink by itself merely reads one old equalizer row after its slack is included.

For a single arc \(i\to j\), put \(\gamma_{ij}=c+1-\frac12{\bf1}_{\text{no other two-step path }i\leadsto j}\). The reverse ball entry cannot be lost using this arc in at most two steps. Thus \(L\le\gamma_{ij}e_i e_j^\top\), and (3) forces \(a_i>0\) and
\[
\Pi_{ji}\ge\delta/\gamma_{ij},\quad
x_j\ge\delta\sum_{i\in I_j}\gamma_{ij}^{-1},\quad
p_i\ge\delta\sum_{j\in O_i}\gamma_{ij}^{-1},\quad
\delta\le\Big(\sum_{ij\in A}\gamma_{ij}^{-1}\Big)^{-1}. \tag{4}
\]
On the HR9 arc pattern 11 of 16 arcs lack a shortcut, giving hypothetical caps \(6/59,2/15\) at \(c=1,3/2\). HR9 is a negative control for the CE assumptions. These hypothetical caps say nothing about the actual value on HR9.

**[OBSTRUCTION]** Dropping \(C\) and the slack in (3) cannot extract a global contradiction from the subset size. Indeed (4) already gives \((c+1)(F\Pi)_{ii}\ge\delta\) at every nonempty tail. Every distribution supported on these tails then satisfies the weakened first inequality. The transpose argument works for heads. There is no division by \(|F|\). At \(c<1\), deleting the shortcut of a transitive triple creates a positive reverse difference \(1-c\), so the one-sided law itself fails.

**[PROVED] (finite checks)** On HR9 a minimum feedback order is \((0,8,3,5,6,7,2,1,4)\). Its only backward arc is \(4\to0\), necessary in count since there is a cycle. The checker uses subset dynamic programming for the order and matching. At \(c=3/2\) the last two columns are the largest row and column sums of **\(2L\)**. Divide by 18 for the exact signed tests at uniform probabilities. They are diagnostics, since uniform probabilities need not equal \(x,p\).

| Deleted set | Size | Max out / in in \(F\) | Max row | Max column |
|---|---:|---:|---:|---:|
| Minimum feedback set | 1 | 1 / 1 | 3 | 1 |
| Forward DAG of this order | 15 | 5 / 4 | 15 | 9 |
| First four to remaining five | 7 | 3 / 2 | 10 | 7 |
| Maximum disjoint matching | 4 | 1 / 1 | 4 | 5 |

### [PROVED] G. Mix restored columns, with an exact converse

For each head \(j\), take a dual \(y_j\) of \(D-j\) and extend it by zero. Deleting a vertex can only reduce balls, so \(y_j^\top M\le0\) outside column \(j\). This also follows for \(c\ge1\) by deleting the entire incoming star and applying (3). The principal-submatrix argument works even at \(1/2\). If the remaining entry \(b_j\le0\), stop with this dual. Otherwise stack the \(y_j^\top\) as \(Y\) and put \(B=\mathrm{diag}(b_j)\),
\[
YM=B(I-R),\qquad R_{jj}=0,\quad R_{ji}=-y_j^\top M e_i/b_j\ge0\quad(i\ne j).
\]
Then **for any such choices**
\[
\boxed{\quad v(M)\le0\quad\Longleftrightarrow\quad \rho(R)\ge1.\quad} \tag{5}
\]
A nonnegative left Perron vector \(z^\top R=\rho z^\top\) gives the dual \(z^\top B^{-1}Y\) when \(\rho\ge1\). If \(\rho<1\), \(YM\) is invertible and \(M^{-1}=(I-R)^{-1}B^{-1}Y\ge0\). Taking \(M^{-1}\mathbf1\) and normalizing gives positive value. No irreducibility is needed. This is constructive, although a proof that the restored credits suffice on all graphs is still missing.

For a hypothetical CE let \(T=(I-R)^{-1}B^{-1}Y\). Then exactly
\[
\delta=(\mathbf1^\top T\mathbf1)^{-1},\quad x=\delta T\mathbf1,\quad
p=\delta T^\top\mathbf1,\quad\Pi=\delta T .
\]
Put \(O=2A-H_2,\ K=M-O=(c-1)U+(H_2-H_2^\top)/2\). For **any** OAI certificates \(a^\top O=-r^\top,\ Ob=-s\) with nonnegative slacks,
\[
a^\top KT=a^\top+r^\top T,\qquad TKb=b+Ts. \tag{6}
\]
This is the unsaturated HR-T4 identity with the entire inverse expanded in returns of \(R\). For example \(a^\top Kx=\delta\,a^\top\mathbf1+r^\top x\). No OAI condition was placed on the new dual. Equation (6) is an identity, so just substituting it into (3) supplies no independent sign.

**[PROVED] (finite checks)** On HR9 take the following unnormalized rows. Each works on the indicated proper deletion and after restoration. Both have positive violations against the OAI and Fisher tests. The verifier also checks *separation of the cones* with four integer Farkas certificates, including the reported minimum \(+1\) for HR-O1.

| \(c\) | Omitted head | \(y\) | \(2y^\top M\) |
|---|---:|---|---|
| \(1/2\) | 1 | \((2,0,1,0,1,0,0,2,0)\) | \((0,-4,0,-4,0,-3,-3,-1,0)\) |
| \(3/2\) | 2 | \((2,1,0,0,1,0,2,0,0)\) | \((0,-8,0,-7,-2,-6,-4,-2,0)\) |

For a tight directed \(C_5\) at \(3/2\), choosing the predecessor of each omitted head gives \(b_j=2\) and a stochastic \(R\). Mixing is genuinely needed for these choices. So a strict spectral surplus cannot be required.

## 4. All radii. What D21 rules out and what it leaves

### [PROVED] H. Count the missing ordered pairs

D21(\(k,h\)) has cyclic layers \(E\to F\to L\). Across shifts \(1,\ldots,k\) take complete joins except \(E\to L\). Let the type weights per layer be \((a,f,b)\), \(W=a+f+b\). A step advances by at most \(k\), and the layer itself is acyclic. For \(h=qk+1\) this proves QFree(\(q\)). In two steps all cross pairs at shifts \(1,\ldots,2k\) are reached, including the holes, and the internal shortcut appears. Every further radius \(r\le q\) merely extends the complete band to \(rk\). For the outermost shifts split the distance into \(r\) positive steps through middle types. Thus
\[
d=(kW+f-kb,kW+b,kW),\quad
l=(kW,kW+a,kW+f-ka),
\]
\[
(H_r-A)w=((r-1)kW+(k+1)b,(r-1)kW,(r-1)kW),\quad r\ge2 .
\]
The transpose has the bonus \((k+1)a\) at \(L\). The third shell has mass \(kW\) per row. It is thin **relative to the required marginal arc mass**. Its absolute size need not be small. At weights \((1,k,1)\) the two-step excess is \(+1\) per layer and every later shell loses exactly \(k\) per layer relative to \(A\). Hence the normalized deficit \(w^\top(rA-H_r)w\) is \(((r-2)k-1)/(h(k+2)^2)\) after mass normalization. This recovers E5 and explains the mixed \(5A-H_2-H_3\) failure at \(k=3,h=16\). Any added skew matrix vanishes in a quadratic evaluation. This fact alone does **not** refute a minimax game.

### [PROVED] I. A sharp two-coefficient test for full-radius games

Put \(l_0=q-1\), abbreviated \(s\) in this section, \(N=H_s-A\), and use \(0\le a_0,b_0\le1\). Charge an ordered gap by \(a_0\) if only forward-reachable, \(b_0\) if only backward-reachable, one if both, and zero if neither. Thus
\[
C_{a_0,b_0}=a_0 N+b_0 N^\top+(1-a_0-b_0)(N\wedge N^\top),\qquad
J_{a_0,b_0}=sA-A^\top-C_{a_0,b_0}.
\]
All these games dominate \(I+qA-J_{\rm ones}\) entrywise on QFree(\(q\)). The two coefficients address the missing-pair asymmetry directly. PB(\(s\)) is \((0,1)\), L16-sym is \((1,1)\), and D32 is \((1/2,1/2)\). Equal coefficients leave a pure multiple of \(U\) as the skew part.

Averaging any strictly positive-row primal over shifts preserves strictness. In the orbit calculation the offsets \(k+1,\ldots,(q-1)k\) occur in both directions. The only one-way extra pairs are \(E\to L\) at shifts \(0,\ldots,k\). On \((a,f,b)\) the three rows are
\[
s f-(sk+a_0(k+1))b,\qquad sb-a,\qquad [k-b_0(k+1)]a-f .
\]
A strictly feasible primal can be made positive by continuity. Set \(a=1\), choose \(b>1/s\) arbitrarily near \(1/s\), and compare the resulting open bounds for \(f\). This yields the exact criterion
\[
\boxed{\ v(J_{a_0,b_0})>0\iff
 [s^2(1-b_0)-s-a_0]k>s^2 b_0+a_0.\ } \tag{7}
\]
At \(1/2,1/2\) this is precisely D32's \((q^2-4q+2)k>(q-1)^2+1\). On a sufficiently long directed cycle all \(s-1\) strict shifts are one-way and the uniform row is \((s-1)(1-a_0-b_0)\). Thus surviving both families requires
\[
a_0+b_0\ge1,\qquad a_0+s^2 b_0\ge s(s-1).
\]
These conditions are also sufficient **on those two families**. In particular the following points survive for all \(q\ge3\).
\[
\begin{array}{ll}
\text{Symmetric}& a_0=b_0=\max\{1/2,\ s(s-1)/(s^2+1)\},\\
\text{Directional}& a_0=s/(s^2-1),\quad b_0=1-a_0 .
\end{array} \tag{8}
\]
For \(q\ge4\) the symmetric game charges strictly less than the union on one-way pairs, giving a stronger CH certificate. Neither choice requires the dead \(r\ge3\) quadratic. The directional choice increases one penalty and reduces the other relative to PB. At \(q=3\) its two-step coordinate is exactly on the D41 hyperbolic boundary. No positive result is inferred by interpolation of game values.

**[CONJECTURE]** Universal nonpositivity at (8) is a falsifiable stronger goal. D21 does not establish uniqueness of PB or L16-sym. A useful exact stress test for (8) follows by the same lift as (2). For \(r=J_{a_0,b_0}w,\ b_0<1\), the universal statement on QFree(\(q\)) is equivalent to
\[
(1-b_0)\sum w_i r_i^+\le(s+a_0)\sum w_i r_i^- . \tag{9}
\]
**[PROVED]** Indeed use \(qk+1\) layers. The complete middle band of \(H_s\) is symmetric, canceling the baseline \((s-1)k\) joins per type. Two dense cross steps fill \(2,\ldots,2k\), and further cross steps extend the complete band through \(sk\). A missing direct pair has its forward path restored, but the reverse shift exceeds \(sk\). Deletion therefore costs \(s+a_0\) at the tail and rebates \(1-b_0\) at the head. Use precisely the supply and demand proof of E with those constants. At \(b_0=1\) this argument gives no transfer. For the asymmetric and symmetric points on the slanted boundary the ratio is \(s^2\).

### [PROVED] J. Arbitrary subsets at every radius

For PB(\(k\)) the full statement is immediate, even for multiple tails,
\[
P_k(D)-P_k(D-F)=kF-(\Delta H_k)^\top\le kF .
\]
For L16-sym on QFree(\(q\)), no reverse arc belongs to \(H_{q-1}\), so
\[
J_{1,1}=q A-(H_{q-1}\vee H_{q-1}^\top),\qquad
\Delta J_{1,1}\le qF .
\]
The constant \(q\) can be needed if a shortcut survives. The general formula is
\[
J_{a_0,b_0}=(s+a_0)A-(1-b_0)A^\top
-\big[a_0H_s+b_0H_s^\top+(1-a_0-b_0)(H_s\wedge H_s^\top)\big].
\]
The bracket is coordinatewise monotone on Boolean pairs even when the displayed intersection coefficient is negative, since its four values are \(0,a_0,b_0,1\). Consequently \(\Delta J_{a_0,b_0}\le(s+a_0)F\). The same also gives the principal-submatrix comparison. Thus (3)–(5) apply with the new positive coefficient, with each actual single-arc cost replacing \(\gamma\). For PB on QFree(\(k\)), deleting \(i\to j\) cannot destroy a \(j\leadsto i\) walk of length at most \(k\) that uses \(i\to j\), since that would contain a short cycle. For this single deletion the entry costs exactly \(k\). **[OBSTRUCTION]** Equality on a deleted entry need not persist under simultaneous deletion. On \(C_{k+1}\) delete \(0\to1\) and \(1\to2\). The reverse \(k\)-walk from 1 to 0 disappears, so the cost at \((0,1)\) drops to \(k-1\).

### [PROVED] A split of the radius that retains the pure skew term

For \(a,b\ge1,\ a+b=q\) set
\[
G_{a,b}=qA-H_a-H_b^\top,\qquad
\overline G_q=\tfrac12(G_{\lfloor q/2\rfloor,\lceil q/2\rceil}
                              +G_{\lceil q/2\rceil,\lfloor q/2\rfloor}).
\]
The two subtracted supports are disjoint by girth, and their union is contained in \(H_{q-1}\vee H_{q-1}^\top\). Thus **each** split dominates L16-sym entrywise. It has the same arbitrary-set bound \(\Delta G\le qF\) by ball monotonicity. The skew part of \(\overline G_q\) is exactly \(qU/2\). In particular
\[
\overline G_3=M(3/2),\qquad \overline G_4=2M(1),\qquad
\overline G_{2m}=2mA-H_m-H_m^\top .
\]
For \(q\ge4\), every \(a,b\ge2\) has the **same dual** on D21(\(k,h\)) for \(h>qk\). Put equal mass on all late vertices \(L\). The late orbit row against type weights \((u,f,v)\) is
\[
qk(u+f+v)-ak(u+f+v)-bk(u+f+v)-(u+f)=-u-f.
\]
Translation makes this a columnwise certificate on the original graph. For \(q=3\), (7) proves the averaged case. One cannot deduce the average from separate signs. Indeed \(G_{2,1}=3A-H_2-A^\top\) is the dead D30 game. At \(q=5\) the quadratic of \(\overline G_5\) is exactly the mixed D40 failure, even though the displayed dual works. A positive balanced quadratic evaluation can coexist with a nonpositive game value.

**[CONJECTURE]** \(v(\overline G_q)\le0\) on QFree(\(q\)). It would apply to unrestricted weights at every \(q\). It tests a different point from (8). When the outer factor is odd, the two options are to split at the nearest integers in the original graph or to multiply the two outer radii by \(m\). These need not agree.

## 5. All-divisor descent. Keep the same weighted slack

**[PROVED] K.** For \(q=mt,\ m,t\ge2\), put \(B=H_m(D)\), \(L=mA-B\), \(K=I+tB-J_{\rm ones}\). Expanding a closed walk proves QFree(\(t\)) for \(B\). Grouping a walk into pieces of length at most \(m\) proves \(H_j(B)=H_{mj}(D)\) for \(j\le t\). In particular OAI-Pow at this scale reads \(v(2H_m-H_{2m})\le0\). The exact composition identity is
\[
I+qA-J_{\rm ones}=K+tL .
\]
A dual \(y\) of a matrix \(P\ge K\) therefore suffices if it satisfies the **columnwise** budget
\[
t\,y^\top L\ \le\ -y^\top P+y^\top(P-K). \tag{10}
\]
This is also necessary for that same \(y\) to certify the conclusion. This identity specifies how much slack is needed. The primal version tests a single row. For fixed \(x\) put \(u_i=(Lx)_i\), \(z_i=-(Kx)_i\). If a power witness \(i\) satisfies \(t u_i\le z_i\), the original row is good. In particular, if the power witness has \(z_i\ge0\) and \(B x\ge mAx\) there, the lift works. MR-2 supplies a uniform lower bound \(m d_{\min}\) when \((m-1)d_{\min}\le q\). Arbitrary weights still require a rowwise argument.

| \(q\) | Useful \((m,t)\) | Available conclusion at the power |
|---|---|---|
| 6 | \((2,3),(3,2)\) | \(M(3/2)\) on \(H_2\) would dominate \(K\). For \(H_3\), \(K\le U_B\) entrywise. |
| 8 | \((2,4),(4,2)\) | \(2M(1/2)\) on \(H_2\) dominates \(K-U_B\). On a balanced \(Bx=B^\top x\) this suffices for the power. \(H_4\) is oriented. |
| 9 | \((3,3)\) | \(M(3/2)\) on \(H_3\) would dominate \(K\). The inner three-step excess remains. |
| 12 | \((4,3),(3,4),(6,2)\) | The same three alternatives, with \(4,3,6\) as the respective inner radii. |

At \(t=4\) the omitted term is \(U_B=B-B^\top\). Even if \(Ax=A^\top x\), no such balance on \(B\) was proved. At \(t=2\) the difference \(U_B-K\) is exactly the missing-neighbor matrix of \(B\). Hence \(v(K)\le v(U_B)=0\) by skew minimax. MR-2 plus the unconditional \(t=2\) bound yields \(n\ge qd_{\min}+1\) whenever its size premise holds. One may replace that premise by the actual existence of a sink in each greedily chosen intermediate set. In particular if all \(B_{m-1}^+(u)\) induce DAGs, the same argument has no degree restriction.

### [OBSTRUCTION] L. No common dual exists in general, for any factorization

Use \(h=q+1\) cyclic layers. A label transition with suffix \(+\) advances one layer, and an unsuffixed transition stays in the layer. Write \(e_i^*\) for the indicator of label \(i\) in all layers.

For \(m\ge3\) use labels \(0,\ldots,m-1\). Include \(0\to1^+\), every \(i\to0\) for \(i>0\), \(i\to(i+1)^+\) for \(1\le i<m-1\), and \(m-1\to0^+,(m-1)^+\). For \(m=2\) use labels \(0,1,2\), with \(0\to1^+\), \(1\to0,0^+,2^+\), \(2\to0,0^+,2^+\). Internal arcs are acyclic so the graph is QFree(\(q\)).

**Check the columns.** For \(m\ge3\) the positive labels reach 0 at shifts \(0,\ldots,m\) in at most \(m\) steps. Follow the advancing chain for the requested number of shifts and end by the internal arc, using the final loop-shift as needed, or end with the advancing return at shift \(m\). Label 0 reaches itself at shifts \(1,\ldots,m\). It reaches label 1 at shifts \(1,\ldots,m-1\) by ending with \(0\to1^+\), using an internal return when needed. Shift \(m\) to 1 is impossible because it would require a fully advancing return to 0 in \(m-1\) steps. At \(m=2\) the displayed transitions give the same counts directly. Thus
\[
K e_0^*=(0,t-1,\ldots,t-1)^{\times h},\quad
(L e_1^*)_0=1,\quad L e_1^*\ge-m\mathbf1 .
\]
So \((m+1)K e_0^*+L e_1^*>0\), a Farkas separation of any common dual. Each stage separately has one. For \(K\), take \(e_0^*\), since from label 0 at most \(m\) shifts reach any other label. For \(L\), take \(e_{m-2}^*\) when \(m\ge3\). Its only direct target labels are 0 and \(m-1\), and at least \(m\) shifts reach each. At \(m=2\) use \(e_0^*+e_1^*\), with combined orbit row \((-1,-1,-1)\). In fact the original graph satisfies CH by its degree-one vertices. This refutes the tactic even in the absence of a CH counterexample.

**[PROVED] The obstruction persists for the actual split games.** For each \(1\le i<t\), let \(P=G_{i,t-i}(B)\). Grouping walks gives
\[
G_{mi,m(t-i)}(D)=P+tL.
\]
At \(t=2\), \(P=U_B\). At \(t=3\), averaging the two identities gives exactly the outer \(M(3/2)\) game. At \(t=4,\ i=2\), the outer game is \(2M(1)\). Since \(P\ge K\), the same positive separation works. On the example, \(e_0^*\) actually certifies \(P\) **and** \(P+tL\) separately, yet it fails on \(L\).

Here is the count. Put \(a=mi,\ b=m(t-i)\), both at least \(m\). For the column with label 0 the two negative terms against \(e_0^*\) count \(a+b=q\) shifts, exactly canceling the \(tm\) positive contribution for \(P\). For each positive label \(j\) the two terms count at least \(a-j\) and \(b\). From 0 reach \(j\) by advancing \(j\) steps, with an optional initial return to 0 at each shift \(1,\ldots,a-j-1\). From \(j\) reach 0 at shifts \(0,\ldots,b-1\) using the internal return. The number of shifts from 0 to \(j\) in \(B\) is at most \(m-j\) for \(j<m-1\), since the fully advancing path of length \(m\) cannot end there. For \(j=m-1\) it is at most two. Thus \(t\) times this count is at most \(q-j\), using \(t(m-2)\ge m-1\) in the last case for \(m\ge3\). At \(m=2\) labels 1 and 2 each have one shift in \(B\), and \(t\le q-2\). This proves the claim for \(P\). For \(P+tL\) only label 1 needs checking. The backward term there also includes shift \(b\) by the fully advancing return, giving at least \(a-1+b+1=q\) in total. Thus even an exact power-game dual may need to spend its slack on the inner excess.

**[PROVED] A constraint that survives this obstruction.** At a hypothetical minimal weighted CH equalizer \(x_i+q d_i=1+\delta\), take \(m=2\) and \(u_i=2d_i-(H_2x)_i\). For each \(j\in O_i\),
\[
x(O_i\cap O_j)\ge d_j-x(N_2(i))=u_i+(x_i-x_j)/q.
\]
Applying smaller-order weighted CH to the restriction on \(O_i\) gives \(q u_i+x_i\le d_i\) whenever \(d_i>0\). More generally for \(j\in H_{m-1}(i)\), all of \(O_j\) lies in \(H_m(i)\), so for any nonempty \(S\subseteq H_{m-1}(i)\) smaller-order CH gives
\[
q\,x(H_m(i)\setminus S)\ge 1+\delta-x(S).
\]
Indeed for some \(j\in S\), \(x_j+q x(O_j\cap S)\le x(S)\). Subtract from the original equalizer. This uses the same \(x\) and the actual nested balls. It does not yet pay (10).

**How MR-1–7 enter.** MR-1 gives lower ball growth and hence an *upper* degree constraint by return avoidance. MR-2 needs its sink premise. MR-3 gives the antichain and good-tail response, MR-4 partitions the ball into stars, and MR-6 adds genuinely new root contributions only for irredundant unions. MR-5's Jacobsthal/sliding-window bounds give the reported \(n\ge39,\Delta^+\ge9\) for a minimal unweighted OAI(3) failure on QFree(4), hence the finite regular CH(4) result through degree 9. They give high-girth floors and the reported regular CH(6), CH(8) ranges. MR-7 supplies the single-cycle determinant range, cofactor and edge-balance formulas and the reported finite \(d=6,n=19\) settlement. These are inputs, with no new replay of its CP-SAT census. MR-O1–O4 explain the limits of averaging upper bounds, omitting bypass arcs, counting roots in twin fibers and using standalone divisibility. No numerical extension of one of these ranges is a strike below.

## 6. L02 beyond auto-reversal

Let \(m=q-2,\ g=(J_{\rm ones}-I-A-A^\top)p,\ h_i=g_i/m\), using \(d=Ap,\ l=A^\top p\). We need a row with
\[
d_i\le F(l_i,h_i),\qquad F(l,h)=(lh^m)^{1/(m+1)} .
\]
**[OBSTRUCTION] (inherited)** D39, Abelian Theorem 1, kills the uniform-normalized target on \(\mathbb Z_{70}\) and its extensions. Theorem 2 protects the actual threshold against the specified symmetric zero-hole limit under its zero-sum density hypotheses. Theorem 3 classifies tight Abelian sets by subgroup reduction and the critical-pair theorem. Theorem 4 uses an actual reversing automorphism to place disjoint out-neighborhoods in the gap. Theorem 5a supplies weighted CH from the degree bound, whereas 5b's four-point moment obstruction lives in normalized variables with \(\theta=1/4\). A failure at normalized ratio \(0.9705\) is not itself an actual L02 counterexample. Neither the uniform-minimizer target nor that moment relaxation is used below.

### [PROVED] M. A finite lower certificate for the nonlinear inequality

Choose \(a>b>0\) integers, \(t=a/b\), and put
\[
D=a^{2m+2}-b^{2m+2},\quad X=(a^2-b^2)(ab)^m,\quad
Y=(a^{2m}-b^{2m})ab .
\]
Then
\[
F(l,h)\ge \phi(l,h):=\min\{t^m l,\ th,\ (Xl+Yh)/D\}. \tag{11}
\]
Divide by \(h>0\). Below \(x=l/h=t^{-(m+1)}\) use \(t^m x\), above \(t^{m+1}\) use \(t\), and between them use the chord of the concave function \(x^{1/(m+1)}\). The two endpoint identities give the displayed coefficients. At an axis the minimum is zero. This is a *lower* piecewise-linear certificate, different from the upper tangent family in P26.

At \(t=3/2,\ q=3\), to contradict \(d_i\le\phi(l_i,g_i)\) one must select at least one of
\[
2d_i-3l_i>0,\qquad 2d_i-3g_i>0,\qquad 13d_i-6(l_i+g_i)>0
\]
at each vertex. In general the integer forms are \(b^m d-a^m l,\ mb d-a g,\ mD d-mX l-Yg\), divided by any common positive factor per form.

**[PROVED] (exhaustive integer certificates)** For each row of the table the verifier proves the stronger witness \(d_i\le\phi(l_i,h_i)\) for some \(i\) for **every nonnegative weight vector**. The last four columns are exact counts from the checker.

| Circulant steps | \(q\) | Nodes | Infeasible leaves | Pivots | Deepest branch |
|---|---:|---:|---:|---:|---:|
| \(11,\ \{1,2,4\}\) | 3 | 484 | 323 | 892 | 8 |
| \(15,\ \{1,2,4,8\}\) | 3 | 1,306 | 871 | 3,432 | 10 |
| \(19,\ \{3,4,5,6,18\}\) | 3 | 1,819 | 1,213 | 6,558 | 11 |
| \(15,\ \{1,2,4\}\) | 4 | 1,024 | 683 | 2,567 | 10 |
| \(19,\ \{1,2,4\}\) | 5 | 5,737 | 3,825 | 18,229 | 15 |

**Completeness of the replay.** A strict failure persists under a small positive perturbation. Rotate a maximum weight to vertex 0, then scale so every weight and every selected integer form is at least one. Start with \(x_i=p_i-1\ge0\) and the slacks \(x_0-x_i\ge0\). A dictionary has \(h B_i=c_i+\sum_j r_{ij}N_j\), where all variables are nonnegative and \(h>0\). If a constant is negative and its coefficients are nonpositive the node is impossible. Otherwise pivot on a positive coefficient in a negative row, solving and substituting with exact division. Feasibility is unchanged. When all constants are nonnegative, set free variables to zero. Take a vertex at which all three forms are nonpositive at this point. The checker asserts that one exists and was not used already. Every counterexample extending the node must satisfy one of the three strict alternatives there, so introduce each slack \(\text{form}-1\) in a separate child. No branch is discarded by a heuristic, a tolerance or a time limit. A missing split or nonexact division aborts verification. The finite trees end exclusively at impossible rows. For arbitrary graphs one would branch also over maximum-weight orbit representatives or omit that symmetry reduction.

The checker verifies QFree by sumsets, strict non-tightness, absence of \(S=t-S\), and primeness by closing every pair \(\{0,i\}\) under outside vertices distinguishing its members. An auto-reversal would make \(I(0)\) an out-neighborhood, forcing the excluded translate. By translation every nontrivial module would contain one of the tested pairs after rotation.

**[PROVED] Closure.** The minimum of homogeneous linear forms is superadditive. In lexicographic substitution pick a good outer row at the block masses, then a good inner row. The three masses \(d,l,g\) add, so (11)'s stronger witness is preserved for a common polygon. The same argument uses concavity and homogeneity of \(F\) itself for mixed L02 families, including the previously closed ones. Thus these are infinite substitution families. No uniform normalization or second moments enter.

### [OBSTRUCTION] A universal fixed polygon is impossible

The unsplit chord already undershoots \(l=h=d\) on the uniform directed four-cycle. Splitting at equality repairs this particular defect. A finite polygon still fails in general. At \(q=3\) use \(r\) pairs \(e_i,o_i\), with \(e_i\to o_i,\ o_i\to e_j\) for \(j\ne i\) and no other arcs. The graph is oriented bipartite. Give even vertices mass 1 and odd vertices mass \(M\). The two triples \((d,l,g)\) are
\[
(M,(r-1)M,r-1),\qquad(r-1,1,(r-1)M).
\]
Their true ratios are \((r-1)^2/M,\ M/(r-1)\). Any fixed finite continuous homogeneous piecewise-linear minorant of \(\sqrt{lg}\) is at most \(C\min(l,g)\) by bounded slopes and its values on the axes. Choose \(r-1>C,\ M>C(r-1)\). Both rows defeat that minorant. Already \(r=3,M=4\) defeats the \(3/2\) outer rays. This explains why a fixed polygon cannot be the universal Wave 11 conjecture.

### [PROVED] N. A graph-dependent bound on extreme weight scales

Order positive weights \(p_1\ge\cdots\ge p_n\), ties arbitrary. A global sink settles L02. Otherwise take the first prefix of size \(k\) having a nontrivial terminal strongly connected component \(S\). It contains the newly added vertex \(r\), since a previously terminal component with no new outgoing edge would already have qualified. Every terminal component of \(S-r\) is a singleton, or it was a nontrivial terminal component of the earlier prefix. Pick a sink \(y\) there. Its only outgoing neighbor in the prefix is \(r\). On a shortest cycle in \(S\) through \(y\), the predecessor and at least \(q-2\) other vertices apart from \(y,r\) are, respectively, an in-neighbor and gaps at \(y\). An incident chord would shorten the cycle. They all belong to the preceding prefix. Therefore
\[
d_y\le\sum_{j=k}^{n}p_j,\qquad
\min(l_y,g_y/(q-2))\ge p_{k-1},\qquad
d_y\le(n-q)\min(l_y,g_y/(q-2)).
\]
In particular a tail of mass at most \(p_{k-1}\) closes the problem. An all-bad vector must violate that tail inequality. The last estimate controls the required scale of the outer rays on one row. It gives no central chord on that row. This separation is important when designing a graph-dependent certificate.

## 7. Reproduction and scope

Run from the repository root with the system interpreter.

~~~sh
python3 -B -W error research/dag_ch/astra_wave10_v11_strategy/verify_v11_strategy.py
~~~

The verifier is deterministic, dependency-free and reads no graph or solver files. It checks the following integer totals. For each graph it tests the full dual inequalities at \(c=1/2,1,3/2,3\), all applicable PB radii through the listed \(Q\), and L16-sym, (8) and \(\overline G_q\) for \(3\le q\le Q\). Orbit reductions are checked back on every original column. It tests the signed clipping inequalities at their specified parameters with uniform and 12 seeded positive integer weight vectors per graph. These are finite controls only.

| Graph | \(Q\) | Arcs | \(H_2\) | \(\sum \lvert t_i\rvert\) | \(\mathcal S\) |
|---|---:|---:|---:|---:|---:|
| HR9 | 3 | 16 | 33 | 12 | 13 |
| Dom9 | 2 | 36 | 60 | 16 | 4 |
| D21 blowup 28 | 3 | 238 | 483 | 0 | 7 |
| D21 blowup 36 | 4 | 306 | 621 | 0 | 9 |
| \(C_5[\overline K_3]\) | 4 | 45 | 90 | 0 | 0 |
| Regular \(T_5\) | 2 | 10 | 20 | 0 | 0 |
| HR-T1(3) irregular \(T_5\) | 2 | 10 | 19 | 4 | 3 |
| \(C_7^{1,2}\) | 3 | 14 | 28 | 0 | 0 |
| 4-layer mono(5,2,2) | 3 | 116 | 240 | 0 | 8 |
| PrimeNoDom 144 | 3 | 6,444 | 12,708 | 648 | 468 |
| Mersenne 15 | 3 | 60 | 150 | 0 | 30 |
| Mersenne 31 | 4 | 155 | 465 | 0 | 155 |

**[PROVED] (finite checks)** The tests exhaust all \(2^{15}\) labeled six-vertex tournaments and \(2^{15}\) forward-edge masks in one topological order, covering all six-vertex DAG isomorphism types. There are 48 further seeded tournaments and 48 forced non-transitive DAGs of orders 7–14 with weighted checks, and 16 explicit rank sweeps over \(\mathbb F_{1009}\). The same DAGs are tested at the two points of (8) and the symmetric split for \(q=3,\ldots,6\). The Jacobian is specialized over \(\mathbb F_{1000003}\) on 16 DAGs and every Eulerian graph in the table, with full column rank in each case. The four-layer selected-arm counterexamples have a rank defect at each \(q=2,\ldots,6\). The checker exercises N on the weighted QFree(\(q\)) controls at the listed \(q\ge3\), and (1) also at nonzero centers. The irregular \(T_5\) separately reproduces D41's \(1/66\) lower bound. The arbitrary subsets include backward and forward edges, cuts, random subsets, incoming stars and matchings. The large input uses the Wave 10 construction, 4-layer mono(12,8,5) with three clones and same-index interlayer diagonal arcs removed. The principal-deletion test at \(c=1/2,1,3/2\) finds an individual restored row except on the regular \(T_5\) and \(C_7^{1,2}\), where it certifies the mixture. For 144 a type was excluded from support and the corresponding vertex deletion and restoration checked in full. The checker verifies the inverse identities on an invertible control without assuming a positive-value counterexample exists.

For (2) and (9) the checker builds the cyclic lifts of a single arc plus an isolated vertex. At \(q=3,4,5,6\) it uses two forward shifts, four clones and a perfect matching of holes in each affected join. It compares every lifted row against the original row plus the stated cost and rebate, including both choices of (8).

The D21 grid is \(q=3,\ldots,12\), \(k=1,2,3,6\), five coefficient choices each. The D32 choice \((1/2,1/2)\) fails strictly 24 times, all confirmed by rational positive rows. Both choices in (8) pass. The checker also verifies the late-type row on every interior split in this grid for \(q\ge4\). The separate long-cycle test excludes undercharging both directions. The composite obstruction is instantiated at ten factorizations, including all those in the table in §5, with the split identities and both duals verified on every column. The checker replays the five L02 trees to completion. Numerical checks illustrate the general proofs, while each exhaustive L02 tree is part of the corresponding finite proof.

**Prior-work boundary.** The corpus strategy map, its power-descent probe and its stationary near-critical obstruction distinguish degree preservation and genuine Eulerian balance from a prescribed stationary law. [Cary's paper on Eulerian digraphs](https://www.opuscula.agh.edu.pl/om-vol39iss6art2) records the average second-neighborhood problem. The proof claims here concern the specified classes and constructions. The Wave 10 closures and historical counts are attributed above. No claim of priority over all external literature is intended.

## 8. Wave 11 Blueprint

Four independent Neon XHigh strikes, in priority order. Every stopping rule asks for a theorem or an exact counterexample.

1. **Unrestricted CH(3) · finite skew. [CONJECTURE]** Prove (2) at \(3/2\) on QFree(3) or return a rational positive clipping defect and the explicit lifted counterexample. Use (5) to translate a minimal failure into \(R\ge0,\rho(R)<1\) and (6) to constrain the return sum. A sufficient intermediate theorem is the existence of a nonzero \(z\ge0\) with \(z^\top R\ge z^\top\) from the actual restored balls. Require the HR9 and 144 controls, and exact equality on cycles. Reject an argument immediately if it still works after discarding \(C\) in (3), assumes either original dual cone, or loses the off-saturation skew. This bypasses W25 and W27.

2. **Weighted-Eulerian CH(4) · global rectangle dimension. [CONJECTURE]** On Eulerian QFree(4) with all arms, prove injectivity of the full Jacobian in C, or exhibit an identically singular Eulerian example with a symbolic dependency. Start with rank at least two, since C excludes rank one. Track the ranks of the row and column restrictions of \(Z\) across actual cuts. Use the DAG sweep on coherently unrollable pieces and require an argument on the Mersenne core where lengths fail. If injectivity fails, measure the unused codomain dimension needed to absorb its kernel before proposing another map. No strict-gap projection, local two-path matching, or single-cycle deletion. This avoids W04, W22 and W26.

3. **Unrestricted all-\(q\) CH · ordered gap penalties. [CONJECTURE]** Attack (9) at the directional point of (8), with the symmetric point as a separate falsification control. Search first on internal blocks with several different missing-pair types and unequal rational masses. A strict defect gives a counterexample to the proposed game by I. It would leave CH open. A proof must handle the overlap coefficient exactly and may use J's signed arbitrary-set laws. For composite \(q\), test \(\overline G_q\) and the scaled splits using (10) and the same-weight nested-set inequality. Require passage on L's entire family. Do not assume a common dual, a half-radius moment, a homogeneous single-root floor or closed bypass layers. Prime \(q\) is covered by the same proposed game.

4. **All-\(q\) L02 · adaptive exact certificates. [CONJECTURE]** Prove a structural recursion for non-tight prime Abelian sets using (11) with the equality point inserted and slopes chosen from actual weight scales. In an all-bad branch enforce N's prefix-tail constraint. Aim for a finite template closed under a genuine order-reducing quotient, or a rational counterexample to the proposed recursion. Require the five certified trees, the bipartite extreme-scale family, and the zero-hole family as controls. Reject a fixed universal slope list, a uniform-minimizer assumption, any first-two-moment separation, and any contribution relying solely on abstract data processing. The intermediate deliverable is a reduction that also specifies which non-Cayley graphs it covers.

No strike is a degree ladder, an improved decimal constant, a replay of the settled \(d=6\) search, or a numerical pass presented as a universal proof.
