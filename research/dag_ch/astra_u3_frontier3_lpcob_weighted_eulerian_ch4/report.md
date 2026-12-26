# Cyclic coboundaries near a circular order and matchings in regular tournaments

## Results and scope

| Question | Verdict |
|---|---|
| All orders, all hosts, averaged cyclic LP | **Open.** I found neither a universal certificate nor a violation. |
| All orders, weighted Eulerian CH(4), equivalently integral layering | **Open.** The arguments here prove sufficient conditions on the host. |
| All regular tournaments, fractional perfect matching or triangle-shadow coverage | **Open.** The local perfect matching theorem below proves both under a weaker minimum triangle count hypothesis than in Wave 17. |
| Every orientation of the longest \(k+1\) steps of a rotation | **Proved** for \(r\ge 3k+3+8(k+1)^{3/2}\). The width can grow as \(r^{2/3}\). No separation or regularity assumption on the reversals is needed. |
| Round tournaments and unequal substitutions | **Proved** for every round order, and for every round quotient with arbitrary block sizes and the inner certificates specified in §3. |
| Regular tournaments with \(16\min c_3\ge5r\) | **Proved** by constructing a perfect matching at each vertex. The proof also gives a test using averages on subsets instead of a minimum. |
| Regular tournaments with \(\min c_3\ge(5/16-10^{-6})r\) | **Proved for the undirected matching.** The constant \(5/16\) is asymptotically sharp for perfect matchings in every local graph. A counting argument on overlapping subsets goes strictly below it for \(G_T\). |
| Restricting the search to a fixed number of steps at both ends | **Equivalent to the full problem** when all fixed widths are allowed. The equivalence holds separately for the averaged LP, the pointwise LP, Eulerian markings, regular matching and regular shadow coverage. |
| Restricting to prime tournaments with many two-step paths | **Equivalent to the full problem** in the precise sense of §6, including regularity for the two matching questions. |

These are paper proofs. The accompanying [Python verifier](verify_astra_u3.py) checks identities and explicit certificates with integers and rational numbers. It does not certify the universal quantifiers or run a Lean proof.

## 1. Statements, normalizations and a useful exact identity

For a tournament \(T\) on \(n\) vertices put \(m=\binom n2\), write \(O(u),I(u)\) for the out- and in-neighborhoods, and put, for an arc \(e=uv\) from \(u\) to \(v\),
\[
 C_e=O(v)\cap I(u),\qquad c_e=|C_e|,\qquad
 \tau_e=|O(u)\cap I(v)|.
\]
A triangle always means a directed cycle of length three unless qualified as transitive. Write \((Dx)_e=\sum_{\Delta\ni e}\sum_{f\in\Delta}x_f\). The two LPs considered here maximize \(2\sum_e A_e\) over \(0\le A\le1\) with equal incoming and outgoing mass at each vertex. The **averaged** LP requires \(DA\le c\). The **pointwise** LP requires \(\sum_{e\in\Delta} A_e\le1\) on each triangle, where this sum runs over its three edges. Either assertion about an upper bound refers to \(m\).

The averaged LP dual objective is
\[
 J(w,\theta)=\sum_e c_e w_e+
 \sum_{uv\in T}(2+\theta_u-\theta_v-(Dw)_{uv})_+,\qquad w\ge0.
\]
Indeed \(D\) is symmetric. Multiplying \(DA\le c\) by \(w\), using balance to telescope the potential, and using the box bounds on the residual gives \(2\sum A\le J\). Conversely assigning multipliers to the triangle averages and the balance equalities and maximizing over the box gives the displayed dual by finite LP duality. The zero primal is feasible and its domain is bounded.

The local sources are [the coboundary and layering definitions](../../../LeanCH/DATG/DoublyRegStripAndPairwiseC3.lean#L2594), [the transitive leakage definition](../../../LeanCH/DATG/BirkhoffLeakageAndReverseExpansion.lean#L49), and [the weighted definition](../../../LeanCH/DATG/GeneralReductionsAndTransfer.lean#L41). The [marking equivalence](../../../LeanCH/DATG/GeneralReductionsAndTransfer.lean#L1474) is in the last file. For clarity, the exact weighted assertion for an oriented graph \(E\) without directed cycles of length at most four is
\[
 \sum_i p_i^2+4\sum_{ij\in E}p_i p_j\le1
 \quad\text{if }p\ge0,\quad\sum p_i=1,\quad p(O_E(i))=p(I_E(i))\ \text{for all }i.
\]
An Eulerian binary marking is a balanced zero-one assignment with at most one marked arc per triangle. Its support has no directed cycles of lengths three or four, since a marked two-step walk forces the forward chord in the host. Conversely, complete the arcs and two-step pairs of any such oriented graph to a tournament. Opposite requirements would give a short cycle. Thus the binary marking bound is exactly \(4|E|\le n(n-1)\) for Eulerian graphs of this girth.

Here is the diagonal recovery argument for that equivalence. Uniform weights give the unweighted result. In reverse it suffices to handle rational feasible weights, since the feasible region is cut out by rational linear conditions and rational points are dense on each face by Gaussian elimination on the positive support. For integers \(a_i\ge0\) proportional to the weights, replace \(i\) by \(4K a_i\) vertices, omitting zero blocks. Inside use the forward steps \(1,\ldots,K a_i-1\) cyclically, and use complete joins for the original arcs. The degrees balance. A closed walk of length at most four cannot wrap in one block, nor project to a nonempty closed walk of that length. Apply the unweighted inequality, divide by \((4K\sum_i a_i)^2\), and let \(K\) grow. The internal contribution tends to \(\sum p_i^2\). Finally, the maximum number of Eulerian arcs in a subgraph of a digraph \(R\) equals \(\min_{h\in\mathbb Z^V}\sum_{uv\in R}(1+h_u-h_v)_+\). For a direct proof, take an optimal binary circulation and put cost \(+1\) on unused forward arcs and \(-1\) on reversals of used arcs. A positive residual cycle would improve it. Maximum walk costs from a new zero-cost source give finite integer labels with \(h_v\ge h_u+\mathrm{cost}(uv)\) on residual arcs. They give equality in the elementary circulation bound. This explains the integral layering equivalence. A failure of the averaged relaxation alone would not refute the binary theorem.

### Exact subtraction in the degree-two bound

Write \(R_u=\sum_{v\in O(u)}w_{uv}\), \(B_u=\sum_{v\in I(u)}w_{vu}\) for outgoing and incoming weights. Suppose \(R_u+B_u=2\), and take \(\theta_u=(B_u-R_u)/2\). Define
\[
 L_{uv}=\sum_{z\in O(u)\cap O(v)}w_{vz}
       +\sum_{z\in I(u)\cap I(v)}w_{zu}.
\]
Then
\[
 \boxed{J(w,\theta)=\sum_e w_e(n-2-\tau_e)
                   -\sum_e\min(c_e w_e,L_e).}                 \tag{1}
\]
In fact \(Dw=cw+R_v+B_u-L_{uv}\) on \(uv\), and \(2+\theta_u-\theta_v=B_u+R_v\). In \(\sum L_e\), each \(w_f\) is counted once per transitive triple in which \(f\) is a short side, hence \(n-2-\tau_f-c_f\) times. Expanding the positive part proves (1). In a transitive triple \(a\to b\to c,\ a\to c\), each short side contributes its weight to the other short side's \(L\). Also \(L_e\le4\) by the two weighted degrees. These observations will account for individual terms in the subtraction. Equation (1) retains the term discarded in [Wave 17, Theorem 4.2.5](../wave17_s4_frontier3_lpcob_scc_and_shadow_star/report.md).

## 2. Arbitrary simultaneous reversals in a growing band

**Theorem 1.** Start with the rotation on \(n=2r+1\) vertices, whose forward steps are \(1,\ldots,r\) modulo \(n\). Fix \(k\ge1\) and
\[
 D_0=r-3k-3>0,\qquad D_0^2\ge64(k+1)^3.
\]
Reverse any subset of the arcs of steps \(r-k,\ldots,r\). Write \(F_0\) for the reversals of step \(r\) and \(F\) for all other reversals. There is an explicit rational certificate with
\[
 \boxed{J\le m-\frac5{16}|F_0|-\frac8{D_0}|F|.}              \tag{2}
\]
In particular the result concerns all \(2^{(k+1)n}\) choices for each admissible pair of parameters. The proof takes no limit in \(n\).

### Construction

Use indices \(v_i=ir\bmod n\), a permutation since \(2r+1\) and \(r\) are coprime. Label the original arcs by
\[
 H_i=(v_i,v_{i+1}),\qquad g_{i,s}=(v_i,v_{i+2s+1}),\qquad 0\le s\le k.
\]
Their original steps are \(r\) and \(r-s\). Call \(s\) the index of the step, so \(g_{i,0}=H_i\). Weights are assigned to unordered pairs and then read in their final directions. Start with weight one on every \(H_i\) and zero elsewhere. Put
\[
 \epsilon=4/D_0,\qquad \lambda=k/D_0,\qquad p=(1-\lambda)\epsilon.
\]
An operation on \(g_{i,s}\), \(s\ge1\), of size \(b\) adds \(b\) to that pair and adds \((-1)^{j+1}b\) to \(H_{i+j}\) for \(0\le j\le2s\). This preserves weighted degrees by cancellation at each intermediate vertex and subtraction at both ends.

* For each \(g_{i,s}\in F\), perform the operation of size \(\lambda\epsilon\). Also add \(p\) to each of \(g_{i,s}\) and \(g_{i+1,s-1}\), subtracting \(p\) from each of \(H_i,H_{i+2s}\). This second change preserves degrees by pairing the four endpoints. At \(s=1\) the inner pair is itself an \(H\).
* For each unflipped \(f=g_{i,t}\), \(1\le t\le k\), let \(\ell_f\) count the members of \(F\) of index \(s>t\) having the same **original tail** or the same **original head** as \(f\). Perform the operation of size \(\delta_f=\epsilon\ell_f/D_0\).

Use the resulting \(w\) with the potential of (1). In particular the full mass added to a flipped non-\(H\) pair by its own operation and pairing is \(\epsilon\). The pairing is what keeps the correction to an individual \(H\) small even when many intervals pass through it.

### Bounds needed for the subtraction

Let \(x_i=w(H_i)\). At most \(2k\) paired changes subtract from a given \(H_i\). At index \(s\), at most \(2s+1\) operation intervals cover it, with each operation at most \((\lambda+2k/D_0)\epsilon\). Hence
\[
 x_i\ge1-2k\epsilon-(\lambda+2k/D_0)\epsilon k(k+2)
       \ge1-\tfrac12-\tfrac3{16}=\tfrac5{16}.
\]
Here \(4k^2\le(k+1)^3\) and \(k^2(k+2)\le(k+1)^3\). All other weights are nonnegative. Summing weighted degrees gives \(\sum w=n\).

Every band pair in its final direction has \(c_e\ge D_0\). Before changing the other pairs, its return count is \(r-s\) in the original direction and \(r-s-1\) after reversal. At most \(k+1\) of the required links at either endpoint can be lost, since only one original direction at that endpoint is required. Thus \(c_e w_e\ge4\) on every \(H\) and every flipped pair. On any unflipped non-\(H\) pair \(f\) the construction gives \(c_f w_f\ge\ell_f\epsilon\). These bounds specify how much of \(L_e\) can be subtracted in (1).

### Counting the changed triples

Since \(m=nr\), the raw excess in (1) is \(\sum_e w_e(r-1-\tau_e)\). The reference values of \(\tau\) are \(r-s-1\) for an unflipped pair and \(r-s\) for a flipped pair, the latter being its original return count. For the moment ignore changes to the two other links of each witness. All lengths in the following count refer to the original circular order. In particular \(2k+1<r-k\).

1. **Loss at an unflipped pair \(f\) of index \(t\).** The original two lengths through an intermediate point sum to \(r-t\). A lost path uses exactly one reversed link \(g\), of index \(s>t\) sharing the original tail or head. The other link has length \(s-t\) and stays fixed. The new triple has short sides \(f,g\). Its term \(w_f\) in \(L_g\) pays the entire loss at \(f\). In addition, if \(f\) is longer than the flipped \(g\in F\), the term \(w_g\) in \(L_f\) allows at least \(\epsilon\) to be subtracted. For \(H\) the entire \(L\) is available. At other unflipped \(f\) the total extra subtraction requested is exactly \(\ell_f\epsilon\).
2. **Loss at a flipped pair \(g\) of index \(s\).** The reference paths have lengths summing to \(r+1+s\). A changed link has index \(t\), leaving length \(1+s+t\le2k+1\) for the fixed link. Thus the loss comes from two originally consecutive flipped arcs of a directed triangle. After both reversals the two short sides are precisely those flipped pairs. Each pays the other's loss through (1), as both have full subtraction available.
3. **Additional gains.** For each \(g\in F\) of index \(s\), consider the \(2s\) longer band arcs with the same original tail or head. If such an arc \(f\) stayed fixed, step 1 gave the extra \(\epsilon\). If both were flipped, there is instead a new intermediate point for the reversed \(g\). For example, \(a\to z\) of length \(r-s\), \(a\to y\) of length \(r-t\), \(z\to y\) of length \(s-t\), become \(z\to y\to a,\ z\to a\). This increases \(\tau_g\) by one, saving \(w_g\ge\epsilon\). Reversing the picture handles a common head.

For fixed \(g\), the intermediate vertices in step 3 are distinct, lying strictly beyond its original head or before its original tail by distances at most \(s\). The new ones were outside its reference return set. Each lost path in steps 1 and 2 determines its two band arcs and its fixed third link. The original pairs in step 1 share a tail or head, whereas those in step 2 are consecutive. Thus every subtraction uses a distinct ordered contribution to \(L\), with step 1 explicitly accounting for both directions when needed. This proves the gain of \(2s\epsilon\) per \(g\in F\) in addition to paying every lost path.

### Final sum

A flipped \(H_i\) saves \(x_i\). A flipped \(g\in F\) of index \(s\) has reference excess \((s-1)\epsilon\) on its own mass. Its paired inner weight costs at most \((s-1)p\), even if that pair was also flipped. The additional \(\delta_f\) weights cost at most
\[
 \sum_{f\ {\rm unflipped},\,t\ge1} t\delta_f
 \le \frac{\epsilon}{D_0}\sum_{g\in F}2\sum_{t=1}^{s_g-1}t
 =\frac{\epsilon}{D_0}\sum_{g\in F}s_g(s_g-1).
\]
Consequently the net saving per \(g\in F\) is at least
\[
 \epsilon\left[2s-(s-1)-(s-1)(1-\lambda)-s(s-1)/D_0\right]
 =\epsilon\left[2+(k-s)(s-1)/D_0\right]\ge2\epsilon .
\]
Together with \(x_i\ge5/16\) this proves (2). \(\square\)

## 3. Round orders and unequal substitution

Call a cyclic order **round** if for every arc \(a\to b\), every vertex \(z\) strictly between them clockwise satisfies \(a\to z\to b\). The rotation is round, and replacing any vertices by nonempty transitive intervals in forward order preserves roundness. Indeed, intermediate blocks use the quotient condition, and intermediate vertices in either endpoint block use the internal order.

**Theorem 2.** Every round tournament satisfies the averaged LP bound. This includes all unequal transitive substitutions of all rotations. In even order \(n\) the bound improves to \(m-n/2\). In odd order \(2r+1\) it improves to \(m-b\), where \(b\) counts the pairs \(\{i,i+r\}\) oriented from \(i+r\) to \(i\).

For \(n\ge2\) put one unit on the unordered pair \(\{i,i+\lfloor n/2\rfloor\}\) for every \(i\), counting multiplicity. This has weighted degree two. The clockwise length of the chosen arc is at least \(\lfloor n/2\rfloor\), and \(\tau\) is at least its length minus one. Drop the subtraction in (1) and sum. In odd order each long orientation saves one more. Orders zero and one are immediate. \(\square\)

**Theorem 3.** Let a round quotient \(Q\) have nonempty blocks \(S_a\) of arbitrary sizes \(k_a\). Suppose each block has an averaged LP dual of value at most \(\binom{k_a}2\) with **constant** potential. Then the substitution satisfies the averaged LP bound. One can also use any transitive sums of such blocks, by refining those vertices of the quotient into transitive intervals.

For example every odd rotation admits the constant-potential certificate of Theorem 2, since its selected pairs form a directed cycle. A tournament with constant \(c_e=c>0\) admits \(w_e=2/(3c)\), \(\theta=0\) and value \(2m/3\). The theorem allows mixtures of these blocks with transitive intervals. It places no comparison condition on their sizes.

**Proof.** A directed triangle is either internal or uses three distinct blocks. Put constant potential \(\theta_a\) on block \(a\), so that internal costs are unchanged. For \(a\to b\) write \(W_{ab}\) for total cross weight, split uniformly as \(W_{ab}/(k_ak_b)\). Use \(R_a,B_a\) for its outgoing and incoming totals. First suppose all \(k_a\le N/2\), \(N=\sum_a k_a\).

Place consecutive intervals of lengths \(k_a\) around a circle of circumference \(N\) in the round order. Use the \(2N\) midpoints of half-unit intervals. Pair opposite points and assign one unit to the corresponding pair of blocks, in the quotient direction. No pair is internal. We get \(R_a+B_a=2k_a\). Set \(\theta_a=(B_a-R_a)/(2k_a)\). The cross-only version of (1), dropping the subtraction, gives
\[
 J_{\rm cross}\le\sum_{a\to b}W_{ab}
   \left(N-k_a-k_b-\sum_{a\to z\to b}k_z\right).
\]
To see this directly, at each vertex the outgoing and incoming cross weights are \(1-\theta_a,1+\theta_a\). Repeat the partition proving (1) using only vertices of third blocks in the common-neighbor sums. On summing the leakage, only third blocks count.

For an assigned pair \(a\to b\) let \(s,t\) be the two midpoint coordinates measured from the starts of their blocks. The intervening whole blocks have length \(N/2-(k_a-s)-t\), all contributing to the path count. This pair costs at most \(N/2-s-(k_b-t)\). The sum of the first \(j\) midpoint coordinates in a block is \(j^2/4\), and the same holds from its other end. Summing over the \(N\) pairs gives
\[
 J_{\rm cross}\le N^2/2-\sum_a(R_a^2+B_a^2)/4
 =\sum_{a<b}k_ak_b-\sum_a(R_a-B_a)^2/8.                    \tag{3}
\]

If one block \(K\) has size \(k>h=N-k>0\), first do the cross construction at size \(h\) for \(K\). All pairs now join \(K\) to another block. Write \(a,b\) for the total sizes beaten by and beating \(K\) respectively, so \(a+b=h\). The potentials are \(\theta_K=(b-a)/h\), \(+1\) on the blocks it beats, and \(-1\) on those beating it. Keep these potentials and the totals \(W\) on expanding \(K\) to size \(k\). Each incident per-arc weight is multiplied by \(h/k\). Its \(c_e\) is unchanged and its coverage \(Dw\) scales by \(h/k\), since all third vertices are outside \(K\). On other cross arcs the changed multiplicity and changed weights cancel. The total linear cost is unchanged. For \(u=2+\theta_{\rm tail}-\theta_{\rm head}\ge0\) and old coverage \(v\),
\[
 k(u-hv/k)_+\le h(u-v)_++(k-h)u .
\]
The total increase is at most
\[
 (k-h)\{a(1+\theta_K)+b(1-\theta_K)\}
 =(k-h)\{h-(a-b)^2/h\}\le(k-h)h ,
\]
which is the increase of the cross budget. Thus (3) retains at least the reserve computed with the reduced sizes. A one-block quotient needs no construction. Adding the given inner certificates proves the claim. \(\square\)

**Scope of the hypothesis.** The mean-zero, bounded inner potential required by the product formula in [Wave 17, §3.2](../wave17_s4_frontier3_lpcob_scc_and_shadow_star/report.md) is substantive. In particular its statement about completely arbitrary inner tournaments cannot be inferred just from the cross calculation. Section 5 below proves that allowing even one unconstrained inner block in \(C_3[S,1,1]\) is already equivalent to the full averaged conjecture.

## 4. Regular tournaments

The vertices of \(G_T\) are the tournament arcs. Two are adjacent when they belong to a common triangle. A fractional perfect matching assigns nonnegative weights to edges of \(G_T\) with load one at each vertex. At \(v\) let \(B_v\) have sides \(I(v),O(v)\), joining \(x,y\) when \(y\to x\). A shadow family consists of nonnegative matrices \(P^{(v)}_{xy}\) supported on these edges, of row and column sums at most one, satisfying
\[
 \sum_{y\in C_{xv}}P^{(v)}_{xy}+\sum_{z\in C_{xv}}P^{(z)}_{vx}\ge1
 \quad(x\to v).
\]
This is the convention of [Wave 16, §3.2](../wave16_s4_frontier3_dpt_strict_fpm_halfht/report.md) and [Cycle 5, §1](../cycle5_carbon_gate15_doublyreg_and_quadpe/report.md).

### 4.1 A \(5/16\) threshold for exact local matchings

**Theorem 4.** Let \(T\) be \(r\)-regular, \(n=2r+1\), \(r\ge1\). If \(16\min_e c_e\ge5r\), every \(B_v\) has a perfect matching. Hence triangle-shadow coverage, its stated dual inequality, and a fractional perfect matching of \(G_T\) all hold. The empty arc case has the empty matching.

**Proof.** For distinct vertices \(x,y\) write \(c_{xy}\) for the count on their oriented pair, regardless of order. Regularity gives
\[
 |O(x)\triangle O(y)|=2c_{xy},\qquad c_e=1+\tau_e.         \tag{4}
\]
For the first identity orient the pair \(x\to y\) and count \(O(y)\setminus O(x)\). For the second count \(O(x)\setminus O(y)\).

If Hall fails, there are sets \(X\subseteq I(v), Z\subseteq O(v)\) with \(X\to Z\) complete and \(|X|+|Z|\ge r+1\). Shrink to equality and reverse the tournament if necessary, exchanging sides so that \(a=|X|\le|Z|=r+1-a\). Reversal preserves all \(c\)'s. Every row in \(X\) beats \(v\) and all of \(Z\). The remaining columns consist of \(X\) and a set \(U\) of size \(r-1\). Counting wins inside \(X\) gives
\[
 e(X,U)=a\{r-1-|Z|\}-\binom a2=a(a-3)/2.
\]
In particular \(a\ge3\), \(r\ge2a-1\). For a column \(z\) write \(d_z=|I(z)\cap X|\). Summing pairwise row distances by columns gives, with \(\bar c_X\) the average over unordered pairs in \(X\),
\[
 a(a-1)\bar c_X=\sum_z d_z(a-d_z)
 \le\frac{a^3}{4}+\frac{a^2(a-3)}2-\frac{a^2(a-3)^2}{4(r-1)}.
\]
Here the common columns contribute zero, internal columns contribute at most \(a^2/4\) each, and the final term is Cauchy on \(U\). Thus every failed Hall test forces
\[
 \bar c_X\le F(a,r)=\frac a{a-1}
 \left(\frac a4+\frac{a-3}2-\frac{(a-3)^2}{4(r-1)}\right)
 <\frac{5r+1}{16}.                                          \tag{5}
\]
Indeed, put \(t=a-3,\ h=r-2a+1\). Multiplication of the last difference \((5r+1)/16-F(a,r)\) by \(16(a-1)(r-1)\) gives
\[
 (5t+10)h^2+(8t^2+38t+56)h+24t+64>0.
\]
Since \(16\min c_e\) and \(5r\) are integers, (5) forces \(16\min c_e\le5r\). To exclude equality when \(16\mid 5r\), note that then \(r\) is even, hence \(h\ge1\). In that case the displayed polynomial exceeds \((a-1)(r-1)=(t+2)(2t+4+h)\). Subtracting gives \((5t+10)h^2+(8t^2+37t+54)h-2t^2+16t+56>0\). So \(\bar c_X<5r/16\) in the equality case as well. This proves the threshold. More locally, it suffices that every candidate smaller side has average strictly above \(F(a,r)\).

For each \(B_v\), take the indicator of a perfect matching for \(P^{(v)}\). The direct row sums alone equal one. For the dual, sum \(\alpha_{xv}+\beta_{vy}\ge\pi_{xv}+\pi_{yx}\) over the chosen corners. Each \(\alpha,\beta\) occurs once and each \(\pi\) occurs at least once. For the undirected matching give each chosen corner weight \(1/2\). Every arc occurs once at its tail and once at its head. This proves all three conclusions. \(\square\)

### 4.2 An obstruction using intersections of return sets

For any independent set \(A\) of \(G_T\), write \(N(A)\) for its open neighborhood. Testing \(|N(A)|\ge|A|\) for all independent sets is equivalent to fractional perfect matching. Necessity follows by summing loads. For sufficiency consider the bipartite double cover with an edge between copies of adjacent vertices. For any subset \(S\), the set \(I=S\setminus N(S)\) is independent and \(N(I)\subseteq N(S)\setminus S\), so the independent-set inequalities imply Hall on the double cover. Average a perfect matching with its transpose.

**Theorem 5.** Let \(T\) be regular as in Theorem 4, without a minimum count assumption. For each \(e=uv\in A\) and \(z\in O(u)\cap I(v)\) let \(P(e,z)=\{uz,zv\}\cap A\), and define
\[
 \mathcal E=|A|+\sum_{e,z}\frac{|P(e,z)|-1}{c_e}
       -\sum_{e,z}\sum_{f\in P(e,z)}\frac{|C_f\setminus C_e|}{c_e c_f}.
\]
Then \(|N(A)|\mathcal E\ge |A|^2\). In particular a violating set must contain a transitive triple **all three of whose arcs lie in \(A\)**, with each short arc sharing some return vertex with the long arc. The two return vertices must be different.

**Proof.** Give each \(e=uv\) two lists of slots, \((0,y,u)\) and \((1,v,y)\) for \(y\in C_e\). Put \(1/c_e\) in each listed slot. The last two entries form an arc in \(N(A)\), so there are at most \(2|N(A)|\) occupied slots. The sum of loads is \(2|A|\). The sum of squares of the loads is exactly \(2\mathcal E\). In fact the diagonal contributes \(2\sum_e1/c_e\). A pair of different marked arcs contributing to the same slot shares a tail or a head. They belong to a unique transitive triple with one of them its long side \(e\), and the other a short side \(f\). Their contribution is \(2|C_f\cap C_e|/(c_ec_f)\). Expand the intersection as \(c_f-|C_f\setminus C_e|\), then use (4) to get the formula. Cauchy proves the inequality.

Equivalently only short sides with nonempty intersection need be counted, each contributing at most \(2/c_e\). Unless two such sides occur at a single intermediate vertex, the sum of squares is at most \(2\sum_e(1+\tau_e)/c_e=2|A|\). For the two possible short sides at \(z\), a shared return vertex would have to beat \(z\) and lose to \(z\). This proves the last assertion. \(\square\)

The two regular results do not imply the averaged LP theorem. In particular a matching on \(G_T\) controls an integral marking by its independent-set bound, whereas the averaged constraints permit individual triangle sums above one.

### 4.3 The constant \(5/16\) is asymptotically sharp for perfect matchings in every \(B_v\)

**Theorem 5a.** For every \(\xi>0\) and all sufficiently large odd \(a\) there is a regular tournament of degree \(r=2a-1\) with
\[
              \min c_e\ge(5/16-\xi)r
\]
in which a specified \(B_v\) has no perfect matching. This limits the conclusion about the local graphs in Theorem 4. It leaves open both the shadow property and the undirected matching statement below the threshold.

**Construction.** Use disjoint sets \(X,Z,W,\{v\}\) of sizes \(a,a,2a-2,1\), with \(X=\{x_i\}\), \(Z=\{z_i\}\) indexed in pairs. Set \(X\to v\to Z\) and \(X\to Z\). Use independent random regular circulant tournaments on \(X,Z,W\cup\{v\}\). On a cyclic set of odd size \(m'\), independently choose one of \(j,-j\) with equal probability for each \(1\le j\le(m'-1)/2\), and use all translates of the chosen steps.

Write \(w=2a-2,\ d=(a-3)/2,\ p=d/w\). Independently for each \(i\), take a uniform \(d\)-subset \(D_i\) of \(W\), independent of the three internal tournaments. Use \(x_i\to y\) precisely when \(y\in D_i\), and \(z_i\to y\) precisely when \(y\notin D_i\), for \(y\in W\).

Every \(x_i\) has \((a-1)/2+1+a+d=2a-1\) wins. Each \(z_i\) has \((a-1)/2+w-d=2a-1\) wins. Each \(y\in W\) wins once against each pair and has \(a-1\) internal wins. The pivot also has \(a+(a-1)\) wins. In \(B_v\), the \(a\) rows from \(X\) have all their neighbors among the \(a-1\) out-neighbors of \(v\) in \(W\).

**Distance estimates.** All row distances in the next calculation are Hamming distances. We show that simultaneously they are at least \(5a/4-o(a)\). Here are the concentration details so no independence of different row pairs is needed. A function of independent variables changing by at most \(b_j\) on replacing variable \(j\) has lower-tail probability at most \(\exp(-s^2/(2\sum b_j^2))\) at distance \(s\) below its mean. Indeed expose the variables in order and take the successive differences of the conditional expectations. Each difference has conditional mean zero and absolute value at most \(b_j\). Convexity on \([-b_j,b_j]\) bounds its conditional exponential moment at parameter \(-t\) by \(\cosh(tb_j)\le\exp(t^2b_j^2/2)\), the latter by power series. Multiply the bounds by iterated conditioning and apply Markov with \(t=s/\sum b_j^2\).

In an internal circulant a pair of distinct rows has expected distance \((m'+1)/2\). The two diagonal coordinates together contribute one, the unique midpoint contributes one because opposite steps are complementary, and each other coordinate contributes \(1/2\). Changing one sign changes at most four coordinates in the comparison. The distance of a single row from any fixed string off its own diagonal has mean \((m'-1)/2\) and changing one sign affects at most two coordinates. Use \(s=a^{2/3}\) for each random count below.

* Two rows in \(X\), or two in \(Z\), have internal distance at least \((a+1)/2-s\) except with exponentially small probability in \(a^{1/3}\). Their distance on \(W\) is at least \(2wp(1-p)-s\) with the same type of bound up to a polynomial factor. For this last assertion first draw two independent rows of independent Bernoulli bits with probability \(p\), then condition both row sums to equal \(d\). The conditioning costs at most \((w+1)^2\), since \(d\) is a binomial mode by the ratio of successive probabilities. The two main terms sum to \(5a/4+O(1)\).
* A row in \(X\) and a row in \(Z\) have at least \(w-2d=a+1\) differences on \(W\), and exactly \(a\) on \(X\cup Z\) by the internal degrees and the join. A pivot comparison with \(X\) or \(Z\) has at least \((a-1)/2\) differences on the corresponding internal block, and at least \(a-1-s\) on \(W\) with the circulant tail bound conditional on the compared row.
* Two distinct rows in \(W\) have internal distance at least \(a-s\) with the same tail bound. Their distance on \(X\cup Z\) is twice the number of \(D_i\) separating them, with mean \(4ad(w-d)/(w(w-1))=3a/4+O(1)\). These \(a\) trials are independent and changing one affects the distance by at most two. For \(v\) against a row of \(W\) the mean contribution on \(X\cup Z\) is \(2a(1-p)\), with the same bounded differences.
* For \(x_i\) against \(y\in W\), on \(W\cup\{v\}\) off coordinate \(y\) the expected distance conditional on \(D_i\) is \(a-1\). On \(Z\) the mean distance is \(a(1-p)\), since \(x_i\) beats all of \(Z\). For \(z_i\) against \(y\) use \(X\) in place of \(Z\). The second estimates are unconditional sums over the independent \(D_j\). A union bound combines them with the first estimates.

The total failure probability is bounded by a polynomial in \(a\) times \(\exp(-c a^{1/3})\) for some absolute \(c>0\), which tends to zero. Equation (4) converts the simultaneous distance bound to \(\min c_e\ge5a/8-o(a)\), proving the claim. \(\square\)

### 4.4 Going strictly below the local matching threshold

**Theorem 5b.** Every finite regular tournament with
\[
                    \min c_e\ge(5/16-10^{-6})r
\]
has an undirected \(G_T\) fractional perfect matching. This result uses the interaction between different vertices. It makes no assertion about the shadow matrices at this improved threshold. The small numerical improvement is useful because Theorem 5a rules out deriving it by finding a perfect matching in every \(B_v\).

**Proof.** Set \(\varepsilon=10^{-6},\ \gamma=1/2000,\ \mu=(5/16-\varepsilon)r\). By Theorem 4 we can assume \(16\min c_e<5r\), so integrality gives \(16\varepsilon r\ge1\) and \(r\ge62500\). Below we use
\[
 (\varepsilon r+1)/r\le17/10^6,\qquad n\le(201/100)r .
\]

**Step 1. Near equality in the distance count.** Consider any pivot \(v\) and nonempty \(X\subseteq I(v),Z\subseteq O(v)\) with \(X\to Z\) complete. Write \(a=|X|,z=|Z|,h=a+z-r\) and suppose \(h\ge-\gamma r\). Both \(a,z\le r-\mu\), since each row of \(X\) has at least \(\mu\) neighbors outside \(Z\) in \(B_v\), and conversely. Thus \(a,z\ge\mu-\gamma r>3r/10\).

View out-neighborhood indicators as Euclidean rows \(u_i\) of length \(n\). For \(X\) write \(p_X=a^{-1}\sum_{i\in X}u_i\) and
\[
 V_X=\frac1a\sum_{i\in X}\|u_i-p_X\|^2=\sum_j p_X(j)(1-p_X(j)),
 \qquad S_X=V_X-(1-1/a)\mu\ge0.
\]
The inequality follows by summing (4) over pairs in \(X\). Put \(U=V(T)\setminus(X\cup Z\cup\{v\})\) and
\[
 E_X=\sum_{j\in X}(p_X(j)-1/2)^2+\sum_{j\in U}(p_X(j)-1/4)^2 .
\]
The common columns \(Z\cup\{v\}\) contribute no variance, \(|U|=r-h\), and \(\sum_{j\in U}p_X(j)=a/2-h-1/2\). Completing squares gives
\[
 V_X+E_X=5r/16+(a-z)/4-5h/16-1/4.
\]
Define \(p_Z,V_Z,S_Z,E_Z\) by the same rule in the reversed tournament, exchanging \(X,Z\). Since \(\mu/a,\mu/z\le25/24\), adding the two identities yields
\[
 S_X+S_Z+E_X+E_Z\le2(\varepsilon r+1)-5h/8.
\]
It follows that \(h\le\gamma r/9\) and that the four nonnegative quantities together are at most \(\gamma r\). Each individual identity gives \(|a-z|/4\le\varepsilon r+1+5\gamma r/16\). In particular \(49r/100\le a,z\le51r/100\).

**Step 2. Few pivots can support such a rectangle.** Compare two of these triples \((v,X,Z),(v',X',Z')\). If \(Y=X\cap X'\) has size at least \(r/20\), then
\[
 |Y|\|p_Y-p_X\|^2\le aV_X-(a-2)\mu\le a\gamma r+\mu.
\]
Indeed split the squared distances to \(p_X\) into the groups \(Y\) and \(X\setminus Y\), and in each group first subtract its own mean. Its within-group sum is at least \((|{\rm group}|-1)\mu\) by (4), also valid for the empty group. The mean term from \(Y\) gives the left side. Consequently \(\|p_Y-p_X\|^2\le12\gamma r\).

Every column of \(Z'\) has \(p_Y=1\). Outside \(Z\cup\{v\}\) the reference level for \(p_X\) in \(E_X\) is either \(1/2\) or \(1/4\). At each such column in \(Z'\), the square of the difference of 1 from that level is at least \(1/4\), and at most twice the sum of the two squared errors. Hence
\[
 |Z'\setminus Z|\le1+8(12\gamma r+E_X)\le105\gamma r.
\]
In particular \(|Z\cap Z'|\ge r/20\). Applying the same argument in reverse, and interchanging the two triples when needed, gives \(|X\setminus X'|,|Z\setminus Z'|\le105\gamma r\).

Choose a maximal collection of triples whose \(X\)'s pairwise intersect in fewer than \(r/20\) vertices. There are at most seven. Eight would have union at least \(8(49r/100)-28r/20>n\) by the first two terms of inclusion-exclusion. Every triple has the comparison just proved with some representative. Fix one representative \((v,X,Z)\). Any assigned pivot \(v'\) satisfies
\[
 p_X(v'),p_Z(v')\ge1-\frac{105\gamma}{49/100}>7/8
\]
because \(X'\to v'\to Z'\), with \(p_Z\) taken in the reverse tournament. Unless \(v'=v\), either \(v'\in X\cup U\) and this costs at least \(1/8\) in \(E_X\), or \(v'\in Z\) and it costs at least \(1/8\) in \(E_Z\). There are at most \(1+8\gamma r\le9\gamma r\) distinct assigned pivots. Thus there are at most \(63\gamma r\) pivots in total.

**Step 3. Apply to a hypothetical independent-set obstruction.** Let \(A\) be independent and \(N=N(A)\) with \(|A|>|N|\). For a vertex \(v\) let \(d_v\) be the number of outgoing arcs in \(A\), and \(b_v\) the number of incoming arcs in \(N\). Whenever \(d_v>0,\ b_v<r\), set
\[
 X=\{x:x\to v,\ xv\notin N\},\qquad Z=\{z:vz\in A\}.
\]
Then \(X\to Z\) is complete, since the opposite direction would put \(xv\) in \(N\). Here \(h=d_v-b_v\). Every positive difference is therefore at most \(\gamma r/9\) by step 1. Since \(\sum_v(d_v-b_v)>0\), fewer than \(n/9\) vertices have \(b_v-d_v>\gamma r\). Of the remaining vertices with \(d_v>0\), at most \(63\gamma r\) can have \(b_v<r\) by step 2.

There are at least \(\mu\) vertices with \(d_v>0\). Indeed some vertex has more incoming \(A\)-arcs than outgoing \(N\)-arcs by the same strict total inequality. Even one such incoming arc forces at least \(\mu\) outgoing \(N\)-arcs by its return count. Its incoming \(A\)-arcs have distinct tails. We conclude that more than
\[
                 \mu-n/9-63\gamma r>r/25
\]
vertices have \(b_v=r,\ d_v\ge r-\gamma r\). Let their number be \(l\). None can receive an \(A\)-arc because \(N\cap A=\varnothing\). Hence all \(\binom l2\) arcs among them are omitted from \(A\), whereas the sum of their outgoing omissions is at most \(l\gamma r\). This forces \(l\le1+2\gamma r<r/25\), a contradiction. The double-cover criterion of §4.2 finishes the proof. \(\square\)

## 5. A sharp distinction between one and two ranges of steps

**Theorem 6.** Consider odd orders \(N=2R+1\) with a circular enumeration. For each fixed positive integer \(b\), require agreement with the rotation at all clockwise steps
\[
                          b\le j\le R-b.                     \tag{6}
\]
Allow the threshold for "sufficiently large \(N\)" to depend on \(b\). Proving the averaged LP bound on these hosts for every fixed \(b\) is equivalent to proving it on **all** tournaments. This statement holds separately for the pointwise LP and for Eulerian binary markings. For the last question this is equivalent to the weighted theorem. For the regular fractional matching and shadow questions it holds with regularity required on both sides.

**Proof.** Use lexicographic substitution. If \(T\) carries a feasible assignment \(A\), and \(S\) carries a feasible assignment \(B\) for the same question, put \(A\) on every cross copy and \(B\) in every block of \(T[S]\). Balance is preserved. A triangle is either internal or entirely cross. In the averaged condition on a cross arc, the old sum and the old count are multiplied by \(|S|\). Internal constraints are unchanged. For the gap \(g(T,A)=2\sum A-\binom{|T|}2\) this gives
\[
 g(T[S])=|S|^2 g(T,A)+|T|g(S,B).                              \tag{7}
\]
In the rotation \(P_j\) of order \(j=4d+1\), mark exactly the steps \(1,\ldots,d\). This is Eulerian with gap zero. A triangle's three steps sum to \(4d+1\), and two marked steps plus any third would total at most \(4d\).

Another useful operation is extension by zero to an arbitrary larger tournament containing the old one as an induced subtournament. Each new triangle uses at most one old edge. Thus each new triangle contributes at most one even for the averaged LP, regardless of any old pointwise failures. The gap cost is precisely the increase in the number of pairs.

Suppose a positive gap \(\delta\) exists on \(T\) of order \(n\). First use \(T[P_K]\) for large \(K\equiv1\bmod4\), giving gap \(K^2\delta\). If necessary add one vertex by zero extension to get odd order \(b\), at cost \(nK\). Fix this violating tournament \(B\). Now take \(P_L[B]\) for unbounded \(L\equiv1\bmod4\), keeping a positive gap by (7). Enumerate the blocks cyclically in consecutive intervals. Within blocks the endpoints are at distance at most \(b-1\). For a cross arc its forward length is at most \((L-1)b/2+b-1=R+(b-1)/2\). A disagreement with the rotation via such an arc can occur only within \((b-1)/2\) of the far end. This proves (6). In addition the outdegree deviation from \(R\) is exactly the original deviation inside the block, bounded independently of \(L\).

For the regular questions a violating \(B\) is already odd. The tournament \(P_L[B]\) is regular. Each block's internal arcs form a union of entire components of \(G_{P_L[B]}\), because no triangle meets just two blocks. A matching or shadow certificate would restrict to the bad block. This also proves the equivalence for the shadow dual by ordinary LP duality, or by placing all the violating dual weights inside one copy. \(\square\)

**Corollary.** A universal averaged LP result on \(C_3[S,1,1]\) for arbitrary \(S\) implies the full averaged LP result. Indeed choose \(S=T[P_K]\) and extend by zero to the two extra vertices. The gap is \(K^2\delta-2nK-1>0\) for large \(K\). The same proof works separately for the pointwise and binary questions. In particular a cross-only computation cannot discharge an unrestricted inner hypothesis.

Theorem 1 permits a growing range of long steps to be changed with no changes near step one. Theorem 6 explains the additional difficulty as soon as both ranges are admitted. It does not assert the existence of a positive gap.

## 6. Reduction to prime hosts with many two-step paths

**Theorem 7.** For each of the three questions in Theorem 6 concerning circulations, if a violation exists, there is a constant \(\eta>0\) and arbitrarily large **prime, irregular** tournaments violating the same bound in which every ordered pair of distinct vertices has at least \(\eta N\) directed two-step paths. For either regular question a violation gives arbitrarily large **prime, regular** violations with the same path property for some \(\eta>0\). Thus it would suffice, for example, to prove the respective assertions on prime hosts with at least \(N/\log N\) such paths per ordered pair, for all sufficiently large \(N\). The constant in the implication can depend on the original gap.

A module is a set to which each outside vertex has a uniform orientation. Prime means that only the empty set, singletons and the full set are modules. The path conclusion implies strong connectivity and diameter two.

### 6.1 A balanced extension

Let \(S\) be a tournament of even order \(b\), with its vertices split into two equal classes and paired across the classes. Add \(Z=P_q\), here denoting the rotation of any odd order \(q=2h+1\ge5\). Choose \(q\) with \(q/b\) tending to a fixed constant in \((0,1)\). For each pair use as its two sets of out-neighbors in \(Z\) an \(h\)-set \(F\) and its complement, in that order. Every vertex of \(Z\) has exactly \(b/2\) out-neighbors in \(S\).

We can ensure the following three conditions for all sufficiently large \(b\).

1. Every two distinct assigned rows, including complements, differ in at least \(q/4\) coordinates.
2. Every assigned row differs from each \(O_Z(z)\) in at least \(q/4\) coordinates.
3. For every two columns, at least \(b/8\) of the \(b/2\) original \(h\)-sets separate them.

Here is an elementary existence proof. Choose the \(h\)-sets independently and uniformly. For \(j\) independent fair bits, the probability that at most \(j/4\) differ from a fixed string is at most
\[
 2^{j/4}(3/4)^j<(9/10)^j.
\]
Indeed take the expectation of \(2^{-X}\) for the number \(X\) of differences, and use \(2^{1/4}<6/5\). The estimate also holds for independent difference probabilities at least \(1/2\). Conditioning a row of \(q\) bits to have weight \(h\) or \(h+1\) costs a factor at most \(q+1\) since a middle binomial coefficient is maximal. Condition on one of two independent rows when testing distances. Complementary partners differ everywhere. A single random \(h\)-set separates a given column pair with probability \(2h(h+1)/(q(q-1))=(h+1)/(2h+1)\). Thus a union bound on all failures is at most
\[
 (b^2+bq)(q+1)(9/10)^q + q^2(9/10)^{b/2},
\]
which tends to zero.

For two old vertices with rows \(F,G\), the paths through \(Z\) number \(|F\setminus G|\ge q/8-1\), since row sizes differ by at most one. For an old vertex with row \(F\) and \(z\in Z\), the counts through \(Z\) in the two directions are \(|F\cap I_Z(z)|\) and \(|O_Z(z)\setminus F|\), both at least \(q/8-1\) by condition 2, allowing for coordinate \(z\). For two new vertices each separating pair gives one path in each direction through \(S\).

For completeness the odd rotation is prime. If a module contains endpoints of an arc, all strict intermediate points clockwise must belong to it since each distinguishes the endpoints. A nonsingleton module therefore contains consecutive \(i,i+1\), hence also \(i+h+1\) by their triangle. The intervals \(i+1\to i+h+1\) and \(i+h+1\to i\) force the rest. Now a module in the extension intersects \(Z\) in a module of \(Z\). If disjoint from \(Z\), condition 1 prevents two old vertices. If containing \(Z\), all old vertices are forced by their nonconstant rows. If the intersection is \(\{z\}\), then an old member would have to agree with \(z\) on \(Z\setminus\{z\}\), contrary to condition 2 for \(q>4\). This proves primeness.

### 6.2 Persistence of the violations

For a circulation violation start with \(T[P_K]\) as in (7). Add one or two vertices making the order \(b\) even, including a source, and extend by zero. The cost so far is \(O(nK)\). Apply §6.1 and again extend by zero. The source has final outdegree at least \(b-1+h\), which exceeds the average for \(b>2\). The total cost of adding \(q+O(1)\) vertices is at most \((q+2)N\), \(N=b+q\). Choose the positive limit of \(q/b\) small enough that this is eventually less than \(K^2\delta\). This proves the first claim.

For the regular matching question take an independent set \(A\) with \(\delta=|A|-|N(A)|>0\), using the double-cover proof of §4.2. In \(T[P_K]\), take every copy of each arc of \(A\) and, in each block, the binary marking of the rotation from §5. The new set is independent. Its cross neighborhood consists of all \(K^2\) copies of the original neighborhood. Its internal neighborhoods lie within the unmarked halves, so the gap is at least \(K^2\delta\). The base substitution is regular of odd order \(nK\). Add one vertex beating \((nK-1)/2\) old vertices. Now \(b=nK+1\), with exactly half of the scores \(b/2\) and half \(b/2-1\). Give the higher scores the \(h\)-sets and the lower scores their complements. All final scores are \(b/2+h\), including those in \(Z\). No new triangle has two old arcs, so the independent set persists and its neighborhood grows by at most the number of new pairs, again less than \(K^2\delta\) for sufficiently small \(q/b\).

For the shadow question start with a violation of the dual
\[
 \pi,\alpha,\beta\ge0,\quad \sum\pi=1,\quad
 \alpha_{xv}+\beta_{vy}\ge\pi_{xv}+\pi_{yx}\quad(x\to v\to y\to x),
 \qquad \delta=1-\sum(\alpha+\beta)>0 .
\]
For reference, maximizing a common coverage lower bound over the shadow matrices gives these dual variables on the coverage, row and column inequalities. The free common lower bound enforces \(\sum\pi=1\). Each matrix entry occurs in the two indicated arc coverages, giving exactly the displayed constraint. The primal is feasible and bounded on any nonempty arc set.

Copy all three functions to each cross copy in \(T[P_K]\), zero internally. Before normalization the difference of the two totals is \(K^2\delta\). Use the same regular extension. On every new arc set \(\alpha=\beta=1,\pi=0\). Every new ordered triangle has a new arc in its first two positions and at most one old arc. Its right side is at most one. The difference of totals decreases by at most twice the number of new pairs. Choose \(q/b\) small enough to retain a positive difference, then divide all functions by \(K^2\). This proves the last claim. In each case the path lower bounds of §6.1 are linear in \(N\). \(\square\)

### 6.3 Prime hosts with bounded score deviation

**Corollary.** Fix any integer \(d>0\). Each hypothetical violation in Theorem 7 also gives arbitrarily large prime violations with \(c_e\ge d\) for every arc, and with absolute outdegree deviation from the average bounded independently of the final order. The regular questions retain exact regularity. These hosts differ from a rotation on only \(O(N)\) pairs. The constants may depend on \(d\) and the initial violation.

Choose one sufficiently large construction of §6.2 with \(b,q/8-1\ge d\), keeping \(S\) and \(Z\) fixed. For \(L\equiv1\bmod4,\ L\ge5\), substitute \(S\) at every point of \(P_L\) and append just **one** \(Z\), using the same assigned rows in every copy. For circulations use the tight outer marking and the same inner assignment in every block. For matching use the independent set in each block with no cross selections. For the shadow dual, repeat the inner functions with zero weights on arcs between blocks. In each case the gap before adding \(Z\) is multiplied by \(L\), and the number of pairs added is \(Lbq+\binom q2\le L(bq+\binom q2)\). Use the same extension rules as before and normalize any dual distribution at the end. The score deviation of each old vertex is unchanged from the one-copy extension, and each new vertex still has average score. A cross arc has at least \(b\) return vertices through a third block, and other arcs retain their one-copy witnesses. In a consecutive enumeration followed by \(Z\), only within-block pairs, pairs touching \(Z\), and pairs within a bounded distance of the antipodal step can disagree with a rotation.

To check primeness the preceding argument on \(Z\) still handles any module meeting \(Z\). A module disjoint from \(Z\) cannot have two vertices in one block, by distinct assigned rows. If it meets multiple blocks, the blocks it meets form a module of \(P_L\), hence include every block. Any omitted old vertex then sees both directions among other blocks, contradicting the module condition. Since \(b>1\), such an omitted vertex exists. This proves the corollary. \(\square\)

## 7. Exact checks and remaining gap

Run from the repository root with the requested interpreter.

~~~sh
/home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_u3_frontier3_lpcob_weighted_eulerian_ch4/verify_astra_u3.py
~~~

The recorded run took 7.738 seconds of wall time, exited with code 0, emitted no warnings and left no `__pycache__` directory. The script uses only the standard library. Its inputs are fixed constructions, with no search over orders. The direct dual calculation adds each weight to all three arcs in every incident triangle and checks (1) independently from neighborhood intersections. Integer arithmetic after clearing denominators is exact. The printed results include the following certificates.

| Construction | Exact result |
|---|---|
| \(r=254,k=5\), reverse \((i,s)\) when \((53i+19s^2+3is)\bmod41<22\) | 1,640 reversals, \(m-J=2424521/6962\ge62271/472\) |
| \(r=76,k=3\), reverse every eligible arc | 612 reversals, \(m-J=243423/1024\ge1683/16\) |
| Round quotient on seven vertices with cyclic blocks of sizes \(3,7,1,5,3,1,9\) | \(J=393\), equality in (3) |
| Same quotient with final size 31 | \(J=9901/10\le1226\) |
| Perturbed regular tournament on 43 vertices | \(r=21,\min c_e=7\), all 903 local row assignments checked, including the fractional loads |
| Regular construction in §4.3 with \(a=257\) | The 257 designated rows have 256 neighbors. Their mean internal \(c_e\) is \(1315951/8224\). |
| Stability estimates from §4.4 | All normalized bounds checked at \(1/r=1/62500\), including the final contradiction |
| Two independent sets for §4.2 | Half the sum of squared loads equals \(3241/20\) and \(391/60\) respectively |
| Explicit complementary binary rows in §6 | Prime regular extension of order 89, every ordered pair has at least seven two-step paths |
| Repeat the same rows in five blocks as in §6.3 | Prime regular host of order 321, with all return counts at least seven and the exact gap transformation checked |

The verifier checks the polynomial identity of (5) coefficient by coefficient. For the obstruction in §4.3 it uses deterministic integer draws with seed 5187 and checks both completed-square identities from §4.4. For the extension it uses the even-parity rows indexed by nonzero five-bit words other than 16 and 24, evaluated on the 31 nonzero five-bit columns, and their complements. It checks primeness by growing the smallest module containing each pair. The sampled extension tests the construction, without assuming a hypothetical violation exists.

For a concrete distinction between the two LP domains, on the rotation of order nine give the four steps respective masses \((0,1/4,2/5,0)\). The step-three triangle sums to \(6/5\). The three triangle types are \((1,4,4),(2,3,4),(3,3,3)\). The step-three average is \((2(13/20)+6/5)/3=5/6\), and the other steps see only the first two types. The assignment is balanced. Its objective gap is \(-243/10\), so it violates no objective bound. The script checks (7) in both directions even on this input.

**What remains.** The proof of (2) uses short links whose direction is known. The reduction in §5 shows exactly why the same proof cannot simply assume those links are available when the interiors of blocks are arbitrary. In §4, small pair distances on one side of a Hall rectangle remain possible below (5). The return-set estimate alone loses information on fully marked transitive triples. No result here eliminates all such obstructions or supplies a positive-gap witness. In particular neither all-regular matching nor the all-order weighted theorem is claimed.
