# Twin completion, complementary balls and the Fredholm trace inequality

**Pure DATG 102 · All-cutoff investigation 15**

## Abstract

Three different universal questions occur in the same capstone. The first asks how many ordered pairs are visible. The second asks whether one law on the tails can pay for every head. The third asks how much weighted return mass is forced by a lower bound on row scores.

We prove the weighted twin inequality on line digraphs of arbitrary directed multigraphs with no short return, including sources, sinks and parallel arcs. We derive explicit positive semidefinite certificates and bounds on the active rows and denominators at minimum weighted order. For the complementary game we give a sparse substitution theorem and reduce failure to an unweighted graph with just one exceptional score of prescribed size. For transitive refinements of powers of cycles we determine a sharp local parabolic threshold. It excludes the proposed lower endpoint for every \(q\ge5\), even on strong prime graphs with a common dual for **all** positive splits.

For the Fredholm inequality we prove that the full scalar and binary universal questions are equivalent, even if the binary tests are restricted to uniform out-regular prime Hamiltonian graphs with a vertex of indegree one. A sharp cubic estimate and a recursive estimate cover unequal cycle substitutions of arbitrary depth. We also give an all-order sign law for the analytic benchmark and finite certificates for the whole resolvent interval. Two explicit sufficient conditions for weighted CH separate in both directions at every cutoff.

**None of the three unrestricted gates is proved or refuted here.** In particular the parabolic counterexamples do not have strictly positive complementary scores everywhere. The proofs are mathematical arguments. The companion program verifies the finite certificates. No Lean files have been changed or claimed as newly kernel-checked.

## 1. The three predicates and their domains

All graphs are finite and nonempty unless stated otherwise. A row is a tail. Write \(A_{ij}=[i\to j]\), \(O_i,I_i\) for the sets of successors and predecessors, \(n\) for order, \(\mathbf1\) for the all-ones vector and \(J=\mathbf1\mathbf1^\top\). Oriented graphs are loopless with at most one direction on each pair. We take integers \(q\ge2\). As in [Core.lean](../../../LeanCH/DATG/Core.lean#L129), \(QFree(q)\) means there is no positive closed directed walk of length at most \(q\). This is equivalent to excluding cycles through that length by taking a shortest positive closed subwalk. Let \(H_j\) be the Boolean matrix of reach at **some length from 1 through \(j\)**, counting each endpoint once. Write \(r=\lfloor q/2\rfloor,\ s=\lceil q/2\rceil\).

Use the probability simplex \(\Delta\) and set
\[
 M=I+qA,\qquad
 v_q(D)=\max_{x\in\Delta}\min_i(Mx)_i
       =\min_{p\in\Delta}\max_j(M^\top p)_j .               \tag{1.1}
\]
For any finite real matrix this minimax identity follows by separating the convex hull of its columns from the open orthant strictly above the left optimum. The separating normal pointing toward the orthant is nonnegative by unboundedness, hence normalizes to a probability attaining the dual bound. Pairing gives the reverse inequality, and compactness gives attainment. We call \(v_q\le1\) weighted CH. A positive equality pair means positive probabilities \(x,p\) with \(Mx=M^\top p=\mathbf1\). Both \(M\) and \(M^\top\) are invertible since \(\det M\equiv1\bmod q\). At such a pair all optimal laws are unique, since pairing with a positive opponent forces every inequality to bind. Uniform \(x\) in (1.1) gives \(q\delta^+\le n-1\), the contrapositive of [LiteralAllQCH](../../../LeanCH/DATG/Core.lean#L318) on the graph.

### 1.1. Source concordance

The relevant [capstone goals](../../../LeanCH/DATG/Capstone.lean#L1060) use the following definitions in the workspace pinned by [lean-toolchain](../../../lean-toolchain) to Lean 4.35.0. The headings in the question abbreviate their source names.

| Gate | Source | What is quantified |
|---|---|---|
| 3 | [omegaTwin and UnifTwinQHolds](../../../LeanCH/DATG/TwinCompletedBHGAndRegularHubs.lean#L40) | Every nonempty free graph and integer lower bound \(d\) on all outdegrees |
| 5 | [splitGameMat, compBallMat and gBarMat](../../../LeanCH/DATG/AllQComplementaryGames.lean#L50), [dual bridge](../../../LeanCH/DATG/AllQComplementaryGames.lean#L290) | The dual is existential on each free graph. The remaining [clipping goal](../../../LeanCH/DATG/Capstone.lean#L1088) assumes a strict primal |
| 7 | [SoftKernel through FredholmBinomialHolds](../../../LeanCH/DATG/Core.lean#L323), [binary bridge](../../../LeanCH/DATG/AllQTower.lean#L4953) | Every scalar soft kernel binary off the diagonal, every probability, every lower score bound. No girth hypothesis |

In particular Gate 3 requires
\[
 \Omega=[I+H_s+H_r^\top+AA^\top+A^\top A>0],\qquad
 \mathbf1^\top\Omega\mathbf1\ge(1+qd)n.                      \tag{1.2}
\]
Brackets denote entrywise indicators. The odd-cutoff mask need not be symmetric. Since \(\Omega\le J\), (1.2) implies the literal bound. The closed ball including its root would give an incorrect diagonal in the following game. For \(1\le a<q\) put
\[
 G_{a,q-a}=qA-H_a-H_{q-a}^\top,\quad
 B=(H_r+H_r^\top+H_s+H_s^\top)/2,\quad
 G=\overline G_q=qA-B .                                     \tag{1.3}
\]
Two opposite paths within complementary radii would concatenate to a forbidden return. Thus \(B\le J-I\) and \(M-J\le G\). A dual \(G^\top p\le0,\ p\in\Delta\) proves (1.1) with value at most one. By minimax such a dual exists exactly when there is no \(w\in\Delta\) with \(Gw>0\) coordinatewise. On a strict primal the required clipping would read
\[
 \sum_i w_i ((Gw)_i)_+\le(q-1)^2\sum_i w_i (-(Gw)_i)_+.       \tag{1.4}
\]
Its left side is positive and its right side zero. Hence the conditional assertion is exactly the dual assertion. At \(q=2\), \(G=A-A^\top\) and pairing a putative strict primal with itself gives a contradiction.

For Gate 7 the matrix \(C\ge0\) satisfies \(C_{ij}+C_{ji}\le1\) on **all** pairs. Only entries with \(i\ne j\) are required to lie in \(\{0,1\}\). Thus \(0\le C_{ii}\le1/2\). The law \(x\in\Delta\) can have zeros and \(Cx\ge a\mathbf1\) need not be an equality. Write \(K=C\operatorname{diag}x,\ T_j=\operatorname{tr}(K^j),\ h=(qa-1)_+\). The exact target is
\[
 \frac{h^{q-1}}{q!}\le\sum_{j=3}^q\frac{h^{q-j}}{(q-j)!}\frac{T_j}{j}.
                                                               \tag{1.5}
\]
The capstone installs Gates 5 and 7 at \(q\ge3\). We include their natural \(q=2\) endpoints. The analytic order-three inequality in §7 is a separate predicate.

For completeness suppose an unweighted free graph had \(q\delta^+\ge n\). On uniform weights take \(C=A+\epsilon I,\ a=(n/q+\epsilon)/n\) with \(0<\epsilon\le1/2\). Then \(h=q\epsilon/n\), and \(T_j=n(\epsilon/n)^j\) for \(j\le q\), since deleting all holds from any other contributing walk would give a short return. The right side of (1.5) is a fixed constant times \(\epsilon^q\), while the left side is a positive constant times \(\epsilon^{q-1}\). Dividing and letting \(\epsilon\downarrow0\) contradicts (1.5). This explains why the diagonal is significant even in the application to ordinary graphs.

### 1.2. Relation to earlier work

The starting points were the [twin-completed operator and cyclic ramp](../wave14_s4_bhg_twin_operator_allq/report.md), [complementary split games](../neon_ch_closure_allq_gbar/report.md), [the two-step single-vertex construction](../astra_ch_closure_ch3_ch4/report.md), [the parabolic pencil](../datg_ext4_complementary_gbar/report.md), [D87 on paths](../astra_w2_4_quadpe_all_s_and_global_bidir_ch3_ch4/report.md), [analytic benchmark](../datg_ext3_analytic_resolvent/report.md), [nonnormal walks](../astra_datg2_nonnormal_operator_resolvent_lovasz_allq/report.md) and [marked first returns](../astra_datg51_directed_analytic_combinatorics_multivariate_gf_allq/report.md). The corpus atlas and local reports were checked for related work. Novelty here refers to the results and combinations relative to this project, without a claim of literature-wide priority. The proofs below do not rely on any historical search counts.


## 2. Gate 3 on line digraphs, functional graphs and graphs with dispersed walks

Write \(S=\operatorname{Sym}\Omega=(\Omega+\Omega^\top)/2\) for the symmetrized twin mask and \(M=I+qA\). In this section the stronger, homogeneous target is
\[
 x^\top Sx\ \ge\ m\mathbf1^\top x,\qquad
 m=\min_i(Mx)_i,\qquad x\ge0. \tag{2.1}
\]
The all-ones specialization is exactly the Gate 3 bound at the actual minimum outdegree. Since \(S\le J\) entrywise, (2.1) also gives weighted CH. For any nonnegative \(x\), write \(x(U)=\sum_{i\in U}x_i\). Use \(H_j(i)\) for the set in row \(i\) of the positive cumulative reach matrix \(H_j\).

### 2.1. A polynomial identity

For \(\lambda\ge2\), take \(t_1,\ldots,t_s\ge0\) of sum \(\lambda\). Define
\[
 p_s=0,\qquad p_{j-1}=(t_j-p_j)/\lambda\quad(j=s,\ldots,1),\qquad
 \alpha=1-p_0,\quad z=(1+\lambda)^{-1},\quad
 \beta=\alpha\lambda z/2. \tag{2.2}
\]
Use profiles with nonnegative \(p_j\) and \(\alpha\ge0\). In particular the half-radius profile
\[
 \lambda=q,\qquad t_j=[j\le r]+[j\le s]
 \tag{2.3}
\]
works since backwards induction gives \(0\le p_j\le1\). Here \(r=\lfloor q/2\rfloor\) and \(s=\lceil q/2\rceil\). Then \(\alpha>0\) for \(q>2\), and \(\alpha=0\) for \(q=2\). Throughout, \(0\le\beta<1/2\). Summing \(t_j=\lambda p_{j-1}+p_j\) gives \(\sum_{j=0}^{s-1}p_j=1-\alpha z\). For arbitrary numbers \(u_0,\ldots,u_s,m\), comparison of coefficients gives
\[
 u_0+\sum_{j=1}^s t_j u_j-m
 =\alpha(u_0-zm)+\sum_{j=0}^{s-1}p_j(u_j+\lambda u_{j+1}-m). \tag{2.4}
\]
For a row-stochastic matrix \(P\) put \(Q=\sum_{j=0}^{s-1}p_j P^j+\alpha zI\), also row-stochastic. The same expansion gives
\[
 I+\operatorname{Sym}\sum_{j=1}^s t_jP^j
 =\operatorname{Sym}\bigl(Q(I+\lambda P)\bigr)
  +\beta\bigl((I-P)(I-P)^\top+I-PP^\top\bigr). \tag{2.5}
\]
Indeed the unsymmetrized difference on the left after subtracting \(Q(I+\lambda P)\) is \(\alpha\lambda z(I-P)\).

### 2.2. The line digraph theorem

**Theorem 2.1.** Let \(F\) be any finite directed multigraph with at least one arc and no positive closed walk of length at most \(q\). Sources, sinks and parallel arcs are allowed. Its line digraph \(D=L(F)\) satisfies (2.1). For strictly positive masses equality holds precisely when \(D\) is a disjoint union of directed cycles and isolated vertices, with mass \(m/(q+1)\) at every cycle vertex and \(m\) at every isolate.

**Proof.** The vertices of \(D\) are the individual arcs of \(F\), and \(e\to f\) means that the head of \(e\) is the tail of \(f\). A closed line walk projects to a closed walk of the same length, so \(D\) is oriented and \(QFree(q)\). Write \(X_j\) for the total mass of arcs leaving vertex \(j\) of \(F\). The score of \(e\) is \(x_e+qX_{\mathrm{head}(e)}\).

Partition the arcs into terminal arcs \(T\) ending at sinks, nonterminal arcs \(B\) with at least one terminal successor, and the remaining arcs \(W\). Define
\[
 b_e=x_e+x(H_r(e))+x(H_s(e))-m .
\]
At \(e\in T\) one has \(b_e=x_e-m\ge0\). At \(e\in B\) one has \(b_e\ge x_e\), since a terminal successor has mass at least \(m\). For \(e\in W\) we claim
\[
 b_e\ge\alpha(x_e-zm) \tag{2.6}
\]
with (2.3). If a terminal arc is reachable in at most \(s\) steps, the same bound \(b_e\ge x_e\) suffices. Otherwise choose a line walk \(e=e_0,e_1,\ldots,e_s\), possible since it cannot terminate early. The tails of these arcs are distinct by short-return exclusion. Put \(u_0=x_e\) and let \(u_j\) be the entire outgoing mass at the tail of \(e_j\) for \(1\le j\le s\). These outgoing sets are disjoint, and every arc in the \(j\)-th set is reachable from \(e\) in \(j\) steps by changing the final arc. Thus \(b_e\ge u_0+\sum_jt_j u_j-m\). For \(0\le j<s\), \(u_j+q u_{j+1}\ge x_{e_j}+qX_{\mathrm{head}(e_j)}\ge m\). Equation (2.4) proves (2.6).

Let \(R\) be the set of heads of arcs of \(W\), and \(Y_j\) the mass of \(W\)-arcs ending at \(j\). Every vertex in \(R\) has an incoming arc and an outgoing arc. All outgoing arcs there belong to \(W\cup B\), since a terminal successor would place the incoming \(W\)-arc in \(B\). Define \(U\) as the sum of products \(x_ex_f\) over ordered distinct pairs leaving the same vertex of \(R\), and \(V\) as the analogous sum over distinct \(W\)-arcs ending at the same vertex of \(R\). Each pair counted by \(U\) has a common predecessor, and each counted by \(V\) has a common successor. Neither pair type admits a positive line walk of length at most \(s\) in either direction, since this would give a closed walk between identical tails or identical heads in \(F\). Thus these are extra entries beyond the bare mask. Parallel arcs can be counted twice, so their combined credit is at least \((U+V)/2\). For simple \(F\) the full \(U+V\) is available.

Put \(E_Z=\sum_{e\in Z}x_e^2\). Summing the score inequalities against the \(W\)-masses gives
\[
 \begin{aligned}
 m\,x(W)&\le E_W+q\sum_{j\in R}Y_jX_j\\
 &\le E_W+\tfrac q2\sum_{j\in R}(Y_j^2+X_j^2)
 \le (q+1)E_W+\tfrac q2(V+U+E_B).
 \end{aligned} \tag{2.7}
\]
Indeed the sum of the \(Y_j^2\) is \(E_W+V\), and the sum of the \(X_j^2\) is at most \(E_W+E_B+U\). The diagonal, \(H_s\) and \(H_r^\top\) are disjoint by \(QFree(q)\). Hence (2.6) and (2.7) give the quantitative result
\[
 \begin{aligned}
 x^\top Sx-m\mathbf1^\top x
 &\ge \sum_e x_e b_e+\tfrac12(U+V)\\
 &\ge \sum_{e\in T}x_e(x_e-m)
       +(1-\beta)E_B+(\tfrac12-\beta)(U+V)\ge0 .
 \end{aligned} \tag{2.8}
\]

With positive masses equality forces \(B=\varnothing\) and \(U=V=0\). At each vertex in \(R\) there is exactly one incoming \(W\)-arc and exactly one outgoing arc, which is also in \(W\). There are \(|R|\) arcs in \(W\) by counting heads, and all start in \(R\) by counting tails. They therefore form a permutation of \(R\). The terminal arcs have no predecessors and are isolated in \(D\). Their masses must equal \(m\). When \(q>2\), equality in (2.7) is necessary because \(\alpha z>0\), so every cycle score is \(m\). For \(q=2\) the expression \(b_e\) on a cycle is itself the score slack, so the same conclusion holds. The deviations from \(m/(q+1)\) along a cycle are multiplied by \(-1/q\) at each step, forcing all to vanish. Conversely, on such a cycle the two radii and the diagonal give exactly \(q+1\) positions in each row, with no off-diagonal twins. The claimed masses give equality there and on each isolate. \(\square\)

### 2.3. Functional graphs and dispersed walk endpoints

A decomposition \(S=\operatorname{Sym}(QM)+K+N\) with \(Q\) row-stochastic, \(K\) positive semidefinite and \(N\) entrywise nonnegative gives (2.1) by taking quadratic forms. In the doubled convention of [HasMasterDNNCert](../../../LeanCH/DATG/MasterDNNAndPureLinearCH3.lean) the supplied positive semidefinite matrix is \(2K\).

**Theorem 2.2.** Every \(QFree(q)\) functional digraph, with one outgoing arc per vertex and arbitrary incoming trees, has such a decomposition. Write \(P=A\) and use (2.3). Then
\[
 S=\operatorname{Sym}(QM)+\beta(I-P)(I-P)^\top
       +(1-\beta)(PP^\top-I). \tag{2.9}
\]
Indeed the forward iterates up to depth \(s\) are distinct at each root. Off-diagonal pairs with the same successor cannot reach each other in at most \(s\) steps, since applying the successor map again would exhibit a closed walk at that successor. They are precisely the extra twins, as no vertex has two distinct successors. The sibling matrix \(PP^\top-I\) is entrywise nonnegative. Adding it to (2.5) gives (2.9). Positive equality forces this entire matrix to vanish, so the successor map is a permutation. On cycles the preceding proof gives precisely the common constant masses. This extends the cycle case to arbitrary incoming trees using a positive semidefinite term.

**Theorem 2.3.** For a \(d\)-out-regular \(QFree(q)\) graph with \(d\ge1\), set \(P=A/d\), \(\lambda=qd\). For any admissible profile (2.2) the following off-diagonal condition suffices for a level-one decomposition and for (2.1) with an additive surplus of \(\beta(1-1/d)\|x\|_2^2\) on the right.
\[
 \left(\operatorname{Sym}\sum_{j=1}^s t_jP^j+\beta PP^\top\right)_{uv}
 \le S_{uv}\qquad(u\ne v). \tag{2.10}
\]
Indeed (2.5) leaves the positive semidefinite term \(\beta(I-P)(I-P)^\top\) and the entrywise residual from (2.10). Its diagonal is \(\beta(1-1/d)\) because short positive powers have zero diagonal and \((PP^\top)_{uu}=1/d\).

For \(s\ge2\) use just \(p_{s-1}=\lambda z\), all earlier \(p_j=0\), so \(t_{s-1}=\lambda z\), \(t_s=\lambda^2z\). Here is an explicit family without assumptions on the indegree distribution of the base. Take any \(h\)-out-regular \(QFree(q)\) base, \(h\ge1\), and replace each vertex by a copy of \((\mathbb Z/L)^{\ell-1}\) with \(L>s\), \(\ell\ge4q+3\). Lift each base arc by all translations in \(\{0,e_1,\ldots,e_{\ell-1}\}\) with the \(e_i\) the coordinate vectors. This gives \(d=h\ell\), and projection excludes short returns. The zero translations preserve every configuration on the base within a fixed group coordinate.

The normalized transition matrix is the tensor product of the normalized base matrix and the uniform translation walk. Every positive power of the base matrix after normalization has entries at most \(1/h\), by averaging rows. In \(k\le s\) steps a displacement determines all multiplicities, including that of zero, so its probability is at most \(k!/\ell^k\). For \(2\le k\le s\) this is at most \(2/\ell^2\) by successive ratios. Thus \(P^{s-1}\) and \(PP^\top\) have entries at most \(1/d\), whereas \(\lambda P^s\) has entries at most \(2q/\ell\). The left side in (2.10) is at most \((3/2+2q)/\ell\le1/2\), and wherever positive the corresponding \(S\)-entry is at least \(1/2\). This proves the claim. At \(q=2\) every oriented graph satisfies (2.1) directly since \(S\ge I+A+A^\top=\operatorname{Sym}M\).

### 2.4. What passes to substitutions

**Corollary 2.4.** Let a \(QFree(q)\) base satisfying (2.1) have no isolated vertices. Substitute arbitrary nonempty \(QFree(q)\) blocks \(D_i\) of orders \(a_i\), with complete joins on the base arcs. If \(a_i\ge1+q\delta^+(D_i)\) for every block, the result satisfies the unweighted Gate 3 bound. If each block satisfies weighted CH, the result even satisfies (2.1). In the unweighted assertion, adding further arcs preserving \(QFree(q)\) preserves the bound at the original degree floor.

**Proof.** A short closed walk lies inside a block or collapses to a short positive closed walk on the base. Within a block every pair shares a common external successor or predecessor. Between different blocks, positive reach projects by deleting internal steps and lifts by complete joins. A common neighbor in a third block projects to a common neighbor, and a common neighbor in either endpoint block requires base adjacency, already covered by reach. Thus the mask is block-constant with the base entries. For unweighted degrees,
\[
 (M_{\rm base}a)_i=a_i+q\sum_{i\to j}a_j
 \ge1+q\left(\delta^+(D_i)+\sum_{i\to j}a_j\right).
 \tag{2.11}
\]
Apply (2.1) to \(a\). For the weighted assertion replace \(a_i\) by the total mass in block \(i\). Its least internal score is at most that mass by weighted CH, including the zero-mass case. Hence the minimum full score is at most the minimum base score at these masses. Apply (2.1) again. Adding arcs can only add witnesses. \(\square\)

For isolated base vertices handle their blocks separately, requiring the corresponding Gate 3 inequality within each such block. Indeed disconnected components contribute additively and each component minimum is at least the global minimum. The internal order hypothesis in (2.11) is explicit. For instance, it holds for every acyclic block by its sink and for every interval circulant with steps \(1,\ldots,k\) on at least \(qk+1\) vertices, where short positive step sums cannot wrap. No unrestricted internal CH assertion is needed.

## 3. Necessary structure of a Gate 3 failure

There are two distinct minimizations here. One concerns the order of an ordinary unweighted counterexample. The other concerns the order of a graph carrying a violating mass vector. The second minimum is at most the first by taking unit masses.

### 3.1. Exact deletion accounting

**Theorem 3.1.** Fix \(q\) and suppose an unweighted failure exists. Choose one of least order \(n\), then fewest arcs, with witnessing degree floor \(d\). It is \(d\)-out-regular and \(d\ge3\). Write \(|\Omega|\) for the sum of entries and \(\epsilon=(1+qd)n-|\Omega|>0\). Given any nonempty proper set \(X\), let \(D'=D-X\) and \(c=\max_{v\notin X}|O(v)\cap X|\), where \(O(v)\) denotes the successor set. Let \(L_X\) count the ordered mask entries touching \(X\), together with the outside entries for which **every** witness meets \(X\). A witness may be the diagonal, a walk in the specified direction and radius, or a common predecessor or successor. Then
\[
 \begin{aligned}
 L_X &=(1+qd)|X|+qc(n-|X|)-\epsilon-\sigma_X,\\
 \sigma_X&=|\Omega(D')|-[1+q(d-c)](n-|X|)\ge0 .
 \end{aligned} \tag{3.1}
\]
Thus the deletion bound with \(\sigma_X\) dropped is sharp exactly at equality on the remaining induced graph. For even \(q\), \(\epsilon\ge2\).

**Proof.** Deleting excess arcs preserves the degree floor and can only remove mask entries. Minimality in the number of arcs therefore forces regularity. The case \(d=0\) is covered by the diagonal. For \(1\le d\le2\) we have \(|H_j(v)|\ge jd\) for every \(1\le j\le s\). The first step is immediate. At later steps, a cycle inside \(H_{j-1}(v)\) already gives at least \(q+1\ge jd\) vertices. Otherwise the induced digraph has a sink, since repeatedly following outgoing arcs in a finite set would produce a cycle. Its at least \(d\) exits are new and cannot include \(v\) by short-return exclusion. This proves the induction. Summing the two radii and diagonal proves Gate 3. For general \(d\), regularity gives \(\delta^+(D')=d-c\). Every surviving witness is exactly a witness avoiding \(X\), so \(L_X=|\Omega(D)|-|\Omega(D')|\). Substitution and minimality give (3.1). For even \(q\) the mask is symmetric with diagonal one, so its sum and the target have the same parity. \(\square\)

In particular, if there is no incoming arc to \(X\) from its complement, all entries charged to \(X\), including those lost away from \(X\), must total strictly less than \((1+qd)|X|\). Restricting to a sink component alone does not justify averaging the uniform inequality over the original graph.

### 3.2. The active rows at minimum weighted order

**Theorem 3.2.** Suppose (2.1) fails and take a graph of least order \(n\) on which it fails. On the closed probability simplex maximize
\[
 \Phi(x)=\min_i(Mx)_i-x^\top Sx.
 \tag{3.2}
\]
Among maximizers choose one with the largest number of active rows \(J=\{i:(Mx)_i=m\}\), where \(m=\min_i(Mx)_i\). Then \(x>0\), and \(S\) is positive definite on
\[
 L=\{u:\mathbf1^\top u=0,\ (Mu)_i\text{ is constant over }i\in J\}. \tag{3.3}
\]
In particular \(|J|\) is at least the number of nonpositive eigenvalues of \(S\), counted with multiplicity, and at least \(1+\max(\Delta^+,\Delta^-)\). More precisely, for every set \(C\) on which \(S_{CC}\) is all ones, the map \(u\mapsto (Mu)_J\) modulo constants is injective on zero-sum vectors supported in \(C\). There is a probability vector \(y\) supported on \(J\) with
\[
 M^\top y-2Sx=(m-2x^\top Sx)\mathbf1 . \tag{3.4}
\]

**Proof.** The maximum exists by compactness and is positive. At a boundary point restrict to the positive support. The surviving scores are unchanged. Removing rows can only raise their minimum, and taking an induced subgraph can only remove mask witnesses. Thus a boundary maximizer contradicts least order.

For \(u\in L\) the active scores move together and the inactive scores remain strictly above them locally. Both signs of a small displacement are allowed. The linear coefficient of \(\Phi(x+tu)\) at \(t=0\) must therefore vanish and \(u^\top Su\ge0\). If this quadratic coefficient vanishes with \(u\ne0\), follow the positive ray up to the first new tie or the simplex boundary, which occurs in finite time since \(u\) has a negative coordinate. The objective remains constant to the endpoint. Either outcome contradicts the choice of maximizer. This proves (3.3).

There are at most \(|J|\) independent equations defining \(L\). The nonpositive eigenspace cannot meet \(L\) nontrivially by orthogonal diagonalization, giving the inertia bound. A zero-sum vector supported on \(C\) has zero quadratic form, so it cannot be a nonzero member of \(L\). Comparing dimensions gives \(|J|\ge|C|\). Each closed in-star and closed out-star is such a set by adjacency and common neighbors.

For (3.4), project the active gradients \(M_{i,*}^\top-2Sx\) orthogonally onto \(\mathbf1^\perp\). If their convex hull omits zero, its point \(v\) of least norm has \(v^\top w\ge\|v\|^2>0\) for every point \(w\) in the hull, by differentiating squared norm along the segment from \(v\) to \(w\). Moving a small positive distance along \(v\) would increase every active objective, with all inactive objectives still higher than the old minimum. This contradicts maximality. The convex coefficients giving zero supply \(y\), and pairing the unprojected equation with \(x\) gives the constant in (3.4). \(\square\)

### 3.3. Exact rational witnesses and return to unweighted graphs

**Corollary 3.3.** The maximizer above has a common denominator \(D_0\) bounded by
\[
 D_0\le (2n+2)!\,q^{2n+2}.
 \tag{3.5}
\]
A weighted failure of minimum order \(n\) thus yields an ordinary unweighted failure of order at most \(4qnD_0+n\). In particular the universal forms of (2.1) and Gate 3 are equivalent at each fixed \(q\).

**Proof.** The projected active rows are affinely independent. Indeed write \(R=M_{J,*}\). If \(R^\top w=c\mathbf1\) with \(\mathbf1^\top w=0\), pairing with \(x\) gives \(c=m\mathbf1^\top w=0\). The rows of \(M\) are independent, hence \(w=0\). In particular the multiplier in (3.4) is unique. Taking \(w=y_J\) gives unknowns \(x,m,w,c\) solving the square linear system
\[
 Rx=m\mathbf1,\qquad \mathbf1^\top x=1,\qquad
 R^\top w-2Sx=c\mathbf1,\qquad \mathbf1^\top w=1 .
 \tag{3.6}
\]
In a homogeneous solution the variation \(u\) of \(x\) lies in \(L\) by the first two equations. Pairing the third equation with \(u\) gives \(u^\top Su=0\) by the first, second and fourth homogeneous equations. Thus \(u=0\), and the variation of \(m\) is zero. Projecting the third equation now forces the variation of \(w\) to vanish by affine independence, then that of \(c\) vanishes as well. The coefficient matrix is integral since \(2S=\Omega+\Omega^\top\). Its entries have absolute value at most \(q\), and its order is at most \(2n+2\). Taking the absolute determinant as \(D_0\), Cramer's rule and the determinant expansion give (3.5). Pairing the third equation with \(x\) gives \(c=m-2x^\top Sx\). Hence the positive gap \(\gamma=m-x^\top Sx=(m+c)/2\) is at least \(1/(2D_0)\).

Set \(N=4nD_0\) and substitute a circulant with steps \(1,\ldots,Nx_i\) on \(a_i=qNx_i+1\) vertices at each vertex \(i\), using complete joins. All parameters are integral. Short internal walks cannot wrap, and any closed walk using an external arc collapses to a positive closed walk in the base. Each new outdegree is \(N(Mx)_i+d^+(i)\ge Nm\). As in the proof of Corollary 2.4 the new mask sum is at most \(a^\top Sa\), including isolated blocks for which the all-ones diagonal block is an upper bound. Since \(S\le J\),
\[
 a^\top Sa\le(qN)^2 x^\top Sx+2qNn+n^2
 <(qN)^2m\le(1+qNm)(qN+n).
 \tag{3.7}
\]
Indeed \(qN\ge n\) and \(qN\gamma\ge2qn>3n\). This is an unweighted failure, and the converse follows by taking unit masses. \(\square\)

The bound (3.5) depends on the unknown minimum order. It does not give an order-independent finite search for a universal proof.

## 4. Gate 5 with sparse joins and with one exceptional vertex

### 4.1. A transfer with incomplete joins

**Theorem 4.1.** Take a \(QFree(q)\) base and nonempty \(QFree(q)\) fibers. Between distinct fibers only arcs over base arcs are allowed. Fix any convex combination of the splits in (1.3), using the same combination throughout. Suppose \(p\) is a dual probability for the base and \(y_i\) is one for fiber \(i\). On each base arc \(i\to j\) impose the following condition, with a single \(0<\eta\le1\) for the entire graph.
\[
 \sum_{u\in i:\ u\to v}y_i(u)=\eta\quad(v\in j),\qquad
 \sum_{v\in j:\ u\to v}y_j(v)=\eta\quad(u\in i).                 \tag{4.1}
\]
Then \(Y(u)=p_i y_i(u)\) in fiber \(i\) is a dual for the same game. The joins need not be equal as matrices, the supports of the laws need not be full and no restriction on relative fiber sizes is imposed beyond (4.1).

**Proof.** A mixed closed walk projects to a nonempty closed walk by forgetting internal steps. Thus the graph is free and positive reach within a fiber through time \(q\) is exactly its internal reach. For a column \(v\in j\) the incoming arc term from outside its fiber is exactly \(\eta q(A_{\rm base}^\top p)_j\). If another fiber can reach \(j\) within the first radius, lift a fixed such path backwards from \(v\) through all but its first edge. Every intermediate choice is possible by (4.1), and the last choice exposes mass \(\eta\) in the starting fiber. Similarly each fiber reachable from \(j\) within the second radius exposes at least mass \(\eta\) by lifting forwards. There is one such charge per endpoint fiber in each ball, regardless of the number of paths. Writing \(L\) for the game used gives
\[
 (L^\top Y)_v\le p_j(L_j^\top y_j)_v+
                  \eta(L_{\rm base}^\top p)_j\le0 .           \tag{4.2}
\]
All slack consists of excess reached masses, plus the two nonpositive terms. Equality at \(v\) therefore requires and suffices that the base column bind, that the internal column bind when \(p_j>0\), and that every counted external fiber of positive \(p\)-mass in every positive-coefficient split expose exactly mass \(\eta\) in that ball. \(\square\)

For example take arbitrary powers \(C_N^{1,\ldots,b}\) with \(N>qb\). Their balls at radius \(a\le q\) have size \(ab\) in either direction by writing any positive advance up to \(ab\) as a sum of at most \(a\) steps. Thus the uniform law works for every split. In each fiber use an independent set, or another such power. Partition each fiber into \(k\) equal-size parts and for each base edge independently choose a union of \(l\) disjoint permutations between the part labels, \(1\le l\le k\), joining matched parts completely. Cyclic translations provide such permutations. This gives (4.1) with \(\eta=l/k\), and one dual works for every split, even under iteration. The density can tend to zero.

A second transfer uses only support. If \(Z\) is a subset of a free graph, every \(v\in Z\) has all its exits in \(Z\), and the induced graph has a dual, extend that dual by zero. Columns in \(Z\) can only gain negative ball terms and exterior columns have no supported incoming arc. Hence the assertion follows. More generally exterior columns may receive supported arcs if their two ball charges cover their demands, exactly as in Theorem 5.4.

### 4.2. An exact unweighted reduction

For \(q>2\) take any complementary radii \(1\le a\le b,\ a+b=q\), and let \(L=qA-(H_a+H_a^\top+H_b+H_b^\top)/2\). Put
\[
 \xi=([a=1]+[b=1])/2,\qquad c=q-\xi,\qquad
 \kappa=c-\xi>0.                                             \tag{4.3}
\]
In particular the middle pair gives \(G\). The distinction in (4.3) is whether a radius-one term changes with the arcs.

**Theorem 4.2.** For each such choice, failure of universal dual existence on \(QFree(q)\) is equivalent to the existence in that class of an unweighted graph with
\[
             L\mathbf1=\kappa e_v,\qquad
             \det L\ne0\ \text{if }\xi=0 .                    \tag{4.4}
\]
Another equivalent condition, free of determinant tests for every pair, is an unweighted graph with \(L\mathbf1=0\) admitting a permutation of missing arcs whose simultaneous insertion preserves freeness and every specified ball of radius at least two. Here a permutation means the ordered pairs \((u,\pi(u))\) of a bijection. This extends the construction in [V23, §4](../astra_ch_closure_ch3_ch4/report.md) to arbitrary complementary radii. The size of the graph can change.

**Proof, minimum failure.** Minimize order among strict failures and write \(D,L\) for the resulting graph and matrix. Any strict primal \(x\) has full support, since restriction to the support deletes rows, preserves the positive arc terms and can only decrease reach. Restriction to a sink strong component also preserves strict positivity since all deleted column entries in its rows are nonpositive. Thus \(D\) is strong. The minimum is not a singleton. If \(Lu\ge0\) with a negative coordinate in \(u\), move from \(x\) along \(u\) until the first coordinate vanishes. The image is still strictly positive, contrary to full support. Applying this argument to both signs of a null vector, and then to inverse columns, shows
\[
                     T=L^{-1}\ge0 .                          \tag{4.5}
\]
Its support is strongly connected. Otherwise a simultaneous permutation makes it properly block upper triangular, hence likewise its inverse. This is impossible since every arc is a positive entry of \(L\). All entries are rational.

**Building zero scores.** Choose an integer \(k\ge2\) clearing denominators so that \(n_i=\kappa k(T\mathbf1)_i\) are integers at least two. Replace type \(i\) by \(n_i\) independent clones with complete original joins. Write \(B_0\) for this graph and \(L_0\) for its game. All entries of a block are the corresponding original entry because short walks cannot return to a type, and walks between types lift freely. Thus \(L_0\mathbf1=\kappa k\mathbf1\).

Use \(h>qk\) cyclic layers, each a copy of \(B_0\). At each forward shift \(1,\ldots,k\) use all arcs except the matching of each individual clone label to itself. A walk crossing layers cannot close through length \(q\). For every \(2\le j\le b\), the external \(H_j\) is full at exactly the shifts \(1,\ldots,jk\). At shift one a missing pair is filled through an internal successor of the starting label, which exists and has a different label. At shifts \(2,\ldots,2k\) split the advance into two positive allowed shifts and avoid both endpoint labels at the intermediate layer. For larger shifts use the least possible number of allowed positive steps, choosing intermediate labels successively to avoid the previous label and, on the last choice, the final label too. Conversely the advance cannot exceed \(jk\). These arguments also hold if one shift-two matching is changed by a transposition, since two-step paths exclude at most two labels and shift one has not changed.

Full external joins would add zero row sum, by \(qk=ak+bk\). Each missing arc costs \(c\) at its tail and rebates \(\xi\) at its head, since only radius-one reach changes. Thus every row now has zero sum. Restoring the shift-one matching in all layers is a permutation insertion as specified. Conversely any such insertion raises every score by \(\kappa\), giving a strict primal after normalization.

**One exceptional row when \(\xi>0\).** On the shift from layer 0 to layer 2 transpose two matched targets, one with label \(i\). Denote by \(u,v,t\) the label \(i\) in layers \(0,1,2\). Then \(u\to t\) is present and \(u\to v,\ v\to t\) are missing. Replace the first arc by the latter two. All the specified balls of radius at least two stay full across their range. Indeed shift-one holes only disappeared, and the shift-two block excludes at most two entries per row and column, leaving intermediates since there are at least six labels. For longer advances the same successive choice excludes at most four labels. The changes in the outdegree and indegree vectors are both \(e_v\), giving (4.4).

Conversely assume (4.4) with \(\xi>0\). Replace every vertex by \(N\) independent clones and use more than \(q\) cyclic copies of this graph with complete shift-one joins. At each such join remove a perfect matching from the \(N\) copies of \(v\) to the \(N\) copies of each other type. Choose \(N\ge2\) so large that \(N\kappa>c(n-1)\), where \(n\) now denotes the order in (4.4). Each shift-one hole can be bypassed by an internal successor of \(v\) of another type, which exists by its positive row score. At longer shifts an intermediate of a type different from \(v\) can always be used, since at least one copy is available and it has no missing exits. All required larger balls are therefore unchanged. The scores become \(N\kappa-c(n-1)>0\) on type \(v\), and \(\xi>0\) on every other type. This gives a strict primal.

**One exceptional row when \(\xi=0\).** Use the original matching pattern and choose the number \(h\) of layers to be a sufficiently large prime. On a layer mode \(z^j\) with \(z^h=1\) the zero-score matrix acts by
\[
 F(z)=L_0-q S_k(z)I+g(z)J,\quad S_t(z)=\sum_{j=1}^t z^j,
 \quad g=qS_k-\tfrac12\sum_{t\in\{a,b\}_{\rm mult}}
              \big(S_{tk}(z)+S_{tk}(z^{-1})\big).             \tag{4.6}
\]
This follows by summing the blocks at their shifts. The modes form a basis by the finite geometric sum. In the space of vectors with zero sum within each type this acts by \(-q S_k(z)\), nonzero since \(S_k(1)=k\) and any other \(h\)-th root has order \(h>k\). On type-constant vectors it acts by
\[
 C_0-q S_k(z)I+g(z)\mathbf1 n^\top,\qquad
 C_0=L\operatorname{diag}(n_i),\quad n=(n_i)_i .               \tag{4.7}
\]
The matrix \(qk C_0^{-1}\) is nonnegative, irreducible and row-stochastic since \(C_0\mathbf1=qk\mathbf1\). Its fixed vectors are constant by propagation of a maximum along positive entries, taking real and imaginary parts separately. A positive stationary law exists by taking a convergent subsequence of Cesàro averages of any probability under the transpose. The limit is fixed by telescoping and its support is closed, hence full. Thus at \(z=1\), where \(g=0\), (4.7) has nullity one with positive left and right null vectors. The left law lifts by dividing each type weight by \(n_i\), repeating within the type and across layers.

At other modes the determinant in (4.7) is a nonzero Laurent polynomial as a function of \(z\). By multilinearity at most one column can come from the rank-one summand. The coefficient of its lowest possible power \(z^{-bk}\) is
\[
 -\frac{1+[a=b]}2\det(C_0)\,n^\top C_0^{-1}\mathbf1\ne0,      \tag{4.8}
\]
by replacing one column at a time in \(C_0\), or Cramer's rule. Its nonzero roots form a finite set independent of \(h\). Choose a prime larger than \(qk\) and the orders of all roots of unity in that set. Primes are unbounded since a prime divisor of one plus any finite product of primes is absent from the product. Hence only the constant mode contributes nullity. The whole matrix has rank one short of full, with positive left and right kernels. Its nonzero adjugate is a scalar times their outer product, so every cofactor is nonzero. Restoring any single matching arc adds \(q\) in just one matrix entry. Expansion in that entry gives nonzero determinant and the prescribed exceptional score. Finally from (4.4) with \(\det L\ne0\), the positive vector \(\mathbf1+\epsilon L^{-1}\mathbf1\) for sufficiently small \(\epsilon>0\) has strictly positive image. This finishes both equivalences. \(\square\)

A graph satisfying the score equation alone in the zero-rebate case has not been shown to violate the gate. Dropping the determinant there would require a further argument.


## 5. The parabolic window on transitive refinements

The unrestricted parabolic inequality and the strictly positive premise of Gate 5 have different behavior even on strong prime digraphs. We give an exact local threshold, first on a fixed base graph and then uniformly over all powers of directed cycles. Locality here concerns the **total mass of each block**. The passing result allows arbitrary finite numbers of atoms and arbitrary distributions inside each block.

### 5.1. An exact formula for finite chains

Take \(q>2\), \(m=q-2\), \(r=\lfloor q/2\rfloor\), \(s=\lceil q/2\rceil\). The normalization by \(m\) is specific to the pencil. At \(q=2\) the original game is simply \(A-A^\top\). Write
\[
 B=\tfrac12(H_r+H_r^\top+H_s+H_s^\top),\qquad
 U=A-A^\top,\qquad E=\frac{q(A+A^\top)/2-B}{m}.
 \tag{5.1}
\]
For \(w\ge0\), put \(h=w^\top Ew\). The parabolic inequality at \(\phi\) is
\[
 \sum_i w_i\big|((U+\phi E)w)_i\big|
 \ \ge\ (1+\phi^2/4)h.                                      \tag{5.2}
\]
Reversing all arcs changes the sign of \(U\) and preserves \(E\), so we work with \(0\le\phi<2\). At \(|\phi|=2\) the triangle inequality and \(w^\top Uw=0\) suffice. Define
\[
 t=\frac{2+\phi}{2-\phi},\qquad
 L_t=\frac{t+1}{2}U+(t-1)E
     =tA-A^\top-\frac{t-1}{m}(B-A-A^\top).
 \tag{5.3}
\]
Thus \(t=q-1\) gives \(L_t=\overline G_q\). Define \(\mathcal D_t\) to be the right side of (5.2) minus its left side, multiplied by \((t+1)^2/4\). For \(t>1\), set \(F_t(x)=x-(t^2-1)(-x)_+\). Then
\[
 \mathcal D_t(w)=\frac{1}{t-1}\sum_i w_i F_t((L_tw)_i).         \tag{5.4}
\]
Indeed \(2F_t(x)=(t^2+1)x-(t^2-1)|x|\), \(w^\top L_tw=(t-1)h\), and \((t+1)^2(1+\phi^2/4)/4=(t^2+1)/2\). In particular \(\mathcal D_t\le0\) is exactly the weighted \(t^2\)-clipping inequality. The definition via (5.2) is continuous at \(t=1\).

Replace every vertex \(i\) of a \(q\)-free base by a nonempty transitive chain, with all arcs from earlier to later atoms and full joins along base arcs. Use \(w_i\) for the block total, \(\widehat w\) for the individual masses and \(d=L_tw\) for the base scores. A short closed walk crossing blocks would project, after erasing internal steps, to a short positive closed walk in the base. Hence the refinement is \(q\)-free. No walk of length at most \(s\) can leave a block and return. Between distinct blocks a base walk lifts to any prescribed endpoints, and projection never increases walk length. Inside a block each positive ball relation is just the transitive order.

**Theorem 5.1.** The supremum of \(\mathcal D_t(\widehat w)\) over all finite chain refinements with block totals \(w\) is exactly
\[
 \mathcal J_t(w)=
 t w^\top Ew-\tfrac12\|d\|_2^2+
 \tfrac12\sum_i\big[(d_i-w_i)_+^2+(-d_i-tw_i)_+^2\big].         \tag{5.5}
\]
For an atom of mass \(u\) in block \(i\), let \(a\) be the mass earlier in its chain and let \(x=d_i+t(w_i-a-u)-a\) be its score. The difference between (5.5) and the finite deficit is the sum over the atoms of
\[
 \Psi_t(u,x)=\frac12
 \begin{cases}
 u^2-(u-x)_+^2 & x\ge0,\\
 t^2u^2-(tu+x)_+^2 & x\le0 .
 \end{cases}                                                \tag{5.6}
\]
Consequently equality with the supremum occurs exactly when every positive atom has score zero.

**Proof.** The score formula follows from (5.3) since the internal game is \(tA-A^\top\). On the mass interval \([0,w_i]\) put \(f_i(b)=d_i+t w_i-(t+1)b\). On the segment of our atom this line descends from \(x+tu\) to \(x-u\). For \(x\ge0\), integrating its negative part gives \((u-x)_+^2/[2(t+1)]\). Its integral without clipping is \(ux+(t-1)u^2/2\). Thus the integral of \(F_t(f_i)\) minus \(uF_t(x)\) is \((t-1)\Psi_t(u,x)\). For \(x\le0\) use \(F_t(z)=t^2z-(t^2-1)z_+\) and the positive triangle of area \((tu+x)_+^2/[2(t+1)]\). This gives the second line of (5.6).

Over the whole block the integral is
\[
 w_i d_i+\tfrac{t-1}{2}w_i^2
 -\tfrac{t-1}{2}\big[(w_i-d_i)_+^2-(-d_i-tw_i)_+^2\big].
\]
Expand \((w_i-d_i)_+^2=(w_i-d_i)^2-(d_i-w_i)_+^2\), sum over \(i\), divide by \(t-1\) and use \(w^\top d=(t-1)h\). This gives (5.5) and the exact difference for \(t>1\). Continuity gives both at \(t=1\). Each loss is between zero and \(t^2u^2/2\), and vanishes for \(u>0\) exactly at \(x=0\). Splitting each block into arbitrarily many equal atoms drives the total loss to zero. \(\square\)

The chain refinement in [D87, §2](../astra_w2_4_quadpe_all_s_and_global_bidir_ch3_ch4/report.md) converts a positive quadratic objective into a clipping violation at the center. Formulae (5.5)–(5.6) give the finite error and both truncation terms throughout the pencil.

**Corollary 5.2.** Suppose a base has a vector \(w^0>0\) with \(Ew^0=Uw^0=0\). Then (5.2) holds on every finite chain refinement for all block totals in some neighborhood of \(w^0\) if and only if
\[
                   2tE\ \preceq\ L_t^\top L_t .             \tag{5.7}
\]
When this holds, it suffices that \(w\ge0\) and \(-tw\le L_tw\le w\) coordinatewise. No normality assumption enters the criterion.

**Proof.** In this box the two positive parts in (5.5) vanish. The remaining form is \(w^\top(2tE-L_t^\top L_t)w/2\). The center is in the interior of the box and annihilates the symmetric matrix in this form. A direction of strict positivity therefore gives a strictly positive value in (5.5) at arbitrarily small nonzero perturbations of the center. The vanishing mesh error in Theorem 5.1 then gives a finite violation of (5.2). The reverse implication follows from the same identity. \(\square\)

### 5.2. Two sharp uniform thresholds

Let \(C_N^{1,\ldots,b}\) have vertices modulo \(N\) and forward steps \(1,\ldots,b\), where \(b\ge1\) and \(N>qb\). These graphs are \(q\)-free by total advance. In \(j\) steps or fewer, the positive advances are precisely \(1,\ldots,jb\) for \(j\le q\). Indeed an advance \(a\) is obtained in \(\lceil a/b\rceil\) steps by taking maximal steps and a final remainder. It follows that \(E\mathbf1=U\mathbf1=0\).

Use the multiset \(\mathcal K\) consisting of \(1,\ldots,r-1\) and \(1,\ldots,s-1\), retaining repetitions. Its size is \(m\). Write
\[
 D_2=\sum_{k\in\mathcal K} k^2,\qquad D_1=\sum_{k\in\mathcal K} k,\qquad
 W=D_2+2D_1,\qquad W_* =\frac{(D_2+D_1)^2}{D_2}.
 \tag{5.8}
\]

**Theorem 5.3.** For each of the following classes, (5.2) holds on every finite transitive refinement with block totals sufficiently close to the all-ones vector exactly in the parameter range shown. The neighborhood may depend on the base. On the passing side, the whole box of Corollary 5.2 works.

| Class of bases | Necessary and sufficient condition |
|---|---|
| All directed cycles \(N>q\) | \(tW\le (t+1)^2 m\) |
| All powers \(C_N^{1,\ldots,b}\), \(N>qb\) | \(tW_*\le (t+1)^2 m\) |

For either constant \(K\), the condition in terms of the original parameter is \((1-\phi^2/4)K\le4m\). On the failing side one can take arbitrarily large finite bases, positive rational masses and arbitrarily small deviations of block totals from one.

**Proof.** Let \(z=e^{i\theta}\), where initially \(z^N=1\), and set
\[
 P=\sum_{a=1}^b z^a,\qquad \beta=\operatorname{Im}P,\qquad
 c=\sum_{k\in\mathcal K}\operatorname{Re}((1-z^{kb})P).
\]
On the vector \((z^j)_{j=0}^{N-1}\), the adjacency has multiplier \(P\), and \(H_j\) has multiplier \(P\sum_{a=0}^{j-1}z^{ab}\). Hence the multipliers of \(E,L_t\) are \(c/m\) and \((t-1)c/m+i(t+1)\beta\), respectively. The modes are an orthogonal basis since geometric sums of nontrivial \(N\)-th roots vanish. Transposition conjugates the multipliers. Thus (5.7) is equivalent to
\[
             \frac{2tc}{m}\le
             (t-1)^2\frac{c^2}{m^2}+(t+1)^2\beta^2           \tag{5.9}
\]
on all modes. A strict reverse inequality on a complex mode gives a real direction by taking a nonzero real or imaginary part, since the symmetric form has a real multiplier there.

For \(b=1\) we have \(\beta=\sin\theta\). For every integer \(h\ge1\),
\[
        2(\cos\theta-\cos h\theta)
               \le (h^2-1)\sin^2\theta .                   \tag{5.10}
\]
At \(h=1\) this is equality. At \(h=2\) the difference of right and left sides is \((1-\cos\theta)^2\). The step from \(h\) to \(h+2\) follows from
\[
 2(\cos h\theta-\cos((h+2)\theta))
 =4\sin((h+1)\theta)\sin\theta\le4(h+1)\sin^2\theta,
\]
where \(|\sin(j\theta)|\le j|\sin\theta|\) follows by induction from the addition formula. Sum (5.10) at \(h=k+1\) to get \(2c\le W\beta^2\), proving sufficiency. At \(\theta=2\pi/N\) as \(N\to\infty\), the ratio \(2c/\beta^2\) tends to \(W\) by the second-order cosine expansion, while \(c^2/\beta^2\to0\). Dividing (5.9) by \(\beta^2\) proves necessity. In the passing range (5.10) is strict on every nonconstant mode for the summand \(h=2\). In the box, equality in (5.2) for positive block totals therefore requires constant totals and, by (5.6), exactly one positive atom per chain. These conditions also suffice.

For arbitrary \(b\), put \(u=b\theta/2\), \(v=(b+1)\theta/2\). Initially take angles with all denominators below nonzero. Then
\[
 P=e^{iv}\frac{\sin u}{\sin(v-u)},\qquad
 a_k=\frac{\sin(ku)}{\sin u},\qquad
 \delta=\frac{\sin(v-u)}{\sin v}.
\]
Writing \(X_k=\delta a_k\) and \(Y_k=\sin(ku+v)/\sin v\), the addition formula gives \(X_k+Y_k=a_{k+1}\). Also
\[
 \frac{\operatorname{Re}((1-z^{kb})P)}{\beta^2}
    =2X_kY_k ,
\]
because \(\cos v-\cos(v+2ku)=2\sin(ku)\sin(ku+v)\). Completing the square in the **same** \(\delta\) for all summands gives
\[
 \frac{2c}{\beta^2}
  =4\delta\sum_{k\in\mathcal K} a_k a_{k+1}
    -4\delta^2\sum_{k\in\mathcal K} a_k^2
  \le \frac{(\sum_{k\in\mathcal K} a_k a_{k+1})^2}
            {\sum_{k\in\mathcal K} a_k^2}.                  \tag{5.11}
\]
The denominator on the right is positive since \(a_1=1\). Let \(x_k=|a_k|\le k\), with coordinates indexed by occurrences in \(\mathcal K\), and put \(R=\|x\|_2\), \(S=\|x\|_1\). The identity \(a_{k+1}=a_k\cos u+\cos(ku)\) bounds the square root of the last expression by \(R+S/R\).

If \(R\ge\sqrt m\), then \(S\le\sqrt m R\le R^2\). The partial derivative of \(R+S/R\) in any nonnegative coordinate, taken from the right at zero, is
\[
             \frac{1+x_k(1-S/R^2)}{R}>0.
\]
Increasing the coordinates successively to \(k\) stays in this range and gives the upper bound \((D_2+D_1)/\sqrt{D_2}\). If \(R<\sqrt m\), Cauchy–Schwarz and arithmetic–geometric mean give
\[
 R+S/R\le 2\sqrt m\le 2\sqrt{D_1}
          \le \sqrt{D_2}+D_1/\sqrt{D_2}.
\]
Consequently \(2c\le W_*\beta^2\). After removing denominators this inequality extends to every angle by continuity, including \(\beta=0\). This proves the second sufficiency statement.

It remains to attain the bound in (5.11) while making the squared real part in (5.9) negligible. Fix \(\rho>0\) and consider temporarily the real angle \(\theta=2\pi/(b-\rho)\) with integer \(b\to\infty\). Then
\[
 u=\pi+\frac{\pi\rho}{b-\rho},\qquad
 v=\pi+\frac{\pi(1+\rho)}{b-\rho},\qquad
 a_k\longrightarrow(-1)^{k-1}k,\qquad
 \delta\longrightarrow-\frac{1}{1+\rho}.
\]
Moreover \(\beta=\sin u\sin v/\sin(v-u)\) is nonzero for large \(b\) and tends to zero. With \(y=1/(1+\rho)\), the exact left side in (5.11) tends to
\[
                    4y(D_2+D_1)-4y^2D_2 .                   \tag{5.12}
\]
Its maximum on \([0,1]\) is \(W_*\), attained at \((D_2+D_1)/(2D_2)\) because \(D_1\le D_2\). An endpoint maximum is approached with \(\rho>0\). If \(tW_*>(t+1)^2m\), fix \(\rho\) for which (5.12) already exceeds \((t+1)^2m/t\). Since \(2c/\beta^2\) stays bounded, \(c^2/\beta^2\to0\). Thus (5.9) reverses strictly for some fixed large \(b\). By continuity the strict reversal persists on an open interval of angles, which contains \(2\pi j/N\) for arbitrarily large \(N>qb\) by rounding \(N\theta/(2\pi)\) to a nearest integer. Corollary 5.2 and equal subdivisions give finite strict violations arbitrarily close in block totals to \(\mathbf1\). Rational positive masses can be taken by continuity of (5.2) on each fixed finite graph. Finally \(t/(t+1)^2=(1-\phi^2/4)/4\). \(\square\)

### 5.3. Location in the window and separation from Gate 5

At the lower boundary \(\phi^2/4=1-4/q\), failure for powers means \(W_*>q(q-2)\). At the Gate 5 parameter \(\phi=2(q-2)/q\) it means \(W_*>q^2(q-2)/(q-1)\). The following comparisons give strict failure at the former for **every \(q\ge5\)** and at the latter for **every \(q\ge7\)**.

For even \(q=2p+2\) and odd \(q=2p+1\), respectively, (5.8) gives
\[
 W_*=
 \begin{cases}
 4p(p+1)(p+2)^2/[3(2p+1)] & q=2p+2,\\
 p(p+1)^2(2p+1)^2/[3(2p^2+1)] & q=2p+1 .
 \end{cases}                                                \tag{5.13}
\]
Indeed, the sums of \(k\) and \(k^2\) from one to \(p\) are \(p(p+1)/2\) and \(p(p+1)(2p+1)/6\), as follows by differencing at consecutive \(p\). Take each sum twice for the even case, and subtract the last term once for the odd case. In the even case the lower-boundary ratio \(W_*/[q(q-2)]\) is \(1+(p-1)^2/[3(2p+1)]\), and the center comparison reduces to \(p^2-2p-2>0\), true for \(p\ge3\). In the odd case the lower comparison after clearing positive factors is
\[
 p(p+1)^2(2p+1)-3(2p^2+1)(2p-1)
 =2x^4+9x^3+16x^2+15x+9>0,\qquad x=p-2\ge0 .
\]
The center comparison reduces to \(2p^2(p-2)^2-6p+3>0\), true for \(p\ge3\) since \((p-2)^2\ge1\) and \(2p^2-6p\ge0\).

**Theorem 5.4.** Throughout the strict failing range of the second row of Theorem 5.3, the violations of (5.2) can be taken on arbitrarily large strong prime, two-sided irregular, nonnormal \(q\)-free graphs admitting an explicit dual for \(\overline G_q\). In fact the same dual works for every split \(qA-H_a-H_{q-a}^\top\), \(1\le a<q\).

**Proof.** Take a strict finite violation from the proof with the same number \(M\ge2\) of equal-mass atoms within each block, allowing different totals between blocks. For negative \(\phi\), reverse the core first and relabel the cycle and the chains in their new forward orders. At every core vertex \(u\) other than the last in its block, attach a private directed cycle
\[
             u\to p_{u,1}\to\cdots\to p_{u,q}\to u
\]
with all new vertices distinct and no further arcs. Strong connectivity follows from the core and the attachments. Every simple cycle meeting a private vertex is its private cycle, and no old pair gains reach through length \(q\). Thus freeness persists and setting the private masses to zero preserves the deficit. Continuity permits positive rational private masses, as well as positive rational block totals with equal subdivisions. Normalizing the overall mass preserves strictness by homogeneity.

For primeness, a module is a set whose members have identical incoming and outgoing incidences with every exterior vertex. If a nonsingleton module meets a private path, it contains that whole path. Indeed any exterior private predecessor or successor adjacent to a member has just one exit or entrance, respectively. The base vertex \(u\) must then belong too, as it distinguishes the first and last private vertices. Conversely including such a \(u\) forces its first private successor and then the whole path. With a whole path inside, an exterior core vertex adjacent to any core member would distinguish it from the private vertices. Connectivity of the core thus brings in the whole graph. The only remaining possible nonsingleton modules consist solely of last atoms. For the last atom in block \(j\), the blocks whose nonlast atoms send to it are the cyclic interval \([j-b,j]\). These proper intervals are distinct for distinct \(j\), and all blocks have nonlast atoms. This excludes the remaining possibility.

The first atom of a block has indegree \(bM+1\) and outdegree \(bM+M\). All private vertices have both degrees one. This proves both irregularities and nonnormality by the unequal diagonals of \(AA^\top\) and \(A^\top A\).

Finally give each last atom unit dual mass, then divide by \(N\). In a core column the contribution from other blocks before division is \(qb-ab-(q-a)b=0\), since all joins are complete and the positive balls meet exactly the indicated consecutive blocks. The last atom in the same block has no internal exit, so its contribution is nonpositive. In a private column there is no arc from any supported vertex, and all ball terms enter with negative sign. This proves the common dual assertion. \(\square\)

In particular the failure of unrestricted clipping at the center is compatible with a direct all-weights certificate for the very same graph. A strict primal for Gate 5 would pair strictly positively with the displayed dual, which is impossible. The threshold in Theorem 5.3 concerns chain refinements and a neighborhood in block totals. It does not assert a global passing interval outside the specified box.


### 5.4. Can averaging the radii improve this threshold?

**Corollary 5.5.** Among all convex mixtures of symmetric complementary pairs with positive radii, the middle pair maximizes the passing interval of Theorem 5.3, both for cycles and for their powers. In particular changing that mixture cannot repair the strict failures just proved.

**Proof.** Replace \(B\) by the corresponding average of \(B_a\) from (8.2) below. Replace the multiplicities in \(\mathcal K\) by the weighted average of the multiplicities for the individual pairs. The total weight is still \(m\), and there is positive weight at 1. Equations (5.1)–(5.10) use only linear sums over occurrences and the unchanged total weight in the coefficient of \(\operatorname{Re} P\). In (5.11) complete the same square with these weights and use the weighted norms. In the partial derivative the only new factor is the positive weight of the coordinate. Cauchy–Schwarz still gives \(S\le\sqrt m R\), and (5.12) follows by taking the limit in the finite weighted sum. Thus exactly the same thresholds apply using the weighted \(D_1,D_2\).

For either first or second powers, replacing \(a,b\) with \(a+1,b-1\) when \(a+1<b\) removes \(b-1\) and adds \(a\) to the multiset. Both moments are minimized at balance, also among mixtures. The expressions \(W=D_2+2D_1\) and \(W_*=D_2+2D_1+D_1^2/D_2\) are increasing in both variables on \(D_2\ge D_1>0\), by their partial derivatives. This proves the optimality statement. The common dual in Theorem 5.4 also survives every such mixture. \(\square\)


## 6. Gate 7 on its full kernel domain

Write \(K=C\operatorname{diag}x\), \(T_j=\operatorname{tr}(K^j)\), \(h=(qa-1)_+\). Here \(x\) is a probability, \(C\ge0\), \(C_{ij}+C_{ji}\le1\) including the diagonal, and \(Cx\ge a\mathbf1\). The binary hypothesis concerns only distinct indices. Multiplying the Lean target by \(q!\) gives
\[
 h^{q-1}\ \le\ \sum_{j=3}^{q}\frac{q!}{j(q-j)!}\,h^{q-j}T_j .
 \tag{6.1}
\]
The convention is \(h^0=1\) even at zero. Every trace is nonnegative by the closed-walk expansion. Also \(a\le x^\top Cx\le1/2\) by averaging the two orientations of each ordered pair. Thus \(h=0\) is automatic, including the entire extension to \(q=2\). The active proofs below take \(h>0\).

### 6.1. A smaller equivalent universal test

**Theorem 6.1.** For each fixed \(q\ge3\), the following three universal assertions are equivalent.

1. Equation (6.1) holds for all scalar soft kernels.
2. It holds for all binary-off-diagonal soft kernels as in Gate 7.
3. It holds for the adjacency matrices of prime directed Hamiltonian graphs of constant outdegree \(d\ge2\) having a vertex of indegree one, with uniform weights and \(a=d/n>1/q\).

In item 3 the graphs are oriented, strongly connected, in-irregular and nonnormal. The reduction requires the test on graphs that may have short cycles.

**Proof.** The first two implications follow by restriction. For the converse fix an arbitrary scalar input with \(h>0\). We construct test graphs with scores tending to \(a\) and normalized traces having upper limits at most \(T_j\) simultaneously for \(3\le j\le q\).

Assign \(N\) old vertices types with empirical proportions \(x^{(N)}\) satisfying \(\|x^{(N)}-x\|_1\le 2n/N\), where \(n\) is the fixed number of types. Rounding down and distributing the remaining vertices suffices. Independently on each unordered pair of distinct vertices of types \(i,k\), choose the two possible arcs and absence with probabilities \(C_{ik},C_{ki},1-C_{ik}-C_{ki}\), using any fixed ordering of the pair. This also works within one type.

Each outdegree divided by \(N\) has mean at least \(a-(2n+1)/N\). Its centered fourth moment is at most \(3/N^2\). Indeed, in the fourth power of a sum of independent centered variables of absolute value at most one, only a repeated single index and two repeated pairs contribute, giving at most \(N+6\binom N2\) before division by \(N^4\). Thus the probability of any row falling more than \(\epsilon\) below its mean is at most \(3/(N\epsilon^4)\), by summing the fourth-moment estimates over rows.

For old adjacency \(B\) put \(Z_j=N^{-j}\operatorname{tr}(B^j)\). An injective ordered \(j\)-tuple uses distinct unordered pairs around its circuit since \(j\ge3\). Its expected product equals the product of the corresponding entries of \(C\). A proportion at most \(\binom j2/N\) of tuples are noninjective. Two products on disjoint vertex sets are independent, and a proportion at most \(j^2/N\) of pairs of tuples share a vertex. Consequently
\[
 \left|\mathbb E Z_j-\operatorname{tr}\big((C\operatorname{diag}x^{(N)})^j\big)\right|
       \le \binom j2/N,\qquad
 \operatorname{Var} Z_j\le j^2/N .
 \tag{6.2}
\]
Taking \(\epsilon=N^{-1/8}\), the row error probability and the sum of the variance bounds divided by \(\epsilon^2\) tend to zero. The latter bounds the probability of any trace deviating by more than \(\epsilon\) from its mean, by applying the second-moment bound to each centered trace. Hence we can choose old graphs with \(Z_j\to T_j\) and every outdegree at least \(d+1\), where \(d=\lfloor N(a-2\epsilon)\rfloor\), for all sufficiently large \(N\).

Add \(\ell=\lceil\sqrt N\rceil\) markers on an induced directed cycle. Give each marker exactly \(d-1\) targets among the old vertices. We can choose these lists so that the incidence columns of old vertices are distinct and every column has between 3 and \(\ell-1\) ones. Indeed choose the lists independently and uniformly, writing \(p=(d-1)/N\). For two columns the chance of equality is
\[
 \left(1-\frac{2(d-1)(N-d+1)}{N(N-1)}\right)^\ell
 \le (1-2p(1-p))^\ell .
 \tag{6.3}
\]
For one column the chance of an inadmissible weight is \(p^\ell+\sum_{r=0}^2\binom\ell r p^r(1-p)^{\ell-r}\). Since \(p\to a\in(0,1/2]\), both bounds tend to zero even after multiplication by \(N^2\), as a fixed geometric decay in \(\ell\) dominates any polynomial. Summing them over all pairs and columns proves existence.

Choose an old first vertex targeted by the last marker and a different old last vertex outside the first marker's list. Force a directed path through all the old vertices from first to last in any order. Deleting conflicting reverse arcs costs each old vertex at most one outgoing arc. Add the arc from the old last vertex to the first marker. Trim each old row to \(d\) arcs, retaining its designated Hamiltonian successor. This gives an oriented Hamiltonian graph with outdegree \(d\) everywhere. A marker other than the first has indegree one. The mean indegree equals \(d\), so indegrees vary, and for the new adjacency \(B'\) the diagonal entries of \(B'(B')^\top\) and \((B')^\top B'\) differ at that marker.

To check primality, recall that each vertex outside a module must see all its vertices identically in both directions. A module containing two markers contains the entire marker cycle, since otherwise an outside marker with successor in the module distinguishes that successor from another marker in it. Nonconstant incidence columns then force all old vertices into the module. A module with no markers cannot contain two old vertices because their incidence columns differ. A module containing just one marker and some old vertex is split by another marker targeting that old vertex and different from both the contained marker and its cycle predecessor. The lower bound of three ones guarantees this choice. These exhaust all nontrivial possibilities.

Among old vertices only the added path arcs can increase a trace. Each such arc lies in at most \(jN^{j-2}\) ordered closed \(j\)-walks by specifying its position and the other vertices. The proportion of all tuples meeting a marker is at most \(j\ell/(N+\ell)\). Thus for new adjacency \(B'\),
\[
 (N+\ell)^{-j}\operatorname{tr}((B')^j)
 \le Z_j+j/N+j\ell/(N+\ell).
 \tag{6.4}
\]
As \(d/(N+\ell)\to a>1/q\), the graphs eventually qualify for item 3. Take upper limits on the right of (6.1), using (6.4) and the nonnegative coefficients, and take the limit on the left. This proves item 1. \(\square\)

This equivalence concerns the scalar trace inequality and its universal quantifier. A failure of that very inequality on a scalar fractional input would propagate to binary graphs. A block-operator example outside the scalar hypotheses, or a failure of a stronger derivative or coefficient inequality, does not supply such an input.

### 6.2. A sharp cubic bound from a distribution on rows

Hereafter let \(A\) be the off-diagonal binary part of \(C\), with zero diagonal. Set \(d_i=C_{ii}x_i\). A probability \(p\) on the rows passes criterion **F** when
\[
 \beta+q\|A^\top p\|_\infty\le1,\qquad \beta=\max_i p_i .
 \tag{6.5}
\]
For instance, the uniform law on any nonempty set \(R\) of \(m\) rows works if every column receives at most \((m-1)/q\) arcs from \(R\). The columns here range over the whole graph. There is no constraint on the outgoing arcs of unselected rows.

**Theorem 6.2.** For \(q>2\) define
\[
 c=(q-2)/2,\qquad t_*=\min(c,2),\qquad
 L_q=\frac{(1+t_*)^3}{q^3 t_*^2},\qquad
 J_q=\frac{3}{q(q-1)(q-2)} .
 \tag{6.6}
\]
Under F, for every allowed diagonal, law and minimum-score bound,
\[
 T_3\ \ge\ \sum_i d_i^3\ \ge\ L_q h^2\ \ge\ J_q h^2 .
 \tag{6.7}
\]
The constant \(L_q\) is optimal even on off-diagonal \(\mathrm{QFree}(q)\) graphs. In particular the cubic term alone proves (6.1).

**Proof.** Average the score constraints using \(p\). Then
\[
 h+\beta\le q\sum_i p_i d_i,\qquad
 \sum_i p_i d_i\le\beta/2,\qquad
 \left(\sum_i p_i d_i\right)^3
 \le\left(\sum_i p_i^{3/2}\right)^2\sum_i d_i^3
 \le\beta\sum_i d_i^3 .
 \tag{6.8}
\]
The middle bound uses \(2d_i\le x_i\). For the cubic estimate, normalize \(p_i^{3/2}\) and \(d_i^3\) separately to probabilities \(u_i,v_i\). Summing \(u_i^{2/3}v_i^{1/3}\le(2u_i+v_i)/3\) gives the bound, with equality exactly when \(u=v\). The scalar inequality follows from \(2s^3+t^3-3s^2t=(s-t)^2(2s+t)\) on cube roots. Finally \(\sum p_i^{3/2}\le\sqrt\beta\).

Thus \(0<t=h/\beta\le c\) and \(\sum d_i^3/h^2\ge(1+t)^3/(q^3t^2)\). The logarithmic derivative in \(t\) is \((t-2)/(t(1+t))\), giving (6.6). For \(c\le2\), \(L_q=1/[2(q-2)^2]\) and \(L_q\ge J_q\) is equivalent to \((q-3)(q-4)\ge0\), true for integer \(q\). For \(c\ge2\), \(L_q=27/(4q^3)\) and \(L_q/J_q=9(1-1/q)(1-2/q)/4>1\), as follows already at \(q=6\) and by monotonicity. The diagonal walks give the first inequality of (6.7). In (6.1) the \(j=3\) summand is \(h^{q-3}T_3/J_q\).

For sharpness take a directed cycle power on \(m=qk+1\) vertices with steps \(1,\ldots,k\), \(k\ge1\). A positive walk of length at most \(q\) advances between 1 and \(qk<m\) before reduction modulo \(m\), excluding a return. Take \(p,x\) uniform, \(C_{ii}=(1+t_*)/q\le1/2\) and \(a\) the common score. Then \(h=t_*/m\) and \(T_3=m((1+t_*)/(qm))^3=L_qh^2\). \(\square\)

**Positive equality.** For a specified witness \(p\) and \(h>0\), equality \(T_3=L_qh^2\) holds precisely under all the following conditions.

* \(p\) is uniform on its support \(R\) of size \(m\), and \(mh=t_*\).
* \(d_i=(1+t_*)/(qm)\) on \(R\) and \(d_i=0\) elsewhere.
* Every row of \(R\) has score \(a\), and \(q(A^\top p)_j=1-1/m\) for every \(x_j>0\).
* The positive \(x\)-support contains no directed triangle of \(A\).

Indeed equality in \(\sum p_i^{3/2}\le\sqrt\beta\) forces uniformity on the support, equality in the normalized cubic estimate fixes the diagonal vector up to scale, and the two score-averaging inequalities fix its scale and the stated tight rows and columns. The only remaining length-three walks besides pure diagonal holds are directed triangles, since opposite arcs are forbidden. These arguments also show sufficiency. If \(t_*=c\), the diagonal bound exhausts the total mass, giving \(x=p\) and half-diagonal on \(R\). The induced digraph there then has both degrees \((m-1)/q\). For equality in the full (6.1) one needs in addition \(q=3\), since a positive hold gives \(T_4>0\) whenever the fourth term is present. At \(q=3\) the two constants in (6.6) agree and there are no further terms.

### 6.3. Heterogeneous recursive substitution

**Theorem 6.3.** Start with any graphs passing F. Repeatedly take a directed cycle of length \(m\ge q+1\) and replace its vertices by arbitrary previously obtained graphs. The only allowed arcs between cells go from a cell to its successor, with any subset of those arcs permitted. Arbitrary arc deletions within the graphs are also permitted. On every resulting graph, for arbitrary cell masses, internal probabilities and allowed diagonal, (6.1) holds. In fact, for \(q>2\),
\[
 \sum_v (C_{vv}x_v)^3\ \ge\ \widetilde L_q h^2,\qquad
 \widetilde L_q=
 \begin{cases}
 L_q & 0<c\le1,\\
 27/(4q^3)&c>1 .
 \end{cases}
 \tag{6.9}
\]
No girth assumption is needed at the leaves. When all leaves are \(\mathrm{QFree}(q)\), every output is also \(\mathrm{QFree}(q)\), since a closed walk leaving a cell uses at least \(m\) crossing arcs.

**Proof.** Criterion F survives arc deletions, and at a recursive stage deletions simply restrict the child graphs and the allowed joins. Theorem 6.2 supplies the initial bound. For the induction let \(X_i\) be the mass of cell \(i\), with indices cyclic. We use two estimates according to the size of \(c\).

**The range \(0<c\le1\).** Assume \(h>0\). Put
\[
 u_i=mX_i,\quad t=mh,\quad A_0=(m+t)/q,\quad
 f_i=m+t-u_i-q u_{i+1}.
 \tag{6.10}
\]
Every positive-mass cell has a row of internal score at most \(X_i/2\), by the pair bound averaged with its conditional probability. At zero cell mass every internal score is zero. In all cells the external score is at most \(X_{i+1}\). Hence
\[
 u_{i+1}+u_i/2\ge A_0,\qquad f_i\le c u_i .
 \tag{6.11}
\]
Averaging gives \(m+t\le3q/2=q+1+c\). Since \(m\ge q+1\) and \(t>0\), we have \(m=q+1\) and \(t\le c\). Write \(E\) for uniform average on the cells and \(\|z\|_2=(E z^2)^{1/2}\). Then \(Eu=1\) and \(Ef=t\).

For \(u_i>0\) the conditional internal minimum score is at least \((a-X_{i+1})/X_i\), with positive excess \((f_i)_+/u_i\). Multiplying the inductive bound by \(X_i^3\) and summing gives
\[
 \sum_v d_v^3\ \ge\ \frac{L_q}{m^3}\sum_i u_i(f_i)_+^2 .
 \tag{6.12}
\]
The zero-mass summands are zero. We prove \(E u f_+^2\ge t^2\) with equality precisely for \(u\equiv1\).

First, let \(e_i=u_{i+1}+u_i/2-A_0\ge0\), so \(\sum_i e_i=m(c-t)/q\). Iterating \(u_i=A_0+e_{i-1}-u_{i-1}/2\) around the cycle gives
\[
 u_i=\frac{2A_0}{3}+
 \frac{\sum_{r=0}^{m-1}(-1/2)^r e_{i-1-r}}{1-(-1/2)^m}
 \ \ge\ \frac{2(m+t)}{3q}-\frac{8m(c-t)}{15q}
 \ \ge\ t/c .
 \tag{6.13}
\]
Indeed \(m\ge4\), each coefficient in the numerator is at least \(-1/2\), and the denominator is at least \(15/16\). The intermediate lower bound is affine in \(t\), positive at zero and equal to one at \(c\).

Now put \(s=f_+-t\), \(k=f_-\), \(b=\|s\|_2\), \(z=\|k\|_2\), \(D=m(c-t)\). Then \(Es=Ek\). From (6.11), \(\sum k_i=\sum (f_i)_+-mt\le D\), so \(z^2\le D E k\). The cyclic shift \(P\) given by \((Pu)_i=u_{i+1}\) preserves the norm, and \((I+qP)(u-\mathbf1)=k-s\). The reverse triangle inequality yields
\(\|u-\mathbf1\|_2\le(b+z)/(q-1)\). Consequently
\[
 \begin{aligned}
 E u f_+^2-t^2
 &=E u s^2+2tE(u-1)s+2t E k\\
 &\ge \left(\min_i u_i-\frac{2t}{q-1}\right)b^2
       -\frac{2tbz}{q-1}+2t E k\\
 &\ge \left(\min_i u_i-\frac{2t}{q-1}
                  -\frac{tD}{2(q-1)^2}\right)b^2 .
 \end{aligned}
 \tag{6.14}
\]
For the last step complete the square in \(z\) using \(E k\ge z^2/D\) if \(D>0\). For \(D=0\) we have \(k=0\). The subtracted coefficient times \(c/t\) is at most
\[
 \frac{2c}{q-1}+\frac{mc^2}{2(q-1)^2}
 \ \le\ \frac23+\frac5{18}=\frac{17}{18},
 \tag{6.15}
\]
since \(m\le5\) and \(c/(q-1)\le1/3\). By (6.13) the coefficient of \(b^2\) in the last line of (6.14) is strictly positive. Equality therefore gives \(s=0\), then \(k=0\) by its mean and \(u=\mathbf1\) by the norm estimate. Conversely constant \(u=\mathbf1\) gives \(f=t\). Combining (6.12) and (6.14) proves (6.9).

**The range \(c>1\).** Here \(q\ge5\). We propagate this sufficient condition on a probability \(p\) and scalar \(\lambda\) through the entire construction. We require
\[
 0<\rho(p):=\left(\sum_v p_v^{3/2}\right)^2
 \le\lambda\le1,\qquad qA^\top p\le(1-\lambda)\mathbf1 .
 \tag{6.16}
\]
At the leaves take \(\lambda=\beta\) in (6.5). As in (6.8), (6.16) gives
\[
 \sum_v d_v^3\ge \frac{(h+\lambda)^3}{q^3\rho(p)}
 \ge\frac{27 h^2}{4q^3}.
 \tag{6.17}
\]
The last estimate minimizes \((1+t)^3/t^2\) over all \(t=h/\lambda>0\). Throughout \(c>1\) it strictly improves on \(J_q h^2\) because \(9(q-1)(q-2)-4q^2=5(q-5)^2+23(q-5)+8>0\) for \(q\ge5\). Theorem 6.2 initializes (6.9) since \(L_q\) minimizes over a smaller interval.

To propagate (6.16), it suffices to treat \(m=q+1\). For larger \(m\), partition the cycle into \(q+1\) consecutive nonempty groups and within each group use the last cell's probability extended by zero. Its rows have no arcs to earlier cells of the group, so the same \(\lambda_i\) works there. Between groups only successor joins occur.

Let \(p^{(i)},\lambda_i\) witness (6.16) on the \(m=q+1\) children. Solve
\[
 q b_{i-1}+(1-\lambda_i)b_i=1,\qquad
 p_i=b_i/\sum_j b_j,\qquad \lambda=1-1/\sum_j b_j .
 \tag{6.18}
\]
Indeed the update \(b'_{i-1}=(1-(1-\lambda_i)b_i)/q\) preserves the box \([(q-1)/q^2,1/q]^m\) and multiplies maximum distances by at most \(1/q\). Iteration converges since the successive differences are bounded by a geometric series. Its limit is the unique fixed point. Summation gives \(m\lambda=\sum_i p_i\lambda_i>0\). Put mass \(p_i p_v^{(i)}\) on vertex \(v\) in child \(i\). A column there receives at most \(q p_{i-1}+(1-\lambda_i)p_i=1-\lambda\) after multiplication by \(q\).

For the remaining estimate put \(u_i=mp_i\), \(R^2=E\lambda_i u_i=m\lambda\le1\), \(v_i=\sqrt{\lambda_i u_i}/R\). Thus \(Eu=E v^2=1\), and
\[
 q u_{i-1}+(1-\lambda_i)u_i=m-R^2,\qquad
 q(u_{i-1}-1)+(u_i-1)=R^2(v_i^2-1).
 \tag{6.19}
\]
Taking norms as before and using \(u_i\le(m-R^2)/q\) gives
\[
 \|u-\mathbf1\|_2
 \le \frac{R\sqrt{(m-R^2)/q}+R^2}{q-1}\|v-\mathbf1\|_2
 \le \frac{2}{q-1}\|v-\mathbf1\|_2 .
 \tag{6.20}
\]
In the last step \(R^2(m-R^2)\le m-1=q\), since the function \(r(m-r)\) increases on \([0,1]\). Hence
\(Euv\le Ev+2\|v-\mathbf1\|_2^2/(q-1)\le1\), using \(1-Ev=\|v-\mathbf1\|_2^2/2\). For the product probability \(p'\) just constructed,
\[
 \sqrt{\rho(p')}=\sum_i p_i^{3/2}\sqrt{\rho(p^{(i)})}
 \le\sum_i p_i^{3/2}\sqrt{\lambda_i}
 =\frac{R}{\sqrt m}Euv\le\sqrt\lambda .
 \tag{6.21}
\]
This proves the propagation of (6.16), completing the induction. Finally \(\widetilde L_q\ge J_q\), so the pure diagonal contribution to the cubic term suffices in (6.1). \(\square\)

**Equality and active inputs.** For \(h>0\), equality in (6.1) on this recursive class forces \(q=3\). Indeed (6.9) ensures that some diagonal hold is positive, making the fourth term strictly positive whenever present. When \(q=3\), equality in (6.1) is equivalent to the following recursive conditions.

* At a leaf impose the equality conditions of Theorem 6.2, using the conditional law and the score bound passed to it.
* At each internal node the length is \(q+1\), all child masses are \(1/(q+1)\) relative to the node, and every child attains equality for its conditional law at the bound \(a_i=(a-X_{i+1})/X_i\) formed with the node's own \(a\) and masses.

In fact equality forces equality in (6.14), hence uniform cell masses. All child excesses then equal \(t>0\). Equality in the sum (6.12) forces equality in every child bound. A crossing triangle cannot occur as the outer cycle has length greater than three. Thus the cubic trace is the sum of the internal cubic traces scaled by \(X_i^3\), and the same steps prove sufficiency. As throughout, the given rows must satisfy the original minimum-score bounds. In particular a row tight at its conditional bound must actually reach all positive mass of the successor cell.

For a family with strictly positive excess and unequal masses take \(q>2\), \(m=q+1\), complete successor joins, and at position \(i\) the cycle power of Theorem 6.2 of size \(n_i=qk_i+1\). Use half-diagonals and uniform conditional laws. The internal score is
\[
 r_i=\frac{k_i+1/2}{n_i}=\frac1q+\frac{q-2}{2qn_i}.
 \tag{6.22}
\]
There is a unique vector \(b\in[1/2,1]^m\) satisfying \(b_{i+1}=1-r_i b_i\), by the same geometric iteration as in (6.18), since \(0<r_i\le1/2\). Taking \(X_i=b_i/\sum_j b_j\) gives common score \(a=1/\sum_j b_j\). Summing the recurrence yields \(m=\sum_i(1+r_i)b_i>(1+1/q)\sum_i b_i\), so \(h>0\). If the sizes vary the masses cannot all coincide, by the recurrence. Every short return is a pure hold because the off-diagonal graph is \(\mathrm{QFree}(q)\).

## 7. Marked returns and a finite test for the entire resolvent interval

### 7.1. The same moments in two different inequalities

Take \(q>2\), \(1/q\le a\le1/(q-1)\) in this section. We use the positive-axis resolvent \(K_R=K(I-RK)^{-1}\) for \(R\ge0\) inside the convergence interval of \(\sum_{j\ge0}R^jK^j\). No diagonalizability is needed. Within the interval multiplication of absolutely convergent series is valid. Also \(R<1/a\), since \(K\mathbf1\ge a\mathbf1\) gives \(K^j\mathbf1\ge a^j\mathbf1\), so the row sums of the series would diverge otherwise.

For each vertex \(i\), let \(f_{i,j}\) be the total weight of \(j\)-step walks starting at \(i\) and returning there for the first time at step \(j\). Each arc has weight \(K_{uv}\), including holds. Put \(f_i(z)=\sum_{j\ge1} f_{i,j}z^j\). Formal power series give
\[
 \sum_{j\ge0}(K^j)_{ii}z^j=\frac1{1-f_i(z)},\qquad
 F(z)=\sum_{j\ge3}\frac{T_j}{j}z^j,\qquad
 q![z^q]e^{hz}F(z)=\sum_{j=3}^q\frac{q!h^{q-j}}{j(q-j)!}T_j. \tag{7.1}
\]
Indeed nonempty returns split uniquely at the first visit back, which gives the first geometric recurrence, and the third identity is ordinary coefficient multiplication. Equivalently, with a separate mark \(u\) for each excursion at a fixed root, the rooted series becomes \(1/(1-u f_i(z))\). Deleting \(i\), let \(K_{\hat i}\) be the remaining submatrix and \(b,c\) its incoming column from the perspective of a return to \(i\) and outgoing row from \(i\), respectively, so \(b=K_{\hat i,i}\), \(c=K_{i,\hat i}\). Then
\[
 f_i(z)=zK_{ii}+z^2 c(I-zK_{\hat i})^{-1}b,\qquad
 F'''(R)=2\operatorname{tr} K_R^3
   =\sum_{j\ge3}(j-1)(j-2)T_j R^{j-3}.                         \tag{7.2}
\]
The first equation lists the steps between exit and re-entry. In the second there are \(\binom{j-1}{2}\) ways to write \(j\) as a sum of three positive powers in \(K_R^3\). These are finite-matrix forms of the marked renewal calculation. Truncating any \(f_i\) coefficientwise from below gives lower bounds on both right sides by nonnegativity. For instance if \(K\) has a free off-diagonal support, then \(f_i(z)=zK_{ii}\bmod z^{q+1}\), and the exact short traces are \(\sum_iK_{ii}^j\).

The actual Gate 7 compares the **coefficient** in (7.1) to \(h^{q-1}\). The analytic comparison called L09 compares (7.2) to \(\mathcal B_q'''(R,a)\). We use the [Lean Taylor convention](../../../LeanCH/DATG/AnalyticResolventDATG.lean#L29)
\[
 \mathcal B_q'''(R,a)=\sum_{j\ge3}\frac{b_j}{(j-3)!}R^{j-3},
 \qquad b_j=-(ja-1)\sum_{k=0}^{q-1}(-1)^k\binom jk(1-ka)^{j-2}. \tag{7.3}
\]
This is an entire series by the factorial denominator and the finite sum at fixed \(q\). On a graph with \(T_3=\cdots=T_{q-1}=0\), L09 near zero implies (1.5) by comparing the leading terms using (7.4) below. In particular a free zero-diagonal input with \(a>1/q\) cannot pass L09 in this window. We make no inference from a pointwise analytic inequality to coefficientwise positivity for general kernels.

### 7.2. The sign change and an exact polynomial certificate

**Theorem 7.1.** For the entire indicated score window,
\[
 b_j=0\quad(3\le j<q),\qquad b_q=(qa-1)^{q-1},\qquad
 \operatorname{sgn} b_j=\operatorname{sgn}(2-ja)\quad(j>q).     \tag{7.4}
\]
Consequently the positive part of the benchmark has a finite coefficient cutoff. For any \(D\ge2q-1\), the following polynomial being nonnegative on \([0,1/a]\) suffices for L09 throughout the positive convergence interval.
\[
 P_D(R)=\sum_{j=3}^D
   \left((j-1)(j-2)T_j-\frac{b_j}{(j-3)!}\right)R^{j-3}.          \tag{7.5}
\]
One may replace any of these \(T_j\) by lower bounds from first returns.

**Proof.** The \(j\)-th finite difference of a degree \(j-2\) polynomial vanishes since each difference lowers the degree. Expanding the difference, the sum in (7.3) is zero through order \(q-1\), and at \(q\) only the omitted last term has to be subtracted. This gives the first two claims.

Let \(g_j\) denote the \(j\)-fold convolution of the indicator of \([0,a]\) with itself. For \(j\ge2\),
\[
 g_j(x)=\frac{1}{(j-1)!}
       \sum_{k=0}^{j}(-1)^k\binom jk(x-ka)_+^{\,j-1}.          \tag{7.6}
\]
For \(j=2\) the overlap length is the triangular function given by this formula. Integrating \(g_j\) from \(x-a\) to \(x\) gives the next formula by the binomial recursion. Each \(g_j\) is symmetric about \(ja/2\), positive on the interior of its support \([0,ja]\), and strictly increasing up to that center within the support. Indeed this holds for \(g_2\), and \(g_j'(x)=g_{j-1}(x)-g_{j-1}(x-a)\) is strictly positive for \(0<x<ja/2\). Here \(x\) is inside the previous support and is strictly closer to its center than \(x-a\), which may even be outside. Symmetry gives the opposite sign on the other side. For \(j>q\) one has \(0<1<ja\). In (7.6) differentiated at one, the terms \(k\ge q\) vanish and the other bases are nonnegative. Thus \(b_j=-(ja-1)(j-2)!\,g_j'(1)\), proving (7.4). For \(j\ge2q\) this coefficient is nonpositive while \(T_j\ge0\), so the omitted difference in (7.5) is nonnegative at every admissible \(R\). \(\square\)

A further consequence is a unique positive zero of \(\mathcal B_q'''\) whenever there is a positive coefficient. Indeed divide the series by \(R^{j_0-3}\) for the last strictly positive index \(j_0\). The positive terms are nonincreasing for \(R>0\), and the negative terms strictly decrease in sum. The quotient is positive near zero and tends to minus infinity by just one later negative term. The existence of a positive coefficient follows from \(b_q>0\) if \(qa>1\), and otherwise from \(q+1<2q\) in (7.4). This gives the all-order sign and root claim independently of the finite checks.

For clarity, the polynomial test in the verifier uses the following finite identity. Write \(P_D(l+(r-l)y)=\sum_{j=0}^{n}c_jy^j\) on an interval \([l,r]\), with degree bound \(n=D-3\). Its coefficient in the basis \(\binom nk y^k(1-y)^{n-k}\) at \(k\) is
\[
 b'_k=\sum_{j=0}^k c_j\binom kj/\binom nj .                    \tag{7.7}
\]
Indeed summing the basis elements against \(\binom kj\) gives \(\binom nj y^j\) by the binomial theorem. The basis is nonnegative, sums to one and is strictly positive in the interior. Checking all \(b'_k\ge0\) with a positive final coefficient on each subinterval proves positivity for \(0<R\le1/a\), allowing zero at the initial endpoint. Exact bisection does not change the represented polynomial. The replay tests (7.5) directly on 36 kernels in §9, in addition to the coefficient inequality (1.5).

## 8. Two weighted CH tests and strict separations

Here are two tests with no prescribed support, partition, auxiliary graph or choice of root. Each is a finite linear feasibility problem. The difference between paying the diagonal with a single bound and requiring a single law for a family of distance games is essential.

### 8.1. Construction and rigidity

**Test F** is the concentration criterion (6.5). Equivalently one finds \(p\in\Delta,\ \beta\ge0\) satisfying
\[
           p_i\le\beta,\qquad q(A^\top p)_i\le1-\beta
           \quad\text{at every }i.                           \tag{8.1}
\]
The two upper bounds yield \(M^\top p\le\mathbf1\). The same price \(\beta=\max p_i\) controls the sharp cubic trace estimate in §6.

**Test G** asks for a common positive probability \(y\) for all the symmetric complementary games and all real skew parameters. Put \(B_a=(H_a+H_a^\top+H_{q-a}+H_{q-a}^\top)/2\). Only the following finite system is needed.
\[
 Ay=A^\top y,\qquad qAy\le B_a y\quad(1\le a<q),\qquad y>0.
                                                               \tag{8.2}
\]
Indeed the game matrices are \(q(A+A^\top)/2-B_a+\lambda(A-A^\top)\). A common dual for every real \(\lambda\) must annihilate the skew coefficient by letting \(\lambda\) tend to both infinities. Conversely that condition makes all the dual tests identical at each radius. Positivity can be implemented by maximizing a common lower bound on the coordinates. Taking \(a=r,\lambda=q/2\) and using (1.3) proves weighted CH. Test G is a sufficient condition for the capstone game. Failure of G alone gives no counterexample to that game. For either test a completely finite construction is to enumerate maximal independent sets of binding linear constraints, solve the resulting square systems and check the inequalities. To justify this procedure use a bounded feasible region, restricting \(\beta\) or the common lower bound to \([0,1]\). At an optimum with maximum active rank, a nonzero direction preserving the binding constraints would allow a small displacement in either direction. The objective must be constant there, and moving to the next boundary increases rank, a contradiction. The same argument with constant objective handles feasibility.

**Theorem 8.1.** On graphs passing F, positive equality holds exactly when every indegree is \((n-1)/q\) and \(M^{-1}\mathbf1>0\). The unique dual is then uniform. On graphs passing G, positive equality holds exactly when \(B_a=J-I\) for every radius and \(qAy=B_a y\) everywhere for the witnessing law. Both equalizers then equal \(y\).

**Proof.** Any positive primal attaining one forces all columns of the supplied dual to bind, by pairing. In (8.1) this requires every \(p_i=\beta=1/n\) and equality in every incoming bound. Conversely constant indegrees give \(M^\top\mathbf1=n\mathbf1\), and \(x=M^{-1}\mathbf1>0\) has sum one upon multiplication by \(\mathbf1^\top\). In (8.2), \(M^\top y=My\le y+B_a y\le\mathbf1\). Binding and \(y>0\) force every nonnegative entry of \(J-I-B_a\) to vanish, as well as the stated ball equalities. Conversely these imply \(My=M^\top y=\mathbf1\). Uniqueness follows from (1.1). \(\square\)

Every \(C_{qk+1}^{1,\ldots,k}\) realizes both equalities. Each pair of complementary radii sees precisely the other \(qk\) positions by the advance argument of §4. Complete nesting of these equality graphs, with any finite number of levels and unequal child orders, realizes G with genuinely nonuniform laws. At each node split its mass uniformly between children and then apply their laws. The external weighted entrances and exits agree and the external complementary balls cover every other child. Internal loads scale by the mass of the child, so the two full loads equal one by induction. This supplies exact positive equality even when F is impossible by Theorem 8.1.

### 8.2. F passes strictly, G fails

For every even \(m>q\) set \(s_0=2m,\ n=s_0+m+1\). Start with the directed \(n\)-cycle \(0,1,\ldots,n-1,0\) and give every \(i<s_0\) an arc to \(s_0\), counting the existing arc once. Call this graph \(D_1\). The same proof below also applies to \(s_0=2\) at the same \(m\).

**Theorem 8.2.** These graphs are strong, prime, irregular in both degrees, nonnormal and free. F gives \(v_q\le(q+1)/(m+1)<1\), whereas G fails. The uniform dual fails for \(s_0=2m\) and passes for \(s_0=2\) if \(m\ge2q\).

**Proof.** The spanning cycle gives strength. Except for its wrap arc every arc increases the index, and a cycle must traverse the segment from \(s_0\) through \(n-1\) to zero and return to \(s_0\). Its length is at least \(m+2\). Both degrees vary, and at zero the two degrees differ, witnessing unequal diagonal entries of \(AA^\top\) and \(A^\top A\). In a proper nonsingleton module choose the first member following an exterior vertex around the spanning cycle. That vertex must send to the whole module. Its at most two exits force the module to consist of \(i+1<s_0\) and \(s_0\) for some \(i\). The exterior vertex \(s_0+1\) receives from just one of those two, a contradiction.

The \(m+1\) tails \(s_0,\ldots,n-1\) have pairwise disjoint singleton exits. Their uniform law has both upper bounds \(\max p_i=\|A^\top p\|_\infty=1/(m+1)\), proving the strict claim. Balance in (8.2) at \(s_0\) requires \(y_{s_0+1}=\sum_{i<s_0}y_i\). The remaining consecutive equations \(y_{j-1}=y_{j+1}\) for \(s_0<j<n\), with indices modulo \(n\), give \(y_{s_0+1}=y_0\) since \(m\) is even. Positivity is impossible. Finally uniform dual feasibility is \(1+q\Delta^-\le n\), with \(\Delta^-=s_0\), which gives the stated comparisons. \(\square\)


### 8.3. G passes strictly in game value, F fails for every law

Fix \(d\ge4\). Let \(k=qd+1,\ b=\min(q,3)\). In a directed \((q+1)\)-cycle replace the first \(b\) consecutive vertices by copies of \(C_k^{1,\ldots,d}\), called large blocks. The remaining blocks are singletons. Join each block completely to the next except that between two large blocks the perfect matching of equal labels is deleted. Use no other arcs. Call this graph \(D_2\), and put
\[
                    \alpha=1-1/k,\qquad \delta=d/k .          \tag{8.3}
\]

**Theorem 8.3.** These graphs are strong, prime, irregular in both degrees, nonnormal and free. They have a witness to (8.2) and satisfy \(v_q<1\). They fail (8.1) even with unrestricted row laws.

**Proof.** Each block is strong, consecutive joins are nonempty and any mixed return uses at least \(q+1\) crossing arcs. The internal powers are free by advance. The first large block has indegree \(d+1\) and outdegree \(d+k-1\) at each member. The last large block has these degrees interchanged. This gives both irregularities, and the diagonal of the normality equation fails. Since \(n=bk+q+1-b\), the uniform bound fails as well. Indeed
\[
        1+q(d+k-1)-n=(q-b)(k-1)+q(d-1)>0 .
\]

If a module meets more than one but fewer than all blocks, take a met block preceded by a disjoint one. An outside predecessor in that preceding block sends to a member but cannot send to any other met block. If a module meets all blocks, any outside vertex sends to no vertex of the preceding block and receives from none of the next. Modularity would disconnect it in both directions from the module, impossible for a proper such set by strength. Within a single large block any two labels are distinguished by a vertex of one neighboring large block, using the missing matching. This proves primeness.

For the witness to (8.2) use uniform conditional mass in each block. When \(b=3\) give the middle large block mass \(1/\alpha\) and every other block mass 1. When \(b=2\) give both large blocks mass 1 and the singleton mass \(\alpha\). Divide by the total when finished. Internal weighted indegrees and outdegrees agree, and every symmetric complementary ball contributes exactly \(q\) times the internal weighted degree, by the tight powers. No short walk can leave and return to a block.

When \(b=3\), at every vertex except in the middle block the external incoming and outgoing masses both equal 1. In the middle they are both \(\alpha\). Along the cycle a target block two or more steps away and at most \(q-1\) steps away is reached in full in that many steps, in the indicated direction. For two steps there is either a singleton intermediate with both joins full, or at most two intermediate labels are forbidden. For more steps extend using the nonempty predecessor sets. In each directed complementary pair of balls exactly \(q\) other blocks are counted, without overlap. For a vertex outside the middle block, even an adjacent partial join exposes mass at least 1, since the other block for such a join is the middle one. Inside the middle block each of the \(q\) exposures is at least \(\alpha\). These are the required bounds. When \(b=2\), necessarily \(q=2\). In this skew endpoint the two exterior masses are \(\alpha\) at each large-block vertex and 1 at the singleton. Balance alone gives (8.2).

Restore the deleted matchings to obtain the full substitution \(D_2^+\). The common positive equalizer giving each block \(1/(q+1)\) split uniformly is checked by adding internal contribution \(1/(q+1)\) to external contribution \(q/(q+1)\). If \(v_q(D_2)\ge1\), a maximizing primal would still give scores at least one on \(D_2^+\). Pairing with the full positive dual forces equality in every row there and hence the unique positive primal of \(D_2^+\). Removing even one matching arc strictly lowers a score on this law, a contradiction.

Finally suppose F holds with \(\ell=\max_i p_i,\ z=(1-\ell)/q\). Write \(x_1,\ldots,x_b\) for the masses of the large blocks. Every incoming mass is at most \(z\). Averaging this condition over the columns of each block counts the previous block once, except at a deleted matching where it counts \(\alpha\) times its mass, and counts the current large block with factor \(\delta\). Summing the \(q+1\) inequalities therefore gives
\[
 (q+1)z\ge 1+\delta\sum_{i=1}^b x_i-k^{-1}\sum_{i=1}^{b-1}x_i,
 \qquad z\ge\ell .                                         \tag{8.4}
\]
It follows that
\[
 \sum_{i=1}^b x_i\ge 1-(q+1-b)\ell
          =bz+(q-b)(z-\ell)\ge bz .
\]
But the columns in blocks \(2,\ldots,b\) and the first singleton give
\[
       \alpha x_i+\delta x_{i+1}\le z\quad(i<b),\qquad x_b\le z .
                                                               \tag{8.5}
\]
To maximize the sum allowed by these upper bounds, substitute \(x_1\le(z-\delta x_2)/\alpha\), then the analogous bound for \(x_2\) and so on. All coefficients being eliminated are positive, since they start at 1 and update by \(c\mapsto1-\delta c/\alpha\) with \(\delta/\alpha=1/q\). The resulting bound is the sum of the simultaneous equality solution of (8.5), namely \(z\sum_{j=0}^{b-1}u_j\), \(u_0=1,\ u_{j+1}=(1-\delta u_j)/\alpha\). For \(j>0\), \(1/2\le u_j<1\) by induction since \(1-\delta/\alpha\ge1/2\) and \(\delta/2>1/k\). Hence this bound is strictly below \(bz\), as \(z\ge\ell>0\). This contradiction excludes every F witness. \(\square\)

| Graph | Uniform dual | F | G | Weighted value |
|---|---|---|---|---|
| Tight cycle powers | yes | yes | yes | 1 |
| Unequal complete nesting with nonuniform equalizer | no | no | yes | 1 |
| \(D_1,\ s_0=2m\) | no | yes | no | \(<1\) |
| \(D_1,\ s_0=2,\ m\ge2q\) | yes | yes | no | \(<1\) |
| \(D_2\) | no | no | yes | \(<1\) |

These are separations of existential tests on the graphs themselves. They do not depend on withholding alternative laws from the failed test. F contains every uniform success by using \(p=\mathbf1/n\). The last three rows give both directions of comparison for G with the uniform dual. Varying \(m\) or \(d\) gives unbounded orders at **each** \(q\ge2\).


## 9. Exact finite certificates and their limits

The [standalone verifier](verify_astra_datg102.py) uses Python integers and \(\texttt{fractions.Fraction}\). In particular there is no real-valued trigonometric evaluation, numerical LP decision, external data file or random seed. The program checks that assertions are active, rejects floating-point literals and checks its own directory for bytecode caches. All graph calculations other than the large ordered chains below use the actual labeled vertices. Trials in separate rows of the tables may use the same underlying graphs.

### 9.1. Graph and game checks

Positive balls are generated by \(H_{t+1}=A\lor[A H_t>0]\), using Boolean unions starting at \(H_0=0\). Each step either takes one arc or prepends one arc to a shorter positive walk. Checking the diagonal at every round verifies freeness. Intersections of the two kinds of neighborhoods give the common-neighbor masks. For the prime checks start from each pair and repeatedly adjoin every exterior vertex distinguishing an included vertex from the first in either direction. Every module containing the pair must include each added vertex. Conversely a fixed point is a module by the definition of indistinguishability. Thus generation of the full set by all pairs is necessary and sufficient for primeness. Mutual reach from one root in both orientations checks strength. Inequality of the two degree vectors implies nonnormality by diagonal comparison.

| Exact test | Parameters | Result |
|---|---|---|
| Line digraphs with parallel arcs, a source and a sink | \(2\le q\le16\), four positive integer mass vectors each | 60 weighted inequalities passed |
| Functional tree attachments | Same cutoffs, a cycle of length \(2q+3\) with five attached vertices | 15 entrywise checks of the doubled semidefinite bound |
| Sparse joins in Theorem 4.1 | \(2\le q\le12\), width two on \(2q+1\) positions, fibers of sizes \(3,6,9\) periodically, joining one or two of three label classes | All 132 ordered split duals passed |
| The two versions of \(D_1\) | \(2\le q\le12,\ m=2q+2,2q+6\) | 44 strong prime graphs with the strict F bounds and the forced balance obstruction |
| \(D_2\) | Same cutoffs, \(d=4,5\) | 22 strong prime graphs with all G balances and all the block-column coefficients of (8.4)–(8.5) verified |
| Tight cycles | Same cutoffs, length \(q+1\) | 11 common equalities |

For clarity, the line examples start with the width-two power on \(n=2q+3\) vertices, delete \(0\to2\), add a parallel \(0\to1\), and add \(n\to0,n\to1,1\to n+1,n+2\to n+1\). The four masses in the program's arc order are \(1+((i^2+hi+q)\bmod11)\), \(0\le h<4\). The functional examples attach vertices with successor list \(0,0,n,n+1,n+1\) after the cycle. All indices start at zero.

### 9.2. Explicit rational violations inside the parabolic window

Here are exact finite witnesses for (5.2) on transitive refinements. Write \(M_0\) for the number of equal atoms per block and \(w\) for the vector of block totals. The last column is the integer
\[
 \left\lfloor 10^{15}
 \frac{\sum_v\widehat w_v F_t((L_t\widehat w)_v)}
      {\sum_i w_i^2}\right\rfloor .                            \tag{9.1}
\]
In its numerator \(L_t\) denotes the refined matrix. In every row \(N>qb\), \((t+1)^2\ge qt\) and \(tW_*>(t+1)^2(q-2)\). Thus the parameter is inside the proposed window and is on the failing side of the new local bound. The first two rows use \(t=q-2\), the others \(t=q-1\).

| \(q\) | \(t\) | Width \(b\) | Positions \(N\) | \(M_0\) | (9.1) |
|---:|---:|---:|---:|---:|---:|
| 5 | 3 | 32 | 318 | 5,061,289 | 1,185,474,958 |
| 6 | 4 | 32 | 254 | 7,053,996 | 2,551,774,358 |
| 7 | 6 | 64 | 891 | 57,037,550 | 1,314,936,094 |
| 8 | 7 | 64 | 636 | 6,621,823 | 19,028,287,956 |
| 9 | 8 | 32 | 473 | 712,499 | 275,120,507,205 |
| 12 | 11 | 64 | 888 | 349,382 | 1,574,336,372,041 |
| 16 | 15 | 64 | 1,140 | 299,060 | 4,916,383,572,084 |

**Specification of the integers.** In (5.8) put \(\rho=(D_2-D_1)/(D_2+D_1)\). Choose the smallest multiple \(j>q\) of its reduced denominator with \(N=j(b-\rho)>qb\). For position \(i\), let \(l=ij\bmod N\), \(u=6283185307179586476\min(l,N-l),\ v=10^{18}N\). Set
\[
 c_0=10^{35},\qquad c_k=-\left\lfloor\frac{c_{k-1}u^2}{v^2(2k-1)(2k)}\right\rfloor
 \quad(1\le k\le20),\qquad
 w_i=2(q-2)\left(10^{16}+\left\lfloor10^{-20}\sum_{k=0}^{20}c_k\right\rfloor\right).
                                                               \tag{9.2}
\]
This integer rule supplies a slowly perturbed Fourier profile. No accuracy assertion about it is required. The program tries successive powers of two from 32 up to 1024 until \(T=2t w^\top d-(t-1)\|d\|^2>0\), \(d=L_tw\) on the base, checking the box in (5.7). It takes \(M_0=1+\lfloor(t-1)t^2\|w\|^2/T\rfloor\), enough by (5.6). It then checks (9.1) independently by an arithmetic progression, without expanding billions of vertices.

Specifically, multiplying the atom scores in block \(i\) by \(M_0\) gives
\[
 X_j=M_0d_i+t(M_0-1)w_i-(t+1)jw_i,\qquad 0\le j<M_0 .
\]
For \(k\) positive entries the positive sum is \(P=kX_0-(t+1)w_i k(k-1)/2\), with \(k\) the ceiling of \(X_0/((t+1)w_i)\) clipped to \([0,M_0]\). The total sum \(S\) is the same expression with \(k=M_0\). The exact numerator contribution before the scaling in (9.1) is \(w_i(P+t^2(S-P))/M_0^2\). This proves the large-graph verification formula. Positive and negative atom scores both occur, since the base scores are inside the box and the violation is strict, and a common dual exists. More directly, the positive sum is nonzero and the supported last atoms have a strictly negative total score against positive masses from earlier atoms in their blocks. These finite numbers concern the refinements before adding private cycles. Theorem 5.4 gives the strong prime extension.

### 9.3. Active Fredholm and analytic checks

For each \(q=5,\ldots,16\) the program checks four positive-excess inputs. The first three start with \(C_n^{1,2,3}\). In the two punctured inputs remove \(0\to2\) and give vertex 1 weight two and every other vertex weight one before normalization. Use \(a=\min_i(Cx)_i\) throughout. Define the normalized ratio
\[
 \mathcal R=\sum_{j=3}^q\frac{q!}{j(q-j)!}\frac{T_j}{h^{j-1}} .
                                                                 \tag{9.3}
\]
The target at positive excess is \(\mathcal R\ge1\). Each last-column entry is \(\lfloor1000\min_q\mathcal R\rfloor\) within its row.

| Input | Diagonal | Off-diagonal domain | Minimum in thousandths |
|---|---|---|---:|
| Punctured, \(n=3q+1\) | \(\min(1/2,4/q)\) | free, strong prime, irregular both ways | 26,329 |
| Punctured, \(n=3q-2\) | zero | short returns allowed, strong prime, irregular both ways | 428,571 |
| Full, \(n=3q-1\), uniform | zero | first return at \(q\) | 120,000 |
| Unequal cycle substitutions (6.22), \(k_i=1+(i\bmod3)\) | \(1/2\) | free, positive unequal block totals | 2,528 |

In the first row all short traces equal \((n-1+2^j)(C_{00}/(n+1))^j\) by deleting holds. In the third row a \(q\)-step return must advance \(3q-1\), using one step of size two and \(q-1\) of size three. Hence \(T_q=q/n^{q-1}\). The program checks both formulas against direct walk multiplication. For the last row it solves the rational affine recurrence (6.22) by composing once around the cycle, checks every row score and checks girth before using just diagonal holds. In both free rows it also verifies (1.2) and a dual for (1.3). For the first three rows, it computes all traces through \(2q\) by integer powers with denominators cleared, independently checks the rooted renewal recurrence at vertex zero, and certifies (7.5) by (7.7). Thus **36 complete positive resolvent intervals** pass, with strict inequality away from zero. The three additional polynomial evaluations per input are checks on the lower bound. The polynomial certificate supplies the interval conclusion. The other 12 inputs were tested only for the finite Fredholm inequality and the graph criteria just stated.

These positive-excess tests avoid the vacuous zero-diagonal free case. No finite panel establishes a universal inequality or rules out a failure just outside the tested families.

### 9.4. Reproduction

From the repository root run

```bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg102_uniftwinq_gbar_fredholm_strike15_allq/verify_astra_datg102.py
```

The timed replay returned **exit 0, zero warnings, no `__pycache__`**, with **10.83 seconds** elapsed and **18,492 KiB** peak resident set as measured by GNU time. Timing and memory are external observations. The certificates use no floating-point operations.

## 10. Gate scorecard

| Gate | Proved here | Status of the unrestricted gate |
|---|---|---|
| 3 · `UnifTwinQHolds` | Line digraphs including arbitrary directed multigraph bases subject to freeness, functional graphs, dispersed powers satisfying (2.10), and the specified substitutions. Exact deletion losses, active-row restrictions and rational reduction | Open. No failure found. The active-row bounds are necessary conditions and do not bound the unknown minimum order |
| 5 · `gBarMat` | Sparse balanced joins, all the refined powers with private cycles, and an equivalence to one exceptional unweighted score with the rank condition in (4.4) | Open. No strict primal found. Retire unrestricted center clipping for \(q\ge7\) and the unrestricted lower parabolic endpoint for \(q\ge5\). Keep the actual conditional goal |
| 7 · `FredholmBinomialHolds` | Sharp concentration bound, arbitrary-depth heterogeneous cycle substitutions, scalar-to-prime regular reduction, and the analytic sign cutoff | Open. No violation found. The binary universal quantifier can be narrowed as in Theorem 6.1. The order-three test is separate |

For the next capstone revision, the evidence supports **keeping all three implications**. Gate 5 should explicitly preserve the strict primal premise if clipping is used. For Gate 7, scalar fractional and binary universality stand or fall together by Theorem 6.1. The [D13 and D16 entries](../LEADS_LEDGER.md) concern operator-valued examples or other strengthened inequalities. An operator-valued negative trace cannot occur in the scalar nonnegative setting, and a failed auxiliary comparison is not a failed instance of (1.5). The rational and single-vertex reductions and the narrower binary test would require their own Lean proofs before replacing any formal goal.

