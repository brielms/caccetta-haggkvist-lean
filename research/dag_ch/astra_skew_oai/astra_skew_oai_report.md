# Skew second neighborhoods, Eulerian deletion and the triangle problem

**OPEN.** I do not obtain unrestricted CH(3), the \(t=1\) inequality, or Eulerian arc doubling. I found no genuine counterexample to any of them. The labels on each heading cover its statement and argument. All graphs below are finite, nonempty, loopless and oriented unless a different kind of relation is explicitly specified. Triangle-free means free of **directed** triangles.

| Status | Result |
|---|---|
| **PROVED** | A distribution on successive cut witnesses gives one inequality valid simultaneously on all columns of the inverse of a least weighted failure (§2). |
| **BARRIER** | Strong connectivity, all the factor-one Eulerian deletions and even the full factor-two augmentation rule coexist in triangle-free non-Eulerian graphs (§3). |
| **PROVED** | Eulerian arc doubling is equivalent to a sharp total degree imbalance inequality on all oriented graphs. It is also equivalent to nonpositivity of either universal large-parameter limit. The latter equivalence includes singular skew games with many optimal strategies (§§4–5). |
| **BARRIER** | A six-vertex relaxed matrix has nonpositive endpoint tests, even the mean test on every balanced principal support, and value \(14/545\) at one. Three missing second pairs prevent it from being a graph counterexample (§6). |
| **PROVED** | On a minimal weighted triangle-free failure, pruning and proper-subgraph expansion impose a joint bound on skew, margin and the mass of the active roots. A columnwise form holds throughout the inverse cone (§7). |
| **CONJECTURED-PROMISING** | A matching allowing shortcut targets survives the targeted Eulerian examples. A relaxation to two balanced relations fails even with triangle-free union (§8). |

**PROVED.** Section 9 also establishes the full nonnegative parameter range for oriented graphs without transitive triples, by a stationary distribution argument.

## 1. PROVED — Conventions and reductions

Write \(O_i,I_i,S_i\) for the out-neighbors, in-neighbors and strict second out-neighbors of \(i\). Write \(N(W)=\bigcup_{i\in W}O_i\). In particular \(S_i=N(O_i)\setminus O_i\), since a return in two steps is impossible. Put
\[
 B=A-N_2,\qquad U=A-A^T,\qquad M_t=B+tU,\qquad
 v(M)=\max_{x\in\Delta}\min_i (Mx)_i .
\]
The row player minimizes. Bold \(\mathbf1\) denotes the all-ones vector, \(\chi_W\) an indicator, and \(J=\mathbf1\mathbf1^T\). All vector inequalities are coordinatewise. A law is a probability vector. Set \(x(W)=\chi_W^Tx\).

**PROVED — Finite game convention.** The dual formula is
\(v(M)=\min_{p\in\Delta}\max_j(p^TM)_j\).
The lower bound for any column law is at most the upper bound for any row law by averaging. For the reverse inequality take \(a>v(M)\). The convex hull of the columns and \(a\mathbf1+\mathbb R_{\ge0}^n\) are disjoint. Choose a closest pair \(c,d\) in these sets, possible by compactness of the first and closedness of the second, restricting the second to a sufficiently large ball. Differentiating squared distance along segments from either point shows that \(d-c\) separates them strictly, with the second set on the high side. Its entries are nonnegative by unboundedness in every positive coordinate direction. Normalize to sum one to get a row law with every column score below \(a\). Take a convergent subsequence as \(a\downarrow v(M)\). This also proves every use of the alternative between a strictly positive column combination and a nonpositive row combination below.

**PROVED — Weighted transfer.** For fixed \(t\), universal nonpositivity of the game is equivalent to the uniform-law assertion on every graph. If the game fails, approximate a strict witness by a positive rational law. Replace each vertex by an independent set of size proportional to its weight, retaining complete directed joins on arcs. Every first, incoming and strict second neighborhood is the corresponding union of parts. In particular no two-step path returns to its original part. Thus the integer graph fails on the uniform law. The converse follows by using that law. This construction preserves triangle exclusion.

For triangle-free graphs \(G=J-I-A-A^T\) is the matrix of ordered gaps and \(N_2\le G\). Consequently
\[
 K=I+3A-J=2A-A^T-G\le M_1 .
\]
Nonpositivity for \(M_1\) implies \(x_i+3x(O_i)\le1\) at some vertex, hence \(3\min_i d_i^+\le n-1\) on the uniform law. Loops or opposite arcs already supply cycles of length at most three in the literal digraph problem.

Conversely, if \(Kx>0\) for a triangle-free graph, approximate large multiples \(Lx_i\) of a positive strict law by positive integers \(m_i\equiv1\pmod3\) with bounded error. Within each part of size \(m_i\), send each vertex to the next \((m_i-1)/3\) cyclic positions. A three-step internal walk cannot wrap around, and any mixed triangle would project to a digon or triangle. A vertex in part \(i\) now has three times its outdegree equal to \(m_i-1+3\sum_{j\in O_i}m_j\), greater than the order for large \(L\). Thus the weighted \(K\) problem captures literal CH(3).

**PROVED — Source audit.** The [starting report](../neon_ch3_proof/report.md) uses two different matrices in its reductions. The equality \(K=M_1\) requires \(N_2=G\). Saturation guarantees this in the triangle-free setting, since a missing reverse two-step path permits an extra arc. Saturation is safe for \(K\) by entrywise monotonicity. For \(M_1\), an added arc can increase a second neighborhood, so this monotonicity argument is unavailable.

In the [vendored directory](../../../checkpoints/shen_extension/vendor/seymour/OAI/Combinatorics/SecondNeighborhood/), `Main.lean` invokes the counterexample reduction and the pruning contradiction. `Deletion.lean` compares lost and gained second neighbors after a cut. `SubsetAugmentation.lean` maximizes a feasible subset of the boundary. `TransitiveBlowup.lean` makes the strict unit deficit dominate the loss of at most one source per touched fiber. `ExtremalCompatibility.lean` protects the diagonal, and `ExtremalContradiction.lean` compares the two complementary candidates with the maximum of the sum of the retained sizes and the uncovered count. `PruningDefinitions.lean` and `Pruning.lean` give the corner charge through an augmented matching. Section 7 proves the needed pruning inequality directly. No fresh Lean verification is claimed.

## 2. PROVED — A simultaneous cut inequality for every inverse column

Choose a counterexample to \(v(M_1)\le0\) of minimum order and then minimum arc count, either over all oriented graphs or just over triangle-free ones. Write \(M=M_1(D)\). Every proper nonempty vertex set has a nonempty outgoing boundary. Otherwise restriction to this set preserves the out-neighbors and second neighbors and can only lower the incoming contribution against a positive strict law. This proves strong connectivity, and positive indegrees follow since a one-vertex graph cannot fail.

### 2.1. PROVED — Inverse and deletion duality

The inverse \(H=M^{-1}\) exists and is nonnegative. Indeed, if \(Mz\ge0\) with \(z\) negative somewhere, move from a strictly positive strict witness in direction \(z\) to the first zero coordinate. The resulting nonzero nonnegative vector still scores strictly positively. Restriction to its support can only remove strict second pairs among surviving vertices, a contradiction. Apply this argument to both signs of a null vector and then to each inverse column.

Set \(\delta=1/(\mathbf1^TH\mathbf1)\), \(\Pi=\delta H\), \(x=\Pi\mathbf1\), \(p=\Pi^T\mathbf1\). No row or column of \(H\) vanishes. Thus these are positive laws, \(Mx=M^Tp=\delta\mathbf1\), and \(\delta=v(M)>0\).

For any nonempty deletion \(F\), put \(D'=D-F\), \(L_F=M-M_1(D')\), and write \(R_F\) for the set of tails of deleted arcs. There is a probability vector \(\lambda_F\) supported on \(R_F\) such that
\[
 \boxed{\lambda_F^TL_F\Pi\ \ge\ \delta\lambda_F^T.}                 \tag{1}
\]
By minimality there is a row law \(q\) with \(q^TM_1(D')\le0\). Multiplication by \(\Pi\ge0\) gives (1) with \(q\). At any vertex outside \(R_F\) the first neighborhood is unchanged, the incoming neighborhood shrinks weakly, and the second neighborhood shrinks weakly. Its row of \(L_F\) is nonpositive. Dropping these coefficients improves the left side and decreases the right side. Some weight remains, since otherwise the original inequality is impossible. Normalize.

In particular, writing \(F_i^+,F_i^-\) for deleted outgoing and incoming neighbor sets, the row tested in (1) is
\[
 2\chi_{F_i^+}^T-\chi_{F_i^-}^T
       +\chi_{S_i(D')\setminus S_i(D)}^T-\chi_{S_i(D)\setminus S_i(D')}^T .
\]
Eulerian cancellation concerns **cardinalities**. Even when \(|F_i^+|=|F_i^-|\), the two indicated sets need not have equal mass under a column of \(\Pi\).

### 2.2. PROVED — A distribution on covers

Fix a nonempty proper set \(W\), let \(I_0=N(W)\cap W,\ E=N(W)\setminus W\), and define
\[
 D_T=N(T)\setminus(I_0\cup T),\quad g(T)=|D_T|,\quad T\subseteq E.
\]
For every \(T_0\subseteq E\) there is a random subset \(C\subseteq W\) whose outgoing neighborhoods cover \(E\setminus T_0\), with
\[
 \boxed{\big(2\chi_{E\setminus T_0}+\chi_{D_{T_0}}-\chi_{D_E}\big)^T\Pi
       \ \ge\ \delta\,\mathbb E[\chi_C]^T.}                         \tag{2}
\]
The same distribution works for all columns. The cover is empty if \(T_0=E\).

**Proof.** At a current proper \(T\), delete every arc from \(W\) to \(E\setminus T\). Choose a tail \(i\) with law (1), and put \(Q=O_i\cap(E\setminus T)\ne\varnothing\). The two relevant sets are
\[
 B_Q=Q\cap N(T),\qquad
 C_Q=N(Q)\setminus(I_0\cup T\cup Q\cup N(T)).
\]
After deletion the first neighbors of any member of \(W\) lie in \(I_0\cup T\). A surviving two-step walk from \(i\) therefore ends in \(I_0\cup T\cup N(T)\). New strict second neighbors belong to \(B_Q\). Every member of \(C_Q\) was reached through \(Q\), was outside \(O_i\), and can no longer be reached. There are no incoming deletions at \(i\). Since \(D_{T\cup Q}=(D_T\setminus B_Q)\sqcup C_Q\), the \(i\)-th row of \(L_F\) is bounded above by
\[
 (2\chi_Q+\chi_{D_T}-\chi_{D_{T\cup Q}})^T .
\]
Multiply by \(\Pi\) and take the conditional expectation using (1). Replace \(T\) by \(T\cup Q\). The selected tail cannot recur because all its remaining boundary targets were just included. After at most \(|E\setminus T_0|\) choices we reach \(E\). Summing the conditional inequalities, with zero further increments after stopping, telescopes to (2). \(\square\)

For example, for **every** \(z\ge0\), with \(y=\Pi z\), one obtains
\[
 y(D_E)-y(D_{T_0})
 \le 2y(E\setminus T_0)-\delta\min_{C\text{ covering } E\setminus T_0}z(C).
\]
This last scalar inequality throws away the common choice in (2).

### 2.3. PROVED — Integer margins and tight arcs

Separately choose an order- and arc-minimal **unweighted** failure. Let \(m_i=2d_i^+-d_i^--|S_i|\ge1\). In every nonempty deletion some tail satisfies
\[
 |S_i(D)|-|S_i(D-F)|
 \le 2d_F^+(i)-d_F^-(i)-m_i.                                      \tag{3}
\]
Indeed a vertex becoming good must lose an outgoing arc, and subtraction gives (3). At each cut step the preceding gain and loss calculation now gives \(g(T\cup Q)-g(T)\le2|Q|-m_i\) for a selected tail. Summing over the distinct selected tails gives
\[
 g(E)-g(T_0)\le2|E\setminus T_0|-\min_{C\text{ covering }E\setminus T_0}\sum_{i\in C}m_i .
\]

For an arc \(e=i\to j\), let \(q_e\) indicate a second route of length two from \(i\) to \(j\), and let \(p_e\) count strict second targets of \(i\) reached only through \(j\). The sole deletion of \(e\) drops the margin at \(i\) by \(c_e=2+q_e-p_e\). Thus \(m_i\le c_e\le3\). Moreover the arcs with \(c_e=m_i\) induce no directed cycle. Deleting such a cycle would give each tail the same first set as its sole deletion, at most the same second set and one fewer incoming arc. Its margin would be at least one. All other margins could only increase.

**BARRIER — The role of gained second targets.** On a cycle (3) gives loss at most \(1-m_i\). The loss can be negative, since the deleted head can become a strict second neighbor. Thus this subtraction alone gives \(m_i\le2\), with equality requiring a gain and no losses. The stronger inference \(m_i=1\) from the sign of the loss alone would require an additional argument.

## 3. BARRIER — An infinite family passing every balanced deletion

Take four independent parts \(V_0,\dots,V_3\), with all arcs \(V_i\to V_{i+1}\), indices modulo four. Take sizes
\[
 (p,q,p,q)\quad\text{or}\quad(p,p,p,q),\qquad p<q<2p .
\]
The first graph is Eulerian and the second is not. Both are strongly connected and triangle-free. Each satisfies the following properties.

1. Every nonempty Eulerian deletion \(F\) has a tail with strict second-neighborhood loss less than its deleted outdegree.
2. For every nonempty proper \(W\) and every proper \(T\subset E\), there is a tail whose **whole** remaining target set \(Q\) has \(g(T\cup Q)-g(T)<2|Q|\).
3. The maximum of \(g(E)/|E|\) is exactly \(q/p>1\).

**Proof.** Write \(n_i=|V_i|\) and \(h_v=d_F^+(v)=d_F^-(v)\). Each layer of arcs carries the same deleted total, say \(m\), by balance. Assume contrary to property 1 that the loss is at least \(h_v\) everywhere. This also holds at vertices with \(h_v=0\), since their first sets are unchanged. If \(v\to w\) survives with \(v\in V_i\), the \(n_{i+2}-h_w\) remaining successors of \(w\) are strict second neighbors of \(v\). Hence \(h_w\ge h_v\). But
\[
 \sum_{v\to w\text{ surviving}}(h_w-h_v)
 =\sum_i(n_{i-1}-n_{i+1})\sum_{v\in V_i}h_v
 =m\sum_i(n_{i-1}-n_{i+1})=0 .
\]
Every surviving arc joins equal levels. Select consecutive parts of sizes \(p,q\), taking \(V_2,V_3\) in the second family. In both families the levels on each of these two parts are at most \(p\). For the first part in the alternating family this follows from the assumed loss bound and its original \(p\) second neighbors. In the second family use its \(p\) predecessors. For the second part use its \(p\) predecessors in both families.

Let \(a_h,b_h\) be the respective level counts. Counting surviving arcs of level \(h\) gives
\(a_h(q-h)=b_h(p-h)\).
Thus \(a_p=0\), and for \(h<p\), \(b_h\ge(q/p)a_h\), strictly if \(h>0\) and \(a_h>0\). Summing forces equality throughout since the totals are \(p,q\). So the first part has no deletions, and \(m=0\), a contradiction.

For property 2 call a part remaining if it meets \(E\setminus T\). Each remaining part \(V_j\) has a tail in \(W\cap V_{j-1}\) whose entire \(Q\) is the remaining portion of \(V_j\). If such a part meets \(T\), choose it. Its image is already in \(N(T)\), so the gain is nonpositive. Otherwise, if some remaining part is disjoint from \(W\), choose that part. It supplies its full size in \(Q\) and the gain is at most \(q<2p\). In the only case left, every remaining part meets \(W\). Choose one with largest remaining count. Its successor is wholly in \(N(W)\), so the new image outside \(I_0\cup T\) is contained in the remaining portion of that successor. The gain is at most \(|Q|\).

Finally \(D_E=N(N(W))\setminus N(W)\), since the image of \(I_0\) already lies in \(N(W)\). Each part contributing to this difference has a predecessor part wholly in \(N(W)\) and disjoint from \(W\), hence wholly in \(E\). These predecessor parts are distinct. The ratio is at most \(q/p\), attained by choosing \(W\) to be a single whole part whose next two sizes are \(p,q\). \(\square\)

The family therefore obstructs a deduction of the unit cut deficit from the indicated deletion and augmentation properties, even if the cut factor is lowered to any fixed number greater than one by choosing \(q=p+1\) and large enough \(p\). These graphs do not satisfy strict failure at every vertex. They also have nontrivial modules.

**PROVED — A distinction between balanced and other deletions.** For sizes \(2,2,2,3\), number vertices consecutively from zero. Delete \(0\to3,1\to2\) and all four arcs from \(\{2,3\}\) to \(\{4,5\}\). The losses are \(2,2,3,3,0,0,0,0,0\) because the first two parts now have no two-step paths, and the other two parts have unchanged paths. The prices \(2d_F^+-d_F^-\) are \(2,2,3,3,-2,-2,0,0,0\). No vertex gives a strict improvement over its price. Thus (3) for arbitrary deletions genuinely adds information here.

## 4. PROVED — Eulerian mean is equivalent to a sharp inequality without a balance hypothesis

The unweighted statement is Mody's arc-doubling conjecture, recorded in the [Banff proceedings, “Arc-doubling in eulerian digraphs”](https://stats.birs.ca/files/publications/proceedings/birs_2022_proceedings.pdf#page=93). The square has arc set \(A\sqcup N_2\). I use **EM** for the assertion that its size is at least \(2|A|\) on every Eulerian oriented graph.

The following are equivalent, either universally or throughout the triangle-free class.

* EM.
* For every graph and law with \(Ux=0\), \(x^TBx\le0\).
* For every graph and law,
\[
 \boxed{x^TBx\ \le\ \sum_i x_i |(Ux)_i|.}                          \tag{4}
\]
* For every graph, \(|A\cup A^2|\ge2\sum_i\min(d_i^+,d_i^-)\), where the square here denotes Boolean composition.

**Proof.** The last statement is (4) for the uniform law by \(2\min(a,b)=a+b-|a-b|\). Its weighted extension follows by independent twins and continuity, and the weighted implications back to EM are immediate. For the remaining implication assume EM. Take **any** graph \(D\) of order \(n\), and put \(h_i=d_i^+-d_i^-\), \(r=\sum_i(h_i)_+\), \(k=\max(1,r)\). Match the \(r\) positive units arbitrarily to the \(r\) negative units, writing the resulting list as \((i_s,j_s)\), \(1\le s\le r\).

Make \(m=3k+1\) cyclic layers, each a copy of \(D\), with all forward joins of lengths \(1,\dots,k\). A two-step path cannot return to its layer using an external edge. Initially each vertex has exactly \(kn\) external first neighbors and \(kn\) external strict second neighbors, the latter at offsets \(k+1,\dots,2k\). For every layer \(\ell\) delete
\[
  (\ell,i_s)\longrightarrow(\ell+s,j_s),\qquad 1\le s\le r .
\]
Distinct offsets preclude duplicate deletions. Each copy loses precisely its positive excess in outgoing arcs or its negative excess in incoming arcs. The result is Eulerian. Three forward steps cannot wrap, so the construction preserves triangle exclusion.

Every deleted arc costs one first pair and creates at most one new strict second pair, namely its own endpoints. Thus the total first-minus-second count after deletion is at least
\(m(|A|-|N_2|-2r)\).
EM says this is nonpositive. Since \(2r=\sum_i|h_i|\), the desired implication follows. \(\square\)

**PROVED — Sharpness.** For the transitive tournament on \(2a\) vertices the second set is empty at every vertex, the numerator of the uniform ratio is \(a(2a-1)\), and the sum of absolute imbalances is \(2a^2\), by summing the odd numbers \(1,3,\ldots,2a-1\) twice. Thus the coefficient one in (4) cannot be decreased, even with triangle exclusion.

**PROVED — A uniform consequence if EM holds.** If \(t\ge0\) and \(v=v(M_t)>0\), take an optimal column law \(x\) and let \(h=Ux\). Where \(h_i<0\), orientation gives \(2(Ax)_i\le 1-x_i+h_i\), and
\(v\le (Ax)_i+t h_i\).
Consequently \((-h_i)_+\le(1-2v)/(1+2t)\) whenever a negative coordinate exists. If none exists, \(x^Th=0\) and (4) already contradicts \(v>0\). By (4) and \(x^Th=0\),
\[
 v\le x^TBx\le2\sum_i x_i(-h_i)_+\le \frac{2(1-2v)}{1+2t},
 \qquad v\le\frac{2}{5+2t}.                                       \tag{5}
\]
At one, (5) still allows positive values.

## 5. PROVED — Exact minimax quantifiers and the two large-parameter limits

### 5.1. PROVED — The parameter player

For fixed \(D,x\), put \(b=Bx,\ h=Ux\). For all real \(t\) to have \(\min_i(b_i+t h_i)\le0\) is equivalent to the existence of a law \(w\) with \(w^Tb\le0,\ w^Th=0\). For all \(t\ge0\), replace equality by \(w^Th\le0\). Indeed, on a compact parameter interval play the two endpoints as columns of the finite game, since a mixture gives every intermediate parameter. The row law then satisfies both endpoint inequalities. For \([-L,L]\) or \([0,L]\) take a subsequential limit as \(L\to\infty\). Conversely average the scores using \(w\). One may restrict the row set to the support of \(x\) if the initial minimum is so restricted.

Thus \(w\) may depend on \(x\). The condition is a scalar pairing and does not require \(Ux=0\). The universal all-real assertion itself fails. On a single arc with uniform law and \(t=-1/2\), both scores equal \(1/4\).

### 5.2. PROVED — The limiting game without a uniqueness hypothesis

For \(\sigma=\pm1\) let \(P_\sigma=\{y\in\Delta:\sigma Uy\ge0\}\). It is nonempty by finite minimax for the skew game, whose value is zero by testing like strategies against each other. Then
\[
 L_\sigma(D):=\lim_{T\to\infty}v(B+\sigma TU)
 =\max_{y\in P_\sigma}\min_{z\in P_\sigma}z^T B y
 =\min_{z\in P_\sigma}\max_{y\in P_\sigma}z^T B y.                 \tag{6}
\]
In fact the values are bounded by one in absolute value, by using a member of \(P_\sigma\) on either side. Along any subsequence with convergent values and optimal laws \(y_T,z_T\), the limits \(y_*,z_*\) belong to \(P_\sigma\), by dividing the two optimality inequalities by \(T\). For arbitrary \(y,z\in P_\sigma\),
\[
 z_T^T B y\le v(B+\sigma TU)\le z^T B y_T .
\]
The left inequality uses \(\sigma Uy\ge0\), the right uses \(\sigma z^TU\le0\). Passing to the limit and testing \(y_*,z_*\) gives a saddle point. This proves (6) and uniqueness of the limiting value.

### 5.3. PROVED — Exact equivalence over graphs by adding at most \(\dim\ker U-1\) vertices

Fix either sign. Within either graph class of §4,
\[
 \boxed{\sup_D L_\sigma(D)
   =\sup_{\text{Eulerian }D}\frac{|A|-|N_2|}{|V|^2}.}             \tag{7}
\]
In particular, nonpositivity of all the limits for **one** sign is equivalent to EM.

**Upper bound.** Test \(z=y\) in the inner minimum in (6). On the support of \(y\in P_\sigma\), \(Uy=0\) coordinatewise because \(y^TUy=0\). Restricting to that support cannot decrease \(y^T B y\). There \(y\) can be approximated by positive rational balanced laws, since the linear equations for balance and normalization are rational. Explicitly, row reduction parametrizes the solution by free coordinates with rational affine coefficients, and nearby rational coordinates preserve positivity. Independent twins give Eulerian graphs with the corresponding normalized surplus. This proves the upper bound.

**Lower bound.** The empty arc set supplies zero, so consider only positive Eulerian surplus. In an Eulerian graph there are no arcs between strongly connected components. Indeed a source component has zero total imbalance and hence no exits, and can be removed inductively. The normalized surplus is the sum of component surpluses weighted by squared order fractions. Some strongly connected component therefore has normalized surplus at least the positive original one.

Take this component, of order \(n\). Write \(u=\mathbf1/n\), \(\beta=u^TBu\), \(W=\ker U\), and let \(P\) be orthogonal projection onto \(W\). For an arc \(e=i\to j\) let \(d_e=e_i-e_j\) in coordinate-vector notation. The vectors \(\sigma d_e\) generate the whole zero-sum subspace as a nonnegative cone. Indeed, summing along directed paths gives both signs of every coordinate difference. Since \(\mathbf1\in W\), we can choose \(f_e\ge0\) with
\[
 P(\beta\mathbf1-Bu)=\sum_e f_e P(\sigma d_e).
\]
Choose a representation with the fewest positive coefficients. The selected projected vectors are independent, since otherwise one can subtract a multiple of a dependence until a positive coefficient first vanishes, changing the sign of the dependence if necessary. Their number is at most \(\dim W-1\).

For each selected arc keep the arc and add a fresh vertex \(a_e\) with only \(i\to a_e\to j\). The added path is a shortcut to an already adjacent pair, so the old-by-old block of \(B'\) is exactly \(B\). A new directed triangle would require \(j\to i\), impossible. The law \(u'=(u,0)\) satisfies \(U'u'=0\).

Take any \(z=(z_0,z_a)\in P_\sigma(D')\). Since \(u'^T\sigma U'z=0\) and the vector being averaged is nonnegative, its old coordinates vanish. Thus
\[
 \sigma Uz_0+\sum_e z_{a_e}\sigma d_e=0 .
\]
Projecting onto \(W\) kills the first term by skew symmetry. Independence gives \(z_a=0\), whence \(z_0\in W\) and \(\mathbf1^Tz_0=1\). The added rows give \(\sigma d_e^Tz_0\le0\). Pairing the projected representation with \(z_0\) yields
\[
 \beta-z_0^TBu=\sum_e f_e\sigma d_e^Tz_0\le0 .
\]
Therefore \(z^TB'u'\ge\beta\) against every restricted row law. Formula (6) proves \(L_\sigma(D')\ge\beta\), completing (7). \(\square\)

**OPEN.** The added vertices enforce inequalities in a limiting game. At finite \(t\) their second-neighbor scores participate, and the restriction to \(P_\sigma\) is unavailable.

## 6. BARRIER — An interior positive value after relaxing three entries

Take the graph with outlists, in order from 0,
\[
 (12,\ 24,\ 34,\ 015,\ 3,\ 0),
\]
where digits denote separate vertices. Delete **only from the matrix** \(N_2\) the entries \((4,0),(4,5),(5,1)\), all true strict second pairs. Call the remaining matrix \(D_2\) and put \(B'=A-D_2\). This is a relaxation of the reachability rule. No reverse of a triangle arc is removed.

At zero the law proportional to \((1,0,1,0,0,1)\) has nonpositive row combination and the law proportional to \((1,0,1,1,0,0)\) has nonnegative column combination. At one use
\[
 a=(134,61,124,130,80,16)^T,\quad c=(112,80,92,109,122,30)^T .
\]
Both sum to 545 and direct multiplication gives
\((B'+U)a=(B'+U)^Tc=14\mathbf1\).

For the positive limit take \(w=(2,1,0,1,3,0)^T\), so
\(Uw=(0,0,1,0,0,1)^T\) and \(w^TB'=(1,0,2,0,-2,1)\).
For \(y\in P_+\), \(0\le w^TUy=-y^TUw\le0\) forces \(y_2=y_5=0\). Row 1 gives \(y_4\ge y_0+y_3\), hence \(w^TB'y\le0\).
For the negative limit take \(w=(1,0,1,1,0,0)^T\). Then \(-Uw=e_1\) and \(w^TB'=(0,1,0,0,-1,0)\). The same argument forces \(y_1=0\) on \(P_-\). Normalizing these row tests and applying the proof of (6), valid for any bounded \(B'\), settles both limits.

Even if the balanced mean test is imposed on **every principal restriction** of \(B'\), it passes. The following is a finite proof by exact enumeration, implemented in the lab. For each nonempty index set \(S\) form the cone \(U[S,S]y=0,\ y\ge0\). Its normalized section is generated by the normalized positive null vectors on supports \(J\subseteq S\) with \(\dim\ker U[S,J]=1\). Indeed if the nullspace on the support has higher dimension, choose a nonzero zero-sum direction in it. The line in that direction hits smaller supports at both ends of the feasible interval and the starting point is a convex combination. Induct on support size. Row reduction with one free coordinate sets that coordinate to one, so testing positivity needs only one sign. The exact loops are

~~~text
for nonempty S in {0,...,5}:
    rays = []
    for nonempty J subset S:
        if nullity(U[S,J]) == 1 and its free-coordinate-one vector is positive:
            append that vector, extended by zeros, to rays
    if union of ray supports == S:
        check rᵀ(B' + B'ᵀ)s ≤ 0 for every ordered pair of rays
~~~

The sets surviving the union test are the six singletons, \(04,15,25,45,023,123,134,0134,0234,0235\). All pair tests pass. Bilinearity gives the claim for every law positive on its support. In particular, endpoint and balanced-mean data for this matrix do not imply the desired interior sign. This test does not impose hereditary Seymour inequalities on the relaxed matrices. The genuine graph passes the \(t=1\) check.

## 7. PROVED — A pruning constraint on a minimal weighted CH failure

Here minimality is for \(K=I+3A-J\) over all triangle-free graphs. Choose least order and then saturate. As in §2, \(H=K^{-1}\ge0\), \(x=\delta H\mathbf1\), \(p=\delta H^T\mathbf1\) are positive equalizers for \(\delta=1/(\mathbf1^TH\mathbf1)>0\), and \(\Pi=\delta H\). The inverse argument works since \(K\) restricts exactly to principal submatrices. No arc-minimality for \(M_1\) is assumed in this section.

The graph is prime in the sense of having no proper homogeneous set of size at least two. Otherwise in such a set \(L\) every vertex has the same exterior adjacency in both directions. By smaller-order validity on \(L\), some vertex has internal score under \(I+3A\) at most \(x(L)\). Replace the entire set by that representative with mass \(x(L)\). Its score weakly increases and exterior scores are unchanged, contradicting minimality. Also every off-diagonal entry of \(H\) is positive. Indeed the adjugate of \(I-J\) is \((1-n)I+J\), as follows by multiplying the inverse by \(1-n\) (the eigenvalues are \(1-n\) and \(1\) on the constant and zero-sum spaces). Reduction of the integer adjugate of \(K\) modulo three therefore gives off-diagonal entries one. They cannot vanish over the integers.

### 7.1. PROVED — Rooted expansion keeping the inverse columns

For nonempty \(S\subseteq O_i\) put \(X_i(S)=G_i\cap N(S)\), where \(G_i\) is the set of gaps at \(i\). There is a law \(\rho^S\) supported on \(S\) for which
\[
 (3\chi_{X_i(S)}-2\chi_S)^T\Pi
 \ \ge\ e_i^T\Pi+\delta(\rho^S-e_i)^T .                           \tag{8}
\]
Choose a minimizing row law on \(I+3A[S,S]\), whose value is at most one by smaller-order validity. For \(h=Hz,\ z\ge0\), the average internal score is at most \(h(S)\). Exterior successors from \(S\) lie in \((O_i\setminus S)\cup X_i(S)\) by orientation and triangle exclusion. Thus
\[
 (\rho^S)^Tz
 \le h(S)+3h(O_i\setminus S)+3h(X_i(S))-h(V)
 = z_i-h_i-2h(S)+3h(X_i(S)).
\]
Use each coordinate vector for \(z\) and scale. In particular,
\(3x(X_i(S))\ge 2x(S)+x_i\). The reverse statement holds for \(p\) by transposing \(K\).

### 7.2. PROVED — The pruning ingredient with proof

For pair sets \(R,C\), a left point \((p,j)\) conflicts with a right point \((i,s)\) if \(p\to i,\ s\to j\). Their two corners are \((i,j)\in Z\) and \((p,s)\in H_0\), taking unions over all conflicts. A left point covers all \((i,j)\) with \(p\to i\), and a right point covers all \((i,j)\) with \(s\to j\). There are conflict-free retained subsets with
\[
 \#\text{deleted points}\le |H_0|+\#\text{uncovered points of }Z.    \tag{9}
\]

Here is a linear algebra proof following the vendored matching mechanism. Augment the bipartite conflict graph by a copy of \(Z\) on each side. Connect original left points to the right copy by coverage and the left copy to original right points by coverage. No two auxiliary points are adjacent. Choose a largest matching maximizing its total number of auxiliary edges. Each of its two coverage matchings is maximum in the corresponding coverage graph. Indeed, if one were smaller than some other matching, their symmetric difference, consisting of paths and even cycles of alternating edges, would contain a path augmenting the smaller one. The auxiliary endpoint is free in the whole graph. At the original endpoint one might have to drop a single conflict edge. Switching would either increase total size or improve the tie break.

Use independent indeterminates \(a_{pi},b_{sj}\) on the arcs, zero elsewhere, working over their rational function field. Make maps
\[
 R\xrightarrow{L} Z\xrightarrow{N} C,\qquad
 R\xrightarrow{D} H_0\xrightarrow{F} C
\]
between coordinate spaces. From \((p,j)\) to \((i,j)\) use \(a_{pi}\), then to \((i,s)\) use \(b_{sj}\). On the other route use \(b_{sj}\) to reach \((p,s)\), then \(a_{pi}\) to reach \((i,s)\). Unspecified entries vanish. Each conflict has exactly one route of each type and all routes give conflicts, so \(NL=FD\).

The ranks of \(L,N\) equal the two coverage matching sizes. For \(L\) the blocks have fixed \(j\), for \(N\) fixed \(i\). Within each block all allowed entries are distinct indeterminates. A matching minor has a monomial that cannot cancel, and a nonzero minor requires a matching. Summing ranks over the disjoint blocks proves the assertion even though different blocks reuse variables. In particular the matched original columns of \(L\) form a basis of its image, and likewise for \(N^T\).

Let the matching have \(k\) conflict edges \((l_e,r_e)\). For each choose \(u_e\in\ker L\) with coordinate one at \(l_e\) and zero at the other conflict endpoints on the left, by subtracting a combination of the basis columns just described from the column at \(l_e\). Construct \(v_e\in\ker N^T\) in the same way at \(r_e\).

If \(Du=0,\ N^Tv=0\) and \((p,j),(i,s)\) conflict, then \(u_{pj}v_{is}=0\). To see this, hold \(p,i\) fixed and form the submatrix \(T=(b_{s'j'})\) with rows \(s'\) for which \((i,s')\in C\), columns \(j'\) for which \((p,j')\in R\). The restrictions of \(u,v\) to these fibers obey \(Tu_p=0,\ v_i^TT=0\), since any nonzero term creates the corresponding corner via \(p\to i\). Differentiate the identity \(v_i^TTu_p=0\) formally in \(b_{sj}\). The derivatives on the outside factors vanish by the kernel equations, leaving the asserted product.

Consequently \(Du_e\) are independent. A vanishing linear combination gives \(u=\sum_e c_eu_e\) in \(\ker D\), and testing against \(v_e\) gives \(c_e=0\). Also \(FDu_e=NLu_e=0\). Thus \(k+\operatorname{rank}(NL)\le |H_0|\). The image of \(L\) loses at most \(\dim\ker N\) dimensions under \(N\), so the entire matching has size
\[
 k+\operatorname{rank}L+\operatorname{rank}N\le |H_0|+|Z|.
\]
A vertex cover of that size is obtained by starting at unmatched left vertices and following unmatched edges to the right and matched edges back. Take unreached left and reached right vertices. Every edge is covered, no unmatched right vertex is reached (otherwise augment), and each matched edge contributes exactly one endpoint. Delete the covered original points. Each \(Z\)-point covered by a survivor requires a distinct auxiliary cover vertex. Subtracting this charge proves (9).

For nonnegative product masses \(h_i h_j\), the same inequality holds with masses in place of counts. For positive integer \(h\), blow up each label into that many twins, use (9), and sample one clone per label independently in each coordinate axis. Retain the sampled pairs retained upstairs. Conflicts remain absent, expected deleted mass is the deletion count upstairs, and every sampled corner uncovered upstairs remains uncovered after restriction. Thus expected uncovered mass is at least the upstairs count and at least one sample works. Scale for rationals and pass to limits using finiteness of the possible retained sets.

### 7.3. PROVED — A joint margin and imbalance constraint

For arc subsets \(P\) put \(X(P)=G\cap(PA)\) and \(Y(P)=G\cap(AP)\), with Boolean products. Use \(m(P)=\sum_{ij\in P}h_i h_j\), and define
\[
 f(P)=m(P)-m(X(P)),\qquad
 \beta_h=\max_{T\subseteq A}\big(m(T)-m(Y(T))\big).
\]
There exist \(P,Q\subseteq A\) with \(X(P)^T\cap X(Q)=\varnothing\) and
\[
 f(P)+f(Q)\ \ge\ h^TKh+\beta_h.                                  \tag{10}
\]
This step follows the [earlier coupled Hall argument](../astra_oai_closure/astra_oai_report.md). Apply (9) to \(R=A^T,C=T\) with \(T\) maximizing the reverse deficit. A conflict is a directed four-cycle \(j\to p\to i\to s\to j\). Each diagonal is a gap, since either orientation of a chord would form a directed triangle. Hence \(H_0\subseteq Y(T)\). Write the retained sets \(P^T,Q\) and the mass of uncovered \(Z\) as \(u\). Then \(m(P)+m(Q)\ge m(A)+\beta_h-u\). Their two gap images are disjoint by conflict exclusion and have total mass at most \(m(G)-u\). Subtraction proves (10), since \(h^TKh=m(A)-m(G)\).

Take now \(h=Hz,\ z\ge0\). Count a root twice if active in both retained families. For each nonempty row \(S\) at root \(i\) of either family define its charge to be \(h_i(h_i+(\rho^S)^Tz-z_i)\). Let \(D_h\) be the sum of these charges. By (8),
\[
 2h_i\big(h(S)-h(X_i(S))\big)
 \le h_i h(X_i(S))-h_i(h_i+(\rho^S)^Tz-z_i).
\]
With the same \(P,Q\) as in (10), sum over active rows. Disjointness of the two gap images gives
\[
 2(h^Tz+\beta_h)+D_h\le h^TGh,\qquad
 \boxed{8h^Tz+6\beta_h+3D_h\le h(V)^2-\|h\|_2^2.}                 \tag{11}
\]
The second form uses \(K+K^T=J-I-3G\). The charge may have either sign at a general point of the cone.

At \(h=x,\ z=\delta\mathbf1\), the charge is exactly the sum of \(x_i^2\) over active roots with multiplicity. Selecting all incoming arcs independently in columns with positive gain gives
\[
 \beta_x\ge\sum_i x_i\big((A^Tx)_i-(Gx)_i\big)_+
 =\delta+\sum_i x_i\big(2(Ux)_i-\delta\big)_+ .
\]
Indeed the gap column reached has mass at most \((Gx)_i\), and \(Kx=\delta\mathbf1,\ x^TUx=0\). Thus
\[
 \boxed{14\delta+6\sum_i x_i(2(Ux)_i-\delta)_+
       +3\sum_{\rm active}x_i^2+\|x\|_2^2\le1.}                  \tag{12}
\]
At least one row is active by (10). There is a second constraint with \(p,-U\) by reversal. The reversed graph is also a least failure since \(K^Tp=\delta\mathbf1\), and all smaller graphs are valid.

**OPEN.** Inequality (12) controls the positive skew tail beyond \(\delta/2\). It allows small margins and small skew tails. Also, the separate minimum for \(K\) in §7 need not be the arc-minimal instance of §2. Imposing (1) on a saturated \(K\)-minimum without proving the deletion hypotheses would be an additional assumption.

## 8. CONJECTURED-PROMISING — A matching with shortcut targets

For an Eulerian graph form two copies of each arc \(i\to j\). The first copy may use any target \((i,k)\) with \(k\in O_j\cup\{j\}\). The second may use any \((k,j)\) with \(k\in I_i\cup\{i\}\). Seek a distinct target for every copy. Equivalently the proposed inequalities are
\[
  |S(I\cup A)\ \cup\ (I\cup A)T|\ge |S|+|T|
       \qquad(S,T\subseteq A),                                   \tag{13}
\]
where \(I\) is the identity relation. A matching implies the inequalities by counting. Conversely the alternating reachability cover proof in §7.2 gives a deficient set of left points if a maximum matching misses a left point. The targets include the old arcs, so shortcut paths can rearrange which copy gets an old arc. Setting \(S=T=A\) would prove EM.

### 8.1. PROVED — A sufficient path count and a class with no transitive triples

For each arc \(e=i\to j\) let \(\mathcal P_e\) be the strict two-step paths using it as either leg, and put \(r_e=|\mathcal P_e|\). For a strict target \(g\) let \(c_g\) count all paths to \(g\). It suffices for every arc to have \(r_e>0\) and
\[
 r_e^2\ge 2\sum_{P\in\mathcal P_e}c_{\mathrm{endpoints}(P)}.        \tag{14}
\]
Indeed each path to \(g\) gives each of its two legs \(1/(2c_g)\) units of that target. Total capacity used is one. For each arc, the sum of these shares is at least \(r_e^2/(2\sum_{P\in\mathcal P_e}c_{\mathrm{endpoints}(P)})\) by Cauchy–Schwarz. Thus every set of arcs sees at least its own size in strict targets. A matching follows by the cover argument. For each arc assign the copy corresponding to its matched leg to that target and the other copy to the arc itself.

If the graph is Eulerian with no transitive triple \(a\to b\to c,\ a\to c\), all two-step paths are strict. Write \(d_i=d_i^+=d_i^-\). Then \(r_e=d_j+d_i\). Summing multiplicities of paths with first leg \(e\) counts the arcs from \(O_i\) to \(O_j\), at most \(d_i d_j\). The corresponding sum for last leg \(e\) counts arcs from \(I_i\) to \(I_j\), again at most \(d_i d_j\). Now (14) follows from \((d_i+d_j)^2\ge4d_i d_j\). This class allows directed triangles. Independent twins preserve the absence of transitive triples, so the rational approximation in §5 also gives the weighted balanced mean on this class.

### 8.2. BARRIER — Two balanced relations cannot replace the same relation twice

A possible relaxation replaces \(A,A\) by \(R,S\), requiring
\[
 d_R^-=d_S^+,\qquad d_R^+=d_S^-,
 \qquad |R\cup S\cup RS|\ \stackrel{?}{\ge}\ |R|+|S|.
\]
It fails even when the common middle degree is one and the output is strongly connected, oriented and triangle-free.

On seven labels \(x,z,w,r,y,q,p\) put
\[
 R=(x\to z\to w\to r\to x)\ \cup\ \{x\to y,x\to q,x\to p\},
\quad
 S=(y\to q\to p\to z\to y)\ \cup\ \{x\to y,w\to y,r\to y\}.
\]
The only common arc is \(x\to y\). For middle vertices \(x,z,w,r,y,q,p\) the products give respectively
\(r\to y,x\to y,z\to y,w\to y,x\to q,x\to p,x\to z\), already in the union. Every center has one incoming \(R\) and one outgoing \(S\). The union consists of the two four-cycles sharing \(z\) and additional arcs from \(\{x,w,r\}\) to \(\{y,q,p\}\). There are no reverse arcs between those two sets. A triangle using both sets would need the return through \(p\to z\to w\) and the absent \(w\to p\). The union is strongly connected.

Along \(y\to q\to p\to z\to w\to r\to x\), take respectively \(4,5,6,6,5,4\) fresh vertices on the successive arcs. For each such vertex \(a\) on \(i\to j\), add \(i\to a\) to \(R\) and \(a\to j\) to \(S\). No product through an old center changes, and every new product is the old arc \(i\to j\). No triangle is created since \(j\to i\) is absent. In path order the old values of \(d_R^+-d_S^-\) were \((-4,-1,-1,0,1,1,4)\), exactly canceled by the outgoing minus incoming counts of added paths. Both balances hold also at new vertices. There are now 37 vertices and 37 arcs in each relation, with 73 targets for 74 demands. This disproves the relaxation only.

## 9. PROVED — A stationary criterion for the entire nonnegative parameter range

Here is a direct result about \(M_t\) that requires no Eulerian hypothesis. For every graph with **no transitive triple**, every law \(x\), and each \(t\ge0\), there exists a vertex in its support with
\[
  (1+t)x(O_i)\le t x(I_i)+x(S_i).
\]
For \(t=1\) one can require \(x(I_i)x(S_i)\ge x(O_i)^2\). Directed triangles are permitted.

**Proof.** Restrict to the support and then to a terminal strongly connected component, renormalizing there. Such a component exists by following edges of the acyclic graph of components until a sink is reached. Outside vertices in the support cannot be first neighbors of vertices there, and removed intermediates can only reduce the strict second set. Incoming mass can only increase upon return to the full graph. A one-vertex terminal component gives the result immediately.

Now let \(d_i=x(O_i),\ l_i=x(I_i),\ s_i=x(S_i)\) within the component. The first two are positive. So is the third, since if \(S_i\) were empty then the nonempty proper \(O_i\) would have no exits. Let \(P_{ij}=A_{ij}x_j/d_i\) and take a stationary probability \(\pi\) for this transition. A convergent subsequence of the Cesàro averages of iterates of any initial law gives stationarity by telescoping. The support is closed under outgoing arcs, so strong connectivity gives positivity.

Define the reversed transition \(R_{ji}=\pi_iP_{ij}/\pi_j\) and the incoming-neighbor law \(Q_{ji}=A_{ij}x_i/l_j\). They have the same support. Write \(D_j=\sum_{i\to j}R_{ji}\log(R_{ji}/Q_{ji})\ge0\), using \(-\log r\ge1-r\) with \(r=Q_{ji}/R_{ji}\). Expansion and cancellation of the stationary averages of \(\log(\pi_i/x_i)\) give
\[
 \sum_j\pi_jD_j=\sum_i\pi_i\log(l_i/d_i).
\]
Thus even for a general strongly connected oriented graph the exact identity is
\[
 \sum_i\pi_i\log\frac{l_i^t s_i}{d_i^{1+t}}
 = t\sum_j\pi_j D_j+\sum_{i\to j}\pi_i P_{ij}\log\frac{s_i}{d_j}. \tag{15}
\]
If transitive triples are absent, \(O_j\subseteq S_i\) along each arc \(i\to j\). Every term on the right is nonnegative, so some row has \(l_i^t s_i\ge d_i^{1+t}\). Concavity of the logarithm, with weights \(t/(1+t),1/(1+t)\), gives the desired arithmetic inequality. The geometric statement follows at one. \(\square\)

**BARRIER — The averaged logarithm can be negative even without directed triangles.** Replace each vertex of the directed four-cycle by the transitive tournament on two vertices. In each block the two triples \((d_i,l_i,s_i)\), using unnormalized unit masses, are \((3,2,2),(2,3,2)\). There is stationary mass proportional to \((3,4)\) per block. The preceding block sends three units to each vertex and the first vertex sends one more to the second. At one, the product for the two rows raised to these multiplicities is \((4/9)^3(3/2)^4=4/9<1\). The second row does satisfy the desired inequality. A universal proof cannot simply assert nonnegativity of the left side of (15) for this transition.

## 10. PROVED — Finite verification record

The standalone [verification lab](astra_skew_oai_lab.py) runs from the repository root with

~~~bash
OPENBLAS_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -B -W error research/dag_ch/astra_skew_oai/astra_skew_oai_lab.py
~~~

The first screen uses seed 391037. It includes skewed multipartite orientations, independent, transitive and regular substitutions, circulants, and annealing on arc changes for the \(M_1\) game at orders \(9,14,19,24\). Balanced searches use signed cycle moves or reversals at orders \(10,16,24\), with alternating weight classes on mixed moves. The structured game inputs extend to order 31. The counters below count evaluations, including revisits.

| Test | Triangle-free | Containing triangles | Irregular weighted outdegrees | Maximum directed triangles |
|---|---:|---:|---:|---:|
| \(v(M_1)\le0\) | 770 | 1,475 | — | — |
| Unit Eulerian mean | 922 | 2,975 | 3,801 | 506 |
| Nonunit weighted Eulerian mean | 830 | 2,762 | 3,579 | 981 |

The LP solver guides moves. Every counted game sign has an independently checked nonzero nonnegative integer row vector \(q\) with \(q^TM_1\le0\), obtained by clearing denominators after rational reconstruction. The mean checks use integer arithmetic and verify \(Uw=0\) before checking the quadratic form. Counts are finite evidence only.

Additional exact checks in the same file include the following.

* All 1,859 nonempty Eulerian deletions on the \(2,3,2,3\) example and all 309 on \(2,2,2,3\) pass. The recursion branches on every arc and discards a branch only when the remaining incoming or outgoing arcs cannot cancel a current imbalance. Every intermediate augmentation state is checked as well. All proper nonempty vertex subsets give a largest ratio \(3/2\) on each example.
* The altered game \(4A-2A^T-N_2\) provides nonvacuous controls for the inverse-column calculations on \(C_4,C_5\). A nonempty deletion breaks the cycle and gives a sink. The lab checks all 15 and 31 deletions and all 18 and 50 nonterminal starting pairs \((W,T_0)\), respectively, with the outgoing coefficient four. These are tests of the proof mechanics at a different coefficient.
* The lab checks (4)'s cyclic construction on four inputs, both connector signs and projected independence on a six-vertex alternating blowup, the six-vertex relaxed game by exact products and nullspaces, and the two-relation example by full Boolean composition.
* For the shortcut matching, a circulation LP selects Eulerian subgraphs of the transitive substitutions of \(C_3,C_4,C_7^{1,2}\), with block sizes 3 through 10. The lab checks each resulting graph's balance, each matched incidence and injectivity. All 24 matchings pass. No LP optimality assumption is needed.
* Eight graph/law inputs check the rooted and coupled bounds by enumerating arc subsets. For each gap image only a highest scoring preimage is needed, since compatibility depends only on the image. The lab uses the weaker \(\min_{j\in S}z_j\) in place of \((\rho^S)^T z\) for varying \(z\), equal to it for constant \(z\). These algebraic controls do not assume a positive-margin example. The stationary section checks four weighted cyclic substitutions and the eight-vertex barrier.

**PROVED — Execution.** The complete command exited with code 0 with warnings treated as errors. No Lean file was changed.

## 11. OPEN — What would finish the proof

The equalities at infinity in (7) concern a supremum over graphs and a restricted saddle point for each graph. The finite game has neither restriction on its two players. The example in §6 shows exactly where a proof using only the selected numerical endpoint data can fail.

For the deletion route, §3 prevents feeding the balanced-deletion conclusion alone into the unit-growth contradiction. One sufficient remaining step is to prove that in every least weighted \(M_1\) failure, some nonempty deletion has **no** tail law satisfying (1). Equivalently, by the finite game argument, it suffices to find a deletion and \(z\ge0\) such that \((L_F\Pi z)_i<\delta z_i\) simultaneously at all its tails. This retains the full lost and gained second targets and the incoming charge. Another sufficient step would be to rule out a positive margin using the two orientations of (8)–(12) in the saturated triangle-free setting. I have not established either step.
