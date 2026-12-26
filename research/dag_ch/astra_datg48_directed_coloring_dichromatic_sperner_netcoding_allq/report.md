# Acyclic covers, directed zero-error codes and delayed multicast

**Directed Algebraic and Topological Graph Theory · Pillar 48 · Every integer \(q\ge2\)**

## Abstract

Two ways of reading a directed edge give different zero-error problems. On the interval with \(n=qd+1\) vertices and forward steps \(1,\ldots,d\), their capacities in alphabet units are \(n-d\) and \(d+1\). We give a simultaneous matrix proof for heterogeneous interval substitutions, an exact counting recurrence for arbitrary substitutions, and a separate palette reduction for the circular dichromatic number. The three coloring parameters have different iteration laws even on towers of directed cycles.

A fractional cover by induced acyclic sets of cost at most \(q/(q-1)\) forces the **strict** open-neighborhood inequality \(\min_x w(O(x))<w(V)/q\) for every nonzero nonnegative weight. For the inequality with the diagonal term we give a cover test at \((q+1)/q\) and a rooted test at \(q/(q-1)\). The rooted test is equivalent to ordinary fractional tests on explicit \(q\)-free substitutions. Its positive equality graphs are precisely the tight intervals, and restriction classifies all boundary laws. We also give criteria using directed capacity, circular colorings and return flows.

Under unit link delays the first \(q\) transfer coefficients are simple-path sums. Fractional routing attains multicast capacity on the intervals. Strong prime networks of the same prescribed minimum girth retain the entire range of single-source multicast gains, even with arbitrarily small CH game value. Finally a single family of strong orientations has the same labeled acyclic sets, three coloring numbers and both capacities, with a strictly decreasing list of exact game values starting at one.

## 1. Scope and conventions

Fix \(q\ge2\), put \(g=q+1\), and take finite nonempty simple loopless digraphs. Write \(D\in\mathrm{QFree}(q)\) when it has no positive closed walk of length at most \(q\). A shortest closed subwalk shows that one can equivalently forbid directed cycles of those lengths. In particular these graphs are oriented. Complements, color targets and intermediate matrices can involve digons. They are auxiliary objects.

All vertex weights are nonnegative. Use tail rows \(A_{ij}=[i\to j]\), successor sets \(O(i)\), predecessor sets \(I(i)\), \(n=|V|\), \(W=w(V)\), and the probability simplex \(\Delta_V\). Write \(M=I+qA\). Finite minimax gives
\[
 v_q(D)=\max_{w\in\Delta_V}\min_i(Mw)_i
       =\min_{p\in\Delta_V}\max_j(M^\top p)_j.                     \tag{1}
\]
Here **weighted CH** means \(v_q(D)\le1\), equivalently \(\min_i(w_i+qw(O(i)))\le W\) for every \(w\ge0\). Unit weights give \(n\ge q\delta^++1\), the contrapositive degree formulation of [LiteralAllQCH](../../../LeanCH/DATG/Core.lean#L318). The repository's [WeightedAllQCH](../../../LeanCH/DATG/Core.lean#L401) quantifies over soft kernels with trace conditions. All the weighted theorems here concern the binary graph game (1). The unrestricted conjectures remain open.

Let \(I(n,d)\) have steps \(1,\ldots,d\) modulo \(n\), \(0\le d<n\). Write \(T_d=I(qd+1,d)\) for \(d\ge1\), \(C_m=I(m,1)\), and \(E_s\) for \(s\) isolated vertices. Every return on \(T_d\) needs at least \(g\) steps by summing increments, and \(q\) steps of size \(d\) followed by one unit step suffice. Both uniform laws certify \(v_q(T_d)=1\).

In \(G[H_i]\) every base arrow gives a complete directed join and the children are nonempty. We use [Pillar 15, §§1–3](../astra_datg15_operadic_substitution_and_grand_allq_unification/report.md) for preservation of freeness and the exact game rule
\[
 v_q(G[H_i])=v\big(\operatorname{diag}(v_q(H_i))+qA_G\big).         \tag{2}
\]
Here \(v\) has the maximin convention of (1). We also use [Pillar 34, Theorems 3 and 7](../astra_datg34_directed_incidence_hopf_algebras_and_chromatic_symmetric_allq/report.md) for the acyclic support rule, the interval gap test and the target polynomial. Further dependencies are specified at their uses. The arguments use no cutoff-specific exceptional cases.

**Notation for comparing the answers.** Let \(a(D)\) denote the largest order of an induced DAG. We abbreviate \(\vec\chi_f,\vec\chi_c,\vec\chi\) by \(f,c,h\). Let \(C\) denote directed capacity with arcs meaning confusion and \(S\) the Sperner capacity with arcs meaning distinction, both before taking logs. For \(L_k=C_g^{\circ k}\), \(L_0=E_1\), put \(h_0=1,\ h_j=\lceil gh_{j-1}/q\rceil\). The formulas below give, for \(k\ge1\),

| Graph | \(a\) | \(f\) | \(c\) | \(h\) | \(C\) | \(S\) | \(v_q\) |
|---|---:|---:|---:|---:|---:|---:|---:|
| \(T_d\) | \(n-d\) | \(n/(n-d)\) | \(n/(n-d)\) | \(2\) | \(n-d\) | \(d+1\) | \(1\) |
| \(L_k\) | \(q^k\) | \((g/q)^k\) | \(gh_{k-1}/q\) | \(h_k\) | \(q^k\) | \(2^k\) | \(1\) |

## 2. Substitution and the geometry of palettes

Write \(\mathcal A(D)\) for the family of vertex sets inducing DAGs, including the empty set. Define
\[
 a(D;w)=\max_{U\in\mathcal A(D)}w(U),\quad
 P_D(z)=\sum_{U\in\mathcal A(D)}z^{|U|}.
\]
For nonnegative demands \(b_i\) let
\[
 F_G(b)=\min\left\{\sum_U x_U:\ x_U\ge0,\ \sum_{U\ni i}x_U\ge b_i\right\}
 =\max\{b^\top y:\ y\ge0,\ a(G;y)\le1\},                         \tag{3}
\]
where \(U\) ranges over \(\mathcal A(G)\). This is finite LP duality. For integral demands write \(H_G(b)\) for the minimum with integral \(x_U\). Thus \(h(D)=H_D(\mathbf1)\) is Neumann-Lara's dichromatic number, since one may discard repeated coverage. Normalizing the dual gives
\[
 f(D)=F_D(\mathbf1)=\max_{w\in\Delta_V}1/a(D;w).
\]
Equivalently \(1/f\) is the largest attainable minimum inclusion probability in a random induced DAG. The ordinary number is also the least number of colors at which the acyclic-block function \(X_D^{(q)}\) of Pillar 34 has positive principal specialization.

We use the [Bokal–Fijavž–Juvan–Kayll–Mohar convention](https://users.fmf.uni-lj.si/mohar/Reprints/2004/BM04_JGT46_Bokal_DigraphCircular.pdf). On a circle of circumference \(p\ge1\) the positive displacement along an arrow must be at least one unless the colors coincide, and each exact color fiber must induce a DAG. A discrete weak \((r,s)\)-coloring uses \(\mathbb Z_r\) with displacements zero or at least \(s\), with the same tie rule. We define \(c(D)\) as the infimum of feasible weak circumferences. The discrete coloring has circumference \(r/s\). Requiring every unit window to be acyclic alone defines a different parameter, the [star dichromatic number](https://arxiv.org/abs/1809.00142).

Here are useful details about taking the minimum. Any half-open unit window induces a DAG, since within it arcs weakly decrease position and exact ties are acyclic. Consequently integration over starts and a partition into at most \(\lceil p\rceil\) half-open arcs of length at most one give
\[
 1\le f\le c\le h,\qquad h=\lceil c\rceil .                       \tag{4}
\]
For the upper bound place ordinary colors at integer points. The weak optimum exists by compactness after scaling to the unit circle. In a convergent sequence a cycle cannot collapse to one color, since eventually it would fit in a unit window. Untied arc constraints persist off coincidence. Ties can be removed after an arbitrarily small expansion by perturbing each tied DAG in **decreasing** topological order, so the strong infimum agrees.

At an optimum \(p>1\) consider the directed graph on distinct colors formed by displacements exactly one. If acyclic, a small perturbation increasing along its arrows makes all untied constraints strict while preserving the tie classes. The circumference could then be decreased by scaling. Thus a simple tight circuit gives \(\ell=jp\) for \(1\le j<\ell\le n\). For \(p=r/s\) one can round each coordinate down to a multiple of \(1/s\). A displacement at least one that remains untied still has that size, and each new tied bin lay in a unit window. This proves the finite numerator bound used in the verifier, including \(p=1\) separately.

### Theorem 1. Three different substitution laws

For \(D=G[H_i]\) and weights \(w_i\) restricted to the children,
\[
\begin{aligned}
 a(D;w)&=a(G;(a(H_i;w_i))_i),\\
 P_D(z)&=\sum_{U\in\mathcal A(G)}\prod_{i\in U}(P_{H_i}(z)-1),\\
 f(D)&=F_G((f(H_i))_i),\qquad h(D)=H_G((h(H_i))_i).
\end{aligned}\tag{5}
\]
For the circular number delete the isolated base vertices \(Z\), write \(B=G-Z\), and use the bidirected clique \(K_b^{\leftrightarrow}\). Then
\[
 c(D)=\max\left\{\max_{i\in Z}c(H_i),\
       c\big(B[K_{h(H_i)}^{\leftrightarrow}]\big)\right\}.           \tag{6}
\]
Empty terms in this maximum are omitted. Formula (6) is a finite optimization on the base with \(h(H_i)=\lceil c(H_i)\rceil\) separated palette points at \(i\). It does not require the inner graphs again. For comparison, [Costa and Silva, Theorems 9 and 10](https://arxiv.org/pdf/2204.14212) give the homogeneous ordinary clique reduction and the corresponding integral cycle formula.

**Proof.** By the support rule of Pillar 34 an acyclic choice uses an acyclic base support and acyclic nonempty slices there. This gives the first two identities. Project a fractional cover onto its supports. The total at a base vertex covers its whole child, so is at least \(f(H_i)\). Conversely take an optimal base cover with these demands. On each occurrence of a support choose child DAGs independently from normalized optimal covers. Each inner vertex gets coverage at least one. For integral covers allocate the different child classes to distinct occurrences of the parent vertex, deleting superfluous occurrences. This proves (5).

Suppose \(i\) has a neighbor. Fix one color of that neighbor. The join forbids an open interval of length one in the child's palette, immediately before or after the fixed point according to direction. Rotate the palette into \([0,p-1]\). Greedily select the leftmost remaining point and remove the half-open unit interval beginning there. The removed groups are acyclic, so at least \(h(H_i)\) points were selected. They are spaced by at least one also across the cut. Retain any \(h(H_i)\) of them. Cross constraints survive restriction, and the support of each exact color is acyclic in the base, by choosing representatives. These are precisely the constraints for the clique replacement. Conversely color the child by ordinary classes using the separated points of the clique. Each tied class is acyclic by the support rule. Isolated components use their own optimum, with scaling up if necessary. \(\square\)

### Theorem 2. Intervals, towers and the bounds at fixed cutoff

The coloring entries of the table in §1 hold. More generally if \(m\ge g\) and each \(h(H_i)=b\), then
\[
 c(C_m[H_i])=\frac{mb}{m-1},\qquad
 h(C_m[H_i])=\left\lceil\frac{mb}{m-1}\right\rceil .              \tag{7}
\]
For arbitrary child numbers \(b_i=h(H_i)\) the ordinary answer is
\(\max(\max_i b_i,\lceil\sum b_i/(m-1)\rceil)\), and the fractional answer uses \(f(H_i)\) with no ceiling. For unequal demands (6) retains the separate circular constraints.

**Proof.** On \(T_d\) an acyclic set misses a consecutive \(d\)-block by the interval gap test. Thus \(a=n-d\), and in the weighted version one subtracts the least weight of such a block from \(W\). Uniform dual weights and uniform translates of a maximum DAG give \(f=n/(n-d)\). Colors \(-i\bmod n\) have displacements at least \(n-d\), proving the circular assertion. The value tends to \(q/(q-1)\) from below. This is also the directed circular clique computation of Bokal et al., Proposition 1.2.

On a cycle an acyclic support omits at least one index. With total mass \(t\) the available omission budgets \(t-b_i\) must be nonnegative and sum to at least \(t\). These conditions suffice by assigning each of \(t\) colors one omission within the budgets, or partitioning an interval of length \(t\) in the fractional problem. For (7), use (6). A unit window meets each clique at most once and misses at least one clique, so \(mb\le p(m-1)\) by integration. On \(\mathbb Z_{mb}\) with threshold \(m-1\) use
\[
            \{mj-i\bmod mb:0\le j<b\}\quad\text{at index }i.
\]
Cross displacements are \(-1\bmod m\), and within a clique nonzero displacements are multiples of \(m\). This proves (7).

Now (5) multiplies \(a,f\) on homogeneous substitutions. Equations (7) and (4) iterate with the rounding **at each level**. For a nonrecursive finite expression for \(h_k\), put
\[
 N(b)=g^k+\sum_{i=1}^k b_i q^{i-1}g^{k-i},\qquad
 h_k=q^{-k}\sum_{b\in\{0,\ldots,q-1\}^k} N(b)[q^k\mid N(b)] .
\]
Exactly one term survives. Successive reductions modulo \(q,q^2,\ldots,q^k\) force one digit at a time since \(g\) is a unit modulo \(q\). The digits \(q h_i-gh_{i-1}\) lie in the stated range and telescope. The circular formula uses this expression at \(k-1\). The game entry follows by (2) and uniformity. \(\square\)

**Why unequal palettes matter.** Put \(p_0=\sum_i b_i/(m-1)\). If \(p_0\) is nonintegral, then \(c(C_m[H_i])=p_0\) **if and only if all \(b_i\) agree**. Indeed assume equality and use (6). Every half-open unit window must contain exactly \(m-1\) points counted with multiplicity. The integral bound is tight and the count is locally constant between the finitely many events, with the value at an event equal to a one-sided limit. On sliding the window, the multiplicity at any position therefore equals that at the position one unit later. If \(p_0=r/s\) in lowest terms, an occupied position generates a complete equally spaced orbit with spacing \(1/s\). As \(s>1\), the window starting there contains at least two occupied positions.

Within this window all labels are distinct, with a single missing label \(z\). In chronological order, resolving ties along the induced path, they have to be \(z-1,z-2,\ldots,z+1\bmod m\) since every arrow weakly decreases time. Suppose the earliest position contains \(a\) labels. Just after sliding past it, the retained nonempty set \(z-a-1,\ldots,z+1\) is the prefix of the new descending list. A nonempty proper consecutive subset of a directed cycle fixes its first element in descending order, so the new missing label is \(z-a\). The entering position contains exactly \(z,z-1,\ldots,z-a+1\), the departing labels translated by one. Translation of every position by one thus sends each label to its successor. Counting around the circle forces all multiplicities equal. The converse is (7). This gives a strict obstruction to replacing (6) by a single average.

Thus the sharp order-independent lower bound is one, attained exactly on DAGs for all three parameters. On cyclic graphs the infimum of \(f,c\) is one by long cycles, unattained since an \(\ell\)-cycle forces \(f\ge\ell/(\ell-1)\). There is no finite upper bound depending only on \(q\), even on strong graphs with \(v_q=1\). At prescribed order, immediate bounds are \(f\le n/\min(n,q)\) by random subsets and \(h\le\lceil n/q\rceil\) by grouping. We make no fixed-order extremal claim. [Bokal et al., Theorem 4.1](https://users.fmf.uni-lj.si/mohar/Reprints/2004/BM04_JGT46_Bokal_DigraphCircular.pdf) established large circular number at large digirth probabilistically. The towers give explicit fractional growth here. The Erdős–Neumann-Lara problem considered by [Mohar and Wu](https://arxiv.org/abs/1510.05982) optimizes over orientations of a prescribed undirected graph, a different quantifier.


## 3. Which zero-error experiment?

Let \(D^\circ\) be the reflexive closure, \(\bar D\) the **loopless directed complement**, and \(U(D)\) the undirected shadow joining any pair with at least one arrow. In the strong product \(D\boxtimes E\) distinct pairs are linked in the specified direction when **both** coordinates are related in the corresponding reflexive closures. In the OR or co-normal product \(D\vee E\) **some** coordinate must carry an actual arrow. These products are dual by complementation. In particular
\[
 \overline{D^{\boxtimes k}}=(\bar D)^{\vee k}.
\]
Strong powers remain \(q\)-free by projecting a closed walk onto a coordinate that moves and erasing stays. OR powers can have digons even when \(D\) has just one arc.

Let \(b_k(D)\) be the largest code with no arrow either way between distinct words in \(D^{\boxtimes k}\). Define
\[
 C(D)=\lim_k b_k(D)^{1/k},\qquad
 S(D)=C(\bar D)=\lim_k\omega_{\rm sym}(D^{\vee k})^{1/k},            \tag{8}
\]
where \(\omega_{\rm sym}\) requires both arrows on every pair. Concatenation is supermultiplicative, so these limits are suprema by the superadditive lemma on logarithms. All logarithms here are natural. Thus the strong-product split rate in the question is \(\log C(D)\). In the Gargano–Körner–Vaccaro convention in which arrows distinguish letters, the rate on \(D\) is \(\log S(D)\). See [Simonyi and Tóth, §3](https://arxiv.org/pdf/1406.0767) for the dictionary and [Alon, *On the capacity of digraphs*](https://web.math.princeton.edu/~nalon/PDFS/sperner1.pdf) for the ordered-pair definition and polynomial method. Reversing all arcs preserves both numbers already at every block length.

A fitting matrix over a field \(K\) has nonzero diagonal and is zero at every missing off-diagonal arc. Write \(R_K(D)\) for its minimum rank. Allowing additional zeros on arcs is essential.

### Theorem 3. Directed rank bounds and exact substitution

For every finite digraph,
\[
 a(D)\le C(D)=\sup_{k\ge1}a(D^{\boxtimes k})^{1/k}
      \le R_K(D),\qquad
 a(\bar D)\le S(D)\le R_K(\bar D).                                 \tag{9}
\]
The second lower bound is the maximum transitive tournament contained as a subgraph of \(D\). For \(D=G[H_i]\) one has the exact rank action
\[
 R_K(D)=R_K\big(G[E_{r_i}]\big),\qquad r_i=R_K(H_i).                \tag{10}
\]
There is an exact profile recurrence below for both capacities on any base. A closed evaluation holds on interval bases. Let the base be \(I(m,l)\), and suppose each child has \(a(H_i)=R_K(H_i)=u_i\), with \(K\) infinite or containing at least \(\sum_i u_i\) elements. Then
\[
 a(D)=C(D)=R_K(D)=
 \sum_i u_i-\min_j\sum_{t=1}^l u_{j+t}.                            \tag{11}
\]
Indices are cyclic. For \(S\) apply (11) with children \(\bar H_i\), reverse the cyclic order and replace \(l\) by \(m-1-l\). Its hypotheses are on those complemented children. In particular on **any** tree of interval substitutions down to individual letters both evaluations are exact over \(\mathbb Q\) and sufficiently large finite fields. The capacity conclusions are field-independent.

**Proof of (9).** Topologically order a DAG alphabet of size \(a\) with ranks \(0,\ldots,a-1\). Different words of a common rank sum cannot be linked in either direction. A largest level has size at least \(a^k/(k(a-1)+1)\). Conversely a fitting matrix restricts to a triangular matrix of full rank on a DAG. Its tensor power fits the strong power, so even the largest DAG there has size at most \(R_K(D)^k\). Applying the level argument to a DAG alphabet of blocks of length \(k\) gives \(C(D)\ge a(D^{\boxtimes k})^{1/k}\), while independence implies acyclicity. Finally an acyclic complement has an order with every backward arc absent, so all those arcs are present in the original. This proves (9).

**Proof of (10).** In any fit of \(D\), the \(i\)-th diagonal block has rank at least \(r_i\). Restrict to an invertible \(r_i\)-minor there, possibly using different row and column indices. Normalize by left multiplication on each chosen block row. The result has identity diagonal blocks and preserves forbidden rectangles, giving a fit on the right. Conversely take a fit on the right normalized to identity diagonal blocks and multiply it on the two sides by block diagonal matrices with factors \(L_i,B_i\), where \(L_iB_i\) is a minimum child fit factored through dimension \(r_i\). This cannot increase rank and restores the required diagonal blocks.

**Interpolation.** On an \(N\)-vertex graph of minimum outdegree \(k\), choose distinct field elements \(t_v\). At vertex \(i\) select \(k\) successors \(J_i\) and use the row
\[
 e_i^\top-\sum_{j\in J_i}
 \left(\prod_{h\in J_i\setminus\{j\}}\frac{t_i-t_h}{t_j-t_h}\right)e_j^\top .
                                                                    \tag{12}
\]
It kills the \(k\) independent evaluation vectors of degrees \(0,\ldots,k-1\) by Lagrange interpolation. For \(k=0\) use the identity. Hence \(R_K\le N-k\). For \(\bar D\) this gives \(S(D)\le1+\min(\Delta^+(D),\Delta^-(D))\) by reversal, in agreement with Alon's degree bound. As a capacity bound one can always choose a large enough field.

For the interval blow-up in (10) the minimum outdegree is exactly the least weight of an \(l\)-block. Deleting that block leaves an acyclic base support. Conversely any nonempty support with no such missing block follows its consecutive occupied positions around a circuit. This gap argument works also for the auxiliary digon intervals, with \(l=0\) immediate. Formula (5) now gives the same lower bound as (12) gives above. Complementation commutes with substitution, and negating residues realizes the complemented interval, proving (11) and its dual. \(\square\)

**The full profile on a general base.** One need not replace capacities by ranks when (11) is unavailable. For a directed test relation \(F\) on \([b]\) let \(N_D(F)=|\operatorname{Hom}(F,D^\circ)|\), with value one on the empty vertex set. Then
\[
\begin{aligned}
 N_{G[H_i]}(F)
 &=\sum_{\phi:F\to G^\circ}\prod_i N_{H_i}(F[\phi^{-1}(i)]),\\
 B_{k,b}(D)
 &=\sum_{F\subseteq [b]^2\setminus\mathrm{diag}}
                  (-1)^{|F|}N_D(F)^k,\\
 C(D)&=\sup_{k\ge1}
     \left(\max\{1\le b\le n^k:B_{k,b}(D)>0\}\right)^{1/k}.
\end{aligned}\tag{13}
\]
Here \(F\) in the sum denotes its arc set with all \(b\) vertices retained. The first line sorts a map by outer letters. Every internal constraint remains in its own child and the external constraints are settled. The second is inclusion-exclusion on forbidden ordered comparisons of \(b\) labeled messages. Each selected comparison must hold in each of \(k\) independent coordinates. Repeated words are automatically excluded, so \(B_{k,b}\) counts ordered codes and proves the last line. Apply the same formulas to all complemented inputs for \(S\). This is an exact regularized substitution formula using child homomorphism profiles. It is exponential even at finite length and supplies no universal finite stopping rule or composition formula from the child capacities alone.

**Powers and bounds.** From (9)–(11), the entries for both capacities in §1 follow immediately. For any strong product of graphs fitting (9) with equality over a common field, the DAG sizes, capacities and minimum ranks multiply exactly. Use a product of DAGs for the lower bound and tensor fits for the upper. In particular \(a(T_d^{\boxtimes k})=(n-d)^k\) and \(C(T_d^{\boxtimes k})=(n-d)^k\). Dually \(S(T_d^{\vee k})=(d+1)^k\). The finite independent code size need not equal the DAG size. For an interval the one-shot confusion code has size \(\lfloor n/(d+1)\rfloor\) by disjoint cyclic spacings, whereas the exponential rate is governed by \(n-d\).

For the actual relation to fractional coloring define \(R_{\rm Dil}(D)=\lim_k\chi(U(D^{\boxtimes k}))^{1/k}\), which exists by product colorings. Then
\[
                    n/C(D)\le R_{\rm Dil}(D)\le f(D).              \tag{14}
\]
The left inequality counts color classes. For the right, the product of \(k\) independently sampled fractional-cover DAGs covers any given word with probability at least \(f^{-k}\). With \(\lceil f^k(k\log n+1)\rceil\) trials the expected number of uncovered words is less than one. Each product DAG splits into at most \(k(n-1)+1\) independent rank-sum levels. Taking roots proves the fractional Dilworth bound of [Simonyi and Tóth, Theorem 12](https://arxiv.org/pdf/1406.0767). Both inequalities are equalities on the two rows of the table. Neither \(C\) nor \(S\) is upper-bounded by \(f\), already on \(C_g\).

For any \(q\)-free graph \(C\ge\min(n,q)\). If a cycle exists one can take all but one vertex of a shortest cycle, and then \(C\le n-1\) by putting identity minus cyclic shift on this cycle and identity elsewhere. Equality \(C=n\) characterizes DAGs. Similarly \(S=1\) exactly for an edgeless graph, any arc gives \(S\ge2\), and \(S=n\) exactly when the complement is acyclic, here a transitive tournament. Thus there is no finite upper bound in either convention at fixed \(q\), even under strength, and neither normalized capacity has a positive lower bound depending only on \(q\), by the towers. These are size-independent statements.

**Where theta belongs.** With \(\Theta_{\rm und}\) the usual undirected Shannon capacity,
\[
 \alpha(U(D))\le\Theta_{\rm und}(U(D))
 \le\min\{\vartheta(U(D)),R_K(U(D))\},\qquad
 \Theta_{\rm und}(U(D))\le C(D).
\]
In \(R_K(U(D))\) use both directions. The final inequality follows by containment of the strong confusion relations, which may be strict when the directions disagree in different coordinates. For \(T_d\) the shadow is the cyclic distance graph \(W(n,d+1)\). Its exact theta and the heterogeneous weighted theta rule are [Pillar 17, Theorems 8–10](../astra_datg17_quantum_digraphs_noncommutative_allq/report.md), giving
\(\lfloor n/(d+1)\rfloor\le\vartheta\le n/(d+1)<n-d\).
The middle bound follows also by the translated clique cover of fractional cost \(n/(d+1)\), and the strict inequality by \(d(n-d-1)>0\). So the shadow theta cannot upper-bound \(C\). The orientation-dependent score and mask in [Pillar 2, §6](../astra_datg2_nonnormal_operator_resolvent_lovasz_allq/report.md) have a different objective. We do not infer an undirected capacity from the directed evaluation.


## 4. Fractional covers and the diagonal cost

Set \(\lambda=q/(q-1)\) and \(\rho=1-1/f(D)\). A normalized optimal cover has omission probabilities at most \(\rho\). We can enlarge empty samples to singletons. For a chosen sink \(X\) of the sampled DAG \(U\), write \(p_i=\Pr(X=i)\), \(e_i=\Pr(i\notin U)\). Necessarily
\[
             (A^\top p)_i\le e_i,\qquad
             \min Mw\le \sum_i(p_i+qe_i)w_i.                     \tag{15}
\]
In particular \(p_i+qe_i\le1\) for every \(i\) is a sufficient certificate for (1). The exact loss above the averaged score is \(q\,\mathbb E w((V\setminus U)\setminus O(X))\). Under these budgets, positive equality forces \(p_i+qe_i=1\) for every \(i\), \(V\setminus U=O(X)\) almost surely, and every used row to bind. Conversely these three conditions give minimum \(W\) if no unused row is below \(W\).

### Theorem 4. Scalar and rooted acyclic covers

The following assertions hold on \(\mathrm{QFree}(q)\).

1. If \(f(D)\le\lambda\), then for every nonzero \(w\ge0\),
   \[
                    \min_i w(O(i))<W/q.                           \tag{16}
   \]
   Thus \(D\) satisfies literal CH, including when \(q\) divides \(n\).
2. For a sinkless graph \(v_q(D)\le g(1-1/f(D))\). In particular \(f(D)\le g/q\) implies weighted CH, allowing sinks as well.
3. Put \(K=C_g[C_{q^2},\ldots,C_{q^2}]\). The following three conditions are equivalent. The last two express a test entirely by fractional coloring.
   * At every root \(r\) there is a random induced DAG \(U_r\) containing \(r\) almost surely, with \(\Pr(j\notin U_r)\le1/q\) for \(j\ne r\).
   * For all \(r\), \(F_D(\mathbf1+(\lambda-1)e^{(r)})\le\lambda\), with \(e^{(r)}\) the coordinate vector.
   * Replacing any one vertex \(r\) by \(K\) leaves fractional dichromatic number at most \(\lambda\).

   These conditions imply weighted CH. For \(n>1\) and strictly positive weights, equality holds exactly on \(T_d\) with constant weights, up to isomorphism. Every \(T_d\) has the required covers.
4. More generally, under the rooted test, a probability attains minimum one precisely in either of the following cases.
   * It is concentrated at a single vertex receiving from every other vertex.
   * It is uniform on an induced \(T_d\) and every outside vertex sends to at least \(d+1\) points of that interval.

   At \(f\le g/q\) only \(d=1\) is possible in the second case. For a sinkless graph the first case is impossible. The rooted conclusion also applies to literal equality, by testing the uniform law.

**Proof of the strict assertion.** Suppose all open scores are at least \(W/q\). Restrict to the positive support, preserving the inequality and the cover bound by restriction, and normalize to \(W=1\). Each sampled complement \(F=V\setminus U\) has mass at least \(1/q\) by its sink. Its expected mass is at most \(1/q\). Positivity therefore forces
\[
 F=O(X)\ \text{almost surely},\qquad p(I(j))=1/q\quad\text{for every }j.
\]
Pass to the graph \(H\) on \(\operatorname{supp}p\), and use \(p\) as weights there. For each \(x\) of \(H\), \(H-O_H(x)\) is a nonempty DAG. A source \(y\) of it has \(I_H(y)\subseteq O_H(x)\), whence \(p(O_H(x))\ge1/q\). Averaging over \(x\) gives exactly \(1/q\) by the incoming identities. Thus every row has mass \(1/q\), and \(I_H(y)=O_H(x)\).

Fix one such \(y\). Its forward ball of radius \(i<q\) avoids \(I_H(y)\), since a hit gives a forbidden return. The ball is consequently acyclic. A sink in the ball sends its whole row into the next distance shell. There are \(q\) disjoint such shells of mass at least \(1/q\), in addition to the positive root mass. This contradiction proves (16). The use of the sink law after restricting the original weights is what excludes the divisible-order equality.

**Proof of the weighted bounds.** If every vertex has an exit, the event \(X=i\) requires a fixed successor of \(i\) to be omitted, so \(p_i\le\rho\). Apply (15). A global sink itself gives the weighted bound one. At \(f\le g/q\) one can also condition the random DAG on containing \(r\). This gives omission probabilities at most \(\rho/(1-\rho)\le1/q\).

Multiplication of a rooted law by \(\lambda\) gives the displayed demands. Conversely the demand at \(r\) uses the full permitted cover mass, so normalization gives a rooted law. By (5),
\[
 f(K)=\frac{q+1}{q}\frac{q^2}{q^2-1}=\lambda,
\]
and both factors are \(q\)-free. Another application of (5) proves the substitution equivalence.

Choose a sink \(X_r\) in each sample. Let \(P_{ri}=\Pr(X_r=i)\), so \(P\) is stochastic and \(qPA\le J-I\). For a maximum-weight root \(r\), with \(F_r=V\setminus U_r\), we get an explicit lower bound on the slack
\[
\begin{aligned}
 W-\min Mw\ \ge{}&
 \mathbb E(w_r-w_{X_r})+
 \sum_{j\ne r} w_j(1-q\Pr(j\in F_r))\\
 &+q\,\mathbb E w(F_r\setminus O(X_r)).
\end{aligned}\tag{17}
\]
All three terms are nonnegative. This proves the weighted claim. In the terminology of [Pillar 21, Theorems 1.1 and 2.1](../astra_datg21_channel_entropy_renyi_information_allq/report.md), any stationary law of \(P\) is a certificate at coefficient \(q\), since \(\pi^\top M\le\mathbf1^\top\). On sinkless inputs it therefore feeds the common-output entropy construction there at gain at least \(\log q\).

**Rigidity.** We spell out what the extra acyclicity buys beyond fractional row packing. Let \(w>0,\ Mw\ge W\mathbf1\) and \(n>1\). For a stationary probability \(\pi\), pairing forces \(M^\top\pi=\mathbf1\). Since \(M\equiv I\bmod q\), its determinant and the entries of \(\operatorname{adj}(M^\top)\mathbf1\) are \(1\bmod q\). Hence \(\pi>0\). Thus \(Mw=W\mathbf1\) and the nonnegative slack of \(L A\le J-I\), \(L=qP\), vanishes by its stationary average. As in [Pillar 4, Theorem 7](../astra_datg4_beyond_hamidoune_submodular_isoperimetry_allq/report.md), both factors are invertible, \(A\mathbf1=d\mathbf1\), \(d=(n-1)/q\), and \(AL=\mathbf1(d\mathbf1^\top A^{-1})-I\). Its nonnegative diagonal and row sums \(n-1\) force \(d\mathbf1^\top A^{-1}=\mathbf1^\top\). The indegrees are also \(d\), and \(w\) is constant by invertibility of \(M\).

Every vertex \(s\) occurs as a chosen sink since \(\pi>0\). Saturation \(LA=J-I\) forces \(F_r=O(X_r)\) almost surely for every root. Thus
\[
                            D-O(s)\text{ is a DAG for every }s.     \tag{18}
\]
Its unique sink is \(s\), since any other sink would have the same row by regularity, violating invertibility. There are at least two vertices left. In a topological order take the penultimate \(t=t(s)\). It sends to \(s\), and \(O(t)\setminus\{s\}\subseteq O(s)\). A single \(t\) serving two different \(s\)'s would force a digon between them. Consequently \(t\) is a permutation. Put \(\sigma=t^{-1}\). Along each orbit,
\[
             u\to\sigma(u),\qquad O(u)\setminus\{\sigma(u)\}
                                  \subseteq O(\sigma(u)).
\]
For any vertex outside an orbit its membership in the rows along that orbit is constant. If there were two orbits, (18) would force each to send to the other, since the other orbit is cyclic. Constancy then gives a digon. Hence \(\sigma\) is Hamiltonian. If \(u\to v\), every intervening vertex between \(u\) and \(v\) in this order also sends to \(v\). Each in-set is therefore the \(d\) immediate predecessors. This is \(T_d\).

Conversely partition \(V(T_d)\setminus\{r\}\) into \(q\) consecutive \(d\)-blocks starting just past \(r\), and omit one uniformly. Each remaining set is acyclic. This also realizes zero loss in (17) at constant weights. For arbitrary nonnegative weights restrict the rooted laws to the positive support, using only its roots. The equality proof applies there unless the support is a singleton. On an interval of size \(qd+1\) the outside score is \(q\) times the number of hits divided by \(qd+1\), giving the stated threshold. Evaluation also proves sufficiency. Finally \(f(T_d)\le g/q\) is equivalent to \(d\le1\) for \(d\ge1\). \(\square\)

**Distinguishing the tests.** The constant \(g\) in the sinkless estimate is attained on \(C_g\). The rooted criterion reaches fractional numbers arbitrarily close to \(\lambda\) on \(T_d\). Yet the gadget \(K\) itself fails the rooted criterion. It has \(N=gq^2\) vertices and \(a(K)=q(q^2-1)=N(1-1/q)\). Any rooted law would have expected size at least \(N(1-1/q)+1/q\). Nevertheless \(v_q(K)=(q+g/q^2)/g<1\) by (2). This is a separation of proofs. We have not deduced the full marked inequality from the bare scalar threshold \(\lambda\), nor exhibited a graph violating it. A bound \(f\le2\) cannot even decide equality versus strict slack, by §8. Claiming it permits \(v_q>1\) on the promised class would require a CH counterexample.

## 5. Circular colorings and targeting the interval

### Theorem 5. The strict circular test and its endpoint

For every finite graph in the prescribed class,
\[
 c(D)<q/(q-1)
 \quad\Longleftrightarrow\quad
 \exists e\ge1:\ D\longrightarrow T_e
 \quad\Longleftrightarrow\quad
 \exists e\ge1:\ Q_{D,e}(1)>0.                                    \tag{19}
\]
The arrow is an ordinary homomorphism. Each condition implies the rooted test of Theorem 4. At \(c\le q/(q-1)\) one obtains a partition into \(q\) cyclically indexed DAGs with arcs internal or to the next part, equivalently an acyclic homomorphism to \(C_q\). This endpoint condition implies literal CH by (16). Strong \(q\)-free graphs exist at the endpoint with no ordinary target in (19).

**Proof.** Reverse the sign of the circle coordinates and divide by the circumference \(p\). Along any arrow between distinct colors the new forward increment lies in \((0,1-1/p]\). At strict inequality the upper end is below \(1/q\). Separate equal colors by small increasing topological displacements. Finiteness gives positive margins at both ends of \((0,1/q)\). Round to a sufficiently fine grid of size \(qe+1\) to preserve them. The possible steps are exactly \(1,\ldots,e\). Conversely the interval coloring pulls back with independent ties and has ratio strictly below \(\lambda\). The last equivalence is the interpretation of \(Q_{D,e}(1)=\mathcal Z_{D,e}(1,-1)\) in Pillar 34. Pull back the rooted deletion law of \(T_e\) at the image of each root. A directed cycle in a preimage would map to a closed walk in a DAG. Hence the weighted result follows with the complete support characterization of Theorem 4.

At the endpoint use a weak coloring at \(q/(q-1)\), scaling up if needed. Round to the \(q\)-point grid as in §2, then negate the residues. Only ties and forward unit steps remain. Conversely such a partition is the required weak coloring. This is the specialization of [Bokal et al., Proposition 1.3](https://users.fmf.uni-lj.si/mohar/Reprints/2004/BM04_JGT46_Bokal_DigraphCircular.pdf). The target is auxiliary and may have digons.

For strict separation take a rim \(C_g\) and a new vertex \(z\). Send a private path of length \(q-1\) from \(z\) to each rim vertex. Add a private return path of length \(q+1\) from rim vertex zero to \(z\). The resulting graph is strong, and a cycle either uses the long return or lies on the rim. Assign phases \(0,1,\ldots,q-1,q-1\) around the rim and zero at \(z\). On each outward path advance one per edge until the target phase is reached and then stay. On the return advance \(q\) times and stay once. No cycle is monochromatic. If (19) held, lift angles clockwise from \(z\) in the normalized strict representation. All rim positions would lie in \((0,(q-1)/q)\) by the outward paths. No positive increment less than \(1/q\) can wrap across the remaining gap, contradicting the rim. Thus \(c=\lambda\). This example satisfies weighted CH by the next theorem since deleting rim vertex zero destroys all cycles. \(\square\)


## 6. A rank criterion for the marked game

For positive integer multiplicities \(a_i\) write \(D(a)=D[E_{a_i}]\), \(N=\sum a_i\), \(B=\max a_i\). Denote the minimum size of a feedback vertex set by \(\tau(D)=n-a(D)\).

### Theorem 6. Capacity near full size and a finite weighted test

For \(n\ge2\) one has
\[
 C(D)>n-2\ \Longleftrightarrow\ R_{\mathbb Q}(D)>n-2\
 \Longleftrightarrow\ \tau(D)\le1,\qquad C(D)=n-\tau(D)
 \quad\text{in this range}.                                       \tag{20}
\]
This implies weighted CH on the promised class. If sinkless, equality requires a uniform law on an induced \(C_g\) with every outside vertex sending to at least two points of that cycle, and this suffices.

There is also a finite sufficient test with no feedback-size hypothesis. Put
\(L=(n+1)!\,(q+1)^{n+1}\). It suffices that for every \(a\in\{1,\ldots,L\}^V\),
\[
                  R_{\mathbb Q}(D(a))\ \ge\ N-(N-B)/q.             \tag{21}
\]
One may strengthen the hypothesis by replacing \(R_{\mathbb Q}\) with \(C\), or by exhibiting large induced DAGs in strong powers that give this bound via (9). The rooted test supplies (21) with \(a(D(a))\) on its left for **all** positive multiplicities. The bound is attained on uniform blow-ups of every \(T_d\).

**Proof.** We include the linear algebra behind the near-full rank fact, in the spirit of [Byrne and Calderini, §IV](https://arxiv.org/pdf/1604.05991). If \(\tau=0\) use (9). For \(\tau=1\) the DAG lower bound and a single cycle fit give the result. Suppose \(\tau\ge2\). We construct vectors \(z_i\in\mathbb Q^2\) spanning two dimensions, each lying in the span of its successors. The two columns then lie in the kernel of a fit by writing down the dependence at each vertex with coefficient one on itself.

Delete a sink if present, later giving it vector zero. If \(x\) has just one successor \(y\) and \(y\not\to x\), suppress \(x\) and redirect its incoming arcs to \(y\), merging duplicates. A feedback set of size at most one in the reduced graph would meet every old cycle, since cycles using \(x\) shorten to positive closed walks, so the hypothesis persists. Lift the vector of \(y\) also to \(x\). If instead \(y\to x\), there is a cycle avoiding \(y\) since \(\tau\ge2\). It avoids \(x\) too. Give the two disjoint cycles two different basis vectors and all other vertices zero. If all outdegrees are at least two, distinct vectors \((1,t_i)\) work. This terminating argument proves \(R_{\mathbb Q}\le n-2\), hence (20).

A DAG has a sink. For \(\tau=1\) the weighted conclusion and equality statement are the one-feedback-vertex result of [Pillar 43, §8](../astra_datg43_total_positivity_talaska_immanants_quiver_mutation_allq/report.md). To recall the certificate, in the sinkless case delete the feedback vertex \(r\) and topologically order the rest. Use \(r\), the last nonroot vertex in each forward ball of radii \(1,\ldots,q-1\) from \(r\), and the last vertex of the whole order. The ball choices have all exits in the next shell by freeness and maximality, and the final vertex exits only to \(r\). They are distinct since the choices at radius \(i\) must have distance \(i\) and the final vertex has distance at least \(q\). The \(g\) disjoint rows, averaged, have score at most \((W+qW)/g\). At equality all mass lies on the selected vertices, and all selected rows bind. A point mass is impossible in a sinkless oriented graph since a successor misses that point. Each selected row therefore hits the support, forcing a permutation on all \(g\) labels, a single cycle by girth. The equal scores give uniform weights by invertibility of \(I+qA_{C_g}\), and evaluating the other rows gives the assertion.

For (21) interpolate using (12) on the blow-up. Its minimum outdegree is \(\min_i a(O(i))\). Thus (21) implies
\[
       \min_i(a_i+q a(O(i)))\le B+q\min_i a(O(i))\le N.            \tag{22}
\]
If the graph game fails, choose a small positive perturbation of a strict witness to make every coordinate positive. Maximize \(t\) subject to \(\sum w_i=1,\ w_i\ge t,\ Mw\ge(1+t)\mathbf1,\ t\ge0\). The optimum is positive, and the polytope is compact. At a vertex choose \(n+1\) independent tight equations in \(w,t\). The determinant has absolute value bounded by \(L\) by the permutation expansion. Clearing it gives positive integral weights each at most \(L\) violating (22). This proves sufficiency. For a maximum coordinate \(r\) the rooted law gives expected lifted DAG size at least \(N-(N-B)/q\), and (11) gives equality on uniform interval blow-ups. \(\square\)

The direction in (21) matters. A small fitting rank is an upper bound on code size. Here we need a **lower** bound on every fit for the specified inputs, which is why a large code or a triangular minor works. The test can be expensive. No algorithmic improvement over solving (1) is claimed.

## 7. Causal transfer and the price of routing

A graph alone specifies neither traffic nor link capacities. We use a single source \(s\), a nonempty set of other terminals demanding the same independent stream, unit-capacity directed arcs and one time unit of propagation per arc. Nodes may store, copy and linearly combine received symbols. Fractional routing can split streams and replicate packets, but each packet is forwarded uncoded. Its rate is fractional packing of directed Steiner out-trees rooted at \(s\). Indeed the first receptions of a delivered packet give an out-tree after pruning, and rational tree time shares can be pipelined with buffering. A packet sent to several terminals is charged once on a shared arc. Independent commodities with separate demands define another problem.

### Theorem 7. Short transfers, exact rates and prime realizations

1. For any prime \(p\), let \(M_0\) have entries supported on arcs, either on vertices or on the directed line graph of links. For length \(j\le q\) the coefficient of \(t^j\) in the causal inverse \((I-tM_0)^{-1}\) is a sum of simple-path products. Every positive diagonal coefficient through \(q\) vanishes. These statements for all choices of vertex coefficients characterize \(q\)-freeness. The horizon is sharp.
2. The linear multicast rate with finite decoding delay is the minimum source-to-terminal edge cut. On \(T_d\), for every source and nonempty terminal set as above, both rates equal \(d\).
3. For every \(m\ge r\ge2\) and \(L\ge q+3\) there are strong prime \(q\)-free networks with rates and gain
   \[
           R_{\rm route}=\frac m{m-r+1},\qquad R_{\rm lin}=r,\qquad
           \frac{R_{\rm lin}}{R_{\rm route}}=\frac{r(m-r+1)}m.      \tag{23}
   \]
   They have \(v_q\le g/(L-1)\), \(f=c=3L/(3L-1)\), \(h=2\), and \(C=n-1\). In particular gain is unbounded at fixed cutoff, even along sequences where \(v_q\to0\). More generally every finite unit-link single-source multicast instance with all terminals reachable admits a strong prime realization preserving both rates.

**Proof of the horizon statement.** In \(\mathbb F_p[[t]]\) the unique inverse is \(\sum_{j\ge0}t^j M_0^j\), by multiplication on either side. This invertibility needs only positive delay. A walk of length at most \(q\) repeating a vertex would contain a forbidden return. A closed walk of link transitions projects to a closed walk of the same length, so this argument also applies to link states. Equivalently truncate the unfolded computation at time \(q\), with copies \((x,j)\) and edges to time \(j+1\). No branch up to that depth in the vertex model visits the same original vertex twice. The transfer modulo \(t^{q+1}\) agrees exactly with this acyclic computation. In link coordinates one counts transitions, with an extra factor \(t\) for initial injection onto a link. A path of \(q\) link transitions may already use \(q+1\) physical edges.

The determinant is \(1\bmod t^{q+1}\), by the permutation expansion into disjoint cycles. The same arguments allow causal local coefficients in \(\mathbb F_p[[t]]\) after factoring off the propagation delay, with each walk contributing the appropriately truncated product. Conversely put coefficient one on the arcs of a shortest forbidden cycle and zero elsewhere. The return coefficient at its length is one over every field. The same choice on \(C_g\) witnesses sharpness. Different simple paths can still meet, interfere and cancel. Deleting feedback arcs in the **original** graph can even change a first-order entry.

**Proof of the coding assertion.** We use the algebraic method of [Koetter and Médard, §§VII–VIII](https://web.mit.edu/medard/www/page2/mpapers/networkcoding.pdf) for the multicast problem of [Ahlswede, Cai, Li and Yeung](https://doi.org/10.1109/18.850663). A cut of size \(b\) transmits at most \(b(T+\ell)\) field symbols up to time \(T+\ell\). Holding all other source symbols fixed, its transcript determines the terminal side by causality. Recovery of \(hT\) independent symbols with fixed lag \(\ell\) implies \(h\le b\) on dividing by \(T\) and taking the limit.

Let \(h\) be the least cut, assumed positive. In column coordinates for links use
\[
                 z=t(Bx+Fz),\qquad z=t(I-tF)^{-1}Bx.
\]
Here \(F_{ef}\) is available only when link \(f\) feeds link \(e\). Give each permitted local coefficient its own variable. For each terminal pick \(h\) edge-disjoint paths by integral max-flow. Routing the \(h\) symbols along just those paths makes the corresponding terminal minor a signed power of \(t\). Hence its polynomial numerator after clearing the common determinant is nonzero, over any prime field. The product over terminals is nonzero. One may specialize over a sufficiently large extension field by the polynomial root bound. Even over the given \(\mathbb F_p\), allow finite local memory and substitute \(t^{B_0^j}\) for successive variables, \(j=1,2,\ldots\), where \(B_0\) exceeds the degrees in each variable and in \(t\) of the product. Distinct monomials now have distinct exponents. The denominator retains constant term one. Each selected minor is invertible over \(\mathbb F_p(t)\), and multiplying the inverse by a sufficiently large common power of \(t\) removes all poles at zero. The resulting rational causal decoders recover with finite delay. This proves the rate assertion without presuming that the whole multicast can be decoded by time \(q\).

**Routing on an interval.** Translate the source to zero. Partition \(1,\ldots,qd\) into \(B_i=\{i+jd:0\le j<q\}\), \(1\le i\le d\). Tree \(i\) uses \(0\to i\) and all arcs from \(B_i\) except those entering zero. The \(q\) successive \(d\)-windows concatenate from \(i+1\) to \(i+qd\) cyclically, covering every label other than \(i\) once. The \(+d\) backbone reaches every tail in \(B_i\). Thus these are edge-disjoint spanning out-trees meeting the source cut.

**Rooted return cuts.** Split a vertex \(x\) into a transmitting copy and a receiving copy, and impose capacity \(w_y\) on each other vertex by splitting it. Give physical arcs capacity \(W+1\). The resulting unicast rate is the rooted return cut \(c_w(x)\) of [Pillar 4, Theorem 2](../astra_datg4_beyond_hamidoune_submodular_isoperimetry_allq/report.md), with rational rates interpreted by common scaling. This is a separate vertex-capacitated experiment. That theorem gives
\[
 W-w_x-qc_w(x)=
       \text{unused exterior mass}+\sum_\gamma f_\gamma(|E(\gamma)|-g)\ge0.
\]
Consequently for normalized weights
\[
 \min_i(Mw)_i= 1+\min_x
 \{q(w(O(x))-c_w(x))-(1-w_x-qc_w(x))\}.                            \tag{24}
\]
In particular a root saturating its outgoing vertex capacity for each law certifies \(v_q\le1\). At equality for that law such a root must exhaust exterior capacity on shortest returns. On the unit-weight interval close each backbone by the step \(d+1-i\) to zero. The resulting \(d\) internally disjoint returns exhaust all \(qd\) exterior vertices at length \(g\). Formula (24) does not identify \(v_q\) with a single fixed min-cut.

**Prime realizations.** A module is a set seen identically in both directions by every outside vertex. Prime means there is no proper nonsingleton module. First remove irrelevant vertices so every remaining vertex is reachable from \(s\) and can reach a terminal. For the positive-rate problem this leaves all useful source-terminal paths. Add a return from each terminal to \(s\) if absent. Replace each arc by a directed path of length \(L\) with private interiors. The result is strong and each cycle has length at least \(L\). A source cut is unchanged by added returns. Each crossing old arc costs at least one new arc and one suffices by placing interiors on the tail side. Routing trees lift and project after pruning unused branches since interiors have unique continuation and a tree never needs to reenter \(s\). A proper module in a strong digraph has an external predecessor and an external successor. Two distinct members would share both. Two vertices sharing a predecessor must be first interiors on different paths, whose unique next interiors are distinct since \(L\ge3\). This proves primality. Uniform dual mass on the \(L-1\) interior vertices of any one path gives \(v_q\le g/(L-1)\) because each column sees at most one supported predecessor.

For (23) start with \(m\) source arcs to relays \(u_i\) and one terminal \(t_R\) for each \(r\)-subset \(R\subseteq[m]\), with \(u_i\to t_R\) exactly for \(i\in R\). This is the directed combination network of [Ngai and Yeung, as recorded in Theorem 8.1 here](https://iqua.ece.toronto.edu/papers/cnc-it11.pdf#page=24). A routed packet must use at least \(m-r+1\) source branches to meet every \(R\). Equal sharing on all subsets of that size saturates the source links, and each relay copies to its incident receivers within unit capacity. Any \(r\) Vandermonde evaluation rows at \(m\) distinct field points are invertible, giving rate \(r\), the incoming cut. The preceding delayed construction also works over small fields.

After adding returns and subdividing, every arc advances one phase modulo \(3L\), and there is an actual \(3L\)-cycle. These two homomorphisms give \(f=c=3L/(3L-1)\) and \(h=2\). All cycles use \(s\), so (20) gives \(C=n-1\). Take \(m=2r\) and let both \(r,L\) grow for the last assertion. \(\square\)


### Independent commodities

On an interval the same trees handle independent messages from one source to any specified sinks at every nonnegative rate vector of sum at most \(d\). Time-share the trees and prune each to its intended receiver. The joint source cut proves optimality even with coding. There is also a separate strong prime example with genuinely different sources. For any \(k\ge g\) its exact equal rates per pair are \(2/k\) by fractional multicommodity flow and \(1\) by linear coding.

To see this, use distinct vertices \(s_i,u_i,t_i\) for \(i\in\mathbb Z_k\) and four more vertices \(a,b,c,d\). The links are
\[
 s_i\to u_i,\quad u_i\to a,\quad a\to b,\quad b\to t_i,\quad
 u_i\to t_j\ (j\ne i),\quad t_i\to c,\quad c\to d,\quad d\to s_i.
\]
The demands are \(s_i\leadsto t_i\). Subdivide every link privately into \(L\ge q+3\) links. The base is strong and the preceding prime argument applies. Every route for any pair must use \(a\to b\) or \(c\to d\), since deleting both leaves no demanded path. The sum of flow rates is at most two. For each \(i\) send \(1/k\) through \(a,b\) and \(1/k\) via
\[
          s_i,u_i,t_{i+1},c,d,s_{i+1},u_{i+1},t_i.
\]
Each source port carries \(3/k\le1\), each of the two common links carries one, and every other link carries at most \(2/k\). These flow paths lift under subdivision. For coding, \(u_i\) copies \(X_i\) to \(a\) and to every other terminal. Send \(\sum_i X_i\) along \(a\to b\) and copy to every terminal. Each receiver buffers its shorter paths and subtracts the other symbols, over any prime field. The single outgoing port of each source bounds its rate by one, also conditionally on all other messages. Thus the gain \(k/2\) is unbounded for this traffic model as well.

## 8. The same acyclic sets and both capacities at different game values

### Theorem 8. A full list of indistinguishable orientations

Fix \(r\ge2\), put \(s=r+1\), and let \(H_b\) be a star with center zero, \(b\) leaves receiving from the center and \(r-b\) leaves sending to it. For \(0\le b\le r\) put \(D_b=C_g[H_b,\ldots,H_b]\). These are strong \(q\)-free graphs on the same labeled underlying graph. They have the same acyclic subsets and hence the same \(X^{(q)}\), and
\[
\begin{gathered}
 P_{D_b}(z)=(1+z)^{gs}-((1+z)^s-1)^g,\qquad a(D_b)=qs,\\
 (h,f,c)=(2,g/q,g/q),\qquad C(D_b)=qs,\qquad S(D_b)=4.
\end{gathered}\tag{25}
\]
Their values strictly decrease with \(b\). More explicitly
\[
 v_q(D_b)=\frac{q+\eta_b}{g},\qquad
 \eta_b=
 \begin{cases}
  1& b=0,\\
  (b+1/q)^{-1}&0<b<r,\\
  1/r&b=r .
 \end{cases}                                                       \tag{26}
\]
The endpoints are opposites up to relabeling. Every intermediate member gives a non-opposite comparison with \(D_0\). In particular the joint data in (25) fail to determine whether the inequality is tight, even with \(f=c<q/(q-1)\).

**Proof.** The two endpoints are the inward-star comparison from [Pillar 27, §8.1](../astra_datg27_directed_commutative_algebra_symbolic_powers_allq/report.md). We give simultaneous certificates for the interpolation and for both capacities. Every child is a DAG. Freeness follows from projection and strength from taking a lap through the complete joins. A subset is acyclic exactly when it misses a block, giving the polynomial by subtraction. Equations (5) and (7) give the coloring values. A child has \(a=R_K=s\) by triangularity. Its complement has \(a=2\) since two leaves form a digon there and any center-leaf pair works. A rank-two fit is the indicator matrix of belonging to the same part of the bipartition. Thus (11) gives \(qs\) and \(2+2\) respectively. These same witnesses work on all strong powers as in §3.

Here are explicit game vectors. For \(B=I+qA_{H_b}\), use \(x,y\ge0\) with \(Bx\ge\mathbf1,\ B^\top y\le\mathbf1\) and common sum \(Z\), which certify \(\eta_b=1/Z\) by normalization. For \(b=0\) take unit mass at the center on both sides. For \(b=r\) take one unit at each leaf on both sides. Otherwise put one unit at every receiving leaf on both sides, add \(1/q\) at the center in \(x\), and add \(1/q\) at any one sending leaf in \(y\). Each sending row now receives one from the center, and the center row receives at least \(qb\). The center column receives one from the chosen sender, every receiving column gets one from itself, and each sending column gets at most \(1/q\). This proves the child values. Place \(1/g\) times the normalized vectors in each block. The next block adds \(q/g\) to each row score and the previous block adds \(q/g\) to each column score. This proves (26), including strict decrease since \(r-1+1/q<r\). Reversing the cycle labels and swapping sending and receiving roles gives \(D_b^{op}\cong D_{r-b}\). The distinct values exclude isomorphism to either endpoint for each intermediate graph. \(\square\)

In \(D_0\) the maximizing law just constructed is supported on the centers. Every other vertex hits two centers. This is the second equality pattern of Theorem 4. Positivity of the law in the interval rigidity statement is essential. In the other direction, the tower row of §1 shows that equality can coexist with arbitrarily large fractional and circular numbers. Neither comparison separates the truth values of weighted CH.

## 9. Exact verification and limitations

Run the [standalone verifier](verify_astra_datg48.py) from the repository root.

~~~bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg48_directed_coloring_dichromatic_sperner_netcoding_allq/verify_astra_datg48.py
~~~

The code uses integer bit sets and rational or prime-field arithmetic. The simplex routine maximizes \(c^\top x\) under \(Ax\le\mathbf1,\ x\ge0\) by Bland pivots and checks both primal and dual feasibility and equality of objectives. It uses maximal DAG incidence rows in (3), and \(M^\top\) for the reciprocal game, with normalization and a direct saddle check. The circular search tests the finite reduced fractions proved in §2, fixes rotation, checks both directions of arc constraints and tests every tied class. Larger instances use the explicit palettes and matching lower certificates. The code rejects disabled assertions.

| Check | Independent comparisons |
|---|---|
| Intervals | Weighted subset optimization against cyclic windows, rational covers, explicit root omissions, equality reconstruction, primal and dual games, fitting ranks for both conventions and nonconstant independent blow-ups |
| Substitutions | Direct subset and palette calculations against (5)–(7), including isolated children, unequal demands and nonidentical children, diagonal block compression and expansion |
| Zero-error codes | Ordered-code enumeration against (13), constant-sum codes, strong-product tensor ranks, direct tests of the forbidden entries of each fit |
| CH | Open and marked LPs, rooted and scalar tests, support laws, the threshold gadget, the capacity boundary in (20), and strict and endpoint circular witnesses |
| Networks | Coefficients of both inverse products against simple-path enumeration over \(\mathbb F_2,\mathbb F_5,\mathbb F_{101}\), the first nonzero cycle return, disjoint trees and backbones, relay hitting sets, Vandermonde minors, subdivision structure, a dual game bound, independent flow loads and decoding on basis vectors |
| Blindness | Full acyclic polynomials on small cases, complementary triangular minors, both ranks and saddle laws through all intermediate orientations |

The integer ranges are finite regressions, including \(2\le q\le9\) for intervals with \(1\le d\le4\), \(2\le q\le7\) and \(2\le r\le4\) for the stars, and \(2\le q\le8\) for the multicast constructions. Exhaustive subset and palette checks are restricted to smaller orders as marked in the code. A measured Linux run of the command above exited 0 in 10.661 seconds with peak RSS 15,664 KiB, no warnings and no bytecode artifacts in the deliverable directory. The proofs above handle the unbounded parameters. The verifier does not compute general Shannon capacities by finite truncation, decide the unrestricted conjectures or constitute Lean verification.

The earlier indexed corpus entry **CH.StrictCorrection.OneVertexAcyclicCover.bound** selects rows after deleting one vertex at a fixed cutoff. The all-cutoff feedback argument used in (20) is already in Pillar 43. The fractional threshold and rooted deletion tests here use distributions over induced DAGs. The remaining distinction is the cost of the diagonal in (1). The strict open bound (16) alone does not supply the vertex-dependent quantitative margin \(w_i/q\). No general implication from that margin-free statement is assumed.

