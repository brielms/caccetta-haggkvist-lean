# Directed persistence at the forbidden return time

**Pure DATG · Pillar 16 · All integers \(q\ge2\)**

## Abstract

A directed cycle has several persistence diagrams. Even the two ways of symmetrizing its distance lead to different algebra. For the tight interval \(T=I(qd+1,d)\) we give the entire ordinary persistence module of each closed Dowker nerve, both symmetrizations, the round-trip sum and the ordered directed flag complex over **any field**. The sphere calculations for Dowker and min-Rips give intervals directly. For the more complicated groups, signed cyclic orbits give finite polynomial gcd formulas for every interval multiplicity. In particular a max-Rips structure map between one-dimensional spaces can vanish in characteristic two and be invertible in characteristic zero. In the rooted return filtration every finite bar of \(T\) has length one.

We give natural substitution formulas, including a simultaneous splitting of the Dowker maps using chains on rectangles. The splitting yields strongly connected examples in which **a tight graph and a graph with slack \(q\) have identical Dowker barcodes**. Reversal also hides an arbitrarily large difference of minimum outdegrees from all the unmarked filtrations together, even with the rooted return diagrams attached.

For weighted Caccetta–Häggkvist (CH), we give a criterion on the image of marked cycles, a circular enlargement test, a test on pair restrictions and a mass integral of first-return ranks. Positive equality in the first two rigid cases recovers the interval. The return test also certifies a nontrivial tight substitution. A weight and radius bifiltration retains the entire score distribution and has explicit ranks and minimal resolutions on intervals and unequal transitive substitutions. The weighted criteria are sufficient conditions. **Unrestricted CH remains open here.**

### Guide to the formulas

| Object | Where to evaluate a bar or a map |
|---|---|
| Closed Dowker, min-Rips and sum-Rips | §§1–2 |
| Injective directed flags, including the terminal bars | §§2–3 |
| Max-Rips, including modular effects | §§2 and 4 |
| Rooted distances with a positive return | §5 |
| Substitutions and blind pairs | §§6–7 |
| Stability and its limits | §8 |
| Weighted CH and rigidity | §§9–10 |
| The mass bifiltration, ranks and Betti numbers | §11 |
| Reproduction and remaining questions | §12 |

## 1. Conventions and the three scale ranges

Let \(D=(V,E)\) be finite, nonempty, simple and loopless. Put \(n=|V|\), \(A_{xy}=[x\to y]\), \(O(x)=\{y:x\to y\}\), \(I(x)=\{y:y\to x\}\), \(\delta^+=\min_x|O(x)|\). For \(w\ge0\) write \(w(S)=\sum_{v\in S}w_v\). Normalize a nonzero law to \(w(V)=1\). Our target is
\[
 W_q(D,w)=\min_x (Mw)_x\le1,\qquad M=I_n+qA.                    \tag{1}
\]
Scaling restores the total mass, including the zero case. The uniform law gives \(n\ge q\delta^++1\). This is the contrapositive of [`LiteralAllQCH` in Core.lean](../../../LeanCH/DATG/Core.lean#L318) on the promised graphs. We use `QFree(q)` for the negation of its [positive closed walk predicate](../../../LeanCH/DATG/Core.lean#L134). [`WeightedAllQCH` in Core.lean](../../../LeanCH/DATG/Core.lean#L401) is phrased separately for zero-diagonal soft kernels and traces. Equation (1) is the diagonal-corrected **graph** assertion in this chapter. We make no identification of these two weighted predicates on an individual input.

Write \(d_D(x,y)\), often \(D_{xy}\), for shortest directed length with zero diagonal and infinity for an unreachable target. Put \(m=q+1\), \(h=\lfloor q/2\rfloor\), \(s_*=\lceil q/2\rceil\), and let \(g\) be directed girth, infinity if acyclic. Cutting at repetitions and splitting a shortest cycle show that
\[
 g=\min_{x\ne y}(D_{xy}+D_{yx}),\qquad
 \mathrm{QFree}(q)\ \Longleftrightarrow\ g\ge m.                 \tag{2}
\]
Every proper segment of a shortest cycle is geodesic, since a shorter replacement gives a shorter positive closed walk. In an extended quasimetric we can impose the separation in (2) directly. Claims using walks or equality with graph girth use the graph metric. Throughout the phase laws and CH criteria assume (2) with \(g\ge m\). The substitution and stability identities themselves need no girth bound.

At integer \(r\ge0\) let \(R_r=\{(x,y):D_{xy}\le r\}\). Its rows and columns are the closed balls \(B_r^+(x), B_r^-(y)\), respectively. Use the following filtrations.

* \(D^-_r\) consists of sets of sources in a column of \(R_r\). \(D^+_r\) consists of sets of targets in a row. These are the two Dowker complexes.
* \(F_r=\operatorname{dVR}_r\) has **distinct** letters in a word \((x_0,\ldots,x_k)\), with \((x_i,x_j)\in R_r\) for all \(i<j\). Different orders are different cells. Faces delete a letter with the alternating sign. We also treat the version allowing repeats in §3.
* \(V_r^\star\) for \(\star=\min,\max,+\) is the unordered clique complex on distinct pairs with \(D_{xy}\star D_{yx}\le r\), where \(+\) means the sum. No triangle inequality for the minimum is needed.
* The rooted filtration \(\mathcal R_x(L)\) uses **total length**, defined in §5.

Homology is ordinary over a field \(\mathbb F\) unless marked reduced. Empty faces are present. The complex with only the empty face has \(\widetilde H_{-1}=\mathbb F\). We use half-open bars \([a,b)\), allowing \(b=\infty\). Equal-grade births and deaths leave no bar. A diagram on the integers extends constantly to the right up to the next integer, and by zero below zero.

**Proposition 1 (phase laws).** In every degree \(D^-\) and \(D^+\) give isomorphic persistence modules. The support of each ordered flag is a face of both nerves and of \(V^{\min}\). Up to radius \(h\), \(F\) is an ordinary subcomplex of all three after forgetting the unique order. If \(3r\le q\), it equals \(V_r^{\min}\). The inclusions
\[
 V_r^{\max}\subseteq D_r^-\cap D_r^+,\qquad
 V_r^+\subseteq V_r^{\max}\subseteq V_{2r}^+
\]
always hold. The following thresholds are exact.

| Scale | Forced behavior |
|---|---|
| \(0\le r\le h\) | \(V_r^{\max}\) and \(V_r^+\) are discrete. No two-way pair occurs in \(R_r\) off the diagonal. |
| \(h<r\le q\) | \(V_r^+\) is still discrete. Two-way pairs are possible precisely from \(\lceil g/2\rceil\) on, with both distances at least \(m-r\) at their occurrence. |
| \(r=m\) | The sum edges are exactly pairs on common shortest cycles of length \(m\), if any. The rooted first level is nonempty precisely at vertices of these cycles. |

For finite \(g\), every max-simplex of size at least two at scale \(r\) has all its ordered off-diagonal distances in \([g-r,r]\). For \(r\ge1\) the components of \(D^\pm,F,V^{\min}\) are exactly the weak components of the graph. In particular their degree-zero barcodes consist of one infinite bar per weak component and the remaining bars \([0,1)\).

*Proof.* Taking all common witnesses defines order-reversing maps on the nonempty face posets of the two nerves. Either composite contains its argument. Comparable order maps induce homotopic maps on order complexes by the usual prism homotopy. The same comparison under enlargement of the relation gives naturality on homology. An alternative chain proof is in §6. The first and last letters witness a flag. A two-way pair costs at least \(g\) in total. Before one occurs, a clique is a tournament, and failure of transitivity would give a cyclic triple, costing at most \(3r\). A max-clique uses any of its vertices as either witness. The elementary pair inequalities give the other inclusions. Splitting a shortest cycle as evenly as possible attains the first max edge. Equality in (2) forces the two geodesics together to be a simple shortest cycle. Each original arc connects its ends in the four indicated constructions, and a common witness or path stays inside one weak component. \(\square\)

Thus \(m\) is a first **permitted total length**. A cycle of that length is already a chain of edges at radius one. It need not produce a new homology class at radius \(m\). A graph consisting of a longer directed cycle postpones the return, and a DAG omits it entirely. At \(2r\le q<3r\) the directed \(m\)-cycle split into three nonempty segments of length at most \(r\) gives a min triangle with cyclic orientation. This explains why the two early clique filtrations cannot simply be equated.

## 2. An all-degree barcode formula

Put \(T=I(qd+1,d)\), \(d\ge1\), with steps \(1,\ldots,d\) on \(\mathbb Z/n\), \(n=qd+1\). For least nonnegative residue \([\,\cdot\,]_n\),
\[
 D_{xy}=\left\lceil [y-x]_n/d\right\rceil,\quad
 D_{xy}+D_{yx}=m\quad(x\ne y),\quad
 s=\min(rd,n-1),\quad t=n-s.                                     \tag{3}
\]
Indeed a walk must cover at least the residue, achieved by full steps and a remainder. For residue \(ad+b\) with \(1\le b\le d\) the reverse is \((q-a-1)d+(d+1-b)\). This proves (3), girth \(m\), and the entire sum barcode, one \(H_0[0,\infty)\) and \(n-1\) copies of \(H_0[0,m)\).

**Theorem 2 (two run formulas).** For either closed nerve or min-Rips add one ordinary \(H_0[0,\infty)\). At each \(0\le r<q\) put \(T_0=n-s\) for the nerves and \(T_0=n-2s\) for min-Rips. If \(T_0\le0\) the reduced list is empty. Otherwise divide \(s=lT_0+j\), \(0\le j<T_0\).

| Test | Reduced degree | Copies |
|---|---:|---:|
| \(j=0\) | \(2l\) | \(T_0-1\) |
| \(j>0\) | \(2l+1\) | \(1\) |

There is no reduced list from \(q\) on. For each degree output the indicated multiplicity on each maximal nonempty consecutive run, from its first radius up to **one past its last**. This includes the reduced degree-zero bars. All changes of grade and skipped ranges are handled by integer division.

*Proof.* \(N(n,s)\) denotes the complex generated by the cyclic windows of span \(s\), containing \(s+1\) labels. Equation (3) gives this same labelled complex for both nerves. The min graph is the undirected cycle power with cyclic separation at most \(s\). It is complete for \(2s\ge n\). Here are the classical topological inputs for the simplified table. The independent calculation in §2.1 evaluates the same barcodes using only deletion, translation and polynomial arithmetic.

1. The [circular nerve calculation of Adamaszek, Adams, Frick, Peterson and Previte-Johnson, §§3 and 5](https://arxiv.org/pdf/1410.4336) replaces \(N(n,s)\) by a double suspension of \(N(s,2s-n)\) for \(n/2\le s<n-1\). This keeps \(T_0\) fixed and removes \(T_0\) from \(s\). The endpoints are \(T_0\) points at span zero and a circle at positive span less than half the order, by the good cover by short closed arcs. Their Theorem 5.9 identifies the **same labelled** cyclic polytope boundary \(\partial C_{2l+2}(n)\) as a homotopy equivalent subcomplex throughout the open odd range. Hence all its inclusion maps are isomorphisms.
2. [Adamaszek and Adams, Theorem 4.3 and Proposition 4.9](https://arxiv.org/pdf/1503.03669) give \(n-2s-1\) even \(2l\)-spheres at \(s/n=l/(2l+1)\) and one odd \((2l+1)\)-sphere strictly between consecutive such fractions. The identity on cyclic labels is a cyclic homomorphism in the open range, inducing a homotopy equivalence. Indeed the winding fraction of the regular power is \(s/n\), attained by repeated \(s\)-steps and bounded above by the step bound.

These comparisons are exactly division by the displayed \(T_0\). Each even equality occurs at most once. A positive-degree class cannot cross a zero group in its degree. The constant component splits off by a fixed vertex. This proves the persistence statement, including its maps. \(\square\)

### 2.1. Signed cyclic orbits

We give a second, self-contained arithmetic evaluation that also handles the late flags and max-Rips in all degrees. It requires no sphere or field-splitting theorem. Its cost can be exponential or factorial. This is a finite formula in \(q,d,\operatorname{char}\mathbb F\), with polynomial gcds in place of unevaluated homology ranks.

For \(p\) letters form the following lists, at each \(s\) in (3).

* **Unordered.** Use positive cyclic gaps \((c_0,\ldots,c_{p-1})\) summing to \(n\), up to cyclic rotation. Keep the lexicographically least rotation. Its representative \(w\) starts at 0 and lists the successive partial sums through \(p-1\). For max-Rips require every gap \(\ge t\). For either nerve require some gap \(\ge t\). For min-Rips require every proper consecutive gap sum \(a\) to satisfy \(\min(a,n-a)\le s\).
* **Ordered.** Use all distinct words \(w=(0,u_1,\ldots,u_{p-1})\) with every later-minus-earlier residue at most \(s\). No cyclic rotation of letters is imposed.

Let \(z\) translate labels by one. Each ordered representative has \(h_w=n,\ \epsilon_w=1\). For an unordered one with least gap period \(j\), put \(h_w=\sum_{i<j}c_i\), \(\epsilon_w=(-1)^{j(p-j)}\). Set \(f_p(a)=\sum_w h_w\) on the list at radius \(a\), zero for an empty list. In particular for max-Rips,
\[
 f_p(a)=\frac np\binom{n-pt+p-1}{p-1}\quad(pt\le n),            \tag{4}
\]
and zero otherwise. Marking an initial vertex gives \(n\) choices and a weak composition of \(n-pt\), counting each face \(p\) times.

For \(p>1\) make a polynomial array \(P_p(b)\) from the list at radius \(b\). Delete letter \(i\), numbering from zero. For an ordered word subtract the new initial label \(v\) modulo \(n\) to get the target representative. Add \((-1)^i z^v\) in its row. For an unordered word rotate the surviving clockwise list left by \(j\) places to start its canonical gaps, then subtract its new first label \(v\). Add
\[
                 (-1)^{i+j(p-1-j)}z^v
\]
in that row. Any tied choice works. For \(p=1\) use no rows. For a subset \(U\) of the row list put
\[
 \begin{split}
 L_p(b;U)&=\sum_{w\in U}h_w-\deg\gcd\{\det B:\ B\text{ uses all }|U|
       \text{ rows and }|U|\text{ columns of }\\
 &\hspace{46mm} [\,\operatorname{diag}_{w\in U}(z^{h_w}-\epsilon_w)
                         \mid P_p(b)|_U\,]\}.
 \end{split}                                                       \tag{5}
\]
The empty value is zero. Use the prime field for all gcds. Extension to any field of the same characteristic preserves nonzero minors and ranks. Write \(L_p(b)\) for all rows and \(L_p(b;>a)\) for just rows first present after \(a\).

**Theorem 3 (all endpoints, all fields).** For \(0\le a\le b\le q\) and \(k=p-1\), set
\[
 R_k(a,b)=f_p(a)-L_p(a)-L_{p+1}(b)+L_{p+1}(b;>a).               \tag{6}
\]
Take \(R_k(-1,b)=0\). For **each** \(0\le i<j\le q\), include \(H_k[i,j)\) with multiplicity
\[
 R_k(i,j-1)-R_k(i-1,j-1)-R_k(i,j)+R_k(i-1,j).                   \tag{7}
\]
Include \(H_k[i,\infty)\) with multiplicity \(R_k(i,q)-R_k(i-1,q)\), \(0\le i\le q\). Use \(1\le p\le n\). These finite sums, products, determinants and gcds specify the full modules as direct sums of interval modules, including in characteristics dividing \(n\).

*Proof.* A support is in a window precisely when its complementary gap can have length at least \(t\). A max edge requires separation in both directions at least \(t\), so consecutive gaps suffice. The other lists follow from (3). In each translation orbit the first \(h_w\) translates give distinct oriented basis cells. The next is the first with sign \(\epsilon_w\) by the permutation of its orientation. Hence the orbit is exactly \(\mathbb F[z]/(z^{h_w}-\epsilon_w)\). Deletion commutes with translation and has the specified signs. Projecting to the rows in \(U\) gives a cokernel presented by the displayed array. Over the polynomial Euclidean domain, elementary row and column operations preserve the ideal of maximal minors. Diagonalizing by division gives a full row diagonal because the relation columns already have full rank. The cokernel dimension is the sum of the degrees of those diagonal entries, the degree of the gcd. Subtraction proves (5) is the projected image dimension. No Fourier averaging has occurred.

For any filtration with nested cellular bases, cycles at \(a\) have dimension \(f_p(a)-\operatorname{rank}\partial_p(a)\), with the index here counting letters. Boundaries at \(b\) among them are precisely the boundaries projecting to zero on cells born after \(a\). Every such boundary is a cycle already at \(a\). This proves (6). Finally a surviving interval contributes one exactly when born by \(a\) and still alive at \(b\). Taking the two differences gives (7). For completeness, interval decomposition on a finite chain follows by choosing at the earliest nonzero space a vector with latest nonzero image, following it to that image, and choosing a functional taking value one there. Pull the functional back along its lifetime, zero elsewhere. This splits off that interval because the vector dies next and earlier spaces are zero. Iterate on the kernel. Extend the last level constantly. \(\square\)

## 3. The order matters

**Proposition 4 (flags of \(T\)).** The \(H_0\) bars are those of the nerves. \(H_1\) has the single bar
\[
             [1,\lfloor n/(2d)\rfloor+1).
\]
Through \(2s\le n\) there is no higher homology. At \(r=q\) the positive-degree list consists of
\[
           {!n}=\sum_{j=0}^n(-1)^j\binom nj(n-j)!
                    \quad\text{copies of } H_{n-1}[q,\infty).
\]
All other bars have finite ends \(\le q\) and are given by (5)–(7) on the ordered list. In particular replacing the last level by a simplex changes the answer.

*Proof.* On a support in clockwise order, mark the gaps shorter than \(t\). The clockwise starting point of a marked gap must precede the later endpoint in the word, since reversing that pair would exceed \(s\). Conversely every forbidden inversion reverses the endpoints of a clockwise path of total length \(<t\), hence violates at least one such local constraint. For a singleton use gap \(n\). There is an order exactly when there is at least one unmarked gap. Cutting at these gaps gives chains of lengths \(a_1,\ldots,a_b\). The exact number of orders is \(p!/\prod a_i!\). This also gives an alternative census for (6).

For \(2s<n\) the nonempty ordered cells identify with the faces of \(N(n,s)\). At \(2s=n\) a second possible cut requires just two antipodal letters. The two orders then give the two possible short lifts. More explicitly the whole complex for \(1\le s\le n/2\) is the quotient by translation by \(n\) of increasing integer words of span at most \(s\). Each finite interval of consecutive integers in the lift contracts by folding its least vertex onto the next one, so every finite cycle above degree zero bounds upstairs. The locally finite lift is contractible by the same argument on compact spheres. Translation is free and properly discontinuous. This proves the circle assertion, with the same unit polygon generator throughout.

For every \(1\le s\le n-1\), triangles of increasing lifts replace any directed edge by its chain of positive unit steps modulo boundaries. Thus every 1-cycle is a multiple of the unit polygon. If \(2s>n\), the boundary of \((0,s,2s-n)\) after these replacements is one copy of that polygon. This proves the stated death, including over finite fields.

At \(s=n-1\) use augmented chains on all injective words. Match in stages \(j=1,\ldots,n\) after relabelling by \(1,\ldots,n\). With sentinel 0 before the first letter, pair a surviving word missing \(j\) with insertion of \(j\) just after \(j-1\). Inductively the survivors contain all earlier letters and avoid their prescribed successions. Insertion preserves those conditions, as does deleting an immediately following \(j\) in the inverse operation. Orient unmatched incidences downward and matched ones upward. On a directed cycle choose the least upward stage \(j\). Down steps must alternate with up steps since up steps cannot be consecutive and the numbers are equal. Hence earlier letters survive throughout. After insertion no later insertion can separate \(j-1,j\) and removing that \(j\) would be the reversed matched incidence. This excludes a cycle. Unit cancellation is legitimate over every field. Indeed in each adjacent pair of degrees the matched square minor is triangular after ordering the pairs by the acyclic arrows. Its full rank gives a lower bound on the boundary rank. In degrees with no unmatched cells the two adjacent lower bounds already sum to the chain dimension, so are exact. Only full permutations avoiding every prescribed succession survive. Contracting any \(j\) prescribed successions, including an initial run at the sentinel, leaves \((n-j)!\) permutations. Inclusion-exclusion gives the displayed count. No length-\(n\) word is allowed earlier. \(\square\)

**Repeated-letter convention.** If all forward-admissible words are used, quotient by words with adjacent repeats and give a degenerate face value zero. On \(T\) the entire answer in this convention is **Theorem 2 for the nerves**. Projection to the support sends a distinct word to its oriented face and others to zero. Over each nonempty nerve face choose the start of a containing window among its letters. It reaches the whole face, so prefixing it contracts the augmented word chains on that face, with adjacent repetitions interpreted as zero. The same local contraction holds for the simplex chains. A chain inverse is built recursively by filling the boundary already constructed on proper faces inside this carrier. The two composites are homotopic to identity by filling their differences, inductively in degree, in the same carriers. The projection itself commutes with radius inclusion, proving naturality on homology. This argument pinpoints the obstruction for distinct words, where prefixing can repeat a later letter.

## 4. Max-Rips beyond the onset

Write \(K_t\) for the unordered gap complex of (4). Its arrows go from \(t\) to \(u\le t\). Theorem 3 computes all degrees. The next formulas remove the determinants in the first two and exhibit a characteristic-dependent **map**.

**Theorem 5.** The ordinary degree-zero rank of \(K_t\to K_u\) is \(n,n/2,1\) according as \(2u>n,2u=n,2u<n\). Write \(E_t=n(n-2t+1)/2\) when \(2t\le n\), \(X_t=n(4t-n-1)/2\) in the middle range \(3t<n<4t\). The first Betti number is
\[
 b_t=\begin{cases}
 0& n\le2t\text{ or } n\ge4t,\\
 E_t-n+1-t[n=3t]&2t<n\le3t,\\
 1+X_t&3t<n<4t.
 \end{cases}
\]
For \(t>u\), the first rank is zero if \(n\le2t\) or \(n\ge4u\). In the rest it is \(b_t\) if \(n\le3u\). For \(3u<n<4u\) put \(M_u=n-2u\), \(c=\gcd(n,t)\). The remaining ranks are
\[
 \begin{cases}
 b_t&t>M_u,\\
 X_u-c+1+\left[(n-3t)/c\ne0\text{ in }\mathbb F\right]&t=M_u,\\
 b_u&t<M_u .
 \end{cases}                                                       \tag{8}
\]
All positive-degree maps vanish when \(t\ge2u\).

*Proof.* At \(n=2t\) there is just a matching. Above that order the steps \(t,t+1\) connect the graph by their difference. For \(n<3t\) there are no triangles and at equality precisely \(t\) disjoint triangles. This proves the low-range dimensions. For \(t>u,\ n\le3u\), none of the source edges occurs in a target triangle, so the cycle map is injective.

Suppose \(n>3u\), put \(a_*=n-3u\), and work modulo target triangle boundaries. Use oriented edges \(e_i(a)=[i,i+u+a]\), \(0\le a\le a_*\). These are all edges in triangles, allowing reverse duplicates. Each triangle has consecutive gaps \(u+a,u+b,u+c'\) for \(a+b+c'=a_*\). Comparing the triples of offsets \((a+1,0,a_*-a-1)\) and \((a,1,a_*-a-1)\) gives
\[
 e_i(a+1)-e_i(a)=f_{i+u+a},\qquad
 f_j=e_j(1)-e_{j+1}(0),\quad \partial f_j=[j+1]-[j].
\]
Consequently \(C=e_i(0)-\sum_{k=0}^{u-1} f_{i+k}\) is independent of \(i\), by differencing consecutive values. Thus \(e_i(a)=C+\sum_{k=0}^{u+a-1}f_{i+k}\). With \(P=\sum_j f_j\), every triangle says \(3C+P=0\). Reverse duplicates occur exactly for \(n\ge4u\) and impose \(2C+P=0\). These relations suffice, since substitution into the definitions recovers each \(f_j,C\), and accounts for every triangle and orientation. The core generated by the \(e_i(a)\) is connected. Its cycles are generated by \(C,P\) with the indicated relations. The remaining edges, whose forward gaps lie strictly between \(n-2u\) and \(2u\), occur freely, adding \(X_u\) cycles in the middle range. This proves the dimension formula.

In that range \(t>M_u\) uses only free edges. For \(t<M_u\) the source has all free edges and the two steps \(t,t+1\) that realize all \(f_j\) by differences with common start. A step \(t\) then realizes \(C\) modulo the \(f_j\). Surjectivity of these chain representatives implies surjectivity on cycles since the vertex boundary is unchanged. At \(t=M_u\) the available core consists of \(c\) disjoint step cycles. Contracting them gives a connected graph with \(c\) vertices and \(X_u\) free edges. Its cycle space of dimension \(X_u-c+1\) lifts by paths inside the contracted components. The remaining cycles map to the span of
\[
               (n/c)C+(t/c)P=((n-3t)/c)C .
\]
Indeed each step cycle winds \(t/c\) times in the \(f\)-coordinates. This proves (8).

Finally, if \(n\ge2t\) and \(t\ge2u\), move the labels at cyclic distance \(<u\) from 0 outward by \(u\) on their own side, sending 0 to \(u\). Fix all other labels. A source face has at most one moved label. Its union with its image is a target face by \(t-u\ge u\), and the image lies in the link of 0 since \(n\ge4u\). Two contiguities contract the inclusion. For \(n<2t\) the source has no positive homology. \(\square\)

For \(d=1,\ n=4u-1,\ t=2u-1,\ u\ge2\) both first spaces have dimension one and the multiplier is \(-2(u-1)\) in the above generators. Thus \(t=2u-1\) can retain a class in characteristic zero. At \(n=7\) it loses that class in characteristic two. This example rules out reconstructing the diagram by matching equal Betti numbers.

## 5. Positive returns as a separate persistence module

Following [Pillar 1, §9](../astra_datg1_glmy_path_homology_and_directed_hodge_allq/report.md), hold the two occurrences of \(x\) fixed. A degree-\(k\) generator is a nonempty word \((v_0,\ldots,v_k)\) off \(x\) with adjacent letters distinct, of grade
\[
             D_{xv_0}+\sum_{i<k}D_{v_i v_{i+1}}+D_{v_k x}.       \tag{9}
\]
Use alternating deletion of the interior letters, zero on a singleton, dropping adjacent-repeat faces. This is the normalized differential because the two deletions of a doubled letter cancel and other faces remain degenerate. The triangle inequality preserves the filtration. Infinite grades are omitted. This measures returns with shortest intervening segments, which may themselves pass through \(x\) at late levels.

**Theorem 6.** The first \(H_0\) birth, with infinity denoting no birth, is \(g_x=\min_{v\ne x}(D_{xv}+D_{vx})\). At finite \(g_x\) the complex is the order complex of the vertices with these two distances summing to \(g_x\), ranked by \(D_{xv}\), with \(v<v'\) when the rank increases by \(D_{vv'}\). On \(T\) there is one essential \(H_0[m,\infty)\). Every finite bar on this interval is \([L,L+1)\). Its multiplicity in degree \(k\) is
\[
 \# W_k(L)-\nu(B_k(L))-\nu(B_{k+1}(L))-[k=0],\qquad L\ge m,    \tag{10}
\]
where \(W_k(L)\) lists the words in (9) on \(1,\ldots,n-1\) at root zero using (3), of grade at most \(L\). \(B_k\) is their signed deletion array, \(B_0=0\), and \(\nu(B)\) is the largest order of a minor with nonzero determinant in the prime field, including order zero. Only \(L<(k+3)q\) need be tested. At \(L=m\) the only possible finite bars are \(\binom{d-1}{q}\) in degree \(q-1\).

*Proof.* A vertex first occurs at the stated minimum and augmentation guarantees a nonzero class. At this minimum, expanding by shortest segments gives a simple return through \(x\), or removing a repeated segment would shorten it. Each proper segment is geodesic. Conversely a chain of the indicated ranks expands to such a return. Thus the complex is pure of dimension \(g_x-2\) with the rooted shortest cycles as facets.

For \(T\) translate the root to zero and prefix the letter 1 in the augmented complex, sending a degenerate word to zero. For \(v\ne0\) one has \(D_{1v}\le D_{0v}\), and \(D_{01}=1\). Thus the usual prefix contraction \(\partial H+H\partial=1\) costs at most one extra unit, including the empty word once \(L\ge m\). Every reduced map to the next grade vanishes. Formula (10) now follows by dimension, and all chains through degree \(k+1\) have stabilized by \((k+3)q\).

For the first grade, the \(m\) steps have total positive increment \(n\), since \(md<2n\). Their deficits from \(d\) sum to \(d-1\). Rank \(i\) has position \(id-s_i\), where all weakly increasing sequences \(0\le s_1\le\cdots\le s_q\le d-1\) occur. In lexicographic facet order the new faces are exactly those containing every jump rank \(s_i>s_{i-1}\), with \(s_0=0\). Omitting a jump permits lowering it to its predecessor. Conversely the first lexicographic decrease must change a jump. After the first simplex, the attaching intersection is a cone if some rank is not a jump, and the full boundary otherwise. The relative homology sequence therefore adds a top class precisely for the strictly increasing positive choices, giving the binomial coefficient. \(\square\)

For general graphs (6)–(7) still apply to the finite truncations of (9) with the three ranks evaluated by minors instead of (5). For fixed degree only finitely many words in that degree and the next are needed. This length filtration differs from the unrooted magnitude filtration of [Pillar 13](../astra_datg13_directed_persistance_magnitude_homology_and_spectral_sequences_allq/report.md).

## 6. Substitution as a theorem about maps

Let \(D=G[H_i]\) retain the nonempty fibers and put all possible cross arcs above each base arc. Write \(V_i=V(H_i)\). Suppress stays in the projection of a walk. A short closed walk either stays inside a fiber or gives a short positive closed walk on the base. Conversely base walks lift with arbitrary endpoint labels when they have positive length. Thus the substitution is \(q\)-free exactly when the base and fibers are. As in [Pillar 7, (15)](../astra_datg7_directed_ricci_curvature_and_magnitude_allq/report.md),
\[
 D_{(i,x),(j,y)}=
 \begin{cases}
 (d_G)_{ij}&i\ne j,\\
 T_i(x,y)=\min\{d_{H_i}(x,y),\ell_i\}&i=j,
 \end{cases}
 \quad
 \ell_i=\min_{i\to j}\{1+d_G(j,i)\}.                              \tag{11}
\]
The empty minimum is infinity. Indeed the least cost of an excursion out and back is \(\ell_i\), independently of its endpoints. Every fiber complex below uses \(T_i\), including **both** summands before taking their sum for \(V^+\).

For a complex \(X\) let \(C(X)\) be its augmented chains indexed by **number of vertices**. Then \(H_j C(X)=\widetilde H_{j-1}(X)\). Let \(P(X)\) be the summand killed by the map to a point, split by a fixed vertex. It has the same homology as \(C(X)\) for nonempty \(X\). All tensor products below have total grading and the usual alternating tensor signs. Choose the same representatives at every radius.

### 6.1. Symmetric cliques and ordered shuffles

**Theorem 7.** For any of the three unordered Rips constructions let \(L\) be the base filtration and \(X_i\) the fiber filtrations. In the grading of \(C\),
\[
 H C(V^\star(D))\cong H C(L)\ \oplus
 \bigoplus_{\varnothing\ne S\subseteq V(G)}
 H C(\operatorname{lk}_L S)\otimes\bigotimes_{i\in S}H C(X_i).     \tag{12}
\]
The link term is **zero** until \(S\) is a face. Once active it uses the link on the remaining base vertices, including the empty face. Every map is the tensor of the indicated inclusions. Thus dimensions of images multiply by graded convolution and bars in a tensor product intersect. This also computes injective flags through any initial range on which the base has no two-way pair, using the underlying supports of its flags as \(L\) and ordered chains in its fibers.

*Proof.* A face has base support in \(L\) and independent inner faces. In each augmented fiber chain space split off the empty face and the chosen vertex as the two-term point complex, leaving \(P(X_i)\). For the set \(S\) of factors in the latter summand, the remaining places are empty or carry their representative, exactly a link face. There is no boundary from a reduced factor to an empty place. This is a chain direct sum, natural with scale, and field Künneth gives (12). For oriented base relations a word cannot leave a block and return to it, since an intervening external place would require opposite directions. The base order is unique and deleting inner letters uses the same tensor signs after orienting by the block order. \(\square\)

**The exact all-scale flag law.** For multiplicities \(p_i\) choose a word of \(p_i\) distinct letters in each fiber, using the empty word when \(p_i=0\). Choose a word \(\lambda\) of these block multiplicities and interleave the fiber words in their own orders. The grade is
\[
 \max\left\{\max_{a<b,\ \lambda_a\ne\lambda_b}d_G(\lambda_a,\lambda_b),
          \ \max_i\max_{j<k} T_i(w_{ij},w_{ik})\right\},          \tag{13}
\]
with empty maxima zero. Delete at a position in \(\lambda\) and the corresponding occurrence in its fiber, with the sign of the global position. Omit the all-empty generator for ordinary chains. This is a persistence chain isomorphism by reading block labels then restricting to each block, with (11) giving exactly the comparison of grades. Equations (6)–(7), using \(\nu\) for the three ordinary arrays, give a finite barcode formula from these data. For repeated words use arbitrary fiber subsequences (even with adjacent repeats in a subsequence), imposing normalization only on the final interleaving. For returns use (11) in the consecutive sum (9) with the two endpoints fixed, excluding the root letter internally. These are chain formulas. A list of unmarked fiber Betti numbers would omit the occurrence data in (13).

### 6.2. A simultaneous splitting for Dowker persistence

For a finite relation \(R\subseteq U\times V\) let \(B(R)\) have one basis element \((P,C)\) of degree \(|P|+|C|\) for each rectangle \(P\times C\subseteq R\), allowing either side empty. Use ordinary augmented deletion on the concatenation with rows first, in fixed orders. Equivalently these are the augmented chains of the independence complex of the **missing** bipartite edges, in cardinality grading.

If both label sets are nonempty, naturally
\[
              H_j B(R)\cong\widetilde H_{j-2}(D^\pm(R)).          \tag{14}
\]
Indeed quotient by the subcomplex on row sets \(P\) having a common column, including the empty set. It is acyclic by filtering by row cardinality, since its fixed-row quotients are augmented simplices of columns. The remaining complex is \(C(\Delta U)/C(D^-(R))\). The connecting isomorphism gives (14), and exchanging sides gives the other sign. The quotient and connecting maps commute with enlargements. If just one ground set is empty, \(B\) is acyclic. If both are empty its homology is one copy in degree zero. For changing ground sets use rectangle inclusions throughout, so the latter degree-zero class dies as soon as a label appears.

At radius \(r\) put \(iRj\) for **distinct** base indices with \(d_G(i,j)\le r\), and \(E=R\cup\operatorname{diag}\). Let \(E_i=\{(x,y):T_i(x,y)\le r\}\). Call \(S\) active if every two distinct members are related both ways. On the complement set
\[
 P_S=\{h:\ \forall i\in S,\ hRi\},\qquad
 C_S=\{j:\ \forall i\in S,\ iRj\},\qquad E_S=E|_{P_S\times C_S}.
\]

**Theorem 8 (rectangle splitting).** With the grading in (14), for the full closed relation \(E_D\),
\[
 H B(E_D)\cong H B(E)\ \oplus\
 \bigoplus_{\varnothing\ne S\subseteq V(G)}
            H B(E_S)\otimes\bigotimes_{i\in S} H B(E_i).          \tag{15}
\]
A summand is zero before activation. Afterwards it has the ordinary tensor maps, including when the residual sets start empty. This describes **both** nerves as persistence modules upon restoring the single ordinary \(H_0\) summand. When the ground sets are nonempty, the graded shifts in (14) reproduce the suspensions in [Pillar 5, Theorem 5.2](../astra_datg5_dowker_nerve_equivariant_topology_allq/report.md).

*Proof.* Order the letters by block, with rows and columns kept as separate labels. This changes orientations by the sign of the corresponding shuffle. In a single block collapse all rows to one representative row and all columns to one representative column. On chains a repeated image on either side is zero. This is a chain map, split by inclusion because the representative diagonal is present. Crucially the splitting preserves the four patterns of nonemptiness of the two sides. The kernel \(K_i\) has no empty-empty part. Its row-only and column-only parts are the separate kernels of the augmented simplices mapping to a point. They are acyclic, since both source and target are acyclic and the maps split. Call their direct sum \(A_i\). The point rectangle complex is itself an augmented simplex on two labels. Thus
\[
 H(K_i/A_i)\ \cong\ H K_i\ \cong\ H B(E_i)
\]
by natural isomorphisms.

External admissibility depends only on the nonempty sides. The chain projections to the point part and to \(K_i\) thus act on the full complex and commute for different blocks. Split according to the exact set \(S\) of kernel factors. For \(S=\varnothing\) this gives \(B(E)\). In every other summand quotient out the span in which at least one selected factor is one-sided. This span is a subcomplex, since its selected one-sided factor has zero empty boundary. It is acyclic. To see this filter by the number of selected two-sided factors plus the number of remaining point letters. On the associated quotients the side patterns are fixed, and at least one factor is a one-sided acyclic kernel, tensored independently with the other fixed-pattern complexes. Any differential changing the pattern lowers the filtration. Finite induction on the quotients proves the claim.

Now both sides of every selected block must occur, forcing activation. The other allowed rows and columns are exactly \(P_S,C_S\), with their mutual condition \(E_S\). What remains is \(B(E_S)\otimes\bigotimes_{i\in S}(K_i/A_i)\). All projections, quotients and inclusions used the same representatives and commute with increasing radius, including at activation. Taking homology proves (15). \(\square\)

## 7. What even complete one-parameter barcodes miss

### 7.1. A gap test for invisible fibers

**Lemma 9.** On the tight base at \(1\le r<q\) put \(t=n-rd\ge2\). The residual of an active nonempty \(S\) in (15) is acyclic unless **every** positive gap \(g'\) between successive marks of \(S\) has remainder 0 or 1 modulo \(t\). For a singleton use the gap \(n\). When that condition holds the residual has dimension one in total degree
\[
                \sum_{g'} \left(2\lfloor(g'-t)/t\rfloor+
                                      ((g'-t)\bmod t)\right).
\]

*Proof.* Activity means that each gap is at least \(t\). In a lifted gap \([x,x+g']\), the available rows are \(x+t+a\), the columns \(x+1+b\), \(0\le a,b<c=g'-t\). Indeed the previous mark must be far enough behind a row and the next mark far enough ahead of a column. Rows and columns from different gaps are mutually compatible in the required row-to-column direction. Within a gap the missing pairs satisfy \(0\le b-a<t-1\), with the diagonal of \(E\) allowed. Thus \(B(E_S)\) is a tensor product over gaps of augmented independence chains for this bipartite band.

For \(c=0\) this is the unit. For \(c=1\) it is the independence complex of an edge, of reduced cardinality degree one. Otherwise the neighborhood of column zero is just row zero. Delete columns \(1,\ldots,\min(c-1,t-2)\), whose neighborhoods contain that of column zero. Such a deletion preserves homotopy by folding to the smaller-neighborhood label, since any independent face containing the deleted label can add the other one. The pair of zero labels now forms a separate edge. If \(2\le c<t\) an isolated row remains, giving a cone. For \(c\ge t\), row 1 now sees just column \(t-1\). Fold rows \(2,\ldots,t-1\) onto row 1. This splits off a second edge and leaves exactly the band of size \(c-t\). An isolated edge contributes one to the cardinality degree by the join formula. Iterating proves the result. \(\square\)

**Theorem 10 (a tight/slack collision without reversal).** For every \(q\ge2,\ d\ge2q\) let \(B=I(qd+1,d)\). Let \(C_m\) be the directed \(m\)-cycle and \(L_m\) the transitive tournament in increasing order. Then
\[
               B[C_m]\quad\text{and}\quad B[L_m]
\]
are strong and \(q\)-free, and have identical closed Dowker persistence over every field, in both conventions of witness side. Their common answer is Theorem 2 for \(B\) plus \(n(m-1)\) copies of \(H_0[0,1)\). Their minimum outdegrees are \(dm+1\) and \(dm\). The order is \(nm=q(dm+1)+1\). Hence their uniform scores differ by \(q/(nm)\), the former attaining equality.

*Proof.* Suppose a residual in Lemma 9 survives. Summing its gaps gives \(n=kt+e\), \(1\le k\le n/t<q\), \(0\le e\le k\). Therefore
\[
                     (q-k(q-r))d=k+e-1 .
\]
The right side lies in \([0,2q-3]\). Divisibility forces \(k=1,e=0\), which would require \(r=0\). Thus no correction survives at \(1,\ldots,q-1\), regardless of the fibers. At \(q\) the cyclic fiber relation is full. In the transitive fiber one target sees every source, so its minus nerve is a simplex. The same holds later. By (15) only the base remains in positive radii, with its own maps. At zero the extra vertices die in the connected first level. Strong connectivity follows by travelling around the base, and (11) or walk projection gives the girth claim. Counting external blocks and the internal minimum gives the degrees. \(\square\)

A smaller comparison works for all \(q\). Use the base \(C_m\) and transitive fibers of sizes \((2,\ldots,2)\) versus \((1,3,2,\ldots,2)\). The minima are 2 and 1 since the last label in each block has only the next block available. Every fiber is a simplex for both min-Rips and Dowker at all positive radii. Equations (12) and (15) give the base diagrams plus \(m\) transient zero bars for both filtrations.

### 7.2. A simultaneous collision

**Theorem 11.** All the unmarked one-parameter diagrams above, even taken together with the rooted return diagrams matched root by root, fail to determine \(\delta^+\).

*Proof.* Transposition exchanges Dowker sides, leaves all three symmetrizations unchanged and sends an ordered \(k\)-cell to its reversal multiplied by \((-1)^{k(k+1)/2}\). This is a filtered chain isomorphism since deletion \(i\) becomes deletion \(k-i\). The same signs apply to the interior words at each root. Use the [Pillar 13, §7.1](../astra_datg13_directed_persistance_magnitude_homology_and_spectral_sequences_allq/report.md) construction. For \(d\ge2\) adjoin \(z\) to \(T\) with sole incoming arc \(0\to z\) and \(O(z)=O_T(0)\). A simple cycle through \(z\) shortens to an old one by omitting it. The graph is strong, of order \(qd+2\), and has minimum outdegree \(d\) and minimum indegree 1. Compare it to its opposite. The uniform slacks in integer units \(n-1-q\delta^+\) are \(1\) and \(1+q(d-1)\). \(\square\)

All these pairs satisfy the numerical CH bound. They preclude reading the actual slack, even the distinction between tight and slack in Theorem 10, from those diagrams alone.

## 8. Stability, with the direction and the diagonal retained

A correspondence \(Z\subset X\times Y\) projects onto both finite quasimetrics. Its directed distortion is
\[
 \epsilon=\sup_{(x,y),(x',y')\in Z}|D_X(x,x')-D_Y(y,y')|.
\]
Matching infinities cost zero and mismatched infinities cost infinity. The same datum is a tripod, a common set with two surjections, by taking \(Z\) itself. We use \(d_{\rm corr}=\frac12\inf_Z\epsilon\). This convention fixes the factor of two. A \(\delta\)-interleaving means natural maps each way with shift \(\delta\), whose composites are the structure maps of shift \(2\delta\).

**Theorem 12.** For finite distortion the two Dowker filtrations, \(V^{\min}, V^{\max}\), and the normalized repeated-letter flag filtration are \(\epsilon\)-interleaved on homology. Sum-Rips has shift \(2\epsilon\). The same bounds hold for bottleneck distance, hence respectively \(2d_{\rm corr}\) and \(4d_{\rm corr}\) after optimization. For a **bijection** of distortion \(\epsilon\) injective flags also have shift \(\epsilon\), and returns at corresponding roots in degree \(k\) have shift \((k+3)\epsilon\).

*Proof.* Choose forward and backward selections. Carry any source and its witness together through the correspondence. Every required inequality changes by at most the distortion, and symmetrizing takes the maximum error for min or max and at most its double for the sum. Different selections give contiguous unordered maps by taking the union of their images, with one common chosen witness for a Dowker face. The two-step correspondence has distortion at most \(2\epsilon\) and contains the diagonal. This compares each composite with inclusion. For normalized words use the usual prism, summing
\((f x_0,\ldots,f x_i,g x_i,\ldots,g x_k)\) with sign \((-1)^i\). Mixed ordered pairs satisfy the same distortion bound, including the two images of the same vertex. Deletion cancels the inner terms and leaves the difference of the two chain maps, with adjacent repeats zero. With a bijection and its inverse the composites are literal identities on labels, so distinctness is preserved. The rooted bound counts at most \(k+3\) jumps in the chains through degree \(k+1\) needed for cycles and boundaries. The diagram conclusion uses [Bauer and Lesnick, algebraic stability](https://arxiv.org/abs/1311.3681) for pointwise finite-dimensional modules. \(\square\)

For injective flags a general correspondence bound is **false**. Compare \(C_m\) with the graph duplicating one vertex into two independent copies. The projection has distortion \(m\) by (11), yet their terminal top degrees differ by one, with nonzero infinite bars by Proposition 4's permutation argument. The bottleneck distance in the old top degree is infinite. Even the prefix operation in §3 would be invalid on some injective words. Conversely, for integer graph distances a correspondence of distortion \(<1\) is a bijective isometry since all distinct points are at least one apart.

**Proposition 13 (measured score stability).** Put
\[
 S_X(r,x)=q\,w_X(B_r^+(x))-(q-1)w_X(x),\qquad F_X(r)=\min_x S_X(r,x).
\]
For a coupling of the laws with mass at most \(\eta\) outside \(Z\), put \(\alpha=\max_Z |w_X(x)-w_Y(y)|\). Then
\[
 F_X(r)\le F_Y(r+\epsilon)+q\eta+(q-1)\alpha                     \tag{16}
\]
and symmetrically. With a bijection and total variation \(\eta\) after relabelling, the error improves to \(q\eta\). Thus, for example, if \(Y\) has (1) and the mapped balls acquire no mass between 1 and \(1+\epsilon\) in \(Y\), then \(F_X(1)\le1+q\eta\) in the bijective case. A score margin at least \(q\eta\) suffices for exact transfer.

*Proof.* The coupling sends the mass in the first ball into the expanded ball except for at most \(\eta\). Apply the diagonal correction and choose a partner of a minimizing \(y\). For a bijection, compare the single test function with values \(1\) on the center, \(q\) on the other ball points, and 0 elsewhere. It is bounded in \([0,q]\), so the variation cost is at most \(q\eta\). \(\square\)

The shift of radius is essential. Multiplying the metric of \(C_m\) by \(1+\lambda\), \(\lambda>0\), costs distortion \(q\lambda\) and preserves (2), but under the uniform law changes the radius-one minimum from 1 to \(1/m\). A bound on an unmarked diagram alone cannot replace a correspondence, by Theorem 11.

## 9. Certificates for the weighted score

### 9.1. A persistent image of directed cycles

Use \(X=D^-,D^+\) or the injective \(F\). Regard directed edge chains at scale one as oriented edges in \(X\). For each simple directed cycle \(C\) mark its class \(z_C\in H_1(X_1;\mathbb R)\). If \(P\) is an arc walk of length \(2\le l\le q\) with an arc \(e\) from its start to its end, put \(z_P=[P-e]\). These walks are injective by (2). Let \(U\) be the span in \(H_1(X_h;\mathbb R)\) of the images of \(z_P\) with \(2h<l\le q\). It is zero when that range is empty.

**Theorem 14 (cycle criterion and rigidity).** Either of the following conditions proves (1) for every law.

1. The convex hull of the images of \(z_C\) in \(H_1(X_{s_*};\mathbb R)\) avoids zero.
2. The same holds in \(H_1(X_h;\mathbb R)/U\).

The first condition implies the second. Empty hulls are allowed. For \(n>1\), positive-weight equality under the second condition occurs exactly on \(I(qd+1,d)\) with its uniform law. All these intervals satisfy the second condition.

*Proof.* A shortcut difference of length \(l\le2a\) bounds at radius \(a\ge1\). Split the walk into two halves of length at most \(a\). Fan each half from its first vertex, then fill the triple of the start, split and end using the shortcut. Every triangle has forward distances at most \(a\), and is witnessed by its last or first letter for the two nerves. Thus all the short differences vanish at \(h\), and \(U\) maps to zero at \(s_*\). This proves the implication.

If a sink exists take its row. Otherwise strict separation of the finite hull gives a linear functional positive on each cycle image and zero on the shortcut differences. Represent it by a cocycle at \(h\), by extending a functional on cycles vanishing on boundaries to chains. Write \(\lambda_e\) for its values on arcs. Add a potential to make these strictly positive. Indeed choose \(\gamma>0\) smaller than every directed cycle mean of \(\lambda\). Shortest distances \(p(v)\) from an auxiliary source with zero edges to all vertices for lengths \(\lambda_e-\gamma\) exist because no cycle is negative. Then \(\lambda_{xy}+p(x)-p(y)\ge\gamma\). All shortcut identities persist.

Fix a maximizing successor \(f(x)\) for these positive arc values. The first \(q\) rows along any orbit from \(x\) have disjoint out-sets. A common head of two of them would supply a walk from the earlier tail through the later one to the head, of length at most \(q\), with a shortcut. Its value equals that of the shortcut by the preceding identities, yet is strictly greater than its maximizing first arc. Also all the sets miss \(x\) by (2). Starting at a maximum-weight vertex gives
\[
 \sum_{i=0}^{q-1}(Mw)_{f^i(x)}\le q w_x+q(1-w_x)=q .
\]
This is the greedy step of [Pillar 1, §7](../astra_datg1_glmy_path_homology_and_directed_hodge_allq/report.md), with a certificate on the indicated persistence image.

Suppose \(w>0\) and all rows score at least one. A sink is impossible for \(n>1\). Equality throughout forces every one of the \(q\) tails from any maximum to be a maximum, and its window of out-sets to partition \(V\setminus\{x\}\). There is an \(f\)-cycle \(J\) of maxima. Sum these partitions over \(x\in J\) to obtain
\[
              q\sum_{x\in J}\mathbf1_{O(x)}=|J|\mathbf1-\mathbf1_J.
\]
A proper \(J\) would force \(q\) to divide consecutive integers. Thus \(f\) is an \(n\)-cycle, \(w\) is uniform and each degree equals \(d=(n-1)/q\). Label \(f\) by addition of \(d\) modulo \(n\), possible since \(\gcd(n,d)=1\). Subtract consecutive partitions to get
\[
 \mathbf1_{O(f^q x)}-\mathbf1_{O(x)}=e_x-e_{f x}.
\]
The rows \([x+1,x+d]\) obey this identity since \(qd\equiv-1\bmod n\). The differences from those rows are constant along the transitive \(f^q\), and their diagonal zeros force that constant vector to vanish. This is a deterministic version of the rigidity in [Pillar 6, §5](../astra_datg6_first_return_cohomology_and_positive_cocycles_allq/report.md).

Conversely on \(T\), at \(h\) each nerve face fits in a window of span \(hd<n/2\). Signed short displacement is a cocycle there by lifting the window. It restricts to \(F_h\) and is positive on all arcs. Every shortcut identity through length \(q\) holds, since the walk lifts to positive total increment at most \(qd<n\). This functional annihilates \(U\) and proves the claim. \(\square\)

The quotient matters. When \(2s_*d>n\), \(F_{s_*}\) has already lost \(H_1\) by Proposition 4. Pure nonvanishing of a single bar also says nothing about positive dependencies among the marked cycles. In a fiber with an external successor, an internal directed cycle bounds at scale one by coning its edges to that successor. This obstruction occurs even in tight towers.

### 9.2. A circular enlargement before the first cover

Use the **strict** row nerve \(K_r\) on \(0<D_{xy}\le r\). Throughout §9.2 assume there is no sink, since a sink gives (1) immediately. All row labels then occur from 1 on. Let \(c_q\) be the least radius at which \(q\) faces cover all row labels, infinity if absent. This can be read as a persistence birth. In the join of \(q\) copies color each vertex by its row, take the \((n-1)\)-skeleton and quotient its chains by the subcomplex of faces missing a color. Relative \(H_{n-1}\) is freely generated by the faces with one of each color, since lower chains vanish and there are no higher ones. Its first birth is \(c_q\). Always \(c_q>1\) under (2). Otherwise at most \(q\) witnessing targets meet every out-set, inducing a sinkless graph on those targets.

**Theorem 15.** Suppose there are \(1\le a<c_q\) and a complex \(L\) on the row labels with
\[
                       K_1\subseteq L\subseteq K_a
\]
whose facets can be cyclically ordered so the positions containing each row are consecutive. Then
\[
              \sum_i(1-qw(O(i)))_+\ge1,\qquad W_q(D,w)\le1.      \tag{17}
\]
Positive equality in (1) forces \(L=K_1\), a uniform law and a tight interval. Conversely every tight interval attains this with \(a=1\). For example \(C_{2q+1}\) allows the strict enlargement \(L=K_2\), since even \(q\) pairs cannot cover \(2q+1\) labels.

*Proof.* Send every column \(I(j)\) into a containing facet of \(L\). Give those positions successive half-open pieces of the unit circle of lengths their total assigned masses. Row \(i\) then occupies an arc of length \(b_i\ge w(O(i))\). Translate \(q\) equally spaced points uniformly modulo \(1/q\). The probability of missing the arc is \((1-qb_i)_+\) by projection modulo \(1/q\). Every translate away from endpoints misses at least one row because \(a<c_q\). Taking expectations proves the first inequality. If all scores exceeded one each summand on the left would be at most \(w_i\), strictly smaller for positive coordinates. This is impossible.

Here are the equality details, adapting [Pillar 5, §4](../astra_datg5_dowker_nerve_equivariant_topology_allq/report.md) to the enlargement. With positive equality every final deficit is \(w_i>0\), \(b_i=w(O(i))\), and \(Mw=\mathbf1\). Thus each pushed column is already its facet. Almost every translate misses just one row, each row with positive probability. Refine each position into its assigned labels. For each possible unique missed row \(i\), let column \(i\) of \(B\) count sampled labels of one such generic translate. All row arcs have length \(<1/q\), giving \(AB=J-I_n\), \(J\) the all-ones matrix. Hence \(A\) is invertible. Writing \(u=A^{-1}\mathbf1,\ c=A^\top\mathbf1\) gives \(BA=uc^\top-I_n\). Its diagonal vanishes since every product \(A_{ij}B_{ji}\) vanishes. Thus \(u_i c_i=1\). Both \(c_j/c_i\) and its reciprocal are positive integers, forcing constant column and row sum \(d\). The \(n\) columns are distinct facets, so each label occurs in \(d\) of them. Any **additional** facet would be a possible position alongside these.

To exclude such a facet, give its position a small positive mass \(\epsilon\) by scaling the original uniform column law by \(1-\epsilon\). The expectation bound for these positions forces its cardinality at most \(d\), since all deficits stay positive for small \(\epsilon\) and \(n=qd+1\) by summing \(Mw=\mathbf1\). It lies between two consecutive used facets. Rows in their intersection must span that gap if their run on used positions crosses it, and a row in neither cannot occur there. In fact the \(n\) distinct used columns on forgetting unused positions give consecutive runs of length \(d\) in each row, all starts distinct by invertibility. Thus the two neighbors are consecutive windows with \(d-1\) common rows, whose runs cross the gap since \(d<n\) and the runs have fixed length. An extra facet must contain these common rows, be contained in the union of the two neighbors and differ from both without being contained in either. This would require \(d+1\) rows. Hence \(L=K_1\). Moreover \(I_n+qA\) is invertible by its determinant modulo \(q\), so \(w\) is uniform.

It remains to locate the tails. Write \(O(i)=[p(i),p(i)+d-1]\) in the used column order, \(p\) a permutation. For \(d=1\), girth forces one cycle. For \(d>1\), put \(S_j=B_j^+(v)\). For \(j<q\) the thickening \(p(S_j)+[0,d-1]\) misses \(v\) by girth and together with \(v\) equals \(S_{j+1}\). A gap of length \(b\) adds \(\min(b,d-1)\) new labels, and at least one gap is longer than \(d-1\). Thus \(|S_{j+1}|\ge |S_j|+d\). All steps are equalities since \(n=qd+1\). At \(j=1\) just one gap is possible, so for every \(s\), \(\{s\}\cup p([s,s+d-1])\) is consecutive of size \(d+1\). When \(n\ge3d+1\), intersecting \([s-d,s+d]\) over \(x-d+1\le s\le x\) on a common lift gives \(p(x)\in[x-d,x+1]\). Looplessness leaves \(x-d,x+1\). At the endpoint \(n=2d+1\), labels \(s-1,s+d\) hit all the length-\(d\) windows except the one starting at \(s\). Its tail must be one of these labels, or the pair would induce a sinkless graph. This gives the same two choices. A choice \(x+1\) at \(x\) followed by \(x+1-d\) at \(x+1\) creates a digon. Hence the choice is constant up to reversing the circle. This proves rigidity and the converse follows from (3). \(\square\)

**Theorem 15A (induced homology maps and face sizes).** Fix any field. For a nonempty set of rows \(S\) write \(J_r(S)=K_r[S]^{*q}\) for the join of \(q\) separate copies, and \(l(S)=\max_j|I(j)\cap S|\). Choose any grades
\[
                     1=t_1\le\cdots\le t_n<c_q .
\]
For at least one \(S\) of size \(s\ge2\), the reduced homology map
\[
 \widetilde H_{s-2}(J_{t_{s-1}}(S))\longrightarrow
 \widetilde H_{s-2}(J_{t_s}(S))
\]
has positive rank. Consequently, if these maps vanish whenever \(s\le ql(S)\), then (1) holds for every law. The rank is the coefficient of \(z^{s-1}\) in
\[
 \left(\sum_{i\ge0}z^{i+1}
    \operatorname{rank}\big[\widetilde H_i(K_{t_{s-1}}[S])
            \longrightarrow\widetilde H_i(K_{t_s}[S])\big]\right)^q.
\]
Thus this is a barcode criterion on the restricted persistence modules. The restrictions still use external targets.

*Proof.* The formula follows by the augmented join tensor product, since the strict nerves have all row vertices. Suppose all the maps were zero. Build an augmentation-preserving chain map from the simplex on the row labels to the join at the last grade. Send a vertex to one copy of itself. Recursively the boundary of an oriented simplex on \(S\) already maps to a reduced cycle carried by \(J_{t_{s-1}}(S)\). Its image at \(t_s\) bounds by assumption, so choose that filling for the simplex. Projection to colors, killing degeneracies, gives the identity on chains by induction. Indeed on each simplex the projected filling is supported on its own labels and has the right boundary, which uniquely determines the coefficient of its single top generator in positive dimension. For the full simplex this requires a face of all colors below \(c_q\), a contradiction. Under the vanishing hypothesis the resulting set has \(s>q l(S)\), so
\[
 \sum_{i\in S}(Mw)_i\le w(S)+q l(S)\le s.
\]
This proves the claim. At constant grades one recovers the static filling argument of [Pillar 5, §3.2](../astra_datg5_dowker_nerve_equivariant_topology_allq/report.md). \(\square\)

### 9.3. An orientation-free test on restricted bars

Restrict the **ambient** flag filtration to the two labels \(i,j\), without recomputing distances. Its reduced zero bar dies at \(a_{ij}=\min(D_{ij},D_{ji})\), and an infinite first bar starts at \(b_{ij}=\max(D_{ij},D_{ji})\) if finite. Indeed the second edge closes a two-edge cycle and there are no triangles. For a fixed law set
\[
 P_r=\sum_{i<j}w_iw_j\big([a_{ij}\le r]+[b_{ij}\le r]\big).
\]
**Proposition 16.** If \(P_a+P_{q-a}\ge qP_1\) for some \(1\le a<q\), then (1) holds. More precisely
\[
 1-W_q(D,w)\ \ge\
 \left(1-\sum w_i^2-P_a-P_{q-a}\right)
       +\left(P_a+P_{q-a}-qP_1\right).                            \tag{18}
\]
The first parenthesis is always nonnegative.

*Proof.* \(P_r=\sum_i w_i w(B_r^+(i)\setminus\{i\})\). A pair with \(D_{ij}\le a\) cannot have \(D_{ji}\le q-a\). Summing over ordered pairs gives the first sign. The \(w\)-average score is \(\sum w_i^2+qP_1\), proving (18). \(\square\)

With positive weights, equality under the hypothesis is equivalent to both parentheses vanishing and all scores being one. This does not force a single interval. In any regular substitution \(T(q,d)[T(q,e)]\) the number of other vertices reachable through radius \(r\le q\) is \(r(d(qe+1)+e)\) by (11). Thus uniform weights are sharp for every split, including the tower in §10.

## 10. A mass integral of first-return ranks

For each \(x\) choose any fixed subfamily of the rooted \(m\)-cycle facets, possibly all or none. For a probability \(p\) and threshold \(v>0\), retain the entire facets whose interior letters all have \(p_y\ge v\), together with their faces. Denote this decreasing filtration by \(J_x(v)\). It is pure when nonempty. Let \(c_x(v)\) be ordinary \(\beta_0\) and \(b_x(v)\) the rank in degree \(q-1\) to the full \(\mathcal R_x(m)\), or to any fixed later level. The first choice is injective in that degree because there are no higher chains at \(m\).

Let \(\Phi_q(b)\) be the least sum of \(q\) nonnegative integers with product at least \(b\). Equivalently take the first \(s=qa+r,\ 0\le r<q\) with \(a^{q-r}(a+1)^r\ge b\). Balancing two entries differing by at least two cannot decrease the product. In particular \(\Phi_q(0)=0\). Define
\[
           C_x(p)=\int_0^1\{q c_x(v)+\Phi_q(b_x(v))\}\,dv.         \tag{19}
\]
Only a finite step sum is involved.

**Theorem 17.** Always \(C_x(p)\le1-p_x\). Any one root with \(C_x(w)\ge q w(O(x))\) proves (1) at the prescribed law. A single probability \(p\) with \(C_x(p)\ge q p(I(x))\) at every root proves (1) for **all** laws.

*Proof.* Each component \(J\) has all \(q\) ranks. Let \(l_{Ji}\) count its letters of rank \(i\). Embed in the join of the discrete rank sets. There are no higher chains in that join. Its top cycles are arrays with all coordinate sums zero, the tensor product of the augmentation kernels, of dimension \(\prod_i(l_{Ji}-1)\). Thus
\[
 b_x(v)\le\sum_J\prod_i(l_{Ji}-1)
              \le\prod_i\sum_J(l_{Ji}-1).
\]
This also holds for zero components. The integrand is at most the number of used letters and hence at most \(\#\{y\ne x:p_y\ge v\}\). Integration proves the bound. The first application follows by adding the root weight. The second gives \(p^\top M\le\mathbf1^\top\), so average the rows against \(p\). \(\square\)

At uniform weights, a nonempty first level and top rank \(>(d-2)(d-1)^{q-1}\) for \(d\ge2\) require at least \(qd\) interior vertices by the same balancing calculation. This recovers the first-return test of [Pillar 1, §9.3](../astra_datg1_glmy_path_homology_and_directed_hodge_allq/report.md). Requiring the rank to persist to a later length is a stronger hypothesis. Theorem 6 explains its cost on the intervals.

**Sharp examples.** In \(T\) retain the facets whose \(q-1\) internal arcs have step \(d\). The deficit calculation gives the \(d\) disjoint simplices with vertices \(id-s,\ 1\le i\le q\), indexed by \(0\le s<d\) at root 0. They partition the other \(qd\) vertices. Uniform \(p\) yields \(C_x=qd/n\) at every root and certifies every law. Uniform positive equality is unique because the average score is one and \(M\) is invertible modulo \(q\).

In \(C_m[C_m]\) use all first facets. An excursion using both an internal and an external step cannot return in \(m\) steps. There is a single internal simplex and a disjoint join of \(q\) discrete \(m\)-sets for external returns. Thus below the uniform threshold \(1/m^2\), including the threshold, \(c=2,\ b=(m-1)^q\) at the first length. Equation (19) gives
\[
              C_x=\frac{2q+q(m-1)}{m^2}=1-\frac1{m^2}.
\]
The dual test is exact. This tower is not a single interval. Its out-set contains an entire cyclic block, whereas a tight interval out-set is transitive. For a general dual certificate and positive equality law \(w\), all column inequalities must be tight since \(w>0\). Thus \(M^\top p=\mathbf1\), and all rows with \(p_i>0\) have score one. If \(p>0\) as well, every other vertex must occur in a selected facet at each root by equality in the integral, so every pair has total distance \(m\). These necessary conditions alone give no classification of all equality graphs.

More generally weighted CH composes by applying (1) on the base to the block masses and then within the chosen block. On a tower with a tight interval base and tight interval children, positive equality requires uniform block masses by Theorem 14 on the base, since the minimum in each block is bounded by the corresponding base score. All base scores then equal one, forcing positive equality and uniform conditional laws in every child. Iteration gives precisely the recursively uniform law on these prescribed towers. A singleton is allowed as a child. This argument classifies laws on the given towers and makes no assertion that every equality graph arises that way.

## 11. A bifiltration retaining topology and scores

Order the coordinates by increasing radius and **decreasing** threshold \(\tau\in[0,1]\), or use \(1-\tau\) for the increasing second coordinate. Set
\[
 f_r(x)=w_x/q+w(B_r^+(x)\setminus\{x\}),\qquad
 A_{r,\tau}=\{x:f_r(x)\ge\tau\},\qquad
 Y_{r,\tau}=D^-_r[A_{r,\tau}].                                    \tag{20}
\]
The brackets mean induced restriction of sources. **All ambient targets** remain available. Both coordinates act by inclusions since each \(f_r\) is nondecreasing in \(r\) and lies in \([0,1]\). Take the filtered pair \((Y,Y^{(0)})\), keeping \(H_k(Y)\) and the discrete module \(E=H_0(Y^{(0)})\) as separate graded summands. The vertex module is intentional. Once active vertices become connected, ordinary \(H_0(Y)\) alone need not count them.

**Theorem 18 (rank test).** For comparable \(u=(r,\tau)\le v=(s,\sigma)\),
\[
 \rho_E(u,v)=|A_{r,\tau}|,\qquad
 W_q(D,w)=q\max\{\tau:\rho_E((1,\tau),(R,0))=n\},\quad R\ge1.     \tag{21}
\]
Equivalently weighted CH holds precisely when \(\rho_E((1,\tau),(R,0))<n\) for every \(\tau>1/q\). For any \(a+b\le q\) the filtration satisfies
\[
 f_a(x)+f_b^{\,D^{op}}(x)\le1-(1-2/q)w_x.                        \tag{22}
\]
In particular the support counts encode the full empirical distribution of scores and, with labels, both sides of the pair test (18) via \(\sum_x w_x(f_r(x)-w_x/q)\).

*Proof.* Distinct active basis vertices stay distinct as zero-skeleton generators. The smallest \(f_1\) therefore gives the last activation, exactly (21). By (2) the two strict balls in (22) are disjoint off \(x\), proving the bound. The use of \(\tau>1/q\) is necessary at equality. \(\square\)

**Measured interleaving of the pair.** For two laws on bijectively matched spaces, with distance distortion \(\epsilon\) and total variation \(\eta\), both summands of (20) admit interleavings by
\[
                   (r,\tau)\longmapsto
                   (r+\epsilon,\max(0,\tau-\eta)).
\]
Indeed the pointwise version of Proposition 13 divided by \(q\) sends active sources to active sources, and the same bijection takes witnesses along at radius cost \(\epsilon\). Its inverse gives the other direction and the two composites are exactly the structure maps. This holds on real radii with the ball convention of §8. Along any comparable grades \(u\le v\) one obtains the rank bound \(\rho_X(u,T^2v)\le\rho_Y(Tu,Tv)\), where \(T\) denotes the displayed shift. Factor the first structure map through the second by naturality. Thus the marked score distribution and the induced topology have a common perturbation bound.

For arbitrary weights the following finite formulas also compute the topological ranks and multigraded Betti numbers, including on \(T\). Use a grid of all change radii and the decreasing list of distinct thresholds \(0,1,f_r(x)\), extending constantly beyond the last grid point in each coordinate. Insert \(1/q\) if desired. On \(T\) membership of a nonempty face \(S\) is the two explicit tests
\[
 \max\operatorname{gap}(S)\ge n-\min(rd,n-1),\qquad
 \tau\le\min_{x\in S}\left(w_x/q+\sum_{j=1}^{\min(rd,n-1)}w_{x+j}\right).
\]
For any graph use (20). With the resulting cell lists at any two comparable nodes, use (6) with ordinary signed arrays and \(\nu\) in place of (5), projecting onto target cells absent at the source. The proof of (6) used only this inclusion. The diagonal values are the Hilbert function.

Here is a matrix formula for the Betti numbers even when ranks of individual arrows do not determine the relative positions of their images. For one homological degree of either summand write \(M,L,D,U\) for the spaces at the current, left, lower and lower-left indices of a grid square, taking missing indices zero. Write \(a=\operatorname{rank}[L\oplus D\to M]\), \(b=\operatorname{rank}[U\to L\oplus D]\), using addition and the signed pair of maps, respectively. Then
\[
 \beta_0=\dim M-a,\quad \beta_1=\dim L+\dim D-a-b,\quad
 \beta_2=\dim U-b.                                                 \tag{23}
\]
Compute the ranks by concatenating source cycle bases modulo the target boundaries, or stacking the two maps of the **same** source cycles for \(b\). In either case append target boundary bases and subtract their ranks. Cycle bases follow from ordinary elimination of the deletion arrays. Indeed the grid module over \(\mathbb F[X,Y]\) has shifts given by its two arrows. The free complex with maps \((-Y,X)\) and \((X,Y)\) resolves the residue field, since a relation on \(X,Y\) is a multiple of \((-Y,X)\). Tensoring and taking a graded piece gives exactly this square, proving (23) by dimensions. This specifies the grid convention, including any zero entries caused by inserting redundant grades.

### 11.1. Closed ranks and resolutions on two families

A useful elementary module has parameters \([b,e)\) and a nondecreasing threshold profile \(u_r\). It is one-dimensional precisely on
\[
                  b\le r<e,\qquad \tau\le u_r,                    \tag{24}
\]
with identity maps inside the support and zero elsewhere. Its rank from \((r,\tau)\) to \((s,\sigma)\) is \([b\le r][s<e][\tau\le u_r]\). In the increasing grid let \(j_r\) index \(u_r\). Record corners \((r_i,j_i)\) starting at \(b\) and at each strict drop of \(j_r\) before death. Its multigraded resolution has

* one generator at each corner,
* one first relation at \((r_{i+1},j_i)\) for every adjacent pair, plus one at \((e,j_{\rm last})\) if death is finite,
* no higher relations.

Indeed before death all available generators at any grade form a consecutive run, with adjacent differences a basis of their relations. From death on, if any are available the last is available, and killing it completes an independent basis. This proves exactness grade by grade and minimality since all the displayed steps have positive degree. A ray of nondecreasing radius and nonincreasing threshold simply intersects (24) in an interval, possibly empty. Thus the same lists also give fibered barcodes, using the right-continuous grid convention.

**Theorem 19 (uniform tight intervals).** Every bar of Theorem 2 for the closed nerve gives one copy of (24) with that radius interval and
\[
                    u_r=\frac{1/q+\min(rd,n-1)}{n}.
\]
The vertex summand is \(n\) copies with \([0,\infty)\) and this profile. Ranks, Hilbert functions and all multigraded Betti numbers are sums of the preceding formulas.

*Proof.* All vertices activate simultaneously at the displayed value by (3). Above it the complex is empty. Below it we have the entire radius complex and its usual inclusion maps, so any interval basis on the radius line pulls back as stated. \(\square\)

**Theorem 20 (unequal transitive blocks).** Take \(C_m[L_{h_i}]\) with \(h_i\ge2\) not all equal. Give each block mass \(1/m\), with the same positive first weight \(a\) in every block, a minimum within each block. Other weights may differ. These graphs are strong, \(q\)-free and non-circulant, since successive rows in one block have different degrees. For \(x\) inside block \(i\), the exact profiles are
\[
 f_0(x)=w_x/q,\qquad f_r(x)=
 \begin{cases}
 w_x/q+\sum_{y>x\ {\rm in}\ i}w_y+r/m &1\le r\le q,\\
 1-(1-1/q)w_x&r\ge m .
 \end{cases}
\]
Write \(u_0=\max_x w_x/q\), \(u_r=\min(r+1,m)/m-(1-1/q)a\) for \(r\ge1\). The complete list of (24) is as follows.

| Summand | Radius intervals | Profile |
|---|---|---|
| Vertex | \([0,\infty)\) once per \(x\) | \(f_r(x)\) |
| Ordinary \(H_0\) | \([0,\infty)\) once | \(u_r\) |
| Remaining \(H_0\) | \([0,1)\) once per vertex except one heaviest | \(w_x/q\) |
| Each \(H_k,\ k>0\) | Theorem 2 for \(C_m\) in degree \(k\) | \(u_r\) |

*Proof.* Equation (11) gives the profiles, including the cap at \(m\). For \(r\ge1\) the first label maximizes the profile in each block. Before the cap this follows by comparing successive suffix sums, after it by minimality of \(a\). Thus either all blocks have active labels or none do. In the full minus nerve every base face expands to all choices of letters in its blocks. If its witness lies in a represented block use the last label of that block as target. Conversely projection preserves a witness. Restricting the sources retains this expansion on the active sets. Projection and the section by first labels are natural and their composite is contiguous to the identity. Hence in positive radii we get exactly the base module when active. At zero split off one heaviest label and take differences from it for every other active label. These die at radius one because the active base is connected, and the common component persists. This proves all entries and their maps. \(\square\)

For these examples \(W_q=\min_i(w_{i,\mathrm{last}}+q/m)<1\) since within-block forward steps decrease \(f_1\) strictly. In contrast, the two graphs of Theorem 10 have different last activation thresholds despite identical ordinary Dowker diagrams. This distinguishes the information supplied by the vertex summand from the topology of the active subcomplex.

## 12. Exact finite record and research boundary

### 12.1. What was computed

The [standalone Python verifier](verify_astra_datg16.py) uses the standard library, integers, rational weights and finite fields of orders \(2,3,5\). Its ordinary persistence reduction sorts cells by grade and dimension and eliminates highest rows. An independent polynomial calculation performs Euclidean column operations on (5). The orbit method and the direct reduction need not make the same pivot choices. The verifier compares all structure ranks, including equal grades, for the tested orbit lists. The return check uses a second elimination with first-row pivots. The bifiltration check constructs cycle representatives and reduces their images modulo target boundaries, including joint and stacked images for (23).

As one **finite calculation**, here is the positive-degree output for \(I(7,1)\) over the three tested fields. A coefficient denotes multiplicity.

| Construction | Positive bars |
|---|---|
| Either Dowker | \(H_1[1,4),\ H_3[4,5),\ H_5[5,6)\) |
| Min | \(H_1[1,3)\) |
| Max over \(\mathbb F_2\) | \(H_1[4,5),\ H_1[5,6)\) |
| Max over \(\mathbb F_3,\mathbb F_5\) | \(H_1[4,6)\) |
| Injective flag | \(H_1[1,4),\ 6H_2[4,5),\ 8H_3[5,6),\ 7H_4[5,6),\ 1854H_6[6,\infty)\) |
| Sum | none |

The following counts are checks on finite fixtures. A rank comparison and a full barcode comparison are different units.

| Check | Observed count and scope |
|---|---|
| Tight interval persistence | 279 full barcodes for \(2\le q\le10,\ qd\le10\), with injective words restricted to \(n\le7\). There were 16,557 orbit rank comparisons, 2,485 shuffle counts and 15 normalized word checks through homology degree 3. |
| Substitution | 7,065 image-polynomial comparisons across the rectangle and link splittings, including early flags, and 39 all-scale shuffle comparisons. Fixtures include disconnected bases, acyclic fibers and active return caps. |
| Rooted return | 48 finite restrictions and 2,391 ranks, with 207 mass thresholds, 129 capacity integrals and nine tower dual checks. The interval tests use \(2\le q\le5,\ qd\le12,\ d\le q+1\), through \(m+2\) for \(d\le2\) and \(m+1\) otherwise. Right-censored intervals alone make no assertion of infinite life. |
| Phase and CH tests | 40 early comparisons, 846 two-label barcodes, 1,864 mass separations, 767 shortcut fans, 144 laws, 380 successful pair certificates and 8,784 cover exclusions. The colorful test used 12,033 restrictions, 15 literal join reductions and 54 successful certificate instances. |
| Two parameters | 27 field/example grids, 1,512 nodes, 40,428 comparable pairs and 810 nonzero multigraded Betti entries, with vanishing elsewhere checked. A further 7,944 ranks use nonuniform weights on intervals. |
| Blindness | 63 opposite barcode pairs, 18 unequal-block pairs, 126 band reductions and 859 residual gap factorizations. Ten larger tight/slack instances check the possible gap sums and actual degrees. Six diagrams directly reduce the two substitutions on the smaller base \(I(5,2)\), which satisfies the gap test, through the last preterminal level and verify the closing simplex by a common target. |
| Stability | 72 correspondence checks, 72 bijective dilations, 24 rooted dilation checks, 64 score perturbations and 120 measured shifts. The injective correspondence tests require **failure** of a finite matching when the terminal dimensions differ. |

For the larger graphs in Theorem 10 the independent tests use gap arithmetic and small band complexes. Enumerating a simplex on hundreds of vertices is unnecessary. The direct smaller calculation uses the exact remainder criterion of Lemma 9, which can hold below the sufficient bound \(d\ge2q\). No numerical search or field sampling is used to infer an arbitrary-field theorem.

From the repository root run

~~~bash
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 /usr/bin/time -v /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg16_directed_persistent_homology_bifiltrations_allq/verify_astra_datg16.py
~~~

The recorded run exited **0**, with **0 warnings**, **26.28 seconds** wall time and **31,448 KiB** maximum resident set size. The chapter directory contained no `__pycache__`. This is a paper and exact finite test suite, with no claim of Lean formalization.

### 12.2. What remains open

1. The hypotheses of Theorems 14, 15, 15A and 17 are sufficient. We have no proof that every \(q\)-free graph meets one of them, or that every remaining graph has a law-independent dual certificate. Equation (21) detects a failing law if one exists. Its proof alone cannot exclude such a law. **The unrestricted weighted and literal all-\(q\) conjectures remain unresolved.**
2. Positive equality is classified under the marked-cycle and circular enlargement hypotheses, and the laws are classified on prescribed tight interval towers. Whether all positive equality graphs admit such a tower decomposition is outside these results.
3. Theorem 3 gives endpoint multiplicities in all degrees by finite arithmetic. A comparably short run table for late injective flags or higher max-Rips would improve the cost. A field-independent table for every max-Rips map is impossible by (8). Likewise (10) gives finite determinants degree by degree, leaving room for simpler counts of return births beyond the first.
4. The collisions exclude exact recovery of the minimum from the specified unmarked data. They do not preclude a useful universal inequality on those data. Finding a condition that controls the signs of marked cycles or the missing return mass without retaining the complete score list is a concrete remaining problem.
