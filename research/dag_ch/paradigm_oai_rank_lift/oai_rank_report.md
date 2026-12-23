# A triangle-free lift of the Seymour rank argument

**OPEN — Verdict.** I do not obtain unrestricted CH(3). The first obstruction occurs *after* a successful reduction and a valid rank argument. The triangle-free seed can be preserved, even with different step lengths on the two axes. But if a CH counterexample exists, one can transform it into another with strict growth on **every** proper nonempty subset on which the seeded update has exactly one state and no conflicts to prune. There is also a version with nonempty conflict matrices on which the rank bounds are tight at every optimum. These are conditional constructions. Neither supplies a counterexample to CH.

**PROVED — What survives.** The two stacked matrices in (5) give a strictly smaller global pruning budget on some triangle-free inputs, with the same retention guarantee as the vendored theorem. Formula (10) corrects the three-factor bound by the dimension actually lost in passing to the middle layer. Formula (15) turns the unforced two-family problem into an exact optimization over arcs and ordered gaps. A projected matrix detects a violation inside a substituted block regardless of compensation outside it, but injectivity of that matrix fails even on saturated examples. No claim of literature priority is made.

**PROVED — Conventions.** Let \(A\subset V^2=\Omega\) be a finite oriented relation, \(n=|V|>0\), \(\Delta\) the diagonal, \(G=\Omega\setminus(\Delta\cup A\cup A^T)\) the **ordered** gaps, and \(O,I\) the out- and in-neighborhood maps, extended by union. Products of relations are Boolean, in path order. Matrix products in the rank arguments are ordinary linear maps, applied rightmost first. Write \(m=|A|,\ g=|G|\). Triangle exclusion is \(A^2\cap A^T=\varnothing\). With \(g_v=|G(v)|\) the exact failure condition is
\[
  3d^+(v)\ge n
  \quad\Longleftrightarrow\quad
  2d^+(v)\ge 1+d^-(v)+g_v
  \quad\Longleftrightarrow\quad
  2d^+(v)>d^-(v)+g_v.
\]
The unit matters. In particular a failure gives \(m-g=3m-n(n-1)\ge n\). On an Eulerian triangle-free graph the vendored good vertex has \(d^+\le |N^{++}|\le g_v\), hence \(3d^+\le n-1\).

## 1. PROVED — One-page source blueprint

**PROVED — Reduction.** In [the vendored directory](../../../checkpoints/shen_extension/vendor/seymour/OAI/Combinatorics/SecondNeighborhood/), `Main.lean` calls `counterexample_reduction` and `no_strictSubsetGrowth_of_pruning`. Here is the chain in `Model, Basic, MinimalCounterexample, Deletion, SubsetAugmentation, SubsetDeficit, TransitiveBlowup, Reduction`. A putative Seymour failure has \(|O^2(v)\setminus O(v)|<|O(v)|\) everywhere. Minimize order, then arcs. Every proper nonempty \(S\) has nonempty \(E=O(S)\setminus S\), since a closed induced subgraph inherits failure. This also gives positive indegree. Put \(J=O(S)\cap S\) and \(f(T)=|O(T)\setminus(J\cup T)|\) for \(T\subseteq E\). Delete all arcs from \(S\) to \(E\setminus T\) when \(T\ne E\). By arc minimality a vertex becomes good. It lost a nonempty set \(Q\) of outgoing arcs' heads, so it belongs to \(S\). Its newly gained second neighbors lie in \(Q\cap O(T)\), and it loses at least \(O(Q)\setminus(J\cup T\cup Q\cup O(T))\). Indeed its surviving first neighbors lie in \(J\cup T\), and surviving paths through \(J\subseteq S\) end in \(J\cup T\). The loss bound minus the gain bound is exactly \(f(T\cup Q)-f(T)\), hence is \(<|Q|\) by old badness and new goodness. Iterating from \(\varnothing\) gives
\[
 |O^2(S)\setminus O(S)|=f(E)<|E|.
\]
Replace each vertex by a transitive tournament of size \(b=n+1\). For a nonempty set \(U\) projecting to proper \(S\), write \(X=O(U),Y=O^2(U)\) upstairs. Then \(|X\setminus U|\ge b|E|\), \(|Y\setminus X|\le b f(E)\) since a path using an internal step gives no new second target, and \(|U\setminus X|\le n\) by the order in each fibre. Thus \(|U|+|Y|<2|X|\). Full projection gives \(X\) universal by positive indegree, proving the same for proper \(U\). This is `StrictSubsetGrowth`.

**PROVED — Pruning.** `PruningDefinitions, MatrixMaps, MatrixMapsCommute` use
\[
 \mathcal L_X P=X^TP,\qquad \mathcal R_Y Q=QY .
\]
The source takes \(X=Y=A\). For \(r=(p,j)\in R,c=(i,s)\in C\), a conflict means \(pXi,\ sYj\). Its top is \(z=(i,j)\) and its opposite corner is \(h=(p,s)\). Write \(Z,H\) for their sets. Thus \(Z=\mathcal L_X R\cap\mathcal R_Y C\). A conflict needs only two crossing arcs. It is a directed four-cycle when \(X=Y=A,\ j\to p,\ i\to s\). The augmented bipartite graph has sides \(R\sqcup Z_R,\ C\sqcup Z_L\), all conflicts, and the incidence edges \(r\!-\!z_L,\ z_R\!-\!c\) given by the two images. There is no edge between top copies. A maximum matching can maximize both incidence blocks simultaneously, leaving a matching \(E_0\) of original conflicts. Indeed augmenting either block keeps all previously used original endpoints and adds just one, displacing at most one conflict. Minimize the number of conflicts among maximum matchings. This is the exchange in `MatchingAugmented, AugmentedMatching`.

**PROVED — Rank.** Take arc variables \(a_{pi},b_{sj}\) zero off their respective supports. Use the following maps, with the indicated unchanged coordinate required, and zero otherwise.
\[
\begin{array}{c|c|c}
 L:R\to Z &(p,j)\mapsto(i,j)&a_{pi}\\
 N:Z\to C &(i,j)\mapsto(i,s)&b_{sj}\\
 B:R\to H &(p,j)\mapsto(p,s)&b_{sj}\\
 F:H\to C &(p,s)\mapsto(i,s)&a_{pi}
\end{array}
\]
Here \(F\) is `matrixA`. Each product entry has just one possible corner, so \(NL=FB\). In `GenericRank, GenericRankGlobalMinors, GenericRankSelection`, the two maximum matching minors of \(L,N^T\) and maximum minors of the local \(b\)-matrices are simultaneously nonzero. Within an unchanged-coordinate block variables are independent, so a matching monomial cannot cancel there. Block determinants multiply, even when different blocks reuse variables. Take a product of the nonzero polynomials and specialize over an infinite field. Conversely a nonzero determinant term requires a matching. Denote ranks by \(\ell,r_N,t=\operatorname{rk}(NL)\) respectively for \(L,N,NL\).

**PROVED — Lifts and cover.** `KernelBasisLifts, KernelRestriction, KernelConflict, MaxSupportKernel, KernelIndependence, CompositeRankBound` give normalized lifts \(U_e\in\ker L,\ W_e\in\ker N^T\) at unused original endpoints by subtracting their expansions in matched column bases. Their coordinates on the respective conflict endpoints are identity matrices. The vectors \(BU_e\) are independent in \(\ker F\), as proved in §2. Thus
\[
 |E_0|+t\le |H|,\qquad \ell+r_N\le |Z|+t.                 \tag{1}
\]
The second inequality follows by restricting \(N\) to \({\rm im}\,L\). Hence the matching has size at most \(|H|+|Z|\). `AugmentedRankBound, CoverPruning, Pruning` pass to an equal-size vertex cover and delete its original endpoints. Every still-covered top costs a cover vertex, so deletions are at most \(|H|+\#\{\text{uncovered tops}\}\). Isolated originals survive.

**PROVED — Extremum.** `ExtremalImages, ExtremalCompatibility, ExtremalCounting, ExtremalContradiction` maximize \(M=|P|+|Q|+u\), with \(\Delta\subseteq P,Q\), disjoint first images, and \(u\) the size of their uncovered complement. The diagonal seed works by orientation. Positive indegree and the opposite diagonal make every relevant row or column proper, since it excludes the start of every two-step path ending at its index. Each is nonempty. For
\[
 R=\Omega\setminus\mathcal R_A^2 Q,\qquad C=\Omega\setminus\mathcal L_A^2P,
\]
both diagonals are present and isolated, and \(H\) lies in the old uncovered set. Section 4 gives the path argument. Summing strict growth over the fibres gives \(|R|+|C|>|P|+|Q|+2u\). Pruning costs at most \(u+u'\), so the new objective is strictly larger. No triangle exclusion is needed in this proof. This is a source reading, with no new Lean compilation or axiom audit.

## 2. PROVED — A strictly sharper rank budget

**PROVED — Exact objective.** Allow distinct relations \(X,Y\), even on two different coordinate sets. All definitions above work unchanged. Write \(\nu\) for the maximum augmented matching size and \(T'\) for the tops in \(Z\) covered after pruning. Then
\[
 \nu=\min_{\text{conflict-free }R',C'}
 \bigl(|R\setminus R'|+|C\setminus C'|+|T'|\bigr).          \tag{2}
\]
A cover gives the inequality in one direction. Conversely delete the original endpoints outside the chosen pair and cover each top incidence still required by its corresponding copy. Both copies are never needed by compatibility. A minimum cover never uses an isolated vertex. The finite bipartite matching-cover equality follows, for example, by walking from unmatched left vertices along unmatched forward and matched backward edges. No free right vertex is reached, and the unreached left plus reached right vertices cover every edge and count one endpoint of each matched edge.

**PROVED — Where the lifts live.** Work over the rational function field in independent allowed coefficients. This also makes all local \(a\)-blocks maximal. For fixed \(pXi\) restrict \(b\) to
\[
 D=(b_{sj})_{s:(i,s)\in C,\ j:(p,j)\in R}.
\]
If \(Bu=0,\ N^Tw=0\), the respective fibre restrictions \(x,y\) satisfy \(Dx=0,D^Ty=0\). Every nonzero local row occurs in \(H\) and every nonzero local column in \(Z\). At an allowed entry \(sYj\), \(x_jy_s=0\). Otherwise adding the single unit at \((s,j)\) puts the \(s\)-th unit vector in the new range by applying the new matrix to \(x\). The old range is contained in the new one by subtraction and missed that unit by \(y_s\ne0\). This contradicts maximal rank on the support. If \(u=\sum c_e U_e\) and \(Bu=0\), using \(w=W_e\) gives \(c_e=0\) at each conflict. Thus \(BU_e\) are independent. The opposite argument fixes \(sYj\), restricts \(a_{pi}\) to \(p:(p,j)\in R,\ i:(i,s)\in C\), and uses \(Lu=0,F^Tw=0\). It proves independence of \(F^TW_e\). In particular
\[
 |E_0|\le
 \min\{\dim B(\ker L),\ \dim F^T(\ker N^T)\}.               \tag{3}
\]
The first dimension equals \(\operatorname{rk}\binom{L}{B}-\ell\) by projecting the stacked image onto its first component. The analogous identity holds on the other side.

**PROVED — Rank refinement.** Define
\[
 \sigma=|Z|+t-\ell-r_N\ge0,\qquad
 K=\min\left\{r_N+\operatorname{rk}\binom{L}{B},\
                \ell+\operatorname{rk}\binom{N^T}{F^T}\right\}.
\]
Since \(B(\ker L)\subseteq{\rm im}\,B\cap\ker F\), whose dimension is \(\operatorname{rk}B-t\), and likewise on the other side, (2)–(3) give
\[
 \nu\le K\le |Z|+\min(\operatorname{rk}B,\operatorname{rk}F)-\sigma
                   \le |Z|+|H|.                            \tag{4}
\]
Consequently there is a pruning retaining the isolated originals with
\[
 \boxed{\quad \#\text{deletions}\ \le\
     |Z\setminus T'|+K-|Z|.\quad}                           \tag{5}
\]
The same proof gives (5) using the middle bound in (4) in place of \(K\). All these are global bounds. A numerical rank below a generic rank cannot by itself justify substituting the smaller value in (5).

**PROVED — Strictness.** Take the six-vertex graph `disc6` in the lab and the mixed candidates \(R=\Omega\setminus A^3,\ C=R^T,\ (X,Y)=(A^2,A)\). It is saturated and triangle-free. Here \(|Z|=|H|=12\), and the four incidence ranks are 11 by support matching. An evaluated product has rank 11, already its upper bound. Hence \(\sigma=1\) and (4) gives 22 in place of 24, attained by the two incidence matchings. This lowers the effective cost in (5) from 12 to 10. Strictness also occurs without changing axes, in §6. This refines the numerical conclusion of the source theorem. It does not strengthen the universal second-neighborhood conclusion into CH.

## 3. PROVED — An exact CH replacement for strict growth

**PROVED — Minimal cut.** In an ordinary least-order failure, every proper nonempty \(S\) contains a vertex with fewer than \(|S|/3\) out-neighbors in \(S\). Hence
\[
 3|O(S)\setminus S|>n-|S|.                                 \tag{6}
\]
There is no need to imitate the Seymour deletion potential. The cut accounts for the complement of \(S\), while the source potential compares two successive boundaries.

**PROVED — A prime saturated quotient.** For the constructions below it is useful to minimize over positive integral multiplicities \(w_i\) as well. Write \(W=\sum w_i\). Use only the strict counting condition
\[
 3w(O(i))+w_i>W\qquad(i\in V).                              \tag{7}
\]
An ordinary failure gives (7) with unit weights. Conversely fix an integer \(b>n\) and replace \(i\) by \(3bw_i+1\) vertices with cyclic steps \(1,\ldots,bw_i\). Use all cross arcs over each quotient arc. Each clone has three times its degree minus the new order equal to
\(3b(3w(O(i))+w_i-W)+3d^+(i)-n>0\).
No triangle is created, since three internal steps sum to less than a full turn and a triangle across blocks would project to a digon or triangle. Thus existence is equivalent.

**PROVED — Consequences of minimal support.** Choose a graph of minimum order satisfying (7), then add arcs until no legal addition remains. For every nonempty proper \(S\),
\(3w(O(S)\setminus S)>W-w(S)\), by applying failure of (7) inside \(S\). This implies positive indegree. No distinct \(x,y\) have \(I(x)\subseteq I(y)\). Moving all weight of \(x\) to \(y\) and deleting \(x\) preserves (7) on the rest, contrary to minimality. Every ordered gap has a two-step path, by maximality applied to the reverse addition. Every \(u\to v\) lies on a directed four-cycle. Choose \(z\to u\) with \(z\not\to v\). Triangle exclusion forbids \(v\to z\), so \(v\to t\to z\) exists.

**PROVED — Substitution descent.** A module is a vertex set whose members have identical relations to each exterior vertex. A proper module \(S\) of size at least two has some \(i\) with \(3w(O(i)\cap S)+w_i\le w(S)\). Collapse it to a single vertex of weight \(w(S)\). The inequality at that vertex follows from (7) at \(i\), and every exterior inequality is unchanged. The quotient is triangle-free by choosing one representative. This contradicts minimality. In particular a minimum support has no hidden nontrivial substituted block. This descent uses minimality, independently of rank.

**PROVED — Amplification.** Choose sizes \(m_i=3bw_i+1=3k_i+1\) with \(k_i\ge2\), writing \(N=\sum m_i\). Take \(b\) so large that simultaneously for all proper nonempty \(S\),
\[
 3m(O(S)\setminus S)+m(S)-N>3|S|.
\]
This is possible by the strict weighted cut and finiteness, with \(m(S)\) denoting the sum of fibre sizes here. Substitute the same cyclic intervals as above. A nonempty set of \(s\) points inside a fibre has at least \(\min(m_i,s+k_i-1)\) internal targets. Adding \(\{0,1\}\) grows a proper nonempty cyclic set by at least one, and translation does not change size. Three times this lower bound is at least \(m_i+2s-3\). For \(U\) projecting to proper \(S\), count full external boundary fibres and these disjoint internal targets. Full projection gives all targets by positive indegree. Thus in the new triangle-free graph
\[
 \boxed{3|O(U)|>N+2|U|\quad(\varnothing\ne U\subsetneq V).}   \tag{8}
\]
Conversely singletons give a CH failure for order greater than one. Unlike a transitive fibre, the cyclic fibre gives a uniform lower bound even at its least outgoing vertex. Consequently (8) is an equivalent existential reduction, and no graph is being asserted to satisfy (8) unconditionally.

**BARRIER — The wrong sign.** Summing (8) on the two families of proper nonempty fibres gives
\(3(N^2-u)>2N^2+2(|P|+|Q|)\).
This bounds the size of a compatible pair from above. Applying (8) to first images when proper gives a *lower* bound for the second images. The source contradiction needs their sum to be small. Sections 4–5 show why the issue persists even if one uses all the cuts together.

## 4. PROVED — A diagonal-preserving three-step update

**PROVED — One-sided arcs.** In the ordinary two-axis problem require \(P\supseteq\Delta\cup A^T,\ Q\supseteq\Delta\). At equality the two images are \(A^T\cup(A^2)^T\) and \(A\), disjoint exactly under orientation and triangle exclusion. For a mandatory \((p,j)\) and \(s\to j\), \((p,s)\in\mathcal L_A P\). Use the diagonal at \(s\) if \(p=j\), and the pair \((j,s)\) if \(j\to p\). Compatibility now forbids \((p,j)\in\mathcal R_A^2Q\). Any conflict with \((i,s)\) would put that point in \(\mathcal L_A^2P\), outside the opposite candidate. This proves retention. Transpose and swap for the mirror choice.

**BARRIER — Adding both arc seeds or all gaps.** With both arc seeds, opposite arcs of a four-cycle conflict. In the other direction, \((p,j)\in P\) is forbidden by the opposite diagonal whenever \(p\to^2 j\). On every saturated graph this excludes every ordered gap from \(P\), and likewise from \(Q\). On \(C_7^{1,2}\) it also excludes a forward step of length two. Thus tracking gap *images* and inserting gap *members* have different effects.

**PROVED — Alternating powers.** At a stage \((a,b)\in\{(1,2),(2,1)\}\), put \(P,Q\supseteq\Delta\) and require disjoint \(\mathcal L_A^aP,\mathcal R_A^bQ\). The seed \(\Delta,\Delta\) works exactly when there is no directed closed walk of length three. Set
\[
 R=\Omega\setminus\mathcal R_A^{a+b}Q,\qquad
 C=\Omega\setminus\mathcal L_A^{a+b}P .
\]
Prune using the **swapped** axes \((X,Y)=(A^b,A^a)\). If \((v,v)\notin R\), some \((v,s)\in Q\) has \(s\to^b t\to^a v\), so \((v,t)\) lies in both old images. The proof for \(C\) is symmetric. A new left diagonal conflict would give \(s\to^a v\to^b i\) with \((i,s)\in C\), impossible by the old left diagonal. The right diagonal is symmetric. If \(h=(p,s)\) of a new conflict were in the old left image, \(p\to^b i\) would put \((i,s)\) outside \(C\). If it were in the old right image, \(s\to^a j\) would put \((p,j)\) outside \(R\). Thus \(H\) lies in the old uncovered set. The proof also covers \((a,b)=(1,1)\) with sum two.

**PROVED — Actual gain test.** Maximize \(M\) over both stages. With \(K\) from (4) for the new candidates and \(u\) the old uncovered count, a sufficient strict improvement is
\[
 |R|+|C|-(|P|+|Q|+2u) + (u+|Z|-K)>0.                      \tag{9}
\]
Indeed (5) costs at most \(K-|Z|+u'\). Equivalently the first difference in (9) is \(2(|\mathcal L_A^a P|+|\mathcal R_A^b Q|)-|P|-|Q|-|\mathcal L_A^3P|-|\mathcal R_A^3Q|\) for the mixed stages. The last parenthesis is nonnegative. Simply squaring each heterogeneous axis without swapping does not prove retention. For example on \(C_4\) the fourth power contains the whole diagonal.

### 4.1. PROVED — Three factors and the missing kernel dimension

**PROVED — Path diagram.** Use the \((2,1)\) conflict with \(p\to u\to i,\ s\to j\) and endpoints \((p,j)\in R,(i,s)\in C\). Index the intermediate sets by *all* such witnesses, forgetting multiplicity,
\[
 W=\{(u,j)\},\quad Z=\{(i,j)\},\quad H_0=\{(p,s)\},\quad H_1=\{(u,s)\}.
\]
Use independent coefficient families for the first, second and third arrows respectively, shared wherever that arrow occurs. The horizontal maps advance the first coordinate, and the vertical maps run backward along the second-coordinate arrow.
\[
\begin{array}{ccccc}
 R&\xrightarrow{L_1}&W&\xrightarrow{L_2}&Z\\
 \downarrow B&&\downarrow M_1&&\downarrow N\\
 H_0&\xrightarrow{F_1}&H_1&\xrightarrow{F_2}&C .
\end{array}
\]
Both squares commute. For the first, with input \((p,j)\) and output \((u,s)\), the two required arcs and membership of \((u,s)\) supply an extension to some \((i,s)\in C\). Thus both intermediate corners exist whenever the coefficient product can be nonzero. For the second square an input \((u,j)\in W\) supplies the preceding \(p\), and the same argument applies. Write
\(L=L_2L_1,\ D=M_1L_1=F_1B,\ T=NL=F_2D\).
Twice restricting to an image gives
\[
 \operatorname{rk}L_1+\operatorname{rk}L_2+\operatorname{rk}N
 \le |W|+|Z|+\operatorname{rk}T,\qquad
 \operatorname{rk}T\le\min(|H_0|,|H_1|).
\]
These statements hold for every supported specialization and require no girth hypothesis. On diagonal inputs \(T\) has a nonzero polynomial entry exactly when a triangle exists. A missing return forces a support zero. Sylvester’s inequality itself is unchanged.

**PROVED — What the factored incidence rank counts.** In each fixed \(j\) block of \(L\), Cauchy–Binet expands a minor over equally sized subsets of middle vertices. A nonzero term requires vertex-disjoint paths in the layered graph between the selected sources and tops. Conversely the two independent layers give a monomial for any such linkage which determines the chosen arrows and hence cannot cancel. Blocks multiply as in §1. Thus \(\ell=\operatorname{rk}L\) counts disjoint paths through \(W\). Independent variables on Boolean \(A^2\) can instead match endpoints that share a middle vertex. Those ranks need not agree.

**PROVED — Corrected three-layer pruning.** Use the augmented network with vertex capacities one. Replace left incidences by \(R\to W\to Z_L\), keep **direct** conflict edges \(R\to C\), and retain \(Z_R\to C\). Connect the two source classes and two sink classes as in (2). Let \(\nu_f\) be its maximum integral flow. Put \(d=\operatorname{rk}D,\ t=\operatorname{rk}T,\ r_N=\operatorname{rk}N,\ \sigma=|Z|+t-\ell-r_N\), and
\[
 \epsilon=\dim\bigl(B(\ker L)\cap\ker F_1\bigr)
          =\operatorname{rk}\binom{L}{B}-\operatorname{rk}\binom{L}{D}.
\]
Then
\[
 \boxed{\nu_f\le r_N+\operatorname{rk}\binom{L}{B}
       \le |Z|+d+\epsilon-\sigma
       \le |Z|+\operatorname{rk}B-\sigma.}                  \tag{10}
\]
A minimum cut gives compatible endpoints, retaining isolated originals, and a set of blocked middle vertices. Deletions **plus** blockers **plus** the number of still-covered tops, using unblocked left paths, equal \(\nu_f\).

**PROVED — Proof.** A maximum path packing minimizing direct conflicts saturates both auxiliary ranks. For the left part, the currently linked sources index independent columns of \(L\), so they extend to a basis. By the linkage characterization one can relink that basis, and if the old family was short of a basis one can add just one source, losing at most one direct conflict. This increases the flow or reduces direct conflicts, a contradiction. Apply the same reasoning to \(N^T\). The remaining direct conflicts admit the normalized lifts from §2. The local \(b\)-argument there uses only existence of a first-coordinate connection \(p\to^2 i\), so it works unchanged for \(B\) and \(N^T\). Thus their count is at most \(\dim B(\ker L)\). Applying \(F_1\) to that space loses exactly \(\epsilon\) dimensions and maps onto \(D(\ker L)\subseteq{\rm im}\,D\cap\ker F_2\), of dimension at most \(d-t\). Also \(\epsilon\le\dim({\rm im}\,B\cap\ker F_1)=\operatorname{rk}B-d\). These prove (10). Splitting each vertex into a unit-capacity edge and assigning the links capacity larger than all vertex counts gives the cut assertion by integral flow duality. An unnecessary cut vertex can be removed, so each cut top copy is needed by a surviving path. Direct conflicts exclude needing both copies. No isolated original participates in a source-to-sink path.

**BARRIER — Sharp loss.** Take three vertices \(p_i\to u\), two arrows \(u\to i_1,i_2\), and \(s_1,s_2\to j\), with all nine labels distinct. Take all three \((p_i,j)\) and all four \((i_a,s_b)\). Then \((|W|,|Z|,|H_0|,|H_1|)=(1,2,6,2)\). There is one left path, two disjoint right incidences using \(s_2\), and two direct conflicts from the other two left endpoints using \(s_1\), for total five. There are only five source vertices. The proposed budget \(|Z|+|H_1|=4\) fails on this acyclic graph. Here \(\ell=d=t=1,\ r_N=2,\ \operatorname{rk}B=3,\ \sigma=0,\ \epsilon=2\), since \(B\) is injective and \(D\) kills \(\ker L_1=\ker L\). Formula (10) gives exactly five. This is the gadget from [the earlier three-layer analysis, §2](../neon_minimal_datg/neon_minimal_datg_round10_report.md). Its two lost dimensions cannot be discarded.

**PROVED — Converting back to unblocked pruning.** A blocked left path can change the next extremal objective. For an unblocked alternative, form the ordinary augmented graph on \((W,C)\) with one step on each axis. Its top set is \(Z\) and lower set is \(H_1\), directly by the witness definition. Take any minimum cover of size \(\nu_m\) there, using \(U\subseteq W\), a subset of \(Z_R\) and some of \(C\sqcup Z_L\). Call the remaining right vertices \(Y_0\). In the original **unfactored** augmented graph let \(h_0\) be the matching number between \(R\) and \(Y_0\). Keeping the selected vertices outside \(W\) and adjoining a minimum cover of this last bipartite graph gives
\[
 \nu_{\rm ordinary}\le\nu_m-|U|+h_0.                       \tag{11}
\]
All \(Z_R\)-edges were already covered. This repairs the cover without blocking paths, and costs no extra over \(\nu_m\) if \(h_0\le |U|\). In the nine-vertex gadget one may select \(W\) and both \(Z_R\) vertices, a minimum by three disjoint edges. Then \(h_0=3\) and (11) is exact at five. Equations (10) and (11) solve different cut problems. Only an unblocked conclusion is used in (9).

## 5. BARRIER — Exact behavior on the amplified graphs

**PROVED — Power identities.** Return to the cyclic substitution in §3, abbreviating its order by \(N\) and its arcs by \(A\). Let \(S\) be the permutation relation of advancing one step in each fibre, with permutation \(\tau\). Then
\[
 A^2=\Omega\setminus(\Delta\cup A^T\cup S),\qquad
 A^3=\Omega\setminus(\Delta\cup S\cup S^2).                  \tag{12}
\]
Inside a fibre the attainable lengths are the integer intervals \([2,2k_i]\) and \([3,3k_i]\). A walk exiting and returning in at most three steps would give a closed quotient walk of length two or three. Cross arcs can be padded internally, gaps have two-step witnesses and reverse cross arcs have length-three witnesses by the four-cycle property. Orientation and triangle exclusion rule out other two-step endpoints. These arguments also show saturation and the four-cycle property upstairs. For an internal step \(d\in[1,k_i]\), write \(3k_i+1-d\) as a sum of three steps in that interval.

**PROVED — All states of the arc-seeded update.** Use the mirror convention \(P\supseteq\Delta,\ Q\supseteq\Delta\cup A\). Its mandatory images are \(A^T\) and \(A\cup G\), leaving only the diagonal. In column \(j\), \(p\) is allowed only if \(O(p)\subseteq O(j)\cup\{j\}\), equivalently no path of length two or three goes from \(p\) to \(j\). Indeed the forbidden images are precisely \((i,j)\) with \(i\to j\) or \(i\to^2 j\). By (12) only \(p=j,\tau^{-1}j\) remain. For row \(i\) on the right the opposite diagonal forbids \(s\to^2 i\), leaving the mandatory entries and \(\tau^{-1}i\). The optional entries each add just their own diagonal, by the internal interval rule. Thus the two sets \(X,Y\) of indices taking the optional entries must be disjoint, and this suffices. Every admissible objective is \(3N+|A|\).

**PROVED — Nonempty tight rank matrices.** The new left and right candidates have the same mandatory entries and optional index sets \(V\setminus\tau Y,\ V\setminus\tau X\). To see the shift, starting the two-step interval one position earlier adds just the missing first successor to the mandatory two-step image, in that row or column. A conflict occurs exactly at an index in both optional sets. Each is an isolated edge on the two optional endpoints, with top \((j,j)\) and lower corner \((\tau^{-1}j,\tau^{-1}j)\). There are \(u=N-|X|-|Y|\) of them. Thus \(|Z|=|H|=\ell=r_N=t=u\), \(\nu=K=2u\), and (9) has zero left side. These ranks can be positive on an arbitrarily large set of indices.

**PROVED — All states of the mixed update.** At stage \((1,2)\), the opposite diagonal restricts \(P\) to \(\Delta\cup S\cup S^2\), and \(Q\) to its transpose by (12). Write \(p_j\in\{0,1,2\}\) for the largest offset chosen among \((\tau^{-d}j,j)\), and \(q_i\) similarly for \((i,\tau^{-d}i)\). The seed leaves the \(2N\) holes \(\Delta\cup S\). Offsets one and two on the left cover respectively \((j,j)\), and both \((j,j),(\tau^{-1}j,j)\). On the right they cover respectively \((i,\tau i)\), and both \((i,\tau i),(i,i)\). Here \(k_i\ge2\) ensures the stated overlaps of translated intervals. No other new cells occur. Compatibility is exactly disjointness of these two collections of holes. Put \(s=\sum p_j+\sum q_i\) and let \(b_0\) count the fibres choosing offset two without one. Then
\[
 u=2N-s,\qquad M=4N-b_0,\qquad |R|+|C|=6N-s=4N+u.          \tag{13}
\]
For the last equality, an old fibre of maximum offset \(d\) adds \(d\) points to the cubic image, since its internal interval \([3,3k_i]\) shifts left by \(d\) and cross images stay unchanged. Transpose and swap for the other stage. Both maxima are \(4N\), attained already at the seed.

**BARRIER — No rank savings at these optima.** Any pruning satisfying the source bound produces \(M'\ge |R|+|C|-u=4N\). The maximum forces equality, including \(|H|=u\). In fact (2) gives \(4N\ge |R|+|C|+|Z|-\nu\) by taking the minimum cover, hence \(\nu=|Z|+u=K\). Thus all intermediate inequalities through (4) are tight, and at any maximizing input the test (9) vanishes. This is stronger than failure of a scalar estimate on sets that might never occur.

**BARRIER — A second substitution removes every conflict.** Let \(D_{15}\) have cyclic steps \(1,2,4,8\) modulo 15. Its two-step set is
\(\{1,2,3,4,5,6,8,9,10,12\}\), exactly the nonzero residues outside the negatives of the steps. Every negative step is the sum of the other three, and the steps themselves already lie in the two-step set. Consequently the cube contains all nonzero residues and excludes zero. Substitute this graph at every vertex of the preceding construction. Equal-size substitutions preserve (8), since for proper projection \(T\) there are at least \(15|O(T)|\) targets and at most \(15|T|\) chosen points. Full projection again gives all targets. The same path argument as for (12) now gives
\[
 A^2=\Omega\setminus(\Delta\cup A^T)=A\cup G,\qquad
 A^3=\Omega\setminus\Delta.                                 \tag{14}
\]
For either mixed stage the opposite diagonal forces \(P=Q=\Delta\). The cubic candidates are exactly these, with \(u=N\) at the new order and \(Z=H=\varnothing\). For the one-sided seed \(P\supseteq\Delta\cup A^T,\ Q\supseteq\Delta\), the opposite diagonal forces \(P=\Delta\cup A^T\) and the opposite seed excludes any \(s\to^2 i\) or \(s\to^3 i\) for \((i,s)\in Q\). Thus \(Q=\Delta\). Again the candidates equal the seeds and both corners are empty. All three-layer witness sets are empty at the mixed update. Reweighting a sole unchanged state cannot give strict improvement. This conditional obstruction concerns these transforms on the amplified class. It does not rule out a proof that exploits primeness *before* amplification or a contradiction from other properties of (8).

## 6. PROVED — Keeping arc choices free and using gap coordinates

**PROVED — Exact two-colour formula.** Let the graph be saturated and triangle-free. For \(X\subseteq A\) set \(E(X)=(XA)\cap G\) and \(e(X)=|E(X)|\). On the original axes use \(R=A^T,\ C=A\). Both \(Z,H\) are \(G\). Indeed an ordered gap has a two-step path in each direction, supplying the two opposite corners of a four-cycle. A conflict gives these two paths, and neither direction between their endpoints can be an arc. Apply (2) to survivors \(X^T,Y\). Then
\[
 \boxed{\mathcal D=\max_{\substack{X,Y\subseteq A\\ E(X)^T\cap E(Y)=\varnothing}}
 (|X|-e(X)+|Y|-e(Y))=2m-\nu.}                               \tag{15}
\]
Covered tops in \(G\) are exactly the two disjoint gap images in the maximum. Adjoining both diagonals creates no conflict by triangle exclusion. With (14), every ordinary diagonal-admissible pair is of this form, since the opposite diagonal excludes all of \(A^2\) on the left and its transpose on the right. Its objective is \(2n+n+g+|X|-e(X)+|Y|-e(Y)\). This describes the *unforced* optimization left over after §5.

**PROVED — Kernel interpretation.** Take independent generic arc matrices \(U,V\), written with tails indexing rows. For a matrix \(B_0\) supported on \(A\), let \(\pi_G\) discard entries outside \(G\), and put
\[
 \mathcal K(B_0)=(\pi_G(UB_0),\pi_G(B_0V)),\qquad
 \mathcal J(B_0)=\pi_G(UB_0+B_0V).
\]
Write \(\kappa=\operatorname{rk}\mathcal K\) and \(\rho=\operatorname{rk}(B_0\mapsto\pi_G(B_0V))\). In the source coordinates the two stacked maps in (4) are copies of \(\mathcal K\) up to relabelling and transposing the indexing pairs. For example an arc \(j\to p\) in the left family maps to \(i,j\) by \(p\to i\) and to \(p,s\) by \(s\to j\). These are the transposes of the two displayed gap projections. The two top incidence ranks are \(\rho\). Hence
\[
 \mathcal D\ge 2m-\rho-\kappa
    =(m-\rho)+\dim\ker\mathcal K\ \ge\ 2(m-g).              \tag{16}
\]
The last comparison follows from (4). The largest **single** value of \(|X|-e(X)\) equals \(m-\rho\). Indeed \(\rho\) is the matching rank of the map to the forward gaps, block by block at fixed tail, and the deficiency formula follows by taking the minimum cover whose original vertices outside \(X\) are deleted. Consequently one can choose the two compatible families in (15) with **each** surplus at least \(\dim\ker\mathcal K\), since neither exceeds \(m-\rho\). The distinction between \(\mathcal J\) and the stack is essential. Cancellation in the sum alone need not give this bonus.

**PROVED — The 2-to-1 version.** Weight left deletions and covered tops by two, right deletions by one. Clone a second-coordinate target \(j\) twice, leave the second-coordinate source \(s\) single, and put both arcs \(s\to(j,k)\) for each \(s\to j\). Use both copies of \(R\) and one of \(C\). Now \(|\widetilde Z|=2|Z|,\ |\widetilde H|=|H|\). The minimum augmented cover equals the minimum weighted cover downstairs. In one direction replicate the selected vertices. In the other average indicators over copies of each vertex. Each edge inequality survives averaging, including the left incidence where only equal copy indices are linked. For a uniform threshold \(h\in[0,1]\), choose left-side vertices of fractional value at least \(h\) and right-side vertices of value at least \(1-h\). This covers every edge, with expected cost the fractional cost. Some threshold is at least as economical. Thus (4) for the clone graph yields, with \(\widetilde K\) its rank budget,
\[
 \max_{E(X)^T\cap E(Y)=\varnothing}
 \bigl[2|X|+|Y|-2e(X)-2e(Y)\bigr]
 \ \ge\ 3m-\widetilde K\ \ge\ 3(m-g),                       \tag{17}
\]
where \(X,Y\subseteq A\). The cardinality version of the cloning argument appears in [the earlier weighted pruning result, §1](../neon_minimal_datg/neon_minimal_datg_round10_report.md). Here the lab checks both the cloned rank budget and a separate network with all copies of each edge.

**PROVED — Size of the remaining terms.** For a failure the two lower bounds are positive. Applying (8) once gives \( |T|-|O(T)\cap G(v)|<d^+(v)-n/3+|T|/3\) for nonempty \(T\subseteq O(v)\), by triangle exclusion and subtracting \(O(v)\) from \(O(T)\). The last term has positive sign. On the six-vertex example the ordinary-axis budget drops from \(2g=16\) to at most 15 and \(\nu=14\). This graph has minimum outdegree one. Large joint surplus is consistent with triangle exclusion alone.

**OPEN — Remaining estimate.** A contradiction here would require an incompatible upper bound on the admissible surpluses under the additional hypotheses of a failure.

### 6.1. PROVED — A test that sees inside a substitution

**PROVED — A direct rank certificate and its scope.** Full column rank of \(\mathcal J\), or just \(\dim\ker\mathcal J<n\), implies CH for that input, since \(\dim\ker\mathcal J\ge m-g\). In a substitution with oriented quotient, a two-step path beginning and ending in the same block cannot leave it, and a two-step path using an internal arc and a cross arc ends on an adjacent pair. Thus both \(\mathcal J\) and \(\mathcal K\) split into the internal maps and a separate map on cross arcs, with disjoint domain and target coordinates. Only the sum map has the stated \(n\)-dimensional test, since the stack has twice as many target coordinates. In particular an actual failure inside a block of order \(b\) contributes at least \(b\) dimensions to \(\ker\mathcal J\) upstairs, irrespective of slack in all other blocks. Full column rank cannot hide such a block. The next example limits the applicability of this test.

**BARRIER — A rectangular kernel with full support matching.** In a cyclic four-block substitution of sizes \(a,b,c,d\) consider only the \(a\times b\) unknown matrix \(X\) on the first join. The only possible gap outputs from it are \(U_{30}X\) and \(XV_{12}\). For \(a>d,\ b>c\), outer products of vectors from \(\ker U_{30}\) and \(\ker V_{12}^T\) therefore give at least
\[
                (a-d)(b-c)                                 \tag{18}
\]
independent elements even in \(\ker\mathcal K\). Tensor products of basis vectors are independent, for instance by extending both bases. This is a forced rank loss for every specialization, despite the independence of the arc coefficients.

**PROVED — Checking the matching separately.** Index the blocks cyclically by \(i\), with sizes \(b_i\). Source groups have \(s_i=b_i b_{i+1}\) cross arcs, target groups have \(h_i=b_i b_{i+2}\) opposite gaps. Group \(i\) can go to \(i\) or \(i-1\). The necessary group conditions
\[
 \sum_{i\in J}s_i\le\sum_{i\in J\cup(J-1)}h_i
                 \qquad(J\subseteq\mathbb Z/4)             \tag{19}
\]
are sufficient. Match at the group level by replacing each group by its cardinality of twins and applying Hall. Spread each group-to-group flow evenly over the actual allowed incidence edges. Each of the two incidence graphs is biregular, since one of the two labels is preserved and the other is free. Thus each source has load one and each target at most one. Summing loads proves Hall for every subset of individual columns.

**BARRIER — Concrete sizes.** For \((7,10,4,6)\) with independent blocks the two vectors in (19) are \((70,40,24,42)\) and \((28,60,28,60)\). All 15 inequalities pass. The 176-column sum matrix has a full support matching. Its **generic rank is exactly 164**. In fact only the 176 opposite-gap rows can be nonzero. On the gap from block 1 to block 3 every output has the form
\[
                 U_{12}X_{23}+X_{12}V_{23}.
\]
Sandwich this matrix between a left annihilator of \(U_{12}\) and a right annihilator of \(V_{23}\). This gives at least \((b-c)(d-c)=12\) independent zero functionals when \(b,d>c\), by the same basis argument as (18). Thus the rank is at most 164, attained by an exact rational specialization in the lab.

**BARRIER — Saturated realization.** For a saturated version use \((22,31,13,19)\) with internal cyclic intervals. Now the two vectors are \((682,403,247,418)\) and \((286,589,286,589)\), again passing (19). Internal arcs of step \(s\) in a fibre of order \(3k+1\) match to the gap of step \(s+k\) at the same tail. This is also a nonsingular specialization of the internal sum matrix, taking \(U=0\) and \(V\) supported on the \(k\)-step permutation. The full support matching still coexists with at least 54 kernel dimensions for the stack by (18). The sum map on the 1,750 join columns has at least \(18\cdot6=108\) kernel dimensions by the output argument, since there are exactly 1,750 opposite-gap rows. This graph is saturated and every arc lies on a four-cycle by the path proof in §5. Replacing each vertex by \(D_{15}\) scales the rectangular lower bound to \(54\cdot15^2>85\cdot15\), so even the weaker kernel test can fail. These are legal graphs, with no claim of critical minimum degree.

**BARRIER — Even support can fail.** Take \((10,10,4,4)\) with internal cyclic intervals. The first 100 join columns have only 80 possible gap coordinates. The graph is saturated and every arc lies on a four-cycle. Moreover any equal substitution preserves (8) when the quotient has (8) and positive indegree. Thus if a counterexample exists one can put this fixed Hall obstruction inside each fibre while preserving (8). A strategy requiring injectivity solely from amplified strict growth and saturation would have to exclude these conditional examples as part of the CH proof. Primeness of the minimum support in §3 does not pass to the amplification.

## 7. BARRIER — Genuine three-family alternatives

**PROVED — Triple compatibility.** On \(V^3\) let \(F_i\) advance coordinate \(i\) along an arc. Start with the planes \(x_1=x_2,\ x_2=x_3,\ x_3=x_1\), respectively. Their three images have a common point precisely for a triangle. The images need not be pairwise disjoint. In an outregular graph of degree \(d\) their sizes are \(n^2d\) each and the pair intersections have size \(nd^2\) each by counting length-two walks. Thus under triangle exclusion the union is \(3nd(n-d)\), which is only \(2n^3/3\) at \(d=n/3\).

**BARRIER — Opposite faces cannot pay for triple pruning.** At a triple-covered top \((i,j,k)\), let its witnesses replace one coordinate by a predecessor \(p,q,r\), respectively. Charge the fully reversed point \((p,q,r)\), the three points reversing two coordinates, and a credit of at most two per fully uncovered old top. No fixed nonnegative coefficients on the four sets of reversed points suffice for general pruning, even with the planes above. The following is the construction in the corpus note *Three-coordinate pruning obstruction and the surviving asymmetric two-family mechanism*, sections 2–3, dated 2026-11-02.

**PROVED — Construction.** Put \(L=3^k\), \(T=\{1,3,\ldots,3^{k-1}\}\). Take disjoint labelled parts of sizes \(L,2L,3L\). Insert the three pair edges of each triple \((x,x+t,x+2t)\) for \(1\le x\le L,\ t\in T\). Each edge determines its triple. Any triangle has differences \(a,b,2c\) satisfying \(a+b=2c\) with \(a,b,c\in T\). If \(a<b\), the power of three dividing \(a+b\) is exactly \(a\), forcing \(c=a\) and then \(b=a\), impossible. Thus all triangles are the listed ones. Take a complete cyclic four-block graph with each block of size \(6L\). Put the three parts in block one and distinct \(p,q,r\) in block zero. For each pair edge put in the member having that pair in its fixed coordinates and the designated predecessor in its other coordinate. Add the three planes. Every custom image is inside block one cubed, where no plane image occurs. The conflict triples form a matching of size \(Lk\). There is one fully reversed point and at most \(6L\) partly reversed points in total. If \(q_0\) old tops are fully uncovered, at least \(Lk+2q_0\) deletions are necessary, because each such triple loses all three witnesses. This disproves the stated bound as \(k\) grows. The example has degree one quarter of its order. Potentials counting changes outside these tops remain possible.

**BARRIER — Pairwise disjointness with persistent sets.** A stronger proposal would make the three images pairwise disjoint and require every axis-parallel input line to meet its family. Then \(3n^2\delta^+\le n^3\) before any pruning. Impose the following predecessor condition on family \(P_i\). For every other \(j\), replacing \(x_j\) by any predecessor can be accompanied by replacing \(x_i\) by some predecessor to stay in \(P_i\). On the directed four-cycle this forces closure under subtracting \(e_i+e_j\). The two possible shifts generate the full plane \(x_i-x_j-x_k=c_i\) through any member, since the other coordinates can vary independently. Its image contains the plane of constant \(c_i+1\). Two such image planes intersect exactly when \(c_i+c_j\) is even, by adding their equations to solve for \(-2x_k\) modulo four and then solving for \(x_i-x_j\). Two of three constants have the same parity. Thus even three nonempty persistent families are impossible here.

**PROVED — Pairwise pruning and its sharp coefficient.** Without persistence, apply binary pruning in each frozen-coordinate slice for each pair of colours, then intersect the two survivors of each colour. Total deletions are at most the sum over pairs of \(|H_{ij}|+\#\{\text{their old tops finally uncovered by the pair}\}\), by monotonicity. One cannot replace the sum of the three lower sizes by less than three times the union size in general. On \(C_4^3\), take \(R_i=\{e_j:j\ne i\}\) with coordinate unit vectors modulo four. Pair \(i,j\) has the single top \(e_i+e_j\) and opposite point zero. The three conflicts use six distinct coloured endpoints, so at least \(3+t\) deletions are needed if \(t\) of those tops lose both witnesses. Only \(t\) credits are available. Multiplicity three at the common lower point is necessary.

## 8. PROVED — An exact residual rank, including the path version

**PROVED — The conflict matrix must have independent entries here.** Let \(\Gamma\) have a different indeterminate on every conflict and zero elsewhere, independent of all incidence labels. Let \(U_0,W_0\) have columns a basis of \(\ker L,\ker N^T\) respectively. In the two-layer case take the ordinary \(L\), and in the path case take \(L=L_2L_1\). With \(\nu_*\) equal to \(\nu\) or \(\nu_f\) as appropriate,
\[
 \boxed{\nu_*=\operatorname{rk}\begin{pmatrix}L&0\\\Gamma&N\end{pmatrix}
       =\ell+r_N+\operatorname{rk}(W_0^T\Gamma U_0).}         \tag{20}
\]
For the first equality, expand any square minor by the selected conflict entries. The coefficient of a monomial of distinct conflict labels is zero unless those entries are disjoint. After fixing them the remaining determinant is zero unless the two incidence minors are square, and then is their product up to sign. Those minors are nonzero exactly for matchable endpoint sets, or linkable ones for the left path block by §4.1. This proves both directions, using any maximum packing for the lower bound. For the second equality project the image to the first component. Its dimension there is \(\ell\). Over zero in that component the second components form \({\rm im}\,N+\Gamma(\ker L)\). Modding out by \({\rm im}\,N=\ker W_0^T\) gives (20). This also describes the two simultaneous independence constraints on the residual matching. Replacing \(\Gamma\) by \(NL\) would always give a zero residual and would miss the two residual conflicts of the nine-vertex example.

**PROVED — A local support restriction on the global kernel.** Let \(C_*\) be the nonzero rows of \(W_0\) and \(R_*\) their conflict neighbors. The residual rank is at most \(\operatorname{rk}(U_0|_{R_*})\), where restriction keeps these rows. On \(\ker L\), the local argument of §2 gives \(Bu=0\Rightarrow u|_{R_*}=0\), by taking a right null vector nonzero at the chosen neighbor. Therefore
\[
 \operatorname{rk}(W_0^T\Gamma U_0)
 \le\operatorname{rk}(U_0|_{R_*})\le\dim B(\ker L).
\]
This gives a second derivation of the one-sided budget including the factored case. The lab constructs the normalized kernel bases by column elimination and checks these comparisons against the independently computed flow.

## 9. PROVED — Exact laboratory record

**PROVED — Reproduction.** From the repository root run the following command. The program reads no fixture files, uses standard-library arithmetic, has no floating-point rank fallback, and was run with exit code zero.

~~~bash
OPENBLAS_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -B -W error research/dag_ch/paradigm_oai_rank_lift/oai_rank_lab.py
~~~

**PROVED — Fixtures and provenance.** The 12-vertex row strings are copied from `top_sat_prime[0].A` in [the stored checkpoint](../gpu_attack2_sat_rigidity/attack2_p4_checkpoint.json), whose rounded identifying label is 0.992637. The script checks the 43 arcs, saturation and primeness. For primeness, repeatedly adjoin every outside vertex distinguishing members of a chosen pair's current closure. Any module containing the pair must contain all these additions. The final closure is itself a module, so reaching the full set for every pair suffices. The 14-vertex graph follows `build_sat14` in [the fixture source](../neon_pure_proof_strike/verify_strike.py), namely the cyclic four-block substitution of a singleton, \(C_4\), a singleton and the eight-cycle with steps 1 and 3. The label on the 12-vertex graph is used only for identification. All reported ranks use the actual graph.

**PROVED — Arithmetic and interpretation.** The script uses a rational draw with seed 132 and two draws over \(\mathbb F_{1000000007}\) with seeds 310431 and 730091 for each main fixture. It verifies primality by trial division. All three reported tuples agree. A nonzero evaluated minor proves the polynomial minor nonzero when lifted from integer polynomials, clearing the displayed rational denominators first. A small observed rank is generally only a lower bound on generic rank. For a fixed nonzero degree-\(d\) polynomial over the field, independent uniform nonzero inputs miss its nonvanishing with probability at most \(d/(p-1)\). This follows by induction on variables, separating the leading coefficient in the last variable and counting roots. This estimate assumes nonvanishing modulo the prime and ideal independent draws. The fixed seeds make the experiment reproducible. Structural matching, disjoint path counts, cut capacities and the symbolic bounds above supply independent checks. No universal theorem rests on a sampled zero.

**PROVED — Mixed update from the diagonal.** In this table \(R=\Omega\setminus A^3,\ C=R^T\). The column marked diagonal is the rank of the three-step product for the *separate* test \(R=C=\Delta\). The three factor ranks and product rank use the candidates. The final two columns give the factored and ordinary augmented optima. All numerical ranks in this section refer to the stated evaluations.

| Input | Minimum row sum | Diagonal | \((\#W,\#Z,\#H_0,\#H_1)\) | \((\operatorname{rk}L_1,\operatorname{rk}L_2,r_N)\) | \(t\) | \(\nu_f\) | \(\nu\) |
|---|---:|---:|---|---|---:|---:|---:|
| \(C_4\) | 1 | 0 | 8,8,8,8 | 8,8,8 | 8 | 16 | 16 |
| \(C_7^{1,2}\) | 2 | 0 | 14,14,14,14 | 14,14,14 | 14 | 28 | 28 |
| \(C_{10}^{1,2,3}\) | 3 | 0 | 20,20,20,20 | 20,20,20 | 20 | 40 | 40 |
| Prime 12 | 3 | 0 | 16,16,16,16 | 16,16,16 | 16 | 32 | 32 |
| Sat14 | 2 | 0 | 8,8,8,8 | 8,8,8 | 8 | 16 | 16 |
| \(D_{15}\) | 4 | 0 | 0,0,0,0 | 0,0,0 | 0 | 0 | 0 |
| `disc6` | 1 | 0 | 12,12,12,12 | 11,12,11 | 11 | 22 | 22 |
| Directed \(C_3\) | 1 | 3 | 6,6,6,6 | 6,6,6 | 6 | 12 | 12 |
| Cyclic tournament \(T_5\) | 2 | 5 | 10,10,10,10 | 5,10,5 | 5 | 10 | 10 |
| \((5/6)T_5\) | \(5/3\) | 5 | 10,10,10,10 | 5,10,5 | 5 | 10 | 10 |
| \((4/3)C_4\) | \(4/3\) | 0 | 8,8,8,8 | 8,8,8 | 8 | 16 | 16 |

**BARRIER — Interpretation of illegal inputs.** The first three illegal controls contain triangles. The fractional tournament has entries in \([0,1]\) and exactly the threshold row sum. The last synthetic matrix has a triangle-free support and violates the unit-entry bound, giving the threshold row sum artificially. Nonzero rescaling of all arc coefficients leaves these support ranks unchanged. On \(C_3\) the factor inequality is tight just as on \(C_4\). The diagonal distinguishes return walks, while the rank inequality does not distinguish legal threshold behavior. A triangle-free matrix with entries in \([0,1]\) and all row sums at least \(n/3\) would already give a genuine counterexample by taking its support.

**PROVED — A nontrivial comparison of path and endpoint ranks.** To avoid measuring only a diagonal collapse, the lab repeats the three-factor experiment on \(R=\Delta\cup A^T,\ C=\Delta\cup A\) as *inputs to pruning*, without assuming they are compatible. On Sat14, \(|W|=|Z|=|H_0|=|H_1|=138\), the factor ranks are \(58,120,58\), \(\ell=48,\ t=41,\ d=58,\ \epsilon=0\). The factored optimum is 106, the first bound in (10) is 116, and the ordinary optimum is 112. The corresponding three optima \((\nu_f,\nu,\nu_m)\) are \((110,110,137)\) on Prime 12 and \((106,112,178)\) on Sat14. Treating a middle vertex as an independent original is a different optimization.

**PROVED — Ordinary arc pruning, with no forced arc side.** All inputs in this table are saturated. The source budget is \(2g\). The column \(K\) uses (4). For these rows the evaluated stacked ranks reach their support matching upper bounds, so the generic budgets are certified. The weighted optimum is the cloned cover size in (17). The projected rank is that of \(\mathcal J\).

| Input | \(m\) | \(g\) | \(\rho\) | \(\nu\) | \(K\) | \(\mathcal D\) | Weighted optimum | Projected rank |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| \(C_4\) | 4 | 4 | 4 | 8 | 8 | 0 | 12 | 4 |
| \(C_7^{1,2}\) | 14 | 14 | 14 | 28 | 28 | 0 | 42 | 14 |
| \(C_{10}^{1,2,3}\) | 30 | 30 | 30 | 60 | 60 | 0 | 90 | 30 |
| Prime 12 | 43 | 46 | 39 | 78 | 82 | 8 | 121 | 43 |
| Sat14 | 44 | 94 | 34 | 74 | 78 | 14 | 112 | 44 |
| \(D_{15}\) | 60 | 90 | 60 | 120 | 120 | 0 | 180 | 60 |
| `disc6` | 11 | 8 | 7 | 14 | 15 | 8 | 22 | 8 |

**PROVED — Further controls.** The lab separately multiplies three independently labelled maps supported on \(A,A^T,G\), in that traversal order. On the five requested legal fixtures all three ranks and the product rank equal the order. On the tournaments the gap map is zero. This distinction detects missing support. In general these ranks cannot enforce the degree threshold, as the rescaled \(C_4\) shows. The lab also tests all nonempty interval-fibre subsets for \(k=1,\ldots,4\), the power identities on the 15- and 60-vertex controls, and 16 states per update on the heterogeneous cyclic substitution of orders \(7,10,7,7\). These are checks of the proofs, with no inference from finitely many instances to hypothetical failures.

## 10. OPEN — Remaining mathematical question

**PROVED — Relation to prior work.** The archived November 2 note cited in §7 already has the one-sided seed and the three-family obstruction. The [earlier seeded analysis](../astra_oai_closure/astra_oai_report.md) studies a transitive substitution. The [earlier path analysis](../neon_minimal_datg/neon_minimal_datg_round10_report.md) includes the commuting rectangle, its uncorrected middle-corner obstruction and weighted cloning. The [subsequent analysis](../neon_minimal_datg/neon_minimal_datg_round11_report.md) records loss of the seed for a different unequal-axis update. The distinctions here are the two-sided rank refinement, the corrected middle cost, swapping axes at each update, and the conditional classification after strict cyclic amplification.

**OPEN — A precise residual target.** On the minimum prime support in §3, take coordinate spaces of dimensions \(w_i\), with a full matrix block for each arc and each ordered gap. Let \(m_w=\sum_{i\to j}w_iw_j\) and \(g_w=\sum_{(i,j)\in G}w_iw_j\). Multiplying (7) by \(w_i\) and summing gives \(3m_w>W^2-\sum_i w_i^2=2m_w+g_w\). Thus every weighted projected map already has kernel dimension at least \(m_w-g_w>0\). A useful missing implication would turn such a kernel, together with the full strict cuts and minimum-support hypotheses, into a removable vertex or a proper module. The rectangular example shows why one cannot deduce that conclusion from dimension or matching alone. The amplified graphs have modules by construction. No argument given here transfers their stationary states back to a contradiction on the prime support. The sharper pruning theorem is genuine, and its present scope stops short of unrestricted CH(3).
