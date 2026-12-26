# Directed generators, orbit cost and homology at a forbidden return length

**Pure Directed Algebraic and Topological Graph Theory · Pillar 77 · All integers \(q\ge2\)**

## Abstract

Changing the orientation of a generator is free for an orbit relation. It can be impossible for its positive reachability order. We give separate cost formulas, including a dimension proof of the treeing minimum, a change of transversal formula and exact optimization on heterogeneous finite substitutions. For a specified graphing we separate the dimension of finite circuits, the rank paid by directed faces and the remaining first homology.

An integral rank argument works even when the path chain spaces themselves are kernels that change along a tower. We compute periodic substitutions, including towers with positive directed second Betti density on a relation of cost one. We give a trace estimate at the bottom of the vertex spectrum, a sharp return-length bound for the determinant of a permutation differential and finite-alphabet model formulas distinguishing exact periodic constraints from empirical ones.

Two tests for weighted Caccetta–Häggkvist use the unique circuit of a spanning functional graph and the diagonal of a projection after deleting shortcuts. They separate in both directions on strong prime irregular extensions with unique optimal laws. Finally, a single orbit relation, a fixed generator cost and both complete Betti sequences admit arbitrarily many different scores. One additional second moment attains the exact information lower bound on this family.

### Conventions and scope

* Put \(g=q+1\). A graph is nonempty, simple and loopless. Free means \(\mathrm{QFree}(q)\), excluding closed directed walks of lengths \(1,\ldots,q\). A shortest positive closed subwalk is a cycle, so the walk and cycle definitions agree. In particular opposite arcs are forbidden. Write \(A_{xy}=[x\to y]\), \(I(x),O(x)\) for predecessor and successor sets and \(M=1+qA\) with identity operator \(1\). The interval \(I(N,d)\) has positive steps \(1,\ldots,d\) modulo \(N\). We use \(N>qd\) when applying freeness.
* In \(B[H_i]\) retain the internal graphs and add all arcs of the complete joins specified by \(B\). Suppressing internal steps projects every mixed closed walk to a positive closed walk. Conversely choose representatives or restrict to a child. Thus freeness is equivalent to freeness of the base and all children. A cover here is locally bijective on successors and predecessors separately. Projection preserves freeness.
* Finite p.m.p. orbits carry conditional uniform measure. Indeed (C1) below applied on finite classes to \(f(x,y)=u(x)/|[x]|\) identifies the integral of any bounded nonnegative function there with the integral of its class average, including for atomless mixtures. Arbitrary positive prices, conditional symbol probabilities and Hilbert norms have separate formulas.
* We use ordinary measure and integration, finite linear algebra and Hilbert space theory including the spectral theorem for bounded self-adjoint operators. Infinite graphings have enumerated measurable partial bijections on standard probability spaces, with null sets discarded invariantly. Word enumeration implements choices of shortest paths and neighborhoods. A fixed separating binary code orders finite sets measurably. We assume uniformly bounded degrees for chain operators and local limits. Cost alone permits countably many generators.
* Historical context is [Gaboriau on cost](https://perso.ens-lyon.fr/gaboriau/Travaux-Publi/Cout/Cout.html), [measured Betti numbers](https://perso.ens-lyon.fr/gaboriau/Travaux-Publi/Cohom-L2-rel/Cohom-L2.html), [Bergeron and Gaboriau on towers](https://perso.ens-lyon.fr/gaboriau/Travaux-Publi/Ber-Gab/Ber-Gab.html) and [Bowen on finite observables](https://arxiv.org/abs/0804.3582). Our orbit invariant calculation uses degrees zero and one. Higher directed numbers refer to the specified complexes.
* See [14, §§5, 7, 9](../astra_datg14_graph_cstar_algebras_kms_and_free_prob_allq/report.md) for equilibrium and tracial tests, [57, §§1–5](../astra_datg57_directed_borel_combinatorics_graphings_local_allq/report.md) for packing density and local criteria and [63, §§10–12](../astra_datg63_directed_random_walks_martin_poisson_boundaries_allq/report.md) for boundary laws and private paths. We checked the indexed CH archive for orbit, sofic and forest precedents. The new tests concern particular sufficient conditions. We claim neither literature-wide priority nor a resolution of unrestricted CH.

## C. Orbit cost, direction and prices

### Three minimizations

A countable p.m.p. relation \(\mathcal R\) has the transport identity
\[
 \int\sum_{y\sim x} f(x,y)\,d\mu(x)=\int\sum_{y\sim x} f(y,x)\,d\mu(x)
 \quad(f\ge0).                                                     \tag{C1}
\]
Split by the first enumerated word realizing a pair and change variables on each partial bijection. The converse follows by testing those graphs. A graphing \(D\) uses arcs inside classes. Its **displayed cost** is \(c(D)=\int d^+\,d\mu=\int d^-\,d\mu\). Its weak relation allows inverse steps. An orbit equivalence is a measure isomorphism carrying classes onto classes almost everywhere. A directed equivalence can also preserve the preorder \(x\leadsto y\) of positive paths with the diagonal adjoined, or an additive cocycle on pairs. For a cocycle constraint specify allowed labels. Requiring positive real generator labels excludes cycles since their labels would sum to zero.

Define \(c_{\rm dir,q}(\mathcal R)\) as the infimum of the displayed costs of free weak generators. For a preorder require exactly its directed reachability, and for a subpresentation restrict to subsets of the given arcs. The empty infimum is \(+\infty\). We say minimum when attained. A directed treeing is an orientation of a measurable generator with underlying undirected tree on each class. Treeability for a preorder requires such a generator with the prescribed reachability. For unrestricted weak generation
\[
                  c_{\rm dir,q}(\mathcal R)=c(\mathcal R).           \tag{C2}
\]
Here the right side takes the infimum of the sums of domain measures of arbitrary generating partial bijections. Delete loops and repetitions, retain one undirected copy per pair and orient by increasing code. Cost cannot increase by (C1), and this orientation is acyclic. Conversely partition directed arcs by first words, giving that sum exactly. This also proves equivalence of weak directed and ordinary treeability.

On a finite class of size \(s\), a tree minimizes weak cost at \(1-1/s\), since one edge merges at most two components. For the full strong preorder the minimum is zero at \(s=1\), infinite for \(2\le s<g\), and one otherwise. Each vertex needs an exit and a Hamilton cycle attains the last bound. More generally collapse mutual reachability. In a finite preorder the exact edge count is the sum of these internal unnormalized minima plus **one per cover pair** in the quotient poset. A path between equivalent points cannot leave that block. A cover cannot factor through a third block, and descending through intermediate points expresses every comparison by covers. Conversely the chosen internal generators and one edge per cover suffice. This gives a directed treeing on each weak class exactly when all blocks are singletons and the cover graph is a forest. In a partial order with finite intervals the same cover proof works for the cost integral. On the positive line with steps \(1,\ldots,d\) only unit steps are needed. For the positive basis of a free group each step is a cover by uniqueness of reduced words.

### Exact cost under substitution

Let the base carry \(\nu\), with ordered nonempty finite fibers of uniformly bounded sizes \(n_i\). Put \(Z=\int n_i\,d\nu\). The p.m.p. lift uses \(d\nu(i)/Z\) on each copy, as one checks by splitting a partial map by copy indices and base words. Its displayed cost is
\[
 c(D)=Z^{-1}\int\left(e(H_i)+n_i\sum_{i\to j}n_j\right)d\nu(i).       \tag{C3}
\]
Let \(U\) consist of nonisolated base sites, \(J=U^c\), and \(b_i\) count weak components of \(H_i\). Write \(C_\nu(U)\) for weak cost on \(U\) integrated against **unrenormalized** measure. Then
\[
 Zc_{\rm dir,q}(\mathcal R_D)
 = C_\nu(U)+\int_U(n_i-1)d\nu+\int_J(n_i-b_i)d\nu .                   \tag{C4}
\]
Over \(U\) all copies of a point are weakly equivalent by passing through a neighbor. Join them as stars over the first copy, then use a generator on that section. Conversely in any generator select at each point off the section one edge decreasing undirected distance to it, breaking ties by enumeration. Their cost equals the off-section mass by (C1). Each resulting tree has one terminal copy, since distances decrease and the endpoints of each selected edge have the same terminal. Collapse to those terminals. All remaining edges project to pairs generating on the section. Split by the words to both terminals and the generating word of the edge. On each piece both terminal maps from initial points are injective partial measure isomorphisms. Discarding repeats gives projected cost at most the remaining cost. Over \(J\) apply the finite tree count. This proves (C4) and also preserves treeability over \(U\) in both directions, since contracting connected subtrees of a tree gives a tree.

For the positive preorder a nonsingleton strong base block lifts to one strong block of summed size. At a singleton block retain the internal strong blocks. Between cells in distinct blocks comparison is the strict base comparison. Lift paths with arbitrary endpoint copies, observing that a path leaving and returning to a singleton block is impossible. Thus the finite cover-pair rule computes positive cost too. On \(I(N,d)\) with \(d\ge1,\ N>qd\) the three costs are \(1-1/N,1,d\). For a cyclic lift of order \(LN\) replace \(N\) by \(LN\). On the infinite line both minima are one by the tree proof below.

### Priced generators and scores

For a finite allowed graph give each arc an indeterminate \(t_{xy}\), putting zero at forbidden entries. For trees directed *to* \(r\) take the principal cofactor deleting \(r\) of
\[
 L=\operatorname{diag}(A_t{\bf1})-A_t,\qquad
 (A_t)_{ii}=H_i^t,\quad
 (A_t)_{ij}=[i\to j]\,(t_{xy})_{x\in H_i,y\in H_j}\quad(i\ne j).         \tag{C5}
\]
Here \(H_i^t\) uses internal variables. Multilinearity in the surviving rows chooses one exit per nonroot with row \(e_x-e_y\) restricted off the root. A circuit gives dependence by summing rows. Otherwise ordering by distance yields triangular determinant one. Thus the least monomial price (sum of edge prices with exponents) is the minimum, with an empty polynomial of price infinity. Transpose adjacency first for the opposite direction. At unit edge variables with all displayed arcs allowed, set \(K_i=L(H_i)+(\sum_{i\to j}n_j)1,\ K'_i=K_i+\operatorname{diag}z_i\). Then
\[
 \det(L+\operatorname{diag}z)
 =\prod_i\det K'_i\ \det(1-B\operatorname{diag}({\bf1}^t(K'_i)^{-1}{\bf1})).
                                                                      \tag{C6}
\]
Write the matrix on the left as \(\bigoplus K'_i-PBP^t\) with membership matrix \(P\). Eliminate either diagonal block in the bordered matrix with rows of blocks \((\bigoplus K'_i,P)\) and \((BP^t,1)\) over rational functions. The coefficient of \(z_r\) alone is (C5) at unit prices. For minimum strong generators at nonnegative prices **inside a free allowed graph**, multiply the two rooted tree polynomials and replace each positive exponent in each monomial by one before pricing. Every strong generator contains both trees by shortest paths to and from \(r\), and their union is strong. Apply separately in strong blocks and choose cheapest allowed edges per poset cover. If the entire menu may contain short cycles, instead discard union monomials whose supports contain a forbidden cycle before minimizing. Necessity still holds by taking both trees inside an admissible generator. Conversely a surviving union is itself admissible, and different blocks cannot form a cycle. The same deletion expansion with additional diagonal root variables counts forests, because choosing a root variable removes that row and column and every remaining exit path must end at one of the selected roots.

The cycle-generating defect on a connected component is \(e-s+1\). Each edge outside a spanning tree gives a signed circuit with its own private coordinate. Subtract those coordinates and prune leaves to prove spanning. For a substitution the total is \(e(D)-\sum n_i+b(D)\), with \(e(D)\) given by (C3) in counts and \(b(D)\) one per nontrivial weak base component plus \(\sum_J b_i\). The minimum extra edge count for strong generation above an arborescence is the minimum union size from (C5) minus \(s-1\).

For nonnegative tail and head prices \(p,w\), the score-cost is
\[
 \mathcal C_q(D;p,w)=\int p(x)\left(w(x)+q\sum_{x\to y}w(y)\right)d\mu(x).
                                                                    \tag{C7}
\]
Use counting measure for finite totals. Minimizing on allowed generators defines weighted cost. The diagonal is fixed and the arc price is \(q p_xw_y\) times the tail integration weight. For finite weak generation use a minimum undirected spanning tree per class with cheapest permitted orientation per edge, by deleting circuit edges of nonnegative price. The positive version is (C5) and the cover rule. With arbitrary vertex probabilities \(\lambda_x\) use \(\lambda_x p_x\) as tail prices. Substitution adds to the internal costs \(q\sum_{i\to j}P_iW_j\), with \(P_i=\sum_{x\in H_i}\lambda_x p_x,\ W_i=\sum_{x\in H_i}w_x\). Integrate the same fiber formula using counting sums and \(d\nu/Z\) in (C3). For the displayed graph, pulled-back prices on an \(L\)-sheeted cover multiply counting cost by \(L\), preserving the average by the outgoing bijections. On an aperiodic shift \(T\) with steps \(1,\ldots,d\) the mixed term is \(q\sum_{j=1}^d\int p(w\circ T^j)\). The positive-order minimum keeps just \(j=1\).

### Finite tests for measured costs

Here is a variational formula even for actions with stabilizers. It specifies exactly what data about an action are used. Fix a bounded-degree generating presentation \(D\) with finitely many partial labels (in particular a finite Schreier list). For weak cost assign to each unordered pair in the relation a symmetric price \(0\le l\le L\), taking \(l=1\) for ordinary cost. In the weighted version require the same price for either orientation. For \(r\ge1\) choose any simple undirected subgraph \(F\) of the radius-\(r\) power of \(D\), with each choice given by a union of cylinders on a finite initial segment of the binary code at the starting point for each signed word of length at most \(r\). Take the union of these proposals, suppress loops and duplicates. Put
\[
 J_r(F)=\frac12\int\sum_{y\sim_F x}l(x,y)\,d\mu(x)
 +\int\sum_{x\to_D y} l(x,y)[d_F(x,y)>r]\,d\mu(x).
 \qquad
 c_l(\mathcal R)=\inf_{r,F} J_r(F).                                  \tag{C8}
\]
Here \(y\sim_F x\) denotes adjacency and \(c_l\) is the infimal weak arc cost, with no diagonal term. Increasing the code length allows arbitrary finite precision. For a positive subpresentation of \(D\) use only its original arcs in \(F\), omit the factor \(1/2\), sum over selected exits, use directed distance and allow asymmetric prices, including bounded prices of (C7). This gives the infimal cost for preserving the original preorder inside \(D\).

Indeed repair each missed comparison by inserting its original edge. This costs at most the second term. Orient by code in the weak case, and in the positive case use freeness of the entire menu \(D\). Conversely take any generating competitor of finite integrated price. Truncate it to pairs at distance at most \(r\) in \(D\), using weak distance for the weak problem. The repair cost at horizon \(r\) tends to zero by bounded convergence because each required comparison has a finite realizing path in the competitor. For fixed \(r\), assign each selected edge to the first realizing word, choosing one direction in the weak problem. Its domain is approximable in measure by finite unions of code cylinders. Indeed the sets approximable this way form a sigma algebra by complementation and truncating countable unions in finite measure, and the code is chosen from a countable generating family. The cost error tends to zero by bounded prices. Every change in the horizon test lies within a bounded radius in \(D\) of a changed proposal, of vanishing measure by (C1). This proves (C8) and its directed version. No claim that weak asymmetric prices can be symmetrized without checking the resulting cycles is needed.

## D. Dimension, treeings and the price of unfilled circuits

### The trace used here

On each class take a Hilbert space with orthonormal basis of vertices, arcs, or cells with finitely or countably many labels anchored at each vertex. Use measurable operators constant under changing the class root. Trace of a positive operator is the integral of the sum of diagonal entries anchored at the root. Changing anchors preserves trace by (C1). Dimension is trace of the orthogonal projection. For bounded \(T\) between these spaces, (C1) on squared entries gives \({\rm tr}(T^*T)={\rm tr}(TT^*)\). Its polar partial isometry is measurable by approximating it strongly with \(T(T^*T+\epsilon)^{-1/2}\). Thus
\[
 \dim\overline{\operatorname{im} T}=\dim(\ker T)^\perp=:\operatorname{rk}T.
                                                                    \tag{D1}
\]
Dimensions add for orthogonal sums and increase to that of the closed union by monotone convergence on diagonals. Zero dimension forces zero projection almost surely by positivity and saturation. Intersecting a subspace with a kernel costs at most the rank, by restriction of the operator. Use orthogonal difference for a Hilbert quotient. An enumerated countable list gives measurable closed span by Gram–Schmidt on each rooted enumeration. The resulting projection is independent of that enumeration. In finite components trace divides ordinary ranks by class size and averages by class mass.

### A relation invariant in degree one

For a finite-cost generating list \(F\) let \(\mathcal Z_f(F)\) be the closed span of all finitely supported signed circuits of its underlying graph, allowing parallel edge labels. Put
\[
 b_0=\int |[x]|^{-1}d\mu(x),\qquad
 b_1^{\mathcal R}=c(F)-1+b_0-\dim\mathcal Z_f(F),\qquad 1/\infty=0.   \tag{D2}
\]
To prove independence add another finite-cost generating list \(G\), keeping separate copies. Exhaust its edges by those among the first \(k\) partial bijections realized by one of the first \(k\) words of \(F^{\pm1}\), giving sublists \(G_k\). Replace each added edge by the first such signed path. This gives a bounded map \(P_k\) on edge spaces, since each word uses boundedly many steps and each fixed partial word maps starting points injectively. Columns and rows have bounded absolute sums, so Cauchy–Schwarz proves boundedness. The finite circuit space after addition is the closed sum of the old one and the graph of \(u\mapsto-P_ku\) over the new coordinates. Replace edges in a finite closed walk to obtain an old signed circulation, spanned by finite circuits by the spanning forest argument on its support. Conversely every replacement difference is a finite circulation. After orthogonal projection off the old space this graph is still a bounded graph over all added coordinates, so (D1) gives dimension increase exactly \(c(G_k)\). Every finite circuit occurs in the exhaustion on its class. Pass to the limit, then interchange \(F,G\). This proves independence and hence orbit invariance.

For bounded degree signed incidence \(\partial\) has adjoint kernel the square-summable class constants, of dimension \(b_0\). Thus \(b_1^{\mathcal R}\) is the dimension of \(\ker\partial\ominus\mathcal Z_f\). For general finite cost nonnegativity follows by exhausting \(F\) by finite sublists. Their \(b_0\)'s decrease to \(b_0\) by growing components and the finite circuits exhaust. Therefore
\[
 c_{\rm dir,q}(\mathcal R)-1\ \ge\ b_1^{\mathcal R}-b_0.              \tag{D3}
\]
A treeing realizes equality. A finite-cost presentation realizes equality in the corresponding displayed bound exactly when it is a treeing, since a finite circuit gives a nonzero projection on its class. In particular a free p.m.p. action of the free group of positive finite rank \(r\) with positive basis has both costs \(r\), \(b_0=0,\ b_1^{\mathcal R}=r-1\). Reduced words give the tree. All paths of two edges from a fixed start have distinct endpoints for distinct words, with no shortcuts. Thus the GLMY forbidden middle deletion forces every chain of degree at least two to be zero, and there are no higher flags or returns. Both directed theories give \(0,r-1,0,\ldots\). Nonfree Schreier actions need their actual stabilizers. Sending every basis element to one infinite order free shift gives, after suppressing duplicates, the line of cost one.

For a displayed bounded-degree graph \(D\), let \(r_2\) be the rank of the degree-two boundary in either directed theory. Its image lies in \(\mathcal Z_f\). For flags this follows by finite triangles, for paths by splitting by ordered endpoints into triangles and differences between two-step paths, since only the sum of middle coefficients must vanish when the shortcut is absent. Truncation by endpoint pairs gives density. Consequently
\[
 \begin{aligned}
 c(D)-1 &=\beta_1^{(2)}(D)-\beta_0^{(2)}(D)+r_2,\\
 \beta_1^{(2)}(D)&=b_1^{\mathcal R}+\dim\mathcal Z_f(D)-r_2 .
 \end{aligned}                                                       \tag{D4}
\]
This identifies the correction if one attempts to use the orbit minimum on the left. On a cycle of length \(s\ge g\) it would fail by \(1/s\). An infinite example consists of a directed line with a private directed \(g\)-cycle attached at each vertex, sharing just that vertex. Realize it over an aperiodic p.m.p. shift with \(g\) copies per site. Breaking each cycle gives a weak tree of cost one. There are no two-step alternatives or shortcuts, by unique exits off the line and the two distinct branches on it. Thus both first numbers are \(1/g\), the displayed excess. On a long finite cyclic line the same argument retains the finite \(b_0\) correction.

In the one-exit case each component contains at most one directed cycle, since following the exit makes the eventual cycle identical across an edge whenever it exists. Each finite undirected circuit must use every exit on it, hence is directed. Its normalized circuit rank is the mass of cyclic vertices weighted by inverse period, at most \(1/g\), sharp exactly for a union of \(g\)-cycles almost surely. There are no two-step differences or shortcuts. This is a sharp cutoff-dependent version of (D4).

### Amenable Schreier actions

Suppose a countable group admits finite nonempty sets \(F\) with \(|Fs\triangle F|/|F|\) arbitrarily small simultaneously for the finitely many generators \(s\) used by a p.m.p. left action. This is the right Følner convention. The simple graph of a finite generating list, with loops deleted, may have stabilizers. When the resulting graph is \(\mathrm{QFree}(q)\),
\[
 c_{\rm dir,q}(\mathcal R)=1-b_0,\qquad b_1^{\mathcal R}=0,\qquad
 \beta_k^{(2)}(D)=\lim_j\int
   \frac{b_k(D[P_j(x)])}{|P_j(x)|}\,d\mu(x).                          \tag{D5}
\]
Here \(P_j\) are measurable partitions into finite pieces within classes with crossing edge mass tending to zero. The formula applies to both directed complexes and to the direct sum of fixed-budget return complexes below. It is an exact finite-section rule for arbitrary stabilizers. The example after (D4) already warns that the underlying relation alone cannot determine the displayed homology.

Use the set of tickets \((y,a)\) at \(x\) with \(1\le a\le\#\{f\in F:fx=y\}\). Adjacent ticket sets differ by at most \(|F\triangle Fs|\) places in symmetric difference, by cancelling matching group elements. Assign priorities independently on any such union by coloring potential centers so distinct centers in a union have distinct colors. The conflict relation lies in a finite list of translates from \(F(\{1\}\cup S\cup S^{-1})F^{-1}\) and their inverses for generator set \(S\). Take the shortest prefix of the binary code distinguishing a site from all its distinct listed neighbors, including the length in its color. Use one independent continuous priority per color and ticket index. The least ticket disagrees with probability at most the difference size divided by \(|F|\). Deterministic choices achieve integrated crossing cost tending to zero by expectation. Grouping equal selected centers gives pieces of at most \(|F|\) sites lying in \(F^{-1}y\). Select a forest spanning each induced component and retain all crossings. This still generates and costs at most \(1-b_0\) plus crossing cost since cutting increases \(b_0\). Apply (D3).

Deleting crossings affects a fixed bounded-radius matrix only within that radius of their endpoints. This mass tends to zero by (C1) and bounded degree. Embed the two matrices in common local lists with zero padding. Their difference has rank bounded by the dimension of affected columns, tending to zero. The rank triangle inequality follows from containment of image in the sum of images and (D1) applied to addition. Apply this to the integral matrices in (T1) below and average finite ranks by (C1). This proves (D5). For a free action one may instead take the induced graphs on finite left Følner sets (inverses of right Følner sets). Compress a local matrix to columns there keeping all rows. The space of supported kernel vectors has dimension at most the trace of the compressed global kernel projection by projection order. Restrictions of global kernel vectors have dimension at least that trace since the compression is a positive contraction. They solve all equations farther than the propagation radius from the boundary. The two systems differ by at most a constant times the fixed-radius boundary size in equations. The trace is the number of sites times the root trace by translation invariance. Changing to the induced graph costs only boundary rows and columns. Dividing by volume proves the claim also for periodic finite decorations by counting whole cells.

## T. Approximation through changing path kernels

### Local integral matrices

Use complex Hilbert chains and alternating deletion. The **directed flag** list in degree \(k\) consists of ordered \((k+1)\)-tuples with every earlier vertex pointing to every later vertex. Its boundary is ordinary deletion. For **regular GLMY paths** take as ambient words all vertex sequences modulo the span of words with an adjacent repeat. This is a chain quotient since deleting either copy of a repeated pair gives cancelling terms and other deletions retain a repetition. Two successive deletions cancel in opposite orders. The allowed list \(A_k\) consists of directed walks of \(k\) steps. Let \(F_k\) be *full* deletion on this list, retaining all regular output faces, and \(J_k\) the rows indexed by faces outside the allowed list. Take \(F_0=J_0=0\). Use \(\Omega_k=\ker J_k\) in the allowed space. Its boundary lands in \(\Omega_{k-1}\) by the square-zero identity. This works also for flags with \(J=0\). The Hilbert homology uses the kernel modulo the **closed** image, equivalently the intersection of the outgoing kernel with the kernel of the incoming adjoint by orthogonal decomposition. Writing \(a_k^{\rm raw}\) for allowed list density gives
\[
 \beta_k^{(2)}
 = a_k^{\rm raw}-\operatorname{rk}F_k-\operatorname{rk}F_{k+1}
                         +\operatorname{rk}J_{k+1}.                   \tag{T1}
\]
In fact the outgoing kernel on \(\Omega_k\) is exactly \(\ker F_k\). The restricted incoming rank is \(\dim\ker J_{k+1}-\dim\ker F_{k+1}\) by (D1). This proves (T1) even without closed range. The raw lists and the three integer matrices are bounded in size per site, propagation and operator norm at fixed degree and degree bound. For example a forbidden transition comes from one deleted middle letter with boundedly many possible insertions. Remaining row bounds follow by reinserting an endpoint or an intermediate neighbor. For norms use Cauchy–Schwarz with the absolute row and column sums. We have avoided approximating the generally nonlocal orthogonal projection onto \(\Omega_k\).

For any such graphing, including a nonfree action of a free group with its Schreier generators, (T1) has a formula purely in finite word statistics. For each matrix \(T\) therein choose an integer \(K>\|T\|^2\) by the row and column bound. Then
\[
 \operatorname{rk} T
 =\lim_{m\to\infty}{\rm tr}\big(1-(1-T^*T/K)^m\big).                 \tag{T1a}
\]
The scalar polynomials increase from zero to the indicator of the positive spectrum on \([0,K]\), so the spectral theorem and monotone convergence prove this identity. Each trace counts a bounded-radius expression in the marks and in equalities of endpoints of words. In the Schreier case two endpoints at \(x\) agree precisely when their word difference belongs to the stabilizer of \(x\). Thus (C8) for cost and (T1a) for all directed ranks give exact formulas also where neither a free action nor an approximating tower has been specified. In (C8) the measurable choice on the action is part of the data.

**Theorem T (local Lück formula).** For finite bounded-degree graphs \(D_j\) whose uniform-root balls converge in law to those of a p.m.p. graphing \(D\), for every fixed \(k\)
\[
 \lim_j\frac{b_k(D_j)}{|D_j|}=\beta_k^{(2)}(D)                       \tag{T2}
\]
in both theories. The same holds for any local lists with uniformly bounded integral boundary matrices as above. The root law alone suffices for the right side. In particular this applies to nested regular or Schreier covers of every fixed interval or fixed substitution, without a normality or trivial intersection requirement. The limit is the measured limit of the actual rooted lifts.

**Proof.** For each matrix \(T\) in (T1) use \(L=T^*T\), with spectrum in \([0,K]\), \(K\ge2\), list density at most \(C\). The trace measures \(\rho_j\) divide multiplicities by vertex count. Traces of powers converge to the root trace moments because every fixed diagonal entry is a finite-radius rule. This implies convergence against continuous functions. Indeed after rescaling to \([0,1]\), the mean of \(f(B/m)\) for binomial \(B\) with \(m\) trials of parameter \(t\) is polynomial in \(t\) and converges uniformly to \(f(t)\) by uniform continuity and variance at most \(1/(4m)\). The product of positive finite eigenvalues is an integer at least one, the absolute lowest nonzero coefficient of the characteristic polynomial, also for empty product. Thus
\[
 \rho_j((0,\epsilon])\le\frac{C\log K}{|\log\epsilon|},\quad 0<\epsilon<1.
                                                                      \tag{T3}
\]
Apply continuous cutoffs rising to the indicator of \((0,\epsilon)\) to pass the bound to the limit and enlarge \(\epsilon\) slightly for the closed endpoint. A continuous tent equal to one at zero and zero from \(\epsilon\) onwards now approximates the zero atom uniformly. This proves rank convergence and (T1) gives (T2).

For a chain of finite covers choose a compatible uniform root at all levels, lifting uniformly at each step. For nonconstant sheet counts on disconnected bases require consistency of the laws, or impose local convergence as in the theorem. A word of signed edge moves from the base, lifted from this root, has a unique endpoint whenever defined. Equality of two endpoints decreases along the chain. For each radius there are finitely many such comparisons including those testing the induced edges, so the ball stabilizes almost surely. The inverse limit carries the p.m.p. action of lifting each base edge between its two cylinders by compatible bijections, preserving their measures by uniformity. Its orbit graph has precisely those limiting balls. No assertion that the limit is always the universal tree enters the proof. For bounded-degree undirected girth tending to infinity the limit *is* a tree, with no higher chains by the two-step argument. Thus for a connected base of order \(n\) and size \(e\) with infinite tree limit the common answer is \(\beta_1^{(2)}=e/n-1\), all other degrees zero. For the tight interval this is \(d-1\). The cyclic lift in (H8) gives zero instead for the bare interval. To see that tree towers are available, choose a spanning tree in the base and give the remaining undirected edges distinct free letters with inverse labels on reversal. Every nonempty reduced closed walk has a nonempty freely reduced label after tree moves are ignored. Otherwise a consecutive inverse pair would have an intervening closed tree walk, forcing a backtrack or immediate cancellation. A walk entirely in a tree also backtracks. On the finite ball of reduced words of radius \(m\), right multiplication by each letter where defined is a partial bijection. Complete to a permutation by pairing unused domain and range points. Every nonempty reduced word of length at most \(m\) moves the identity. Use the group generated by the tuples of those permutations through level \(m\) as sheets, acting by regular multiplication with the edge labels. The projections give nested connected regular covers, since tree edges connect each sheet and the remaining labels generate the group. Short reduced closed walks cannot close on any sheet. This completes the construction. \(\square\)

### Decay and a determinant calculation

For a nonnegative operator \(L\) write \(F_L(t)={\rm tr}\,1_{(0,t]}(L)\) and \(\log\det' L=\int_{(0,\infty)}\log t\,d\rho(t)\), omitting the kernel. For an arbitrary differential use \(\log\det' T=\tfrac12\log\det'(T^*T)\). We use the Laplacian exponent \(\liminf_{t\downarrow0}\log F_L(t)/\log t\), infinite for a gap. The singular-value Novikov–Shubin convention doubles it.

For the integral matrices of (T3) the limit has \(\log\det' L\ge\limsup_j\log\det' L_j\ge0\). Indeed replace \(\log t\) on the positive axis by \(\log\max(t,\epsilon)\), subtracting the zero atom times \(\log\epsilon\). Use atom convergence, then monotone convergence of the negative part. Equality of determinant limits follows if \(\int_{(0,\epsilon]}|\log t|\,d\rho_j\) tends uniformly to zero. The logarithmic bound alone does not justify this step.

For the common vertex Laplacian \(L=\partial\partial^*\) there is the stronger uniform estimate
\[
                      F_L(t)\le 4\sqrt t.                             \tag{T4}
\]
Fix a vertex \(x\), let \(P=1_{(0,t]}(L)\), \(p=P_{xx}>0\), \(u=P\delta_x\). Then \(\|u\|^2=p,\ u(x)=p\), and the sum of squared differences along edges is at most \(tp\). At distance \(\le p/(4t)\), path Cauchy–Schwarz gives \(\Re u\ge p/2\). This ball cannot be an entire finite component by orthogonality to constants. It therefore contains at least \(p/(4t)\) sites, also in infinite components. Hence \(p\ge p^3/(16t)\). Integrate to prove (T4). Integration of \(-\log s=-\log\epsilon+\int_s^\epsilon dt/t\) gives a uniform tail at most \(4\sqrt\epsilon(|\log\epsilon|+2)\), proving determinant convergence. In the two-term incidence complex the positive Laplacians agree off zero by the polar isometry, so the alternating half-sum \(\frac12\sum_k(-1)^{k+1}k\log\det'\Delta_k\) is \(\frac12\log\det' L\). We use this reduced torsion convention for this complex only.

An exact joint cutoff bound occurs for an invertible p.m.p. shift used as the sole generator, with no periods \(1,\ldots,q\) almost surely and no deletion of steps. Let \(p_s\) denote mass at exact period \(s\) and \(p_\infty\) the rest. With \(D_0=1-U\) for the orbit shift on vertex chains, one has
\[
 \begin{split}
 \beta_0^{(2)}=\beta_1^{(2)}&=\sum_{s\ge g}p_s/s,\qquad
 \log\det' D_0=\sum_{s\ge g}p_s\log s/s\le (1-p_\infty)\log g/g,\\
 F_{D_0^*D_0}(t)&=p_\infty\,\frac{2}{\pi}\arcsin(\sqrt t/2)
  +\sum_{s\ge g}\frac{2p_s}{s}
       \left\lfloor\frac{s}{\pi}\arcsin(\sqrt t/2)\right\rfloor ,
                     \qquad 0<t<4 .                                  \tag{T5}
 \end{split}
\]
On a cycle use the orthogonal vectors of successive powers of each \(s\)-th root of unity. The positive eigenvalues are \(4\sin^2(\pi j/s)\), \(1\le j<s\). Multiplying \(|1-\zeta|\) over nontrivial roots gives \(s\) by evaluating \((z^s-1)/(z-1)\) at one. On the line use long cycles by (T2)–(T4), or pass to the uniform angle integral by Riemann sums. This proves (T5), including the zero logarithmic determinant on the infinite part. The function \(\log s/s\) decreases strictly for \(s\ge3\) by differentiation, giving equality exactly when all finite periods with positive mass equal \(g\). At fixed positive finite-period mass the orbit cost is \(1-\beta_0^{(2)}\), obtained by breaking finite cycles and retaining infinite lines. In particular the exponent \(1/2\) in (T4) is optimal for every cutoff. Freeness also removes the first \(q\) positive powers from the permutation trace since \({\rm tr}\,U^j=\sum_{s\mid j}p_s\).

For \(I(N,d)\) the vertex eigenvalues are \(4\sum_{a=1}^d\sin^2(\pi aj/N)\) by the same basis. At fixed \(d\) the limiting counting function is uniform angular measure of the corresponding sublevel set, since a nonconstant trigonometric polynomial takes any fixed value at finitely many points (clear denominators in the unit-circle variable). The sole zero modulo one is zero and the symbol divided by the squared distance to the nearest integer tends to \(4\pi^2\sum a^2\). Thus \(F(t)\sim\sqrt t/(\pi\sqrt{\sum a^2})\) by squeezing in a neighborhood of zero. The log determinant is the integral of the log symbol by (T4). These calculations locate both the cutoff-dependent finite defects and the obstruction to improving the decay exponent just from directed girth.


## H. Substitution at the level of measured chain complexes

The finite path calculation below uses the marked runs of [Pillar 1, §§4–5](../astra_datg1_glmy_path_homology_and_directed_hodge_allq/report.md). The flag windows extend the independent-fiber calculation of [Pillar 58, §3](../astra_datg58_directed_rep_stability_fi_modules_config_spaces_allq/report.md). We give the arguments because in the measured setting the normalization, the place where a trace is taken and the localization of a harmonic vector all matter.

### The trace and the two substitution laws

Let \(B\) be a bounded-degree p.m.p. oriented base with law \(\mu\). Give each vertex \(i\) a measurably assigned nonempty finite oriented graph \(H_i\) of uniformly bounded size \(h_i\), with its vertices numbered. The substitution \(X=B[H_i]\) keeps the internal edges and uses every possible edge from \(H_i\) to \(H_j\) over \(i\to j\). A directed cycle using a cross edge compresses to a nonempty closed base walk. Every base cycle lifts by arbitrary choices of representatives. Thus the cutoff is preserved exactly if it holds on the base and on every fiber, modulo invariant null sets in the measured case.

Set
\[
 \bar h=\int h_i\,d\mu(i),\qquad
 \int_X f\,d\nu=\bar h^{-1}\int\sum_{x\in H_i} f(i,x)\,d\mu(i).
 \tag{H1}
\]
Mass transport for \(\nu\) follows by summing a transport over the two finite fibers before using mass transport for \(\mu\). This works even if a fiber over an isolated point splits into several components. In particular with a finite uniform base the result is uniform on \(X\). For the true tracial dimension, finite component probabilities are arbitrary but the vertex probabilities within each connected component must agree, by transport along a single edge.

Use \(T=P\) for regular path homology and \(T=F\) for directed flags. Write
\[
 \mathcal B_T(Y)=\sum_{k\ge0}\beta^{(2)}_{k,T}(Y)z^{k+1},\qquad
 R_i^T=\sum_{k\ge0}\big(b_{k,T}(H_i)-[k=0]\big)z^{k+1}.
 \tag{H2}
\]
Here \(b\) denotes unnormalized ordinary dimension. The grading counts vertices. Use ordinary homology for nonempty graphs and augmented homology for links and gaps, with the empty word in degree zero when allowed. The chain version of \(R_i^T\) uses ordinary fiber chains in vertex degrees at least two, the augmentation kernel in degree one and zero in degree zero. The augmentation sends all vertices to one. Splitting off one vertex vector of augmentation one proves (H2) for this chain version.

For a nonempty base flag \(S\), the link has faces \(U\) disjoint from \(S\) for which \(S\cup U\) is a flag. Order each support by its unique flag order, possible because opposite arcs are excluded. Write \(L_S\) for its augmented Betti series, so a link with just the empty face gives \(1\).

For paths define three complexes of free letters. In \(K_{ij}\) a free word \(u\) is admissible when \(i,u,j\) is a base walk. In \(P_j\) require only \(u,j\), and in \(S_i\) require only \(i,u\). The empty word is allowed in both outer complexes, and in \(K_{ij}\) exactly for \(i\to j\). Delete only free letters with alternating signs starting with \(+\). Keep the kernel of the forbidden-face equations, meaning that the total coefficient of each inadmissible result must vanish. The differential squares to zero on the ambient free words by paired cancellations, hence maps this kernel into the next kernel. We also use \(P_j,S_i,K_{ij}\) for the corresponding Betti series in free-letter degrees. All these anchored spaces have finite dimension in each degree, even on an infinite base.

**Theorem H.** The exact substitution laws are
\[
\begin{aligned}
 \bar h\,\mathcal B_F(X)
 &=\mathcal B_F(B)+
 \int\sum_{S:\,\mathrm{first}(S)=i} L_S\prod_{j\in S}R_j^F\,d\mu(i),\\
 \bar h\,\mathcal B_P(X)
 &=\mathcal B_P(B)+
 \int\sum_{t\ge1}\sum_{i_1=i,\ldots,i_t}
 P_{i_1}R_{i_1}^P
 \left(\prod_{a=1}^{t-1}K_{i_a i_{a+1}}R_{i_{a+1}}^P\right) S_{i_t}\,d\mu(i).
\end{aligned} \tag{H3}
\]
The sums are coefficientwise. For a uniform finite base, multiply both sides by \(|B|\) to recover the ordinary Betti series of \(X\). For example the second correction in ordinary units becomes \(P R(I-KR)^{-1}S\), with \(P\) a row, \(S\) a column and \(R\) diagonal. The inverse is a formal series since every mark contributes at least one vertex.

**Proof.** In a singleton fiber run split the vertex space orthogonally into the line of \(u_i=h_i^{-1}\sum_{x\in H_i}[x]\) and the augmentation kernel. Call a singleton in the first part neutral. The other part and every run of length at least two are marked. A word is uniquely divided into maximal consecutive fiber runs. The full permitted word space splits orthogonally according to those runs and their marks. The subspace with no marks is the base space with squared norms \(\prod h_i^{-1}\) over the letters of the base word.

For flags every visited fiber is a single run, since separated visits would require opposite base arcs. The visited indices form a flag. Fix the ordered support \(S\) of the marks. The remaining neutral runs form an arbitrary face of the link. Deleting a neutral run gives the link differential since \(u_i\) augments to one. Deleting a marked singleton vanishes by augmentation, and a longer marked run has its own fiber differential, landing in the augmentation kernel when two vertices become one. Thus this subcomplex is the tensor product of the reduced fiber complexes at the marks and the augmented link. To see the signs, move the neutral letters after the marked blocks, multiplying a word by \((-1)^e\) where \(e\) counts all pairs consisting of a neutral letter followed by a marked vertex. A deletion changes this parity by the number of crossed letters for the deleted vertex. This is exactly the sign change to the tensor differential.

For paths a forbidden regular face has precisely one illegal transition. If the two ends lie in the same fiber, the deletion occurred inside that run, since deletion of a whole intermediate singleton to join two copies of one fiber would require opposite base arcs. These equations impose the fiber path kernels on every run. A forbidden transition between distinct fibers can only arise by erasing a whole singleton run. The corresponding coefficient uses its augmentation, so only neutrals contribute. Expand the surviving singleton spaces in the same splitting. The marked sequence now stays fixed, and the illegal transition locates the unique gap, possibly one with zero surviving letters. Its equation is exactly the sum over legal insertions in that gap. Kernels imposed in individual tensor factors intersect in the tensor product of those kernels, as is seen by choosing a complementary basis in each factor. Legal faces preserve marks by the same augmentation calculation as for flags. Their signs count earlier vertices, giving the tensor differential in the order of the second line of (H3). For no marks the equations and differential in either theory are precisely the ordinary base ones, including zero boundary at a single vertex.

For each fixed marked sequence and degree the factor spaces are finite. In a tensor differential the mixed terms of \(dd^*+d^*d\) cancel by the signs, leaving the sum of the individual nonnegative Laplacians. Diagonalize each factor. The kernel is exactly the tensor product of the kernels in each degree tuple, summed over tuples. The trace of the resulting projection on the marked summand can be counted at its first mark. Indeed transport each diagonal contribution from its first letter's base point to the first mark, summing first over letters within fibers. The total at that mark is the ordinary rank just computed. This argument also works for a projection expressed in the orthogonal run splitting by embedding it back into the ambient words before taking diagonals. For fixed degree only boundedly many marked words per anchor can contribute. Their first and last marks are within a bounded distance, and all metrics are boundedly comparable there. For the unmarked summand the induced metric on the base is uniformly equivalent degree by degree to the usual one. The identity maps kernels and closures of images isomorphically between these norms. The induced bounded invertible map on reduced homology preserves trace dimension by its polar isometry. Finally (H1) divides both contributions by \(\bar h\). This proves (H3). \(\square\)

For any tower of bounded-degree bases with locally convergent finite decorations, the entire marked correction converges coefficientwise just by convergence of finite balls. For coefficient \(z^r\), one needs only words through length \(r+1\) for the incoming boundary. Every nonempty marked summand is therefore determined within radius \(r+2\) of its first mark. Only the unmarked term requires a global kernel approximation. This observation applies to covers obtained by copying each fiber over its lifts and making complete joins over the lifted arcs. General edge lifts may destroy the joins.

### Euler characteristics and nonuniform vertex measurements

If \(\sum_k\beta_{k,T}^{(2)}<\infty\), then \(\chi_T^{(2)}=-\mathcal B_T(-1)\). Thus (H3) also gives the Euler law by this substitution, with absolute convergence of the combined coefficient sum by nonnegativity before evaluation. This always applies to flags at bounded degree. For paths, without a summability assumption there is a finite identity for every \(l\). With \(a_k\) the chain dimension per vertex and \(r_k\) the dimension of the closed image of the \(k\)-boundary,
\[
 \sum_{k=0}^l(-1)^k\beta_{k,T}^{(2)}
 =\sum_{k=0}^l(-1)^k a_k-(-1)^l r_{l+1}.
 \tag{H4}
\]
It follows by cancellation from \(a_k=\beta_k^{(2)}+r_k+r_{k+1}\). The chain series itself obeys (H3) with chain dimensions in every factor, by the proof. There is no implicit evaluation of a divergent chain series.

Here is a finer formula for an arbitrary finite sampling law \(\lambda_{ix}=p_i\pi_i(x)\), allowing zero probabilities. Independently choose positive vertex weights \(\sigma_{ix}\) and give each word squared norm the product of inverse weights. Let \(M_i=\sum_x\sigma_{ix}\), \(a_{ix}=\sigma_{ix}/M_i\). For the tracial result nothing changes. To measure a harmonic projection at a sampled first vertex define
\[
 b_{k,T}(\lambda;\sigma)=
 \sum_{w:\,|w|=k+1}\lambda_{w_1}\,
       \langle e_w,\Pi_{k,T}e_w\rangle,
 \tag{H5}
\]
where \(e_w\) are *unit* word vectors and the harmonic projection is extended by zero off the chain space. Uniform sampling gives \(b_k/|X|\). An arbitrary first-vertex functional need not be a trace.

The exact weighted substitution rule is to replace the neutral vector by \(\sum_x a_{ix}[x]\) and use squared norm \(1/M_i\) at its base letter. In each summand of (H3), sum over factor degrees and basis words, replacing products of ranks by products of harmonic projection diagonals. At a marked first letter \((i,x)\) multiply by \(\lambda_{ix}\). At a neutral first letter \(i\) multiply by \(\sum_x a_{ix}\lambda_{ix}\). Use ordinary sums over all marked sequences and base words with **no** further normalization, and apply the same neutral rule to the unmarked term. Indeed the displayed neutral vector is perpendicular to the augmentation kernel and its normalized squared coordinates are \(a_{ix}\). The factor projection is a tensor product, so its diagonal multiplies. Summing the neutral coordinates gives one at every position except the sampled one. This proves (H5)'s substitution rule, including arbitrary heterogeneous conditional laws. Alternating its coefficients gives the corresponding sampled Euler sum whenever defined.

For an explicit diagonal check take a cycle of independent fibers, and a cross edge \(x\to y\) from \(i\) to \(j=i+1\). Put \(a=a_{ix}, b=a_{jy}\) and \(c_i=(M_iM_{i+1})^{-1}\). Its degree-one flag diagonal is
\[
 ab\frac{c_i}{\sum_l c_l}
 +(1-a)b\frac{M_{i-1}}{M_{i-1}+M_j}
 +a(1-b)\frac{M_{j+1}}{M_{j+1}+M_i}
 +(1-a)(1-b).
 \tag{H6}
\]
In order these are the base polygon, the two single marks and the pair of marks. The unmarked polygon has equal raw edge coefficients, hence normalized squared contributions proportional to \(c_i\). Each single mark has link two points. Its augmented harmonic line is their difference, giving the fractions in (H6) by the two squared norms. With both marks the link is empty except for its empty face. This accounts for every term. One independent check uses the incidence matrix \(D\) with one vertex row removed and diagonal edge metric \(W\). The graph is connected, so \(D\) has full row rank since a vertex potential constant on edges and zero at the omitted vertex is zero. There are no two-dimensional flags. Thus the harmonic projector is \(1-W^{-1}D^*(DW^{-1}D^*)^{-1}D\), which fixes the kernel of \(D\) and kills its weighted orthogonal complement.

### Periodic interval covers, including cyclic substitution

Let \(n>qd\), \(d\ge1\), let \(B=I(n,d)\) use clockwise steps \(1,\ldots,d\), and let \(X_m=I(mn,d)[H_{i\bmod n}]\) for \(m\ge1\). The steps cannot return in \(q\) moves. Reduction modulo \(n\) is bijective on each in-star and out-star, including the internal edges, and translation by \(n\) is regular on sheets. Put \(N=\sum_{i\bmod n}h_i\) and
\[
 U(z)=\sum_{i\bmod n}
 \left(z\prod_{j=0}^{d-1}R_{i+j}^F+
           \prod_{j=0}^{d}R_{i+j}^F\right).
 \tag{H7}
\]
Then the normalized answers, including the tight case \(n=qd+1\), are
\[
\begin{array}{c|cc|cc}
 &\mathcal B_P&\mathcal B_F&\chi_P^{(2)}&\chi_F^{(2)}\\ \hline
 X_m &(z+z^2)/(mN)&(z+z^2)/(mN)+U/N&0&-U(-1)/N\\
 \text{periodic line limit}&0&U/N&0&-U(-1)/N .
\end{array} \tag{H8}
\]
A p.m.p. realization of the second row is the line of decorated periods over any free p.m.p. integer shift, advancing the shift coordinate when crossing the period seam, using (H1). Its finite balls agree in law with those of \(X_m\) for sufficiently large \(m\) at every fixed radius.

**Proof.** First remove the fibers and work on the step graph of the integer line with finite-support chains. Every finite interval contracts by repeatedly sending its leftmost vertex to its successor, fixing the rest. This map \(f\) sends arcs to arcs or equalities. The prism
\[
 [v_0\ldots v_k]\longmapsto
 \sum_{j=0}^k(-1)^j[v_0,\ldots,v_j,fv_j,\ldots,fv_k]
\]
satisfies \(\partial P+P\partial=f_*-1\), since faces off the doubled slot cancel against the prisms of faces and successive seam terms telescope. Adjacent repetitions are zero. The prism carries allowed walks to allowed chains, so the identity preserves the path kernel. For flags all vertices lie in a window of span at most \(d\), and inserting the successor of the least remaining vertex preserves that condition. Thus the line has ordinary finite-support homology just one line in degree zero.

Translation by \(mn\) minus the identity is injective on finite chains. Its cokernel is exactly the cyclic chain complex. For flags, the first vertex determines the lifted ordered window up to period translation, since \(mn>2d\). For paths fix the start. A forbidden face is an interior merge of two steps, whose sum is at most \(2d<mn\). It has the same lifted jump in every term of the row. Hence the equations split by start with identical step coordinates upstairs and downstairs. Summing over translates gives the quotient map, and a finite sequence with zero sum is a difference of a finite sequence by partial summation. In homology the quotient in degree \(k\) is an extension of the kernel on degree \(k-1\) by the cokernel on degree \(k\). Indeed lift a quotient cycle and take the unique preimage of its boundary under the injective difference map. This gives a cycle whose class is in the kernel, and any such class lifts this way by taking a primitive of its difference. A zero class permits changing the lifted cycle by a difference to make it closed. Its ambiguity modulo lifted boundaries is exactly the difference of homology classes. Translation acts trivially on the one degree-zero line. This proves the base answer \(z+z^2\).

For a marked path the prefix anchored at the first mark lifts uniquely to steps ending at zero, by the same interior merge calculation. On \(r\) free letters append \(-1\) with sign \((-1)^r\), killing adjacent repeats. This shortens the last step to the anchor or repeats its predecessor. It takes the empty word to \([-1]\). On words of negative free letters modulo adjacent repeats, deletion of the inserted letter gives the identity and all other terms cancel in \(dP+Pd\). Thus it preserves the kernel and contracts the augmented prefix. This kills all marked path contributions.

For a marked flag, all vertices in the flag lie within \(d\) forward steps of its source and are ordered increasingly there. Any skipped point between the extreme marks is a cone point of the link, since every containing window includes it. The augmented cone contracts by inserting that point in order, with sign given by its insertion position and zero on faces already containing it. For \(l\) consecutive marks there are \(s=d+1-l\) spare places. A maximal link simplex uses \(a\) consecutive points on the left and \(s-a\) on the right for \(0\le a\le s\). All these positions are distinct as required since \(mn>2d\). For \(s=0\) the link series is \(1\), and for \(s=1\) it is \(z\). For \(s\ge2\) attach these simplices in increasing \(a\). Each new one intersects the earlier union in its face of \(s-1\) vertices shared with its predecessor. The quotient of the new augmented chains by the previous chains contracts by inserting any point of that intersection, since this simplex contraction preserves the intersection. Lifting a contracting primitive from the quotient makes every cycle homologous to one in the previous union, which is acyclic by induction. This proves (H7) and the finite row of (H8). The line row follows by bounded-degree kernel approximation, or by applying (H3) after approximating the undecorated line. \(\square\)

For example take a base cycle of length \(g\ge q+1\), with consecutive fibers a cycle of length \(s\ge q+1\) and an independent set of size \(h\ge2\), all others singleton. Here \(N=g+s+h-2\). The two nonzero reduced flag series are \(z^2\) and \((h-1)z\), so \(U=(h-1)z^2+hz^3\). The periodic limit has flag Betti numbers \((0,(h-1)/N,h/N,0,\ldots)\) and Euler characteristic \(1/N\), while all path Betti numbers vanish. Thus even the choice of chain complex is visible at positive density over a line of finite cells.


## R. First returns at fixed and moving levels

For precision, fix a root \(x\). Take a positive walk from \(x\) to itself with no internal visit to \(x\) and length at most \(L\). Use all nonempty subsequences of its interior word, keeping only regular words (no adjacent repeats), identifying equal words across all such walks. A word of \(k+1\) letters has degree \(k\). Use alternating deletion, killing adjacent repeats and setting the boundary of one letter to zero. This defines \(\mathcal R_x(L)\), since further deletion stays in the family and the two faces resolving an adjacent repeat cancel. It is the first-hit version of [Pillar 1, §9](../astra_datg1_glmy_path_homology_and_directed_hodge_allq/report.md). Allowing the realizing walks to revisit \(x\) but excluding \(x\) from the subsequences gives the ordinary distance-budget variant. They coincide at the first nonempty level \(g_x\), the shortest positive return length, since a repeated vertex could be cut out. Put \(g_x=\infty\) if there is no return and assign zero homology to an absent complex.

**Fixed-level approximation.** For either variant the reduced Hilbert-space homology of the direct sum over roots, using ordinary degree zero in each complex, has dimension per vertex
\[
 B_k(L)=\int b_k(\mathcal R_x(L))\,d\mu(x).
 \tag{R1}
\]
Indeed the boundary and harmonic projection are block diagonal in the root. The block trace is the ordinary integer rank. It is a bounded function of the radius-\(L\) ball for fixed \(L,k\) and degree bound, by finite enumeration of the walks. Thus local convergence in any bounded-degree regular or Schreier tower gives convergence of (R1). In particular \(B_0(q)=0\) is equivalent to almost sure cutoff freeness. A nonempty level has nonzero zeroth homology since the sum of coefficients kills all boundaries. A short cycle is detected at its vertices, and the saturation of a null set is null.

**Exact condition for moving the level.** Let \(Z_k(x)=b_k(\mathcal R_x(g_x))\), interpreted as zero at infinity. In any such approximating sequence with finite limiting expectation \(\int Z_k\,d\mu\),
\[
 \lim_j\int Z_k\,d\mu_j=\int Z_k\,d\mu
 \quad\Longleftrightarrow\quad
 \lim_{L\to\infty}\limsup_j
 \int_{L<g_x<\infty} Z_k\,d\mu_j=0 .
 \tag{R2}
\]
For fixed \(L\) the expectation restricted to \(g_x\le L\) converges by the finite-ball argument. Subtract it from the full expectation and then let \(L\) increase, using monotone convergence in the limit graphing. This proves both directions. If the limiting expectation is infinite, the truncated lower bounds already force divergence to infinity.

### Heterogeneous shortest returns in the periodic covers

Keep \(X_m\), \(N\), \(n\) and \(d\) of (H8). For a root in cell \(i\) compare its internal shortest length \(a=g_x(H_i)\) with the external shortest length
\[
 G=\left\lceil\frac{mn}{d}\right\rceil,\qquad K=G-1,\qquad C=Gd-mn+1.
\]
A mixed return uses at least \(G\) external steps plus an internal step. The first complex is therefore internal if \(a<G\), external if \(a>G\), and the disjoint union of the two if \(a=G\). Indeed a shortest external walk cannot meet its initial cell at an intermediate step. Betti numbers add in the tie case, including ordinary degree zero.

The external complex has \(b_0=1\) and only one possible positive Betti number,
\[
 b_{K-1}=\sum_{0\le s_1\le\cdots\le s_K<C}
 \prod_{j=1}^{K}\left(h_{i+jd-s_j}-[s_j=s_{j-1}]\right),
 \qquad s_0=0 ,
 \tag{R3}
\]
where fiber sizes have period \(n\). Averaging the preceding rule over the \(N\) roots of a single period gives every normalized moving-level Betti number. For unit fibers (R3) counts strictly increasing positive choices, hence \(\binom{C-1}{K}\), with the usual zero convention. At the tight base level this is \(\binom{d-1}{q}\).

**Proof.** Each shortest exterior walk has displacement \(mn\), since \(mn\le Gd<mn+d<2mn\). Write the increments as \(d\) minus nonnegative deficits totaling \(C-1<d\). The cumulative deficits through rank \(K\) are exactly the sequences in (R3), completed by the remaining deficit at the last step. Rank \(j\) uses position \(i+jd-s_j\) and any of its \(h_{i+jd-s_j}\) colors, numbered from zero. The rank intervals are disjoint even modulo \(mn\), since their width is less than \(d\) and all lie strictly inside one turn. The faces are all subsets of these colored facets.

Order the facets lexicographically by their pairs (cumulative deficit, color). The ranks \(J\) at which the deficit strictly increases or the color is positive form the least new face. Omitting one such rank allows decreasing its positive color, or replacing its increased deficit by the previous deficit and using color zero there. Either change yields an earlier facet containing the retained face, even with varying multiplicities. Conversely the first pair decreased by an earlier facet must be at one of those ranks, so it cannot retain the face \(J\). Except for the initial simplex, the relative chains of each attachment are precisely the faces containing \(J\), with deletions outside this class killed. If \(J\) is proper these chains contract by inserting any fixed rank outside it with the ordered sign. If \(J\) is full they have one generator in degree \(K-1\). Starting with zero reduced homology of a simplex, each full attachment adds a top class, since the new boundary bounds in the previous complex by vanishing of lower reduced homology. No old top class can be killed since there are no higher faces. Proper attachments change no homology, by lifting relative primitives to remove the newly added terms of cycles and of bounding chains. This induction uses \(K\ge2\). Counting choices giving the full rank set gives (R3). \(\square\)

Finally, at each fixed budget \(L\), once \(G>L\) all returns are internal, so (R1) equals the average of the fiber answers and already equals its periodic line limit. At the moving first birth, roots with finite internal return eventually use precisely that internal complex. Every other root contributes one to degree zero and possibly a class space in degree \(G-2\), which tends to infinity in degree. Consequently in any fixed positive degree the moving expectations converge to the line answer, while in degree zero the excess is exactly \(N^{-1}\sum_i|\{x\in H_i:g_x(H_i)=\infty\}|\) for all sufficiently large \(m\). Bare cycles have excess one. With \(d=1\) and all fibers independent triples the moving top rank is \(2^{mn-1}\) by (R3), even though every fixed-budget return group eventually vanishes.

## E. Labeled models and sofic entropy

### E.1. The probability law and the substitution

A directed constraint alone does not specify a measure entropy. Fix a countable group \(\Gamma\), a sofic approximation \(\Sigma=(\sigma_n:\Gamma\to\mathrm{Sym}(V_n))\), and a stationary law \(\nu\) of a process with alphabet \(K\). Write \(N=|V_n|\to\infty\). We use permutations with identity at the identity, asymptotically multiplicative on each pair of group elements and with different elements giving different images on a fraction tending to one. A name at \(u\) in a labeling \(x\) reads \(x(\sigma_n(g)u)\) at coordinate \(g\), with right translation of the indices in process space. Let \(P^F_x\) be its distribution over uniform \(u\) on finite windows \(F\ni e\). We use [Bowen's finite generating partition definition](https://arxiv.org/abs/0804.3582) in symbolic form. The coordinate partition generates because all its translates read the entire name. With \(\log 0=-\infty\),
\[
 \mathcal M_n(F,\epsilon)=\{x\in K^{V_n}:\|P^F_x-\nu_F\|_1<\epsilon\},\qquad
 h_\Sigma(\nu)=\inf_{F,\epsilon>0}\limsup_n N^{-1}\log|\mathcal M_n(F,\epsilon)|.
 \tag{E1}
\]
The alphabet \(K\) is always finite. The infimum ranges over finite \(F\) and positive tolerances. A set of positive generators defines directed source arcs. To impose a target \(D\) take \(\nu\) supported on names sending these arcs to arcs of \(D\). The models in (E1) can violate the constraint on a small fraction. For exact homomorphisms impose every arc separately. A factor observable is handled by reading the prescribed function of each finite window and counting **distinct outputs** if output entropy is wanted. When the function has memory, its output profiles can be computed from larger input windows on the multiplicatively correct sites. Model counts of lifted outputs need not count all output models.

**Theorem E1 (finite profiles).** Let \(D=B[H_i]\) be any finite heterogeneous substitution, \(K=\bigsqcup_i K_i\), with symbol activities \(a_{ib}\) for \(b\in K_i\). A probability weight has \(a_{ib}=\alpha_i\rho_i(b)\), with base law \(\alpha\) and conditional laws \(\rho_i\). Unit activities count labelings. Write \(S\) for a finite directed source and \(Z(S,D;a)\) for the sum of products of the activities under exact homomorphisms. Then
\[
 Z(S,D;a)=\sum_{y:V(S)\to V(B)\atop
     u\to v,\ y_u\ne y_v\ \Rightarrow\ y_u\to y_v}
      \prod_i Z(S[y^{-1}i],H_i;a_i).
 \tag{E2}
\]
The empty factor is one. In the probability case one may take \(\prod_i\alpha_i^{|y^{-1}i|}\) outside the product with conditional activities inside. For a substituted **source** \(S=C[J_j]\), define \(T_j(U)\) by counting internal maps \(J_j\to D\) of image exactly \(U\), with the same weights. Sum \(\prod_j T_j(U_j)\) over sets with \(U_j\times U_k\subseteq E(D)\) on every \(j\to k\) of \(C\).

Here is an exact version for simultaneous mixed profiles. At a fixed \(y\) form one polynomial per fiber by summing over its internal labelings. In each term multiply the site activities by the following monomial. For each center \(u\) attach the variable
\(z_{u,i,t}\), where \(t\) is the partial name on \(\{g\in F:y(\sigma_n(g)u)=i\}\), including the empty restriction. Multiply these polynomials and replace each product of variables at a center by \(z_{\cup_i t_i}\), extending this operation linearly. Denote the resulting polynomial by \(P_y\). To compute (E1), allow all \(y\) and all inner labelings. Exact constraints instead use (E2)'s restrictions. The weighted count at fixed \(y\) is
\[
 L_y=\sum_{\|m/N-\nu_F\|_1<\epsilon}[z^m]P_y,\qquad Z_n=\sum_y L_y .
 \tag{E3}
\]
One can change the coefficient filter for other profiles, including exact integer types. Keeping the centers until the assembly is essential because the partial names must be aligned.

For fixed nonnegative activities, bin positive \(L_y\) by \(k=\lfloor\log L_y\rfloor\). Write \(b_n(k)\) for the number in a bin. For each window and tolerance the exact exponential rate is
\[
 \limsup_n N^{-1}\log Z_n
 =\limsup_n\max_{k:b_n(k)>0}\frac{k+\log b_n(k)}{N}.
 \tag{E4}
\]
An empty maximum is \(-\infty\). Taking the infimum as in (E1) gives the general substitution law, with unit activities for entropy. For positive activities the weighted answer for the full profile limit is \(h_\Sigma(\nu)+\sum_b\nu_e(b)\log a_b\), since the single-site frequencies are within \(\epsilon\) in \(\ell^1\). Zero activities in (E3) explicitly forbid their symbols.

**Proof.** With the base labels fixed, a crossing edge places a condition only on the base. Edges within each block see exactly its induced source graph. This proves (E2), and complete joins give the source version. Every product term in (E3) selects one full assignment, with exponents equal to its joint pattern counts after assembly. For (E4) each positive lift sum is at least the smallest positive activity to power \(N\) and at most \((|K|\max a)^N\). Thus there are \(O(N+1)\) bins, unless all sums vanish. The largest bin contribution in the displayed estimate bounds the total from below after exponentiation and bounds it from above up to \(e\) times the number of bins. This proves the formula also along subsequences with empty model spaces. \(\square\)

**Theorem E2 (independent lifts).** If a stationary base process \(Y\) of law \(\eta\) is decorated independently at the group sites conditional on its entire name, using \(\rho_{Y_g}\), then for the full symbol process \(X\)
\[
 h_\Sigma(X)=h_\Sigma(Y)+\sum_i\eta_e(i)H(\rho_i),
 \qquad H(p)=-\sum_b p_b\log p_b .
 \tag{E5}
\]
Here and below \(0\log 0=0\). This applies to every base homomorphism process into \(B\) because crossing edges accept all decorations. It applies in particular to free-group approximations whenever the specified process exists.

**Proof.** The entropy of a tuple is the sum along the coordinates of the conditional entropies by the product rule for probabilities. Conditioning reduces entropy by concavity of \(-t\log t\). For a positive reference distribution \(p\), \(H(s)+\sum s_b\log p_b\le0\) by \(\log t\le t-1\) on the support of \(s\). Thus entropy is bounded by the log of support size, and applying the same inequality to the uniform law on a type class against the product of its empirical marginal bounds the class by \(\exp(NH)\). Use the support of the marginal here. A full model projects to a base model. Its joint single-site type converges to \(\eta_e(i)\rho_i(b)\) as tolerances shrink. For fixed base labels there are at most \((N+1)^{|K|}\) such types and at most the product of the type bounds inside each fiber per type. Conditional entropy is continuous by subtraction of finite entropies. This gives the upper bound, including the case \(-\infty\).

Conversely start with any sufficiently accurate base model for a specified window. Independently decorate its sites. On centers without a collision of window sites the expected name frequencies are the independent extension of the empirical base frequencies, up to the omitted centers. Collisions have proportion \(o(1)\) by soficity. Each name indicator shares a variable with at most \(|F|^2\) centers, by invertibility of the permutations. Each empirical frequency has variance at most \(|F|^2/N\). Hence for each desired tolerance, choosing smaller base tolerance, the full model event has probability tending to one uniformly in that base model. Its sampled labelings have negative log probability per site arbitrarily close to the second term of (E5) by single-site frequencies and bounded logs on positive conditional supports. A set of probability at least half therefore gives at least half the exponential of that rate minus an arbitrarily small rate error, for each base labeling. Sum, take limsup and shrink tolerances. \(\square\)

### E.2. Cyclic approximations and arbitrary internal runs

Take \(\Gamma=\mathbb Z\) modeled by the cyclic shift on \(N\to\infty\) sites, along any subsequence. For every stationary finite-alphabet process,
\[
 h_\Sigma(X)=\lim_{m\to\infty}H(X_1^m)/m=\inf_m H(X_1^m)/m.
 \tag{E6}
\]
Indeed block entropies are subadditive by the chain rule and stationarity. Splitting into blocks of fixed length and a bounded remainder proves the limit formula. For the upper bound in (E1), put the uniform law on the good cyclic words for a window of \(m\) consecutive sites. It is rotation invariant. Its \(m\)-block law differs from the desired one by at most the tolerance, by convexity. Bound its total entropy by the sum over disjoint \(m\)-blocks plus the bounded remainder, then use continuity. For the lower bound, fix a test window inside an interval of length \(s\). Independently concatenate blocks sampled from the law of \(X_1^m\) and use a fixed remainder. The fraction of sites with a test crossing a seam or the remainder is at most \(s/m+O(m/N)\). Each interior test has the desired distribution. Empirical averages over blocks concentrate by independence, since the block averages lie in \([0,1]\) and the variance of their average is at most the reciprocal of the number of blocks. The negative log probability per block likewise concentrates about \(H(X_1^m)\), having finite variance for fixed \(m\). The good typical words thus give rate at least \(H(X_1^m)/m\) up to arbitrary error, for sufficiently large fixed \(m\) and then large \(N\). Such intervals test all finite windows.

For positive symbol activities set \(P(X)=h_\Sigma(X)+\mathbb E\log a_{X_0}\). On a finite alphabet with a fixed finite list of forbidden consecutive words let \(T_m\) sum the products of activities on all internally legal words of length \(m\). Then
\[
 \max_{X\ \mathrm{stationary,\ legal}}P(X)=\lim_m m^{-1}\log T_m.
 \tag{E7}
\]
An empty class has value \(-\infty\). Splitting words proves submultiplicativity, hence the limit by the block argument above, with eventually zero sums if any length is impossible. For any law the entropy bound against the probability proportional to the activities gives the upper bound. Conversely sample a length-\(m\) word under that probability and rotate uniformly on a circle. This increases or preserves entropy by concavity, preserves total expected log weight, and violates the forbidden tests only within bounded distance of the seam. Pass to a subsequence on which every fixed window law converges by successive finite-dimensional compactness and diagonal selection. The consistent limits give a stationary legal law. For instance, subdivide the unit interval recursively according to the probabilities of successively larger centered cylinders and read the nested assignments from a uniform point, ignoring countably many endpoints. Bounding the rotated entropy by disjoint blocks of length \(k\) and a remainder gives in the limit \(H(X_1^k)/k+\mathbb E\log a_{X_0}\ge\lim_m m^{-1}\log T_m\) for every \(k\). Apply (E6). This proves existence as well.

**Theorem E3 (relative pressure for substitutions).** Let the base projection \(Y\) on the line have a prescribed stationary law allowing holds and changes along \(B\). Write \(c_i\) for the probability of a constant sequence \(i\), and \(r_i(\ell)\) for the probability that a maximal finite run of \(i\) of length \(\ell\) starts at zero. Let \(W_i(\ell)\) sum the products of symbol activities on \(\ell\)-vertex directed walks in \(H_i\), and \(p_i=\lim_\ell\ell^{-1}\log W_i(\ell)\). For the ordinary nearest-neighbor source, over all stationary homomorphism lifts into \(B[H_i]\),
\[
 \max_{X\mapsto Y} P(X)
 =h_\Sigma(Y)+\sum_i c_i p_i+\sum_{i,\ell}r_i(\ell)\log W_i(\ell).
 \tag{E8}
\]
Zero multipliers omit the term. A positive multiplier on an impossibility gives \(-\infty\). On a finite cycle, a projected word with a change has weighted lift sum exactly the product of its run sums, cutting at a change. The constant word instead has the sum on closed words with the closing edge imposed.

**Proof.** By stationarity the event that a semi-infinite run starts at a given site has probability zero, since its translates are disjoint. The same holds for an end. Hence \(\sum_{i,\ell}\ell r_i(\ell)=1-\sum_i c_i\) by counting the run covering zero. Positive run sums have logarithms bounded in absolute value by a constant times length, so the finite-run series converges absolutely when feasible. A finite mixture of stationary processes has entropy rate the mixture of their rates, by conditioning on the component index at a cost at most the entropy of the index per block. Separate out the constants and use (E7) on each, normalizing the remaining process if it has positive mass.

In a length-\(m\) projected block, each run strictly between its ends contributes at most \(\log W_i(\ell)\) to conditional entropy plus expected log weight, by the product probability bound and subadditivity. The portions touching the two ends cost at most a constant times their lengths in absolute value. Their expected lengths divided by \(m\) tend to zero since, by stationarity, each is bounded by the minimum of \(m\) and a fixed almost surely finite run length in distribution. The expected number of interior runs of each fixed type divided by \(m\) tends to \(r_i(\ell)\) for the normalized process and is bounded by this probability. Sum using the absolute bound and apply (E6) to both block entropies in the conditional entropy. To attain the bound, independently sample each finite run with probability proportional to its weight given the full base. One independent uniform variable at each run start suffices. This prescription commutes with translation and every change allows arbitrary endpoints. Given just the projected block, all its interior runs still have those independent laws, so the conditional entropy is at least their sum. The same negligible boundary estimate gives equality. A forbidden positive-probability run cannot be lifted, and the finite-cycle assertion follows directly from (E2). \(\square\)

### E.3. Tight intervals, powers and two moving towers

**Theorem E4 (window sums and exact closure).** Let \(I(N,r)\) have steps \(1,\ldots,r\) on \(\mathbb Z/N\). For \(N\ge qr+1,\ M\ge qd+1,\ r,d\ge1\), both source and target are \(q\)-free by displacement. Taking multiples of the respective tight orders gives their cyclic covers. Let \(A_{N,M}\) count homomorphisms \(I(N,r)\to I(M,d)\). Then
\[
 A_{N,M}=M\#\{(s_j)_{j\bmod N}:s_j\in[1,d]\cap\mathbb Z,\
 \sum_{a=0}^{r-1}s_{j+a}\le d\ (\forall j),\quad \sum_j s_j\equiv0\pmod M\}.
 \tag{E9}
\]
For \(r\le d\), let \(U_n\) count length-\(n\) increment words in which every consecutive segment of length \(k\le r\) has sum at most \(d-r+k\). Put \(U_0=1\). Define \(\lambda_{r,d}\) by
\[
 U_n^{1/(n+r)}\le\lambda_{r,d}=\lim_{j\to\infty} U_j^{1/j}
     =\inf_{j\ge1}U_j^{1/j}\le U_n^{1/n}\qquad(n\ge1).
 \tag{E10}
\]
Equivalently use states consisting of \(r-1\) positive integers of sum at most \(d-1\), with the empty state for \(r=1\). Append any positive \(s\) keeping the total at most \(d\), drop the first entry, and give the transition weight \(z^s\). Add weights on coincident transitions to form \(T(z)\). Then \(U_n\) for \(n\ge r-1\) is the sum of the entries of \(T(1)^{n-r+1}\), and
\[
 A_{N,M}= M [z^0]\operatorname{tr}(T(z)^N)\quad\text{in }\mathbb Z[z]/(z^M-1).
 \tag{E11}
\]
These are finite integer calculations. When \(r=1\), \(\lambda_{1,d}=d\). When \(d=r+1\), \(\lambda\) is the unique real root greater than one of \(x^r=x^{r-1}+1\).

For fixed target the comparison is as follows. The last column maximizes (E1) over stationary laws supported on the homomorphism constraint for the infinite source with steps \(1,\ldots,r\).

| Range | Exact cyclic count or growth | Maximum Bowen entropy |
|---|---|---|
| \(r<d\) | \(\lim_{N\to\infty}N^{-1}\log A_{N,M}=\log\lambda_{r,d}\) | \(\log\lambda_{r,d}\) |
| \(r=d\) | \(M\mathbf1_{M\mid N}\) | \(0\) |
| \(r>d\) | \(0\) | \(-\infty\) |

For \(r<d\) even the exact **vertex-surjective** homomorphisms in every shrinking-profile calculation (E1) give the same entropy as unrestricted approximate models of any prescribed legal stationary law, in the order of limits of (E1). Surjectivity here refers to the finite labeling. A factor map of shift systems would require additional data.

**Proof.** From the first-step edges read the unique positive increments in \([1,d]\) modulo \(M\). If a partial sum up to length \(k-1\) is at most \(d\), the next is at most \(2d<M\), hence cannot wrap to satisfy the \(k\)-step constraint. Induction gives the window inequalities. Positivity proves the converse and closure imposes the displayed congruence. There are \(M\) choices of origin. In a cyclic word each shorter segment extends to a full window, giving exactly the shorter bounds in (E10). The same holds in a linear word of length at least \(r\). The transition presentation now follows, with each cyclic sequence having unique preceding states even for the empty state. Submultiplicativity gives the infimum limit. Any two counted words concatenate legally with \(r\) ones between them, since the excess over one in each segment is bounded by \(d-r\). Repeating independent length-\(n\) choices with separators gives the other side of (E10). At \(d=r+1\), twos must be spaced at least \(r\) apart and no larger symbol occurs. Thus \(U_n=U_{n-1}+U_{n-r}\) for \(n\ge r\) by the last symbol. There is exactly one root above one because \(x^{r-1}(x-1)\) increases from zero to infinity there. Divide the recurrence by the corresponding power of the root. The new terms are convex combinations and stay between positive initial bounds.

For \(r\le d\) the number of internally legal length-\(n\) vertex words for \(n\ge r+1\) is \(M U_{n-1}\). Hence (E7) gives the maximum. At \(r=d\) the increments are forced to be one. At \(r>d\) even a single full window is impossible. For \(r<d\), any two endpoints can be bridged by increments of any prescribed length
\[
 L\ge L_0=M+(M+2)r .
 \tag{E12}
\]
Use ones apart from optional twos at positions \(M+r+jr\) for \(0\le j<M\), numbering from one. Choose the number of twos in \(0,\ldots,M-1\) to achieve the required displacement. This leaves at least \(r\) ones at both boundaries, visits every target symbol and places at most one two in a window. Appending such a bridge to a legal increment word of length \(N-L_0\ge r\) gives a closed word. Consequently
\[
 M U_{N-L_0}\le A_{N,M}\le M U_N.
 \tag{E13}
\]
For prescribed laws repeat the independent block proof of (E6), using legal blocks of \(m\ge r+1\) vertices and one bridge of \(L_0\) increments from each last vertex to the next first vertex. Each unit costs \(m+L_0-1\) sites. Put the bounded remainder in the last bridge. The sampled blocks remain readable at fixed locations, so the construction is injective on block lists. The proportion lost to bridges and seams for any fixed test becomes arbitrarily small for large \(m\). The entropy lower bound before passing \(m\to\infty\) is \(H(X_1^m)/(m+L_0-1)\) up to arbitrary error. The reverse inequality holds by inclusion. \(\square\)

Two consequences distinguish the normalizations. At \(r=d\), taking \(N_j=(qd+1)(s+1)^j\) and \(M=s(qd+1)\) with \(s\ge2\) gives no exact models at any level although the stationary uniform phase law has entropy zero. At \(r<d\), (E13) still gives rate \(\log\lambda_{r,d}\) for moving targets \(M=o(N)\) at fixed \(r,d\). For \(r=1<d\), take \(N_j=(q+1)(qd+1)2^j\) and \(M_j=dN_j\). The only admissible total is \(dN_j\), forcing every step to be \(d\). Thus \(A_{N_j,M_j}=M_j\) has exponential rate zero while the fixed-target rate is \(\log d\). Both are exact finite-model calculations. A growing alphabet does not specify a single stationary process in (E1).

## W. Two cost and projection tests for the weighted inequality

### The game and equality

On a finite graph let \(\Delta\) be the probability simplex. Define
\[
 v_q(D)=\max_{w\in\Delta}\min_x (Mw)_x
       =\min_{p\in\Delta}\max_y (M^t p)_y.                             \tag{W1}
\]
To see the equality, if the convex hull of the rows misses the box of vectors bounded above by \(t\), minimize squared distance between the hull and the box. A minimizing pair exists by clipping each hull point to the box. Their difference towards the hull is nonnegative and nonzero. Differentiate along each segment in the hull to see that this normal, divided by its coordinate sum, is a column law giving all rows strictly more than \(t\). The reverse bound follows by pairing. Compactness gives attainment. Thus a row law \(p\) with \(M^tp\le{\bf1}\) proves weighted CH, including the literal consequence \(n\ge 1+q\min d^+\) by uniform \(w\). We call such a law a packet. A sink alone gives one. A nonnegative \(w\) with \(Mw\ge{\bf1}\) is called a cover. By scaling, the minimum cover mass and maximum packing mass under \(M^tp\le{\bf1},p\ge0\) both equal \(1/v_q\), since the diagonal makes the value positive.

We will produce specified packets positive precisely on \(S\). Write \(L=M^tp,\ T=\{y:L_y=1\}\). The full equality rule for either test is
\[
 v_q=1\ \Longleftrightarrow\
 \exists w\in\Delta_T:\ M_{S,T}w={\bf1},\quad M_{S^c,T}w\ge{\bf1}.
                                                                      \tag{W2}
\]
Necessity follows by pairing an optimizer with the packet. Sufficiency follows from (W1). If every exterior column is slack then \(T\subseteq S\), so the only candidate on \(S\) is \(M_{SS}^{-1}{\bf1}\), since every principal determinant is one modulo \(q\). Check its signs, support and the exterior rows. Its mass is automatically one when supported on \(T\) by pairing. We call equality **positive** when an optimal column law is strictly positive at all vertices. In this case every column must bind. If \(S=V\), positive equality forces unique optimal laws on both sides by invertibility, and it suffices to check full binding and \(M^{-1}{\bf1}>0\). The tests below give additional combinatorial rigidity. For \(S\ne V\) we give the corresponding explicit positive test too.

### Test A. Arborescences with one extra exit

Take any induced strong set \(S\) of order \(s>1\), allowing exits from \(S\) in the original graph. Use **internal** degrees \(d_x=d_S^+(x)\). Let \(\mathcal U\) consist of all choices of one internal exit per site giving exactly one directed cycle \(C_F\). All other edges form trees feeding it, and \(|C_F|\ge g\). Define
\[
 h_x=\#\{F:x\in C_F\},\qquad
 T_A=\sum_F\sum_{x\in C_F}1/d_x,\qquad
 B=\frac{\sum_F|C_F|}{T_A},\qquad z_x=(q+1/d_x)h_x/T_A .
                                                                      \tag{W3}
\]
Set \(m=(1+qB)/s\) and \(V_A=s^{-1}\sum_{x\in S}(z_x-m)^2\). A sufficient condition is
\[
 m+\sqrt{(s-1)V_A}\le1,\qquad
 q\sum_{x\in S\cap I(y)}h_x/d_x\le T_A\quad(y\notin S).                \tag{W4}
\]
The first test uses two moments on the core and the total cost of the extra exits. Its square root can always be removed by checking \(m\le1\) before squaring. In particular the permitted variance is exactly \((1-m)^2/(s-1)\) for this moment bound.

**Proof.** Write \(t_x\) for the count of spanning trees directed to \(x\) in \(S\). These counts are positive by choosing exits decreasing distance to the root. Deleting the unique cycle edge leaving \(x\), or the unique cycle edge entering \(x\), respectively gives
\[
 h_x=d_xt_x=\sum_{u\in I(x)\cap S}t_u,\qquad T_A=\sum_x t_x .
                                                                      \tag{W5}
\]
In reverse, adding any chosen exit to the root of its tree makes a unique cycle through that root and its chosen successor. This proves both bijections. Thus \(p_x=t_x/T_A\) on \(S\), zero elsewhere, is a probability and its interior loads are the \(z_x\). Their mean is \(m\), since \(B=\sum_xp_xd_x\). For any \(s\) numbers of mean \(m\), the other \(s-1\) deviations sum to minus the selected deviation. Cauchy–Schwarz bounds the selected positive deviation by \(\sqrt{(s-1)V_A}\), sharply when all other values agree. This proves (W4) sufficient including the exterior. A binding interior column requires either constant loads or a single peak with all remaining loads equal. In the latter case any optimizer at equality uses only this peak among the interior sites by (W2).

In fact the cycle version has the exact reserve identity
\[
 T_A(1-z_y)=
 \sum_{F:y\notin C_F}\sum_{x\in C_F}d_x^{-1}
 +\sum_{F:y\in C_F}\left(\sum_{x\in C_F\setminus\{y\}}d_x^{-1}-q\right).
                                                                      \tag{W6}
\]
Each deficit has at least \(q\) other terms before subtracting \(q\). This follows by splitting (W3) and gives a less restrictive, pointwise variant. The moment test (W4) is the one compared below. In computations one can also derive the normalized tree law solely from the balance equations in (W5). For any second solution divide its coordinates by the positive tree counts. Each resulting ratio is a weighted mean of predecessor ratios, so its maximum propagates to all sites by strength. Normalization fixes the common ratio. When (W4) holds, positive equality is equivalent to
\[
 (1+qd_x)t_x=T_A\quad(x\in S),\quad
 \text{all exterior bounds binding},\quad
 \exists w>0:\ M_{S,V}w={\bf1},\ M_{S^c,V}w\ge{\bf1}.                \tag{W7}
\]
Indeed the first relation is exactly \(m=1,\ V_A=0\) in view of (W5), and with full binding the equations force unit mass by pairing. This is a finite linear positivity check, reducing to the single inverse test when \(S=V\). For an Eulerian strong core all \(t_x\) agree. At a maximum of \(t\), (W5) forces all predecessors to share it, hence the whole core. In this case positive equality forces both degrees constant at \((s-1)/q\). Conversely on such a full graph the uniform laws work. \(\square\)

### Test B. The zero-dimensional projection after deleting shortcuts

Choose any nonempty induced set \(S\). In \(D[S]\) delete **simultaneously** every arc admitting a two-step alternative inside \(S\). Call the resulting graph \(K\), with weak components \(C_i\) of sizes \(n_i\), \(1\le i\le h\). The degree-zero harmonic projection \(P\) of \(K\) has diagonal \(1/n_i\) on \(C_i\), since it averages on each component. In particular its unnormalized trace is \(h\). Define
\[
 \begin{split}
 \xi_i&=e(D[C_i])-n_i+1,\quad
 b_i=(n_i-1+\xi_i)/n_i,\quad
 V_i=n_i^{-1}\sum_{y\in C_i}(|I(y)\cap C_i|-b_i)^2,\\
 f_{ji}&=\max_{y\in C_i}|I(y)\cap C_j|/n_j\quad(j\ne i).
 \end{split}                                                         \tag{W8}
\]
Here \(\xi_i\) is the exact excess over a spanning tree, and \(b_i\) is the displayed internal cost per vertex. The sufficient inequalities are
\[
 \frac{1+q(b_i+\sqrt{(n_i-1)V_i})}{n_i}
       +q\sum_{j\ne i} f_{ji}\le h,\qquad
 q\sum_j |I(y)\cap C_j|/n_j\le h\quad(y\notin S).                       \tag{W9}
\]
Crossing maxima can be taken separately even when achieved at different heads. The first bound can be evaluated from component excesses, indegree second moments and the cross maxima alone.

**Proof.** Extend \(P\) by zero. The total cost against a head \(y\), before division by \(h\), is
\[
 {\rm Tr}\left(P\big([y\in S]E_{yy}+q\operatorname{diag}{\bf1}_{I(y)}\big)P\right)
 = P_{yy}+q\sum_{x\in I(y)}P_{xx},                                    \tag{W10}
\]
where \(E_{yy}\) is the coordinate projection. Use \(P^2=P\) and interchange the finite sums. Bound the own component term by the deviation inequality used for (W4) and each other component by its largest hit fraction. Thus \(p_x=P_{xx}/h\) is a packet. Equality at a head requires all crossing maxima there and either constant own indegrees or the unique-peak pattern there. The assertion includes a singleton where the deviation is zero.

Positive equality is equivalent to the following simultaneous conditions.

1. All inequalities in (W9) bind, all \(V_i=0\), and for every \(j\ne i\) the fraction \(|I(y)\cap C_j|/n_j\) is constant on \(C_i\).
2. There exists \(w>0\) with \(M_{S,V}w={\bf1}\) and \(M_{S^c,V}w\ge{\bf1}\).

Indeed every head must attain every upper bound, forcing the maxima and the vanishing variances by averaging. Conversely these conditions imply full binding, unit mass and (W2). In particular positive equality with \(S=V\) forces the component partition to be equitable in incoming counts. Only the inverse sign check remains. If the outgoing counts to each part are constant on every part as well, the inverse sends constants on parts to constants on parts, because this subspace is invariant and the restriction injective. Thus positivity can then be checked in the \(h\)-dimensional quotient. \(\square\)

### Measurable normalization, rigidity and covers

There is a normalization issue in writing \(a_q\le1\) as the counterpart of (W1). In [Pillar 57, (3)](../astra_datg57_directed_borel_combinatorics_graphings_local_allq/report.md) the quantity is a **packing density**
\[
 a_q=\max\left\{\int p\,d\mu:p\ge0,\ M^*p\le1\right\}
     =\min\left\{\int w\,d\mu:w\ge0,\ Mw\ge1\right\}.                  \tag{W11}
\]
Always \(a_q\le1\) by the diagonal, with equality exactly for zero arc mass. On uniform finite graphs \(a_q=1/(n v_q)\), so the substantive bound is **\(a_q\ge 1/n\)**. At scale \(s>0\) the score form is \(a_q^{\rm score}(s)=1/(s a_q)\le1\). Specifying \(s\) is essential, since a normalized counting probability on an infinite orbit does not exist.

Here is a short proof of (W11). Clip both variables to \([0,1]\), since clipping a cover to one preserves each covered row. On the two boxes in real \(L^2(\mu)\) consider
\[
 H(p,w)=\int(p+w-pMw)\,d\mu .
\]
These boxes are weakly compact. Explicitly in the separable Hilbert space, successive subsequences make all coefficients on an orthonormal basis converge. Bessel's bound and finite approximants give weak convergence to the vector with those coefficients. Testing against indicators retains the box inequalities. On bounded sets the countable coefficients metrize this topology. The operator is bounded by degree and (C1), so \(H\) is separately weakly continuous affine. To interchange max-min, take \(t<\min_w\max_p H\). The open sets \(H(p,w)>t\) for fixed \(p\) cover the \(w\)-box. Take a finite subcover. Its vector of payoffs as \(w\) varies is compact convex and disjoint from the lower box at \(t\). Apply the closest-pair proof of (W1) to get a convex mixture of these \(p\)'s with \(\min_w H>t\). Taking \(t\) to the bound proves interchange, and the extrema exist by semicontinuity.

For fixed \(w\), the maximum is \(\int(w+(1-Mw)_+)\), the mass of a cover by the diagonal. For fixed \(p\), the minimum is \(\int(p-(M^*p-1)_+)\). Put \(l=M^*p\). Divide each \(p(x)\) by \(\max(1,\max_{y\in O(x)\cup\{x\}}l(y))\). This repairs all columns. The loss at \(x\) is at most \(\sum_y M_{xy}p(x)(1-1/l(y))_+\) with zero convention at zero, since a maximizing term suffices. Integrate using (C1) to bound total loss by \(\int(l-1)_+\). This proves (W11) by weak duality and supplies optimizers. The equality assertion at one follows since \(p=1\) then forces \(d^-=0\) almost surely. Positivity at bounded indegree follows from the constant packing \(1/(1+q\sup d^-)\).

The following forms transfer the two tests to p.m.p. graphings.

* On finite classes choose either certificate class by class. Choices can be made measurably by finite enumeration. This gives \(a_q\ge\int |[x]|^{-1}d\mu\) if the tests hold on all finite classes, by extending by zero elsewhere. On infinite classes an additional positive density can always be supplied by the constant bound. For summable probability laws on an infinite class the score infimum is zero since \(\sum_x(Mw)_x\le 1+q\sup d^-\). Thus the classwise score bound holds as well.
* More generally, for A take a measurable family of disjoint finite strong cores. Use \(f=t_x/T_A\) on each and zero elsewhere, computing (W3) separately. At a head in a core bound its own load by \(m+\sqrt{(s-1)V_A}\) and add \(q\sum f(x)\) over incoming tails from all other cores. Outside use just this latter sum. For B take a measurable candidate set with finite shortcut components and \(f=P_{xx}\). Use the left sides of (W9), allowing countably many components per class. Only finitely many enter each fixed finite component. Set \(f=0\) off the candidate set. In either construction, if the bounds are at most a fixed \(R>0\), then
\[
             1\ge a_q\ge \int f/R,\qquad
             a_q^{\rm score}(s)\le1\quad\text{if }s\int f\ge R.       \tag{W12}
\]
Indeed \(M^*f\le R\). For B the integral is the von Neumann dimension of the zero modes on the candidate set, for A it is the integral of reciprocal core order on their union by (C1). Equality at the lower bound holds exactly when there is a cover \(w\) binding on \(\{f>0\}\) and vanishing on \(\{M^*f<R\}\), by (W11) and the two nonnegative slack integrals. Positive equality requires and suffices that all bounds are attained with \(M^*f=R\) and a positive cover binding on \(\{f>0\}\). This includes the own-component and crossing rigidity above by equality in every intermediate estimate. For the score bound equality additionally requires \(s\int f=R\).
* On a p.m.p. lift of a finite graph of order \(n\) with uniform type masses and both neighbor bijections, one has exactly \(a_q=1/(nv_q)\). Pull back an optimal packing and cover. Their integrals agree by the type masses, and all constraints lift by the two bijections. In particular both tests give \(a_q^{\rm score}(n)\le1\) on infinite such lifts even if the pulled-back cores cease to be finite. On an \(L\)-sheeted finite lift \(v_q\) divides by \(L\). Positive equality at the base scale is equivalent to positive equality downstairs. For the reverse direction average a positive minimizing cover over types. For each base edge the lifted matching preserves measure by (C1), hence the averages are a positive cover of the same mean. This proves the equivalence.


## S. Strict separations at every cutoff

### A prime extension with forced support

A module is a vertex subset whose members have the same incidences in each direction with every outside vertex. A graph is prime when no proper module has size at least two. Call it two-sided irregular when neither degree sequence is constant, and nonnormal when \(AA^t\ne A^t A\).

Let \(S\) be strong, free, of order \(s>1\), with a positive probability \(p\) satisfying
\[
             M_Sp=M_S^tp={\bf1}.                                     \tag{S1}
\]
Make one additional vertex \(u_x\) per \(x\in S\), with no arcs between additional vertices and
\[
         I(u_x)=I_S(x),\qquad O(u_x)=\{x\}\cup O_S(x).                 \tag{S2}
\]
Write \(D(S)\) for the result. Project \(u_x\) to \(x\). Only \(u_x\to x\) projects to a hold, and no positive closed walk uses holds alone. Thus freeness persists. Every added point is reached from the core and returns to it, giving strength.

**Primality.** Two ordinary vertices \(x,y\) in a module consisting only of ordinary vertices force \(x\to y\) and \(y\to x\) by testing \(u_x,u_y\). Two extra vertices alone similarly force opposite arcs by testing their ordinary counterparts. For a mixed module write \(X\) for its ordinary part. For \(x\in X\), \(u_x\) cannot be outside since it points to \(x\) and misses every extra vertex in the module. Likewise \(z\to x\) in the core forces \(u_z\) inside. If \(X\) is proper, take an entering core edge \(z\to x\). The outside \(z\) receives from \(u_z\), hence must receive from \(x\), impossible. Thus \(X=S\), forcing the entire extension.

Writing \(d_x^\pm\) for core degrees, the ordinary vertex has degrees \((2d_x^+,2d_x^-+1)\) in out-in order and the extra vertex \((d_x^++1,d_x^-)\). In the families below \(d_x^+>1\) everywhere, proving two-sided irregularity. The sum of indegree minus outdegree over the core is \(s\), so some diagonal entries of \(A^tA\) and \(AA^t\) differ. Extending \(p\) by zero gives
\[
         (Mp)_{u_x}=1+(q-1)p_x,\qquad (M^tp)_{u_x}=1-p_x.             \tag{S3}
\]
Thus \(v_q=1\). The strict exterior slacks force every optimal row and column law to live on the core by pairing. All core constraints then bind against the displayed opposite law. Invertibility modulo \(q\) proves uniqueness. In particular **any successful choice of candidate set for either test must be exactly \(S\)** because its packet has full support there. The same argument shows that deleting any core edge strictly lowers \(v_q\), since a still successful maximizing input would be the old unique one and a binding row would drop.

### Two families

Let \(t\ge1\), \(a=qt+1,\ n=ga,\ b=gt+1\), so \(n=qb+1\). Define cores over the directed \(g\)-cycle as follows, in each case using both listed choices of cell at least once.
\[
\begin{array}{c|c|c|c}
 & H_i\text{ in }S=C_g[H_i] & |H_i| & p_x\ (x\in H_i)\\ \hline
 A & I(n,b)\ \text{or}\ C_g[I(a,t)] & n & 1/(gn)\\
 B & I(qt_i+1,t_i),\quad t_i\in\{t,t+1\} & n_i=qt_i+1 &1/(g n_i)
\end{array}                                                         \tag{S4}
\]
Repeated child notation uses identical graphs in every slot. The cores are free by displacement and substitution. They are strong by the complete joins. Each cell is regular in both directions at degree \((|H_i|-1)/q\), including the nested case since \(a+t=gt+1=b\). Thus internal scores and loads are \(1/g\), and the neighboring cell contributes \(q/g\), proving (S1). In both families the extensions have
\[
\begin{array}{c|cc|cc|ccc}
 &\text{A (W4)}&\text{B (W9)}& \text{uniform}&\text{signed dual}
 &\text{cyclic layers}&\text{local ranks}&\text{erasure}\\\hline
 D(S_A)&\text{yes}&\text{no}&\text{no}&\text{no}&\text{no}&\text{no}&\text{no}\\
 D(S_B)&\text{no}&\text{yes}&\text{no}&\text{no}&\text{no}&\text{no}&\text{no}
\end{array}                                                         \tag{S5}
\]
Increasing \(t\) gives infinitely many orders for each fixed \(q\). No comparison here restricts the competing tests to a preselected candidate subset unless their definitions prescribe one.

**Proof of the first two columns.** The A core is Eulerian of degree \(D=n+b\), with \(gn=qD+1\). Thus (W5) gives uniform tree law, \(m=1,V_A=0\), and (S3) gives the exterior bounds. For the B core an internal tree law must satisfy \(d_xt_x=\sum_{y\to x}t_y\). Summing over a cell cancels internal arcs and requires
\[
                  n_{i+1}p(H_i)=n_i p(H_{i-1}).
\]
The forced masses \(1/g\) violate this at a size change. Even (W6) cannot pass at every head.

For the projection test on an interval exactly the unit steps survive. A larger step splits, and a unit step cannot split since two increments total between two and \(2d<N\). In either substitution every cross edge admits an alternative via an internal successor in the departing cell. An internal arc cannot acquire a two-step alternative through another cell, since this would require opposite base edges. Thus on the A core the shortcut components have both orders \(n\) and \(a\), making the normalized diagonal nonuniform, impossible by uniqueness. On the B core the components are the \(g\) cells. In (W8) \(b_i=t_i,\ V_i=0\) and the only nonzero crossing maximum is one from the preceding cell. The left side is \(1+q=g\), with the exterior inequalities strict by (S3). This proves the two strict directions.

**Uniform, equilibrium and tracial comparisons.** Uniqueness excludes every full-support row law on the original graph, including uniform and every stationary law of a full-support transition rule. Indeed a zero in a stationary law propagates to all predecessors, contradicting mass one. A nonnegative signed specialization \(y=M^{-t}{\bf1}\) of total at least one from Pillar 14 §5.1 would normalize to the unique law, with constant column load, contradicting (S3). There are no proper terminal strong components. A cycle of length \(g\) in the core becomes one of length \(g+1\) by replacing a step into \(x\) by the detour through \(u_x\). Cyclic layers require the number of layers to divide both lengths. This rules out the \(h>q/2\) grading of Pillar 14 Theorem 8 and the critical-state grading of Proposition 7.

Even Theorem 9 there, with disjoint representative blocks, fails. Its hypotheses require \(h\ge2,\ h+\sum b_i\le q\le2h-1\), with nonnegative integral distances to the representatives at most \(b_i\) in layer \(i\). Hence one layer has bound zero. Every successor of a representative in the previous layer must itself be a representative in this layer, and there are no edges between these successors because their exits must go to the following layer. But every ordinary row has \(u_z,z\) among its successors for any core successor \(z\), and every extra row \(u_x\) has \(x,z\) for \(x\to z\). Each pair spans an edge.

There is an exact limit to a requested comparison with “\(C^*\)/Brown tests.” In Pillar 14 Proposition 6 free defect probabilities range over the entire simplex. At the finite path level this is seen by starting paths with any prescribed nonnegative unit seed and assigning a factor \(z\) per step. For \(0<z<1/(1+\max d^+)\) the total is finite by geometric comparison. In the reversed convention one may use the maximum of both degrees. Normalizing all path weights and then conditioning on length zero recovers the seed. The resulting defect ratios in that proposition are exactly \((M^tp)_y\). A successful packet cannot fail this unrestricted test. Likewise the determinant and Brown bounds of §§7–9 there are estimates on all qualifying operators, not a packet construction on arbitrary nonregular graphs. The weighted implication of the collision test (34) there assumes two-sided regularity, absent here. There is no strict separation from a true universal inequality or an equivalent formulation. In particular we make no assertion that the **literal** collision bound fails for every regular subgraph.

**Local rank and erasure.** For any candidate tails \(T\) join two in a conflict graph \(H\) if they share a successor. The rank criterion of Pillar 57 asks for
\(\sum_{x\in T}\min(1,k/(1+\deg_H x))>qk\) for an integer \(k\ge1\). Under a uniform ordering this sum is the expected number with fewer than \(k\) earlier neighbors, by uniform relative rank. At each target its predecessors form a clique, so at most \(k\) survive. Some order would have at least \(qk+1\) survivors and their uniform law would be a packet, by charging at most one more for the diagonal. This is impossible for B. For A the survivors must be exactly \(S\). Their size gives \(k\le D\) and their internal indegrees give \(k\ge D\). The last member of \(S\) in the order conflicts with every other tail in its cell through the next cell, and with every tail of the next cell through that tail's internal successor. Thus at least \(2n-1\ge n+b=D\) earlier neighbors prevent survival. This excludes all subsets and ranks.

The erasure test there starts with internal indegree at most one on the chosen candidate set, and its packet is supported there. Such a set cannot contain the entire core. The shortest-cycle spacing test would yield a uniform cycle packet. Indeed a shortest cycle is chordless, its internal loads are at most \(g\) before division by length, and spacing at least \(q\) bounds the external hit count by length divided by \(q\), also for a single hit. In B the forced law is nonuniform, and in A a chordless cycle cannot contain the entire core. This proves (S5). \(\square\)


## B. Orbit and homology blindness, with exact recovery

### A common presentation up to a change of internal orientation

Fix \(k\ge1\), an even \(\ell\ge q+2\), and \(N\ge g\). For \(0\le j\le k\) let \(H_j\) be the disjoint union of \(k\) polygons of length \(\ell\). Direct \(k-j\) cyclically and orient the other \(j\) from even to odd positions. Write \(h=k\ell\), and put
\[
               D_{j,m}= C_{mN}[H_j]\qquad (m\ge1).                  \tag{B1}
\]
Use the same underlying vertices and edges for all \(j\). These are strong by the external joins, and free by projection and the two permitted internal orientations. Projection of the outer index modulo \(N\) gives regular cyclic covers. For nested towers take any increasing divisibility chain of \(m\)'s tending to infinity. The periodic line realization replaces the outer cycle by an aperiodic invertible p.m.p. shift with uniform finite fibers. For example the binary product shift is free on deleting the countable periodic words, each of measure zero by cylinder probabilities. The component relation is literally the same for all \(j\) on this space. All target copies in a neighboring layer are weakly available. Even the unoriented graphs are identical. On the finite levels the positive preorder is the full relation.

The displayed cost is \(h+1\) everywhere since every child has \(h\) edges. The finite weak cost is \(1-1/(mNh)\), the finite positive cost one, and the infinite weak cost one by (C4). The finite minimum excess above an in-arborescence for strong generation inside the displayed graph is one. In fact there is a Hamilton cycle using only cross edges. Visit every layer in order keeping the same copy label until the last step of a turn, then increase the label by one modulo \(h\). The cycle-space defect is \(mNh^2+1\) by (C3). All symmetric edge prices give identical weak subpresentation costs, because the underlying edges coincide.

There are no internal flag triangles, so the internal reduced flag series is \(R=(k-1)z+kz^2\). Each polygon has incidence rank \(\ell-1\) by the tree count. By (H7)–(H8) the entire ordinary series on a finite level and normalized series on the limit are
\[
\begin{array}{c|cc}
 & P & F\\ \hline
 \text{finite, before division by }mNh &z+z^2&z+z^2+mN(zR+R^2)\\
 \text{infinite, per vertex} &0&(zR+R^2)/h .
\end{array}                                                         \tag{B2}
\]
Hence both all-degree answers and Euler characteristics agree across \(j\), even when the common higher-dimensional flag contribution is nonzero. The construction concerns orbit equivalence with ordinary cost. A demand that *all marked* score-costs agree would determine the digraph by testing singleton prices in (C7).

### Exact separation

For a cyclic polygon the reciprocal value is \(\ell/g\) by uniform laws. For an alternating polygon every sink forces at least one unit on itself in a cover, and putting exactly one on each sink suffices, so its reciprocal is \(\ell/2\). The packing with unit mass on every sink gives the matching lower bound on cover mass. On disjoint unions minimum masses add by independent constraints. Thus
\[
 L_j=(k-j)\ell/g+j\ell/2,\qquad
 v_q(H_j)=L_j^{-1},\qquad
 v_q(D_{j,m})=\frac{q+L_j^{-1}}{mN},\qquad
 a_q(D_{j,\infty})=\frac1{h(q+L_j^{-1})}.                             \tag{B3}
\]
For the third identity, split equal total probability across outer layers and use an optimal child input within each layer. The next layer contributes \(q/(mN)\) and the internal minimum equals \(1/(mNL_j)\). Using optimal child row laws with the same layer masses gives the matching upper bound from the preceding layer. The last identity follows by the cover transfer in (W12), using the periodic line over the shift with an outer phase of length \(N\). Equivalently the identical layerwise laws apply on any aperiodic shift by direct integration. The unscaled values on finite towers tend to zero, while \(m v_q\) and the packing densities retain the strict differences.

Since \(g>2\), \(L_j\) increases strictly. In particular \(D^+=D_{0,1}\), \(D^-=D_{k,1}\) give the requested strict pair. A fraction \(j/(2k)\) of vertices have outdegree \(h\), the same fraction have outdegree \(h+2\), and the rest have outdegree \(h+1\). The indegree histogram is identical to this histogram. Thus differing \(j\)'s cannot be isomorphic or opposite, even as degree-marked p.m.p. presentations.

### Minimal recovery in two observation models

For the family with \(q,k,\ell,N,m\) fixed and the common observations above, one additional equivariant scalar
\[
 \mathcal V=\int(d^+-c(D))^2\,d\mu=j/k                             \tag{B4}
\]
recovers every value by (B3). This is a score-cost observable, since with probability integration (divide finite counting totals by the order) \(\mathcal C_q(D;d^+,1)=c(D)+q(\mathcal V+c(D)^2)\). Every successful additional statistic requires at least \(k+1\) distinct outputs by strictness in (B3). Equation (B4) has exactly that many, so the minimum fixed binary length is \(\lceil\log_2(k+1)\rceil\). In particular one bit is necessary and sufficient for the pair at any level. No degree statistic affine in the two degrees can do this after averaging, by (C1) and the common mean. Thus degree two is minimal among scalar averaged polynomials in those degrees. The assertion is relative to the family, with no general sufficiency claim for a variance.

There is also a general minimal **functional** datum if recovery must survive every additive head charge \(b\in\mathbb R^V\) on a labeled finite set. Record
\[
 K_D=\operatorname{conv}\{M_{x,\cdot}:x\in V\}+\mathbb R_+^V,\qquad
 v_D(b)=\min_{p\in\Delta}\max_y ((M^tp)_y+b_y).                      \tag{B5}
\]
The set is closed by compactness of the convex hull. Then \(v_D(b)\le t\) exactly when \(t{\bf1}-b\in K_D\). In particular the values at \(b=-u,t=0\) recover membership of every \(u\). This proves exact minimality under refinement of observations for this demand, since two data sets are indistinguishable for every charge exactly when their upper hulls agree. Relabeling merely permutes coordinates. For the single unperturbed number unrestricted joint encoding would allow storing the answer itself. The family lower bound (B4) specifies exactly which information loss was measured.


### Strengthening the blindness to identical positive reachability

The single substitution (B1) can retain different within-layer preorders on the infinite line. A second substitution removes even that distinction. Fix \(a\ge g,\ s=ah\), and put
\[
 K_j=C_a[H_j],\qquad Y_{j,m}=C_{mN}[K_j],\qquad
 V_j=(q+L_j^{-1})/a,\qquad
 v_q(Y_{j,m})=\frac{q+V_j}{mN},\quad
 a_q(Y_{j,\infty})=\frac{1}{s(q+V_j)}.                                \tag{B6}
\]
The last two identities follow by applying the layer-law argument of (B3) twice. Every \(K_j\) is strong and has a Hamilton cycle by the cross-edge construction after (B1). On the periodic line the reachability preorder is therefore exactly the same for all \(j\). Its equivalence blocks are the layers, totally ordered along each integer orbit. A positive generator needs at least \(s\) internal edges per block, since internal paths cannot leave and come back, and one edge between each consecutive pair by the cover condition. These requirements are attained by the Hamilton cycles and one chosen exit per layer. Thus the infinite positive cost is \(1+1/s\), even when restricted to displayed arcs. The finite positive cost stays one. The weak costs are \(1-1/(mNs)\) and one, and the displayed costs are \(s+h+1\) at every level. The underlying unoriented graph is fixed.

For (B2) replace \(h\) in the normalization by \(s\) and \(R\) by \(z^2+a(zR+R^2)\), the reduced series of the now connected child by (B2) itself. This proves equality of both entire Betti sequences also in (B6). Each degree in the earlier histogram increases by \(s\) with its relative frequency unchanged. The same variance recovers \(j\), and the same information lower bounds hold. This gives blindness even to the marked direction of reachability, provided one forgets which individual arcs implement it.


## Verification record and limits

The [standalone verifier](verify_astra_datg77.py) uses only standard-library integers, rational numbers and discrete data structures. From the repository root run

```bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg77_directed_orbit_equivalence_cost_gaboriau_l2_betti_allq/verify_astra_datg77.py
```

The final timed run returned **exit 0**, **zero warnings**, **14.96 seconds wall time** and **30,220 KiB peak RSS** under GNU time. The output directory contained no `__pycache__` or `.pyc` artifacts. Timing and memory are external measurements, never inputs to a mathematical check.

| Part | Independent finite checks |
|---|---|
| C, D | Subset minima for weak and positive generation, finite-horizon repair and unions of priced rooted trees. Parent-function enumeration versus exact Laplacian cofactors and the reduced determinant on heterogeneous complete joins. Binary cycle counts versus spanning-forest excess. |
| T | For \(2\le q\le8\), \(1\le d\le3\), check cyclic covers through three sheets, incidence moments and positive determinant products. Compare direct powers to integer Laurent convolution and use exact inertia at five rational thresholds. Private cycles and 21-sheet noncommuting lifts test the effect of retaining or losing two-step faces. |
| H, R | Direct deletion ranks versus link and gap formulas on heterogeneous graphs. For \(2\le q\le7\), test periodic powers and joins, a weighted cycle projection against a grounded inverse, first-hit enumeration versus the variable-color shelling, tied births and the moving-level defect. |
| E | Exact mixed-name distributions, weighted run products and source image sets versus direct assignments. Compare 294 counts by vertex constraints and increment transfer, \(2\le q\le8\), \(1\le d\le4\), \(1\le r\le d+1\), with tight or doubled orders. Check bridges, recurrences and moving congruences. |
| W | Enumerate 262,135 one-exit assignments including those rejected for having several cycles. Compare the retained cycle census with rooted cofactors, the omitted-cycle reserves, mean and squared deviation bounds. |
| S | Both families for \(2\le q\le6,\ t=1,2\), totaling 20 extensions through order 1,274. Direct reachability, short returns, both degree sides, forced support and both criteria. Verify the incidence identities of the module proof at all sizes and independently close every pair under distinguishers at core order at most 70. |
| B | 126 instances of (B1) for \(2\le q\le8,\ 1\le k\le3,\ 0\le j\le k\), one or two periods, and 50 nested instances of (B6). Compare actual primal and dual loads, cover stars, undirected edge masks, degree distributions, child ranks and all coefficients of the finite flag formulas. Direct ambient deletion checks on 15 smaller (B1) instances include both first Betti numbers. |

The inertia test subtracts a nonintegral rational \(t\) from an integer symmetric matrix. Every leading principal minor is nonzero since a rational root of a monic integer polynomial is integral by clearing the denominator in lowest terms. Completing squares by symmetric elimination gives one negative square per negative pivot. The maximal dimension of a negative subspace equals this count, since any larger subspace meets the nonnegative coordinate span. Diagonalizing the initial symmetric matrix gives the same count as the number of eigenvalues below \(t\). Removing the zero mode gives the exact positive count used for (T3)–(T4). For tree prices, substituting a power of a radix larger than the number of edge subsets for each variable separates integer price coefficients without carries. All squared inequalities are tested with the sign of the slack checked first.

These checks are finite audits. The all-parameter identities, Hilbert-space limits, entropy rates and impossibility statements rely on the proofs above. Orbit cost alone loses the finite circuits present in a chosen graphing. Local convergence alone cannot move the first-return budget without the tail condition. Neither cost test supplies a packet for an arbitrary free graph.

