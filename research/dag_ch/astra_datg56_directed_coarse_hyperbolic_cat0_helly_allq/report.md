# Directed intervals, cubical walls and injective hulls at a forbidden return time

**DATG 56 · All integer cutoffs \(q\ge 2\)**

## Abstract

On the interval digraph of order \(n=qd+1\) and step bound \(d\), round trips give an equilateral metric. An ordered four-point test detects precisely whether \(d>1\). The directed injective hull detects much more. Its dimension is \(n-d+1\), and for \(d>1\) its maximal cells are indexed by alternating peaks and valleys on the circle. Maximal cells can have different dimensions. For a cyclic join of independent sets the hull is pure, and its dimension counts adjacent pairs of nonsingleton sets in addition to the length of the cycle.

Three geometric conditions give weighted Caccetta–Häggkvist bounds. The first uses compulsory passage through a geodesic vertex. The second uses two crossing graphs of walls and contains the partial 2-tree and directed-treewidth-one classes. The third packs the first layers next to the contacts of a single Isbell point. A strong prime example of order \(q+3\) and its converse have the same four-point constants, isomorphic entire face complexes, the same mixed balls and the same cubulation. Only one is tight. This is the least possible order for a strong reversal example.

## 1. Conventions

Fix \(q\ge2\) throughout. Write \(g_0=q+1\). A graph is a nonempty finite loopless simple digraph. Membership in \(\mathcal Q_q\), or `QFree(q)`, means that no positive closed directed walk has length at most \(q\). Taking a shortest closed subwalk shows this is equivalent to girth \(g>q\), with \(g=\infty\) allowed. In particular there are no opposite arcs. Write \(O(x),I(x)\) for open out- and in-neighborhoods, \(A_{xy}=[x\to y]\), and
\[
 M=I+qA,\qquad v_q(D)=\max_{w\ge0,\ \sum w=1}\min_x(Mw)_x .
 \tag{1}
\]
The diagonal in (1) counts the root once. A probability \(p\) with \(M^\top p\le c\mathbf1\) certifies \(v_q\le c\) by averaging. A law \(w\) with \(Mw\ge c\mathbf1\) certifies the reverse inequality. Compactness gives attainment. Since the uniform law scores at least \((1+q\delta^+)/|V|\), an upper bound of one implies the literal assertion \(n\ge1+q\delta^+\). We call equality in the game *tight*. The determinant of every principal submatrix of \(M\) is \(1\bmod q\). The adjugate times the vector of ones is also the vector of ones modulo \(q\).

For a finite distance matrix we work on a strong graph, or separately on a strong component, with \(D(x,y)\) the length of a shortest path and \(D(x,x)=0\). The same symbol denotes the graph when no confusion is possible. Balls \(B_r^+(x),B_r^-(x)\) use \(D(x,y)\le r,D(y,x)\le r\) respectively. Radii on graphs are nonnegative integers. Unreachable distances in balls are infinite. An upper certificate on a terminal component extends by zero. This convention avoids differences of infinities. We use \([s]_n\) for a residue in \(\{0,\ldots,n-1\}\). Put
\[
 L_d=I(qd+1,d),\qquad i\longrightarrow i+s\pmod n\quad(1\le s\le d).
 \tag{2}
\]
The sum of at most \(q\) positive steps is at most \(qd<n\). The steps \(d,\ldots,d,1\) close in \(q+1\) moves. Both uniform laws give value one.

The distance, wall and contact constructions below concern the original vertex set. The transport curvatures of [Pillar 7](../astra_datg7_directed_ricci_curvature_and_magnitude_allq/report.md) and the nonnegative cut expansions of [Pillar 42](../astra_datg42_directed_quasimetrics_cut_cones_flow_cut_allq/report.md) impose different tests. In particular we never assume a cut expansion of \(D\).

## 2. Ordered four-point geometry

For any finite quasimetric \(D\) put
\[
 2(x\mid y)_w^{\rm dir}=P_w(x,y)=D(x,w)+D(w,y)-D(x,y),\qquad
 2\delta(D)=\max_{w,x,y,z}\{\min(P_w(x,y),P_w(y,z))-P_w(x,z)\}.
 \tag{3}
\]
This fixes the ordered convention. The directed interval \([x,y]_D\) is the zero set in \(w\) of \(P_w(x,y)\). A triangle with sides \(x\to y,y\to z,x\to z\) satisfies the corresponding thinness condition in **excess length**. At every \(w\in[x,z]_D\) one of the other sides admits a route through \(w\) with excess at most \(2\delta\). More generally the allowance is \(P_w(x,z)+2\delta\). The latter condition for every \(w\) is exactly (3). No equivalence with a Hausdorff distance between chosen paths is required. Both the ordering and the allowance matter for quasimetrics.

Use \(\delta_{\rm dir}=\delta(D)\) and \(\delta_{\rm sym}=\delta(R)\) for \(R=D+D^\top\), with no division of the round trip by two. For symmetric \(R\), expanding (3) gives half the maximum gap between the largest and middle of the three sums of opposite distances. Reversal transposes \(P_w\) and exchanges \(x,z\) in the maximum. Adding a potential difference to \(D\) leaves every product unchanged.

### Theorem 1. Interval defects and substitution

For every \(d\ge1\),
\[
 D(i,j)=\left\lceil [j-i]_n/d\right\rceil,\qquad
 R=(q+1)(J-I),\qquad
 \delta_{\rm dir}(L_d)=\tfrac12[d>1],\qquad \delta_{\rm sym}(L_d)=0 .
 \tag{4}
\]
Here and below \(J\) is the matrix of ones. The following rule computes both defects of any substitution from the base and the truncated child matrices.

Let \(X=B[H_i]\) have a strong base of order at least two and nonempty children. A base arc gives a complete directed join. Set
\[
 \rho_i=\min_{i\to j}(1+D_B(j,i)),\qquad
 C_i(u,v)=\min(D_{H_i}(u,v),\rho_i).
 \tag{5}
\]
Take \(B_0=D_B,\ C_i^0=C_i\) for the directed calculation. For the symmetric calculation replace each of these matrices by its sum with its transpose **after** (5). In the next rule denote the chosen matrices by \(B_0,C_i^0\).

Fix \(w\in H_h\). On \(H_h\sqcup(V(B)\setminus\{h\})\) form the table
\[
 T(u,v)=P_w^{C_h^0}(u,v),\quad T(u,j)=C_h^0(u,w),\quad
 T(j,u)=C_h^0(w,u),\quad T(i,j)=P_h^{B_0}(i,j).
 \tag{6}
\]
Letters \(u,v\) are local and \(i,j\) exterior. Write \(a_i=\max C_i^0\). For this table take the largest of
\[
 \begin{split}
 &\max_{x,y,z}\{\min(T(x,y),T(y,z))-T(x,z)\},\\
 &\max_{i\ {\rm exterior},\ y\ne i}\{\min(T(i,y),T(y,i))-T(i,i)+a_i\},\\
 &\max_{i\ {\rm exterior}}\max_{r,s,t\in H_i}
       \{C_i^0(r,t)-\max(C_i^0(r,s),C_i^0(s,t))\}.
 \end{split} \tag{7}
\]
Maximize over \(h,w\) and divide by two. A one-vertex base simply returns its child.

**Proof.** Each path advancing a given displacement uses at least the displayed number of steps in (4), and maximal steps followed by a possible remainder attain it. The two positive opposite displacements sum to \(qd+1\), so their ceilings sum to \(q+1\). Cut the circle at \(w=0\). For \(x=(i-1)d+a,\ y=(j-1)d+b\) with \(1\le a,b\le d\), substitution in (3) gives
\[
 P_0(x,y)=
 \begin{cases}q+1-[b>a]&x\le y,\\ [b<a]&x>y.\end{cases}
 \tag{8}
\]
Base entries vanish. A descending step in a triple makes the minimum at most one. On a nondecreasing triple both adjacent entries can equal \(q+1\) only when residues are nonincreasing, making the endpoint entry \(q+1\) too. Otherwise the minimum is at most the endpoint entry. When \(d=1\) all descending entries vanish. When \(d>1\) take \(x=d+2,y=1,z=2\) for deficit one. This proves (4).

Project a path to its sequence of changes of block. Between distinct blocks the distance is the base distance. A path leaving and returning to one block pays at least \(\rho_i\), and a shortest base return can be lifted with arbitrary endpoints. Thus the internal distance is (5). The same projection shows that the girth of the substitution is the minimum of the base and child girths. In (6) only two arguments in the same exterior block require correction. Their actual product is \(T(i,i)-C_i^0(r,t)\). Using one representative per exterior block realizes the first line of (7). A repeated exterior symbol on one adjacent pair alone cannot give a positive deficit, since the other two products agree. A repeated exterior endpoint alone gives exactly the second optimization. Three occurrences give the third. This exhausts coincidences, and each maximum can be lifted. Iteration is exact since the block distance rule itself recovers the whole matrix. \(\square\)

## 3. Walls, median vertices and the underlying metric

A wall is an unordered split \(U\mid U^c\) into nonempty sets. Use both shores, inclusion and complementation as a pocset. The directed data are the center, direction, radius and chosen shore generating each split. Forget repeated splits when constructing the cube complex. Our principal system \(\mathcal W_1\) uses **both** closed unit ball families. We also use the two separate systems of punctured unit balls \(O(x)\) and \(I(x)\). A wall crosses another when all four Boolean regions are nonempty.

### Theorem 2. Finite duality, crossing profile and the interval shadow

Choose one shore per wall, requiring each two chosen shores to meet. These consistent choices are the vertices of a CAT(0) cube complex \(K\). Join choices differing once and fill all cubes of independent flips. Its graph distance is Hamming distance, its median is coordinate majority, and its dimension is the largest size of a pairwise crossing family. The Roller boundary is empty. A point of the original set gives a vertex by membership, possibly sharing it with another point.

For \(L_d\), put \(s=\min(d+1,n-d-1)\). The walls of \(\mathcal W_1\) are the consecutive \(s\)-sets up to complementation. If \(2s<n\), their crossing graph is the \((s-1)\)-st power of the \(n\)-cycle. If \(2s=n\), it is complete on \(s\) vertices. In particular
\[
 \dim K(\mathcal W_1)=s,\qquad
 \#\{\text{crossing pairs}\}=
 \begin{cases}n(s-1)&2s<n,\\ \binom{s}{2}&2s=n.\end{cases}
 \tag{9}
\]
The same rule for either punctured family uses \(s=d\). For any radius \(0\le r<q\) replace \(d+1\) by \(rd+1\) in the minimum. For a substitution, the following gives the full crossing polynomial, including the dimension, using only child traces. A ball of sign \(\sigma\), radius \(r\), center \(u\in H_i\) has the vector of shores
\[
 U_j=
 \begin{cases}
 B_r^\sigma(u;C_i)&j=i,\\
 H_j& j\ne i,\ D_B^\sigma(i,j)\le r,\\
 \varnothing&\text{otherwise},
 \end{cases}\qquad D_B^+=D_B,\quad D_B^-=D_B^\top .
 \tag{10}
\]
Discard constants and identify equal or complementary vectors. Put \(e(U,V)=1\) if for each of the four signs \(\epsilon,\eta\) some block has nonempty \(U_j^\epsilon\cap V_j^\eta\), where a minus means relative complement. Otherwise put zero. The polynomial is
\[
 \sum_{S\subseteq\mathcal W} t^{|S|}\prod_{\{U,V\}\subseteq S}e(U,V).
 \tag{11}
\]
Its degree is the cubical dimension. This is a finite formula for unequal children, with no assertion of polynomial running time.

**Proof of duality.** A choice is consistent precisely when it is upward closed. To move between choices flip a minimal chosen shore among the disagreements. A smaller chosen shore would also have to disagree. Thus nothing blocks this flip, proving the distance assertion. Two majority shores occur together in one of three choices. This proves consistency and the unique median rule. A cube requires crossing of every pair of its directions. Conversely for a transverse family, every other wall has a side meeting every shore of the family. If neither side worked, opposite sides would contain two disjoint family shores, impossible for distinct walls, and for the same wall this would duplicate its split. A forced side contains a family shore. All forced sides therefore meet one another. Complete the remaining choices successively, since two already selected shores cannot be disjoint. All family flips are now independent. In a finite pocset every ultrafilter satisfies the descending chain condition, so the Roller compactification adds no ends.

For completeness we justify the Euclidean CAT(0) assertion of the [Sageev construction](https://www.math.utah.edu/pcmi12/lecture_notes/sageev.pdf#page=15). Delete a wall with globally minimal shore \(U\). In the smaller complex every choice extends by \(U^c\), since no other shore lies inside \(U\). Those extending by \(U\) form the subcomplex \(F\) fixing all choices forced by \(U\). Resetting these coordinates to their forced values preserves consistency, since every free choice meets \(U\) and every forced shore contains \(U\). This coordinate projection is length nonincreasing on cubes. It strictly shortens any rectifiable path between points of \(F\) leaving \(F\), by integrating the Euclidean speed on an arc-length parametrization where a reset coordinate varies. Thus \(F\) is convex. The larger space attaches \(F\times[0,1]\) along \(F\). Products preserve Euclidean triangle comparison by adding the squared comparison inequalities in the factors.

Here is the elementary gluing argument for this induction, following the [triangle subdivision form of convex gluing](https://anton-petrunin.github.io/invitation/invitation-CAT.pdf#page=30). In two compact CAT(0) pieces glued along a closed convex set, each piece keeps its distances by replacing excursions by segments in the seam. A shortest path between opposite pieces minimizes the sum through a seam point. A triangle with two vertices in one piece and one in the other splits into three triangles in the pieces by joining the two seam points on the mixed sides and drawing a diagonal in the remaining quadrilateral. Two applications of the following observation suffice.

If a segment \(pz\) divides a triangle \(pxy\), \(z\in xy\), into two triangles satisfying comparison, their Euclidean models glued on opposite sides of \(pz\) have angle sum at \(z\) at least \(\pi\). Otherwise the shortcut between nearby points of \(xz,zy\) through \(pz\) contradicts minimality of \(xy\) by the two comparisons. Increase the model length \(h=|pz|\) to its value in the straight comparison triangle, keeping the four outer sides fixed. Indeed the angle sum at \(z\) is at least \(\pi\) exactly when
\(h^2\le (|zy||px|^2+|xz||py|^2)/|xy|-|xz||zy|\),
by the cosine law. During this motion the angle sum at \(p\) increases, since its derivative is \(-(\cot\angle xzp+\cot\angle pzy)/h\ge0\). Thus the unfolded distance \(xy\) increases. For any two points on outer sides, the squared straight distance is a nonnegative linear combination of squared vertex distances minus fixed within-side terms, by linear interpolation on the two segments. It therefore increases weakly. For points on opposite model triangles the shortest route through the common segment is straight when it crosses that segment and otherwise passes through \(z\) (the angle at \(p\) is at most \(\pi\)). The latter length also increases weakly by the same interpolation with endpoint \(z\). The lengths agree at transitions. At the final position the whole triangle is convex. This proves comparison for all boundary points by concatenating the two small comparisons. Degenerate positions follow by continuity, or by removing a zero side. Starting with a point proves the assertion.

For (9), two short shores cross precisely at nonzero cyclic start distance at most \(s-1\), subject to the antipodal identification in the balanced case. When \(2s<n\), a clique through zero selects from \(\pm1,\ldots,\pm(s-1)\). The pairs \(i,i-s\) for \(1\le i<s\) are forbidden, so at most \(s\) labels occur including zero. Consecutive starts attain this. Equation (10) follows from (5), and multiplying the pair indicators proves (11). \(\square\)


### Directed medians and the underlying graph

A cyclically oriented version of the median condition would ask for a common point of \([x,y]_D,[y,z]_D,[z,x]_D\) for every ordered triple. In a nontrivial strong member of \(\mathcal Q_q\) this already fails on any three different vertices in cyclic order on a shortest cycle. If there were a common point, route the three geodesics through it. The resulting closed walk has length \(g\) and visits the point at least twice at different cyclic times, even if it equals an endpoint. This splits off a shorter positive return. Thus passing to consistent choices of shores supplies medians that cyclic directed intervals cannot supply on the original set.

Here are precise tests valid also for arbitrary connected shadows. With undirected distance \(l\), put \(J_{xy}=\{z:l(x,z)+l(z,y)=l(x,y)\}\). Modularity and medianity respectively require every \(J_{xy}\cap J_{yz}\cap J_{zx}\) to be nonempty and to be a singleton. A graph is weakly modular when at every root two vertices on level \(k>0\) have a common neighbor on level \(k-1\) whenever they are adjacent, or are at distance two with a common neighbor on level \(k+1\). Bridged means no isometric cycle of length at least four. The exact ball-Helly test is (15) below with undirected balls and threshold two. These tests use just the distance matrix. A finite graph is the graph of a finite wall dual precisely when it admits separating splits whose Hamming distance is \(l\) and whose pairwise consistent choices all occur at vertices. Necessity uses the coordinate splits of the dual, which have exactly the original consistency relations since the original points realize every nonempty two-shore intersection. Sufficiency follows from the distance proof above.

For the shadow of (2) the complete classification is
\[
\begin{array}{c|c}
\text{property}&\text{condition}\\ \hline
\text{modular, median, or the graph of a CAT(0) cubulation}&d=1,\ n=4\\
\text{ball-Helly or bridged}&n=2d+1\\
\text{weakly modular}&n\le3d+1 .
\end{array} \tag{12}
\]
Each entry gives the condition for each property in its row. Indeed distance is the ceiling of shorter circular displacement divided by \(d\). The vertices \(0,d,\ldots,qd\) give an isometric \(g_0\)-cycle. In either direction any \(k\) successive steps of this cycle have displacement between \((k-1)d+1\) and \(kd\). The shadow is complete at \(n=2d+1\). Otherwise its diameter \(h\ge2\) is the eccentricity of every vertex, so all balls of radius \(h-1\) meet pairwise and have empty total intersection. For \(d>1\) there is a triangle, excluding modularity and any cubical graph with CAT(0) metric. Indeed a CAT(0) space contracts along its unique radial geodesics by comparison, and edge parity vanishes on every square, hence on every null-homotopic edge loop by subdivision into face relations. For \(d=1\) a cycle of length at least five has three vertices with all three intervening positive gaps strictly less than half the length (use balanced gaps), giving empty median intersection. A cycle as the entire graph of a contractible cube complex must bound a square since it needs a two-cell. A square has both required median properties.

For weak modularity the complete case is immediate. At \(n=3d+1\) the diameter is two. Level two consists of \(d\) consecutive vertices all adjacent to vertex \(d\) on level one. Level one uses the root, and the quadrangle condition has no further instances. For \(n=2hd+1,\ h\ge2\), the adjacent middle vertices \(hd,hd+1\) have no common predecessor on level \(h-1\). For \(n=(2h-1)d+1,\ h\ge3\), the two endpoints \(\pm(h-1)d\) of level \(h-1\) bound a gap of \(d+1\) steps across the top level. They have a common top neighbor. Their other separation is \(2(h-1)d>2d\), so every common neighbor lies in the gap. This proves (12).

More generally, in a wall dual an isometric \(2k\)-cycle requires dimension at least \(k\). Every string of \(k\) successive edges flips distinct coordinates by isometry. Parity around the cycle then pairs opposite edges, and the order of each two coordinate pairs realizes all four regions. The bound is attained in a \(k\)-cube by flipping \(1,\ldots,k\) twice. Odd cycles are excluded by parity. For a shortest directed cycle the directed subpaths are geodesic, since a shortcut would shorten a closed walk. The even-cycle dimension assertion requires **undirected** isometry as well, supplied above for (2). Mere directed girth does not imply it. A rectangular grid of width one and length \(k-1\) admits the oriented perimeter with the interior rungs omitted from the digraph, giving an edge embedding of the \(2k\)-cycle in dimension two.

## 4. Ball intersections and exact budgets

For a family of nonempty sets its Helly number here is the maximum size of a minimal empty subfamily, zero if there is none. Thus Helly means at most two. We allow both ball directions in a single family. In a minimal empty family each member has a private omission, a point in all the others missing from that member. The omissions are distinct, giving the bound \(|V|\).

### Theorem 3. Circular and unrestricted Helly thresholds

On \(L_d\) the families of radius exactly \(R\), or all radii through \(R\), for \(0\le R<q\), have the same Helly number
\[
 H_R=\left\lfloor\frac{2n}{(q-R)d+1}\right\rfloor .
 \tag{13}
\]
The full number is \(H_{q-1}\). Each answer holds also for either direction separately. Under the budget \(\sum_i r_i\le q\) the sharp number is two. Under the pairwise budget \(r_i+r_j\le q\) for distinct members the sharp number is three. On general strong \(\mathcal Q_q\) the corresponding sharp answers are \(q\) and unbounded, respectively.

**Proof.** Proper ball complements are circular intervals of size \(n-rd-1\). Order a minimal cover by the starts of its complement intervals, with cyclic gaps \(l_i\) and sizes \(t_i\). None contains another, so lifted ends are in the same strict order. Coverage and irredundancy give
\[
 l_i\le t_i,\qquad l_i+l_{i+1}\ge t_i+1,\qquad
 \sum_i(t_i+1)\le2n.
 \tag{14}
\]
Indeed the middle interval must have a point strictly after the preceding end and before the following start. These conditions also suffice for equal sizes. For two members the second inequality is just properness. This gives the upper bound in (13). Set \(t=(q-R)d,\ k=\lfloor2n/(t+1)\rfloor\). We have \(kt\ge n\), since otherwise \(2kt+2\le2n<(k+1)(t+1)\), contradicting \((k-1)(t-1)\ge0\). Starts \(\lfloor in/k\rfloor\) give single gaps at most \(\lceil n/k\rceil\le t\) and double gaps at least \(\lfloor2n/k\rfloor\ge t+1\). Every start occurs in either ball family. Whole-space balls are irrelevant.

For \(k\ge3\), (14) requires \((k-2)n\le d\sum r_i\), impossible under the total budget. The pairwise budget gives \(\sum r_i\le kq/2\), impossible for \(k\ge4\) since \(qd<n\). Take three radii \(\lfloor q/2\rfloor,\lfloor q/2\rfloor,\lceil q/2\rceil\). Their spans \(r_i d\) sum to at least \(n\). Choose three positive gaps summing to \(n\) within these capacities, starting with one in each and distributing the rest. The forward arcs from the three starts reach the next start, but fall short of the one after that since the other gap is at most its capacity and any two capacities sum to less than \(n\). The three arcs meet pairwise without a triple point.

In arbitrary graphs a singleton in a minimal empty family forces a disjoint pair. Otherwise all radii cost at least one. For every \(k\ge2\), take \(k\) sources \(x_i\) with arcs to all \(y_j\) except \(y_i\), all \(y_j\) pointing to the first of \(q\) new vertices in a chain, and the last pointing to all sources. This is strong, and each return uses the chain. The \(k\) forward unit balls at the sources have private omissions \(y_i\) and empty intersection. Reverse balls at the \(y_j\) give the dual example. Take \(k=q\) or arbitrarily large \(k\), as appropriate. \(\square\)

**Substitution formula.** Form the ball vectors by (10) for the desired radii. For disjoint \(P,Z\subseteq V\) and \(p\in P\), let \(N_p(P,Z)\) count these vectors \(U\) for which \(p\notin U\) and \((P\setminus\{p\})\cup Z\subseteq U\). Each count is a sum of products of these containment indicators over the blocks. Then
\[
 H=\deg\left(1+\sum_{\varnothing\ne P\subseteq V}t^{|P|}
       \sum_{Z\subseteq V\setminus P}(-1)^{|Z|}\prod_{p\in P}N_p(P,Z)\right).
 \tag{15}
\]
Choose a member for each private omission. Inclusion-exclusion removes choices having any common point outside \(P\). Every remaining choice is minimal, and every minimal family is counted with positive multiplicity. This proves (15) even with repeated ball labels. To impose budgets keep a separate radius variable per \(p\) in the counts and discard inadmissible monomials before setting the variables to one. For example, on a cyclic join in which all phases have at least two independent vertices, the full number is twice the number of phases. Three private omissions in one phase are impossible because all ball traces there are empty, singletons or full. Two different centers per phase at radius one less than the cycle length realize the bound, since each such ball misses only its own phase apart from its center.

## 5. Directed Isbell geometry

Use the nonnegative two-function model of the [directed tight span](https://arxiv.org/abs/1004.0415). Write \(T(D)\) for the coordinatewise minimal pairs in
\[
 f_i,h_j\ge0,\qquad f_i+h_j\ge D(i,j).
 \tag{16}
\]
The second potential is written \(h\) to reserve \(g\) for girth. Minimality is equivalent to
\[
 f_i=\max_j(D(i,j)-h_j)_+,\qquad h_j=\max_i(D(i,j)-f_i)_+ .
 \tag{17}
\]
Indeed these are the smallest feasible values holding the other side fixed. Consequently
\(f_i-f_k\le D(i,k)\) and \(h_j-h_l\le D(l,j)\) by the triangle inequality. For \(P=(f,h),Q=(f',h')\) the hull distance is
\[
 d_T(P,Q)=\max\{\max_i(f'_i-f_i)_+,\max_j(h_j-h'_j)_+\}.
 \tag{18}
\]
The two maxima agree by (17). The triangle inequality follows coordinatewise. The point \(e_x=(D(\cdot,x),D(x,\cdot))\) satisfies (17), and \(d_T(e_x,P)=f_x,\ d_T(P,e_x)=h_x\) by evaluating at \(x\) and using the two Lipschitz inequalities. Thus the embedding is isometric.

Here is the injectivity argument. Given points \(P_a\) with \(d_T(P_a,P_b)\le r_a+s_b\), take upper bounds \(F_i=\inf_a(f_i^a+r_a)\), \(H_j=\inf_b(h_j^b+s_b)\). They satisfy (16) since \(f_i^a+r_a+s_b\ge f_i^b\). Minimize the sum of coordinates in the compact feasible box under \((F,H)\). The minimizer belongs to \(T(D)\) and realizes all bounds \(d_T(P_a,P)\le r_a,\ d_T(P,P_a)\le s_a\) by (18). The empty family needs no bounds. This proves the directed intersection property and extends any nonexpansive map one new point at a time by using its two incident distances as radii. For arbitrary domains, well-order the remaining points and take unions at limits. Any nonexpansive self-map fixing all \(e_x\) decreases both potentials and is the identity by minimality. Hence no proper injective subspace contains the image, since injectivity would give a retraction. This intersection property uses cross-distance inequalities in the hull. Theorem 3 concerns ordinary intersections on the original vertices.

**Faces.** A tight inequality \(f_i+h_j=D(i,j)\) is a contact edge between the two copies of the vertex set. Mark each zero coordinate as pinned. A face belongs to the hull precisely when each unpinned coordinate has an incident contact at relative interior points, by (17). All such faces are bounded by the largest distance. On a connected component of contacts the only infinitesimal freedom is to add a constant on the first shore and subtract it on the second. A pin kills that freedom. Hence
\[
 \dim F=\#\{\text{contact components without a pin}\}.
 \tag{19}
\]
Strict residual inequalities stay strict under small perturbations, proving equality. Every vertex is integral for integral \(D\), by propagating equalities from pins.

This gives an exact finite formula for **all** face numbers of every substitution, including cyclic bases with arbitrary internal digraphs. Use (5) and the cross distances to give the entries in (16). Range over integral \(0\le f_i\le\max_j D(i,j)\), form \(h\) by (17), retain mutual conjugates of dimension zero, and record their sets of contacts and pins in \(\mathcal V\). For a set of active inequalities \(E\), let \(c(E)\) be (19). Then the face polynomial is
\[
 \sum_{\substack{E\in\{\bigcap_{v\in S}v:\ \varnothing\ne S\subseteq\mathcal V\}\\
       \text{every coordinate pinned or incident in }E}} t^{c(E)} .
 \tag{20}
\]
Distinct active sets count once. The average of the selected vertices has exactly the common equalities. Conversely every bounded polyhedral face is the convex hull of its vertices, as is seen by splitting a nonvertex along a line to two proper boundary faces and inducting on dimension. Inclusion of faces reverses inclusion of active sets. This also proves that one can discard intersections as soon as a coordinate loses all support.

### Theorem 4. The complete family of maximal interval cells

Project \(T(L_d)\) onto its first potential. Its image consists exactly of \(0\le f_i\le q\) with \(f_i-f_j\le D(i,j)\) for every pair and with every run in each nonempty proper superlevel set of length at least \(d\). The inverse is
\[
 W_j=\{j+1,\ldots,j+d\},\qquad h_j=q-\min_{i\in W_j} f_i .
 \tag{21}
\]
The dimension is \(n-d+1\). For \(d=1\) the entire hull is one polytope. For \(d>1\) the maximal cells are indexed by alternating disjoint peaks of length \(d\) and single valleys on the labeled circle. With \(r\) peaks the dimension and number of maximal cells are
\[
 n-r(d-1),\qquad
 \frac nr\binom{n-r(d+1)+2r-1}{2r-1},\qquad
 1\le r\le\left\lfloor\frac n{d+1}\right\rfloor .
 \tag{22}
\]
In particular there are \(n(n-d)\) cells of largest dimension when \(d>1\). The extreme points and every incidence are given by (19)–(21).

**Proof.** If \(D(i,j)=a<q\) is a contact, then \(D(i-d,j)=D(i,j+d)=a+1\). The Lipschitz inequalities force both extended contacts. Iteration in either direction gives a distance-\(q\) contact at each positive coordinate. A zero coordinate contacts every opposite coordinate at distance \(q\) since opposite values are bounded by \(q\). Thus (21) holds and
\[
 f_i=\max_{j:\ i\in W_j}\min_{u\in W_j} f_u .
 \tag{23}
\]
This is the run condition, since at every height each included point must belong to an included length-\(d\) window. Conversely (21) and (23) supply all necessary contacts. For distance \(a<q\) extend \(i\) backwards by \((q-a)d\) to a point \(u\) with \(D(u,j)=q\). Then \(f_u-f_i\le q-a\), proving feasibility. For \(d=1\) (21) is affine and all strict inequalities other than the prescribed contacts hold at a constant height strictly between zero and \(q\).

Suppose \(d>1\). In each local maximum plateau of a nonconstant \(f\) choose \(d\) successive vertices, possible by the run condition. In each local minimum plateau choose one vertex. Between these peaks and valleys the slopes are weakly monotone. For constant \(f\) choose one disjoint peak and valley. Conversely any such profile satisfies the run condition. Mix it with arbitrarily small positive weight toward a profile with the same peaks and valleys, strict slopes and all values in \((0,1)\). This preserves the Lipschitz inequalities and makes all the nontrivial ones strict. A window containing a valley has that unique minimum, a peak window has all \(d\) minima, and every other window has its lower slope endpoint as unique minimum. Indeed a window cannot see both sides of an entire peak. Consequently the contact pattern is fixed, with no lower-distance contacts by the extension argument. There are no pins. Each peak gives one column joined to its \(d\) rows. Each valley gives one row joined to its \(d\) columns. Each remaining slope row is minimum in precisely the window extending \(d-1\) places uphill from it, and gives an isolated edge. The component count is (22). Continuity of (21) puts every weak profile in the closure of one of these faces.

These masks are incomparable. Retaining all old contacts forces all old peak columns and valley rows by their degrees \(d\). A new peak would need \(d\) old slope vertices on one slope, with distinct old column contacts, although its rows now contact only the one peak column. Extra valleys without extra peaks are impossible. Thus the list is exactly the maximal faces. Marking one peak gives \(n\) starts and a distribution of \(n-r(d+1)\) free vertices over \(2r\) ordered gaps. Divide by the \(r\) possible marks to obtain (22). \(\square\)


### Theorem 5. Cyclic joins, including singleton phases

Let \(m\ge g_0\) and let the base be the directed \(m\)-cycle. First take independent phases \(V_i\) of sizes \(s_i\ge1\). Call a phase large if \(s_i>1\). Put \(b=\#\{i:s_{i-1},s_i>1\}\). The hull is pure of dimension \(m+b\).

Here are the defining polytopes. Choose \(z_i\in V_i\), write \(\alpha_i=\min_{V_i} f,\ \beta_i=\min_{V_i}h\), and set
\[
 (f_x,h_x)=
 \begin{cases}
 (\alpha_i,\beta_i)&x=z_i,\\
 (m-\beta_i,m-\alpha_i)&x\in V_i\setminus\{z_i\}.
 \end{cases}
 \tag{24}
\]
Use nonnegative variables, \(\alpha_i+\beta_i\le m\) in large phases, and
\[
 \alpha_i+\beta_j\ge[j-i]_m\quad(i\ne j).
 \tag{25}
\]
On each long pair \((\alpha_i,\beta_{i-1})\) with at least one singleton phase impose equality at \(m-1\), except that for a mixed pair one may instead pin its singleton coordinate at zero. Use any subset of the available first-coordinate pins, or any subset of the available second-coordinate pins, counting the empty choice once. Write \(\mathcal P\) for this collection of pin sets. The number of original maximal faces is
\[
 \sum_{P\in\mathcal P}
 \prod_{\substack{i:\ s_i\ge3\ \text{or}\\
             s_i=2\ \text{and incident to an unpinned mixed pair}}}s_i .
 \tag{26}
\]
Thus all-large joins have dimension \(2m\) regardless of the sizes, with \(\prod_{s_i\ge3}s_i\) maximal faces. For arbitrary internal phases the truncated entries (5), (19) and (20) give the corresponding face poset and dimension without any independence assumption.

**Proof.** Within a large phase every nontrivial distance is \(m\). A positive row coordinate with a cross contact can extend it along the circuit to any other vertex in its own phase, since the two distances add to \(m\) and the second potential is Lipschitz. A zero row makes every such internal inequality tight. The dual argument works for columns. Thus internal off-diagonal contacts cover both shores. Pick a minimum row and minimum column. If their indices differ then the minima sum to at least \(m\), and the contacts force equality and constant values on each shore. Otherwise they share a label \(z_i\). Every other row is at least \(m-\beta_i\) and at most that value by its own contact. The column argument is identical. This proves (24), including the case of a tie.

A positive singleton row must contact a different phase. Extend its contact forward to the preceding phase at distance \(m-1\). This gives the long equality with the minimum column there. A positive singleton column gives the same conclusion in reverse. Two singleton endpoints cannot both vanish on a long pair. For a mixed pair the only way to miss equality is the indicated pin. A row pin and column pin together must be at the same singleton by (25). Then \(f_i=h_i=0\) forces the embedded point \(e_i\) by feasibility and the Lipschitz inequalities. It satisfies all the required long equalities, since the cycle offsets from and to that singleton sum to \(m-1\) on each long pair. Conversely the stated data give feasibility and cover every unpinned coordinate by contacts. This proves the union description.

Each of the \(m-b\) required equalities or pins uses a disjoint pair of variables. To see there are no hidden dimension losses for a choice of row pins, set every unpinned \(\alpha_i=\epsilon\), the pinned ones to zero, and take
\[
 \beta_{i-1}=
 \begin{cases}
 m-1+\epsilon&i\text{ has a row pin},\\
 m-1&V_i,V_{i-1}\text{ both large},\\
 m-1-\epsilon&\text{otherwise}
 \end{cases}\qquad (0<\epsilon<1/3).
 \tag{27}
\]
All other cross inequalities are strict and all large sums are below \(m\). Reverse indices and exchange shores for column pins. Thus each labeled polytope has dimension \(2m-(m-b)\), and its generic active mask consists of the pins, the required long edges between chosen labels, and all internal off-diagonal contacts incident to the chosen label on either shore. The finite union therefore has this dimension. Every labeled polytope lies in the original face with its generic mask, of the same dimension. Since the union covers the hull, every maximal face has that dimension and arises this way. Internal stars distinguish the label at size at least three. At size two they coincide, and a label is visible exactly when an incident long edge specifies it. Distinct pin sets are distinguished by the pins themselves. This proves (26) and avoids counting an artificial seam between labeled pieces as an original face. \(\square\)

## 6. Compulsory passage and the weighted game

### Theorem 6. A sharp rigidity threshold and a positive-defect criterion

Let \(D\in\mathcal Q_q\) be strong with at least two vertices and girth \(g\). If \(\delta_{\rm dir}<1/2\), then
\[
 v_q(D)\le\frac{q+1}{g},\qquad
 v_q(D)=\frac{q+1}{g}\ \Longleftrightarrow\ D=C_g .
 \tag{28}
\]
The same conclusion holds whenever every interior vertex of every geodesic is unavoidable on all paths with the same endpoints. The half-unit boundary is sharp for the cycle rigidity in (28).

A further sufficient condition for \(v_q(D)\le1\) is
\[
 \delta_{\rm dir}\le1/2,\qquad \operatorname{diam}D=g-1,\qquad g>4.
 \tag{29}
\]
In this case equality holds exactly when there is a nonempty set \(S\) of size \(qk+1\) with \(k\ge1\) inducing \(L_k\) in the cyclic ordering constructed below, with each vertex outside \(S\) pointing to at least \(k+1\) members. Every law attaining one is uniform on such a support.

**Proof of (28).** Doubled defects are integers. At defect zero the relation \(P_w(x,y)>0\) is transitive. Every arc avoiding \(w\) satisfies it, since the route through \(w\) takes at least two steps. Hence \(P_w(x,z)=0\) with \(w\) interior prohibits any bypass. Under this unavoidable passage condition a simple path must contain all the interior vertices of a shortest path, hence every induced strong subgraph is isometric. It inherits unavoidability.

Take a shortest cycle \(C\) in the current strong graph. It has no extra arc between its vertices. Suppose two or more of its vertices point to some exterior \(y\). On a path from \(y\) returning first to \(C\) at \(v\), every such tail lies in \(\{\operatorname{pred}_C(v),v\}\). Otherwise the path from that tail through \(y\) skips a compulsory cycle interior. Hence precisely these two tails occur, and every first return is at this same \(v\). Let \(R\) consist of the vertices reachable from \(y\) avoiding \(v\), including \(y\). It misses \(C\), and \(R\) has no exits outside \(R\cup\{v\}\). This latter set induces a proper strong subgraph, since \(v\to y\) and every point of \(R\) can return to \(v\) without leaving it.

Descend until there is no double hit. The final cycle \(C'\) of length \(l\ge g\) sends at most one arc to each exterior vertex even in the original graph. At each preceding enlargement all exits across the boundary were from the one retained vertex \(v\). The uniform row law on \(C'\) gives loads \((q+1)/l\) there and at most \(q/l\) elsewhere. Equality in (28) forces \(l=g\), all column mass on \(C'\), and equality at every cycle row. The equations \(w_i+qw_{i+1}=(q+1)/g\) around the cycle have the unique solution \(w_i=1/g\). If the cycle is proper, some \(v\in C'\) points to an exterior \(y\). Every exit from \(y\) to \(C'\) must be the successor of \(v\), by unavoidable passage and absence of a digon. Thus its row scores at most \(q/g\), impossible. The cycle attains equality. For every \(d>1\), (4) gives a noncycle attaining one exactly at defect \(1/2\). This disproves an extension of the rigidity threshold, with no violation of the weighted inequality.

**Proof of (29).** For two different exits \(x\to y,z\) take a shortest \(z\)-to-\(x\) path and let \(p\) immediately precede \(x\). Its length is \(g-1\) by the diameter hypothesis. Thus \(x\to z\to\cdots\to p\) is geodesic. In (3),
\[
 P_z(x,p)=0,\qquad P_z(x,y)=D(z,y),\qquad
 P_z(y,p)\ge D(y,z)-1 .
 \tag{30}
\]
If \(y,z\) are nonadjacent, the first adjacent product is at least two, so \(D(y,z)\le2\). Interchange them and obtain a round trip at most four, impossible. Reversal gives the same property for entrances. Each open neighborhood is therefore totally ordered by its arcs, since a failure of transitivity would make a directed triangle.

Let \(s(x)\) be the first exit in this order. The other exits are an initial segment of the exits of \(s(x)\). Indeed if \(s(x)\to t\to u\), \(x\to u\) and \(t\ne x\), then \(x,t\) are comparable as predecessors of \(u\), and \(t\to x\) would close a triangle. Thus iterating \(s\) lists every exit in order, by applying the initial segment property to successive suffixes. Every arc stays in the forward orbit of its tail. Strength makes \(s\) one Hamilton cycle, with every exit set an initial forward interval.

Let \(l(x)\) be the last exit. Starting at \(x\), the \(q\) consecutive intervals from \(l^i(x)\) excluded to \(l^{i+1}(x)\) included, \(0\le i<q\), are disjoint and avoid \(x\). A first wrap would give a path back to \(x\) in at most \(q\) moves. For a law with every score at least one, start at a maximum atom \(M_*\). Each interval has mass at least \((1-M_*)/q\), so equality is forced throughout. In particular strict failure is impossible. Every starting vertex of these intervals is maximal. Since \(q\ge2\), \(l\) sends maxima to maxima. Consequently \(l^q(x)\) is maximal and is the preceding positive atom before \(x\), since the remaining arc has zero mass. Iterating this predecessor relation shows that all positive atoms are equal. On their support of size \(s\), each positive row has exactly \(k=(s-1)/q\) positive exits, necessarily consecutive. A singleton support cannot work in a strong graph since its vertex has an exit which cannot point back. Every outside row needs at least \(k+1\) positive exits. Conversely these conditions give the stated uniform witness. \(\square\)

**Large cliques at zero defect.** In a directed \(g\)-cycle with edge \(a\to b\) insert an arbitrary chain of new vertices between \(a,b\), keeping all forward arcs on this enlarged segment. Girth stays \(g\) by shortening each visit to the edge. In cyclic order \(a,u_1,\ldots,u_k,b,c_2,\ldots,c_{g-1}\), let \(h(a)=0,\ h(u_i)=h(b)=1,\ h(c_j)=j\). For distinct \(x,y\),
\[
 D(x,y)+h(x)-h(y)=g[x>y]+[x\in\{u_i\}].
 \tag{31}
\]
Indeed a visit to the segment takes just one edge between its entry and exit, and a start in the interior needs one edge to advance to \(b\) or a later interior target. For distinct \(x,y\ne w\) the product is \(g\) times the forward-order indicator after cutting at \(w\), plus \([w\in\{u_i\}]\). Diagonals add \([x\in\{u_i\}]\) to \(g+[w\in\{u_i\}]\). Transitivity of the order gives zero defect. This permits arbitrarily large complete subgraphs.

## 7. Two crossing graphs and a width extension

For the outward walls \(O(x)\mid O(x)^c\) form a graph on the **labels** \(x\) by crossing, with trivial cuts isolated. Do the same for incoming walls. Denote their 2-cores by \(L,R\) respectively, obtained by deleting vertices of degree less than two until stable. Repeated labels of the same split do not cross each other. The following criterion uses these two ordinary undirected graphs on the ambient vertices.

### Theorem 7. A transverse obstruction

Call a path system admissible if it consists of at least three vertex-disjoint directed paths, including possible singletons, starting in \(R\), ending in \(L\), with at most \(q-1\) edges in total. On the paths put \(i\to j\) for \(i\ne j\) when the last vertex of \(i\) points to the first of \(j\). Call this graph \(K\), and let \(e_i\) be the length of path \(i\).

If \(v_q(D)>1\) on \(\mathcal Q_q\), some admissible system has all the following properties.
* \(K\) is strong and each of its in- and outdegrees is at least two.
* Every cycle \(C\) of \(K\) has \(|C|+\sum_{i\in C}e_i>q\).
* At most one vertex of its underlying simple graph has degree at most two.

Thus excluding these systems proves weighted CH. In particular either crossing graph being a forest suffices. The exclusion holds for underlying treewidth at most two and for directed treewidth at most one in the nonempty-bag convention. It also holds on strong prime irregular graphs of arbitrarily large width in both senses.

**Proof.** We give the descent details used also in [Pillar 4, Lemma 13](../astra_datg4_beyond_hamidoune_submodular_isoperimetry_allq/report.md) and [Pillar 35, Theorem 2](../astra_datg35_directed_model_theory_twin_width_wl_ultraproducts_allq/report.md). Pass to an induced-minimal failure \(H\). Restriction to the support of a strict law preserves strictness, so the law is positive. Restriction and normalization on a terminal component shows strength. Let \(N=M_H-J\) and \(Na>0,\ a>0\). If \(Nz\ge0\) and some \(z_i<0\), moving from \(a\) along \(z\) to the first zero coordinate preserves strictness, contradicting minimality. Applying this to both signs of a kernel vector proves invertibility and then \(N^{-1}\ge0\). Thus \(N^{-1}\mathbf1,N^{-\top}\mathbf1\) are positive and give constant row and column scores, respectively, after normalization.

Neither family of open neighborhoods admits inclusion between distinct labels. For \(O(x)\subseteq O(y)\) insert \(y\to x\) if necessary. A short return path from \(x\) to \(y\) would already close by changing its first tail to \(y\), and \(x\to y\) is impossible. In the enlarged graph a minimal induced failure cannot contain both endpoints, since the row at \(y\) exceeds that at \(x\) on its positive equalizer by at least \(w_y+(q-1)w_x\). Thus it was a proper failure in the old graph. For \(I(x)\subseteq I(y)\) insert \(x\to y\) and use the column equalizer. This proves both antichains without any symmetry assumption on the game.

Mark an edge when it is the only exit of its tail. This is equivalent to being the only entrance at its head by the two antichains. A cycle alone cannot fail. All marked rows and any one unmarked row have disjoint open exits. There are at most \(q\) such rows, since averaging \(q+1\) disjoint rows gives column loads at most one. Thus at most \(q-1\) edges are marked. They form disjoint paths, with all entrances at first vertices and exits at last vertices. An extra internal edge from last to first would close a walk of length at most \(q\). Contracting gives the first two assertions. A digon of \(K\) requires all \(q-1\) marks on its two vertices. If any digon exists, fix a positive-length path on one such pair. Every digon uses it. A vertex of underlying degree two would require digons to both neighbors and hence must be this fixed vertex. Without digons the underlying minimum degree is at least four.

It remains to prove the crossing restriction. Every last vertex has at least two exits, each into a first vertex with an additional predecessor, necessarily a last vertex. If only one other last vertex shared any of these targets, it would contain the entire exit set. Thus each last vertex meets at least two other last rows. Intersecting open rows here cross, since neither contains the other and at least one of the two row labels lies outside both by absence of digons. All four witnesses survive in the ambient graph. These last vertices induce minimum crossing degree at least two, so they belong to \(L\). Reversing the argument puts the first vertices in \(R\).

**Widths.** The underlying graph of \(K\) is a minor. In a tree decomposition, contraction is implemented by identifying the endpoints in all bags, whose two occurrence subtrees meet. Deletion just drops names. In a decomposition with bags of size at most three, remove bags contained in a neighbor. Two leaf bags now supply private vertices of degree at most two, or a single bag contains the entire graph. This excludes \(K\).

For directed width use a rooted tree of disjoint nonempty bags partitioning \(V\). An edge guards its descendant union \(U\) by a set disjoint from \(U\), so a walk outside the guard with endpoints in \(U\) cannot leave \(U\). Width one means each bag together with its incident guards has size at most two. We give a direct reduction to a strongly 2-connected model.

In a model, each vertex has a disjoint set of original vertices containing a hub. Each modeled arc can be followed from hub to hub inside the two sets, first in the tail set and then in the head set with just one crossing edge. Initially use the path sets of \(K\), with their first vertices as hubs. Maintain a strong graph of order at least three in which every vertex except perhaps one \(x\) has both degrees at least two. If deleting \(v\) destroys strength, choose a source or sink strong component \(S\) of the deletion avoiding \(x\). There are distinct source and sink choices, and when \(v=x\) any one works. For a sink, each member retains both exits in \(S\cup\{v\}\), so \(|S|\ge2\). Merge the entire complement of \(S\) into \(v\), keeping its hub. Every complement vertex can be reached from \(v\) within the complement, since a simple path cannot enter the sink and then leave without revisiting \(v\). Thus a crossing arc into \(S\) can still be followed from the new hub. All exits from \(S\) to the complement already lead to \(v\). Each member of \(S\) retains two distinct predecessors after merging, because it has an internal predecessor and either another internal predecessor or at least one external predecessor. The reduced graph is strong and only \(v\) can be exceptional. The source case reverses the paths. This decreases the order while preserving the model and the claimed invariant.

At termination deleting any one modeled vertex leaves a strong graph on at least two vertices. Every tree edge guard has size at most one, since it is disjoint from the nonempty child bag. All hubs of model sets missed by this guard communicate outside it. They therefore lie on the same side of the tree edge by the walk condition. Orient the edge toward that side. At a sink node of this oriented tree, some model set misses its bag and all incident guards together, since their union has size at most two. Its hub must be on the node side of every incident edge, putting it inside the bag it misses. This contradiction proves the width inclusion.

**Strict extension.** For each \(l\ge2\) take \(g_0\) cyclic phases of size \(m=2l+1\), with label \(j\in\{1,\ldots,m\}\) pointing to labels \(1,\ldots,\min(m,j+l)\) in the next phase only. The girth is \(g_0\). Outward shores are nested within phases and disjoint between them. Hence \(L=\varnothing\). Deleting fewer than \(l\) vertices leaves a strong graph. While \(j+l<m\), a surviving higher label is available among the next \(l\) labels in the following phase. Once a whole surviving phase is reached, it contains a label at least \(m-l\) and the process covers every subsequent phase. In either width convention this gives width at least \(l\). Indeed for directed width below \(l\) all vertices outside any edge guard would communicate, so the same sink argument with single vertices as model sets applies. In the undirected case two adjacent incomparable bags in a reduced decomposition give a separator of size at most the width, by their intersection.

A module is a subset with identical incoming and outgoing incidences to every outsider. A graph is prime when its only nonempty modules are singletons and the whole set. Here any proper module has an exterior predecessor by strength, confining it to one phase. Two different labels have the same outward profile only if both are at least \(l+1\), and the same incoming profile only if both are at most \(l+1\). Hence the graphs are prime and irregular. Uniform rows of weight \(1/(g_0m)\) even give the strict upper bound \((1+qm)/(g_0m)\). \(\square\)

The geometric condition is local to the two punctured wall systems. It does not require a Helly assumption on their intersections. For comparison, the common-head packing in [Pillar 5, §3](../astra_datg5_dowker_nerve_equivariant_topology_allq/report.md) selects rows with disjoint exit sets. The next argument can retain many overlaps.

## 8. Packing near Isbell contacts

### Theorem 8. One point, many rows, and the equality test

Let \(D\) be strong in \(\mathcal Q_q\), take one point \((f,h)\in T(D)\), and put
\[
 E_i=\{y:f_i+h_y=D(i,y)\},\qquad
 U_i=\{z\ne i:\ D(z,y)\ge D(i,y)-1\text{ for all }y\in E_i\}.
 \tag{32}
\]
An empty contact set gives every \(z\ne i\). For \(S\ne\varnothing\), write \(s=|S|\) and \(b=\max_z|\{i\in S:z\in U_i\}|\). Then
\[
 v_q(D)\le(1+qb)/s .
 \tag{33}
\]
In particular \(s\ge qb+1\) certifies weighted CH. At this threshold equality holds precisely when \(s=qb+1\) and the following tests pass. Each \(j\in S\) has exactly \(b\) actual predecessors in \(S\). The vector \(u=M_{S,S}^{-1}\mathbf1\) is positive, and \(q\sum_{j\in O(i)\cap S}u_j\ge1\) for each \(i\notin S\). The unique maximizing law is then \(u\) extended by zero. Every strip incidence at an internal column from a selected row is an actual arc.

**Proof.** Any exit \(z\) of \(i\) belongs to \(U_i\) by the triangle inequality. Averaging the selected rows gives (33). If \(s>qb+1\) it is strict relative to one. At equality every exterior column has load at most \(qb/s<1\), so all maximizing mass lies on \(S\) and all selected rows bind. The determinant and adjugate observation after (1) shows that the resulting \(u\) has no zero entry. Every internal column must therefore bind as well. This forces exactly \(b\) predecessors and excludes any extra strip incidence there. Conversely those column sums equal \(s\), so summing \(M_{S,S}u=\mathbf1\) gives \(\sum u_j=1\). The exterior tests complete the proof. \(\square\)

**A sharp family and a strong prime separation.** On \(L_d\) take \(f=0,h=q\mathbf1\). Every row and column has a contact, and \(E_i=[i-d,i-1]\) in circular order. For \(y\in E_i\) the allowed interval for \(z\) is \([y+1,y+2d]\). Their intersection is \([i,i+d]\), as is also seen by taking the union of the excluded intervals \([y-(q-2)d,y]\). Thus \(U_i=O(i)\). All \(n\) rows give \(b=d\) and equality. The contact pattern is the furthest-distance layer, and the strip calculation only consults that layer and the next one.

For \(d\ge4\) add an independent copy \(x\) of vertex zero with the same external incidences and then omit just \(x\to2\). Projection to the old graph preserves arcs. The new graph is strong, has girth \(g_0\) and is irregular. For \(i\ne0\) old,
\[
 D(i,x)=D(i,0),\quad D(x,i)=D(0,i)+[i=2],\quad
 D(0,x)=D(x,0)=q+1 .
 \tag{34}
\]
Old distances persist by projection. Change the last target to \(x\) for the first identity. From \(x\), steps \(d\) first and a possible remainder last avoid the deletion for every displacement greater than \(d\). The missing arc has a route through 1. A full turn realizes each of the last two distances, with the lower bound given by projection.

Take \(f_0=f_x=1\), all other \(f_i=0\), and \(h=q\mathbf1\). The two copies contact each other. Every old column has a nonzero-label old row at distance \(q\), and the new column is covered. Thus (17) holds. Select only the old rows. Row zero has the single contact \(x\), so its strip recovers precisely its exits. At another old row the old contacts persist, with \(x\) added if zero was a contact. The new test then agrees on old points other than zero, already excluded at zero by its own contact. For the prospective target \(x\), if zero is a contact then the \(x\)-contact excludes \(x\). Otherwise (34) can create a new admissibility only through the old test at \(y=2\). For 2 to exclude zero requires \((q-2)d\ge2\), hence \((q-2)d\ge4\) since \(d\ge4\). Thus zero is strictly inside the excluded interval \([2-(q-2)d,2]\). At least one neighboring contact is present and its translated interval still excludes zero. Thus the new target passes exactly where the old zero passed. Each selected strip is exactly its row of exits, and all multiplicities are \(d\).

Equality would require the unique uniform law on old vertices, which gives row \(x\) only \(q(d-1)/n<1\). So \(v_q<1\). The all-vertex uniform dual fails at column 1 of indegree \(d+1\), and \(q+1\) disjoint rows would use at least \((q+1)d-1>n+1\) targets. To check primeness, a proper module has an exterior predecessor and so projects into \(d\) consecutive positions. For distinct extreme projected positions \(a,b\) in this interval, old vertex \(a-d\) lies outside it because \(n>2d\). It sees the first position, including either copy there, and misses the last. The only remaining possible nonsingleton module is the pair of copies, distinguished by vertex 2. This proves the separation in the prime class.

### A dimension obstruction using only one cycle and two probes

There is also a way to certify a cycle packing from the dimension itself. Let \(C=(c_i)_{i\bmod g}\) be a shortest cycle in a strong graph. Then \(\dim T(D)\ge g\). For exterior \(y,z\), which may agree, form the \(g+1\) numbers
\[
 D(y,z),\qquad D(c_i,z)+D(y,c_{i-1})-(g-1)\quad(0\le i<g).
 \tag{34a}
\]
A unique largest number forces \(\dim T(D)\ge g+1\). Consequently if the dimension is \(g\) and each exterior \(z\) receiving more than \(\lfloor g/q\rfloor\) arcs from \(C\) admits a probe \(y\) giving a unique maximum, the uniform row law on \(C\) certifies \(v_q\le1\). Indeed there can be no such \(z\), and the internal loads are \((q+1)/g\).

**Proof.** For any square submatrix of distances with a unique maximum-sum permutation and positive matched entries, its order \(k\) is a lower bound on hull dimension. Reorder its columns to put the match on the diagonal of \(B\) and append a zero row and column indexed by \(*\). Uniqueness persists. Deleting \(*\) from a nontrivial permutation cycle cannot decrease the sum, and if deletion gives the identity the swap lost a positive diagonal entry. Every nontrivial simple cycle of difference weights \(B_{ij}-B_{jj}\) for edges \(j\to i\) thus has negative sum. Add the same sufficiently small positive rational to every weight, keeping all such sums negative. Maximum path weights from \(*\) are finite, since deleting cycles only helps. They give \(f_*=0\) and \(f_i-f_j>B_{ij}-B_{jj}\) for distinct indices. In particular \(0<f_i<B_{ii}\). With \(h_i=B_{ii}-f_i\) the matched inequalities bind and the others are strict. These \(k\) row values vary in an open box. Give unused coordinates large values and minimize their sum subject to the fixed coordinates and (16). All fixed coordinates are supported by contacts, so the extension is minimal. A finite union of projected faces of dimension below \(k\) cannot cover the open box, proving the bound.

On \(C\) the reverse match \(i\mapsto i-1\) is uniquely maximal since every one of its entries equals \(g-1\). Append row \(y\) and column \(z\). Relative to the old sum, matching \(y\) directly to \(z\) gives best gain \(D(y,z)\). Inserting \(c_i\to z,\ y\to c_{i-1}\) gives the other gains of (34a). For a general insertion \(c_i\to z,\ y\to c_j\) the remaining cycle rows lose at least \(t=[j+1-i]_g\), because the loss at a match \(a\to b\) is \([a-1-b]_g\) and the total is congruent to \(t\). By the two triangle inequalities along the cycle the gain is at most both listed gains at \(i\) and \(j+1\). Thus the largest listed value is the optimal gain and uniqueness is equivalent to a unique largest entry. All matched entries are positive in the unique case, since for \(y=z\) the other gains are nonnegative by the triangle inequality. Apply the submatrix bound. \(\square\)


## 9. What survives reversal

### Theorem 9. Minimal strong reversal pairs and one direction bit

For every \(q\ge2\) there is a strong prime \(D\in\mathcal Q_q\) of order \(q+3\) such that
\[
 v_q(D)=1,\qquad
 v_q(D^{\rm op})=
 \left(1+\frac{1-(-1/q)^{q+1}}{(q+1)^2}\right)^{-1}<1.
 \tag{35}
\]
No smaller strong graph in \(\mathcal Q_q\) has different values from its converse. Both members have
\[
 \delta_{\rm dir}=\delta_{\rm sym}=\tfrac12,\qquad
 H_{\rm mixed}=q+3,\qquad \dim K(\mathcal W_1)=3.
 \tag{36}
\]
The entire labeled round-trip matrix, the mixed ball sets at each radius, the unmarked wall pocset and the entire Isbell face poset agree, the last via exchange of shores. In particular all face numbers and cell dimensions agree.

**Construction and game.** Write \(m=q+1,\ p=m-1\). Start with the directed cycle on \(0,\ldots,p\). Add two vertices \(a,b\) and exactly
\[
 p\to a,\qquad a\to b,\qquad a,b\to0,1 .
 \tag{37}
\]
Every point reaches and is reached from the cycle. Assign \(a,b\) to phase zero. All edges advance by zero or one phase, and zero moves are acyclic. Thus girth is \(m\). A proper module of size at least two must lie in an outside out-row and have a common outside successor by strength. The only nonsingleton rows are \(\{0,a\},\{b,0,1\},\{0,1\}\). The pairs \(\{0,1\},\{b,1\}\) have no common successor. Vertex \(b\) distinguishes \(\{0,a\}\), and \(p\) distinguishes \(\{0,b\}\). This proves primeness in both orientations.

Uniform cycle mass in both roles gives cycle scores and loads one, exterior scores \(2q/m\) and exterior loads at most \(q/m\). In the converse put
\[
 r_0=0,\qquad r_j=(1-r_{j-1})/q=(1-(-1/q)^j)/m,\qquad
 S=\sum_{j=1}^m r_j=1+(1-(-1/q)^m)/m^2 .
 \tag{38}
\]
The last sum follows by a geometric series. Use the unnormalized column and row vectors
\[
\begin{array}{c|cccc}
 &0&i\ (1\le i<m)&a&b\\ \hline
 x&0&r_{m+1-i}&r_1&0\\
 y&0&r_{i-1}&r_{m-1}&r_m .
\end{array} \tag{39}
\]
Both sum to \(S\). In \((I+qA^\top)x\) rows \(a,b\) and every \(i\ge2\) give one by (38), while rows 0 and 1 receive at least \(qr_1=1\). In \((I+qA)y\) the entries are zero at 0, \(r_m\) at \(b\), and one elsewhere, again by the recurrence. Normalizing proves (35).

For minimal order, a nonsingleton strong graph contains a cycle of length at least \(m\). If a shortest cycle uses all vertices, it has no chord. The remaining possibility below \(m+2\) is a shortest \(m\)-cycle and one exterior \(z\). The nonempty sets of entrance indices \(i\to z\) and exit indices \(z\to j\) obey \([j-i]_m\in\{1,2\}\) by girth and absence of digons. If each is a singleton, reflection \(k\mapsto i+j-k\) with \(z\) fixed reverses the graph. Otherwise one side has size two and the other one, since different two-point translates have intersection at most one. The result is a cyclic join with a single two-point transitive phase. Reflect about that phase and exchange its two members to reverse every arc. A singleton graph is self-converse as well.

**Geometry.** Reversal transposes \(D\), exchanges the two ball families at each radius, and carries \((f,h)\) to \((h,f)\) with every inequality and pin correspondingly permuted. Thus the conclusions about whole structures follow directly, for any graph. We compute the scalars here to specify how small the defects can be.

Order the labels \(0,\ldots,p,a,b\), assign heights \(h(i)=i,\ h(a)=h(b)=m\), and write \(A_x=[x\in\{a,b\}]\). For distinct vertices the gauged distance is
\[
 D(x,y)+h(x)-h(y)=m[x>y]+[y=b]+A_x[y=0].
 \tag{40}
\]
Indeed the only entrance to \(a\) is from \(p\), and that to \(b\) is from \(a\). Both new vertices can go directly to 0 and 1. Routes between old vertices cannot improve on the cycle. These facts give (40), including \(D(b,a)=m\). For distinct \(x,y\ne w\), with \(\prec_w\) the linear order after cutting just after \(w\), (40) gives
\[
 P_w(x,y)=m[x\prec_w y]+[w=b]+A_x[w=0]+(A_w-A_x)[y=0].
 \tag{41}
\]
If \(w=0\) the correction to the order term is zero or one. If \(w\in\{a,b\}\) it is \([w=b]\) or one more. Otherwise it is zero or minus one. For a triple of distinct nonbase labels, transitivity bounds the deficit by one in all three instances. Adjacent coincidences cannot increase it, and for equal endpoints \(P_w(x,y)\le P_w(x,x)\) by the triangle inequality. At \(w=0,(x,y,z)=(2,a,1)\) the deficit is one. On distinct pairs the round trip is \(m+[x=b]+[y=b]\) plus one on pairs between 0 and \(\{a,b\}\). The first three terms contribute equally to all four-point sums on distinct vertices, and a pairing collects at most one extra unit. The set \(0,a,1,2\) realizes the gap. This proves both defect assertions.

All co-singletons occur among mixed balls. For \(1\le j<m\), vertex \(j\) is uniquely farthest into \(j-1\) at distance \(m-1\). Vertex 0 is uniquely farthest into \(b\) at \(m+1\). From \(b\) the uniquely farthest target is \(a\) at \(m\), and from 1 it is \(b\) at \(m\). Use radii one less than these maxima. The private omission bound proves (36) for the full family.

Finally the unit shores before quotienting by complements consist of consecutive pairs on the **linear** list \(0,\ldots,p,a,b\) and the four sets
\[
 L=\{p,0,a\},\quad O=\{p,0,a,b\},\quad
 M=\{a,b,0,1\},\quad N=\{b,0,1\}.
 \tag{42}
\]
Pair shores cross only at adjacent edges of the list. Among large shores at most two can cross since \(L\subset O,\ N\subset M\). A four-clique would need two adjacent edges both crossing a shore from each inclusion chain. Index the edges from zero. Membership changes for the first chain are confined to \(\{0,p-1,p+1\}\), and for the second to \(\{1,p,p+1\}\). Their intersection never contains consecutive indices. For the lower bound \(\{a,b\},L,N\) cross pairwise whenever \(L\cup N\) misses a vertex. If the union fills the list, \(p\) is the immediate successor of 1 and \(\{0,1\},\{1,p\},L\) cross pairwise. This proves (36).

**Minimal refinement for this pair.** Record whether a closed *forward* unit ball has size three. It does in (37), while all reverse unit balls there have sizes two or four. This single bit separates the two graphs. Zero added bits cannot distinguish equal data. For universal reconstruction one may retain every centered forward unit shore, since deleting its center recovers the corresponding row. No assertion that a single bit reconstructs arbitrary graphs is intended. \(\square\)


## 10. Finite verification and remaining questions

The proofs above quantify over every integer \(q\ge2\). The accompanying [standalone verifier](verify_astra_datg56.py) checks finite instances with integers and exact rational numbers. It needs only the Python standard library. The following counts describe its scope.

| Calculation | Finite checks |
|---|---|
| Intervals | 28 choices, \(2\le q\le8,\ 1\le d\le4\). Breadth-first distances, the full product table at one root, cyclic median obstruction, undirected classification, all single-radius crossing degrees and sharp complement covers. Full quadruple checks through order 16, direct Helly searches through order 10. |
| Substitution | 40 joins with independent, directed path and cyclic children. Direct distances and both four-point maxima compared with (5)–(7). Both ball directions checked against block traces. Private-witness inclusion-exclusion checked through order 9 and full unit cubulations through order 8. |
| Isbell faces | Six interval complexes and eight independent cyclic joins. Integral vertices, intersections of active sets, dimensions, Euler sums and every maximal mask, including mixed singleton pins. Two small reversal pairs checked by mapping every face in both directions. |
| Passage and widths | All 8,066 labeled strong orientations of simple graphs on three through five vertices, including 956 with zero defect and 124 noncycle two-sided antichains. Additional tests use ordered segments, double hits, ordered exits, disjoint path contractions, two joined copies of an interval, and six prime nested families with all deletions of the indicated size. |
| Isbell bounds | 18 irregular prime clone extensions, including every selected contact strip, the strictness argument and both failed elementary tests. The two-probe formula is compared with independent assignment maximization and counts of optimal permutations in 130 cases, 105 unique and 25 tied. |
| Reversal | Geometric identities for \(2\le q\le9\). Exact primal and dual scores, primality and all admissible smaller one-vertex attachments at six cutoffs. |

For example, in order of increasing face dimension the calculations give
\[
 \begin{array}{c|l}
 L_2,\ n=5 &(37,126,155,80,15)\\
 L_2,\ n=7 &(191,946,1876,1911,1057,301,35)\\
 (s_i)=(2,2,1)&(49,137,139,58,8)\\
 (s_i)=(2,2,2,2)&(502,2412,4970,5668,3836,1524,328,32,1)
 \end{array} \tag{43}
\]
In the second row there are 14 further maximal cells of dimension five in addition to the 35 cells of dimension six. Thus a top-dimensional count alone would lose part of the face structure.

The command from the project root is

```bash
/usr/bin/time -v env OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg56_directed_coarse_hyperbolic_cat0_helly_allq/verify_astra_datg56.py
```

The recorded run exited with status 0 in 6.07 seconds, with peak resident set 54,272 KiB and zero warnings. There were no `__pycache__` or `.pyc` artifacts in the study directory. Time and memory are observations of this run. They play no role in the proofs.

### Open problems

1. **Half-unit defect.** Does \(\delta_{\rm dir}\le1/2\) suffice for the weighted inequality without the diameter and girth assumptions in (29)? A sharp failure threshold for the inequality, with a graph above it having \(v_q>1\), would already give a counterexample to universal weighted CH. The threshold proved in (28) concerns cycle rigidity.
2. **Crossing cores.** Can the path obstruction in Theorem 7 be excluded when both punctured crossing graphs have small cubical dimension but contain long cycles? The 2-core argument by itself does not control the lengths of those cycles.
3. **Minimum hull dimension.** Does \(\dim T(D)=g\) force a shortest cycle admitting the uniform row certificate? Formula (34a) requires ties for every pair of exterior probes in this dimension. The missing step is to control how many cycle tails can point to a single exterior target under all these ties.
4. **Helly conditions with direction retained.** Which joint conditions on centered forward and reverse balls force a packing as in (32)–(33)? Theorem 9 precludes an equality test based only on their unmarked union, even with the entire unoriented face information specified there.

**Unrestricted all-\(q\) Caccetta–Häggkvist remains open.**
