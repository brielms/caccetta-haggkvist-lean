# Directed divisors, score skeletons and motivic zeta functions

**Directed Algebraic & Topological Graph Theory · Pillar 65 · All integers \(q\ge2\)**

## Abstract

A chip can move along an edge before it fires at a vertex. An input can vary in a valuation cone before one asks which score is smallest. We construct the compact quotient of the metric Picard group by outgoing firing, describe its rank loci and exhibit metric changes of gonality and failure of Riemann–Roch duality. On the analytic side a multiplicative score variety has a skeleton built from tripods. In its input chamber the **unweighted** bend set determines the value of every strong graph. The key normalization comes from the absence of digons.

We compute Kapranov series for directed configurations, colour quotients and marked return spaces. A single family of exceptional Fourier modes controls the arithmetic of the return probe on sharp intervals. Two different obstructions give weighted Caccetta–Häggkvist inequalities. One uses connected sublevel sets of harmonic functions. The other uses a missing point of an effective divisor locus and produces a whole family of feasible laws. Both are sharp on strong prime irregular graphs whose smallest feasible grid grows exponentially in the depth of a cyclic substitution. We give the exact limits of separation from earlier tests. In particular the full integer separation criterion already recognizes every feasible rational dual.

Finally, reversing one arc can change equality while preserving labelled configuration spaces, the entire metric rank theory at unit lengths and every unmarked rank distribution of the finite outgoing game.

## 1. The problem and the choice of structures

Throughout, \(D=(V,E)\) is finite, nonempty and simple. A positive closed directed walk of length at most \(q\) is forbidden. This is \(\mathrm{QFree}(q)\). Put \(n=|V|\), \(A_{ij}=[i\to j]\), \(O_i=\{j:i\to j\}\), \(I_j=\{i:i\to j\}\), \(d_i=|O_i|\), and \(L_D=\operatorname{diag}(d_i)-A\). Write \(\mathbf1\) for a column of ones, \(J=\mathbf1\mathbf1^t\), and \(\Delta_V=\{w\ge0:\mathbf1^tw=1\}\). Our matrices and game are
\[
 M=I+qA,\qquad C=M-J,\qquad
 v=v_q(D)=\max_{w\in\Delta_V}\min_i(Mw)_i
         =\min_{p\in\Delta_V}\max_j(M^tp)_j .                         \tag{1.1}
\]
For the equality, every pair of laws bounds the row minimum and column maximum by their pairing. If the compact convex hull of the rows misses the orthant with upper bounds \(a\mathbf1\), strict separation supplies a nonzero nonnegative normal by unboundedness below. Normalizing it gives a column law with every score above \(a\). Compactness gives both extrema. A dual at ceiling one proves weighted CH and, on uniform input,
\[
                        n\ge1+q\delta^+(D).                            \tag{1.2}
\]
This is the assertion of \(\mathrm{LiteralAllQCH}\ q\) on that graph. A law on a terminal component extends by zero. This includes singleton sinks.

First, \(\det M\equiv1\bmod q\) and every numerator in \(\operatorname{adj}(M)\mathbf1\) or its transposed version is \(1\bmod q\). Second, at any saddle of value one,
\[
 p_i>0\ \Longrightarrow\ (Mw)_i=1,\qquad
 w_j>0\ \Longrightarrow\ (M^tp)_j=1.                                \tag{1.3}
\]
These follow by reduction and pairing. If \(w>0\), they force \(p=M^{-t}\mathbf1>0\) and \(w=M^{-1}\mathbf1\). Equations (1.1)–(1.3) fix conventions shared with [Pillar 15, §1](../astra_datg15_operadic_substitution_and_grand_allq_unification/report.md). In \(B[H_i]\) retain internal arcs and put every possible arc from block \(i\) to block \(j\) for \(i\to j\) in \(B\). A walk closing across blocks projects, on removing internal steps, to a positive closed base walk. Thus the construction preserves freeness. Relations between leaves of a substitution tree are read at their first separating node. The interval \(I(N,d)\) has steps \(1,\ldots,d\) modulo \(N=qd+1\), with \(d\ge1\). A walk of at most \(q\) steps advances between 1 and \(qd\), proving freeness. Each row and column sum of \(M\) is \(N\).

The metric construction is a choice of equivalence. We retain ordinary edgewise principal divisors and impose outgoing vertex firing as well. We specify the closure operation because irrational lengths can make the algebraic quotient non-Hausdorff. This gives a different question from [finite outgoing gonality](../astra_datg12_tropical_geometry_chip_firing_and_directed_sandpiles_allq/report.md). For the classical background see [Gathmann–Kerber](https://arxiv.org/abs/math/0612129), [Mikhalkin–Zharkov](https://arxiv.org/abs/math/0612267) and the [directed chip-firing inequalities of Hujter and Tóthmérész](https://www.sciencedirect.com/science/article/pii/S0195669819300071). Our analytic space records linear scores as **orders of monomials**. Tropicalizing an additive linear form would generally take a minimum of input orders and lose the factor \(q\). We treat the additive geometry separately in §4. The certificates are in §5, the comparisons in §6 and the blindness and recovery results in §7.

## 2. A metric divisor theory with outgoing firing

### 2.1. The equivalence and its character lattice

A direction on a metric edge does not by itself change the conventional divisor of a piecewise linear function. The two slope contributions still cancel in the interior of a linear piece. We specify the extra relations and the topology explicitly. The model remembers the original vertices as firing sites. Subdivisions used to measure slopes introduce no new such sites.

Give each arc \(e\) a length \(l_e>0\) and glue its closed interval at its endpoints. Use one weak component at a time, with root \(o\). A divisor is a finite integral sum of points of this metric space, with degree the coefficient sum. First allow the divisors of continuous piecewise linear functions with integral slopes, taking the sum of outward slopes at each point. In the resulting degree-zero torus also kill the **closed** subgroup generated by the outgoing firings \(\sum_{v\to w}(w-v)\). Call the quotient \(\Gamma\). Two divisors are equivalent if their degrees agree and their difference vanishes in this quotient. Closure is part of the definition. It makes the quotient Hausdorff and has genuine consequences for irrational lengths. The usual metric background is developed by [Mikhalkin and Zharkov](https://arxiv.org/abs/math/0612267) and [Baker and Faber](https://arxiv.org/abs/0905.1679). We give the needed calculations below.

In this section \(B\) has columns \(e_{\rm head}-e_{\rm tail}\), \(O_{ev}=[v=\operatorname{tail}(e)]\), \(R=\operatorname{diag}(1/l_e)\), and \(Z_1=\ker B\cap\mathbb Z^E\). Thus \(BO=-L_D^t\). Let \(\mathbb T=\mathbb R/\mathbb Z\).

**Theorem 2.1 (periods and directions).** The character lattice and degree-zero group are
\[
 C=\{a\in\mathbb R^E:BRa=0,\ a\cdot Z_1\subseteq\mathbb Z,\ O^ta\in\mathbb Z^V\},
 \qquad \Gamma=\operatorname{Hom}(C,\mathbb T).                         \tag{2.1}
\]
Write \(u_e(a)=a_e\) as a real functional and \(b_v\) for the class of \(v-o\), obtained by summing signed \(u_e\)'s along any undirected path from \(o\) to \(v\), modulo integers. At fraction \(t\) along \(v\to w\), the class of the point minus \(o\) is
\[
                       b_v+t u_e\pmod{\operatorname{Hom}(C,\mathbb Z)}. \tag{2.2}
\]
On a strong graph all coordinates of every character are rational. If \(1/l_e=\sum_j c_{je}\alpha_j\) in a rational basis of the span of the reciprocal lengths, then the first test in (2.1) can there be replaced by all \(B\operatorname{diag}(c_{je})a=0\). In particular, independent reciprocal lengths give a trivial torus on every strong graph.

**Proof.** Connect a degree-zero divisor by an integral chain having that boundary, subdividing at the points used. Average its signed multiplicity on each original arc with respect to length. A different chain changes the averages by an integral circulation. The chain given by negative slopes of a potential has boundary its slope divisor and averages in \(R B^t\mathbb R^V\). Conversely if the averages lie in \(Z_1+R B^t\mathbb R^V\), subtract the circulation and integrate the negative multiplicities. Their full-edge integrals are consistent differences of vertex values, giving the required continuous potential. Arbitrary real averages are attained by full traversals and fractional segments with signs. Before outgoing firing the group is therefore
\[
              \mathbb R^E/(Z_1+R B^t\mathbb R^V).                     \tag{2.3}
\]
The real circulation space is complementary to the indicated vector subspace, since \(BRB^t\) vanishes only on constants by its sum of squares. Integral circulations span that space, as is seen by completing each nontree edge to a cycle in a spanning tree.

Adding the columns of \(O\) and taking the closure of the denominator gives (2.1). Here is the separation argument. A closed subgroup of a Euclidean space containing a full lattice is a vector subspace plus a lattice in its orthogonal complement. Indeed take a maximal vector subspace contained in the subgroup. The intersection with its orthogonal complement is discrete, since a sequence of nonzero elements tending to zero would, by taking a limit of unit directions and suitable integer multiples, give an extra line. It spans the complement, and a parallelepiped of independent spanning elements meets the discrete group in finitely many points. Thus it is a full lattice there. The dual lattice separates the quotient and gives every circle coordinate upon choosing bases. Apply this after quotienting the vector space in (2.3). Pairing with a partial traversal proves (2.2).

On a strong graph \(L_D\) has kernel the constants, since a maximum propagates along all exits. Hence the columns of \(O\) together with integral cycles span \(\mathbb Q^E\), by applying \(B\). Their integral pairings force \(a\) rational. Separating rational coefficients proves the remaining claims. \(\square\)

The marked degree-\(k\) class of a divisor \(F\) is \((k,z)\) with \(z=[F-ko]\). It is winnable if represented by a nonnegative divisor. Its rank \(r_D(F)\) is the least degree of an effective subtraction making it unwinnable, minus one. The Brill–Noether locus \(W_k^r\) consists of classes of rank at least \(r\), and gonality is the first degree admitting rank one. On disconnected graphs use multidegrees and the product of component groups. The rank is the minimum of component ranks, since the first failing subtraction can be concentrated on a single component. A one-point component has rank \(\max(-1,k)\).

### 2.2. Exact polyhedral calculation and substitution

Let \(P_0=\{0\}\), \(P_j=\varnothing\) for \(j<0\), and take \(P_j\) for \(j>0\) to be the union, over nonnegative arc multiplicities \(m_e\) of sum at most \(j\), of the following projected boxes, padding with root chips.
\[
      \sum_e m_e b_{\operatorname{tail}(e)}
                  +\sum_e[0,m_e]u_e\quad\text{in }\Gamma.             \tag{2.4}
\]
This gives the whole rank function, including special classes on boundaries.

**Theorem 2.2 (all degrees).** In the degree chart at \(o\), for \(r\ge0\),
\[
 W_k^r=\Gamma\setminus\big((\Gamma\setminus P_{k-r})+P_r\big),
 \qquad
 r_D(k,z)=\max\big(\{-1\}\cup\{0\le r\le k:z\in W_k^r\}\big).         \tag{2.5}
\]
These are finite polyhedral operations. On strong graphs the polyhedra in lattice coordinates are rational. Let \(s=\dim\Gamma\). Choose \(s\) independent directions and positive integers \(p_e\) with \(p_e u_e\) integral on \(C\), possible in the strong case. Then \(P_N=\Gamma\) for \(N=\sum p_e\), and gonality is at most \(N+1\).

**Proof.** Sums of parameters of \(m\) points on a closed unit interval fill \([0,m]\). Thus (2.4) is exactly the effective image. A failing subtraction of degree at most \(r\) can be padded to degree \(r\), giving (2.5). In a lattice basis cut the finitely many bounded boxes after linear projection by the integer translates of a unit cube that they meet. Split complements by all supporting hyperplanes, retaining relative interiors and boundary cells separately. Sums of two such cells are obtained by eliminating their coordinates in linear inequalities with the prescribed strict or weak signs. In one elimination every lower bound must be below every upper bound, strictly if either bound is strict. Repeating gives the exact finite computation including faces. Finally the chosen multiples span a full-dimensional sublattice, so their parallelepiped projects onto the torus. Translating it by the prescribed tail marks does not change that conclusion. \(\square\)

Here is an operadic version of the calculation. It allows arbitrary external lengths. For a substitution \(G[H_i]\), retain the full internal edge coordinates \(a_i\) and for \(i\to j\) a rectangular array \(a_{ij}(x,y)\) on the cross arcs. Write \(f_e=a_e/l_e\). Impose the following tests at every \(x\in H_i\).
\[
\begin{aligned}
 (B_i f_i)_x
  +\sum_{j\to i}\sum_y f_{ji}(y,x)
  -\sum_{i\to j}\sum_y f_{ij}(x,y)&=0,\\
 (O_i^t a_i)_x+\sum_{i\to j}\sum_y a_{ij}(x,y)&\in\mathbb Z,\\
 a_i(x,y)&\equiv b'_{iy}-b'_{ix}\pmod1,\\
 a_{ij}(x,y)&\equiv b'_{jy}-b'_{ix}\pmod1 .
\end{aligned}                                                        \tag{2.6}
\]
The third line ranges over internal arcs. In the last two lines one common system of phases \(b'\) must exist, with one root fixed to zero per component. These are precisely (2.1), since path integration modulo one is consistent exactly when all signed cycles pair integrally. In (2.4) split the degree among the internal arc lists and the cross rectangles and take the union of the sums of their boxes at those degrees, using the global phases \(b'\) as functions of the character. Every subdivision of a multiplicity vector by arc list is unique, proving this rule and its associativity under reparenthesizing with the same final lengths. Crucially, internal divergence and outgoing totals are retained until gluing. Taking the quotient torus of each child first would set its boundary currents to zero.

For unit lengths one can reduce the input further. Put
\[
 U=BB^t,\qquad G_V=\mathbb Z_0^V/(U\mathbb Z^V+L_D^t\mathbb Z^V).
                                                                        \tag{2.7}
\]
The vertex marks generate exactly \(G_V\). Indeed, if an integral chain lies in \(Z_1+B^t\mathbb R^V+O\mathbb Z^V\), the gradient in it is integral and hence comes from integral vertex values by path integration. The denominator is already closed, since the subspace and generators are rational. Taking the boundary proves the claim in both directions. Equivalently, take vertex phases modulo one annihilated by \(U\) and \(L_D\), fixing the root. Lift their differences to a real gradient and correct its integral divergence by an integral chain on a spanning tree. This gives a character, and all other lifts differ by \(Z_1\). The phase list is finite since a reduced \(U\) is nonsingular. Together with (2.4)–(2.6) this computes every unit-metric rank by finite rational operations, also when the vertex marks survive.

The orientation really enters (2.7). On an even cycle of length \(2(q+1)\) a cyclic orientation identifies all vertices by outgoing firing. For the alternating source-sink orientation each outgoing firing is an undirected firing or zero. The vertex group is then cyclic of order \(2(q+1)\), since successive differences are equal and their sum vanishes, with the order attained by the labels modulo the length. Both orientations obey the cutoff.

### 2.3. Vanishing vertex marks and a rank obstruction to duality

Suppose now that lengths are one and \(G_V=0\). Then \(C=Z_1\), since every full traversal pairs integrally and every integral circulation is a character. Write \(g=|E|-|V|+1\). For \(S\subseteq E\) let \(T_S\) be the subtorus spanned by the directions \(u_e\) for \(e\in S\). Its dimension is the rank of their restrictions to real cycles. Each segment in (2.2) now sweeps its whole circle or a point. In particular the following data are unchanged under any reorientation keeping the marks zero, with the natural identification of cycle lattices by sign changes.

**Theorem 2.3 (subtorus ranks).** For \(0\le r\le k\),
\[
 P_k=\bigcup_{|S|\le k} T_S,\qquad
 W_k^r=\bigcap_{|S|\le r}\ 
       \bigcup_{\substack{|T|\le k-r\\T_S\subseteq T_T}}T_T .
                                                                        \tag{2.8}
\]
For \(k\ge0\) the root multiple has rank \(\max(\lfloor k/2\rfloor,k-g)\). If \(g>0\) the gonality is two. All classes have rank \(k-g\) for \(k\ge2g-1\) when \(g>0\).

**Proof.** The effective image is immediate. A translate of a connected subtorus contained in a finite union of subtori lies in one of them. Otherwise each intersection has lower dimension, as seen by lifting a small open patch to a vector space. Apply this to \(z-T_S\) in (2.5). For zero mark the required largest dimension of \(T_S\) is \(\min(r,g)\), attained on nontree edges. Thus the test is \(k-r\ge\min(r,g)\). For \(g>0\), \(P_1\) is not a singleton, prohibiting degree-one rank one. Also \(P_g=\Gamma\) and \(P_{g-1}\ne\Gamma\) by dimension. These facts give the last assertion by testing \(r=k-g\) and \(r=k-g+1\). \(\square\)

**Tight intervals.** For \(I(n,d)\), \(n=qd+1\), let \(N_j=1+X+\cdots+X^{j-1}\), \(B_d=d+(d-1)X+\cdots+X^{d-1}\), \(B_d^*=X^{d-1}B_d(1/X)\). The exact unit-metric vertex group is
\[
 G_V=\mathbb Z[X]/(N_n,B_d,B_d^*).
                                                                        \tag{2.9}
\]
Indeed the degree-zero lattice is the image of multiplication by \(1-X\) on the cyclic ring, with kernel generated by \(N_n\). Balance gives \(U=L_D+L_D^t\), and the two firing polynomials are \((1-X)B_d\) and its reversal up to a unit. Since \(d\) is prime to \(n\), \(N_d\) is a unit modulo \(N_n\), by multiplying by \(N_a(X^d)\) for \(ad\equiv1\pmod n\). Thus \(B_d+B_d^*=(d+1)N_d\) kills \(d+1\) in the quotient. Now \((1-X)B_d=d+1-N_{d+1}\) shows that whenever \(\gcd(n,d+1)=1\) the group vanishes. This includes \(d=c(q-1)\) for each positive integer \(c\). For the other parameters (2.9) and the lifting procedure after (2.7) supply the full finite input to (2.4)–(2.5). In the vanishing case (2.8) alone computes every rank with \(g=n(d-1)+1\).

**Theorem 2.4 (no dualizing class even on balanced tight intervals).** At unit lengths, for every \(d\ge3\) with \(\gcd(qd+1,d+1)=1\), including \(d=3(q-1)\), there is no divisor \(K\) and constant \(g'\) giving
\[
           r_D(F)-r_D(K-F)=\deg F+1-g'\quad\text{for all }F.           \tag{2.10}
\]
This concerns the metric quotient just defined. The classical metric Riemann–Roch theorem and the [directed finite firing inequalities of Hujter and Tóthmérész](https://arxiv.org/abs/1511.03568) use different equivalences.

**Proof.** Large degree forces \(g'=g\) by Theorem 2.3. Applying the identity twice forces \(\deg K=2g-2\), and \(F=0\) forces \(r_D(K)=g-1\). By (2.8) the mark of \(K\) lies in each of the coordinate hyperplane tori formed by omitting one nontree edge from a nontree basis. Indeed a containing torus of dimension at most \(g-1\) must coincide with that hyperplane torus. These directions form an integral basis dual to the fundamental cycles, so the mark is zero.

Consider the two-torsion mark \(z\) assigning half the signed traversal sum modulo one to every cycle. It belongs to \(T_S\) precisely when the graph after deleting \(S\) is bipartite. Necessity follows by testing an odd cycle disjoint from \(S\). Conversely a two-coloring on the remainder gives a gradient of phases \(0,1/2\) agreeing with the half-cochain there. Subtract this gradient. Thus the first effective degree of \(z\) is the minimum edge deletion number \(f\) for bipartiteness. In particular \(f\le g\). Each of the \(n\) consecutive cliques of order \(d+1\) requires at least \(\lfloor d^2/4\rfloor\) deletions, since a bipartite graph on \(d+1\) vertices has at most \(\lfloor(d+1)^2/4\rfloor\) edges. Each edge occurs at most \(d\) times, as \(n\ge2d+1\). Hence
\[
                f\ge n\lfloor d^2/4\rfloor/d>(n-1)/2.                 \tag{2.11}
\]
A simple graph without an even cycle has cycle rank at most \((n-1)/2\). Indeed three internally disjoint paths between two vertices contain two of the same parity. Two distinct cycles sharing an edge would give such paths, by taking an excursion of one off the other. Consequently the cycles are edge-disjoint, and deleting one edge per cycle leaves a forest of the same component count. Each cycle uses at least two distinct remaining forest edges, proving the bound.

For every \(|S|\le g-f\) the remainder has cycle rank at least \(f\), hence contains an even simple cycle \(C_0\). Its evaluation kernel in \(\Gamma\) contains both \(T_S\) and \(z\) and is a torus generated by \(g-1\) edge directions. To see this, extend the cycle minus one edge to a spanning tree and omit the distinguished chord from the nontree basis. By (2.8),
\[
             r_D(f-1,z)=-1,\qquad r_D(2g-1-f,-z)\ge g-f.              \tag{2.12}
\]
Equation (2.10) would give the second rank as \(g-f-1\). This contradiction excludes even a freely chosen canonical class. \(\square\)

### 2.4. Small degrees, cycle towers and metric jumps

Here is a second exact rank formula, useful when the vertex marks in (2.7) survive. Throughout this paragraph lengths are one. Let \(\lambda\) be the undirected edge connectivity and \(2k<\lambda\). For an effective degree-\(k\) representative sum the fractional positions of its interior chips separately on each edge and take fractional parts \(\alpha_e\). Replace the interior chips on an edge by one chip at \(\alpha_e\) if positive, the floor of the position sum in head chips, and the balance in tail chips. Denote the resulting vertex part by \(Y\), and put \(Z=\{e:\alpha_e=0\}\).

**Theorem 2.5 (extra endpoint cost).** All effective representatives have the same \(\alpha\) and the same class of \(Y\) in the vertex quotient. Write \(\sim_V\) for (2.7) at equal degrees and \(\partial_+ e\) for the sum of the two endpoints. Rank at least \(r\) is equivalent to the following finite test.
\[
 \begin{gathered}
 \text{For each }S\subseteq Z,\ |S|\le r,\quad
 \text{and each effective vertex divisor }F,\ \deg F=r-|S|,\\
       Y-F-\sum_{e\in S}\partial_+e\ \sim_V\ \text{an effective vertex divisor}.
 \end{gathered}                                                        \tag{2.13}
\]
For a class without a given effective representative, (2.4) first decides effectivity and supplies one by solving the linear inequalities on any successful box.

**Proof.** The union of the interior supports of two representatives uses at most \(2k\) edges. Deleting them leaves a connected spanning graph. Probe each such edge by the integral circulation given by that edge and a return path in the remainder. This character pairs integrally with every vertex mark. It reads exactly the difference of the two position sums on that edge modulo one. Hence the fractional parts agree. The replacement preserves (2.2), proving the assertion about \(Y\).

Demanding one interior chip on each edge of \(S\) and the vertex divisor \(F\) proves necessity. After replacement, a positive number of interior chips with integer total position gives at least one chip at each endpoint. For sufficiency, on any demanded edge let \(b>0\) be the number of demanded interior chips, \(t\in(0,b)\) their position sum. Add a chip at \(\{\alpha_e-t\}\) if that fraction is nonzero. The replacement now retains the prescribed fractional chip and uses \(j=\lceil t-\alpha_e\rceil\) head chips and
\(b+[\{\alpha_e-t\}\ne0]-[\alpha_e\ne0]-j\) tail chips. These numbers are nonnegative. If \(\alpha_e=0\), both are positive and their sum is at most \(b+1\). Otherwise their sum is at most \(b\). Charge the two endpoints on each demanded zero-phase edge separately. The remaining cost, including vertex demands, is at most \(r-|S|\), so can be padded in (2.13). Reversing the replacement supplies all demands. \(\square\)

**Theorem 2.6 (cycle towers).** Take a strong base on \(m>1\) vertices and substitute consistently oriented cycles of length \(h=q+1\) at its vertices. This includes iterated towers by taking the preceding level as base. Give internal edges length one and take the external reciprocal lengths together with \(1\) linearly independent over \(\mathbb Q\). Then \(\Gamma=\mathbb T^m\), all vertex marks vanish, and for \(s=|\{i:z_i\ne0\}|\),
\[
 \begin{aligned}
       r_D(k,z)&=\max\{-1,\lfloor(k-s)/2\rfloor,k-m\},\\
       W_k^r&=\{z:r+\min(m,s+r)\le k\}\qquad(r\ge0).
 \end{aligned}                                                         \tag{2.14}
\]
Gonality is two and \(K=(2m-2,0)\) satisfies (2.10) with \(g'=m\). At the all-unit metric on the same graph, gonality is at least \(h+1\). With all reciprocal lengths independent it is one.

**Proof.** In (2.1) every external coordinate vanishes by rational independence. Internal coordinates are constant on each cycle by divergence and integral by outgoing firing. Thus each internal circle contributes one independent character. The external graph is connected, so all vertices have zero mark. One chip supplies any one phase. After \(r\) subtractions the largest attainable number of nonzero phases is \(\min(m,s+r)\), by filling fresh coordinates and padding at vertices. This proves (2.14). In the rank maximum, replacing \(k\) by \(2m-2-k\) and adding \(k+1-m\) exchanges the outer two terms and preserves the middle term. This proves duality. The formulas also apply to a single directed unit cycle with \(m=1\), directly by (2.1).

At unit lengths the undirected edge connectivity is at least \(2h+2\). A split fiber has at least two internal cut edges and at least \(h\) cut edges to each of two distinct adjacent fibers, by completeness and the existence of both an incoming and an outgoing neighbor. An unsplit nontrivial cut crosses at least two complete rectangles by strong connectivity. In (2.7), the total chips in each fiber modulo \(h\) are invariant, since every cross interaction is with a whole fiber. Suppose rank one occurs at \(k\le h\). Apply (2.13). The vertex part has positive degree by the vertex demands, so fewer than \(h\) edges have nonzero phase. Each fiber therefore has a zero-phase internal edge, and there is a zero-phase cross edge. If all fiber residues of \(Y\) are zero, every effective vertex representative is supported in one fiber, contradicting the cross-edge demand. Otherwise the fiber totals are uniquely fixed by their residues and total degree at most \(h\). Each must be at least two by the internal demands. Strong connectivity gives a directed simple cycle, so \(m\ge h\) by the cutoff. This is impossible. The last metric assertion follows from Theorem 2.1. \(\square\)

For clarity, the following gives explicit finite input for **every** degree on the all-unit tower, including degrees outside (2.13). In each fiber write the vertex phases as \(p_i+F_{ij}w_i\), where
\[
 a_i=1+h d_i^+(G),\quad F_{ij}=\sum_{b=0}^{j-1}a_i^b,\quad
 F_{ih}w_i=0,\qquad S_i=h p_i+\sum_{j=0}^{h-1}F_{ij}w_i.              \tag{2.15}
\]
Here \(S_i\) is a phase sum and \(G\) denotes the base. Solve
\[
 (a_i-1)p_i-w_i-\sum_{i\to k}S_k=0,\qquad
 (1+h d_i^-(G))(p_i+F_{ij}w_i)
 -(p_i+F_{i,j-1\bmod h}w_i)-\sum_{k\to i}S_k=0                       \tag{2.16}
\]
in \(\mathbb T\), fixing one \(p_i=0\). Indeed subtracting successive outgoing equations forces the successive phase differences to be \(a_i^j w_i\), with the wrap condition shown. The first outgoing equation and all reverse equations are exactly (2.16), since \(U=L_D+L_{D^{\rm op}}\). These \(2m\) scalar variables replace \(mh\) vertex variables. For a finite enumeration they may all be taken in \(\frac1{\det U_o}\mathbb Z/\mathbb Z\), by the adjugate of the principal deletion \(U_o\). Lift as after (2.7) and use (2.4)–(2.5). For intervals one may use the same denominator bound with outgoing and reverse window sums. These calculations use both full-arc periods and the fractional position of each interior demand. The finite outgoing ranks alone, as in [Pillar 12](../astra_datg12_tropical_geometry_chip_firing_and_directed_sandpiles_allq/report.md) and [Pillar 54](../astra_datg54_directed_arithmetic_geometry_artin_l_jacobians_allq/report.md), do not determine the metric jumps on a fixed tower.

### 2.5. The exceptional lengths at unit scale

The same gcd that controls the integral vertex quotient will control the exceptional eigenspace in §4. In this subsection put \(r_0=d+1,\ b=\gcd(n,r_0)\), with \(n=qd+1\).

**Theorem 2.7.** For \(b=1\) the group in (2.9) vanishes. For \(b\ge2\) it is
\[
 G_V\simeq (\mathbb Z/r_0)^{b-2}\oplus\mathbb Z/(r_0/b).              \tag{2.17}
\]
At \(d\ge2\) exactly the labels in the same residue class modulo \(b\) have equal marks. The metric gonality equals two if and only if \(G_V=0\). For \(d=2,\ b=3\) it equals three. More generally write \(S\) for the set of degree-one vertex marks and \(a_i\) for the mark at \(i\). For every \(2\le k<d\) there is a rank-one or higher class of degree \(k\) exactly when
\[
                 \bigcap_{i\to j}\big(a_i+a_j+(k-2)S\big)
                         \ne\varnothing,                              \tag{2.18}
\]
where \(0S=\{0\}\). In every degree, nonemptiness of the intersection suffices.

*Proof.* Work modulo \(r_0\) in (2.9), justified by the annihilation there. The reciprocal polynomial is redundant, and \(B_d=-N'_{r_0}\) by comparing coefficients. The ideal contains \(N_{r_0}\). The identity \(N_u=N_v+X^vN_{u-v}\) for \(u\ge v\), or equivalently \(N_u=N_{u-v}+X^{u-v}N_v\), gives \((N_n,N_{r_0})=(N_b)\) by Euclidean subtraction. Differentiating \(N_{r_0}=N_b N_{r_0/b}(X^b)\) leaves \((r_0/b)N'_b\) modulo \(N_b\). Thus for \(b\ge2\) we have a free module of rank \(b-1\) over \(\mathbb Z/r_0\), divided by the ideal of this last element. Multiplication by \(X\) fixes the element by differentiating \((1-X)N_b=1-X^b\). The ideal is therefore additively cyclic. After eliminating \(X^{b-1}\) the polynomial \(XN'_b\) has coefficients \(j-(b-1)\) for \(0\le j\le b-2\), including a unit \(-1\). A basis change yields (2.17).

A difference of vertices at positive displacement \(s\) is represented up to a unit by \(N_s\). Reduce \(s\) modulo \(b\). For \(1\le s<b-1\) the last coefficient is zero, so membership in the cyclic ideal would force the whole vector to vanish. For \(s=b-1\) all coefficients are one. This cannot be a multiple of the displayed vector when \(b\ge3\), by comparing the last two entries. For \(b=2\) the ideal consists of multiples of \(r_0/2\), excluding one if \(d\ge2\). This proves the mark assertion.

The unit graph has edge connectivity \(2d\). For a proper nonempty vertex set with smaller side of size \(s\le d\), simplicity bounds its cut below by \(s(2d-s+1)\ge2d\). To include larger sides, use the translation action. Take a smallest-cardinality side \(A_0\) among all minimum cuts, so \(|A_0|\le n/2\). Its translates are equal or disjoint. Otherwise their intersection is nonempty and their union proper, and cut submodularity would make the intersection another minimum side. Submodularity follows by counting edges between the two set differences twice in the excess. Translating \(A_0\) to contain zero, every translate by one of its members equals it, so it is a subgroup. If of size \(s>1\) and index \(a\ge2\), each vertex has at most \(2\lfloor d/a\rfloor\) internal neighbors. The cut is at least \(2s(d-\lfloor d/a\rfloor)\ge2d\). A singleton realizes the bound.

Suppose \(d\ge2\). No two distinct edge directions in the metric torus are proportional. Removing those edges leaves a connected graph, so a cycle testing one and avoiding the other exists in each direction. On the circle generated by \(u_e\) the period in fractional edge units is the order of the endpoint difference. Indeed any period is integral by testing a simple cycle using \(e\), and an integer traverse adds that difference. The intersection of the direction circle with the vertex group is likewise exactly the cyclic subgroup of that difference, by the same integral cycle test.

A degree-two rank-one mark \(z\) requires \(z-P_1\subseteq P_1\). The reflected segment of every edge must lie in its own segment, since other directions intersect it in at most finitely many points by lifting bounded segments to the covering vector space. For different endpoint marks the segment is a proper arc, so reflection interchanges endpoints and \(z\) is their sum. For equal marks \(a_i=a_j\) the whole circle occurs, requiring \(z-2a_i\) in its direction circle. If \(b\ge3\), the triangle on \(0,1,2\) already demands distinct sums. If \(b=2\), the edge \(0\to1\) forces \(z=a_1\ne0\) while \(0\to2\) forces \(z\) into a circle having trivial intersection with the vertex group. This excludes rank one in degree two, and degree one is impossible since \(P_1\) contains a genuine segment. For collapsed marks Theorem 2.3 applies, also when \(d=1\).

To prove sufficiency in (2.18) use a vertex class with the common mark. For any desired point on an edge, the two endpoints can be replaced by that point and the point at complementary fraction. This also covers vertex demands. For necessity at \(k<d\), take an effective representative of rank at least one. For each edge whose phase is zero, (2.13) forces the endpoint demand on its vertex part. For a nonzero phase replace the residual fractional chip by a vertex chip at its **tail** on every such edge to obtain a vertex divisor of degree \(k\). This keeps all the zero-phase endpoint demands feasible. To guarantee the other demands as well one must use both ends. Indeed the vertex part itself has rank at least one against vertex demands by (2.13). For any one of the nonzero-phase edges demand its head from that part, and use the newly inserted tail chip on that edge. This supplies both endpoints as required. When \(d=2,b=3\), the three marks exhaust the group of order three. The intersection at \(k=3\) is then the entire group. \(\square\)

**Corollary 2.8.** If \(b=2\) and \(d\ge3\), gonality is three for \(d=3\) and four for every larger \(d\).

*Proof.* Here \(d\) is odd, \(G_V\) is cyclic of order \((d+1)/2\), and \(S=\{0,1\}\) after choosing the second mark as generator, since the marks generate. Steps one and two give all endpoint sums \(0,1,2\) modulo this order. At \(d=3\) a single residual chip spans the group. For \(d\ge5\) no translate of the two-element set \(-S\) contains all three sums. Thus (2.18) fails at three, while at four the common mark 2 works. Theorem 2.7 rules out degree two. \(\square\)

## 3. The marked analytic score space

### 3.1. A faithful skeleton with boundary branches

Use a complete nontrivially valued algebraically closed non-Archimedean field of residue characteristic zero. Put \(\nu=-\log|\cdot|\). Real radii are allowed for seminorms. The skeleton here is for a specified very affine embedding. For background on analytic skeleta and tropical supports see [Gubler–Rabinoff–Werner](https://www.numdam.org/item/AIF_2017__67_5_1905_0/). Define \(m_i=M_{i,:}\) and take the following graph in a torus, all displayed coordinates invertible,
\[
 {\cal M}_q(D):\qquad b_j=1-x_j,\qquad y_i=x^{m_i},\qquad s=\prod_j x_j .
                                                                    \tag{3.1}
\]
This is the space of multiplicative inputs with a marked unit in every input line, all score characters and the budget character. Its class is \((\mathbb L-2)^n\). The unpunctured version omits the \(b\)'s and allows \(x_j=1\).

**Theorem 3.1.** Let \(T\) be the fan of three rays \((1,0),(0,1),(-1,-1)\) at zero. The tropicalization equals the following embedded strong deformation retract in valuation coordinates,
\[
 (a,b')\in T^n,\qquad c=Ma,\quad l=\mathbf1^ta .                      \tag{3.2}
\]
Here \(a=\nu x,b'=\nu b,c=\nu y,l=\nu s\). It has \(3^k\binom nk\) relatively open \(k\)-cones, with incidence by replacing chosen rays by origins. Every maximal weight is one. For any \(k\)-cone write its primitive edge vectors as columns of \(U\). A transverse slice of its interior by \(k\) character equations with exponent rows \(R\) has local lattice multiplicity \(|\det(RU)|\). In particular, the full score projection on the positive input chamber has degree \(|\det M|\).

*Proof.* The triangle inequality applied to \(x_j+(1-x_j)=1\) forces the tripod. For a prescribed point, use the product Gauss norm in \(x_j-e_j\), centred at \(e_j=1\) on the positive \(b'_j\) ray and at \(0\) otherwise. Take radius \(r_j=\min(|x_j|,|1-x_j|)\) given by the prescribed moduli. Evaluate a polynomial by the maximum modulus of its translated coefficients times the corresponding radius monomials. This is multiplicative. In a product of two polynomials take the lexicographically last maximum-weight term of each. Their product has no other contribution of that weight to the same exponent. This norm gives the required coordinates, extends by localization, and varies continuously, since at the common endpoint the two closed unit discs coincide.

Here are details of the retraction, including points with dependent residues. A Berkovich point is a multiplicative seminorm extending the field norm. In the fraction field of its coordinate ring modulo the kernel use the induced norm and denote the inputs by \(\bar x\). For \(0\le t\le1\) evaluate \(f(\bar x+Z)\) by the Gauss norm of radii \(tr_j\), using the original point at \(t=0\). This keeps the norms of \(x_j,1-x_j\) fixed, so localization is harmless. Continuity follows from finitely many polynomial Taylor coefficients for each polynomial. At \(t=1\) translation by \(\bar x-e\) preserves the Gauss norm, by expansion in each direction followed by inverse translation. This gives the stated section. Points of the section are fixed for all \(t\), by the same expansion bound and the constant term in \(Z\). Dropping punctures gives the identical proof with radii \(|x_j|\) and centres zero.

On a top cone each leading relation is \(b_j=1,\ x_j=1\) or \(x_j+b_j=0\) in residue coordinates, together with the monomial graph. These give a single reduced translated subtorus. No extra initial equations occur since the independent nonzero residue parameters lift freely by solving the linear equations and then the character equations. One can work at value-group points dense in the cone. At a codimension-one wall the three outgoing vectors sum to zero modulo the wall lattice, by (3.2). They are primitive by projection to input pairs. This proves balancing. The parameter lattice of any face is saturated for the same reason. On its orbit of ray parameters, with the remaining residual parameters fixed generically, the slice has character matrix \(RU\). Unimodular changes of variables and equations diagonalize this matrix over the integers, giving the product of the nonzero absolute diagonal entries as the length of the finite fiber. This proves the multiplicity and the asserted degree. \(\square\)

### 3.2. Sections, slopes and intersections

Use the unpunctured input torus for the Laurent polynomial \(F=\sum_i x^{m_i}\). Its section on the Gauss skeleton is
\[
 f(a)=\nu_{\rm Gauss}F=\min_i m_i a,\quad
 K_S=\{a:m_i a=m_j a\le m_k a\ (i,j\in S,\ k\in V)\},\quad
 {\cal B}=\bigcup_{|S|=2} K_S .                                      \tag{3.3}
\]
Each \(S\) here is nonempty. The \(K_S\) form a complete fan with reversed inclusion, dimension \(n-|S|+1\) and common line \(M^{-1}\mathbb R\mathbf1\). Indeed change real variables to \(Ma\). The subdivision on (3.2) is obtained by intersecting with the tripod cones and pulling back by \(a\). This is a subdivision for the function of the **input orders**. On a puncture branch the residue \(x_i=1\) can cause further cancellation in a general polynomial. We make the zero-locus claim on the unpunctured torus.

**Theorem 3.2.** The tropical zero set of \(F\) is exactly \({\cal B}\) with unit facet weights. The simultaneous tie of the rows in \(S\) has binomial intersection multiplicity
\[
 \mu_S=\gcd\{|\det H_{:,J'}|: |J'|=|S|-1\},\qquad
 H=(m_i-m_{i_0})_{i\in S\setminus\{i_0\}},\quad i_0\in S .           \tag{3.4}
\]
This is the index for the indicated independent ratio equations. For the full tie it is the gcd of the entries of \(\operatorname{adj}(M)\mathbf1\) in absolute value.

*Proof.* A unique least term cannot cancel. Conversely for value-group input orders having a tie, prescribe \(y_i\) of the required orders summing to zero. Leave one minimum term to be solved for and choose the other leading units to avoid cancellation at the minimum. Lift the resulting \(y\)'s through the isogeny \(M\) by integral diagonalization and extraction of roots. Invertibility fixes the input orders. Closure gives the real fan, by rationality of its cones. At a double minimum the initial binomial has primitive exponent difference. Indeed at least one of \(i\to j,j\to i\) is absent, so one diagonal column gives difference \(\pm1\). Such a binomial cuts one reduced torus translate. For a triple tie, in the saturated rank-two normal slice, the three successive gradient differences sum to zero. Rotating covectors to tangent vectors by a unimodular area form gives the three primitive outgoing rays up to a common sign, since the three gradients are vertices of a triangle in cyclic order. This proves balancing, including after subdivision. For the equations \(x^{m_i-m_{i_0}}=\lambda_i\) their differences are independent by invertibility. Smith reduction gives the number of components translating the connected kernel, equivalently the transverse lattice index. The product of Smith entries is the gcd in (3.4) because elementary operations preserve the ideal of maximal minors. For the full tie subtract the base row from all others and expand the determinant with a column replaced by ones along that column. These are exactly the signed maximal minors. The interpretation as transverse tropical intersection is the usual [lattice convention](https://arxiv.org/abs/1309.7064). \(\square\)

For example on \(I(N,d)\) the full tie has index \(|\det M|/N\) by regularity. Write \(s_i=\prod_{u\in H_i} x_u\), \(l_i=\nu s_i\), and use superscripts for child data. Then
\[
 \begin{split}
 y_{iu}&=y^i_u\prod_{i\to j}s_j^q,\qquad s=\prod_i s_i,\qquad
 c_{iu}=c^i_u+q\sum_{i\to j}l_j,\\
 f_{B[H]}(a)&=\min_i\left(f_i(a_i)+q\sum_{i\to j}l_j\right).
 \end{split}                                                         \tag{3.5}
\]
Each identity follows by substitution into (3.1). Select the minimizing blocks and take the union of their minimizing child sets. For any intersection index, add to each extended child row the correction \(q\sum_{i\to j}\mathbf1_{H_j}^t\) in the full input lattice, then apply (3.4). Taking block totals uses the unpunctured base, since products can be one. The child tripod coordinates are retained. These operations commute with relabelling and reassociation because each pair contributes at its first separating node. On the input Gauss section centred at zero the block products have independent Gauss norms, since distinct block monomials pull back to distinct monomials. On puncture branches the product point need not be Gauss. There we compose with the unpunctured retraction, which preserves the valuations in (3.5).

### 3.3. The positive chamber and its boundary

Let \(P_t=\{a\in\Delta_V:f(a)\ge t\}\). On the positive input chamber the character \(y_i/s\) has order \((Ca)_i\). For integer \(u\) and \(b>0\), the wall \(m_i a=(u/b)l\) is the tropicalization of \(y_i^b=s^u\) when the exponent difference is nonzero, by the same binomial argument. An identically zero difference imposes no wall. Thus \(P_1\) is the intersection in the simplex of the closed nonnegative sides of these character walls. In particular
\[
 v=\max_{\Delta_V} f=\max\{t:P_t\ne\varnothing\},\qquad
 v>1\quad\Longleftrightarrow\quad
 \exists a>0,\ \mathbf1^ta=1,\ Ca>0.                                \tag{3.6}
\]
A strict allocation can be mixed slightly with the uniform input, proving the last assertion.

The coordinate-minimal part of \(\{a\ge0:Ma\ge\mathbf1\}\) consists exactly of the points for which every positive coordinate occurs with positive coefficient in at least one tight row. Indeed that row prevents a decrease. In the absence of such a row the finitely many positive slacks allow a small decrease. The minimum budget on this boundary is \(1/v\), by scaling in both directions and compact truncation, since \(v\ge1/n\). Inside the open simplex the points of \(P_t\) with a binding nonconstant row are precisely its relative frontier there. Perturb such a row down or use a strict neighbourhood for the finitely many nonconstant rows.

At a hypothetical induced-minimal failure \(H=C^{-1}\) exists and is nonnegative. Indeed any strict law \(a\) is positive by restriction to its support. If \(Cz\ge0\) and some coordinate of \(z\) is negative, the first zero along \(a+sz\) gives a nonzero nonnegative vector with strictly positive image on a proper support, a contradiction after normalization. Both signs of a kernel vector must therefore vanish, and solving for unit images proves the claim. Put \(b_i=\mathbf1^t H e_i>0\). In the parameters \(\lambda\in\Delta_V\) the entire closed feasible region at one, with its sections, is
\[
 a=\sum_i\lambda_i H e_i/b_i,\qquad
 f(a)-1=\min_i\lambda_i/b_i,\qquad
 v=1+\frac1{\sum_i b_i}.                                              \tag{3.7}
\]
Indeed \(\lambda_i=b_i(Ca)_i\). The maximum uses \(\lambda_i\) proportional to \(b_i\). This recovers the simplex of [Pillar 19, Theorem 16](../astra_datg19_polyhedral_tropical_ehrhart_lorentzian_allq/report.md) and gives its whole tropical subdivision. Insert in each face the point with \(\lambda_i=b_i/\sum_{j\in S}b_j\) on the face support \(S\) and zero elsewhere. A maximal flag gives one simplex, with order prescribed by the successive sizes of \(\lambda_i/b_i\). Indeed subtract the smallest positive ratio times the \(b\)-vector restricted to its current positive support and repeat. This expresses each point uniquely in the relative interior of a flag simplex by its distinct positive levels. The lower-envelope cells group these simplices by their least indices. Thus the boundary is stratified by the vanishing character orders, with all tie indices given by (3.4). No minimal failure is assumed to exist.

One must specify the domain for positive harmonic sections. On the whole fan (3.2), a function affine on the product cones and balanced in every tripod variable, bounded below, is constant. Fix all other variables. All three infinite slopes must be nonnegative and sum to zero. Varying the fixed variables proves the claim. On the closed input chamber, however, the homogeneous affine sections nonnegative there form a cone with minimal rays \(a\mapsto a_j\). Indeed the axis evaluations are arbitrary nonnegative coefficients, and a section with two positive coefficients decomposes. Normalizing at \(\mathbf1\) gives a simplex with these extreme points. The budget has coefficient one on every such ray. A convex combination of score characters in order coordinates lies below the budget exactly when it does so on this minimal positive boundary, with boundary values \(M^tp\). Thus the variational ceiling on these rays is precisely (1.1). This distinction between global harmonicity and positivity on a chamber is essential for the tree construction in §5.

## 4. Motives of colours, returns and scores

A restriction of the short-trace equations to a free support is vacuous. We first keep the support fixed, then probe it with two variable markings. The difference is arithmetic. The marked return spaces below split into elementary pieces over a splitting field, yet on **every** tight interval their point counts can see the field of definition of the score eigenlines.

### 4.1. Conventions and a zeta calculation

We use reduced quasi-projective varieties, with constructible sets interpreted by finite disjoint locally closed decompositions. In \(K_0(\mathrm{Var}_k)\) we add along a closed set and its complement, multiply by Cartesian product and write \(\mathbb L=[\mathbb A^1]\). Unless specified otherwise the formulas for classes use a perfect field \(k\), including finite fields. Kapranov series in the ordinary Grothendieck ring are asserted here in characteristic zero. We use the usual geometric symmetric product, as in the [power structure of Gusein-Zade, Luengo and Melle-Hernández](https://arxiv.org/abs/math/0605467).

**Lemma 4.1 (zeta rule).** For a finite étale scheme \(S\), put \(B_S(z)=\sum_{m\ge0}[\operatorname{Sym}^m S]z^m\). If a finite expression for a class is \([X]=\sum_{a,S} c_{a,S}[S]\mathbb L^a\) with \(c_{a,S}\in\mathbb Z\), \(a\ge0\), then
\[
 Z_{\rm mot}(X;t)=\sum_{m\ge0}[\operatorname{Sym}^m X]t^m
       =\prod_{a,S}B_S(\mathbb L^a t)^{c_{a,S}}.
 \tag{4.1}
\]
All these series are rational with unit constant denominators. In particular a polynomial \(\sum c_a\mathbb L^a\) gives \(\prod_a(1-\mathbb L^a t)^{-c_a}\).

*Proof.* A zero-cycle breaks uniquely into its parts on a closed set and its complement. At fixed degrees the corresponding stratum of the symmetric product is the product of the two symmetric products, by taking the finite permutation quotient of the ordered strata. This gives additivity into the multiplicative group of series.

For any \(Y\), stratify \(\operatorname{Sym}^m Y\) by the multiplicities of the distinct support points. Over the cover ordering points of like multiplicity, the inverse image in \(\operatorname{Sym}^m(Y\times\mathbb A^1)\) is a product of affine spaces. Above a point of multiplicity \(b\) take the \(b\) coefficients below the leading term of the monic polynomial of the attached scalars. Indeed on the ordered tuple space the partition by equal base points is locally closed, and quotienting first by the permutations within each group gives precisely these coefficients by symmetric polynomials. The remaining free permutations exchange blocks of coefficients linearly. Descent therefore gives a vector bundle of rank \(m\) on each stratum. Equivalently its sheaf of sections is obtained by taking equivariant tuples on the finite étale ordering cover, which becomes free on that cover and hence is locally free. Here characteristic zero ensures the reduced locally closed quotients agree with the indicated strata, by averaging invariant lifts on affine charts. Trivialize the bundle piecewise and iterate for \(a\) lines. This proves (4.1).

For an explicit finite computation of \(B_S\), regard the \(b\) geometric points of \(S\) as a finite set with action of a finite splitting group \(G\). Symmetric powers are multisets with that action. Count the multisets fixed by each subgroup \(H\le G\). Their series is \(\prod_{O\in H\backslash S}(1-z^{|O|})^{-1}\), because multiplicity is constant on an orbit. These counts jointly distinguish virtual finite \(G\)-sets. Indeed the matrix of fixed-point counts on transitive sets \(G/J\), with subgroups indexed up to conjugacy, is triangular in subgroup order with nonzero diagonal, since a fixed coset requires containment in a conjugate of \(J\). For \(b>0\), multiplication by \((1-z^{b!})^b\) thus kills all sufficiently high coefficients already in virtual finite sets, since it does so in each count. Passing to finite étale schemes preserves sums and products. The empty set gives 1. This proves rationality including the nonsplit case. \(\square\)

Over a finite field of size \(Q\), evaluation of a class uses \(\mathbb L\mapsto Q\) and \([S]\mapsto |S(\mathbb F_Q)|\). Counting points on symmetric powers has its own direct interpretation over this field. Frobenius-invariant multisets are multisets of closed points weighted by residue degree. Expanding their Euler product by the formal logarithm gives \(\exp(\sum_{r\ge1}|X(\mathbb F_{Q^r})|t^r/r)\). In particular a polynomial count over extensions yields the corresponding product from (4.1) with \(\mathbb L=Q\). This argument needs no assertion about descent of symmetric-product strata in positive characteristic.

### 4.2. Directed configurations and substitution of colour classes

For \(x\in\mathbb A^V\) let \(\pi(x)\) group vertices with equal coordinates. Consider three loci.

* In \(P_D\) every arc has unequal ends.
* In \(U_D\) each colour induces an acyclic digraph.
* In \(F_D\) the quotient by colours is free. Retain loops for this test and merge parallel arcs. Thus \(F_D\subseteq P_D\subseteq U_D\).

These are conditions on geometric points given by Boolean combinations of equalities. Let \((z)_a=\prod_{j=0}^{a-1}(z-j)\). For \(T=P,U,F\), let \(a_T(j)\) count partitions into \(j\) nonempty classes satisfying its rule.

**Theorem 4.2 (colour calculus).** The class, with zeta series given by (4.1), is
\[
 [T_D]=\sum_{j=1}^n a_T(j)(\mathbb L)_j .
 \tag{4.2}
\]
On \(I(n,d)\), \(n=qd+1\), one has \([F_D]=(\mathbb L)_n\). The other two classes are
\[
 [T_D]=[X_0\cdots X_{n-1}]\!
 \left(1+\sum_{\varnothing\ne S\subseteq V:\ b_T(S)}\prod_{i\in S}X_i\right)^{\mathbb L},
 \quad
 b_P(S):\ \min\operatorname{gap}(S)>d,\qquad
 b_U(S):\ \max\operatorname{gap}(S)>d .
 \tag{4.3}
\]
Take the coefficient first with an indeterminate exponent, in the binomial expansion, then evaluate its integral polynomial at \(\mathbb L\). Gaps are the positive consecutive circular spacings, with singleton gap \(n\).

For \(D=B[H_i]\), form a partition inside each child. Group its blocks and those of the other children into unlabelled packets, with at most one block from any child per packet. Use the following tests and contribute \((\mathbb L)_{\#\text{packets}}\) for each success.

1. For \(P\) require internal independence and, per packet, independence of its index set in \(B\).
2. For \(U\) require internal acyclicity and, per packet, acyclicity of its index set in \(B\).
3. For \(F\) transport the internal quotient arcs to packets. For every \(i\to j\) in \(B\), add all arcs from packets meeting \(i\) to packets meeting \(j\). Test the resulting relation for freeness.

If every pair of base vertices is joined in at least one direction by a path of length at most \(q\), the third rule simplifies to
\[
 [F_D]=\sum_{j_1,\ldots,j_m}\left(\prod_i a_{F,H_i}(j_i)\right)
                   (\mathbb L)_{\sum_i j_i},
 \tag{4.4}
\]
where \(a_{F,H_i}\) denotes the partition count for child \(i\).

*Proof.* A fixed partition with \(j\) blocks gives the ordered configuration of \(j\) distinct scalars. Adding the next scalar deletes as many disjoint sections as there are previous points. This proves (4.2). A class of the interval contains an arc precisely when a gap is at most \(d\). It contains a directed cycle precisely when all gaps are at most \(d\). Indeed consecutive steps then give the cycle, whereas a gap longer than \(d\) prevents a forward walk in the class from winding even once. For a nonnegative integer exponent each factor in (4.3) chooses the support of one colour. The squarefree coefficient forces a partition with labelled colours, proving the polynomial identity and integrality. In a free quotient the ends of any positive walk of length at most \(q\) must have distinct colours. Every positive displacement in the interval is a sum of at most \(q\) steps in \([1,d]\), proving the formula for \(F\).

Packets describe an arbitrary global partition uniquely by restriction and reassembly. Directed joins give the first and third tests. In one packet a crossing cycle projects after deleting internal steps to a positive closed walk in the index set, and a base cycle lifts by taking any one vertex in each participating block. This proves the second test. Under the extra path hypothesis all packets must stay within children, by lifting base paths with prescribed endpoints. The quotient is then a substitution of the child quotients, which proves (4.4). \(\square\)

There is also a zero-dimensional orientation space, one rational point for each acyclic orientation of the underlying graph. Its class is \((-1)^n\chi(-1)\), where \(\chi(z)=\sum_j a_P(j)(z)_j\), giving zeta \((1-t)^{-(-1)^n\chi(-1)}\). To see this, sum over nonempty independent sets \(S\) required to be sources. Each acyclic orientation has a nonempty source set, so inclusion-exclusion gives the recursion with weights \((-1)^{|S|+1}\) times the count on \(V\setminus S\), initialized by 1 on the empty set. The same recursion follows by splitting colourings according to the support of one extra colour in \(\chi(z+1)\), then setting \(z=-1\). The empty graph here serves only as an initial value.

For an orientation-sensitive configuration with a fixed scalar shift, exclude \(x_j-x_i=1\) on every arc \(i\to j\). Its class is
\[
 \sum_{J\subseteq E:\ \text{all signed circuit sums in }J\text{ vanish in }k}
               (-1)^{|J|}\mathbb L^{c(J)} ,
 \tag{4.5}
\]
where \(c(J)\) counts weak components including isolates, and a traversal contributes \(+1\) with the arc and \(-1\) against it. Indeed on a spanning forest the imposed equations fix all values from one scalar per component. Each extra edge gives the indicated consistency test. Inclusion-exclusion proves (4.5), also for substitutions by taking \(J\) independently on all children and on all prescribed rectangular joins. In contrast with (4.2), small characteristics can change (4.5). On \(C_n\) only the full set tests a circuit, giving \((\mathbb L-1)^n-(-1)^n+(-1)^n\mathbb L[n=0\text{ in }k]\).

### 4.3. Traces with two markings

Allow arbitrary entries on the arcs and zero elsewhere. The vanishing of traces through \(q\) holds identically by the walk expansion, giving class \(\mathbb L^{|E|}\), or \((\mathbb L-1)^{|E|}\) for exact support. Here \(|E|=nd\) on the interval and \(|E|=\sum_i|E(H_i)|+\sum_{i\to j\text{ in }B}|H_i||H_j|\) on a substitution. To obtain more information, keep the binary matrix \(A\) and introduce two vectors \(u,v\). For \(1\le h\le n\) require the bordered determinant to agree with \(\det(I-zA)\) through degree \(h+1\). The comparison is given by
\[
 \det\!\left(I-z\begin{pmatrix}A&v\\u^t&0\end{pmatrix}\right)
   =\det(I-zA)\left(1-z^2\sum_{j\ge0}u^t A^j v\,z^j\right).
 \tag{4.6}
\]
The bordered matrix records an input and an output, with no freeness condition on the markings. The identity follows by eliminating the upper left block over formal series. Thus the locus \(Y_h(A)\) is exactly \(u^t A^jv=0\) for \(0\le j<h\). In characteristic zero this agrees with fixing the traces through \(h+1\), since the formal logarithmic derivative of \(\det(I-zT)\) is \(-\sum_{j\ge0}\operatorname{tr}(T^{j+1})z^j\) by cofactor differentiation. Use \(h=\min(n,q-1)\) for the short traces, with no further conditions once \(h=n\) by the characteristic recurrence. The next marking \(h=\min(n,q)\) preserves also the first possible return at length \(q+1\). The equations are unchanged by replacing \(A\) by \(M\) when \(q\ne0\) in \(k\), by triangular change of powers.

**Theorem 4.3 (return classes, including inseparable characteristic polynomials).** Let \(m_A\) be the monic minimal polynomial. Over a splitting field, for each monic divisor \(f\mid m_A\), compute
\[
 \nu(f)=\dim\ker f(A),\qquad
 R_f=\mathbb L^{\nu(f)}-\sum_{g\mid f,\ g\ne f}R_g .
 \tag{4.7}
\]
Then over that field
\[
 [Y_h(A)]=\mathbb L^{2n-h}+
    \sum_{\substack{f\mid m_A\\\deg f<h}}
          R_f\big(\mathbb L^{n-\deg f}-\mathbb L^{n-h}\big).
 \tag{4.8}
\]
Over the ground field, expand each \(R_f\) as a sum over strict divisibility chains \(f_0\prec\cdots\prec f_s=f\) weighted by \((-1)^s\mathbb L^{\nu(f_0)}\), including length zero. Group chains into Galois orbits, replacing each orbit by **one** copy of the weight multiplied by the class of its finite étale parameter scheme. Apply this to the entire summand of (4.8). This gives the class over \(k\) and, by (4.1), its characteristic-zero motivic zeta function. For finite-field counts one can instead run (4.7)–(4.8) on divisors defined over the counting field with \(\mathbb L=Q\).

*Proof.* The annihilator of \(v\) under polynomials in \(A\) has a monic generator \(f_v\mid m_A\), with generator 1 for the zero vector. The first \(\deg f_v\) iterates are independent by minimality and all later iterates are combinations of those. Consequently the space of \(u\)'s has dimension \(n-\min(h,\deg f_v)\). On every constant-rank stratum it is a vector bundle, by solving on opens with a specified nonzero pivot minor. Partitioning \(\ker f(A)\) by \(f_v\) proves (4.7). Taking the contribution of rank \(h\) as baseline and correcting the smaller ranks gives (4.8).

For descent, use the finite Galois set of geometric monic divisors, with multiplicities allowed in a divisor even when the polynomial has multiple roots. Perfection ensures the coefficients lie in a finite separable splitting extension. Over the finite étale space of chains, \(f_0(A)v=0\) gives a bundle of rank \(\nu(f_0)\) on each orbit. Partition it by the additional datum \(f_v\mid f_0\). This is a constructible partition over the base with the datum retained, since on a stratum of minimal degree \(j\) its coefficients are uniquely solved from the first \(j+1\) iterates using pivot minors. Chains with \(f_v\ne f_s\) cancel in pairs by inserting \(f_v\) at the beginning if absent, or removing it if present. These identifications commute with Galois and preserve the terminal factor in (4.8). Only \(f_v=f_0=f_s\) remains. This proves the descended formula without treating conjugate strata as rational points. Over a finite field a rational vector has a rational monic annihilator by uniqueness, giving the count version. \(\square\)

For arbitrary substitution these are finite formulas using only child matrices and base incidence. To specify a recursion retaining all Jordan information, let \(P^{(r)}_{ij}\) be the \(ij\) block of the \(r\)-th power. With \(\mathbf1_i\) the child column of ones,
\[
 P^{(0)}_{ij}=\begin{cases}I_{|H_i|}&i=j,\\0&i\ne j,\end{cases}\qquad
 P^{(r+1)}_{ij}=A_i P^{(r)}_{ij}
       +\mathbf1_i\sum_{i\to a\text{ in }B}\mathbf1_a^t P^{(r)}_{aj}.
 \tag{4.9}
\]
This is block multiplication. The first monic dependence, obtained by degree \(n\) at latest, gives \(m_A\). The same blocks compute the ranks in (4.7). Thus neither semisimplicity nor invertibility of a child is needed. As a simplification, if each child has both degree sums constant \(d_i\) and \(|H_i|\ne0\) in \(k\), the sum-zero spaces contribute the restrictions of \(A_i\) independently. The block constants contribute \(\operatorname{diag}(d_i)+A_B\operatorname{diag}(|H_i|)\). Indeed the joins annihilate the former spaces and act by the indicated totals on the latter. This direct sum adds kernel dimensions for every \(f\) and takes the least common multiple of the minimal polynomials. In particular it iterates on regular cycle towers whenever these size conditions hold.

### 4.4. Score strata and the split interval formula

In affine score space prescribe for each of any list of forms \(v_i,(Mv)_j,\sum_i v_i\) an equality to a scalar or the exclusion of such an equality. For the list \(C\) of forced equalities and list \(N\) of excluded equalities the class is
\[
 \sum_{J\subseteq N:\ C\cup J\ \mathrm{consistent}}
           (-1)^{|J|}\mathbb L^{n-\operatorname{rank}(C\cup J)} .
 \tag{4.10}
\]
The rank is that of the linear parts. This follows by inclusion-exclusion on affine solution spaces and applies with (4.9) at \(r=1\) or the cyclic interval rows. For instance in characteristic zero a specified score support of size \(s\) alone gives \((\mathbb L-1)^s\), since \(\det M\equiv1\pmod q\). Ranks and consistency must be recomputed in exceptional characteristics.

A different stratum tests proportional scores. Write \(E_D=\{([v],\lambda)\in\mathbb P^{n-1}\times\mathbb A^1:Mv=\lambda v\}_{\rm red}\). For \(S_j\) the finite étale set of distinct geometric eigenvalues of \(M\) of geometric multiplicity \(j\),
\[
 [E_D]=\sum_{j\ge1}[S_j](1+\mathbb L+\cdots+\mathbb L^{j-1}).
 \tag{4.11}
\]
Indeed the kernels form a vector bundle on each \(S_j\), whose projectivization has this class by affine cells. This also covers reduction to \(M=I\).

**Theorem 4.4 (exceptional frequency and arithmetic variation).** For \(n=qd+1\), set \(g=\gcd(n,d+1)\), \(b=g-1\). In characteristic zero over a splitting field, put
\[
 H(z)=(1+(\mathbb L-1)z)^{n-b}\big(1+(\mathbb L^b-1)z\big).         \tag{4.11a}
\]
Then
\[
 [Y_h(A)]=\sum_{j=0}^n [z^j]H(z)\,\mathbb L^{n-\min(j,h)},\qquad
 [E_D]=n-b+[\mathbb P^{b-1}],
 \tag{4.12}
\]
where \(\mathbb P^{-1}\) is empty. Over \(\mathbb Q\), the last class is instead
\[
 [\mu_n]-[\mu_g]+1+[\mathbb P^{b-1}].
 \tag{4.13}
\]
Here \(\mu_a\) is the scheme of \(a\)-th roots of unity. On every such interval \(E_D\), and also \(Y_h\) for every \(2\le h\le n\), fail polynomial point count even after removing any finite set of rational primes. Their classes over \(\mathbb Q\) are not polynomials in \(\mathbb L\). For \(h=1\) the return class is always \(\mathbb L^n+(\mathbb L^n-1)\mathbb L^{n-1}\).

*Proof.* Diagonalize the cyclic shift using the vectors \((\zeta^i)_i\) for \(\zeta^n=1\), independent by the Vandermonde determinant. The eigenvalues of \(A\) are \(P(\zeta)=\zeta+\cdots+\zeta^d\). Work first in \(\mathbb C\). None is zero since \(\gcd(n,d)=1\). The ratio \(P(\zeta)/\overline{P(\zeta)}=\zeta^{d+1}\) shows that equal values must have the same \(c=\zeta^{d+1}\). If \(c\ne1\), then \((\zeta-c)/(1-\zeta)\) determines \(\zeta\) uniquely. For \(c=1\) the trivial root gives \(d\), while all other roots give \(-1\). This proves the multiplicities, and the assertions transport to characteristic zero by the algebraic identities. Since \(M\) takes eigenvalues to \(1+qP(\zeta)\), the nonexceptional eigenvalues correspond Galois-equivariantly to \(\mu_n\setminus(\mu_g\setminus\{1\})\). The exceptional space when present is rational. This proves (4.13). Over a splitting field a vector has annihilator degree equal to the number of eigenspaces with nonzero projection. The generating polynomial for this number by classes is precisely \(H\). The rank calculation in Theorem 4.3 gives (4.12), and for \(h=1\) it suffices to distinguish the zero vector.

Exclude primes dividing \(qn\) and the finitely many prime divisors of norms of nonzero differences of the characteristic-zero eigenvalues. The same multiplicity pattern persists. In a field of size \(Q\) at such a prime, let \(e_1,\ldots,e_s\) be the Frobenius orbit lengths on the \(n-b\) simple labels outside the exceptional group. The exact count uses (4.12) with
\[
 H_Q(z)=\big(1+(Q^b-1)z\big)\prod_{a=1}^s\big(1+(Q^{e_a}-1)z^{e_a}\big).
 \tag{4.14}
\]
Indeed each orbit subspace is defined over the counting field as the kernel of its irreducible eigenvalue factor, with dimension \(e_a\). A rational vector projects nontrivially on all geometric lines of this orbit or none, by Frobenius. In (4.11) only fixed eigenvalues contribute.

There are primes outside any prescribed finite exceptional list with \(p\not\equiv1\pmod n\). Take a large multiple of \(n\) and of all listed primes, subtract one, and use that \(-1\ne1\pmod n\) to find such a prime factor. A primitive \(n\)-th root lies outside \(\mu_g\) since \(d+1<n\), so Frobenius at this prime moves some simple label. Over infinitely many extensions all labels split. Any single counting polynomial must therefore coincide identically with the split expression. At the base prime the count of eigenlines is strictly smaller. For returns compare a factor of degree \(e>1\) with \(e\) split factors. Their constant terms agree and their total nonconstant weights agree. Splitting moves positive weight from degree \(e\) to smaller positive degrees, including 1. The multiplier \(Q^{n-\min(j,h)}\) is nonincreasing, with a strict gain from \(e\) to 1 when \(h\ge2\). All other factors have constant term 1 and nonnegative coefficients, so the full gain is strict. This proves failure of polynomial count. A polynomial class over \(\mathbb Q\) would yield the same polynomial count outside finitely many primes. Indeed a class equality uses a finite combination of scissor relations, products and isomorphisms, and all defining equations, covers, maps and inverses in that combination spread out after clearing finitely many denominators. Reduction and counting then give the forbidden identity. \(\square\)

For clarity about the word *Tate*, over a splitting field the results give more than a polynomial class. For colours one deletes diagonals in affine spaces. For affine scores and shifts one deletes affine subspaces. In (4.7) a kernel loses a finite union of linear subspaces, and the remaining construction uses vector bundles. Thus in characteristic zero the compactly supported motives lie in the triangulated category generated by Tate objects, by the localization triangle for a closed set and its complement and the affine bundle formula. For a union of subspaces apply localization recursively to their intersections. Over the ground field the same arguments with finite étale parameters give Artin–Tate objects by the chain stratification in Theorem 4.3. Here one can induct on annihilator degree over each finite étale parameter space, removing the strata of proper divisors with their unique minimal divisor retained.

The nonsplit obstruction is genuine even for the zero-dimensional part of (4.13). Its degree-zero étale cohomology contains the nontrivial permutation action on primitive roots. In the usual rational mixed Tate category over a number field, étale realization has only Tate twists as simple constituents, since this property holds for the generators and is preserved by triangles and summands. A nonzero power of the cyclotomic character has infinite image over \(\mathbb Q\), as the degrees of the cyclotomic extensions of prime-power order are unbounded. Thus a finite-image representation with this Tate property must be trivial by semisimplicity of finite group representations in characteristic zero. This excludes mixed Tate for \(E_D\) over \(\mathbb Q\). The same negative conclusion holds for \(Y_h\) when \(h\ge2\). Indeed the alternating compactly supported étale realization is additive by the exact sequence for a closed subset and multiplicative by Künneth. On the explicit étale-times-affine expressions of Theorem 4.3, the trace of a power of geometric Frobenius at a good prime away from the coefficient prime evaluates each finite set by its fixed points and \(\mathbb L\) by the residue size raised to that power. Exclude the finitely many additional primes at which the scissor identities fail to spread out. These traces therefore give the counts just proved. A mixed Tate object would give a single Laurent polynomial in the field size, also excluded by the infinitely many split extensions and strict drop at the base prime. For the general Artin–Tate framework see [Scholbach, *Mixed Artin–Tate motives over number rings*](https://arxiv.org/abs/1003.1267). These motivic statements use the standard localization, bundle and realization formalism. The class, zeta and counting proofs above are independent of that formalism.

## 5. Two geometric obstructions to a strict input

### 5.1. Harmonic sublevel sets on a tree

Use a finite metric tree \(T_0\) with at least two leaves, each marked by a row \(i\). Labels may repeat and rows may be absent. It can be used inside a Berkovich line. For rational lengths normalized so that a chosen field parameter has order one, root the tree at an internal point, take a disc of radius one and choose disjoint subdiscs in distinct residue directions at each branching. A descendant at length \(b\) has radius \(e^{-b}\) times that of its parent, realized by extracting roots. The Gauss points along a nested pair of discs form the edge parameterized by log radius. Different residue choices have the parent as their smallest common disc. These facts follow by the ultrametric inequality and construct the required subtree. General real lengths may be used as metric data alone.

Let \(p_i(z)\) be continuous and affine on each edge, with leaf values the indicators of label \(i\) and outgoing slopes summing to zero at each internal vertex. Define
\[
 h_j(z)=p_j(z)+q\sum_{i\in I_j}p_i(z),\quad
 G_j=\{z:h_j(z)\le1\},\quad
 L_j=\{\text{leaves with label outside }I_j\}.                        \tag{5.1}
\]
The \(h_j\) extend the slopes of the score characters along the input axes, read one row at a time. Equivalently the map to the simplex of dual input orders \(p(z)\) pulls back the orders of the transposed score characters. With rational lengths a common scaling makes all slopes integral. The following test involves only individual harmonic extensions and pair incidences of leaves. It prescribes no observation point or law.

**Theorem 5.1 (harmonic certificate).** Suppose each \(L_j\) is nonempty, \(L_j\cap L_k\ne\varnothing\) for every pair, and \(h_j\le1\) at all tree vertices in the hull of \(L_j\). Then \(v\le1\). When every row occurs, the leaf conditions are automatic. More generally it suffices that all \(G_j\) be nonempty connected sets intersecting pairwise.

Let \(K=\bigcap_jG_j\), let \(S\) be the labels represented with positive harmonic measure somewhere on \(K\), and let \(J_0\) consist of the columns identically at one on \(K\). Equality holds exactly when
\[
 w\in\Delta_V,\qquad \operatorname{supp}w\subseteq J_0,\qquad
 (Mw)_S=\mathbf1_S,\qquad (Mw)_{V\setminus S}\ge\mathbf1_{V\setminus S}
                                                                    \tag{5.2}
\]
is solvable. These solutions are the whole optimal face in the equality case. If \(K\) contains a nonleaf, \(S\) consists of all occurring labels. If also \(J_0\subseteq S\), there is at most one candidate, \(w_S=M_{SS}^{-1}\mathbf1_S\), zero elsewhere.

*Proof.* An interior value is the average of its neighbors with weights proportional to reciprocal edge lengths. A global maximum attained in the interior propagates to the boundary. Applied to a solution with zero boundary values this proves uniqueness, hence existence by the square system. The same principle gives \(p_i\ge0\), strict positivity in the interior for each occurring label, and \(\sum p_i=1\). The assertion on interiors includes open edges by interpolation.

The hull hypothesis puts the entire hull in \(G_j\). Each complementary branch has a single attachment and all its leaves at value \(q\). Along any path away from the attachment the extension is nondecreasing, by applying the minimum principle beyond each successive point. Thus \(G_j\) is connected. Conversely connectivity implies the hull test because its safe leaves are exactly \(L_j\). If all labels occur then either \(j\) or \(k\) is safe for both columns, by the absence of digons.

Closed connected subsets of a finite tree intersect jointly if they intersect pairwise. Root the tree arbitrarily. Each such set has a unique nearest point to the root, lying on the root path to every point of the set, by the unique path property. The deepest of these nearest points belongs to every set, by considering a point in the intersection with its own set. Thus \(K\ne\varnothing\), and every \(p(z)\) on \(K\) is feasible. Apply (1.3) at **every** such point to obtain (5.2). Conversely a solution proves the lower bound one. The principal matrix in the last assertion is invertible by reduction modulo \(q\). \(\square\)

If for each column there is some point of \(K\) where its load is below one, averaging at most \(n\) such points gives strict slack everywhere. No individual point needs to be strict. Allowing a star of arbitrary resistances would encode arbitrary positive rational weights at its centre. The applications below use branching trees with a fixed resistance rule and verify whole subtrees.

### 5.2. A missing effective class in a cyclic orbit

Use a connected unit-length directed curve \(X\) as in §2 with collapsed vertex marks and cycle dimension \(g>0\). It may be an auxiliary free graph. Mark on it one set \(F_i\) of edges for each row of \(D\), possibly empty. In the tangent space of its Picard torus define
\[
 V_i=\operatorname{span}_{\mathbb R}\{u_e:e\in F_i\},\quad
 V_S=\sum_{i\in S}V_i,\quad \rho(S)=\dim V_S,\qquad \rho(V)=g .         \tag{5.3}
\]
Subscripts \(i\) and \(\{i\}\) agree. A basis of \(S\) means edges of \(\bigcup_{i\in S}F_i\) whose directions are a basis of \(V_S\). For each head \(j\) choose a vertex-preserving directed isometry \(\tau_j\) with \(\tau_j^q=1\). Use one basis of \(\{j\}\) and one of \(I_j\). Make a list of the former edges and the images of the latter under \(\tau_j^a\) for \(0\le a<q\). Choose a point independently in the interior of each listed edge, retaining repetitions in the list. Let \(D_j\) be their sum. Our condition is
\[
                          r_X(D_j-o)=-1\qquad(j\in V).                \tag{5.4}
\]
Only one choice of points per head is required. This is a test in the complement of \(W^0_{\deg D_j-1}(X)\). It is equivalent, for existence of the points, to the directness of
\[
                  V_j+\sum_{a=0}^{q-1}(\tau_j)_*^a V_{I_j}.           \tag{5.5}
\]
In particular it can be checked entirely by ranks of restrictions of ordinary cycles. Distinct predecessors can have dependent directions.

**Theorem 5.2 (divisor certificate).** Under (5.3)–(5.4), every ordering \(\pi\) of the rows gives a feasible law
\[
 p_i^\pi=\frac{\rho(S_i^\pi\cup\{i\})-\rho(S_i^\pi)}g,\qquad
 S_i^\pi=\{\text{rows preceding }i\}.                                 \tag{5.6}
\]
In particular \(v\le1\). Put \(S=\{i:V_i\ne0\}\) and define \(J_0\) by the simultaneous requirements
\[
 \rho(j)+q\rho(I_j)=g,\qquad
 V_j\cap V_{V\setminus\{j\}}=0,\qquad
 V_{I_j}\cap V_{V\setminus I_j}=0 .                                   \tag{5.7}
\]
Here \(\rho(j)=\rho(\{j\})\). The full equality criterion is again (5.2) with these \(S,J_0\). Every column in the support of an attaining law therefore exhibits a missing class at degree exactly \(g-1\), and its \(q+1\) summands in (5.5) fill the tangent space. If an attaining law is positive, all row spaces form a direct sum, none vanish, and both optimal laws are unique.

*Proof.* If the list of \(k\) directions is dependent, take a spanning sublist of at most \(k-1\). Formula (2.8) puts the mark of \(D_j\) in the corresponding effective locus, so (5.4) fails. If independent, varying the positions sweeps a relatively open patch of a \(k\)-dimensional torus. The union of all tori generated by at most \(k-1\) edges misses some point of this patch by dimension. This proves the equivalence, also for an empty list by negative degree. In particular (5.4) implies \(\rho(j)+q\rho(I_j)\le g\). A test only of this numerical inequality would forget the incidences of all the translated directions.

The numerators in (5.6) are nonnegative and telescope to \(g\) in total. Each increment is the dimension of \(V_i\) minus that of its intersection with the preceding span. Enlarging that span cannot increase the increment. For a set \(U\), deleting all earlier rows outside \(U\) therefore bounds \(gp^\pi(U)\) by \(\rho(U)\). Equality holds for **all** orders exactly when \(V_U\cap V_{V\setminus U}=0\). Necessity follows by putting the complement first, and sufficiency by direct addition. Applying the two bounds at \(j\) and \(I_j\) gives the ceiling one. They bind together for all orders exactly in (5.7). Every nonzero row space contributes positively in some order by putting it first. Pairing with all orders proves the equality criterion and the degree assertion. A positive attaining law makes (5.7) universal. The individual intersection tests imply a direct sum, and (1.3) and the modular argument of §1 give positivity and uniqueness of the dual and uniqueness of the primal. \(\square\)

This test concerns the failure of a **single subtraction** on orbit divisors, with different prescribed points at different heads. The rank-one criterion of [Pillar 54, Theorem 5](../astra_datg54_directed_arithmetic_geometry_artin_l_jacobians_allq/report.md) controls every representative of one finite outgoing system and gives a full-support law. The distinction matters on the prime examples below. A tree can describe exponentially small masses with linearly many branches. A curve passing (5.4) always supplies an integral grid of size \(g\). We determine exactly how large \(g\) must be on the examples.

### 5.3. Dependence, rigidity of the tree and the cost of arbitrary data

The use of a span in (5.3) has consequences even in a small geometric system. Take \(m=q+1\) independent pairs joined completely to the next pair around a cycle. On the bouquet of \(m\) directed \(m\)-cycles give both labels of pair \(i\) the first edge of petal \(i\). For a target in pair \(i\), fix petal \(i\) and cycle the other \(q\) petals. The incoming span has dimension one. Halfway points on the listed edges give all \(m\) nonzero phases, so (5.4) holds. Every numerical bound \(\rho(j)+q\rho(I_j)=m\) binds, yet the first intersection in (5.7) fails everywhere. Thus \(J_0=\varnothing\). The different orders choose one representative in each pair, and their average gives the strict uniform saddle of value \((1+2q)/(2m)\). This illustrates why equality requires the intersection conditions.

There is also a local constraint peculiar to the harmonic test. Suppose \(K\) contains a point \(z\) where \(h_j(z)=1\) for a column used by an optimal input of value one. Subdivide there if necessary. Any branch at \(z\) with positive outgoing slope for \(h_j\) has **only** leaves labelled by predecessors of \(j\). A safe leaf on that branch would contradict connectedness of \(G_j\). Conversely a branch with only predecessor leaves has strictly positive slope by the minimum principle and its constant boundary \(q\). At a vertex of \(K\) where such a branch exists there must also be a negative slope if the vertex is internal. This describes the possible placement of each active column's predecessor sets in a fixed tree, a condition not imposed by its mass inequality alone.

For precision about scope let \(b_*\) be the smallest common denominator of a feasible dual, or infinity if there is none. The least possible cycle dimension in (5.4) over **unrestricted** auxiliary curves and markings is exactly \(b_*\). Theorem 5.2 proves the lower bound. Given integral masses \(x_i\) of total \(b_*\), take \(b_*\) petals as above and allocate disjoint sets of \(x_i\) petals to row \(i\). At \(j\) the incoming petals have number \(k\) with \(qk+x_j\le b_*\). Choose \(q-1\) additional disjoint sets of \(k\) outside both these sets and the diagonal petals. Rotate the \(q\) sets by position, fixing everything else. The halfway points certify (5.4), including the empty case. Likewise a star with edge lengths reciprocal to the positive masses of a feasible law realizes it at the centre, and all sublevel sets are connected there by linear interpolation. For a singleton support duplicate the leaf, dividing its mass equally. Thus the content of the geometric tests lies in what can be proved on specified trees and curves, the simultaneous laws and rigidity, and the size of the data. Neither unrestricted representation by itself proves that a law exists.

## 6. Sharp prime families and the exact extent of separation

### 6.1. Two expanded slots and two extra vertices

Write \(m=q+1,\ N=qd+1\). Choose independently \(h\ge2,\ d\ge2\). Start with \(I(N,d)\) and perform \(h-2\) operations putting the old graph in slot zero of a directed \(m\)-cycle with all other slots singletons. Take two copies \(H_0,H_1\) of the result. Use these in slots 0 and 1 of an outer \(m\)-cycle, again with all remaining slots singletons. Call this core \(B\). For \(i=0,1\) choose any \(d\) labels \(S_i\) in the bottom interval of \(H_i\). Add \(z_i\) with exactly the following incident arcs, using outer indices modulo \(m\),
\[
       S_i\longrightarrow z_i\longrightarrow H_{i+1}\cup H_{i+2}.
                                                                    \tag{6.1}
\]
Here and below a set at one end means all its members. Denote the graph by \(D_{h,d,S}\). For instance take consecutive sets at both bottoms, or step-two sets at both bottoms. Nested cycle constructions with single entrances occur in [Pillar 37, Sections 6–8](../astra_datg37_proof_complexity_sos_certification_barriers_allq/report.md). The two lower interval systems, their movable entrance sets and the quantitative geometric statements below are important here.

**Theorem 6.1.** These graphs are strong, free, prime for substitution, irregular in both degrees and nonnormal. Both Theorems 5.1 and 5.2 apply. There is a unique saddle \((w,w)\), of value one. Its entries are obtained by splitting each parent's mass equally among its children, starting at mass one on the core and assigning zero to both extra vertices. Write
\[
 R=m^{h-1}N,\qquad s=|H_0|=|H_1|=1+q(d+h-2).
                                                                    \tag{6.2}
\]
The least possible cycle dimension in Theorem 5.2 is exactly \(R\). The tree in Theorem 5.1 uses the minimum possible \(|B|\) leaves and fewer than \(2|B|\) edges. Each parameter \(q\) is arbitrary. At fixed \(q,d\) the minimum dimension in the divisor test is exponential in graph order.

*Proof of the graph assertions.* The core is strong and each new vertex has entrances and exits there. Assign \(z_i\) outer index \(i\). A two-step advance in the outer cycle is preceded by a zero advance entering that extra vertex. Thus total advance along a closed walk is at most the walk length, and any positive total is at least \(m\). A zero total leaves a walk inside a core child, where §1 applies.

A module is a set seen uniformly in each direction by every outsider. In a cyclic substitution a module meeting two or more slots must be the whole graph. For a proper nonempty set of touched slots choose a touched slot followed by an untouched one. A vertex in the latter receives from just one touched slot. If all are touched, an omitted vertex receives from the preceding slot and misses the following slot, distinct since \(m\ge3\). Also \(I(N,d)\) is prime. Given two or more members choose successive members of least positive circular gap \(a\le N/2\). If \(a>1\) the successor of the first receives from the first but not the second since \(N-a+1>d\), a contradiction. Consecutive members \(u,u+1\) force \(u+d+1\) by their exits. For \(d>1\) the pair \(u+1,u+d+1\) forces \(u+2\) by the same distinction since \(N-d+1>d\). Propagate around the circle.

A module's intersection with \(B\) is a core module. The full core forces both \(z_i\) because their entrance sets split it. A proper intersection of size at least two is confined to \(H_i\) for \(i=0\) or 1 and contains its bottom interval by the preceding recursion. Hence \(z_i\) is forced. A vertex in \(H_{i+2}\) then receives from \(z_i\) and misses the intersection, impossible. A single core member in slot \(j\) together with \(z_i\) is distinguished by a vertex of \(H_{j-1}\setminus S_i\). The two extra vertices alone are distinguished by \(S_0\). This proves primeness. At slot 2 the indegree is \(s+2\) and the outdegree at most \(s\), proving \(A^tA\ne AA^t\). The extra vertices have indegree \(d\), and a bottom member in \(H_0\) has outdegree at least \(s+d\), proving irregularity.

*Proof of the saddle and its rigidity.* Every child of a node of arity \(b=qa+1\) sees \(a\) other children in each direction. If a node has mass \(t\), the self term \(t/b\) plus \(q\) times those \(a\) masses is exactly \(t\). Induction from the leaves gives
\[
 (Mw)_B=(M^tw)_B=\mathbf1_B,\qquad
 (Mw)_{z_i}=2q/m>1,\qquad (M^tw)_{z_i}=qd/R<1 .                      \tag{6.3}
\]
Thus any optimum on either side vanishes off \(B\) by pairing. All core equations bind by the opposite law, and the principal score matrix there is invertible. The nonzero weights are \(m^{-1},\ldots,m^{-(h-1)},R^{-1}\), all present, so feasible probability grids are exactly the multiples of \(R\).

*Proof of the tree assertion.* Use the core substitution tree with its actual singleton leaves. If a child is a leaf give its incoming edge length 1. If it is internal with \(b\) children give that edge length \(1-1/b\). The following calculation avoids any network theorem. For any boundary data write \(a_v\) for the recursively averaged child values, starting with the leaf data. From a parent of value \(t\) the outgoing slope along the edge to child \(v\) is \(a_v-t\). Indeed this holds at leaves. At an internal child of value \(u\) conservation gives \((u-t)/(1-1/b)=b(a_v-u)\), proving the induction. Thus \(u=t/b+(1-1/b)a_v\), and the root value is its recursive average.

For a core head \(j\) the conditional average of its boundary entries is 1 along the entire ancestral path, by the same local identity used for (6.3). Off this path each hanging branch has constant leaf data \(q\) or zero. Its values vary monotonically from 1 toward that constant. The good set is connected. For \(z_i\) the bottom average is \(qd/N<1\) and every higher average is at most that. All internal values are below one and only individual leaf ends can fail. The root belongs to all good sets, so the connected-set form of Theorem 5.1 applies. Even the leaf form holds. For a core pair use the no-digon argument. For two extras use an outer singleton. For a core label \(j\) and \(z_i\) use \(j\) if outside \(S_i\), and otherwise choose any label in \(H_{i+1}\), which does not send to \(j\). Every internal node has at least two children, giving the edge bound. No certificate of Theorem 5.1 can omit a core label, since it would yield a law vanishing there and contradict uniqueness. In this particular tree the common set is just the root. To see this, separate any two distinct observation points by a cut inside an edge between them. The harmonic measure of the leaves on one side is strictly increasing along their joining path toward that side. On either side of the cut its boundary leaves all have the same value, zero or one, so this follows by the strict maximum principle on each successive outward branch. Thus distinct points have different measures on the uniquely labelled leaves, and only one can give \(w\).

*Proof of the divisor assertion.* Use the bouquet of \(R\) consistently oriented \(m\)-cycles sharing only \(o\). This is a simple strong free digraph. All vertex marks vanish by the single exits away from \(o\). There is one independent circle direction per petal. Index petals by full words with \(h-1\) letters of arity \(m\) followed by one of arity \(N\). Read the word down the core tree and ignore unused letters after a leaf. Give that leaf one marked edge on each of its petals, always the first edge. Give \(z_i\) no edges.

For a core target \(j\) fix its path of letters. At a path node of arity \(qa+1\), the \(a\) letters preceding the target letter are its predecessor siblings. Partition all \(qa\) other letters into \(q\) lists of size \(a\), the first being these predecessors, and cyclically rotate the lists, preserving position. On full words use the rotation at the **first differing letter** from the target path, keeping the remaining letters unchanged. Fix the whole target cylinder. This is a permutation of order dividing \(q\). It extends to an isometry by permuting petals. At each first difference the \(q\) images of the incoming cylinders fill every nontarget letter exactly once. Along with the diagonal cylinder they partition all petals. For \(z_i\) rotate \(q\) disjoint lists of size \(d\) at its bottom node, starting with \(S_i\) and leaving the remaining letter fixed. Elsewhere act trivially. Thus each listed direction occurs just once. Taking each point halfway along its marked edge gives a half phase on each listed petal, which needs as many chips as there are listed petals. This proves (5.4) directly. Conversely every application of (5.6) supplies a feasible grid of denominator \(g\), forcing \(R\mid g\). Formula (6.2) and \(|V|=2s+m\) prove the growth statement. \(\square\)

These arguments also describe strictness under deletions of core arcs. Keep the two exterior incidence lists and delete at least one core arc. The tree criterion persists in its connected-set form if the newly safe parts do not disconnect a sublevel set, while the divisor criterion always persists here. Indeed the very same rotations give sublists of the old disjoint lists. The old law still bounds all columns, strictly off the core. If equality persisted, a primal would be supported on the core and feasible for the original graph as well, hence would be \(w\). Its row at a deleted arc has strictly decreased. Thus every such deletion gives \(v<1\).

### 6.2. Which earlier tests fail

**Theorem 6.2.** On every graph of Theorem 6.1 the following failures are simultaneous.

* The killed-root tests and the unrestricted one-round period repair of [Pillar 12, Theorem 6.1](../astra_datg12_tropical_geometry_chip_firing_and_directed_sandpiles_allq/report.md) fail.
* The minimal arc-support rank and rooted mixed-volume forest tests of [Pillar 19, Theorems 12 and 19](../astra_datg19_polyhedral_tropical_ehrhart_lorentzian_allq/report.md) fail.
* The central residue (14) at every prime and the unrelaxed permanent ceiling \(C_{a,L}\le1\) at **every** nonzero multiplicity and every elevation fail in [Pillar 40](../astra_datg40_directed_algebraic_geometry_nullstellensatz_slice_rank_allq/report.md).
* Both network and winding criteria of [Pillar 49, Theorem 7](../astra_datg49_discrete_convex_analysis_murota_submodular_flows_allq/report.md) fail on every grid \(B'\) with \(R\nmid B'\). They fail at **all** scales with fewer than \(h\) positive allowance levels on the core, including all constant allowances. With arbitrary data their successful grids are exactly \(R\mathbb N_{>0}\).

*Proof.* Let \(\pi>0\) satisfy \(L_D^t\pi=0\), with total \(P\). Existence follows by taking a stationary distribution of \(I-\epsilon L_D\) for small \(\epsilon>0\), for example a subsequential limit of Cesàro averages. Strength propagates positivity. A root potential vanishing at \(j\), with \(L_D f\le1\) off \(j\) and \(\sum_{k\in O_j} f_k\ge qd_j\), implies \((1+qd_j)\pi_j\le P\) by pairing. Shortest return costs with step cost \(1/d_i\) also obey the off-root inequalities. Success at all roots would give the impossible full-support dual \(\pi/P\), since \(M^t\pi=((1+qd_j)\pi_j)_j\).

In the repair test one has \(0<c\le P,\ 0\le r\le\pi,\ \sum r_i\le P-c\) and \(q\sum_{i\in I_j}r_i\ge((1+qd_j)\pi_j-c)_+\). Thus \(x=\pi-r\) satisfies \(\sum x_i\ge c,\ M^t x\le c\mathbf1-r\). Pair with \(w\). Equation (6.3) forces total \(c\), \(r=0\) on the core and \(x=cw\). At \(b\in S_1\) the outdegree is \(d+h\) and \(\pi_b=c/R\). But
\[
 c\le(M^t\pi)_b=(1+q(d+h))c/R<c,                                    \tag{6.4}
\]
since \(m^{h-1}\ge1+q(h-1)\) and \(qd(h-1)>1\). This also rules out the numerical sufficient repair.

The girth is \(m\). A shortest cycle in the bottom interval has \(m\) vertices, for example \(q\) steps of size \(d\) and one unit step. It is induced since any chord shortens it. Its arc matrix is a permutation matrix. In \(H_0\) use this square, then add a row from \(H_1\) and a column from slot 2. The old rows miss the added column, yielding a uniquely matched square of size \(m+1\) and so excluding minimum tropical rank.

For the forest condition, on a nonempty root set \(U\) each \(r\in U\) would admit \(q\) selected rows from \(U\) including itself, reachable from \(r\) within them, whose undirected outgoing stars form a forest. Their open exits are disjoint and miss \(r\). Indeed a rooted spanning tree on the selected rows already uses one entrance at each nonroot. A further internal edge or two entrances to one external head would create an undirected cycle. Average these selections using a stationary law \(p\) for the transition choosing a selected row uniformly. Existence follows again by Cesàro averages. Then \(q(A^tp)_j\le1-p_j\), so \(p=w\). In particular a maximum-weight row \(r\) is a root. Even a fractional selection \(u\ge0\) of mass \(q\) with \(A^tu\le\mathbf1-e_r\) is impossible, since
\[
 q\le u^tMw\le q/m+q(1-1/m)=q .                                      \tag{6.5}
\]
Equality forces all mass onto the \(q-1\) outer singleton rows. Each has an exit and can carry at most one unit.

For the central residue the necessary monomial in \((\sum_i X^{m_i})^{p-1}\) has exponent \((p-1)\mathbf1\). Its counts divided by \(p-1\) would equalize all columns, contradicting (6.3) and uniqueness. To see necessity directly for the affine count, replace each variable by a product of \(r_j>0\) variables under \(Mr\le(\sum r_j)\mathbf1\). In the sum of the \((p-1)\)-st power over the field, every variable must have positive exponent divisible by \(p-1\) to contribute modulo \(p\). The degree bound forces all to be \(p-1\).

For the permanent bound write \(S(X)=\sum X_j,\ L_i(X)=m_iX\). At elevation \(L\ge |a|>0\) the unrelaxed test is coefficientwise nonnegativity of
\[
 S^L-S^{L-|a|}\prod_i L_i^{a_i}.                                     \tag{6.6}
\]
Evaluation at \(w\) forces zero by (6.3). Restrict to the core where \(w\) is positive, so every surviving coefficient vanishes. Unique factorization makes every used linear form a multiple of the core sum. At \(w\) every factor is at least one and their product is one, so each multiple is one. No row has ones on the entire core. This proves failure for all elevations.

Finally either integer test gives a placement \(x\) of mass \(B'\), with \(0\le x\le u\) for the chosen diagonal allowances, and \(x(I_j)\le\lfloor(B'-u_j)/q\rfloor\) by the head covers. For the flow version this follows by joining the two supply networks through ports of capacities \(u_i\). Each cut charges the two separated port sets at least their delivery ranks and the intervening ports their capacities, hence has capacity at least \(B'\) by the partition test. Integral augmentation to that value gives the placement. For winding, subtract \(B'\) times each signed wrap from its jump cost. There is no negative circuit, so shortest labels from a new source obey all difference bounds. Extend by adding \(B'\) per period. The successive differences are nonnegative by the backward steps and obey every interval bound by telescoping. In either case \(x/B'=w\). Hence \(R\mid B'\), and on each core head
\[
 B'=x_j+q x(I_j)\le u_j+q x(I_j)\le B',                              \tag{6.7}
\]
forcing \(u_j=B'w_j\). These are \(h\) distinct positive levels. Moreover every binding cover partitions the positive incoming trace without overlaps or extras, since charging any positive entry twice or outside the trace would make the bound strict. Sufficiency at each multiple follows below. \(\square\)

### 6.3. An impossibility with unrestricted parameters

**Proposition 6.3.** No graph satisfying weighted CH can fail either of the unrestricted Pillar 49 tests. Nor can it fail the truncated-power test with a freely chosen prime or the relaxed finite permanent test (10) in Pillar 40. This obstruction holds separately at every cutoff.

*Proof.* The compact polytope of feasible dual laws is rational. At a vertex, independent active equalities give a rational solution, so clear denominators and write \(x=B'p\). Set \(u=x\). Use just singleton cells of prices \(x_i\) as covers of incoming sets. On both network sides give each port its own supply \(x_i\). Every partition pays exactly \(B'\). In any cyclic order the prefix sums of \(x\) witness the winding inequalities, since a forward singleton costs its increment and a backward step costs zero, at least its increment. This proves sufficiency including the last claim of Theorem 6.2.

For any prime \(p_0>B'\) the term with counts \(x\) in \((\sum X^{m_i})^{B'}\) has exponents at most \(B'\) coordinatewise and unit multinomial coefficient modulo \(p_0\). No other counts give its exponent by invertibility. In the special degrees \(p_0^e-1\) on the prime family, survival occurs **exactly** for \(R\mid p_0-1\). Indeed Frobenius expansion makes the top digit counts sum to \(p_0-1\), with loads at most \(p_0-1\) by truncation and nonnegativity. Conversely repeat feasible counts at each digit. Distinct count vectors have distinct exponents, and a no-carry digit expansion has unit coefficient.

For the relaxed test choose a vertex solution of the minimization in (1.1), using a common denominator \(b\le H=(q(n+1))^{n+1}\) by the determinant bound for \(n+1\) active equations, each of norm at most \(q(n+1)\). Put \(a=bp\) and \(L=H^2+H+1\). On the simplex the product of its \(b\) score factors is at most one by the arithmetic-geometric mean inequality. The normalized coefficient of \(S^{L-b}\prod L_i^{a_i}\) at exponent \(\alpha\) of total \(L\) is the expected product upon drawing \(b\) distinct slots in order from a population with \(\alpha_j\) slots of type \(j\), by expansion. With replacement the expectation is the product evaluated at \(\alpha/L\), hence at most one. Conditioning on distinctness therefore bounds every ratio by
\[
            \frac{L^b}{(L)_b}\le (L/(L-H))^b<(1+1/H)^b.              \tag{6.8}
\]
Thus the exact unrestricted separation requested of these complete tests is impossible. The obstruction concerns the quantifiers on the tests, independently of the truth of CH on other graphs. \(\square\)

## 7. One reversed arc, matching ranks and a minimal marking

### 7.1. A joint blindness theorem

Put \(m=q+1\), start with \(0\to1\to\cdots\to q\to0\), and add vertices \(x,y_1,\ldots,y_4\). For each added vertex \(t\) put \(0\to t\) and \(t\to1,2\). Call this \(D^+\). In \(D^-\) reverse only \(x\to1\). Put \(n=m+5\).

**Theorem 7.1.** These graphs are strong and free, neither isomorphic nor opposite. They have the same labelled proper configuration and acyclic-colour loci, the same orientation class, the same free-support trace classes and the same abstract integral skeleton with input and budget markings. They have identical metric ranks for every divisor at unit lengths under the natural identification of the underlying spaces. Even with **only** outgoing firing and **only** vertex chips, the number of classes of every rank in every degree agrees. Both gonalities, in either convention, are two. Nevertheless for \(c=q/m\) and \(\xi=(-1/q)^m\),
\[
 v_q(D^+)=1,\qquad
 v_q(D^-)=\left(1+\frac{(1-c)(1-\xi)}{m^2(1-c\xi)}\right)^{-1}<1 .    \tag{7.1}
\]

*Proof of the geometry and classes.* Every vertex is reached from 0 and can reach 2. Every cycle uses the chain from 2 through 0 and at least two further steps to get from 0 to 2. The two vertices 1 and 2 have indegree six in \(D^+\), whereas only 2 has that indegree in \(D^-\), and only 0 in \(D^-\) has outdegree six. These observations prove the graph assertions.

Proper configurations agree since the underlying graph agrees. A cycle is present in a vertex subset precisely when it contains \(2,3,\ldots,q,0\) and at least one of the six labels \(1,x,y_1,\ldots,y_4\). Each such label alone bridges 0 to 2 in two steps. Thus monochromatic acyclicity is the same condition. More explicitly, with \(z=\mathbb L\),
\[
 [P_{0\ne2}]=(z-1)(z-2)(z-3)^5\big((z-1)^{q-1}-(-1)^{q-1}\big),
                                                                   \tag{7.2a}
\]
where the subscript requires distinct colours at 0 and 2. Indeed one chooses distinct colours at \(0,1,2\), then the five extra colours outside those three, then fills the path of length \(q-1\) from 2 to 0. The unrestricted formula, and the acyclic one, are
\[
 \begin{split}
 [P]&=(z-1)(z-2)(z-3)^5((z-1)^{q-1}-(-1)^{q-1})\\
    &\quad +(z-1)(z-2)^5((z-1)^{q-1}+(z-1)(-1)^{q-1}),\\
 [U]&=z^n-z\big(z^6-(z-1)^6\big).
 \end{split}                                                         \tag{7.2b}
\]
The second proper term sets \(0=2\) in colour and leaves two forbidden colours at each added vertex. The numbers of path extensions with fixed distinct or equal endpoints are the off-diagonal and diagonal entries of \((J-I)^{q-1}\) on an integer palette, obtained by splitting constants from sum-zero vectors. Polynomial identity and (4.2) give the class formulas without inverting \(\mathbb L\). The orientation spaces coincide. The trace classes are \(z^{m+15}\) and \((z-1)^{m+15}\) for arbitrary and nonzero arc parameters, respectively. These equalities give equality of the associated characteristic-zero motivic zeta functions and point counts over all finite fields. By (3.2) forgetting the score functions leaves the identical fan \(T^n\) with its integral structure, branch labels, weights and budget, even retaining the input functions.

The stronger quotient-colouring condition actually sees the reversal. Every extra label must avoid all cycle colours, by the length bound on paths to or from the cycle. In \(D^+\) the five can merge arbitrarily. In \(D^-\), \(y_i\to1\to x\) additionally forces \(x\) apart from all \(y_i\). Merging copies of identical independent labels changes no other relations. Thus
\[
 [F_{D^+}]=(z)_m(z-m)^5,\qquad [F_{D^-}]=(z)_{m+1}(z-m-1)^4 .        \tag{7.3}
\]

*Proof for the metric ranks.* Take 0 as root. For unit lengths the relations in (2.7) include the sums of incoming differences as well as outgoing ones, by subtraction. Single exits identify \(2,\ldots,q,0\). The four \(y_i\)'s have sole entrance 0. In \(D^+\) the same holds for \(x\), and in \(D^-\) its sole exit is 2. The outgoing relation of \(y_1\) now identifies 1 with 0. Thus all marks collapse and the dimension is \(m+15-(m+5)+1=11\). Identify the common underlying graph by reversing the coordinate on the changed edge. Equations (2.2) and (2.8) identify all divisor ranks, since reversing changes the cycle coordinate's sign and \(1-t\) gives the same class as \(-t\) in that integral direction. Theorem 2.3 gives gonality two.

*Proof for the finite ranks.* Use only \(L_D^t\mathbb Z^V\) here and work in the degree-zero group based at 0. For the first graph the core is zero and the five extra marks \(t_i\) have presentation \(2t_i=0,\ \sum t_i=0\), giving \(G^+=(\mathbb Z/2)^4\). For the second write \(a=[1]-[0]\) and reuse \(y_i\) for their marks. The chain and \(x\) are zero. The remaining relations are
\[
             2a=0,\qquad 2y_i=a,\qquad \sum_{i=1}^4 y_i=-a.           \tag{7.4}
\]
These lists exhaust the firing rows. Write \(b_i=y_i-y_1\) for \(i=2,3,4\). They are killed by two, \(4y_1=0\), and \(b_4=2y_1-b_2-b_3\). This leaves \(G^-=\mathbb Z/4\oplus(\mathbb Z/2)^2\) with no further relations.

Let \(S\) be the set of distinct marks of single vertices, including zero. In each group \(|S|=6\) and the fifteen unordered sums of two **different** marks are the fifteen nonzero elements. In \(G^+\) this follows from the sole relation on the five generators. In \(G^-\), modulo \(a\) the four \(y_i\)'s have sole binary relation that their sum vanishes. The sums with 0 and \(a\) give both lifts of each of their four classes. Complementary pairs of \(y_i\)'s give the two lifts of each of the three remaining nonzero classes, since the two sums differ by \(a\). The pair \(0,a\) gives the remaining element \(a\).

Consequently \(2S=G\) in each case. In degree zero only zero is effective. In degree one six classes are effective of rank zero. In degree two rank one requires \(b-S=S\) for the class \(b\), and holds at \(b=0\) or \(a\), respectively. These are unique. Otherwise some nonzero translation stabilizes \(S\), of order dividing both 6 and 16, hence two. The three resulting pairs would have sums \(2s+t\) for the same translation \(t\). Since the set \(\{2s:s\in S\}\) has at most two elements, this contradicts distinct pair sums. All other degree-two classes have rank zero. For \(k\ge3\) the rank is \(k-2\) for every class, because two residual chips always suffice while subtractions of \(k-1\) chips range over the whole group and \(S\ne G\). Negative degrees have rank \(-1\). This proves the distribution claim and finite gonality.

*Proof of the values.* On \(D^+\) the uniform cycle law gives a saddle at one. Its exterior row scores are \(2q/m>1\) and exterior column loads \(q/m<1\). On \(D^-\) minimize total nonnegative mass subject to \(Mu\ge\mathbf1\), whose reciprocal optimum is \(v\) by §3. Put \(W=u_1+u_x+\sum_i u_{y_i}\), \(b=(1-qu_2)_+\). The \(x\) row requires \(u_x\ge b\), which suffices for row 1. The four other rows require \(u_{y_i}+qu_1\ge b\). Thus \(u_1+\sum_i u_{y_i}\ge b/q\), attained at \(u_1=b/q\) with all four zero. Excess can go to \(x\). The condition on these rows is therefore exactly \(cW+qu_2\ge1\), and 0 sees \(qW\).

We have reduced to a cycle with diagonal \(c\) at slot zero after reindexing the compressed slot, and one elsewhere. For equality on every row use \(t_1=(1-ct_0)/q,\ t_{i+1}=(1-t_i)/q\) for \(1\le i<m\), indices cyclic. Each map sends \([0,1/q]\) into itself with positive values. The composition has slope \(c\xi\) of absolute value below one. Iterating around the fixed point \(1/m\) of the ordinary step gives \(t_0-1/m=\xi(ct_0-1/m)\). Thus
\[
 t_0=\frac{1-\xi}{m(1-c\xi)},\qquad
 \sum t_i=1+(1-c)t_0/m.                                               \tag{7.5}
\]
The second equality follows by summation. Reflect the vector at slot zero to equalize the transposed system. Pairing proves the minimum total and (7.1). \(\square\)

### 7.2. What information suffices

**Theorem 7.2 (recovery by an unweighted divisor).** On a strong graph with \(n>1\), retain from (3.3) only the support of the bend divisor in the **open positive input orthant**, with its ambient integral input coordinates. The scores, facet weights, chamber labels, lengths of gradient vectors and boundary values can all be discarded. This datum determines the homogeneous function \(f\) on the closed orthant and hence the exact \(v\). In the class of coordinatewise arc-direction queries on a fixed labelled underlying graph, no single orientation bit can universally be suppressed, even with the common invariants in Theorem 7.1 supplied. On that pair one bit is necessary and sufficient.

*Proof.* The connected complementary regions in the open orthant are convex chambers of linearity, since the strict minimizing inequalities for a row are linear. Across a common facet the two gradients differ by the unique primitive integral covector normal to it with the concave sign, by Theorem 3.2. Specifically the new gradient minus the old is negative on a vector pointing across into the new region. The chamber adjacency graph is connected by a generic perturbed segment avoiding codimension at least two. Assign gradient zero in one chamber and propagate the differences. Sums around loops vanish since actual gradients realize the differences. This constructs a continuous homogeneous piecewise linear function \(f_0\) up to one global linear form, including by limits on coordinate faces. For each \(j\) there is an outgoing neighbor, which cannot enter \(j\) by freeness. Its row has zero in column \(j\), hence \(f(e_j)=0\). Thus the unique correction is
\[
 f(a)=f_0(a)-\sum_j f_0(e_j)a_j,\qquad
 v=\max\{f(a): a\text{ is a vertex of a closed chamber cut by }\Delta_V\}.
                                                                    \tag{7.6}
\]
The last equality uses linearity on each compact polytope. Only the facets need be retained, since their relative closures supply all visible higher ties. On a graph without strength the same reconstruction works with the \(n\) axis values supplied, by adding their linear interpolation. A singleton has value one.

For minimality in arc queries, \(D^+,D^-\) differ on just \(\{x,1\}\). Relabel to put that edge at any specified coordinate in this order. All other directions and all common invariants are unchanged yet (7.1) differs. A single character slope, the order of \(y_x\) along the input axis \(e_1\), is \(q\) or zero and suffices on these two possibilities. This proves the claimed minimality. There is no unrestricted minimal encoding without an information model, since one could store the value itself. \(\square\)

## 8. Verification and scope

From the repository root run

```bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg65_directed_motivic_tropical_brill_noether_berkovich_allq/verify_astra_datg65.py
```

The standalone program uses integer arithmetic, prime-field operations and exact rational numbers. All checks below are finite. The proofs above cover all parameters independently of the checks.

| Part | Independent checks |
| --- | --- |
| Metric divisors | 5,097 ternary phase and residual rank calculations, six collapsed indices, 25 comparisons of full and compressed tower nullities, small cuts, half-phase deletion tests and endpoint rounding. There are also 41 interval group orders, including 15 nontrivial presentations tested with extra scalar relations, and 41 two-mark endpoint tests. |
| Analytic sections | Primitive jumps, axis normalization, balancing of lifted tripods and full-tie lattice minors against exact linear solves. Twenty-four regular interval indices are compared with the determinant formula. Tree evaluation of (3.5) is compared with direct score evaluation. |
| Motives | Equality partitions, squarefree colour coefficients, orientation enumeration, shifts and packet substitution. Ten finite-field Krylov histograms include a bad reduction. Small instances enumerate the two vectors directly. Frobenius multisets are checked through degree five. |
| Certificates | All representative selections for the independent pairs through \(q=9\). For 32 graphs from (6.1) the program closes every pair under distinguishing vertices, tests walks and reachability, computes the firing period, checks both saddle vectors, verifies the harmonic slope sums and connectedness, and enumerates the actual petal images, up to 7,680 petals. |
| Blindness | Thirteen pairs through \(q=14\). The program checks the two finite presentations and class ranks through degree seven, the metric vertex lattices and both saddle inequalities. For the two smallest orders it enumerates all colour partitions and tests the polynomials. |

These computations audit finite algebra and combinatorics. They do not simulate a continuum or certify a statement about all varieties by counting finitely many fields. The arguments for analytic retraction, rank loci, classes, arithmetic variation and the infinite families are proofs in the preceding sections. The motivic terminology beyond the Grothendieck ring uses the standard realization formalism specified in §4.

**Open problem.** The two geometric tests produce exact laws under their stated hypotheses. Proposition 6.3 explains why no certified graph can fail the unrestricted Pillar 49 tests or the complete formulations in Pillar 40. The remaining existence problem is to construct sufficient data on every free graph, or to exclude a minimal failure in (3.7). Neither is established here. Unrestricted weighted and literal all-\(q\) Caccetta–Häggkvist remain open in this work.
