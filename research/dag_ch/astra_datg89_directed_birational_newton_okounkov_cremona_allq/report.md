# Exceptional divisors, walk sections and the weighted girth game

**Pure Directed Algebraic and Topological Graph Theory · Pillar 89 · All integers \(q\ge2\)**

## Abstract

Reciprocating the linear scores of a digraph gives a birational map. Its base scheme in score coordinates is universal. Its iterates depend on the graph through a finite transition on subsets. We compute their reduced degrees, including all common factors, and obtain a rational generating series. For an oriented graph regular of degree \(d\) in both directions the first dynamical degree is \(d+1\). This includes tight intervals and all uniform cycle towers.

We give substitution rules for the dynamics, the Segre class and valuation semigroups of walk sections. A point Seshadri constant realizes the minimum score. Two restricted tests for weighted Caccetta–Häggkvist use a local plane multiplicity and the area of a zonotope. Each succeeds at equality on an infinite family of strong prime graphs where the other fails on every support. We also construct strong graphs with identical walk-section bodies at **all lengths**, equal numerical base data and equal degrees of **all iterates**, but different values. The second iterate is the first that restores incidence by marking coordinate orders along the original score hyperplanes.

| Question | Result |
|---|---|
| What depends only on order? | §2 gives the scheme up to coordinates, multiplicities by stratum, Segre and Chern classes, and the base nef threshold. |
| What survives iteration? | §3 gives the degree recurrence, closed families and an intersection law in every codimension. |
| Which volumes compose? | §4 gives lattice and section rules, including the rank and lattice correction for walks. |
| How can the geometry certify the score bound? | §§5–6 give a threshold identity, two sufficient inequalities and their equality conditions. |
| What can the data miss? | §§7–8 give separations, blindness and sharp recovery in specified observation models. |
| What was computed? | §9 describes the [exact verifier](verify_astra_datg89.py). |

These are sufficient criteria and information results. Unrestricted weighted CH remains open here. Novelty refers to the constructions and comparisons within this program. We make no claim of literature-wide priority.

## 1. Objects and markings

Let \(D=(V,E)\) be a nonempty finite simple loopless digraph. Use \(n=|V|,\ N=n-1\), tail rows \(A_{ij}=[i\to j]\), out- and in-neighbors \(O(i),I(i)\), and closed neighborhoods \(N^\pm[i]\). Write \(g=q+1\) for the first allowed return length unless a longer cycle length is specified. A shortest positive closed subwalk is a simple cycle. Thus \(\mathrm{QFree}(q)\) means no positive closed walk of length at most \(q\), equivalently girth greater than \(q\). It implies orientation. Put
\[
 M=I+qA,\quad L_i(x)=(Mx)_i,\qquad
 v=v_q(D)=\max_{w\in\mathcal P_V}\min_i L_i(w)
          =\min_{p\in\mathcal P_V}\max_j (M^\top p)_j ,
 \qquad \mathcal P_V=\{x\ge0:\mathbf1^\top x=1\}.                 \tag{1.1}
\]
For the equality, averaging gives one inequality. At the first maximum \(v\), for any \(t>v\) the compact column hull misses \([t,\infty)^V\). Take a closest pair, which exists by coordinatewise projection and compactness. The vector from the hull point to its projection is nonzero and nonnegative. Its scalar product with every column is at most that with the hull point, by differentiating squared distance along segments. Its scalar product with the projection is \(t\) times its coordinate sum. Normalize to sum one and pass to a converging subsequence as \(t\downarrow v\). This gives the dual law. Uniform input gives \(v>0\). Thus \(v\le1\) means some score is at most the total for every nonnegative input. Uniform input then gives \(1+q\delta^+\le n\).

Write \(I(n,d)\) for steps \(1,\ldots,d\) modulo \(n\) and \(C_\ell=I(\ell,1)\). In \(G[H_i]\) retain each nonempty child and insert all arcs of each prescribed join. A cycle leaving a child projects, after removing internal steps, to a positive closed walk. Every base cycle lifts on representatives. Thus freeness is equivalent to freeness of all constituents. Refinement is associative because the first differing positions in the addresses of two vertices determine their arc.

### 1.1. Scope relative to the preceding constructions

The [probability sections of Pillar 19](../astra_datg19_polyhedral_tropical_ehrhart_lorentzian_allq/report.md) and the [marked filtration of Pillar 27](../astra_datg27_directed_commutative_algebra_symbolic_powers_allq/report.md) give full descriptions of the game. No sufficient test can produce a true instance on which an equivalent description says false. Section 7 identifies the restricted hypotheses used for strict comparisons. The [trace equations of Pillar 40](../astra_datg40_directed_algebraic_geometry_nullstellensatz_slice_rank_allq/report.md) occur here after recovering a support matrix from divisorial orders. The [projective score polytope of Pillar 61](../astra_datg61_directed_cluster_scattering_positive_geom_allq/report.md) retains inequalities in a chosen positive chart. Here we iterate a rational self-map, where cancellation of common factors matters. The [Laurent arc bodies of Pillar 75](../astra_datg75_directed_tropical_mirror_symmetry_lg_models_allq/report.md) use signed differences, whereas our walks record occupation. The [real score determinants of Pillar 81](../astra_datg81_directed_real_alg_geom_hyperbolic_amoebas_allq/report.md) use a polynomial marking. Here the additional data will be orders of individual functions on specified divisors.

We use characteristic zero for projective geometry. For background on the classical standard transformation see [González-Sprinberg and Pan](https://arxiv.org/abs/math/0507353), and for the general theory of semigroup bodies see [Kaveh and Khovanskii](https://annals.math.princeton.edu/2012/176-2/p05). The calculations and asymptotics needed below are proved directly.

### 1.2. Directed systems and adjoints

For any nonnegative integral \(n\times n\) matrix \(B\), write \(M_B=I+qB\). Its determinant and every principal determinant are \(1\bmod q\). The adjugates are identity modulo \(q\) as well. In particular the inverse applied to ones on either side has no zero coordinate. Use
\[
 F_B(x)=\left[\prod_{j\ne i}(M_Bx)_j\right]_{i\in V},
 \qquad F=F_A=\Phi_D .                                            \tag{1.2}
\]
The adjoint system uses \(B^\top\). The inverse map uses \(M_B^{-1}\) **after** coordinate inversion. For \(n=1\) we have the identity of a point with empty base and the constant section of degree zero.

Besides \(A\), use \(A^k\), its positive support, or the support of \(\sum_{h=1}^k A^h\) for exact walks, exact neighborhoods or positive balls. At levels \(1,\ldots,q\) their diagonals vanish on free graphs. A chain version takes the incidence boundary \(\partial e_{ij}=e_j-e_i\) and the matrix \(T\) whose columns are the edge indicators of directed \(g\)-cycles, taken once up to rotation. Thus \(\partial T=0\) by telescoping, giving classes in the cycle space of the underlying one-dimensional complex. With \(Ue_{ij}=e_i\) the vertex-cycle incidence is \(R=UT\). Two systems are
\[
 B^{\rm cyc}_{ij}=A_{ij}(A^{g-1})_{ji},\qquad B^{\rm hom}=RR^\top .
                                                                    \tag{1.3}
\]
The first counts cycles using the prescribed edge and its row sums count cycles through a vertex. Indeed at the first allowed length any repeat except the two endpoints gives a forbidden subwalk. The second pairs vertex incidences in this cycle family, without choosing a basis of their span. Both vanish precisely when there is no \(g\)-cycle. The same construction works at any actual finite girth.

On \(I(qd+1,d)\), a \(g\)-cycle winds once since \(gd<2(qd+1)\). Its ordered deficits from step \(d\) sum to \(d-1\). Through a given vertex there are \(\binom{d+q-1}{q}\) cycles and the edge of step \(j\) belongs to \(\binom{j+q-2}{q-1}\), by distributing \(d-1\), respectively \(j-1\), among the free step positions by separators. In a substitution a \(g\)-cycle is internal or uses \(g\) cross steps by freeness. In the latter case it is an outer \(g\)-cycle with an independent representative in each visited child. This constructs \(T,R\) and both matrices exactly. On \(C_g^{\circ h}\), the cycle count through a vertex satisfies \(c_1=1,\ c_h=c_{h-1}+(g^{h-1})^{g-1}\). A fixed outer edge between two specified vertices contributes \((g^{h-1})^{g-2}\) cycles. Matrix multiplication counts walks by splitting at intermediate vertices, also across heterogeneous joins. These rules and transposition supply the systems at every substitution depth.

## 2. The score base scheme and its intersection numbers

Let \(n\ge2\) and \(y=M_Bx\). The coordinate change is invertible by §1. We distinguish the intrinsic scheme, the numerical pushforwards and the marked points \(x=e_i\).

### Theorem 2.1. Strata and local multiplicities

The base ideal in \(y\)-coordinates is radical and given before saturation by
\[
 \mathfrak b=(\prod_{j\ne i}y_j:i\in V)
             =\bigcap_{i<j}(y_i,y_j).                               \tag{2.1}
\]
It is saturated for \(n\ge3\). For \(n=2\) the saturated ideal is the unit ideal. At a projective point with \(r\) zero score coordinates the base has order \((r-1)_+\). For \(r\ge2\) its local ring has dimension \(N-2\) and Hilbert–Samuel multiplicity \(\binom r2\). The scheme degree for \(n\ge3\) is \(\binom n2\).

**Proof.** A monomial belongs to the intersection precisely when at most one variable is missing. This is divisibility by a displayed generator. For \(n\ge3\) each prime is saturated since it omits some variable. An intersection of primes is radical. There is no common factor in (1.2). At a point with at least two zeros the inverse coordinates have different limits by varying the relative approach rates of the zero coordinates, so these are actual indeterminacies. In a chart at the point all nonzero coordinates are units and the remaining ideal is generated by the products omitting one of the \(r\) zero variables, of order \(r-1\). When \(r\le1\) it is the unit ideal. Use those zero variables and translated free parameters as local coordinates. Surviving monomials of total degree below \(t\) omit at least two of the \(r\) variables. The \(\binom r2\) choices of a missing pair each give \(\binom{t+N-3}{N-2}\) monomials by separators, with overlaps of lower degree in \(t\) (none when \(N=2\)). These count a basis modulo the \(t\)-th maximal ideal power since elements with nonzero constant term are already invertible in the truncated quotient. The dimension follows from the union of coordinate planes. Multiplying the leading coefficient by \((N-2)!\) gives the multiplicity. A general complementary plane meets the components once each off their intersections. \(\square\)

Here the invariant is that of the **local ring of the base**. At a generic component the transverse ideal is the maximal ideal in two parameters, of multiplicity one. At positive-dimensional base germs the ambient ideal itself has infinite colength. One may also cut by \(N-2\) general linear parameters through a point with \(r\ge2\). The \(r\) remaining linear forms in two variables are pairwise nonproportional. Their products omitting one span all binary forms of degree \(r-1\), by evaluation at their distinct zeros. Thus this slice has ideal \((s,t)^{r-1}\), quotient length \(\binom r2\) and **ideal** multiplicity \((r-1)^2\), the latter by counting monomials below degree \(k(r-1)\) and taking twice the quadratic coefficient.

### Theorem 2.2. Graph, Segre and Chern classes

Write \(H\) for the source hyperplane class and its pullback, \(K\) for the target hyperplane on the graph, \(\pi\) for the source projection and \(E\) for the base exceptional divisor. With \(i:Z\hookrightarrow\mathbb P^N\) the base inclusion, the Fulton blowup convention gives
\[
 \begin{aligned}
 K&=NH-E,& \int H^{N-j}K^j&=\binom Nj,\\
 i_*s(Z,\mathbb P^N)
 &=\sum_{k=1}^N s_k H^k
 =\left[1-\frac{(1+(N+1)H)^N}{(1+NH)^{N+1}}\right]_{\le N},\\
 s_k&=-\sum_{j=0}^k(-1)^{k-j}\binom kj N^{k-j}\binom Nj .
 \end{aligned}                                                       \tag{2.2}
\]
In particular \(s_1=0,\ s_2=\binom{N+1}2\) when present. The pushed Fulton Chern class is \((1+H)^{N+1}i_*s\), truncated in degree \(N\). The normal bundle of the graph in the product has total Chern class \((1+H+K)^N\).

**Proof.** In \(\mathbb P^N\times\mathbb P^N\) with coordinates \(y,z\) the graph closure is the intersection of \(y_i z_i=y_0z_0\) for \(i\ne0\). To see scheme equality replace each \(y_i z_i\) by \(y_0z_0\) for \(i\ne0\). In each bidegree the reduced monomials are distinguished by the exponent differences for \(i\ne0\), since the degrees then determine the two remaining exponents. They are independent on setting \(y_0=z_0=1,\ z_i=1/y_i\). For any prefix the other pairs remain independent variables. Equivalently localize at the involved \(y_i\) and substitute \(z_i=y_0z_0/y_i\), where reduced monomials remain distinct Laurent monomials. This proves primeness at each step and gives a regular sequence of \(N\) bilinear equations. In a source chart the graph is also the blowup. On the chart of generator \(f_i=\prod_{j\ne i} y_j\) its ring adjoins the ratios \(f_j/f_i\) to the source ring inside its fraction field, both for the graph closure and for the degree-zero chart of the Rees algebra \(\bigoplus_{k\ge0}\mathfrak b^k t^k\). The base becomes locally principal generated by \(f_i\). Removing this divisor from the degree \(N\) system gives \(K\).

Each bilinear divisor has class \(H+K\), by taking its ratio with a product of linear forms, one in each factor. The successive sections are proper by the prefix argument. Thus the graph class is \((H+K)^N\). Here multiplication means intersecting Cartier divisors successively, with linearly equivalent sections differing by a principal divisor on each component. In the product only \(H^N K^N\) among top monomials integrates to one, the others vanishing by disjoint general hyperplanes in one factor. This gives the multidegrees. The equations give normal bundle \(\mathcal O(1,1)^{\oplus N}\). Locally their classes freely generate the conormal modulo its square, since a relation on a regular sequence modulo its square has coefficients in the ideal. Indeed subtract quadratic terms and reduce modulo all but the last generator, use that it is a nonzerodivisor, then induct on the others. The transition functions are those of the defining line bundles.

Use the blowup definition of the Segre class, pushing the series on the exceptional divisor whose ambient expression is \(\sum_{k\ge1}(-1)^{k-1}\pi_*E^k\). Substitution of \(NH-K\) and intersection with \(H^{N-k}\) gives \(s_k\). To sum, expand \(1/(1+NH-K)\) in \(K\), push \(K^j\) to \(\binom Nj H^j\) and use the binomial theorem. The Chern formula is the definition \(c_F(Z)=c(T\mathbb P^N|_Z)\cap s\), with tangent bundle the quotient of \(\mathcal O(1)^{N+1}\) by the radial trivial line, since tangent vectors are maps from the point line into its quotient. Multiplication of the line factors gives the result.

The intrinsic Segre cycle in top dimension is the sum of the components with coefficient one, by the local blowup of two independent parameters (the exceptional fiber is a projective line of normal degree \(-1\), as seen from the two ratio charts). In dimension \(N-k\), \(k\ge3\), its class is \(s_k\) times a linear plane of that dimension inside any component. Indeed the diagonal torus \(y_i\mapsto t_i y_i,\ z_i\mapsto t_i^{-1}z_i\) preserves the graph and \(E\). Starting with \(E\), use \(NH-K\) on each invariant component, choosing a nonidentically zero coordinate in the appropriate factor for each cut. The resulting cycles are invariant and their pushforwards are sums of coordinate planes, since there are only finitely many torus orbits in the source specified by the nonzero coordinates. Within one component all such planes of the same dimension are rationally equivalent by exchanging one coordinate at a time in a plane one dimension larger, using a ratio of coordinates. Components indexed by pairs sharing one index meet in dimension \(N-3\), and the graph of pairs sharing an index is connected. Thus these plane classes agree throughout \(Z\). Their coefficient is determined by degree. This also gives the intrinsic Chern class by the same multiplication. \(\square\)

### 2.3. A universal nef threshold and the missing marks

A divisor is nef if its degree on every irreducible complete curve is nonnegative. A generated line bundle is nef since on any such curve it has a section not identically zero, whose zero divisor has nonnegative degree. For \(N\ge2\),
\[
 \sup\{t\ge0:H-tE\ \text{nef}\}=1/N,\qquad
 \operatorname{ord}_{e_i}\mathfrak b_F=(n-2-d_i^-)_{+},\quad
 \operatorname{ord}_{e_i}\mathfrak b_{F_{A^\top}}=(n-2-d_i^+)_{+}.
                                                                    \tag{2.3}
\]
Indeed \(K\) is generated. In the score hyperplane \(y_j=0\) a general line has graph lift with constant target \(e_j\) by closing its dense open part. There \(H\) has degree one and \(K\) degree zero, forcing the upper bound. The last two formulas count zero entries of the \(i\)-th column and use Theorem 2.1. These orders are the coefficients of the exceptional divisors after blowing up the coordinate points, since substitution of local coordinates by a common parameter times generic ratios extracts the least total degree. For a strong oriented graph of order at least three both semidegrees are at most \(n-2\), so truncation loses nothing. Empty bases have infinite threshold.

| Family | Order in (2.1)–(2.3) | Common \(r\) at the input coordinate points | Local multiplicity if on the base |
|---|---:|---:|---:|
| Tight interval | \(qd+1\) | \((q-1)d\) | \(\binom{(q-1)d}2\) |
| Cycle tower of height \(h\) | \(g^h\) | \(g^h-1-(g^h-1)/(g-1)\) | \(\binom r2\) |

Regularity here follows by adding the next full block at each level. More generally put \(n=\sum_i n_i\) in (2.2) and add the sizes of incoming, respectively outgoing, neighboring blocks to the corresponding child degree in (2.3). The scheme uses the joined forms in (3.11) below. No obstruction to freeness can depend on the unmarked projective base alone. The same scheme up to coordinates occurs even for a digon with isolated vertices at the same order. The obstruction with coordinate orders retained is given by (3.4).

## 3. Degrees of all iterates

Write \(N=n-1\), \(M=I+qA\), \(L_i(x)=(Mx)_i\), \(P=I+A\) and \(F=\Phi_D\). Here \(P\) is the zero-one support of \(M\). We work in characteristic zero, over \(\mathbb C\) for geometric counts. Assume \(n\ge2\). A one-vertex input has only the identity of a point and graph degree one. The determinant of \(M\) is 1 modulo \(q\). Consequently each step is a projective linear isomorphism followed by inversion on a torus, with rational inverse \(y\mapsto M^{-1}(1/y)\). In particular the generic fiber of every iterate has size one. Its **algebraic degree** \(d_t\) is the common degree of the coordinates of a relatively prime homogeneous tuple \(f_t\) for \(F^t\), with \(f_0=x\).

### 3.1. A finite recurrence including all cancellations

For each \(r\in V\) start at \(Z_1(r)=\{r\}\). For ages \(a\ge1\) put
\[
 B_a(r)=\{i:N^+[i]\cap Z_a(r)=\varnothing\},\qquad
 Z_{a+1}(r)=
 \begin{cases} B_a(r)&B_a(r)\ne\varnothing,\\ V& B_a(r)=\varnothing.\end{cases}
 \tag{3.1}
\]
Use closed neighborhoods throughout. Write \(C_a(i,r)=[i\in B_a(r)]\), \(k_a(r)=|B_a(r)|\) and \(e_a(r)=[k_a(r)>0]\), with \(e_a\) a row. Define
\[
 R=I+\sum_{a\ge1} C_a z^a,\qquad
 u=\mathbf1^T+\sum_{a\ge1}e_a z^a .
 \tag{3.2}
\]
These series are rational. Each starting set has a deterministic orbit on finitely many subsets, hence a finite prefix and a repeating tail.

**Theorem 3.1.** Let \(b_{t,i}\) be the total degree of prime divisors first meeting a score hyperplane at time \(t\), in row \(i\). Equivalently, the defining irreducible factor first divides an entry of \(Mf_s\) at \(s=t\), in that row. Then
\[
 \begin{split}
 b_t&=d_t\mathbf1-\sum_{s<t} C_{t-s} b_s,\\
 d_{t+1}&=(n-1)d_t-\sum_{s<t}\sum_r
       (k_{t-s}(r)-1)_+ b_{s,r},\qquad d_0=1,\\
 D(z)&=\sum_{t\ge0}d_t z^t
     =\frac1{1+z-z uR^{-1}\mathbf1},\qquad
 \sum_{t\ge0}b_t z^t=D(z)R^{-1}\mathbf1 .
 \end{split} \tag{3.3}
\]
In particular the first dynamical degree is the reciprocal of the smallest modulus of a pole of the reduced \(D(z)\).

**Proof.** Until its first meeting, a generic point of a divisor travels by isomorphisms on open sets. Indeed each step is an isomorphism from the complement of the score hyperplanes to the coordinate torus. Thus at the first meeting its image is dense in one hyperplane \(L_r=0\), avoiding the others generically, and the order there is one. A missing strict transform contributes zero.

Use score coordinates at that meeting, put the \(r\)-th coordinate equal to \(\epsilon\) and keep the other coordinates generic, fixing one of them to 1. For a projective tuple the orders after removal of its local common factor are obtained by subtracting the smallest order. Immediately after inversion the normalized orders are 0 on \(\{r\}\) and 1 elsewhere. At every later step sums in a row of \(M\) attain the minimum order of their summands. To see this, specialize the independent remaining score coordinates to positive real numbers. Leading coefficients are positive, up to a common projective scalar, under positive sums and inversion. Thus the relevant rational leading coefficients cannot vanish identically on the hyperplane. This argument only uses positivity in the new score coordinates, with no positivity assumption on their original preimage.

If the normalized zero-order set is \(Z_a\) and all other orders are 1, then \(Mf_{s+a}\) has order 1 exactly on \(B_a\). The raw inversion tuple, whose \(i\)-th entry omits factor \(i\), has orders \(k_a-[i\in B_a]\). Its common order is \((k_a-1)_+\), and subtraction gives (3.1), also when \(B_a\) is empty. This proves the induction. Every factor of a row of \(Mf_t\) has either a first meeting now or one of the recorded earlier meetings. Counting row degrees and then common factors gives the first two lines of (3.3). In generating functions the row of common orders is \(\mathbf1^TR-u\), giving the last line.

Composition of homogeneous tuples gives \(d_{s+t}\le d_s d_t\). For fixed \(s\) write \(t=as+b\), \(0\le b<s\). The bound \(d_t\le d_s^a\max_{b<s}d_b\) proves that \(d_t^{1/t}\) tends to its infimum for \(t\ge1\). For a rational series the inverse exponential growth rate is its nearest pole modulus. Indeed partial fractions give the upper growth bound up to a polynomial factor, and a strictly smaller exponential rate would give convergence past a pole, contradicting the reduced polynomial identity there. This proves the assertion. \(\square\)

**Other directed linear systems.** The entire first-meeting proof applies to \(F_B\) from (1.2), using the support of \(I+qB\) in (3.1). The diagonal guarantees a nonempty support in every row, and nonnegativity gives the same leading-coefficient argument. Therefore (3.3) also computes the algebraic degrees of the adjoint, ball, walk and cycle systems in §1.2. Their positive coefficients can have arbitrary magnitudes without changing the recurrence, provided the linear map remains invertible and its support stays fixed.

**The second iterate remembers incidence.** Along \(H_r=\{L_r=0\}\) the first coordinate orders are \(1-[i=r]\). At time two,
\[
 \operatorname{ord}_{H_r} f_{2,i}=
 \begin{cases}
 P_{ir}&N^-[r]\ne V,\\
 0&N^-[r]=V .
 \end{cases} \tag{3.4}
\]
Indeed \(B_1(r)=V\setminus N^-[r]\). An all-zero column is recognizable from its diagonal and must be replaced by all ones. In a strong oriented graph of order at least two there is no such column, since its vertex could have no exit. After the indicated decoding, \(P-I\) recovers the arcs. Vanishing of \(\operatorname{tr}((P-I)^j)\) for \(1\le j\le q\) is equivalent to freeness, since multiplication counts closed walks with their starting point, and any closed walk of positive length contains a cycle of at most that length.

### 3.2. Walk counts, intervals and towers

**Theorem 3.2.** Suppose every \(B_1(r)\) is nonempty and every \(B_2(r)\) has at most one element. Then
\[
 D(z)=\frac{1+z\mathbf1^T(I-zP)^{-1}\mathbf1}{1+z}.
 \tag{3.5}
\]
Indeed let \(X=C_2\), \(C=\mathbf1\mathbf1^T-P\). After two transitions each start either dies or restarts at a singleton. Thus \(R=(I+zC)(I-z^2X)^{-1}\) and \(u=(1+z)\mathbf1^T(I-z^2X)^{-1}\). If \(v=(I+zC)^{-1}\mathbf1\), then \((I-zP)v=(1-z\mathbf1^Tv)\mathbf1\). Taking the sum gives \(1-z\mathbf1^Tv=(1+z\mathbf1^T(I-zP)^{-1}\mathbf1)^{-1}\). Substitute in (3.3). The powers of \(P\) count walks with optional stays.

For every in- and out-regular oriented graph of degree \(d\) the hypotheses hold. In fact
\[
 B_2(r)=\{i:N^+[i]\subseteq N^-[r]\} .
 \tag{3.6}
\]
Here \(B_1\ne\varnothing\) since \(2d\le n-1\). Inclusion in (3.6) requires equality by cardinalities. Two distinct closed out-neighborhoods cannot coincide, since that would force a digon. More generally, under the hypotheses of Theorem 3.2 either constant row sums or constant column sums \(d+1\) of \(P\) suffice for
\[
 D(z)=\frac{1+(n-d-1)z}{(1+z)(1-(d+1)z)},\qquad
 d_t=\frac{n(d+1)^t+(d+2-n)(-1)^t}{d+2},\qquad
 \lambda_1=d+1 .
 \tag{3.7}
\]
This follows by summing the geometric series and splitting into partial fractions.

| Graph | Order \(n\) | Regular degree \(d\) in (3.7) | \(B_2(r)\) |
|---|---:|---:|---|
| \(I(qd+1,d)\), steps \(1,\ldots,d\), \(d\ge1\) | \(qd+1\) | \(d\) | \(\{r-d\}\) |
| \(C_g\), \(g>q\) | \(g\) | 1 | \(\{r-1\}\) |
| \(C_g^{\circ h}\), \(g>q,\ h\ge2\) | \(g^h\) | \((g^h-1)/(g-1)\) | \(\varnothing\) |

For the interval, \(B_1(r)=r+\{1,\ldots,n-d-1\}\) modulo \(n\), and the closed window starting at \(r-d\) ends at \(r\). At most \(q\) steps advance by at most \(qd<n\), while \(q\) steps of size \(d\) followed by one of size 1 close. In the tower each vertex sees the full next block and its internal out-neighbors, giving the displayed geometric sum. For height at least two the closed out- and in-neighborhoods each have a unique partially occupied outer block. Equality would force the same partial block and then the same full next and previous blocks, impossible for \(g\ge3\). A cycle using outer arcs needs at least \(g\) such arcs, and the same girth holds inside by induction. Choosing one vertex per block attains it. For \(g=q+1\) both tight families have \(qd=n-1\).

**Limit of the numerical freeness test.** The degree sequence by itself does not even certify the girth hypothesis. For comparison with \(I(2q+1,2)\), take steps \(1,-1\) on the same circle, which violate freeness by a digon. All closed neighborhoods are three consecutive vertices, distinct by their middle positions since \(2q+1\ge5\). Thus (3.6) gives a single vertex and (3.7) holds with the same \(d=2\). Both schemes have identical unmarked data and equal orders even at the coordinate points. In contrast (3.4) detects the digon immediately. This control lies outside the free class and is used only to identify the missing hypothesis.

### 3.3. Substitution and independent reversals

For \(G[H_1,\ldots,H_m]\) write \(V_j=V(H_j)\), \(Z_j=Z\cap V_j\). The transition in (3.1) before the empty-set convention is
\[
 B(Z)\cap V_j=
 \begin{cases}
 \varnothing&\exists\,j\to k\text{ in }G\text{ with }Z_k\ne\varnothing,\\
 \{i\in V_j:N^+_{H_j}[i]\cap Z_j=\varnothing\}&\text{otherwise}.
 \end{cases} \tag{3.8}
\]
This is the closed-neighborhood union rule, so (3.8) and (3.3) are a finite substitution law for the whole sequence and \(\lambda_1\). The transition is retained on subsets, including empty inputs. Under refinement the two ways of taking unions agree by the first pair of distinct blocks in the addresses of two vertices. The empty-set convention is applied once to the assembled output.

**Theorem 3.3.** In \(C_\ell[H_j]\), \(\ell\ge3\), suppose every nonsingleton child has neither a vertex receiving from all other vertices nor one sending to all others. Independent reversals of any children preserve every \(d_t\). In fact the block sizes and the scalar series \(\mathbf1^T(I-zP_j)^{-1}\mathbf1\), \(P_j=I+A_{H_j}\), suffice.

**Proof.** For \(r\in V_j\), the closed inset is \(V_{j-1}\cup N^-_{H_j}[r]\). By (3.6) the only possible members of \(B_2(r)\) lie in \(V_{j-1}\), and each needs its entire next block in this inset. Therefore \(B_2(r)\) is empty for nonsingletons, and equals \(V_{j-1}\) for singletons. In the latter case
\[
 B_{2a}(r)=V_{j-a},\qquad
 B_{2a+1}(r)=V\setminus(V_{j-a}\cup V_{j-a-1})\quad(a\ge1).
 \tag{3.9}
\]
Indeed a full block excludes itself and its predecessor at the next transition. On the resulting complement, exactly vertices in the predecessor have their closed out-neighborhood inside the two excluded blocks. All these sets are nonempty.

Write \(b_{t,j}^*=b_t|_{V_j}\), \(s_{t,j}=\mathbf1^T b_{t,j}^*\), \(S_t=\sum_j s_{t,j}\), with negative times zero. In the recurrence for \(b_t\) the age-one term on block \(j\) is \((S_{t-1}-s_{t-1,j+1})\mathbf1-P_j b_{t-1,j}^*\). For \(a\ge2\) put \(\eta_a(j,k)=[V_j\subseteq B_a(r)]\) for singleton \(V_k=\{r\}\), and zero otherwise. Then
\[
 \begin{split}
 c_{t,j}&=d_t-S_{t-1}+s_{t-1,j+1}
       -\sum_{a=2}^t\sum_k\eta_a(j,k)s_{t-a,k},\\
 b_{t,j}^*&=c_{t,j}\mathbf1+P_j b_{t-1,j}^*,\qquad
 s_{t,j}=\sum_{a=0}^t c_{t-a,j}\mathbf1^TP_j^a\mathbf1 .
 \end{split} \tag{3.10}
\]
Finally (3.3) gives \((1+z)D=1+z u\sum b_tz^t\), where \(u_r=1+z\) for nonsingleton children and \(u_r=1/(1-z)\) otherwise. This determines \(d_{t+1}\) from block totals through time \(t\), completing the scalar recursion. Transposition preserves each displayed walk sum, and the assumptions ensure the same rule applies after any reversals. \(\square\)

### 3.4. A marked law in every codimension

The next law uses the linear systems as boundary data. It is a finite algebraic calculation at each time and an infimum for the growth rate. Only in codimension one do we assert a finite rational-series formula for all times.

For \(0\le p\le N\), let \(\delta_p(t)\) be the projective degree counting points of the graph of \(F^t\) cut by a general source \(p\)-plane and a general target plane of codimension \(p\). General means outside a proper algebraic exceptional set of the coefficients. We give details establishing the counts and the limit. Use the child forms and child totals to assemble
\[
 W_{ji}(x)=(M_{H_j}x_j)_i+
       q\sum_{j\to k\text{ in }G}\mathbf1^T x_k .
 \tag{3.11}
\]
At each time \(a=0,\ldots,t\) take a fresh vector \(x^{(a)}\), setting one fixed reference coordinate, indexed by 0, equal to 1. Use \(N-p\) generic homogeneous linear equations on \(x^{(0)}\) and \(p\) on \(x^{(t)}\). Over the rational function field of their independent coefficients take the quotient algebra with these equations and
\[
 x_i^{(a+1)}W_i(x^{(a)})=W_0(x^{(a)})\quad(i\ne0,\ 0\le a<t),
 \qquad w\prod_{a<t}\prod_i W_i(x^{(a)})=1 .
 \tag{3.12}
\]
Here \(i\) in (3.12) ranges over flattened addresses and \(w\) is one extra variable. Denote its vector-space dimension by \(r_p(t)\).

**Theorem 3.4.** For arbitrary heterogeneous substitutions,
\[
 \delta_p(t)=r_p(t),\qquad
 \lambda_p(F)=\lim_{t\to\infty}\delta_p(t)^{1/t}
             =\inf_{t\ge1}r_p(t)^{1/t}.
 \tag{3.13}
\]
In particular \(\delta_0(t)=\delta_N(t)=1\) and \(\delta_1(t)=d_t\). Nested substitution only requires adding child totals at the successive separating blocks in (3.11).

We use the following elementary local fact in the count and the degeneration below. A square system \(f(x,a)=0\) of regular functions with invertible derivative \(J\) in \(x\) at a solution admits exactly one nearby solution for each sufficiently small change of \(a\). On a sufficiently small closed ball the map \(x\mapsto x-J^{-1}f(x,a)\) has derivative norm below \(1/2\) by continuity. For parameters sufficiently close the center moves by less than half the radius, so the map preserves the ball. Successive iterates converge by the geometric bound on their differences and the same contraction estimate gives uniqueness. This proves the local implicit function assertion used here.

**Proof of the count.** The equations select the open graph of a chain of isomorphisms. It is dense since each step is birational. The closure of this chain in the product of projective spaces is compact over \(\mathbb C\). A generic endpoint slice misses its boundary, and the same holds for the ordinary two-endpoint graph. Here are details of the parameter argument. On a nonempty affine chart the coordinates of the closure generate a domain of transcendence degree \(N\), being rational functions of the initial point including its coordinates. A proper closed subset has at most \(N-1\) independent parameters on each irreducible piece. Indeed, if \(N\) independent functions survived in a proper prime quotient, any nonzero element killed by the quotient would satisfy a polynomial equation over their lifts with nonzero constant term after clearing denominators, contradicting independence in the quotient. There are finitely many pieces, since polynomial ideals satisfy the ascending chain condition. For recall, leading monomial ideals stabilize in an ascending chain because every infinite sequence of nonnegative exponent vectors has a componentwise nondecreasing subsequence, by successive extraction in each coordinate. Equality of nested leading ideals forces equality of the ideals by reduction. Hence splitting a closed set into proper closed subsets terminates in finitely many irreducible pieces. At a given boundary point each of the \(N\) endpoint equations solves for one separate coefficient, so the resulting coefficient tuples have fewer independent parameters than the full coefficient space. They satisfy a nonzero polynomial relation, and finitely many charts and pieces are excluded by the product of these relations.

Before passing to the coefficient field, solve for the intermediate points, \(w\), and one coefficient per endpoint equation using the reference coordinates. The resulting incidence ring is a localization of a polynomial ring in the initial \(N\) coordinates and the remaining coefficients. Its number of independent variables equals the total number of coefficients. The coefficients themselves are independent. Indeed at any point of the open graph we may choose the incident linear equations to have independent differentials in the initial coordinates, since the chain has invertible differential. By the implicit function theorem the coefficient projection then contains a complex open set. Consequently after passing to the coefficient field our domain is generated by finitely many algebraic elements. It is a finite field extension.

For clarity, its dimension counts distinct generic solutions. Choose a monomial basis including 1 and clear the finitely many denominators in its multiplication tables by the generators. After inverting those denominators the basis spans by multiplication and remains independent by passage to the field. Each generator has a separable minimal polynomial in characteristic zero. Invert also the denominators and discriminants of these polynomials. On specialization the commuting multiplication matrices are separately diagonalizable and thus simultaneously diagonalizable, by restricting each to the eigenspaces of its predecessors. Their regular algebra acts faithfully, so its dimension \(r_p(t)\) makes it the entire algebra of diagonal matrices of that size. Its characters are precisely the solutions, all simple. Equivalently, failure of full differential rank on the graph is a proper algebraic condition on the incidence space by the choice of independent differentials above, hence generically avoided by the same parameter argument. These arguments apply unchanged with an invertible projective linear map inserted at a junction, using also its matrix entries as free parameters.

This gives a finite calculation using polynomial arithmetic alone. For example one can enumerate degree bounds on polynomial multiples of the relations, and use linear algebra to find reductions of products of a proposed finite monomial basis by every generator. Spanning follows by induction from these reductions and 1. Independence is certified when the reduction matrices commute, satisfy the relations and send the vector of 1 to the proposed basis vectors under the corresponding monomials. Indeed this gives a surjection from the quotient onto that vector space. Enumerating basis sizes and bounds together terminates by existence of a basis and finite ideal-membership identities.

The extreme counts follow from birationality. For \(p=1\) a general line misses the common zeros of the reduced tuple. To see this, choose one nonzero form and a linear combination of the others avoiding each of its finitely many irreducible factors. These two coprime forms have coprime restrictions as polynomials in one variable over the field of the other variables, after choosing a direction where their leading forms are nonzero. The univariate Bézout identity then excludes simultaneous zeros on a general parallel line, also at infinity by the direction choice. Thus the same holds for a general line by nonvanishing of its resultant. A general target hyperplane now cuts a binary form of degree \(d_t\), with simple roots by the preceding transversality argument.

**Proof of the growth law.** We show
\[
 \delta_p(s+t)\le \delta_p(s)\delta_p(t).
 \tag{3.14}
\]
Slice the first chain of length \(s\) at its source by \(N-p\) equations, and the second of length \(t\) at its target by \(p\). Write \(X,Y\) for the first target and second source in two independently general bases. Join them by \(Y_i=\tau^i X_i\) projectively for \(0\le i\le N\) and \(\tau\ne0\). At any limit as \(\tau\to0\), the relations
\(X_iY_j=\tau^{j-i}X_jY_i\) for \(i<j\) force
\(X_{<k}=0,\ Y_{>k}=0\) for some \(k\), by taking the least nonzero index of \(X\). For \(k>p\) the first chain has more than \(N\) general conditions, and for \(k<p\) the second does. These intersections are empty by the coefficient count above. For \(k=p\) there are exactly \(\delta_p(s)\delta_p(t)\) transverse pairs, away from the boundary and with \(X_pY_p\ne0\), since an extra equation is generically avoided.

Near each such pair normalize \(X_p=Y_p=1\). The junction equations are
\(X_i=\tau^{p-i}Y_i\) for \(i<p\) and \(Y_j=\tau^{j-p}X_j\) for \(j>p\). Their specialization gives precisely the independent plane cuts just counted. Each pair therefore continues uniquely for small \(\tau\) by the implicit function theorem. Compactness of the chain closures rules out any other solutions tending to zero in the parameter. This product is the generic joined count. Indeed the two bases and endpoint equations can also be chosen generic for the joined count at \(\tau=1\), since the change between the bases ranges over all projective linear maps. The exceptional polynomial then excludes only finitely many nonzero \(\tau\). At the identity junction the \(\delta_p(s+t)\) generic transverse solutions persist under nearby changes of junction and endpoint equations. Such changes can be generic, proving (3.14). The division-with-remainder argument of Theorem 3.1 proves (3.13). Finally (3.11) follows directly by separating internal and external targets of a vertex. Under refinement each external target contributes exactly once, at the first distinct block, giving the claimed compositional rule. \(\square\)

## 4. Flag valuations and substitution of section rings

### 4.1. A lattice convention with an exact asymptotic

Order the vertices. One may use a topological order on an acyclic graph (repeatedly remove a vertex without predecessors, which exists since following predecessors indefinitely would repeat), a cyclic order with a cut on an interval, or a concatenation of child orders. In coordinates \(Y\), take the flag given by successively setting the first \(N\) coordinates to zero. Trivialize a homogeneous section by the appropriate power of the last coordinate. Its successive orders of vanishing are the lexicographically least exponent after dropping the last coordinate. Indeed at each cut take the least power, divide by it and restrict. Denote this valuation by \(\nu\). Products add least exponents since the product of the least terms is the unique least contribution. In sums the valuation can only increase above the smaller one. Each initial coefficient space has dimension one. We restore the last exponent in displays of known total degree. Orders in \(Y=Mx\) and in the original \(x\) are different markings.

Take a finite nonempty integral configuration \(U\), and form the algebra generated by \(tY^u,\ u\in U\), graded by the power of \(t\). For arbitrary exponents one may work on a torus, using all the exponent coordinates and the same least-term rule. Adding a fixed vector to \(U\) translates each degree by the corresponding multiple and realizes a nonnegative system. Homogenize by a spare coordinate if needed. Write
\[
 S_\nu=\mathbb N\{(1,u):u\in U\},\quad
 \Delta_\nu=\overline{\bigcup_{b>0} b^{-1}(S_\nu)_b}
             =\operatorname{conv}U,\quad
 \Lambda_U=\sum_{u\in U}\mathbb Z(u-u_0),\quad r=\operatorname{rank}\Lambda_U .
                                                                    \tag{4.1}
\]
Here \((S_\nu)_b\) is the exponent set in grade \(b\) and \(u_0\in U\). These are the valuation semigroup and Newton–Okounkov body of the specified series. Distinct monomials are independent, and the possible leading terms of linear combinations are exactly the monomials present. Rational convex combinations are dense by rounding all but one coefficient down at a common denominator. This proves (4.1).

**Theorem 4.1.** With measure giving a fundamental cell of \(\Lambda_U\) volume one,
\[
 \dim R_b=\#(S_\nu)_b
       = b^r\,\operatorname{vol}_{\Lambda_U}(\Delta_\nu)+O(b^{r-1}).
                                                                    \tag{4.2}
\]
In rank zero the dimension is exactly one. For each \(l\ge1\) the series generated by grade \(l\), regraded to one, has body \(l\Delta_\nu\), the same difference lattice, and the rescaled volume is exact at every \(l\).

**Proof.** Intersect the cone on \((1,U)\) with their integer group, obtaining \(\overline S\). Every element is a nonnegative integral combination of the generators plus one of finitely many remainders in the group. To see this, express it with real nonnegative coefficients and remove the floors. Remainders lie in a bounded sum of segments. Write each remainder \(f=a_f-b_f\) with \(a_f,b_f\in S_\nu\), possible by group membership. Then \(c=\sum b_f\) satisfies \(c+\overline S\subseteq S_\nu\). The grade \(b\) slice of \(\overline S\) consists of the points of \(b\Delta_\nu\) in \(bu_0+\Lambda_U\). In lattice coordinates tile by half-open unit cubes at those lattice sites. The difference from the polytope lies within fixed distance of its boundary. Each facet is contained in a hyperplane in a box of side \(O(b)\), whose fixed-thickness neighborhood in that box has volume \(O(b^{r-1})\) by integrating along a nonparallel coordinate. This gives the estimate for \(\overline S\). The translated lower bound at grade \(b-c_0\), with \(c_0\) the grade of \(c\), gives the same leading term. Finally grade \(l\) includes \(lu\) and \((l-1)u_0+u\) for each \(u\). These determine the asserted hull and lattice, and every product at a multiple of \(l\) groups into such grades. This proves the finite-generation case of the Fujita and Kaveh–Khovanskii asymptotics used here, including possible holes. \(\square\)

An exact volume rule used below is to subdivide the convex hull into simplices and sum
\[
 \operatorname{vol}_{\Lambda_U}(\Delta_\nu)
   =\frac1{r!}\sum_{\sigma}
       |\det_{\Lambda_U}(u_1-u_0^\sigma,\ldots,u_r-u_0^\sigma)| .
                                                                    \tag{4.3}
\]
Here \(u_0^\sigma,u_1,\ldots,u_r\) are the vertices of a simplex. One may enumerate supporting facets by testing the hyperplanes spanned by affinely independent \(r\)-tuples in the affine hull, retaining a closed side containing all points and merging coplanar faces. Cone from a chosen vertex over the facets missing it, recursively within these facets. Rays from the chosen vertex through interior points exit through such facets, uniquely off lower-dimensional overlaps. This proves coverage up to measure zero. A simplex is the linear image of the unit simplex, whose measure is \(1/r!\) by successive integration. Lattice coordinates can be obtained by integral column operations on the generators. Euclidean division in the first nonzero row leaves a single positive gcd and zeros, then recurse on the zero columns in the remaining rows. The operations preserve the generated group and give an independent basis. Thus (4.3) includes the lattice index, even when the configuration sits in a proper sublattice.

### 4.2. The score ring and the graph series

Use \(Y=y=M_Bx\) for the score flag. The score forms give \(U=\{e_i\}\), and the reciprocal system gives \(U=\{\mathbf1-e_i\}\). Their respective grade \(b\) sets are
\[
 \{a\ge0:|a|=b\},\qquad
 \{b\mathbf1-a:a\ge0,\ |a|=b\}
 \quad\text{in the integral lattice}.                              \tag{4.4}
\]
In particular the bodies are the unit simplex and its reflected translate, both of normalized volume one. Here and below normalized volume in rank \(r\) means \(r!\) times lattice measure. Both Hilbert functions are \(\binom{b+N}N\). In rank zero use a single grade generator. All claims follow by counting the times each generator occurs. They hold for the adjoint and the systems (1.3) as well.

One can keep both systems together. On the graph a bidegree \((a,b)\) section from the product restricts on the torus to \(y^{u-v}\) with \(|u|=a, |v|=b\). Use the diagonal series with grade \(l\) given by \((la,lb)\), \(a,b\ge0\), \(a+b>0\). Write \(\Sigma=\operatorname{conv}\{e_i\}\). Its body, support rule and normalized volume are
\[
 \begin{aligned}
 \Delta_{a,b}&=a\Sigma-b\Sigma,\\
 |z^+|&\le la,\qquad |z^-|\le lb,\qquad \sum z_i=l(a-b),\\
 N!\operatorname{vol}(\Delta_{a,b})
   &=\sum_{j=0}^N\binom Nj^2 a^{N-j} b^j .                         \tag{4.5}
 \end{aligned}
\]
In the support rule \(z^\pm\) are the two nonnegative parts of an integral vector. Pad them with the same nonnegative vector of the missing mass. This proves sufficiency and the real version too. Grouping the two sides separately gives generation in grade one. The difference lattice is the full sum-zero lattice since a unit can move between any two positions on at least one side.

For the volume, the regular equations in §2 give the bivariate Hilbert series \((1-st)^N/((1-s)^n(1-t)^n)\). Each equation multiplies by \(1-st\) since multiplication by it is injective in the preceding quotient. Thus for positive \(a,b\) the grade \(l\) count at large \(l\) is the \(N\)-fold backward difference in direction \((1,1)\) of \(\binom{u+N}N\binom{v+N}N\) at \((la,lb)\). Its leading term is obtained by applying \((\partial_u+\partial_v)^N\) to \(u^Nv^N/(N!)^2\), since each difference lowers total degree at least once and the first derivative gives that term by binomial expansion. This is exactly the last line of (4.5) after (4.2). With a zero parameter use the corresponding simplex. This independently explains the mixed coefficients of the graph class in (2.2).

For arbitrary substitution, in joined score coordinates the full simplex is the convex hull of the embedded child simplices. At a fixed grade choose nonnegative child grades summing to that grade. For the graph series use two such lists independently summing to \(la,lb\), subtracting the child vectors blockwise. For reciprocal sections in original homogeneous degrees translate by \(l\mathbf1\) when subtracting \(l\) target factors. These are exact semigroup rules by splitting the exponent vectors. Real grades give the body rule. Plug the total order into (4.5), or equivalently apply (4.3).

### 4.3. Occupation of directed walks

For a walk \(v_0\to\cdots\to v_k\), take the monomial \(\prod_{h=0}^k x_{v_h}\). Let \(U_k(D)\) be its set of exponent vectors, duplicates removed, including \(U_0=\{e_i\}\). For closed walks of \(k\ge1\) edges take only the first \(k\) visits, giving \(U_k^\circ\). Use the algebra generated in grade one at each fixed length, and the monomial flag in \(x\). An empty set gives a ring with only constants, empty body and zero positive-grade counts. Equations (4.1)–(4.3) compute the semigroup, body and asymptotic volume in all other cases. Write \(+\) for setwise vector addition and \(\iota_i\) for extension by zero from a child.

**Theorem 4.2.** For \(D=G[H_i]\) the open support is
\[
 U_k(D)=
 \bigcup_{\substack{i_0\to\cdots\to i_s\ \mathrm{in}\ G\\
                         h_j\ge0,\ \sum h_j+s=k}}
       \ \sum_{j=0}^{s}\iota_{i_j} U_{h_j}(H_{i_j}).                  \tag{4.6}
\]
Include \(s=0\). The closed support is the union of the internal \(\iota_i U_k^\circ(H_i)\) and terms indexed by an outer closed walk of \(s>0\) edges, taking its \(s\) positions and \(\sum_{j=0}^{s-1} h_j+s=k\). For the bodies replace the child sets by their convex hulls and take the convex hull of the displayed union. With the **integral** lists supplied by (4.6), formula (4.3) is the corresponding exact substitution law for volume.

**Proof.** Cut any walk at changes of child. Each run contributes exactly \(h_j+1\) visits. Conversely all indicated choices concatenate because the joins are complete, including the final join in the cyclic case. A closed walk with crossings may be cut just after a crossing since the monomial forgets its starting time. Successive refinements split the same runs into the same maximal subruns, proving associativity. Convexification commutes with each finite sum since independent convex combinations can be multiplied to give joint coefficients, proving the body rule. The grade \(l\) support takes \(l\) sums of the union, so differences for the lattice include differences between distinct outer itineraries. Discarding those or adding only child volumes would have no justification. \(\square\)

The endpoint-free series used here is deliberate. Retaining all degree-one **ordered** endpoint pairs of one-step walks recovers \(A\). By contrast a closed support detects the girth through its first nonempty level. At the first allowed length it consists of the distinct columns of \(R\) in §1. The equality of unmarked bodies in §8 will hold even before taking convex hulls.

## 5. Directed positivity and a diagonal slice

The universal threshold (2.3) cannot distinguish games of the same order. The following marked divisor system retains the individual outputs. On \(Y=(\mathbb P^1)^V\) let \(H_i\) be the pullback of a point from factor \(i\), let \(o=(0,\ldots,0)\), and let \(\pi:\widetilde Y\to Y\) blow up \(o\) with exceptional divisor \(E_o\). In dimension one take the ordinary point divisor. Use the score divisors
\[
 D_j=\sum_i M_{ij}H_i,\quad D(w)=\sum_j w_jD_j,\qquad
 \epsilon_o(D)=\sup\{t\ge0:\pi^*D-tE_o\ \text{is nef}\}.
                                                                    \tag{5.1}
\]
These are ordinary point Seshadri constants in a specified family. In input valuation coordinates the body of \(\sum u_iH_i\), \(u_i\ge0\), is the box \([0,u]\). For integral \(u\) this follows by taking separate binary monomials in the factors, and the grade \(b\) system has all exponents \(0\le a_i\le bu_i\). Use scaling for rationals and limits of the boxes for reals.

### Theorem 5.1. The Seshadri and jet forms of the game

For a probability input \(w\), put \(u=Mw\). Then
\[
 \begin{aligned}
 \epsilon_o(D(w))&=\min_i u_i=\max\{t:t\mathcal P_V\subseteq[0,u]\},\\
 v_q(D)&=\max_{w\in\mathcal P_V}\epsilon_o(D(w))
       =\max\{t:t\mathbf1\in\mathcal B\},\\
 \mathcal B&=\operatorname{conv}\bigcup_j[0,M e_j]
             =\bigcup_{w\in\mathcal P_V}[0,Mw],\\
 v_q(D)&=\min_{p\in\mathcal P_V}
                  \operatorname{width}_p(\mathcal B).
 \end{aligned}                                                       \tag{5.2}
\]
Width means maximum minus minimum of the dot product with \(p\). The bound \(v\le1\) is equivalent to the absence of any normalized divisor in (5.1) having nef threshold greater than one. It is also equivalent to **zero ambient volume** of \(\mathcal B\cap[1,\infty)^V\).

**Proof.** The proper transform of the \(i\)-th coordinate line through \(o\) has degree \(u_i-t\), since it passes through the center simply. Conversely \(\pi^*\sum H_i-E_o\) is generated. In the multilinear Segre system take all binary monomials except the constant in the affine chart at \(o\). They have no common zero away from \(o\), since at any other point one can choose a nonzero monomial using a nonzero nonconstant factor. The linear terms at \(o\) are every coordinate, so after dividing by the exceptional equation on a blowup chart they have no common zero on the exceptional divisor either. For \(0\le t\le\min u_i\), take \(t\) times this generated class plus \(\sum_i(u_i-t)\pi^*H_i\). This is nef by additivity of degrees. The box assertion follows by testing its coordinate intercepts. Convex combinations of boxes equal the box of the corresponding combination of upper corners since each coordinate splits independently into the available intervals. This proves the union formula. The minimum of the linear form on the union is zero, its maximum is \(\max_j(M^\top p)_j\), proving the width statement via (1.1). If the diagonal exceeds one the intersection contains a box of positive volume. Otherwise every point of the intersection lies on a coordinate hyperplane \(x_i=1\), a finite union of null sets. \(\square\)

The box union itself is a Newton–Okounkov body by taking all integral monomials in the column boxes as the grade-one list in (4.1). This is a **marked** series and is excluded from the unmarked blindness assertion. For any integral multiplicities \(b_j\ge0\) of total \(l>0\), set \(d=Mb\). Global sections of \(D(b)\) separate all jets through order \(k\) at \(o\) exactly for \(k\le\min d_i\). The required monomials have total degree at most \(k\), and the missing pure power in a shortest direction proves necessity. Equivalently the greatest integer exceptional coefficient removable while retaining a generated system on the blowup is \(\min d_i\), by the tensor product proof of (5.2) and the coordinate lines. Thus weighted CH says this greatest coefficient is at most \(l\) for **every** such integral \(b\). Rational inputs suffice because any strict excess persists under sufficiently close rounding.

Here is a related check on the scope of symbolic comparisons. On replacing each vertex by \(q\) independent copies with complete external joins, closed cover exponents of grade \(l\) obey \(c_{ih}+\sum_{i\to j} b_j\ge l\) for copy \(h\), with \(b_i=\sum_h c_{ih}\). Summing gives \(Mb\ge ql\mathbf1\), hence \(|b|\ge ql/v\). Conversely round each copy up to \(\lceil l w_i/v\rceil\) from an optimal input. This costs at most \(ql/v+nq\) and satisfies every inequality. The limiting slope is precisely \(q/v\), explaining why separation from the unrestricted marked constant of Pillar 27 is impossible.

### 5.2. Rigidity

Suppose \(p\) is a dual certificate of ceiling one with support \(X\) and strict inequalities at all \(j\notin X\). Write \(M_X=I+qA_{XX}\). Then \(v=1\) if and only if
\[
 M_X^\top p_X=\mathbf1,\qquad
 w_X=M_X^{-1}\mathbf1>0,\qquad q\, w_X(O(z)\cap X)\ge1\quad(z\notin X).
                                                                    \tag{5.3}
\]
At equality the optimal input is unique, with zero extension. If all exterior rows are strict, the dual is unique too. Indeed any optimal input at equality gives a pairing sandwiched between two ones. Strict exterior loads force its support inside \(X\), and all rows of \(X\) bind. The inverse vector has no zero coordinate by §1. Pairing again forces all core loads to bind. Conversely the two systems give unit mass by pairing, and the remaining inequalities complete the saddle. Interchanging roles under strict exterior rows gives the last claim.

In particular a **positive** input attaining one under the bound exists precisely in (5.3) with \(X=V\). More generally without a preselected certificate, positive attainment at value one forces \(M^\top p=\mathbf1\) for any optimal dual. The congruence of §1 makes it positive too. Thus the exact test for positive tightness is
\[
 M^{-1}\mathbf1>0,\qquad M^{-\top}\mathbf1>0,\qquad
 \mathbf1^\top M^{-1}\mathbf1=1 .                                  \tag{5.4}
\]
This is also the condition for the diagonal unit box to come from a positive mixture with all its sides exactly one and a strictly positive supporting normal at \(\mathbf1\). Indeed equality in the supporting inequality at a positive mixture forces every column to bind, and the converse follows from the two inverse systems.

## 6. Two geometric sufficient conditions

The first condition measures the colength growth of a plane ideal. The second uses an area of a centered sum of segments. Both use a restricted projection of the score system. The only choices are a nonempty support \(X\) and a bipartition \(X=U\sqcup W\) with both parts nonempty. For the first, **IN**, no two points of \(X\) having equal base order in (2.3) for \(F\) may be separated. For the second, **OUT**, impose this requirement for the adjoint. Thus the partition uses actual exceptional multiplicities on the full graph. On strong free graphs of order at least three this means full indegree and outdegree fibers respectively. The orders are restricted to \(X\) before taking fibers. For a given partition put
\[
 z_j=(a_j,b_j)=\left(\frac{\sum_{i\in U} M_{ij}}{|U|},
                       \frac{\sum_{i\in W} M_{ij}}{|W|}\right).
                                                                    \tag{6.1}
\]
These are the two coordinates of the projected upper corners of the column boxes in (5.2), using the two coordinate averages. The tests below compute their own positive normal \(c\) from \(j\in X\). In both require
\[
 c\cdot z_j<c\cdot\mathbf1\qquad(j\notin X).                         \tag{6.2}
\]
The resulting dual has total masses \(c_1/(c_1+c_2),c_2/(c_1+c_2)\) uniform within the respective parts. There is no continuous parameter to fit. These tests concern a restricted class of supports and projections. They need not accept every graph having a dual.

### Theorem 6.1. IN by a local multiplicity

Let \(A_*=\max_{j\in X}a_j>1,\ B_*=\max_{j\in X}b_j>1\) be required. Take \(l=|U||W|\) and form the plane monomial ideal
\[
 J=(x^{\alpha_j}y^{\beta_j}:j\in X),\qquad
 (\alpha_j,\beta_j)=l(A_*-a_j,B_*-b_j).
\]
Write \(r=\min_{\beta_j=0}\alpha_j,\ s=\min_{\alpha_j=0}\beta_j\) and require \(r,s>0\). Use \(c=(s,r)\). With \(e(J)=\lim_{k\to\infty}2\,\dim(\mathbb C[x,y]/J^k)/k^2\), the sufficient condition besides (6.2) is
\[
 \boxed{ e(J)\ \ge\ l\big[s(A_*-1)+r(B_*-1)\big]. }                \tag{6.3}
\]
It gives \(v\le1\). Equality holds if and only if all exponent points lie on the segment from \((r,0)\) to \((0,s)\), (6.3) binds, and the inverse positivity and exterior row conditions of (5.3) hold. For positive attainment take \(X=V\).

**Proof.** Let \(Q\) be the convex hull of the exponent points plus the positive quadrant. Then \(e(J)\) is twice the area of its complement in the quadrant. Indeed all exponents in \(J^k\) lie in \(kQ\). Conversely for a point of \(kQ\) round down its coefficients of the exponent list, which sum to \(k\) before rounding, and fill the shortfall with the first generator. A fixed translation by \((C,C)\), where \(C\) is the list size times its largest coordinate, makes every integral point so obtained divisible by the resulting product. Hence all integral points of \((C,C)+kQ\) are in the ideal. The missed exponents lie in the rectangle \([0,kr]\times[0,ks]\). Counting unit squares, the fixed-width strips along the finitely many scaled boundary segments cost \(O(k)\), proving the formula. In particular this is the ordinary Hilbert–Samuel multiplicity at the origin since the quotient is supported there.

The two axis powers give \(e(J)\le rs\). For any generator \((x,y)\) below the axis chord, inserting it leaves complement inside the two triangles with common vertex zero and successive bases \((r,0),(x,y),(0,s)\). Above the chord \(sx+ry\ge rs\). Thus always
\[
 e(J)\le s\alpha_j+r\beta_j\quad(j\in X).                           \tag{6.4}
\]
Combining with (6.3) gives \(c\cdot z_j\le c\cdot\mathbf1\), proving dual feasibility. At equality every core comparison binds by (5.3), so all values in (6.4) equal the right side of (6.3). The two intercepts give \(rs\), forcing the segment and sharpness conditions. Conversely points on the chord give the whole chord as lower boundary, \(e(J)=rs\), and equality in (6.3) now gives every required load. Apply (5.3). \(\square\)

### Theorem 6.2. OUT by a Newton–Okounkov area

Put \(\bar z=|X|^{-1}\sum_{j\in X}z_j,\ u_j=z_j-\bar z\) for \(j\in X\), and set
\[
 w=\sum_{u_{j,1}>0} u_j,\qquad c=(-w_2,w_1),\qquad
 Z=\sum_{j\in X}[0,u_j].
\]
Require \(c_1,c_2>0\). Besides (6.2) use the sufficient condition
\[
 \boxed{\operatorname{area}(Z)\le 2c\cdot(\mathbf1-\bar z).}          \tag{6.5}
\]
Area means ordinary coordinate area, zero on lower-dimensional sets. This is the area of a rational Newton–Okounkov body. Clear a common denominator \(b\), take the grade-one list of sums of any subset of the \(bu_j\), and scale the resulting body by \(1/b\). Formula (4.1) gives the assertion since the unit cube is the convex hull of its corners (multiply independent two-term convex coefficients). Convert the lattice in (4.2) to coordinate measure as in (4.3).

Then \(v\le1\). Equality holds if and only if \(Z\) is a segment, \(c\cdot\bar z=c\cdot\mathbf1\), and the inverse positivity and exterior row conditions of (5.3) hold. For positive attainment take \(X=V\).

**Proof.** The area is \(\sum_{i<j}|\det(u_i,u_j)|\). In fact adjoining a segment to a convex polygon increases area by its length times the width perpendicular to it, by integration along parallel lines. Widths add on sums by independent maximization and minimization, giving the formula by induction, also for parallel segments or points. For each \(j\), the numbers \(\det(u_i,u_j)\) sum to zero. Their sum over any subset is at most half their absolute sum. Hence
\[
 c\cdot u_j=\det(w,u_j)
       \le\tfrac12\sum_i|\det(u_i,u_j)|
       \le\tfrac12\operatorname{area}(Z).                            \tag{6.6}
\]
Together with (6.5) this bounds every core load. Under equality of the game all these loads bind, so their average binds and (6.5) forces zero area. The determinant formula gives collinearity, and \(c>0\) excludes the point case. Conversely a segment makes all deviations parallel to the nonzero \(w\). Thus all projected loads equal the mean and (5.3) applies. \(\square\)

### 6.3. Calibration of the two tests

A useful common model has \(m=qd+1\) tight interval slots in the outer interval of step \(d\), with \(U\) one entire slot and every other slot of the same size. Suppose each slot is internally a tight regular graph, allowing singletons. On \(X\), their union, the corner list is
\[
 (a_j,b_j)=\left(t_j,\frac{m-t_j}{m-1}\right),\qquad
 t_j=\begin{cases}
 1&j\in U,\\
 q&j\text{ in one of the next }d\text{ slots},\\
 0&\text{otherwise}.
 \end{cases}                                                        \tag{6.7}
\]
Indeed the law uniform in each slot with mass \(1/m\) binds at every core column, and the first coordinate follows by counting the internal and external incidences. Both extremal values occur. For IN the intercepts are \(r=lq,\ s=lq/(m-1)\) and all points lie on the chord. The normal is proportional to \((1,m-1)\) and (6.3) binds. For OUT the centered vectors lie on a line of slope \(-1/(m-1)\), with positive first-coordinate sum on the positive side, giving the same normal and equality in (6.5). Thus whenever the respective exceptional orders separate \(U,W\) and (6.2) holds, the test succeeds. On a bare regular interval the contact order is constant, precluding this particular split. The uniform saddle there is already exact.

Both tests can attain **positive** equality. For example, on \(C_{q+1}\) take a single slot \(U=C_{q+1}\) and all others \(I(2q+1,2)\), with no exterior. For either semidegree the small slot has degree \(2q+2\) and the other slots have degrees \(q+3\) or \(2q+3\) according to the adjacent slot size. Thus the partition respects both marks for \(q\ge2\). Formula (6.7) applies, and equal mass per slot split uniformly gives all scores and loads one.

### 6.4. Strict certificates away from a segment

The volume inequalities also apply when the interior projections span the plane. Here are two all-cutoff examples. Both use the full vertex set as support.

**IN with \(e(J)<rs\).** Set \(h=q+2,\ k=q+1,\ \ell=q^2-q+2\). Replace the positions of \(C_\ell\) by independent sets of respective sizes \(1,h,1,\ldots,1,k\). Take \(U\) to be the vertex in position zero. Complete joins give strength and girth \(\ell\ge q+1\) since \(\ell-q-1=(q-1)^2\). Its indegree \(k\) is distinct from the others, which are \(1,h\). Put \(m=|W|=q(q+1)+2\). At \(U\), its successors, the vertex after them, and all remaining vertices the four corners are respectively
\[
 (1,qk/m),\quad(q,1/m),\quad(0,(1+qh)/m),\quad(0,(q+1)/m).
\]
The first coordinate counts the diagonal and exits of \(U\), and the second counts all remaining contributions. Here \(l=m\), so the intercepts are \(r=mq,\ s=qh\). The only possible lower vertex between the intercepts is \((m(q-1),q+1)\), coming from \(U\). It lies strictly below the chord since \(q+1<h\). The triangle calculation of (6.4) gives
\[
 e(J)=s m(q-1)+r(q+1)<rs,
 \qquad l[s(A_*-1)+r(B_*-1)]=s m(q-1)+r(q-1).
\]
The inequality is strict, hence so are all loads by (6.4).

**OUT with positive area.** Let \(n=8(q+1)+1,\ m=n-1\). Add \(0\to2\) to \(C_n\) and take \(U=\{0\}\), the unique vertex of outdegree two. Each edge advances at most two and the cycle remains, giving freeness and strength. At \(0,1,2\) and every other vertex respectively the projected corners are
\[
 (1,q/m),\quad(q,1/m),\quad(q,(q+1)/m),\quad z_*=(0,(q+1)/m).
\]
These span the plane. Their mean is \(((2q+1)/n,(q+1)/n)\) by the row sums. Only the first three exceed the mean in the first coordinate, so \(w=(n-3)(\bar z-z_*)\) and
\(c=(n-3)((q+1)/m,2q+1)/n\).
The zonotope is contained in a rectangle of widths at most \(2(2q+1)\) and \(2(q+1)/m\). Indeed each width is the sum of the absolute centered entries. The first is at most twice the sum of the first coordinates, the second at most twice the sum of deficits from the largest second coordinate. Therefore
\[
 0<\operatorname{area}(Z)\le4(2q+1)(q+1)/m
 <2\,\frac{n-3}{n}(2q+1)(1-(q+1)/m)
 <2c\cdot(\mathbf1-\bar z).
\]
The middle inequality uses \((q+1)/m=1/8\) and \((n-3)/n>1/2\). The last uses \(c\cdot\bar z=c\cdot z_*\). Again every load is strict.

## 7. Opposite strict separations on prime digraphs

### 7.1. Two families with the same core

Fix integers \(d\ge12,\ a\ge3\) and put
\[
 m=qd+1,\qquad a_0=a,\quad a_i=a+1\ (i\ne0),\qquad
 s_i=qa_i+1,\qquad H_i=I(s_i,a_i),\qquad X=I(m,d)[H_i].
 \tag{7.1}
\]
Outer labels are cyclic modulo \(m\). Denote a union of consecutive slots \(H_i,\ldots,H_j\) by \([i,j]\), with inclusive endpoints, and distinguish \(b_i=0\) in each internal labeling. In each construction the added vertices are independent. The following lists give **all** their incoming and outgoing arcs.

* **IN.** One personal vertex \(z_i\) per slot receives only from \(b_i\) and sends to \([i+1,i+d+1]\). Fix \(u\in H_1\setminus\{b_1\}\). There are \(q+2\) special vertices, all sending to \([d+1,2d+1]\). The first, \(z_*\), receives from \([1,d]\setminus\{u\}\). Each of the others receives from this same set with one further vertex of \(H_1\) omitted, different for each.
* **OUT.** There are \(q+2\) personal vertices \(z_{i,t}\) per slot. Each receives only from \(b_i\) and sends to \([i+1,i+d+2]\) with a single vertex of \(H_{i+1}\) omitted, different for each \(t\). Choose \(v\in H_0\) outside the omissions for \(i=-1\). All \(q+2\) special vertices receive from \([-d,-1]\). The first, \(z_*\), sends to \([0,d]\). Each of the others sends to this same set omitting \(v\) and one vertex of \(H_1\), different for each.

The choices exist since \(s_i\ge3q+1>q+2\). Every fixed cutoff gives infinitely many orders already with \(d=12\).

**Theorem 7.1.** Both families are strong, prime, irregular in each direction, nonnormal and of girth \(g=q+1\). Their unique optimal laws coincide, with value one and least common denominator as follows.
\[
 p_x=\frac1{m s_i}\quad(x\in H_i),\qquad
 p_z=0\quad(z\notin X),\qquad b_*=m s_0s_1.
 \tag{7.2}
\]
The two tests separate in both directions, allowing every choice of support. The degrees for the tests are measured in the full graph.

| Family | IN multiplicity | OUT area | Uniform dual on any nonempty subset | Positive optimal input |
|---|---|---|---|---|
| IN | passes | fails | none | none |
| OUT | fails | passes | none | none |

**Proof of the structural assertions.** The core is strong, and every added vertex has an entrance and an exit there. A cycle confined to one slot has length at least \(g\) by summing forward jumps. Every other cycle accumulates a positive multiple of \(m\) in the outer coordinate. Each ordinary arc contributes at most \(d\), with zero allowed internally. Every two-edge passage through an added vertex advances positively by at most \(2d\), as one sees from the endpoint lists. Hence at least \(g\) edges are needed. Outer jumps of length \(d\) repeated \(q\) times and a final jump of one attain the bound. A personal vertex has indegree one and larger outdegree. Thus the diagonal entries of \(AA^\top\) and \(A^\top A\) there differ. Core indegrees exceed one. In \(H_0\) the distinguished vertex has additional personal exits and all slot mates have the same special exits.

A module is a set for which each outsider has constant incidence in each direction on the set. A graph is prime if every proper module has at most one element. First, \(I(qr+1,r)\) is prime for \(r\ge1\). For a proper nonempty module choose a member \(j\) whose successor is outside. All members send to \(j+1\), so they lie in the cyclic interval from \(j+1-r\) through \(j\). Its earliest member \(w\) is the only member reached by the outsider \(w-r\), since \(2r<qr+1\). This forces a singleton.

A module of the enlarged graph intersects \(X\) in a module there. The indices it meets form an outer module by testing the missed slots. If it meets two slots, it meets every slot. An omitted core vertex would see a member in the next slot and miss one in the previous slot. Thus it contains all of \(X\), forcing every added vertex as well since each distinguishes core vertices. If the module meets just one slot, it contains a singleton there or the whole slot by internal primeness. In the latter case a personal vertex must join it because it distinguishes \(b_i\) from its slot mates. A vertex of the preceding slot then distinguishes that personal vertex from the slot. In the singleton case the sole core member has predecessors in \(d+1\) distinct slots, including its own. All these predecessors are outside the module. No added vertex receives from more than \(d\) slots, so none can join. Finally any two added vertices have different pairs of incoming and outgoing sets on the core. This excludes every proper nonsingleton module.

**Proof of the optimal laws.** On a core vertex both score and load at (7.2) are \(1/m+qd/m=1\) by regularity within each slot. An added vertex receives from at most \(d\) slots and therefore has load at most \(qd/m<1\). Its outgoing mass is at least
\[
 \frac{d+1-2/(3q+1)}m>\frac1q,
 \tag{7.3}
\]
since \(2/(3q+1)<1-1/q\). Thus every added row scores strictly above one. Pairing with the displayed opposite law shows that any optimum on either side is supported in \(X\) and binds at every core constraint. The principal score matrix on \(X\) is invertible by the determinant test \(\det M_X\equiv1\pmod q\), so both laws are unique. Since \(\gcd(s_0,s_1)=\gcd(qa+1,q)=1\), the asserted denominator follows. Its two different positive masses preclude any uniform subset dual.

**Proof of the two verdicts.** Put \(C=a+1+d+qd(a+1)\). In the core the two degrees are \(C-1\) on \(H_0\). The other slots have indegree \(C-q\) on \([1,d]\) and \(C\) elsewhere, and outdegree \(C-q\) on \([-d,-1]\) and \(C\) elsewhere. These counts follow by adding the internal degree and the sizes of the \(d\) neighboring slots. The following entries are sets containing all possible offsets on the indicated part.

| Family and mark | Subtract | \(H_0\) | \(X\setminus H_0\) |
|---|---:|---|---|
| IN, indegree | \(C+d+1\) | \(\{-1,q+1\}\) | \(\{-q,0,2,q+2\}\) |
| OUT, outdegree | \(C\) | \(\{-1,q+1\}\) | \(\{0,2,q+2,q+4\}\) |

For IN each core vertex receives \(d+1\) personal arcs and either zero or \(q+2\) special arcs. For OUT the slots in \([-d,-1]\) gain \(q+2\) special exits, and every distinguished vertex gains \(q+2\) personal exits. In each line the two sets are disjoint for every \(q\ge2\). Thus on support \(X\) the two mass classes of (7.2) are unions of the required degree fibers. Formula (6.7) with \(U=H_0\) proves the respective geometric inequalities with equality. The strict exterior bounds were proved above.

For the other direction in IN, \(b_0\) and \(u\) both have outdegree \(C\), since the former gains one exit and the latter gains none. In OUT, \(v\) and an unomitted vertex of \(H_{d+2}\) both have indegree \(C+(q+2)(d+2)\). Each receives the full personal contribution and only \(v\) receives a special arc, exactly one. Each collision identifies two different prescribed masses. Every feasible probability dual is optimal here, so uniqueness forces its support to be exactly \(X\) and rules out every such certificate. \(\square\)

### 7.2. Earlier sufficient conditions and the information in volumes

**Theorem 7.2.** On both families the following earlier sufficient hypotheses fail on the given graph.

| Comparison | Obstruction |
|---|---|
| [Pillar 19, Theorem 19](../astra_datg19_polyhedral_tropical_ehrhart_lorentzian_allq/report.md) | No nonempty system of roots with the required full exponents |
| [Pillar 27, §§3–4](../astra_datg27_directed_commutative_algebra_symbolic_powers_allq/report.md) | Both ordinary Waldschmidt bounds, global and rooted generation through grade two, small rows and the separately capped power test all fail |
| [Pillar 75, Theorems 7.1 and 7.2](../astra_datg75_directed_tropical_mirror_symmetry_lg_models_allq/report.md) | Neither the unit-coefficient Hessian test nor the period test works, even with arbitrary admissible supports and substitution trees |

**The polyhedral tests.** For the marked covering polyhedron \(Mx\ge\mathbf1,\ x\ge0\), every feasible vector has total at least one by pairing with (7.2), and equality forces exactly that same vector by uniqueness of the optimal input. Thus both small-minimum conditions of [Pillar 19, Proposition 15](../astra_datg19_polyhedral_tropical_ehrhart_lorentzian_allq/report.md) fail. The sole minimizer has support \(|X|>q\) and denominator \(b_*>q+1\). The two ordinary incidence criteria there fail by the fractional covers below. Both unit probability sections, primal and dual, are singletons by the saddle proof, hence have zero ambient volume. Their exact nonemptiness does certify equality, so strict separation concerns the restricted tests.

**The rooted Lorentzian volume test.** The region in that test is the sum of the closed-neighborhood simplices with positive scale parameters \(t_i\), measured in their sum hyperplane. Its volume is polynomial on positive parameters. Indeed the face maximizing a given functional is the sum of the individual maximizing faces. Its direction space is the sum of their direction spaces. The face incidences stay fixed, since inclusion of exposed sums is equivalent to inclusion of the selected faces in every factor (equality in a sum of upper bounds requires equality termwise). Thus a fixed recursive coning by vertices as in (4.3) uses vertices linear in the parameters, and the signs of the nondegenerate simplex determinants are constant on this connected domain.

Simultaneously scale all \(t_i\) for selected tails by \(T\). After translation the selected summands live in the span of their star vectors \(e_j-e_i\) for \(i\to j\). If this span has dimension \(r\), the sum has extent \(O(T)\) in those \(r\) directions and bounded extent in the complementary directions, so volume is \(O(T^r)\). This holds at all positive initial parameters. Therefore no monomial can have selected degree above \(r\), since each higher coefficient in \(T\) vanishes identically on an open set. Full exponents \(d_i^+\) on all selected tails require independence of all these vectors. An undirected cycle gives a signed dependence. In particular the first edge of a path of selected tails cannot have endpoints sharing a successor, because then the two stars contain a triangle. Each root needs paths to \(q\) distinct selected tails including itself inside the root set. Thus each root must have a first edge of the allowed kind to another root, which by finiteness would give a directed cycle of such edges.

Every internal core edge shares a successor in the following slot, and every cross edge shares an internal successor of its head. Every edge entering a personal vertex shares a successor in the immediately following slot of the entering tail. For a special vertex use slot \(d+1\) in IN and slot zero in OUT, where at least one target remains. Consequently no such cycle exists.

**Waldschmidt bounds.** For an incidence matrix \(B\) of open or closed rows the symbolic grade \(k\) of its cover ideal consists of monomials of exponent vector \(c\ge0\) with \(Bc\ge k\mathbf1\), by intersecting the powers of the row primes. Removing redundant rows preserves all these inequalities. If a probability vector has minimum row sum \(t>0\), rounding up its coordinates after scaling by \(k/t\) gives total degree at most \(k/t+n\). Hence the limiting minimum degree per grade is at most \(1/t\). The limit exists since the minimum degrees are subadditive by multiplication, and division into fixed-length blocks plus a bounded remainder gives the infimum of the slopes.

At (7.2) the open row sums on \(X\) are \((1-p_x)/q>1/(q+1)\), using \(p_x<1/(q+1)\). Closed row sums there are \((1+(q-1)p_x)/q>1/q\). The added rows have both sums above \(1/q\) by (7.3). Thus the two constants are strictly below the respective thresholds \(q+1,q\).

**An explicit symbolic obstruction.** Fix \(r\in H_{-1}\). Consider either the whole open row system or its restrictions to tails within forward distance \(q-1\) of \(r\), or to tails missing \(r\) as an outgoing target. These are the global and two rooted systems of Pillar 27. Each contains every row of \(H_0\) by the outer arcs and freeness. In all three systems take grade \(a\) and give exponents
\[
 c_x=1\ (x\in H_0),\quad c_x=0\ (x\in[1,d]\text{ or }x\notin X),\quad
 c_x=a\quad\text{on the remaining core vertices}.
 \tag{7.4}
\]
The rows at slot zero bind on their internal windows of length \(a\). Every other core row sees a complete slot outside \([1,d]\), giving at least \(a\) units even if that slot is zero-labeled. Every added row sees at least \(d+1\) slots with at most two omissions, and \(s_0-2\ge a\). Thus (7.4) is a cover. A factorization with a positive subgrade \(t<a\) and complementary grade \(a-t\), allowing an ordinary monomial factor, forces every internal window sum of the first factor to be exactly \(t\). Subtracting consecutive sums gives a vector periodic under shift by \(a\) on \(qa+1\) sites. It must be constant, forcing \(a\mid t\). This rules out generation through grade two. All open rows also have more than two elements, so every inclusion-minimal one does.

For the separate power test, membership in the indicated power of the ideal generated by \(z_i\prod_{j\in O(i)} x_j\) requires generator multiplicities \(y_i\ge0\) with
\[
 |y|=qB+T,\qquad A^\top y\le B\mathbf1,\qquad y\le T\mathbf1,
 \qquad B,T\in\mathbb Z_{>0}.
 \tag{7.5}
\]
Indeed these are the exponent bounds of the target monomial \((\prod x_j)^B(\prod z_i)^T\). They make \(y/|y|\) a feasible dual. Its core loads all bind, so every \(y_i\) there equals \(T\), contradicting (7.2).

Even on the enlargement by \(q\) independent copies per vertex the closed cover algebra cannot be generated through degree two. For any grade \(k\) add the \(q\) closed inequalities over each slot of copies. The vector of block totals \(b\) then satisfies \(Mb\ge qk\mathbf1\). Pairing with (7.2) forces \(|b|\ge qk\), and equality forces \(b/(qk)=p\). This is impossible for \(k=1,2\) by the denominator. Yet for \(k=b_*\) give every copy of \(i\) exponent \(k p_i\), achieving \(qk\). This obstruction concerns generation. The unrestricted marked Waldschmidt identity cannot be strictly separated from the game itself.

**The two tests of Pillar 75.** For the Hessian test, on a strong chosen support \(Y\) the normalized edge weights \(F_{ij}\) sum to one, have equal incoming and outgoing marginals \(p'_j\), and are proportional to ratios \(x_j/x_i\) for positive \(x\). In fact these are exactly the balance equations obtained by differentiating the unit Laurent potential in logarithmic coordinates. Extend by zeros. Its normalized logarithmic Hessian is
\(K=\sum F_{ij}(e_j-e_i)(e_j-e_i)^\top\)
by two differentiations. For \(S=I(j)\cap Y\), where \(I(j)\) denotes the predecessors of \(j\), and \(\gamma=\max F_{ij}\), balance gives
\[
 K_{jj}/2=p'_j,\qquad
 p'(S)=\tfrac12\mathbf1_S^\top K\mathbf1_S+\sum_{i,k\in S}F_{ik}
 \le\tfrac12\mathbf1_S^\top K\mathbf1_S+\binom{|S|}2\gamma .
 \tag{7.6}
\]
The cut form counts the flow in both directions, and there is at most one edge per unordered pair. The test bounds the resulting upper estimate for \(p'_j+qp'(S)\) by one. Thus \(p'=p\) and \(Y=X\). Every core comparison must bind. All internal arcs of \(H_0\) occur within the predecessor set of a vertex of \(H_1\), so equality in (7.6) makes them all maximal. Their consecutive cycle forces the maximum unnormalized ratio to be one by telescoping. Every other core edge lies on a cycle, so each ratio is one. Balance now requires the core to be Eulerian, impossible since a vertex of \(H_1\) has core indegree \(C-q\) and outdegree \(C\).

For the period test, every internal node of a substitution tree samples a uniform directed \(g\)-cycle of the node graph, visiting each child \(i\) with positive probability \(b_i\). The conditional child masses are \(b_i/g\). If \(T\) counts visits to the predecessors of a particular child \(j\), the node test imposes \(b_j+(q/2)\mathbb E 2^T\le g\). Since \(2^t\ge2t\) for integers \(t\ge0\) by induction from \(1,2\), this gives node load at most one. At a leaf, the load in a parent equals the external predecessor contribution plus its child's mass times the conditional load in that child. Induction therefore bounds all loads on the selected support. For an exterior head, at the root independently pick a leaf in each visited child according to its conditional law. If \(T\) counts the chosen predecessors of this head, the exterior test is \((\mathbb E 2^T)^q<2^g\), by multiplying the conditional expectations. This implies \(q\mathbb ET<g\) by convexity of the exponential, and \(\mathbb ET\) is \(g\) times the predecessor mass. Hence this too supplies a feasible dual, necessarily (7.2), with support \(X\). A one-leaf candidate is already excluded by its outgoing load \(q\).

At \(z_*\) the predecessor mass is at least \((d-1/s_1)/m\). For every such presentation,
\[
 \frac12\mathbb E2^T\ge\mathbb ET\ge
 \frac{g(d-1/s_1)}m
 =1+\frac1q-\frac{g}{qm}(1+q/s_1)
 >1+\frac5{6q}>2^{1/q}.
 \tag{7.7}
\]
Indeed \((g/m)(1+q/s_1)<(3/(2d))(4/3)\le1/6\). Convexity on \([0,1/2]\) gives \(2^{1/q}\le1+2(\sqrt2-1)/q\), with \(2(\sqrt2-1)<5/6\) by squaring. This contradicts the required strict comparison since \(g/q=1+1/q\). \(\square\)

**What the Newton volumes alone miss.** For OUT at all these parameters, and for IN whenever \(d\ge q+3\), even the opposite graph has a different value. Give the extras uniform mass and the core zero. For the opposite game this is a dual with load \(1/|V\setminus X|\) on the extras and maximum core load bounded respectively by
\[
 \frac{2q(q+2)}{(m+1)(q+2)}<1
 \quad\text{and}\quad
 \frac{q(q+3)}{m+q+2}<1 .
 \tag{7.8}
\]
These are the counts of possible personal and special exits of a core vertex, multiplied by \(q\) and normalized. Thus \(v_q(D^{\rm op})<1=v_q(D)\). Reversal preserves strength, primeness, freeness, degree irregularity and nonnormality by interchanging the two directions. The Laurent Newton body of [Pillar 75, §3](../astra_datg75_directed_tropical_mirror_symmetry_lg_models_allq/report.md) is the hull of \(e_j-e_i\) over arcs, and its logarithmic derivative lists keep the incident arcs at each marked vertex. All these lists are simultaneously negated by reversal. Negation is a lattice bijection preserving volume of every Minkowski combination and every dilation count, hence all mixed volumes as well. This proves a strict loss of equality information already among prime graphs. The full labeled exponent lists with their signs would reveal every arc. The test exclusions above concern the stated sufficient hypotheses, without first restricting an older test to a favorable core and then separately extending its dual.

## 8. Simultaneous blindness and the information needed for recovery

All comparisons of score flags here use the same vertex order in the respective score coordinates. The equations of the linear forms in the original coordinates are forgotten. Keeping those equations would already give the graph.

### 8.1. A pair with the same walk sections in every length

Fix \(\ell\ge q+2\). In the cyclic substitution over \(C_\ell\), place four vertices at each of positions \(0,2\) and one everywhere else. The four labels in each large block are a center, two leaves and an isolate, where isolation refers to internal edges. In \(D^+\) both stars point from the leaves to the center. In \(D^-\) reverse just the star at position zero. Then
\[
 n=\ell+6,\qquad
 v_q(D^+)>v_q(D^-).
 \tag{8.1}
\]
The graphs are strong by the complete cyclic joins. A cycle cannot stay inside an acyclic block and must otherwise make at least one full turn, proving freeness. The neighboring blocks of each star are singletons, also when the same singletons neighbor both stars. The numbers of vertices of outdegree three in \(D^+,D^-,(D^+)^{\rm op}\) are respectively \(0,1,2\). Indeed the external outdegree at a star is one, and a singleton has outdegree one or four. This proves both required inequivalences.

Here is an exact value formula used throughout this section. Give each cyclic block \(j\) its internal game value \(a_j\) with \(0<a_j\le1\). For total column masses \(w_j\) the best achievable minimum in that block is \(a_jw_j+qw_{j+1}\), by scaling an optimal internal law. These choices are independent. The analogous dual expression is \(a_jp_j+qp_{j-1}\). Put \(b_j=-a_j/q\), with cyclic indices. Then
\[
 x_{j+1}=\frac{1-a_jx_j}{q},\qquad
 x_j=\frac{\displaystyle\sum_{h=0}^{\ell-1}\prod_{s=1}^{h} b_{j-s}}
               {\displaystyle q\left(1-\prod_s b_s\right)},\qquad
 v_q=\frac1{\sum_j x_j}.
 \tag{8.2}
\]
In the denominator the product runs once around the cycle. Each affine step carries \([0,1/q]\) into \((0,1/q]\). The composite has a unique fixed point there, since its slope has magnitude less than one and its graph crosses the diagonal. Unwinding one turn gives the displayed solution. The reverse steps \(y_{j-1}=(1-a_jy_j)/q\) give a positive transpose solution. Pairing the two systems gives \(\sum y_j=\sum x_j\), so normalization gives matching bounds. Decreasing any one \(a_j\) strictly decreases the value. Indeed pair the old normalized dual and the new normalized primal. Both have positive mass at the changed position, and the pairing drops by the coefficient change times the product of those masses.

In any block with at least one sink where all nonsinks have a direct exit to a sink, the uniform law on the sinks works on both sides and gives the reciprocal of their count. Every sink scores exactly this much, every nonsink at least this much, and the dual loads are supported on the sinks. Thus (8.2) gives the following exact inputs, proving (8.1).

| Graph | \(a_0\) | \(a_2\) | Every singleton |
|---|---:|---:|---:|
| \(D^+\) | \(1/2\) | \(1/2\) | \(1\) |
| \(D^-\) | \(1/3\) | \(1/2\) | \(1\) |

**Theorem 8.1.** The pair has the same score-flag semigroups and bodies, the same base-scheme Hilbert–Samuel data by stratum, the same numerical Segre classes and the same algebraic degrees in every iterate. Its visit-monomial walk systems agree as labelled systems in every length, including closed walks. Even the arc Newton polytopes of [Pillar 75, §3](../astra_datg75_directed_tropical_mirror_symmetry_lg_models_allq/report.md) are integrally linearly equivalent.

**Proof.** The score-coordinate and base-scheme computations above depend only on \(n\). The isomorphism of schemes uses matching score coordinates. It need not fix the original input coordinate points, whose exceptional orders in (2.3) are additional marks. For walks in a substitution, reverse each maximal consecutive run inside a reversed block. The complete joins allow both new boundary vertices, and every visit count is preserved. This is an involution between the two sets of walks. For closed words use cyclic runs. One can transport a distinguished position with its letter under reversal and then start the new word at the transported position. A word entirely in the block is simply reversed with that position fixed. Thus even a marked base vertex of a closed walk is preserved. This proves equality of the monomial spans, their generated rings, valuation semigroups and bodies with the same monomial flags. It also proves equality of the internal total walk numbers by length. Open endpoint marks are excluded.

For the degrees, write \(U_j\) for a block. In the support rule of §3, \(B_2(r)\) consists of the vertices whose closed out-neighborhood lies in the closed in-neighborhood of \(r\). For \(r\in U_j\), the two consecutive blocks occupied by the row force its starting block to be \(U_{j-1}\). Its entire next block must point to \(r\) or coincide with it. Consequently \(B_2(r)=U_{j-1}\) for singleton blocks and \(B_2(r)=\varnothing\) for the stars with isolates. The support operation on a full block \(U_j\) gives \(V\setminus(U_{j-1}\cup U_j)\), then \(U_{j-1}\). Thus all older contributions from singletons are constant on each block and agree on both sides. The block moments \(\mathbf1^t(I+A_j)^k\mathbf1\) agree in every order by transposition of the internal adjacency \(A_j\). The cyclic degree law of §3 now gives the entire sequence, including the contributions travelling through singleton positions.

Finally write \(U=U_0\) and denote its preceding and following singleton vertices by \(p,r\). On the zero-sum lattice set \(s=\sum_{u\in U} z_u\) and define
\[
 (Tz)_u=-z_u\ (u\in U),\qquad
 (Tz)_p=z_p+s,\qquad (Tz)_r=z_r+s,
 \tag{8.3}
\]
leaving all remaining coordinates fixed. The total is preserved and the second application uses \(-s\), so this is a lattice involution. It negates every internal arc vector in \(U\), exchanges \(e_u-e_p\) with \(e_r-e_u\), and fixes every other arc vector. Taking convex hulls proves the claimed equivalence, also with the origin adjoined. This proves equality of all lattice counts and normalized volumes by a bijection in each dilation. \(\square\)

### 8.2. The first informative time and the required output coordinates

A minimum depends on the observations one permits. Use coordinate orders on the labelled prime divisors \(L_i=0\), normalizing a projective list by removing its common divisor. Let
\[
 T_{ji}=\mathbf1_{j=i\text{ or }j\to i}.
 \tag{8.4}
\]
In this subsection \(T\) denotes the order matrix, independently of (8.3). In a strong free graph of order at least two, every vertex has an outgoing edge and there are no digons. Hence no \(L_i\) is a coordinate and no closed in-column is full. Time zero orders are zero and time one orders are \(1-\delta_{ji}\). At time two they are precisely (8.4) by §3. In particular \(M=I+q(T-I)\) and the value is recovered by the score game. For the one-vertex graph the value is one. Time two is the least sufficient time, even in the presence of every common invariant in Theorem 8.1, by that theorem. A single changed order distinguishes its two promised possibilities.

**Theorem 8.2.** For fixed labelled rows as the units of observation, all \(n\) rows of (8.4) are necessary in general. The same holds for fixed labelled columns. These bounds are attained at every \(n=3\ell\), \(\ell\ge q+1\). Side information here consists of the time-zero and time-one orders, score-flag bodies, numerical base data and the full degree sequence. No walk marks or degree marginals are assumed in these two bounds.

**Proof.** Put colors \(0,1,2\) in every layer of a directed \(\ell\)-cycle. In \(D_0\) color \(a\) points to colors \(a,a+1\) modulo three in the next layer. In \(D_1\) change just the row of color one in layer zero from targets \(1,2\) to \(0,2\). Every edge advances a layer. At least two consecutive ordinary transitions are available from layer one before the next changed transition, and two ordinary transitions reach all colors from every color. Each transition maps the full set of colors onto the full set. From any starting point first reach layer one, then use these transitions and continue to any desired layer. This proves strong connectivity, and projection proves freeness.

For both graphs \(B_2(r)\) is empty. A closed row contained in a closed in-column would have to start in the preceding layer and have only one successor. In the opposites there is at most one such row in the entire graph, since just one indegree falls to one in \(D_1\). Thus \(|B_2(r)|\le1\) throughout. Total walk counts are \(n2^k\), by constant outdegree in the original graphs and reversal in the opposites. The walk formula in §3 gives identical degree sequences for all four graphs.

Put \(t=(1+2q)/(3\ell)\). Then
\[
 v_q(D_1)>t=v_q(D_0)=v_q(D_0^{\rm op})>v_q(D_1^{\rm op}).
 \tag{8.5}
\]
Both uniform laws work in \(D_0\). The uniform primal still gives \(t\) in \(D_1\). Equality would require a probability vector \(p\) with \(M^tp=t\mathbf1\), since all dual inequalities must be tight when paired with the positive uniform primal. Summing in layer \(j\) gives \(P_j+2qP_{j-1}=3t\) for its masses. Subtract \(1/\ell\) from every mass. Iteration multiplies each deviation by \((-2q)^\ell\), forcing zero. The color-zero vertex of layer one receives every vertex of layer zero and would need mass \(t-q/\ell=(1-q)/(3\ell)<0\). For the opposite the uniform dual gives \(t\), and equality would require the same impossible vector as primal. This proves (8.5). Relabel the changed row, or the changed column after transposition, to be an omitted one. All the available observations coincide. Reading all rows or all columns suffices by (8.4). \(\square\)

### 8.3. Exact cost in individual orders when the column totals are known

**Theorem 8.3.** Supply the side information of Theorem 8.2 and also every labelled indegree, equivalently each column total of (8.4) less one. For every \(n\ge q+4\), a fixed set of off-diagonal orders suffices universally on strong free graphs if and only if it omits at most one entry per column. The minimum number of individual orders is
\[
 n(n-2).
 \tag{8.6}
\]

**Proof.** One missing bit per column is obtained by subtraction. Conversely suppose \(j\to i\) and \(k\to i\) are both unobserved. Choose a fourth label \(a\) and use a cyclic substitution with \(\ell=n-3\) positions, one block of these four labels and all others singleton. Compare the two internal arrow sets
\[
 \{j\to i,\ k\to a\},\qquad
 \{k\to i,\ k\to a\}.
 \tag{8.7}
\]
The complete cyclic joins give strength and freeness as before. Only the two omitted bits change, and all column totals agree. The two blocks each have four vertices, two arrows and no two-step internal walk. Neither has a universal sink. Thus their moments in every order agree, namely \(\mathbf1^t(I+A_0)^h\mathbf1=4+2h\) for the changed block. The same singleton support calculation as in Theorem 8.1 applies for every \(\ell\ge3\). Indeed the two consecutive blocks of a row still determine the starting block uniquely, and the two applications of the support operation to \(U_j\) give \(U_{j-1}\) even when the intermediate complement has only one block. Consequently the same block recurrence gives identical degree sequences. The internal values are \(1/2\) and \(1/3\) by their sink counts. Formula (8.2) gives distinct outer values. This proves necessity for every omitted pair and hence (8.6). \(\square\)

### 8.4. Sharp recovery without any supplied marginal

**Theorem 8.4.** Give just the side information of Theorem 8.2, including all the algebraic degrees. At each \(n\ge q+5\) the sharp fixed set of off-diagonal reads of the second-order table has size
\[
                            n(n-1)-1.                                \tag{8.8}
\]
In fact **every** pair of unobserved positions is fatal, and any single omission is harmless.

**Proof.** Each \(B_1(r)\) has size \(n-1-d_r^-\ge1\). Equation (3.3) gives
\[
 d_2=(n-1)^2-\sum_r(n-2-d_r^-)=1+|E|.
                                                                    \tag{8.9}
\]
This recovers one omitted bit by subtraction. For the lower bound place a five-vertex block at position zero of \(C_{n-4}\), with all other positions singleton. In the following table \(ij\) means \(i\to j\) among labels \(0,1,2,3,4\). Take the fixed arcs and **one** of the two omitted positions. The last column gives the common total numbers of internal one- and two-step walks. The two cost columns are reciprocal internal game values.

| Relative positions | Fixed arcs | First | Second | First cost | Second cost | Walks |
|---|---|---|---|---:|---:|---|
| Same head | \(23\) | \(01\) | \(21\) | \(3\) | \(4\) | \(2,0\) |
| Same tail | \(13,23,42\) | \(01\) | \(02\) | \(1+2/q\) | \(1+1/q\) | \(4,2\) |
| Disjoint | \(21\) | \(01\) | \(23\) | \(3\) | \(4\) | \(2,0\) |
| Consecutive | \(13,41\) | \(01\) | \(12\) | \(2+1/q\) | \(3+1/q\) | \(3,2\) |
| Opposite | \(13,41\) | \(01\) | \(10\) | \(2+1/q\) | \(3+1/q\) | \(3,2\) |

Up to relabeling and interchanging the two positions these exhaust intersections of two distinct directed nonloop pairs. All children are acyclic with no walk of length three and have no universal source or sink. The edge counts follow by addition. In the second line the two walks of length two start at 0 and 4. In the last two lines there are two choices before vertex 1 in the first graph, two after it in the second. The other lines have no consecutive arcs. Thus all internal moments of \(I+A_0\) agree by binomial expansion. Theorem 3.3 gives equality of every algebraic degree. The complete joins give strong free graphs.

For the costs, by scaling (1.1) the reciprocal value is the least sum of nonnegative coordinates with every score at least one. Each sink requires one unit. Give it exactly one, covering every row with an exit to that sink. In the first and third lines this suffices. In each other line the remaining rows are sources, each with just one successor in the middle layer. Each distinct such successor costs exactly another \(1/q\). Indeed assigning this amount there suffices, and one row per distinct successor gives disjoint inequalities \(x_i+qx_j\ge1\) on coordinates disjoint from the sinks, each requiring sum at least \(1/q\). This gives the two entries in every line. Strict monotonicity in (8.2) distinguishes the two outer values. The two graphs differ in exactly the two missing bits. This proves (8.8). \(\square\)

The minima in §§8.2–8.4 concern fixed observation sets. They do not give an adaptive query lower bound or a precision bound for arbitrary scalar encodings. The extra side information in §8.3 saves \(n-1\) reads at all orders covered by both bit theorems.

## 9. Exact verification and scope

From the repository root the standalone command is

```bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg89_directed_birational_newton_okounkov_cremona_allq/verify_astra_datg89.py
```

The measured run used GNU time around this interpreter invocation. It returned **exit 0**, **3.27 s wall time** and **120,240 KiB peak RSS**. Standard error was empty with warnings promoted to errors. The output directory contained zero `__pycache__` directories before and after the run. All arithmetic in the script uses integers, integer residues and rational fractions. Timing and RSS are external measurements.

| Check | Range and independent comparison |
|---|---|
| Scheme and classes | Orders 2–33 for the Segre series, inverse triangular transform and Chern product. Orders 2–9 for support masks, truncated local lengths and binary slice ranks. |
| Directed systems | \(2\le q\le7,\ 1\le d\le4\). Enumerate cycles as words and compare with matrix powers, the step counts and cycle incidence. Check height-two cycle towers. |
| Dynamics | \(2\le q\le8\), interval widths 1–4, towers through height three up to order 90. Compare the recurrence with closed and walk formulas through time 10, and with block transfer through time 12. Also test the full-column exception, the digon control and nonregular layered examples. |
| Independent line calculations | Through time three for cycles, width-two intervals and heterogeneous cyclic substitutions at \(2\le q\le5\), time two on tested towers up to order 25, and time five on an acyclic input. |
| Sections | Orders 2–8 for the graph Hilbert differences. Compare nested substitutions and direct open and closed word lists with run gluing through \(q+3\) edges for \(2\le q\le7\). Check square sections, index and holes by explicit powers. |
| Local and area inequalities | Axis intercepts 2–7 with all single interior rectangle points, colengths at powers 3–7, and exact polygon hulls of segment sums. Test jets, positive equality, and both noncollinear families at \(2\le q\le9\). |
| Prime separations | Both families with \((d,a)=(12,3)\) for \(2\le q\le5\), plus \((q,d,a)=(2,13,4),(3,14,4)\). Twelve graphs, orders 252–1,710. |
| Simultaneous blindness | \(2\le q\le8\), double stars at \(\ell=q+2\), both kinds of visit supports through \(\ell+2\) edges, degrees through \(2\ell+3\), lifted rational saddles and the integral arc involution. |
| Recovery | The color switch and its transpose, the column-preserving switch at \(\ell=q+1,q+3\), and all five two-entry patterns at \(\ell=q+1\) for \(2\le q\le8\). Relabeling the five positions covers every pair of distinct off-diagonal cells on five labels. |

### 9.1. Why the checks work

**Degrees.** The independent calculation selects an affine source line over the prime field of order 65537 (trial divisors through 256 are checked). Given its nonzero coordinate score polynomials \(g_i\), compute \(h=\operatorname{lcm}_i g_i\) by univariate Euclidean division. The list \(h/g_i\) represents inversion and has no common factor since each prime's maximum exponent occurs in some \(g_i\). Its maximum degree is the degree after homogenization, with no common factor at infinity by definition of the maximum. This provides a lower bound for the characteristic-zero degree. To see it, take the unreduced iterated integer tuple and factor out its common homogeneous part over the integers. Clearing denominators preserves such a factorization because products of primitive polynomials are primitive, since reduction modulo any prime is a product of nonzero polynomials in a domain. The raw tuple remains nonzero after restriction and reduction, inductively because each step has nonzero scores. Thus the common part survives and the remaining restriction can only lose degree. A matched line calculation independently checks the absence of an overlooked cancellation at those times. Higher-codimension growth in (3.13) uses the proof by generic intersections. No numerical approximation of an infinite infimum is used.

**Sections.** Finite differences of the bivariate Hilbert count compare (4.5) with the determinant normalization. For a cycle with two independent two-vertex slots and remaining slots singleton, a shortest closed word chooses one vertex in each of the two slots. The resulting four exponents form a lattice unit square in the two choice coordinates, giving \((b+1)^2\) grade-\(b\) sums. Doubling the square's coordinates keeps that count in the doubled lattice while multiplying coordinate area by four. For the list \(0,2,3\), sums of \(b\) terms are zero and the intervals \([2j,3j]\) for \(1\le j\le b\), since \(j\) nonzero terms can have any number of threes. These intervals cover all integers from 2 to \(3b\), exhibiting the missing 1 in every positive grade. Plane ideal lengths count the available ordinates below the least generator ordinate at each abscissa. The independent zonotope calculation forms the convex hull of every subset sum. The planar hull algorithm sorts points and removes a middle vertex of a non-left turn on the lower chain, retaining the extreme endpoints of a straight edge. The removed vertex is on or above the replacement segment. Inductively the retained increasing slopes form a convex lower chain below every processed point and through input points, so it is the lower boundary. Reverse traversal gives the upper chain. Summed oriented triangle determinants give twice the area by triangulation and cancellation along interior edges.

**Prime families.** For a direct module check fix an anchor \(r\). On the remaining vertices draw \(b\to c\) when \(c\) distinguishes \(r,b\) by either incidence. A set containing the anchor is a module precisely when its remaining part is closed under these arrows. Strong connectivity excludes every proper nonempty such part, and conversely any vertex unable to reach all others gives a proper closed reachable set. To test modules missing the anchor start with all other vertices in one cell. Split each cell by its two adjacency signatures on the outside. A module contained in a cell is never split, while a terminal nonsingleton cell is itself a module. This proves the verifier's test. It also checks shortest returns by bitset walk propagation, both saddle inequalities by cleared integer masses, the two projections, the conflicting contact pairs, the common-successor exclusions, the symbolic cover and its period, and the Hessian, moment and opposite-volume obstructions in §7.

**Limits.** The computations check finite instances, including deliberately different calculations of the same invariants. Statements over all cutoffs, supports, grades, walk lengths, decompositions and iterate times follow from the proofs. The score-coordinate bodies forget the equations of their flags. The series of §5 deliberately retains additional information. No assertion here equates the general marked series with its unmarked counterpart, or proves unrestricted CH by a numerical invariant.

