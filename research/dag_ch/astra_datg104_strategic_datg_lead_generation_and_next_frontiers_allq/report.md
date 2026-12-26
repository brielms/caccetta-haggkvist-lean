# 104 · What the directed game remembers

## Positive cones, uncertain labels and the allocation of column capacity

**Scope.** Finite nonempty digraphs, all integers \(q\ge2\). The continuum comparison uses the atomless convention of #98. Two new finite certificates, a short-path semidefinite construction, and six research questions are distinguished below from results imported from the archive. All new results here are paper proofs. The script in this directory is an independent exact finite replay. No new Lean theorem is asserted. Unrestricted CH remains open.

### Abstract

An unmarked measurement can lose the answer in two different places. It can lose the total mass of the signed unit solution, or it can lose the correction needed to put both strategies in their positive cones. We give an exact decomposition and evaluate it on four types of collisions. The distinction matters even for integral similarities fixing both constant vectors.

The first certificate guards one probability against a transposition of its labels. Its infinitesimal cost at a fully supported saddle is the opponent's average of explicit column oscillations. The second divides each column's remaining capacity among its incoming arcs. A decreasing contraction solves the resulting packing **exactly**, with a dimension-independent bound on the loss of every other feasible point. Optimizing the shares recovers the unrestricted game and has no spurious local maxima. The parameter-free equal-share test and the one-transposition test separate strictly in both directions on strong prime graphs at every cutoff. The constructions also exclude four families of earlier tests. Neither certificate is universal.

For the next closure attempt we favor a separate construction. A short forward walk accounts for the half-radius mask, while unit vectors indexed by ordered pairs of junctions pay for the remaining adjacency term. This gives explicit Gate 2 matrices even with incomplete junctions. Extending the construction across the first failure of common-neighbor visibility is a finite, independently testable problem.

### Notation and reading guide

Write \(g=q+1\), \(O_i=\{j:i\to j\}\), \(I_j=\{i:i\to j\}\), \(h_j=|I_j|\), \(M=I+qA\), with tails on rows. A graph is free if it has no positive closed walk of length at most \(q\). A law is a probability vector. The maximizer plays \(w\), the minimizer \(p\). A certificate is a law with \(M^\top p\le\mathbf1\). It proves \(\min_i(Mw)_i\le1\) for **every** law \(w\). Uniform input then gives \(n\ge1+q\delta^+\). A positive tight pair consists of positive laws with \(Mw=M^\top p=\mathbf1\). A module is a set having identical incidences to and from every exterior vertex. Prime excludes proper nonsingleton modules.

We use \(I_d=I(qd+1,d)\) with steps \(1,\ldots,d\) on a cyclic group, and \(T_m=C_g^{\circ m}\), \(T_0\) a singleton. In \(B[H_i]\) each base arc is a complete join between the indicated children. Projecting a mixed closed walk and deleting internal steps proves freeness under this operation. The intervals are free by total advance. Both models are doubly regular of degree \((n-1)/q\), by induction for the towers, hence have value one with uniform laws. The interval \(I_d\) is prime. In a proper module choose a member \(i\) whose immediate predecessor is outside. That predecessor forces the entire module into \([i,i+d-1]\) in cyclic order. For a later member \(i+t\) the outside vertex \(i+d+1\) receives from \(i+t\) and misses \(i\), a contradiction.

The source numbering refers to the local [ledger](../LEADS_LEDGER.md) and the corresponding `astra_datg<number>_*/report.md`. The comparison date is the ledger snapshot through V207. “New” describes the mechanism relative to the inspected project. It is no claim of worldwide priority. Each wall is used only with its original quantifiers.

# Part I · What has and has not survived

## 1. An exact two-term law for blindness

For any binary adjacency set \(H=M^{-1}, x=H\mathbf1, y=H^\top\mathbf1\). The determinant and the unit cofactor sums are all \(1\bmod q\), so the inverse exists and **no entry of either unit solution vanishes**, even for composite \(q\). The signs can be mixed. Define
\[
 B=\mathbf1^\top x,\qquad
 C=\min_{s\ge0,\ x+Hs\ge0} y^\top s .
\]

**Theorem I.1 (signed mass and feasibility correction).** For every such graph,
\[
 \boxed{\quad v^{-1}=B+C,\qquad
 C=\max_{t\ge0,\ y-H^\top t\ge0} -x^\top t.\quad}                 \tag{1}
\]
If both unit solutions are positive, \(C=0\). If \(x>0\) and \(y\) has a negative entry, \(C<0\). If \(y>0\) and \(x\) has a negative entry, \(C>0\). For mixed signs on both sides the signed variational formula applies without a sign convention.

For \(M'=UMU^{-1}\), \(U\mathbf1=\mathbf1,\ \mathbf1^\top U=\mathbf1^\top\), the first term is invariant and the entire new reciprocal value is
\[
 \min\{\mathbf1^\top u:u\in K,\ Mu-\mathbf1\in K\},
 \qquad K=U^{-1}\mathbb R_+^n.                                   \tag{2}
\]
Among these transformations exactly the permutation matrices preserve the orthant in both directions. Transposition also fixes \(B\), and exchanges \(x,y\).

**Proof.** The diagonal gives \(v\ge1/n\). Scaling laws to unit score and unit load, respectively, gives
\[
 1/v=\min_{a\ge0,\,Ma\ge\mathbf1}\mathbf1^\top a
    =\max_{b\ge0,\,M^\top b\le\mathbf1}\mathbf1^\top b.
\]
Both extrema are attained by compactness of the original games. For the finite minimax identity, separate the convex hull of the columns from the open orthant strictly above the primal value. Its separating normal facing that orthant is nonnegative by unboundedness and can be normalized to a law, giving the dual bound. Pairing gives the converse. Put \(s=Ma-\mathbf1,\ t=\mathbf1-M^\top b\), and substitute. If both solutions are positive both zero slacks are feasible. If only the right solution is positive, a small positive slack at a negative left coordinate improves the minimum. The other assertion follows by a small dual slack. Substituting \(a=Uu\) proves (2). A linear automorphism of the orthant permutes its extreme rays, and fixing the unit removes their scale factors. This proves the theorem. \(\square\)

**Exact use as a taxonomy.** On a fiber of any proposed observation, the value is recoverable precisely when every difference \(\Delta B\) is canceled by \(-\Delta C\). When \(B\) is already determined, the missing datum is exactly \(C\). On fully positive fibers it is enough and necessary to determine \(B\). In particular a reversal or a two-sided unit-preserving shear cannot separate two fully supported saddles. A characteristic polynomial alone supplies neither positivity nor the marked resolvent contraction. No assertion here says every shear changes the answer, or that blindness to the exact value rules out a universal upper bound.

### 1.1. Four calibrated collisions

Put \(f_i=(1-(-1/q)^i)/g\). Then \(f_0=0,\ f_i+qf_{i+1}=1\) and \(\sum_{i=1}^g f_i=1+f_g/g=:S\). The following are archived constructions. The assignment of the loss to (1) is useful for designing a new test.

**R · reversal** ([#56, Thm 9](../astra_datg56_directed_coarse_hyperbolic_cat0_helly_allq/report.md)). Add \(q\to a,\ a\to b,\ a,b\to0,1\) to \(C_g\) on \(0,\ldots,q\). Give \(a,b\) phase zero. Every crossing advances one and stationary steps are acyclic. Uniform core laws give raw mass one. On the reverse, the unit-score and unit-load witnesses in order \(0,\ 1\le i<g,\ a,\ b\) are
\[
 (0,f_{g+1-i},f_1,0),\qquad (0,f_{i-1},f_{g-1},f_g).
\]
The recurrence checks every core inequality, and the two added rows and columns follow by substitution. Their total masses are \(S\). Labeled round trips, mixed balls, the wall pocset and the Isbell face poset up to shore exchange survive. The change from one to \(S\) is entirely in \(C\).

**U · integral shear** ([#85, Thm 10.1](../astra_datg85_directed_arithmetic_dynamics_heights_preperiodic_allq/report.md)). Keep the same cycle, read core labels modulo \(g\), add \(0\to u\), and use the following additional rows.
\[
\begin{array}{c|l@{\qquad}c|l}
u&1,2,c,d,a,b&x&2,3\\
y&1,2&c&1,3,x,y\\
d&1,2,3,x&e&1,2,3\\
a&1,2,x,e&b&1,3,y,e
\end{array}
\]
Change the last two rows to \(1,x,y,e\) and \(1,2,3,e\). The exterior is acyclic and excursions from zero to label \(j=1,2,3\) cost at least \(j\) steps. For \(t=e_a-e_b,\ z=e_c-e_d\), \(At=0,\ z^\top t=0,\ z^\top A=e_y^\top-e_2^\top\) on the original. Thus \(U=I+tz^\top\) realizes (2), with inverse \(I-tz^\top\). The four relevant outdegrees agree. Even the signed left unit vector stays fixed since \(Ht=t\) and \(y_{\rm unit}^\top t=0\). Uniform core laws work before. After, put right mass \(f_g\) at zero and \(f_i\) at \(i=1,\ldots,q\), left mass \(f_{g-i}\) at those \(i\) and \(f_g\) at \(a\), zero elsewhere. The core recursion and \(2f_2\ge1/q\) give the unit inequalities and mass \(S\). Integral conjugacy, the power column sums, and the specified torus dynamics lose the positive cone.

**P · placement of cells** ([#95, Thms 10–11](../astra_datg95_directed_derived_alg_geom_shifted_symplectic_allq/report.md)). For even \(t\ge2,\ L=12t>g\), use \(L\) cyclically joined cells of size \(g\). Place \(C_g\) at the four marks \(t\{0,1,4,6\}\) or \(t\{0,1,3,7\}\), respectively minus and plus. Other cells are independent. The binary marks \(b_i\) have identical cyclic two-point counts. On constants the adjacency is \(\operatorname{diag}(b)+gP\), \(P\) the shift, with characteristic polynomial \(\lambda^{L-4}(\lambda-1)^4-g^L\). Cell contrasts contribute the same factors. But the unit masses obey
\[
 qX_{i+1}+(1+qb_i)X_i/g=1 .
\]
The update preserves \([(q-1)/q^2,1/q]\) and contracts. The reversed update gives a positive left solution. Thus \(C=0\) on both graphs. Summing the iterated affine equations, with \(z=-1/(qg),\,u=z^t\), yields
\[
 B=\frac{\sum_{k=0}^{L-1}z^k\sum_i\prod_{j=0}^{k-1}(1+qb_{i+j})}
            {q(1-z^Lg^4)},\qquad
 B_+-B_-=\frac{q^2zu^3(1-u)(1-u^2)(1-gu^3)}
 {(1-z)^2(1-z^Lg^4)}<0.                                          \tag{3}
\]
For the difference, expand in subsets. A subset with specified first mark and clockwise span \(at\) contributes \((k-at)_+\) windows. The span difference polynomial at size three is \(u^3-u^4-u^5+u^7+u^8-u^9\), at size four \(-u^6+u^7+u^8-u^9\), and zero below. Both differences vanish in the ramp counts from \(k=L\) onward. Summing the geometric ramps gives (3). Both masses exceed one since \(L\le gB\). The placement loses \(B\) even in the interior. On the 12-site scale the statistic \(\sum_i\sum_{a=1,2}b_i b_{i+a} b_{i+3}\) is zero versus one. Exactly 48 of 495 four-sets share the two-point profile, in two dihedral classes of 24.

**E · one missing entry** ([#50, Thm 9](../astra_datg50_directed_braids_yang_baxter_quandles_skew_braces_allq/report.md)). Delete \(0\to2\) from \(I_2\), \(n=2q+1\). Both adjacency matrices are invertible modulo three, by alternation around the odd cycle, or from the forced zero in the cut row. The labeled displacement subgroups are both full. Any winning column law at level one on the cut graph would equalize the original by summing all rows, hence would be uniform by invertibility. It fails at zero. For the cut,
\[
 B'=1+\frac{q}{n^2(1-qH_{2,0})}.
\]
This follows by multiplying out the rank-one inverse update, whose denominator is nonzero by the determinant congruence. The observation has lost the assignment of a generator to a tail. Both terms can change.

| Exact calibration at \(q=2\) | Common or original \(B\) | New \(B\) | Original \(C\) | New \(C\) |
|---|---:|---:|---:|---:|
| R | \(15/17\) | \(15/17\) | \(2/17\) | \(33/136\) |
| U | \(-211/9\) | \(-211/9\) | \(220/9\) | \(1769/72\) |
| E | \(1\) | \(5/7\) | \(0\) | \(5/14\) |

For example the cut in the last row has primal and dual unit witnesses \((2,6,0,4,3)/14,\ (6,2,3,4,0)/14\). A negative signed mass in the second row is compatible with an ordinary positive game.

### 1.2. How far the taxonomy extends

The corpus includes actual recovery results. At a two-sided equitable partition with sizes \(m_j\) and row counts \(b_{ij}\), summing or averaging separately in each cell recovers the game with matrix \((\mathbf1_{i=j}+qb_{ij})/m_j\) (#35, #60, #71). Arbitrary labeled incidence, all tests against labeled singleton inputs, and sufficiently rich directed motifs are informative. The following table records the data **actually forgotten** in the relevant collisions. Rows refer to different witness families unless identified above.

| Archived result | Data held fixed | Information a successful argument can use |
|---|---|---|
| #60 §8 Thm D, #56 §9 | On a fixed strong shadow with the edge sets of all simple directed cycles, the remaining orientations are the \(2^b\) reversals of cycle-overlap edge classes. For one class, transpose preserves weighted principal spectra with common diagonal, singular data, symmetrized cuts, round trips, path Hodge spectra and two-set capacities under chain reversal. | A signed cut imbalance on a nonbalanced vertex selects direction in the one-class case. The full assignment of incoming prices still matters. |
| #34 Thm 8 | The specified proper ascent and acyclic-block functions, Tutte and flow data and the listed target homomorphism tests on its reversal family. | Mark the receiving vertex and retain simultaneous resource constraints. A blanket claim about all motifs would be false. |
| #54 §9, #85 §10 | Rooted Smith data and the identified finite-group twists on the former switch. Integral dynamics and compatible voltage towers on the latter. | Track the unit cone through the change of basis. Smith factors alone cannot test a coordinate sign. |
| #64 Thm 13, #95 §8 | Labeled truncated walk sum and necklace counts with the stated truncated \(K\)-groups and graded cyclic data in #64. Fixed-support complexes, paired linearizations and virtual counts at the specified points in #95. | A marked degree-one action or ordered positive solution. Abstract complexes forget embeddings. |
| #87 §9, #89 §8 | Unit cuts and the specified joint cycle, filling, flat and dipole histograms in #87. Visit monomials, stratum multiplicities, numerical Segre classes, degree sequences of iterates and unmarked score-flag bodies in #89. | Retain the ordered endpoints, or the marked row evaluations. A histogram is weaker than a labeled dipole array. |
| #92 §9 | The timed observation after the stated lumping at unit arc rates, its observed cumulants and global uncertainty data. | Retain branch identity and the individual receiving price. Full labeled jump data would expose the support. |
| #50 §9 | Unit shift, incidence permutation and structure groups and the specified rational homology ranks. | The displacement on each named ordered pair distinguishes E. |
| #14 Thm 11, #24 Thm 8 | Unital graph \(C^*\)-algebra, Leavitt ring and both Brown measures in #14. In #24 both positive unit vectors, the signed mass, inverse diagonals and determinant modulo any **prescribed** \(q^K\), with the specified rooted tests. | The cell-constant product is weaker than the ordered coefficients. Agreement at a prescribed precision on growing examples does not establish real equality. |
| #25 §6, #27 Thm 10, #40 §9.3 | All rooted path \(H\)-radii and the rooted cubic \(Z\)-radius with the adjacency spectrum. Separately, the labeled ideals \(I_{\rm out},I_{\rm cl},I_1\). In #40 the entire Eulerian polynomial up to renaming arcs, closed tensor rank profile and analytic biases. | A path statistic can lose its first tail. A monomial ideal can lose which generator and which row were paired. |
| #28, #41 Thm 8, #51 Thm 9 | Capacity curve and permanent polynomial under the indicated child reversals. Separately commute times and Green diagonals. In #51 all labeled diagonal walk and first-return series and open commutative inventory even permit an unbounded value ratio. | Noncommuting endpoints, or the order of prices along an excursion. |
| #35 Thm 6 | Fixed-rank MSO₁ on its bounded-width family. Separately a prescribed finite radius histogram together with a prescribed MSO₂ rank on the subcubic family. | Both values in the latter pair are strict. The result cannot be used against the tightness test at radius \(3q-1\). |
| #39 Thm 9, #44 Thm 8 | Rational orthogonal group-ring conjugacy fixing the unit in #39. In #44 labeled degrees, the indicated overlap statistics, alternating biclique counts and traces of **every** word in \(A,A^\top\). | The orthogonal intertwiner is not required to preserve positive prices. The degree labels alone need not anchor it. |
| #45 Thm 8, #48 Thm 8, #49 Thm 8 | The two signed cycle gases, the acyclic subgraph polynomial and the closed-outset conflict polynomial of #45 (39). In #48 labeled acyclic sets with its three coloring numbers and two capacities. In #49 all unit potentials and labeled closed-radius-\(q\) unit ranks. | None requires simultaneous one-step row loads at unequal masses. |
| #47 §8, #52 Thm 9, #58 Thm 9, #62 Thm 15 | The three Dirac spectra with the stated calculus dimensions, or the edge-channel Holevo spectra for all ensembles. Separately unmarked multicolor homology at all clone sizes, or equivalent nerves with pointed mapping spaces, flag and horn counts. | These identifications need not match the embedded ordered one-step evaluations. |
| #65 §7, #67 §9, #72 Thm 15 | Labeled configuration spaces with unit metric ranks and unmarked outgoing rank distributions. Separately the specified transfer and cut spectra. In #72 even the two arrival bars at each named unordered pair survive as an unordered multiset with the stated microlocal data. | One direction assignment can matter at fixed shadow. |
| #75 §9, #80 §7, #86 §9 | Unmarked period and positive critical value under independent child reversals. Separately all induced labeled cycle-cover inventories with commutative open-walk marks. In #86 even the multiset of joint two-way walk series at each named root. | The last test uses one anonymous endpoint consistently in time, but need not identify the same endpoint across roots. |
| #77 B, #78 §10 | Positive reachability on the periodic lift in #77. In #78 the limiting energies with matching finite Cheeger constants and infinity eigenvalues in the stated comparison. | Reachability discards the first step. The limiting statement concerns exceptional finite rows and cannot recover their worst cost by averaging. |

**A stronger failure of marginal reconstruction.** In [#68 Thm 9.1](../astra_datg68_directed_operads_koszul_ainfty_bar_cobar_deform_allq/report.md) even the two separate labeled vectors \(A^j\mathbf1,\mathbf1^\top A^j\) agree for every \(j\), as do traces, the displayed Hilbert series and bigraded Betti tables. Hence **the full signed triple \((B,x,y)\) is identical**. Indeed summing the two formal series gives rational functions of the resolvent variable, identical near zero and therefore identical at \(-q\), where neither has a pole. One graph is tight, the other strict. In (1) even knowing both the objective and the offset of the slack problem is insufficient. The relative placement of the columns of \(H\) in the feasible inequalities can change the optimum. By contrast U preserves \(y\) and \(B\) without requiring preservation of \(x\). This is a reason to keep joint realizability in B2 and arc-indexed inequalities in B1.

The taxonomy concerns losses of information. Only part of the 95-paper corpus supplies blindness pairs. Some have only a minimum-degree collision, others prove a positive transfer. In particular #1's homological obstruction cannot by itself be promoted to a value collision.


## 2. The relational gains in the closure strikes

Here and below, results assigned to the earlier strikes are imported with their hypotheses. A local exclusion, a graphwise sufficient condition, and a reduction that changes the graph have different logical force.

**Strikes 7 and 9.** [#83, §§2,7–8](../astra_datg83_prime_discrepant_tight_and_cover_bottleneck_strike7_allq/report.md) and [#93, §§1–5](../astra_datg93_one_inverse_r0_obstruction_and_modq_zerodiag_strike9_allq/report.md) minimize order, then arc count, among weighted failures at a fixed cutoff. A common positive tight law on more than one vertex has maximum atom at most \(1/g\), with cyclic decomposition at equality. An affordable cover alone, even on both sides of a strong prime, leaves an implication equivalent to CH.

Put \(d=\delta^+\). On \(r^+=n-1-qd=0\) there is one row of size \(d+1\), all others size \(d\). Blanking that row \(i\) leaves legal heads \(P=\{j\ne i:\operatorname{dist}(j,i)\ge q\}\). Every regular filling in the exchange component must be strong, prime and positive tight. For \(q\ge3,d\ge4\) the simultaneous positivity test for the left laws is
\[
 f\ne0,\ f_i=0,\ f_x+qf(O_x)\ge f(V)\ (x\ne i)
 \quad\Longrightarrow\quad f(V)>q\max_{J\subset P,\ |J|=d} f(J).       \tag{4}
\]
Here \(\subset\) allows equality. The entries of \(f\) are signed. Indeed on \(U=V-\{i\}\) the off-root centered block \(B_0\) is invertible since \(\det B_0\equiv1-|U|\equiv1\bmod q\). The ratios \(R^J=p^J/p^J_i\) of the filled left unit solution satisfy \((R^J_U)^\top B_0=(\mathbf1_U-q\mathbf1_J)^\top\). Testing \(f_U=B_0^{-1}e_k\) reads off the \(k\)-th ratio. Positive ratios give a positive law because the total of \(p^J\) is one. A single direction tests all completions by sorting. At a maximizer of \(\sum h_j^2\) in a nontrivial exchange component, \(f_0\) simultaneous exchanges dropping heads \(j_x\) for a common legal absent head \(y\), with drop counts \(b_j\), satisfy
\[
 2\sum_x(h_{j_x}-h_y)\ge f_0^2+\sum_j b_j^2 .
\]
A simple cycle can use the new head once. This joint legality and the square of the total gain explain the improvement over one-edge derivatives (W07).

In a **different** branch \(T=(M-J)^{-1}\) has zero diagonal. For degree excess vectors \(z^\pm\) over their respective minima put \(S=\operatorname{supp}(z^++z^-)\ne V\). If \((A-A^\top)[V\setminus S,S]u\) constant modulo \(q\) forces \(u=0\bmod q\), then \(q^{q-1}\mid z_i^\pm\) for all \(i\). Indeed \(T=H+xy^\top/(1-B)\) and \(H_{ii}\equiv1\bmod q^{q+1}\) by the absence of short returns. Thus \(x_i y_i=(B-1)H_{ii}\) is constant modulo \(q^{q+1}\), using only denominators prime to \(q\) in this last identity. After \(z^\pm=q^m(u,v)\), the first digit gives \(u+v=0\bmod q\). On ordinary vertices comparison of the next digits of \(H=I-qA\bmod q^2\) gives the displayed skew test. Iterating for \(0\le m\le q-2\) needs no field hypothesis. #93 also forces discrepancy on at least \(n-1\) deletions, all \(n\) for even \(q\). Keeping the two supports on the **same** labels is essential.

**Strike 8.** [#84, §§1–5](../astra_datg84_prime_order_k_orbit_and_abelian_three_orbit_strike8_allq/report.md) attaches a transition mask \(S_{ij}=\{h:o_i\to h o_j\}\) to every ordered pair of orbit representatives. For group order \(N\) and stabilizer sizes \(\ell_i\), the centered game is \(NH_{ij}=q|S_{ij}|+[i=j]\ell_i-N\). Products along each closed positive color word of length at most \(q\) miss the identity. Thus critical sumset growth at a common root constrains several quotient entries together. In prime order Vosper progression alignment and the finite four-color inequalities close at most four orbits, fixed points included. In the Abelian residue window, using Kneser growth after quotienting by an actual period, aligning shifted masks in \([0,u]\) at quotient order \(qu+1\), and comparing \(NH\le ZH'\) for kernel size \(Z\) preserves the deficient inequality. The general mixed-sign three-orbit problem is outside that result. Free action of one fixed prime with arbitrary orbit count still encodes the whole problem. D94 prohibits inferring solvability from small positive defect alone.

**Strike 11.** In [#98, §§4–6,9](../astra_datg98_continuum_digraphon_extremizer_u0_and_circular_rigidity_strike11_allq/report.md), set \(a=1/q,\ 0<b<a/q\). Modify the forward circular interval only within width \(b\) of zero and \(a\). Write \(z,j\) for the respective signed row-area gains. Zero-winding short returns test the first strip alone. A one-winding return takes exactly \(q\) jumps and tests the second alone, with fixed extensions into the untouched region. More precisely \(Z(x,u)=W(x,x+u),\ J'(x,u)=W(x,x+a+u)\) for \(|u|\le b\) on the unit circle. Both gains integrate their profile in \(u\) over that interval and subtract \(b\). For \(\mathcal Z_b\) extend by one to \((q-1)b\) on the right and require vanishing cycle product integrals for \(2\le k\le q\) with offsets summing to zero. For \(\mathcal J_b\) extend by one to \(-(q-1)b\) on the left and impose the corresponding test for exactly \(q\) jumps of sizes \(a+u_i\), \(\sum u_i=0\). Integrate over the initial point and first \(k-1\) offsets with the last in range. Indeed a zero sum bounds every step by \((q-1)b\), and a sum of one forces \(q\) steps each at least \(a-(q-1)b\). The remaining objective is
\[
 \mathcal E_q(b)=\sup_{Z\in\mathcal Z_b,\,J'\in\mathcal J_b}
       \operatorname*{ess\,inf}_x(z(x)+j(x))=0.                    \tag{5}
\]
This is equivalent to unrestricted CH at the cutoff. In a substitution of an arbitrary free atomless child \(F\) into \(m=qd+1>1/b\) slots, the within-slot coordinate \(u\) gives
\(mz=d_F(u)-(1-u),\ mj=1-u-a\).
The oscillations cancel at the same \(u\). Small area or separate averages lose the quantity being optimized. D93 persists through this rescaling. A separate advance uses row VC dimension one. At a positive extremum the two incoming masses leave a common outside row, so intersecting predecessor sets must nest. Equalization excludes two disjoint members inside a third. The resulting chains give \(r\ge g\) disjoint minimal rows and \(q\ge rv-1\). This proves shifted passage, with positive equality only on a singleton or the \(g\)-cycle. The unshifted floor bound is \(1/g\).

**Strike 12.** In [#99, B.4–B.8, D, Q.7](../astra_datg99_bare_omega_and_allq_master_dnn_spectral_sdp_strike12_allq/report.md), after transferring center mass, let \(s_i,z_i\) be shell and cumulative masses at local score floor \(q\). Write \(f_j\) for the lower mass bound at radius \(j\), \(f_0=0\). Demands are imposed through depths strictly below the horizon. From centers in shell \(i\), two radii \(t-i\) count each unordered pair at most once. Summation by parts gives
\[
 z_t^2\ge 2\sum_{i<t}s_i f_{t-i}
 \ge 2\sum_{i<t}(f_i-f_{i-1})f_{t-i}.
\]
A purely linear \(f_i=ai\) loses exactly \(a^2t\) against \(f_t^2\). The initial cut analysis gives \(N=\lfloor167q/1000\rfloor,\ a=1-1/q-1000/q^2\) for \(q\ge10^7\). Setting \(b=a-1/N\), the continuation uses \(bi+i/N\) up to \(N\) and \(bi+1/2\) thereafter. This yields \(n>(q-6)\delta^+\) in that range without PSD. The bare worst-case limit one decides no finite sign. A matrix with zero diagonal and nonzero off-diagonal entries cannot be a PSD separator, by its two-point minors. Conversely bounded-rank penalties are unsafe (W69, W74). Even prescribed cell proportions in the symmetric quotient construction, \(2\le\ell\le q-1\), retain the regular-CH difficulty. The placement of actual arcs is decisive.

**Strike 14.** [#101, Thms 2.1 and 6.1–6.2](../astra_datg101_unweighted_pbk_ssg_maxtaustar_strike14_allq/report.md) uses horizon \(2\le k\le q\) and looks inside the open incoming \((k-1)\)-ball at \(v\). Assume indegree at least \(a\) there and at \(v\). Let \(L\) be the sum of the top \(a-1\) global outdegrees. At a cyclic SCC of order \(h\) and girth \(l\), it suffices to compare
\[
 l+(c-l)(c-l+5)/2<ac-L\qquad(c=l,h).
\]
An ear bound and convexity exclude a surviving cyclic source after a cut of size below \(a\), giving \(a\) disjoint terminal \(k\)-walks. This tests the internal linkage lost by a pure connectivity bound. Separately, with positive capacities \(p\), reserve \(p_u\) on \(S=I_v\) backward or \(S=O_v\) forward. Send \(m_u>0\) on length-\(q\) walks in that direction starting via \(u\), avoiding \(S\) thereafter. Later visits charge the same capacities across all branches and all times at a root. With \(m=\sum m_u,\ s=p(S),\ H=\sum p_u^2/m_u\),
\(m-s=s-H+\sum(m_u-p_u)^2/m_u\).
Backward continuation uses \(H\le s\). Forward continuation additionally needs \(s+(q-1)m\ge q p(I_v)\). Equality exhausts the capacities and forces geodesic closing walks. This is a simultaneous allocation across times, unlike a single stationary entropy (W19, D55).

**Strike 15.** [#102, §§2,4–6](../astra_datg102_uniftwinq_gbar_fredholm_strike15_allq/report.md) pays for parallel and coincident line-graph endpoints using two different twin relations. Its unrestricted line-graph statement is the scalar weighted visibility inequality. The paper supplies explicit matrix decompositions separately for functional and dispersed graphs. Part II below gives a matrix construction on a junction class. For the complementary pencil the one-exception reduction retains the determinant condition when the radius-one rebate vanishes. D97 refutes unconditional clipping, including its lower endpoint for \(q\ge5\), without the gate's strict-primal hypothesis. The Fredholm reduction to prime Hamiltonian constant-outdegree tests with an indegree-one vertex at \(d/n>1/q\) **allows short cycles**. Restricting those tests to free graphs would discard their content.

**Audit boundary.** The count \(87+1+2+1+2+2=95\) uses #1–87, 89, 92–93, 95, 98–99 and 101–102. The snapshot lists 67 modules and a separate [capstone §6B](../../../LeanCH/DATG/Capstone.lean#L1015). Frontier I contains 1 restricted words, 2 MASTER-DNN, 3 twin visibility, 4 PB, 5 conditional clipping, 6 strict subset growth, 7 Fredholm, 8 regular fractional packing, and 17 tight twins. These are open obligations, with Gate 8 restricted to the regular problem. The workstreams on scalar \(Q_1\) (#97), minimum cuts and twins (#100), and three-valued directions and four exceptional vertices (#103) are outside the count. In particular #100 W.1 already has successive saturation. Neither of the seeds below claims that algorithm. The #105 brief reserves the scalar cut continuation, its PSD refinement, Abelian three-orbit window, ball growth and bounded-range strip problem. Our semidefinite construction uses incidence at junctions and no cut-convolution estimate.

## 3. Negative controls for the next investigations

| Ledger entry | What would invalidate a proposal | Design consequence here |
|---|---|---|
| D89 | Treating a prescribed \(1/n\) protected atom as automatically affordable | A1 solves a robustness inequality and exhibits its failure. No atom is promised. |
| D90 | Assuming a root with mass \(q\) in the rooted trace packing | No seed selects such a root. B3 uses a path per row and a common Gram matrix. |
| D91 | Replacing directed freeness by positive girth in an ambient oriented matroid | A2 uses the row's own diagonal and an actual cycle in the erased set. |
| D92 | Inferring growing fixed-cutoff LOCAL complexity from reconstruction | The scheduling and erasure parameters concern constraints on witnesses. They imply no communication lower bound. |
| D93 | Paying the whole descent deficit by average area or stationary flux | B1 returns an inequality at each named column. Equation (5) retains the same row in both strips. |
| D94 | Inferring solvability in the positive-defect range | No group classification is assumed. |
| D95 | Treating a block entropy inequality as universal | The shares and sequence increments are scalar incidence data. No comparison between block dimensions is used. |
| D96 | Demanding a large loss at every minimum-weight deletion | A1 uses adversarial relabeling at fixed graph and order. A2 erases unknowns while retaining their equations. |
| D97 | Using the complementary clipping bound on all laws | The two certificates work directly with \(M\), and B3 with the actual twin mask. |

The earlier walls also separate *types* of evidence. W01–02 and W81 concern relaxations that forget joint realizability. W15, W22–24, W45–46, W51 and W68 rule out particular homological, word or spectral reductions. D54–55, D67–70 and W52–54 concern particular walk laws or suboptimal packings. D75, D83–84 and W69–74 warn against replacing the full positive cone by convenient low-dimensional pieces. These exclusions motivate the tests. None gives a general ban on an entire field.


# Part II · Six research questions

The first three define measurements that can be studied even on graphs whose value is already known. The last three attack an allocation, a structural constraint on a minimum failure, and a conic gate. The labels A1–B3 refer only to this report. The six italicized statements are conjectures. Adjacent identities and bounds have proofs.

## A1. Robustness of the dual under uncertain vertex labels

Suppose a law is deployed before one learns whether two of its labels were interchanged. Let \(\mathcal S_k\) consist of permutations realizable by at most \(k\) transpositions, including the identity. Put
\[
 L_j(p)=(M^\top p)_j,\quad D_{k,j}(p)=\max_{\sigma\in\mathcal S_k}
 L_j(\sigma p)-L_j(p),\qquad
 R_k(\lambda)=\min_{p\in\Delta}\max_j\{L_j(p)+\lambda D_{k,j}(p)\}
 \quad(0\le\lambda\le1).                                          \tag{6}
\]
This is a response curve for a **single decision under uncertain deployment**. Simultaneously permuting the graph and the law would give a constant curve. At zero it is \(v\). At \(k=n-1,\lambda=1\) averaging all permutations gives \(R=(1+q\max h_j)/n\), attained by the uniform law. The curves increase weakly in both parameters. Their values are piecewise rational in \(\lambda\), by enumerating bases in the bounded epigraph with height in \([0,q]\) and comparing the finitely many determinant ratios on the intervals of constant signs. On \(I_d,T_m\) the entire surface is 1. More generally at full support the right derivative at zero is computed in Seed 1.

**Heterogeneous rule.** Keep the list of masses in each child. At column \((i,v)\) the three lists of multipliers \(q,1,0\) consist of the incoming children in full plus the internal predecessors, the singleton \(v\), and the rest. Thus the initial load is the internal load plus \(q\sum_{a\to i}p(H_a)\). For one swap only the extrema in the lists are needed, by (12) below. For arbitrary \(k\) assign the masses bijectively to these positions, maximizing the resulting dot product subject to at least \(n-k\) cycles in the assignment permutation, fixed points included. This is exact since multiplying by a transposition merges two cycles or splits one, and each cycle of length \(l\) takes \(l-1\) transpositions. It also specifies composition across children where a transposition changes both child totals. Minimizing over these lists with total one completes (6). Independent optimizations inside the children would miss cross-child exchanges.

**Boundary and first question.** If \(r\) rows have pairwise disjoint open footprints, uniform mass there costs at most \((2q+1)/r\) after one swap. Each column originally sees at most one positive predecessor and can gain at most one. Thus \(2q+1\) suffices. With no structural restrictions the threshold is sharp. Take a cycle on \(2q\) vertices and three sources each pointing to the entire cycle. The cycle rows have disjoint exits. For target \(j\) exchange the mass at \(j+1\) with one source. Average these columns over all \(j\) and all sources. Every cycle mass has coefficient \((2q+1)/(2q)\), every source mass \(2q/3\). Both exceed one. Hence no law works.

**Conjecture A1.** *In a strong prime free graph with both open neighborhoods forming antichains and both minimum degrees at least two, \(2q\) pairwise disjoint open outgoing rows suffice for \(R_1(1)\le1\).* The added conditions exclude the obstruction and arise naturally in nonsingleton-row minimality arguments. This question concerns robustness, beyond ordinary passage by disjoint rows.

**Kill test.** Plant \(2q\) such rows, complete the remaining incidences keeping the stated conditions, and find a rational probability mixture of swapped columns with every row strictly above one. One mixture is a certificate of death. **Audit.** R and U lose signs or positions under an abstract symmetry. The ordered price lists retain them. E changes the multiplier of row zero at target 2 and is already separated by the response at \(\lambda=0\). D89 gives no permission to prescribe the minimizing law. The robustness cost in (6) is different from #15's stochastic transfer of a diagonal term and #100's successive saturation.

## A2. Erasures in the unit-score equations

An unknown set \(S\) of coordinates is **stopping** if no closed row \(C_i=\{i\}\cup O_i\) meets it exactly once. Keep the polynomial
\[
 \mathcal F_D(z;\mathbf u)=\sum_{S\subset V}z^{|S|}
                 \prod_i u_{i,\min(2,|S\cap C_i|)}.                  \tag{7}
\]
Erase monomials with a subscript 1 to count stopping sets. Equivalently, start with some coordinates known and solve any row of \(Mw=\mathbf1\) with one unknown. A diagonal pivot divides by 1, an arc pivot by \(q\). The remaining unknowns form the greatest stopping subset of the original erasure, independent of the order. Indeed no step can remove a point of a contained stopping set, and at termination the remainder is itself stopping. One can retain the signed affine expressions at every pivot.

**Exact laws.** A nonempty stopping set has no sink in its induced graph, by testing the row of each member, so its size is at least \(g\). At size \(g\) it is a chordless directed \(g\)-cycle, and every outside row hits it zero times or at least twice. Conversely those conditions suffice. In \(I_d\), write the positive cyclic gaps of a nonempty selection as \(a_i\), also using gap \(n\) for a singleton. It stops precisely when
\[
 a_{i-1}+a_i\le d+1\quad\text{for every }i,\qquad
 \sigma(I_d)=\left\lceil\frac{2n}{d+1}\right\rceil,                 \tag{8}
\]
where \(\sigma\) is the least nonzero stopping size. An interval of \(d+1\) containing the point alone fits between its two neighbors exactly when their distances sum to at least \(d+2\). Summation gives the lower bound. At the indicated \(r=\sigma\) choose \(\lfloor in/r\rfloor,\ 0\le i<r\). Consecutive gap sums are at most \(\lceil2n/r\rceil\). Even the coefficient at size \(r>0\) in the stopping enumerator is \(n/r\) times the number of ordered gap compositions satisfying (8), by marking one selected point.

For \(B[H_i]\) take the child polynomials, and in the term of child sizes \(r_i\) replace index \(b\) on every internal row in \(i\) by \(\min(2,b+\sum_{i\to j}r_j)\). Multiply and sum, grading by \(\sum r_i\). This proves the full substitution law by splitting the intersection. In \(T_m,\ m\ge1\), a bottom \(g\)-cycle stops in both orientations, so \(\sigma=g\). In fact the only stopping sets of size \(g\) in the forward direction are bottom cycles. A crossing cycle must use one point per child. If the children are nontrivial towers, in each there is a row missing the selected point even in its closed footprint. That row sees just the next child's point. This contradiction descends to the bottom. Thus the leading coefficient is \(g^{m-1}\).

**CH interface.** Apply the same algorithm on \(M^\top\) to reconstruct a load law from prescribed coordinates. If the remaining pivots close, test the unused equations, sum and signs. A negative reconstructed coordinate rules out a specified positive solution. More sharply, a set of \(r\) known labels breaking all stopping sets reduces the entire equality calculation to \(r\) scalar variables, with \(n-r\) forced pivots. This also works on the filled matrices of (4) while the coordinates of the blank row vary. Record the witnesses before changing any affected equation. This is lossless symbol elimination. There is no inference that the inverse can be recovered from stopping counts alone.

**Conjecture A2.** *In a positive tight free graph every \(g\)-set stopping for both \(D\) and \(D^{\rm op}\) is a module.* The statement is at the smallest possible nonempty erasure. For an outsider meeting the cycle in both directions every entering and leaving pair must span a clockwise advance of 1 or 2, by closing through that outsider. Two different entries and two different exits cannot satisfy this for a cycle of length at least three. Thus bilateral stopping already forces one-sided exterior contacts. What remains is to force each nonempty contact to be full.

**Kill test.** Fix a chordless \(g\)-cycle and give one outsider a proper contact of size at least two, forbidding singleton contacts on both sides. Complete the graph and solve the two unit systems once. Positive solutions of total one suffice. **Audit.** In E specialize all the row variables to one except \(u_{0,1}=u\). The coefficient of \(z\) in (7) is \(n-|C_0|+|C_0|u\), with \(|C_0|=3\) versus 2. D91 is avoided by extracting an actual induced cycle. D96 concerns deletion of a constraint along with a label. An erasure here leaves all equations in place. This differs from the deletion prices of #70 and the rooted open covers of #22.

## A3. Discrepancy over all time intervals of one service sequence

A finite word on the rows is repeated periodically. A letter \(i\) charges \(M_{ij}\) to \(j\), against one unit of capacity per time. Let \(E_j(t)\) be the cumulative charge minus \(t\). Define the buffer to be the supremum of \(E_j(b)-E_j(a)\) over all columns and \(0\le a\le b\). A finite buffer exists for that word iff all period drifts are nonpositive, by removing whole periods. Its letter frequencies then give a dual. Conversely a rational dual gives such a word by clearing denominators. A nonempty rational feasible polytope has a rational point, for example by solving a maximal set of independent binding constraints at a vertex. Thus optimizing the buffer asks for a **coherent ordering** across every horizon. The grade-by-grade integer optima of #49 §4 may choose unrelated vectors at different horizons.

At positive equality the frequency law is forced, and every drift vanishes. The buffer is the maximum coordinate range within a period. In \(I_d\), serve \(0,d,2d,\ldots\) modulo \(n\). Relative to the time of letter \(j\), the \(d\) incoming letters occur at \(q,2q,\ldots,dq\), because \(-1\equiv qd\bmod n\). The centered increments are 0 at the origin, \(q-1\) at these marks and \(-1\) elsewhere. Thus each range is exactly \(q-1\), optimal by one jump.

For an interleaving in \(B[H_i]\), let \(N_i(t)\) count visits to child \(i\). Use the induced subword there and the base word of child indices. At every prefix,
\[
 E_{iv}(t)=E_i^B(t)+E_v^{H_i}(N_i(t)).                             \tag{9}
\]
In fact the base diagonal counts the visits which the child's subtraction cancels. This substitution law handles arbitrary lengths, sizes and phases. In \(T_m\) repeat the outer order \(0,\ldots,g-1\), advancing one letter of each child's analogous word per round. Every vertex occurs once. For a fixed base prefix residue the child counter runs through a complete period modulo \(g^{m-1}\), since it increases by one per round. Hence extrema add exactly in (9), giving range \(m(q-1)\) in every column. This evaluates the displayed traversal, leaving optimization open.

**Conjecture A3.** *Among permutations of \(V(T_m)\) repeated cyclically, the minimum buffer is \(m(q-1)\).* No assertion about longer words is needed. **Kill test.** Enumerate prefixes with state consisting of the used labels, the current vector and its coordinatewise low and high records. Prune at any range \(\ge m(q-1)\). One completed permutation refutes the claim. For a given used set the current vector is fixed, so smaller record boxes dominate larger ones. **Audit.** E changes a specific increment from \(q-1\) to \(-1\). R changes which row emits each charge. W19 and D55 concern stationary averages. Here a period with the correct mean can still have a large worst excursion. D92 precludes converting the question into a claim about LOCAL communication rounds. The word need not follow edges, unlike the directed windows of #6.


## B1. Allocating residual capacity on incoming arcs

For each nonempty \(I_j\) choose shares \(\theta_{ij}\ge0\) summing to one over \(i\in I_j\). On a sinkless graph form
\[
 (\mathcal T_\theta t)_i=\min_{j\in O_i}
        \theta_{ij}(1-t_j)/q,\qquad
 F(\theta)=\sum_i t_i,\quad t=\mathcal T_\theta t.                 \tag{10}
\]
The head first reserves its own entry. The fixed point recomputes that reserve when an incoming share changes. The special choice \(1/h_j\) has no free parameters. Seed 2 proves optimality for fixed shares, an exact global reformulation, and an explicit ascent direction whenever \(F\) is suboptimal. The ascent statement does not by itself give a lower bound on the best \(F\).

For a doubly \(d\)-regular graph the equal shares give \(t_i=1/(1+qd)\). In particular the answer on both models is \(1/n\) per vertex and \(F=1\). For complete joins into child \(i\), add \(b_i=\sum_{a\to i}|H_a|\) to every internal indegree. At each update the minimum for a child row is the smaller of the internal minimum using the shifted degrees, and the common exterior minimum over all vertices in successor children, also using their shifted degrees. Empty lists contribute \(+\infty\). This gives an exact compositional iteration including irregular children. A nonuniform tight substitution can require nonuniform shares even when both components pass the equal-share test.

**Conjecture B1.** *A strongly connected nonsingleton free graph at positive equality which passes the equal-share test is doubly regular.* The first difficulty is when the graph joining tails with a common successor is disconnected. If connected, Seed 2 forces uniform left law and constant indegree. To see that the other degree also has to be constant under this extra hypothesis would still require controlling the positive right law. Thus even the connected case has a testable residual question. No general implication from constant indegree to constant outdegree is used.

**Kill test.** Generate the common-successor components first. Put one variable \(t_C\) per component and impose \(t_j+qh_j t_{C(i)}=1\) on each \(i\to j\). Reject unless \(\sum t=1,\ t>0\). A positive right unit solution on a nonregular survivor suffices. The computation is smaller than sweeping freely chosen probabilities. **Audit.** On E, tail zero loses one choice and \(h_2\) decreases. On U the signed left unit vector stays fixed, yet the list of named shareholders in column 2 changes. No claim that the scalar equal-share sum must distinguish every switch is needed. D90's all-roots obstruction is inapplicable and D93's averaging step is replaced by a budget at each column. The barrier in #100 W.1 is different, as calculated in §8.

## B2. Reconstruction from missing triple patterns and the tail assignment

For a positive row law \(p\) let \(X_j(i)=A_{ij}\) and \(m_S=\mathbb E_p\prod_{j\in S}X_j\). Assume row VC dimension at most two. For each triple \(T\) choose just **one** missing pattern \(U_T\subseteq T\), meaning precisely the members of \(U_T\) are hit within \(T\). For \(U\subseteq T\) its atom mass is
\[
 a_U=\sum_{U\subseteq S\subseteq T}(-1)^{|S|-|U|}m_S .
\]
When \(m_T\) varies with the lower moments fixed, the eight inequalities \(a_U\ge0\) give an interval. VC dimension at most two puts \(m_T\) at one of its endpoints, including a collapsed interval. The missing pattern specifies which. This observation extends to **all** orders.

**Proposition II.1.** The first and second moments and a missing pattern per triple recover the entire measure on subsets of columns induced by the rows. For an open antichain with known distinct positive row masses, they recover the labeled graph.

**Proof.** For any \(S\) of size at least three take \(T\subseteq S\), \(|T|=3\). The polynomial
\[
 X_{S\setminus T} X_{U_T}\prod_{j\in T\setminus U_T}(1-X_j)
\]
vanishes on every row, where \(X_W=\prod_{j\in W}X_j\). Its unique term of degree \(|S|\) is \(\pm X_S\). Taking expectations recovers \(m_S\) inductively. Möbius inversion, or expanding \(\prod_{j\notin S}(1-X_j)\), now gives the weight of every exact support. Distinct antichain rows have distinct supports. Their known different masses assign each support to its label. \(\square\)

For repeated masses the important constraints remain. Match supports to tails of the right mass, forbid diagonal incidences and eliminate assignments that close a walk through length \(q\). At a positive equalizer require
\[
 m_{\{j\}}=(v-p_j)/q,\qquad w(O_i)=(v-w_i)/q .
\]
If every assignment has some dual, the table excludes a weighted failure without assuming the table determines its value. At an induced-minimal failure positive laws exist by the inverse argument of #93. Row VC dimension is hereditary. A prospective proof can therefore work entirely with these tables and the assignment constraints. In particular it may reject inconsistent choices of endpoints whenever two reductions of the same four-set give different answers.

**Models.** In \(I_d\) with uniform law, \(m_{\{j\}}=d/n\). For two distinct points of cyclic distance \(r\), \(m_{\{j,k\}}=(d-r)_+/n\). Any pair of adjacent columns is shattered if \(d\ge2\). A shattered triple would require an interval covering all three and another containing the two extreme points in that interval while missing the middle. Since \(2d<n\), this is impossible. Thus the VC dimension is exactly two for \(d\ge2\), one at \(d=1\). Each row of length at least two is the only row hitting its two ends. In a substitution, to compute a trace on a set \(T\), take the union over source children \(i\) of the internal traces on \(T\cap H_i\), each enlarged by \(\bigcup_{i\to j}(T\cap H_j)\). Weight by the conditional laws and multiply by the child masses. For three labels in the same bottom cycle of \(T_m\), the patterns are the three singletons, the empty set if \(g>3\) or \(m>1\), and the full set if \(m>1\). No VC bound on an arbitrary tower is being assumed.

**Conjecture B2.** *In a strong prime positive tight free graph with both open systems of VC dimension at most two and both minimum degrees at least two, some row has a pair of heads hit together by no other row.* The same assertion then applies in reverse. A private single head cannot be guaranteed, by \(I_d,\ d\ge2\). For a private pair \(j,k\) the moment \(m_{\{j,k\}}\) already gives the mass of its sole support. Equal-mass tails can still be permuted. An induction would have to maintain a useful invariant after fixing that support.

**Kill test.** Require all nonzero off-diagonal codegrees of columns to be at least two. Compare the two possible endpoint substitutions on overlapping four-sets, reconstruct, match, and check the positive unit laws and primality. A single survivor kills the conjecture. **Audit.** On E the singleton and adjacent-pair moments change at once. On U even unweighted column sums coincide, whereas the codegree of columns \(2,x\) drops by one. On P two-point mark counts coincide but third-order data differ. This explains the extra discrete pattern record. It is unsafe to transfer the VC hypothesis from an unrelated pair. W01, W02 and W81 concern aggregate tables lacking the full realizability and assignment checks. This approach demands both. It neither assumes circular ones as in #5 nor repeats the laminar argument of #98.

## B3. Endpoint vectors for incomplete junctions in Gate 2

Write \(r=\lfloor q/2\rfloor,\ s=\lceil q/2\rceil\). Let \(H_l\) be the Boolean relation of positive reach through \(l\) steps and \(\operatorname{Sym}X=(X+X^\top)/2\). Set
\[
 \Omega=\operatorname{Sym}\mathbf1[\,I+H_s+H_r^\top+AA^\top+A^\top A>0\,].
\]
Gate 2 asks for \(Q\ge0,\ Q\mathbf1=\mathbf1,\ K\succeq0\) with \(\operatorname{Sym}(QM)+K\le\Omega\) entrywise. In particular the indicator is taken before symmetrization. The capstone penalty is \(2K\). We seek the feasible set after imposing **forward support** \(\operatorname{supp}Q_{i:}\subseteq\{i\}\cup H_{s-1}(i)\), together with the Gram matrix completing each short-walk proposal \(Q\). Here \(H_0=0\). Without the support restriction, the least multiplier \(\rho\) allowing \(\operatorname{Sym}(QM)+K\le\rho\Omega\) on \(I_d,T_m\) is exactly one. Indeed \(\Omega=J\), since the two directed distances of any distinct pair sum to \(g\) (use the first differing digit for a tower). Take \(Q=J/n,K=0\), and pair with the uniform law for the upper bound. We next evaluate a **local** proposal exactly on the cycles and prove a more general result.

**Proposition II.2 (a junction certificate).** Give each vertex \(i\) an ordered pair \((a_i,b_i)\) of distinct junction labels. Suppose
1. every transition \(i\to j\) satisfies \(b_i=a_j\), and the multigraph of all arcs \(a_i\to b_i\) is free,
2. the transition graph is sinkless,
3. distinct vertices with the same first label or the same second label have a common successor or a common predecessor in the transition graph.

Then Gate 2 holds with forward support as above. All joins at the junctions may be incomplete subject to these tests. This covers every sinkless line graph of a free directed multigraph. First split each source junction into private source labels, one for each outgoing arc. Freeness is preserved and no transition changes. With full transitions a shared head gives a common successor by sinklessness, and a shared tail now has an entering arc giving a common predecessor.

**Proof.** Use the half-radius coefficients in #102 (2.2–2.4),
\[
 b'_s=0,\quad b'_{j-1}=(1+[j\le r]-b'_j)/q,\quad
 \alpha=1-b'_0,\quad \gamma=q\alpha/g .
\]
Backward induction gives \(0\le b'_j\le1\), and summation gives \(\sum_{j=0}^{s-1}b'_j=1-\alpha/g\). For every root choose a forward path \(v_0=i,\ldots,v_{s-1}\), and let \(R_j\) select \(v_j\) in row \(i\), \(R_0=I\). Put
\[
 Q=\sum_{j=0}^{s-1}b'_jR_j+(\alpha/g)I,\qquad
 K=\gamma\,\operatorname{Gram}\{(e_{b_i}-e_{a_i})/\sqrt2\}.          \tag{11}
\]
Thus \(Q\) is stochastic and the Gram entries are half-integers before scaling. Write \(F=\sum_{j=1}^s(qb'_{j-1}R_{j-1}A+b'_jR_j)\), dropping the last zero term involving \(R_s\). Expansion gives \(QM=(1-\gamma)I+F+\gamma A\).

At a fixed root the sets \(O(v_{j-1})\) are disjoint, since their first junctions are consecutive distinct junctions on a walk of length at most \(s\) in the free multigraph. The selected point \(v_j\) lies in the corresponding set when needed. The whole contribution on that set is at most \(qb'_{j-1}+b'_j=1+[j\le r]\). Hence \(F\le H_r+H_s\). The four directional reach indicators after symmetrization give precisely the raw off-diagonal mask because a return of length \(r+s\) or less is impossible.

On the diagonal \(K_{ii}=\gamma\). On an arc the unscaled inner product is \(-1/2\), paying for \(\operatorname{Sym}A\). Positive off-diagonal inner products require a shared first or second junction. In either case there can be no reach through \(s\) steps in either direction, since the repeated junction would close a walk of that length in the multigraph. Hypothesis 3 thus leaves a full extra unit in the mask, enough even for parallel arcs. All other entries of the Gram correction are nonpositive. This proves the entrywise inequality. \(\square\)

**Corollary II.3 (including sinks).** Every line graph of a free directed multigraph with at least one arc admits a forward-supported Gate 2 certificate. More generally in Proposition II.2 remove condition 2 and require condition 3 only for pairs of nonsinks.

**Proof.** At \(q=2\) take \(Q=I,K=0\). Otherwise \(s\ge2\). Keep the common scale \(\gamma\), and modify the vectors and rows as follows.

* At a sink \(i\), use vector zero and row \(e_i^\top\).
* At a nonsink \(i\) with a sink \(t\) reachable through \(s-1\) steps, use vector \(-e_{a_i}/\sqrt2\) and row \(e_t^\top\).
* At every other root use (11). A path of the required length exists, since early termination would make the root one of the previous types.

At a sink the diagonal costs one, and the second type has diagonal cost \(\gamma/2\) and sends just a unit to a point within forward range. At a third-type root the previous expansion holds. Its extra term \(\gamma A_{i:}\) can only point to nonsinks, whose vectors still have the negative first-label term. Thus the inner product on each such arc remains \(-1/2\). On all other pairs the only positive products still require a coincident endpoint of two nonsinks, paid for exactly as before. This proves the generalization. For full transitions split source labels as above. Two nonsinks with the same second label have a common successor, and the first-label argument is unchanged. \(\square\)

Consequently #102's scalar inequality on line graphs admits an explicit matrix certificate with short forward support, including at terminal branches. To see the scalar consequence in general, apply the matrix inequality to a nonnegative vector \(x\). Then \(x^\top\Omega x\ge x^\top Q Mx\ge(\sum x_i)\min_i(Mx)_i\), and \(\Omega\le J\). By minimax this suffices for a dual law, constructible by the finite linear procedure in §4 with no transpositions.

For a single directed \(g\)-cycle all inequalities for (11) bind. For \(q>2\) the penalty has rank \(g-1\), by the span of the cycle differences. In fact for this fixed \(Q\) it is forced. All slacks have zero sum by pairing with the constant vector and PSD, so their nonnegativity forces equality everywhere. The unrestricted minimum rank can be smaller because the row choice can change. On a cycle of \(L\ge g\) junctions with \(d\ge3\) parallel arcs per step, remove a perfect matching at each junction. Every same-side pair still has a common neighbor. A column of the incidence graph may therefore lose actual transitions without invalidating (11). This example calibrates the formula, and cyclic layer passage itself is already studied in #99.

**Conjecture B3.** *Keep hypotheses 1–2, require positive indegrees, and at every junction with both sides nonempty require the bipartite graph of permitted transitions between entering and leaving arcs to be connected of diameter at most four. There is a forward-supported Gate 2 certificate.* Diameter three gives the same-side common neighbor property. At four, two vertices on one side can first be separated by a missing unit of visibility. The conjecture allows changing both matrices, since forcing (11) in that case can charge a positive inner product at a zero budget.

**Kill test.** Take four directed \(g\)-cycles sharing just one junction. At that junction let entering arc \(i\) continue to leaving arcs \(i,i+1\bmod 4\), retaining all other transitions. This gives a bipartite eight-cycle. Opposite entering arcs have no common predecessor, no common successor and no short reach. At \(q>2\) their mask entry is zero while (11) charges \(\gamma/2>0\). This rules out that formula alone. Search for a rational symmetric \(Y\succeq0,\ Y\ge0\) satisfying
\[
 \langle\Omega,Y\rangle<
 \sum_i\min_{j\in\{i\}\cup H_{s-1}(i)}(MY_{i:}^\top)_j .
\]
Pairing with any proposed matrices proves immediate rejection. Test the unrestricted minimum separately before calling this a Gate 2 counterexample. **Audit.** This retains the actual junction assignment, the diagonal PSD budget and the twin reserve. It avoids D83's purely linear restriction and W69/W74's uniform rank problem. It does not infer a cut inequality from a single scalar row profile. For \(q=2\) the penalty vanishes and \(Q=I\) works.


# Part III · Two seed theorems and strict separations

## 4. Seed Theorem 1. One law under a transposition

For \(Z_j=V\setminus(I_j\cup\{j\})\), omit any term involving an empty class. For a nonnegative vector \(p\) put
\[
 d_j(p)=\max\left\{0,\ \max_{Z_j}p-p_j,\ 
 (q-1)(p_j-\min_{I_j}p),\ q(\max_{Z_j}p-\min_{I_j}p)\right\}.       \tag{12}
\]
Use the following criterion, called **A** in the comparison. Find \(p\ge0\) of positive mass \(P\) satisfying
\[
             p_j+qp(I_j)+d_j(p)\le P\quad(j\in V).                 \tag{13}
\]

**Theorem III.1.** The inequalities are exact for resistance to any one transposition, including no change. The normalized law and each permitted deployment give weighted CH. With \(P=1\), the smallest common upper bound on the left sides is \(R_1(1)\). At any positive tight pair A passes precisely when the left law is uniform. In fact, among graphs passing A, game equality \(v=1\) is automatically positive and holds exactly when
\[
                 1+qh_j=n\ \ (\forall j),\qquad M^{-1}\mathbf1>0. \tag{14}
\]
More generally at any fully supported saddle with laws \(w_*,p_*\) and value \(v\),
\[
 R_1(\lambda)=v+\lambda\sum_j w_{*,j}d_j(p_*)+O(\lambda^2)
                  \quad(\lambda\downarrow0).                    \tag{15}
\]
The linear coefficient vanishes precisely for uniform \(p_*\). These assertions include \(q=2\).

**Proof.** The multipliers of a column are \(q,1,0\) in the three indicated classes. Swapping entries in the same class changes nothing. A cross-class gain is the positive difference in multipliers times the excess of a cheaper position's mass over the more expensive one's. Maximizing over the three types gives (12). Columnwise maximization is exact since the two universal quantifiers, over columns and over swaps, commute. If \(w\ge0\), every deployment \(\tilde p\) then gives
\[
 \min_i(Mw)_i\le \tilde p^\top Mw/P\le\sum_j w_j .
\]
This includes the original law. For a construction using rational operations, substitute \(P=1\), expand every maximum into its constituent linear inequalities and minimize an epigraph height in \([0,q]\). Enumerate the square full-rank binding systems with the mass equation, discard infeasible solutions and keep the least height. A bounded nonempty polytope has an optimal such solution, by moving along any remaining common null direction on the optimal face to acquire another tight constraint. This proves termination without an oracle.

Suppose A passes and \(v=1\). Take any optimal right law \(w\) and any \(j\) in its support. Pairing with \(w\) forces column \(j\) to bind for the original normalized law and for **every** transposition. Swapping \(j\) with \(i\ne j\) changes its load by
\((1-M_{ij})(p_i-p_j)\) at unit mass. Since \(M_{ij}\) is zero or \(q\), all masses coincide. This uniform left law is positive, so every right score binds. Thus \(w=M^{-1}\mathbf1\) and the cofactor congruence shows \(w>0\). Every left load must now bind, giving \(1+qh_j=n\). Conversely (14) gives a uniform feasible left law, invariant under all transpositions. Since \(\mathbf1^\top M=n\mathbf1^\top\), the positive right solution has mass one. This proves (14) and the positive tight criterion, since pairing and invertibility give uniqueness of both laws there.

For (15) put \(D=(d_j(p_*))_j,\ c=w_*^\top D\). Choose the signed vector \(u=M^{-\top}(c\mathbf1-D)\). Then \(v\mathbf1^\top u=w_*^\top M^\top u=0\), so \(p_*+\lambda u\) is a law for small \(\lambda\). Each \(d_j\) is Lipschitz as a maximum of finitely many linear functions. This gives the claimed upper bound with quadratic error. To control the lower error, let \(p_\lambda\) minimize the perturbed objective. All entries of \(M^\top p_\lambda-v\mathbf1\) are bounded above by \(O(\lambda)\), using the trial law \(p_*\). Their \(w_*\)-mean is zero. Since every \(w_{*,j}>0\), they are also bounded below by \(-O(\lambda)\). Invertibility gives \(p_\lambda-p_*=O(\lambda)\). Averaging the perturbed loads against \(w_*\) now gives \(v+\lambda c-O(\lambda^2)\). If \(c=0\), all gains vanish, so every swapped law is also optimal. Uniqueness implies uniformity. The converse is immediate. \(\square\)

The derivative gives an intrinsic distinction between lost labels and small slack. On any positive nonuniform tight substitution even an arbitrarily small positive uncertainty is costly. This also follows globally by pairing the unperturbed loads at a putative pass with the positive right law. The extremal coefficient in (12) identifies a witness pair of labels, so failure is directly interpretable.

## 5. Seed Theorem 2. Exact allocation by a decreasing contraction

Suppose the graph is sinkless. A sink, when present, is a separate immediate CH certificate by its point law. Give each nonempty \(I_j\) a share vector as in (10). For \(b\ge0\) define the share constraints
\[
        q b_i\le\theta_{ij}(1-b_j)\quad(i\to j).                  \tag{16}
\]
Write \(F(\theta)=\sum_i t_i\) at the fixed point of (10). **B** denotes only the equal-share criterion \(F(\theta^{\rm eq})\ge1\), where \(\theta^{\rm eq}_{ij}=1/h_j\). The optimized envelope is distinct from B.

**Theorem III.2.** For all \(q\ge2\), (10) has one fixed point \(t\) on \([0,1/q]^V\). It uniquely maximizes total mass under (16). Every feasible \(b\) satisfies
\[
 F(\theta)-\mathbf1^\top b\ \ge\
                  \frac{q-1}{q+1}\|t-b\|_1 .                     \tag{17}
\]
One has \(M^\top t\le\mathbf1\). If \(F\ge1\), \(t/F\) gives a constructive certificate and \(v\le1/F\). For rational shares the calculation is exact over the rationals.

The full optimization satisfies
\[
             \max_\theta F(\theta)=1/v .                         \tag{18}
\]
Every nonempty upper level set in the product of the closed share simplexes is contractible. In particular there is no nonglobal local maximum. At a positive tight pair with left law \(p\), B passes precisely when
\[
             p_i=p_k\quad\text{whenever }O_i\cap O_k\ne\varnothing. \tag{19}
\]
An intrinsic recognition test for positive equality among B passes is
\[
 \sum t_i=1,\quad M^{-1}\mathbf1>0,\quad
 h_j>0\ \ (\forall j),\quad qh_jt_i+t_j=1\ \ (i\to j).           \tag{20}
\]
Here \(t\) is the equal-share fixed point. These conditions also characterize equality of the game at one among B passes, even without postulating support beforehand.

**Proof of existence, optimality and implementation.** The box is invariant under (10), and the sup-norm Lipschitz constant is at most \(1/q\). Iterating from any point gives a Cauchy sequence by summing the geometric bound on successive differences. Its limit is a fixed point by continuity, unique by the same bound. Positive shares give \(t_i>0\). Every feasible \(b\) is in the box by sinklessness. Choose a minimizing head \(f(i)\) at \(t\) for each row. With \(e=b-t\),
\[
 q(e_i)_+\le \theta_{i f(i)}(-e_{f(i)})_+.
\]
Summing by chosen head gives \(q\sum(e_i)_+\le\sum(-e_i)_+\). Here each head spends at most one unit of shares, even if many rows choose it. Rearrangement gives (17). The fixed point itself satisfies (16). Summing (16) at a nonempty column gives its load bound. At a source the sole load is \(t_j\le1/q\). Normalization therefore gives the stated game bound.

To compute the point, enumerate successor selections \(f\). Solve the affine equations \(t_i=c_i(1-t_{f(i)})\) with \(c_i=\theta_{if(i)}/q\). Around each directed cycle the composite slope has modulus at most \(q^{-\ell}<1\), so the scalar fixed point is rational and the trees are solved backwards. Accept precisely when all unselected inequalities hold. A minimizing selection at the actual fixed point guarantees success. The verifier proposes selections by contraction iterates and accepts only an exact affine solution satisfying all inequalities.

**Proof of (18) and the topology.** Every packing \(b\ge0,\ M^\top b\le\mathbf1\) has \(b_i\le1/q\), using an exit. It is realized in (16) by assigning at least \(qb_i/(1-b_j)\) to \(i\to j\), distributing the remaining share arbitrarily. This is possible by the load bound and \(1-b_j>0\). Conversely (16) gives a packing. Taking maxima proves (18) by (1).

Fix an optimum share point \(\phi\), write \(b=t(\phi)\), and for any starting \(\theta\) put \(t=t(\theta)\). At \(0\le u\le1\) set \(z=(1-u)t+ub\) and
\[
 \theta(u)_{ij}=
 \frac{(1-u)(1-t_j)\theta_{ij}+u(1-b_j)\phi_{ij}}{1-z_j}.         \tag{21}
\]
Every nonempty column sums to one. The vector \(z\) satisfies (16) for \(\theta(u)\) by taking the convex combination of the two endpoint inequalities. Thus
\(F(\theta(u))\ge(1-u)F(\theta)+uF(\phi)\).
The map \(t(\theta)\) is continuous, since subtracting two fixed point equations bounds its sup-norm change by \(\|\Delta\theta\|_\infty/(q-1)\). Formula (21) is continuous even on the boundary, joins every point to \(\phi\) and fixes \(\phi\). It stays inside every upper level set containing the starting point. When the start is suboptimal every \(u>0\) improves on the start. This proves both claims. The witness path uses an improving endpoint. Finding one without solving the unrestricted game remains a genuine issue.

**Proof of rigidity.** At positive tightness, a passing \(t\) has sum one by pairing, and is the unique left law \(p\). All columns bind. A source cannot bind, and a sum of \(h_j\) equal-share bounds can bind only if every summand binds. Thus every predecessor of \(j\) has mass \((1-p_j)/(qh_j)\). Conversely (19) and the positive tight equations give exactly those shares, proving the fixed point condition and passage. If B passes and \(v=1\), then \(F=1\) and \(t>0\) forces any optimal right law to equalize. Invertibility and the cofactor congruence make this law positive. Thus (20) follows. Conversely (20) gives \(M^\top t=\mathbf1\), and pairing with \(M^{-1}\mathbf1\) gives right mass one. This proves the full assertion. \(\square\)

**An exact accounting identity.** At a nonempty column the unused capacity is
\[
 1-t_j-qt(I_j)=\sum_{i\in I_j}
               \big(\theta_{ij}(1-t_j)-qt_i\big).
\]
Empty columns contribute a further \(1-t_j\) each. Conflating them with empty sums gives a false total on graphs with sources. This distinction is exercised in the small-graph replay.

## 6. The two families

Choose any \(m\ge5q+7\). In both families start with the Hamiltonian circuit
\[
 x_0,\ldots,x_{L-1},a_1,\ldots,a_m,x_0
\]
and add all \(a_i\to x_0\), counting repeated arcs once. Use the following parameters.

| Family | Spine length \(L\) | Further arcs |
|---|---:|---|
| \(D_B(q,m)\) | \(q\) | none |
| \(D_A(q,m)\) | \(2q+2\) | Each of the last \(k=2q+3\) vertices of the \(a\)-list sends to every spine vertex and to \(a_1\). |

The subscript records the successful criterion. Both graphs are simple, and both have value **strictly** below one.

**Proposition III.3.** Each family consists of strong, prime, two-sided irregular, nonnormal free graphs.

**Proof.** Strength follows from the circuit. Deleting \(a_1\) breaks every cycle, since the spine then runs into a dead end and the remaining \(a\)'s advance or enter the spine. From \(a_1\) a return using only exits to \(x_0\) takes at least \(L+1\) steps. Before using another added exit one must reach \(a_{m-k+1}\), requiring \(m-k>q\) steps. This proves freeness. The vertex \(x_0\) has indegree \(m\) and outdegree one, whereas \(a_2\) has indegree one and \(a_1\) has two exits. The diagonal Gram entries at \(x_0\) differ, proving nonnormality.

Let \(U\) be a proper nonsingleton module. If it lies entirely among the \(a\)'s, the circuit predecessor of its earliest member distinguishes that member from all later ones. This includes \(a_1\), whose circuit predecessor has just one exit. Thus \(U\) meets the spine. Single-exit spine predecessors force \(x_0\in U\). If \(a_1\notin U\), the outside vertex \(a_1\) sends to \(x_0\) and only one other vertex, \(a_2\). Hence \(U=\{x_0,a_2\}\), contradicted by \(a_3\), which sends to \(x_0\) and misses \(a_2\). Thus \(a_1\in U\). Its single-exit spine predecessor forces the whole spine. For \(i\ge2\) the only incoming neighbor of \(a_i\) is \(a_{i-1}\). Once \(a_{i-1}\) and \(x_0\) are inside, \(a_i\) cannot remain outside because it receives from the former and misses the latter. Induction gives \(U=V\), impossible. \(\square\)

## 7. Quantitative separation, including the endpoint \(q=2\)

**Theorem III.4.** For every stated \(q,m\),
\[
 \begin{array}{c|cc}
 & R_1(1) & F(\theta^{\rm eq})\\ \hline
 D_A & <1 & <1\\
 D_B & >1 & >1 .
 \end{array}                                                       \tag{22}
\]
Thus the two acceptance rules have opposite outcomes in each row. The failed A entry rules out all deployment laws, and the failed B entry rules out all packings satisfying the equal-share inequalities.

**Proof on \(D_A\).** Put one unit on each spine vertex, zero elsewhere. Originally each column receives at most one positive predecessor. After a transposition it receives at most two, and its own entry is at most one. Hence \(R_1(1)\le(2q+1)/L<1\). A positive robust law can also be obtained by mixing in a sufficiently small uniform component, since the slack is strict. On the other hand every \(a_i\) sends to \(x_0\), so \(t_{a_i}\le1/(qm)\). Each spine vertex has a successor with indegree at least \(k+1\), including \(a_1\) at the end. Therefore
\[
 F(\theta^{\rm eq})\le \frac1q+\frac{L}{q(k+1)}<1.
\]
The last inequality uses \(L<k+1\) and \(q\ge2\).

**Proof on \(D_B\).** Write \(X_i=t_{x_i}\). All fan vertices take the same price \(u=(1-X_0)/(qm)\). Indeed this candidate is at most \(1/(qm)\), whereas the share via \(a_{i+1}\) is at least \((1-1/q)/q>1/(qm)\). For the spine,
\(qX_i+X_{i+1}=1\) with \(X_q=u\). Summing these \(q\) equations and \(qmu+X_0=1\) gives exactly
\[
                  g F=g+(m-1)u>g .                                \tag{23}
\]
In particular the last term comes from the mass of all the competing tails.

For A suppose a law works. Let \(b=\max_i p_{x_i},\ T=\sum_i p_{a_i},\ c=\min_i p_{a_i}\le T/m\). Swap a maximizing spine position with a minimizing fan position and inspect column \(x_0\). When the former is \(x_0\), its new diagonal is \(c\). Otherwise the diagonal is unchanged. In either case \(q(T+b-c)\le1\). It follows that
\[
 1\le T+qb\le1-(q-1-q/m)T .
\]
Hence \(T=0\), so every spine mass equals \(1/q\). The original column \(x_1\) is overloaded. Compactness yields strict failure.

For an independent strict witness average the \(qm\) swapped \(x_0\) columns over all spine-to-fan swaps. The coefficient on \(x_0\) is \(1+(q-1)/q\), on every other spine vertex one, and on each fan vertex \(q-(q-1/q)/m\). Reserve weight \(\epsilon=1/(4q^2)\) for each of the \(q-1\) ordinary columns \(x_2,\ldots,x_{q-1},a_1\), scaling the average by \(1-(q-1)\epsilon\). The sum of these ordinary columns is at least \(q\) on each noninitial spine vertex. The other old coefficients were at least \(3/2\) and the scaling is at least \(7/8\), so every coefficient is now strictly above one. This is an explicit dual obstruction to the robust LP. \(\square\)

## 8. Scope of the strict comparisons

These obstructions hold on **both** families for every permitted \(m,q\).

* Uniform duals fail at \(x_0\), since \(1+qm>L+m\). More strongly, no unnormalized law with all entries in \([1,2]\) works there. Canceling the diagonal gives excess at least \((q-1)m-2(L-1)>0\). This excludes both #80 Thm C1 pointed-character tests at their mandatory \(s=1\) endpoint, for every character permitted there.
* At \(x_0\), the predecessor \(a_2\) has \(I(a_2)=\{a_1\}\subset I(x_0)\). In #34 Thm 6 it has no rank-two extension, yet every rank-one copy must be used. This excludes every strictly positive rational capacity choice. The same obstruction kills #101 Thm 6.1 B even with variable continuation mass. The forward test F there fails at \(a_{m-1}\to a_m\), because \(O(a_m)\subseteq O(a_{m-1})\). Each named branch must send positive mass beyond the reserved set.
* For #46 Thm 4 weak diagonal accretivity, positive diagonal weights \(d_i\) would have \(d_j\ge(q/2)^2d_i\) on arcs by two-point minors. This fails around a cycle for \(q>2\). At two, strength forces constant weights, and the normalized PSD Gram vectors of unit length coincide along every arc. The missing pair \(a_1,a_3\) then contradicts their zero inner product. This excludes the full diagonal-metric test. Other numerical-range techniques remain possible.
* For comparison, the in-flight #100 W.1 rule first freezes \(x_0\) and all fan vertices of \(D_B\) at \(1/(1+qm)\). For \(q\ge3\) every other row belongs to a still-live consecutive pair, freezing all of them at \(1/g\). Its sum \((m+1)/(1+qm)+(q-1)/g\) is less than one. At two the remaining price is \((1-1/(1+2m))/2\), giving total exactly one. Formula (23) is strict even there.

These examples have minimum outdegree one and a feedback vertex. Their purpose is logical independence in the requested structural class. They are already accessible to other methods, for example the feedback-vertex argument of #69 §6.3. They are not proposed models of a least counterexample.


# Part IV · Priorities and a stopping rule

## 9. Ranking the nine investigations

Scores run from 1 to 5. **L** measures how much of a least counterexample the next success would reach. **F** measures how conclusively a single finite witness can end that specific experiment. **N** measures the distance of the next step from results in the archive through the snapshot. These are judgments about research effort. They are neither probabilities nor a sum used as a ranking formula. In particular a statement equivalent to CH can have very high leverage and a poor short-term test. The two leads selected for the full, directly comparable certificate theorems were B1 and A1, the strongest pair for constructing and distinguishing explicit laws. For a new attempt at a *global* bound, I would start with the matrix route.

| Priority | Investigation | L | F | N | Next result worth recording |
|---:|---|---:|---:|---:|---|
| 1 | #99 and #102, unrestricted Gate 2 | 5 | 5 | 3 | A proof at arbitrary penalty rank or a free graph with a strict doubly nonnegative separator after **all** rows are allowed. |
| 2 | B3, junction vectors | 4 | 5 | 5 | Settle diameter four with short forward support. The first forced zero has already been isolated. |
| 3 | #83 and #93, the centered inverse | 5 | 4 | 3 | Eliminate a whole exchange component by simultaneous signs, or force a skew congruence obstruction without bounding the exceptional support size. |
| 4 | B1, allocation of incoming capacity | 4 | 5 | 5 | Resolve the positive equal-share rigidity test, then locate an improving endpoint from short-return exclusion alone. |
| 5 | #98, paired strip gains | 5 | 2 | 3 | An inequality on the joint distribution of the two gains stable under inserting arbitrary children at arbitrarily small scale. |
| 6 | B2, missing patterns and tail assignment | 3 | 5 | 4 | Find or exclude a positive prime realization with no private head pair. Any proof should certify a support before trying induction. |
| 7 | A1, uncertain labels | 2 | 5 | 5 | Test the last disjoint-row count below the unconditional guarantee, with the two antichain constraints enforced. |
| 8 | A2, erasures | 3 | 5 | 3 | Turn a minimal bilateral stopping cycle into a module, or realize one with a partial external contact at positive equality. |
| 9 | A3, cyclic service | 2 | 5 | 4 | Decide whether a different permutation of a tower can lower the maximal excursion. A faster traversal alone has no implication for new graph classes. |

For the **next closure attempt** the new-lead order is **B3, B1, B2, A1, A2, A3**. For **constructive certificate development** I rank **B1, A1, B3, B2, A2, A3**. The first two output a law on the original graph and admit exact rigidity tests and converse obstructions. B3 first produces a quadratic inequality. The last three need either additional hypotheses on equality or an existing feasibility witness. The principal risk of B3 is that most digraphs admit no useful junction labeling. B1 has the widest exact domain, but the optimizer in (18) can cost as much information as the desired law. B2 has a structural hypothesis that survives vertex restriction, yet VC dimension two on both sides is a substantial restriction. A1 can fail even on a graph with a strict ordinary certificate. A2 reaches the modular obstruction only on a particular cycle, and A3 studies an ordering problem after feasibility. These limitations explain the ordering.

The top three existing routes each preserve a different dependency. Gate 2 retains compatibility between **all** row choices through one matrix. The inverse route retains all signs in a single pair of label systems. The strips retain an essential infimum at the **same** continuum coordinate. The orbit approach of #84 is compelling within an actual few-orbit class, but an arbitrary number of orbits with the advertised symmetry still encodes the original problem. The linkage and continuation methods of #101 have a local obstruction from nested incidences, illustrated in §8. Those examples alone do not disqualify continuation at a minimum failure, where inclusions may already be forbidden. I would promote that route if one can derive the needed simultaneous avoidance capacities from minimality.

## 10. One precise missing exclusion

It is useful to choose a target with no relaxation gap. Let \(N=M-J\). The single missing assertion can be written
\[
 \boxed{\text{There is no free }D\text{ for which }N\text{ is invertible and }N^{-1}
                  \text{ is entrywise nonnegative.}}              \tag{24}
\]
This is the inverse obstruction of the earlier strikes, restated here to specify exactly how much the new work leaves open. The universal quantifier is essential. For instance, adjoining an isolated vertex to a hypothetical failure preserves it as an induced subgraph but creates a nonpositive row of the centered matrix.

**Equivalence.** If such an inverse exists, \(N^{-1}\mathbf1\) is positive since every row is nonzero and nonnegative. Normalize it to obtain a strict primal. Conversely, given any strict failure, take an induced subgraph minimal among failures and let \(x\) be a law with \(Nx>0\). Every such law is positive, since restriction to its support preserves the strict inequalities on the support. If \(Nz\ge0\) and \(z\) has a negative entry, move from \(x\) along \(z\) to the first zero coordinate. The resulting vector is nonnegative with strictly positive image, hence nonzero and normalizable, a contradiction. Thus \(Nz\ge0\) implies \(z\ge0\). Apply this to both signs of a kernel vector and then to the inverse columns. This proves (24) equivalent to weighted CH at each cutoff. The same argument gives the two positive equalizer laws used in B2, by normalizing \(N^{-1}\mathbf1\) and \(N^{-\top}\mathbf1\). The normalizing sums coincide.

For clarity this equivalence also reaches the literal degree statement. Approximate a strict law by a positive rational one, clear denominators and obtain positive integers \(a_i\) with \(a_i+q\sum_{i\to j}a_j\ge A_0+1,\ A_0=\sum_i a_i\). Substitute \(I(qL a_i+1,L a_i)\) at \(i\). The new order is \(qLA_0+n\) and every outdegree is at least \(L(A_0+1)\), using internal neighbors and complete joins. Choosing \(qL\ge n\) violates literal CH on a free graph. The other direction follows from the uniform input. No regularity of a minimum failure was used.

**What would actually block (24)?** On every proposed minimum graph one must force either singularity or some \(z\) with a negative coordinate and \(Nz\ge0\). Nonnegative row and column sums of an inverse cannot certify entrywise nonnegativity. Conversely detecting a negative inverse entry on one graph eliminates that candidate for the minimum, without certifying every supergraph. This is the sign issue that (1) and the joint marginal collision expose. A proof of Gate 2 would suffice to preclude (24), but a failure of Gate 2 would not establish (24)'s negation.

### 10.1. Three experiments with explicit exit conditions

1. **Matrix experiment.** Start with the four cycles in the B3 test. For each prospective obstruction record both minima, over the forward set and over the entire row set. A strict separator only for the first ends that support restriction. For the second, verify the Gram factor or rational PSD elimination and every minimizing row before discarding the gate. If the first graph passes, seek vectors for an arbitrary connected diameter-four junction with the necessary zero inner products. A construction depending on a fixed list of petal counts is not the desired result.
2. **Sign experiment.** At a regular blank keep the sorted violation in (4) for each extreme direction, with the *attaining set of heads* recorded. Use the dispersion inequality only on jointly legal changes at a maximizing graph. On a zero-diagonal candidate use the constant-image test on the actual two-sided exceptional support. The desired output in either branch is an explicit signed witness or a general structure theorem on the surviving masks. A list of degrees without a realizable assignment is insufficient. This leaves the specific low-alphabet and small-support work to #97 and #103.
3. **Allocation experiment.** Given a subunit \(t\) from B1, an improving packing can be specified by a direction \(u\) with \(\sum u_i>0\), \(u_i\ge0\) at zeros of \(t\), and \((M^\top u)_j\le0\) on all tight columns. These linear tests are necessary by subtraction and sufficient by taking a small positive step on the finitely many slack constraints. Lift that step to shares as in (18), then use (21). A theorem producing such a direction for **every** subunit fixed point on every sinkless free graph would settle CH, since a maximal packing occurs as a fixed point. Merely proving continuous ascent given a better point would repeat Seed 2. The next test is to exploit the named tight columns to produce the direction without assuming the better point.

The continuum route has a separate immediate rejection test. Apply any proposed loss estimate to the slot substitutions below (5) before taking a limit. Their two oscillations must cancel at each common coordinate. Any predicted positive cost attached only to their separate sizes must survive this identity for arbitrary children. Universal inequalities that force the child problem as an unproved premise have not progressed beyond #98.


## 11. Exact replay and limits of the evidence

Run from the repository root.

```bash
/usr/bin/time -v env OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg104_strategic_datg_lead_generation_and_next_frontiers_allq/verify_astra_datg104.py
```

The [verifier](./verify_astra_datg104.py) uses the standard library, rational elimination, a packing simplex with independent primal and dual checks, and exact policy validation. It rejects disabled assertions, floating-point and complex literals, and true-division syntax. Rational quotients use `Fraction`. No dossier, network, numerical solver or precomputed witness file is loaded. The recorded GNU time run exited **0**, with **0 warnings**, **14.65 s** elapsed and **24,640 KiB** peak resident memory. The deliverable directory contained no `__pycache__` or bytecode after the run.

| Replay | Domain and checks |
|---|---|
| Blind observations | \(2\le q\le8\), four primary pairs per cutoff, 56 exact games. R and U use scaled witnesses, E uses exact simplex after the deletion, and P uses both affine solutions with \(t=2,L=24\). All 495 four-sets on 12 sites and both 24-element classes are checked. Seven additional #68 pairs verify the joint signed-vector collision with a strict dual on the switched graph. |
| Strike controls | 467 modular inverse diagonal checks, 168 off-root signed directions on regular interval fillings, 104 convolution identities and 112 paired strip samples. The last check uses a cyclic child on equal cells and verifies the rescaled identity pointwise at rational coordinates. |
| Canonical graphs | 40 intervals with \(2\le q\le9,\ 1\le d\le5\). Twenty towers through depth two throughout and depth three for \(q\le5\). The script evaluates the displayed words and laws, the visibility mask and the stopping witnesses. It checks minimum stopping sizes by enumeration up to order 16, 121 gap coefficients up to order 11, and 11 tower leading coefficients through order 25. |
| Recovery | 8,472 erasure sets with two opposite pivot orders compared against all contained stopping subsets. Independently 8,472 exact support weights are recovered by the missing-pattern recurrence and Boolean inversion. There are 1,200 triple inversions including seven- and eight-pattern controls. |
| Unequal children | Six positive nonuniform substitutions, \(2\le q\le7\), with 192 prefixes. Both ordinary fixed tests fail on these tight graphs. Proportional shares attain one. There are 36 interpolation samples, six boundary allocations with zero shares and 18 rational trials of the first-order witness with a quadratic error check. |
| Junctions | \(2\le q\le12\), 55 cycle and parallel-arc certificates including missing matchings, 11 further certificates with terminal paths, source splitting and isolated arcs, and 11 diameter-four controls. PSD follows from the displayed vectors. Every matrix inequality is tested entrywise after doubling. |
| Rigidity | Every labeled sinkless oriented four-vertex graph at every possible free cutoff, 128 graph–cutoff pairs. Independent ordinary and robust LPs test the equality boundaries. The robust game includes the identity and every swapped column. This is a finite control, with no small-cutoff hypothesis in the theorems. |
| Separations | For every \(2\le q\le12\) use \(m=5q+7,5q+8,6q+11\) in both families. All 33 A-only and 33 B-only instances pass the strict comparisons. The program checks shortest returns, strength, both degree lists, a diagonal commutator witness, the older obstructions and the explicit adverse mixture. In total it checks 132,396 pair closures across the separation and interval panels, 132,002 direct swaps across panels and 314 exact share policies. |

For the module check, start from two vertices and repeatedly include every exterior vertex that distinguishes two current members in either direction. Every module containing the starting pair must include all forced vertices. Conversely a closed set is a module. Hence reaching the entire graph from every pair is equivalent to primality. This independent algorithm uses no special feature of the proof in §6.

The finite run is evidence for the calculations and catches endpoint errors. The proofs supply the infinite families and all-cutoff quantifiers. The archive taxonomy and the negative-control table cite the earlier theorems under their own hypotheses. The run does not reverify all 95 papers, all historical counterexamples or any Lean build. No search result is being used to certify a conjecture, an unrestricted Gate 2 decomposition, or (24).

