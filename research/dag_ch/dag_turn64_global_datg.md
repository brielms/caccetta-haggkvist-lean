# Turn 64 · A strict regular mutation and the price of repairing it

**KILLED · Survivor B.** A two-dimensional orientation with equal row and column scores has
\[
 a=\frac{13031827}{39087808},\qquad 3a-1=\frac{7673}{39087808},
 \qquad \mathcal C=-\frac{2266006771558411}{116641739608730994176000}.
\]
Thus even the *unclipped cubic itself* is negative. The example has 992 weighted sites. The same strict failure holds on a **prime soft gap on 1,984 sites**, and on **uniform prime binary gaps** with either diagonal convention. One can even saturate every active off-diagonal vector box in the binary examples. These are exact constructions.

**PROVED · What repairs this mutation.** Only 192 old unordered triangle types need nonzero multipliers, including on the prime lifts. The resulting bound for every row-feasible vector has surplus greater than \(2\cdot10^{-7}\). On the same gaps every equalized scalar orientation satisfies the full real-axis inequality and every integer cutoff. The proof uses a joint cubic and quartic estimate. A separate star formula pays for gap triangles on prime products with no triangle cuts.

**OPEN · Unrestricted coffee-drop.** The mutation violates forward triangle cuts. I have neither a strict counterexample to Survivor A nor a proof of its universal sign. The scalar conjecture, unrestricted CH(3) and the unrestricted all-cutoff claim remain open. The second part below gives finite joint score and weight tests, including a transfer obstruction for rows without tight gaps.

**PROVED · Scope and conventions.** Each status label covers the statement and reasoning that follow it. The [exact lab](dag_turn64_global_datg_lab.py) checks the finite arithmetic from the formulas. The two main inputs from [Turn 63](dag_turn63_global_datg.md) are its equations (4) and (12a). I rederive the formulas used in the mutation. The starting rook is from [Neon Round 5, Theorem 3](neon_fredholm/neon_fredholm_round5_report.md). The survivor names refer to [Neon Round 6](neon_fredholm/neon_fredholm_round6_report.md).

## 1. PROVED · Quadratic conventions

Use a probability \(x>0\), \(X=\operatorname{diag}x\), symmetric \(0\le G\le J\) entrywise, \(W=J-G\), \(d=Gx\), \(g=x^Td=1-2a\), \(h=3a-1\). Let \(u_{ij}=-u_{ji}\) have norm at most one, zero on missing edges and on the diagonal. Set \(U_{ij}=W_{ij}u_{ij}\). Define
\[
 r_i=\sum_j x_j U_{ij},\qquad
 L_{ijk}=W_{ij}W_{jk}W_{ki}
    +\sum_{\rm cyc} W_{ij}\langle U_{jk},U_{ki}\rangle,\qquad
 \mathcal C=\mathbb E L/4,\quad D=\mathcal C-h_+^2 .                 \tag{1}
\]
All sampled positions are independent with law \(x\) unless conditioned. Row feasibility means \(r_i=(d_i-g)c\) for one unit vector \(c\). In the regular case \(d_i=g\), this is just \(r=0\). In the scalar case \(C=(W+U)/2,\ Cx=a\mathbf1,\ M=CX,\ T_j=\operatorname{tr}M^j,\ \mathcal C=2T_3\). A half diagonal has \(G_{ii}=0\), a zero diagonal \(G_{ii}=1\).

The objective \(D\) on the row subspace is Budget minus the quadratic gain of Turn 63 §1. The cut multiplier convention here subtracts \(\mathbb E\theta_{ijk} L_{ijk}/4\) for symmetric \(\theta\ge0\) vanishing on repetitions. Box prices multiply \(1-\|u_{ij}\|^2\) once per unordered edge. A sum of nonnegative constants, squares and such boxes after the subtraction certifies Turn 63 (6). In particular a negative feasible \(D\) with no cuts rules out *every* choice of box prices there.

## 2. KILLED · The doubly regular inequality without cuts

### 2.1. PROVED · A composition preserving both row laws

Use two finite doubly regular vector inputs \(A,B\), with scores \(a_A,a_B\) and cubics \(c_A,c_B\). Take two copies of each indexed by signs \(+,-\). Opposite copies of the same input have \(W=0\) between them. Across \(A_\sigma,B_\tau\) put \(W=1,\ U_{A_\sigma B_\tau}=\sigma\tau e\) with fixed unit \(e\), and use skew reversal. Keep the old data in each copy. Write
\[
 b_i=\frac1{1-a_i},\quad s=b_A+b_B,\qquad
 u=\frac{b_A}{2s},\quad v=\frac{b_B}{2s}.
\]
Give each \(A\) copy mass \(u\) and each \(B\) copy mass \(v\). Denote this operation by \(\Phi(A,B)\).

The two external skew sums cancel at each vertex. The scores agree because \(u(1-a_A)=v(1-a_B)\). Every triple on three distinct copies includes a gap. For two positions in one copy and one in another, the two cross vectors in cyclic order are opposite unit vectors whenever the join is active. Their dot product cancels the constant and their sum cancels the two remaining dot products. Consequently
\[
 \boxed{\quad a'=u a_A+v=v a_B+u,\quad
 c'=2u^3 c_A+2v^3 c_B,\quad
 b'=\frac{2s}{1+s},\quad e'=\frac{2(e_A+e_B)}{(1+s)^3}\quad}        \tag{2}
\]
where \(e_i=b_i^3c_i\). In particular \(b'-3/2=(s-3)/(2(1+s))\). This gives separate exact recurrences for the signed score offset and cubic cost. It allows a negative cost to persist through a change of sign of the offset.

### 2.2. PROVED · Seeds and exact arithmetic

On the rook \(R\) use \((i,j)\in\{0,1,2,3\}\times\mathbb Z/3\) with uniform masses. Gaps join distinct sites sharing a coordinate. Use a half diagonal. Color a pair of distinct first coordinates by their bitwise exclusive-or \(1,2,3\). Take three unit vectors \(v_1,v_2,v_3\) with pairwise dot product \(-1/2\) in the plane. On active distinct pairs set
\[
 U_{(i,j),(k,l)}=v_{i\mathbin{\rm xor} k}
       \begin{cases}+1&l-j=1\bmod 3,\\-1&l-j=-1\bmod 3.\end{cases}
\]
Each color cancels in every row. The active row mass is \(7/12\). Each active distinct triangle uses all three colors with equal cyclic signs, so \(L=-1/2\). There are \(\binom43\,3!=24\) unordered such triangles. Two-site terms vanish by unit length. Thus
\[
 a_R=7/24,\qquad c_R=\frac1{4\cdot12^2}-\frac{6\cdot24}{8\cdot12^3}
      =-5/576,\qquad e_R=-120/4913 .
\]

Begin \(S_1\) with a single half diagonal. Set \(S_{4n}=\Phi(S_n,S_n)\). Equation (2) gives equal masses, \(a_{S_n}=(2n+1)/(6n)\) and \(c_{S_n}=1/(4n^2)\). All vector entries stay in the original plane. Now use three **unequal** compositions.

| Input | Sites | Score | \(\mathcal C\) |
|---|---:|---:|---:|
| \(A_1=\Phi(R,S_{16})\) | 56 | \(691/2096\) | \(-119263/575511296\) |
| \(A_2=\Phi(A_1,S_{64})\) | 240 | \(9543/28640\) | \(-408434791/91765424000000\) |
| \(A_3=\Phi(A_2,S_{256})\) | 992 | \(13031827/39087808\) | \(-2266006771558411/116641739608730994176000\) |

Write \(a_*,c_*,h_*\) for the last score, cubic and offset. With \(N=195439040\), the four leaf populations and their individual masses times \(N\) are
\[
        (96,243474),\quad(128,197098),\quad(256,191642),\quad(512,190970).
                                                                    \tag{3}
\]
The first population is eight rooks. Put
\[
 E_*=\frac14\sum_{\text{old leaves }i}x_i^3
     =\frac{30208330018367543}{116641739608730994176000}.
\]
In particular \(c_*<-19\cdot10^{-9}\), \(E_*-h_*^2>22\cdot10^{-8}\) and
\(E_*-c_*=192\cdot(3/4)(243474/N)^3\). These identities quantify all the negative distinct-triple contributions.

### 2.3. PROVED · A small prime soft version

Here a module is a set whose members have identical gaps to each fixed outside vertex. Prime means no module of size between two and the order minus one. Duplicate each old leaf into two copies of masses \(x_i/2\) indexed by \(\sigma=\pm1\). Pull back the old data \(G^0,W^0,U^0\). Put \(s_i=1/(1-x_i)\), and number the unordered pairs of distinct old leaves from 1 to \(\binom{992}2\) in lexicographic order, with numbers \(k_{ij}=k_{ji}\). Define \(H\) to have zero diagonal and on distinct copies put
\[
 H_{i\sigma,j\tau}=\tfrac14(s_i+s_j+\sigma\tau k_{ij}/10^{13}),
                 \qquad k_{ii}=0 .
\]
All off-diagonal entries lie strictly between zero and one. The perturbations cancel in each weighted row. Removing the diagonal leaves row sum
\(g_H=(1+\sum x_i s_i)/4\), since \((1-x_i)s_i=1\). The distinct levels \(s_i\) differ by more than \(3\cdot10^{-6}\), and \(k_{ij}/10^{13}<10^{-7}\). Thus in each row all off-diagonal entries are distinct, including the unperturbed entry to its own partner.

Take \(\epsilon=10^{-12}\) and set
\[
 G'=(1-\epsilon)G^0+\epsilon H,\qquad U'=(1-\epsilon)U^0 .          \tag{4}
\]
These data obey all boxes and both row laws, with \(a'=(1-(1-\epsilon)g_*-\epsilon g_H)/2\), \(g_*=1-2a_*\). Distinct old gap levels remain separated and each level is split into distinct entries in every row. Any outside row now distinguishes any two members of a proposed proper module. Every factor in (1) has norm at most one and changes by at most \(\epsilon\). Telescoping each product gives \(|\mathcal C'-c_*|\le3\epsilon\). The score is strictly supercritical and the cubic is negative.

### 2.4. PROVED · Uniform prime binary versions, including unit boxes

First realize (3) by \(N\) uniform sites via identical copies. The resulting binary gap \(G^0\) has constant ordinary degree \(d=N g_*=65120770\). Use \(p=6\cdot10^{11}\) layers, each consisting of these \(N\) sites. Partition layer labels into consecutive triples. Initially pull back \(G^0\) independently of layer. Make the following changes.

1. Within each layer complement the gaps between distinct sites.
2. In each fiber over one site join the three copies in each layer triple by gaps.
3. Put \(G'_{vv}=\delta\), with \(\delta=0\) or \(1\).

The new gap row count including the diagonal is
\[
        d'=p d+(N-1-2d)+2+\delta,\qquad
        a'=\tfrac12(1-d'/(Np)).                                  \tag{5}
\]
Each row changes on at most \(\zeta=2/p\) of the total mass. Both scores satisfy \(3a'>1\). There are gap triangles inside every layer triple of a fiber.

**PROVED · Primeness.** Suppose a module contains \((i,r),(j,s)\) with distinct old gap rows. Choose a column \(k\) on which those rows differ. All layers of fiber \(k\) except possibly the two triples containing \(r,s\) must be in the module, since they distinguish the pair. Two members of fiber \(k\) in distinct layers \(t,t'\) force every \((l,t)\) with \(l\ne k\) into the module by the complementation rule. For any \((l,w)\) still outside, choose one of the at least \(p-6\) full layers outside the triple of \(w\). Its entries as seen from \((l,w)\) are the old row \(l\), which contains both zero and one. Thus the module is the whole graph.

Otherwise all projected sites belong to one class of identical old rows. This class is independent in the old gap and is proper since \(d>0\). Two different layer labels are distinguished by a site outside the class in the first of those layers. Two different sites in the same layer are distinguished by a copy of the first in a different layer of its triple. The latter distinguisher would force different layer labels into the module. This proves primeness in both diagonal conventions.

**PROVED · Strict witness.** Retain the pulled-back \(U^0\) on surviving edges and put zero on all newly active edges. At every row the removed same-layer sum is zero, and the other removed entries were zero. Thus \(r'=0\). A changed ordered triple must contain a changed pair, of probability at most \(3\zeta\) by the union bound. At least one of its old or new \(L\)'s vanishes and \(|L/4|\le1\). Hence
\[
                 \mathcal C'\le c_*+3\zeta<0 .                   \tag{6}
\]

For the version with unit boxes, the only active distinct pairs still at zero are within old leaves or newly opened old gaps. Within a leaf of multiplicity \(m\) from (3) the surviving graph has degree \(mp-1-(m-1)-2\), even. Newly opened gaps form a separate graph of even degree \(d\) in each layer. Orient each graph with equal indegrees and outdegrees by following Euler tours in its nontrivial components. Assign a fixed unit vector with these signs. Balance is preserved. To compare cubics, on the original pullback put the new within-leaf signs on the surviving within-leaf edges and zero on the rest of that leaf. This reference still has cubic \(c_*\). Indeed every leaf has internal skew row zero and \(W=1\), hence conditional cubic \(1/4\) by direct expansion. Triples with two positions in that leaf and a third elsewhere have opposite external cyclic vectors of unit norm or a missing edge. All other old terms are unchanged. The same changed-pair estimate proves (6) for the saturated version. In particular the failure persists under either interpretation of the off-diagonal boxes.

## 3. PROVED · Spatial cuts on the prime mutations

### 3.1. PROVED · A row-free comparison robust to changes of support

On any reference kernel put \(\mathcal A=\mathcal C+(3/4)\mathbb E\|r\|^2\). Suppose it is partitioned into cells with constant binary gaps across cells. Write \(p_i\) for masses, \(V_u=\sum_{v\notin i}x_vU_{uv}\) for \(u\in i\), and
\[
 L_i^{\rm ext}=\mathbb E_{u,w\mid i}\sum_{v\notin i}x_v W_{uw}
     (W_{uv}W_{wv}-\langle U_{uv},U_{wv}\rangle).
\]
Then, with conditional internal \(\mathcal A_i\),
\[
 \mathcal A=\mathcal C_{\rm sep}+\sum_i
 \left[p_i^3\mathcal A_i+\tfrac34p_i^2 L_i^{\rm ext}
             +\tfrac34 p_i\mathbb E_{u\mid i}\|V_u\|^2\right].       \tag{7}
\]
Indeed two-inside triples contribute the displayed \(L_i^{\rm ext}\) term and
\(-3p_i^2\mathbb E_{u\mid i}\langle r_{i,u},V_u\rangle/2\). The latter cancels against the cross term of the row square. The separated term uses three different cells. This proves (7) without an internal row condition. The mixed brackets split by
\[
  1\pm\langle f,g\rangle
    =\tfrac12(\|f\pm g\|^2+1-\|f\|^2+1-\|g\|^2).                 \tag{8}
\]

In the old tree every separated term vanishes at a composition node. At a rook node the only separated terms are its 24 active types. A leaf with \(W=1\) satisfies \(\mathcal A_i=1/4\), by summing (1) before imposing rows. Thus for arbitrary splittings and arbitrary reference orientations
\[
    \mathcal A^0\ \ge\ E_*+
       \tfrac14\mathbb E\,\mathbf1_{\mathcal R} L^0,               \tag{9}
\]
where \(\mathcal R\) denotes the 192 distinct rook types, in all orders. All omitted terms are explicit boxes and squares.

For an arbitrary feasible orientation on a new gap, use its normalized \(u'\) on the old support, zero if the new edge is absent, and set \(U^0=W^0u'\). Write \(e_{ij}=|W'_{ij}-W^0_{ij}|\), \(\eta=\max_i\sum_j x_j e_{ij}\). We have \(\eta\le\epsilon\) in (4) and \(\eta\le\zeta\) in (5). Since \(r'=0\),
\(\mathbb E\|r^0\|^2\le\eta^2\), by weighted Cauchy and boxes. The normalized bracket \(B_{ijk}=1+\sum_{\rm cyc}\langle u'_{jk},u'_{ki}\rangle\) is common to the two comparisons, with zero assigned to missing spokes. Write \(w'=W'_{ij}W'_{jk}W'_{ki}\), and similarly \(w^0\). Then \(|w'-w^0|\le e_{ij}+e_{jk}+e_{ki}\) and \(|B|\le4\).

Use the local multiplier
\[
 \boxed{\quad \theta_{ijk}=\mathbf1_{\mathcal R}\,
               \mathbf1_{\{w'>0\}}/w' \quad}                     \tag{10}
\]
with zero at \(w'=0\). In (5) these are just zero or one. On surviving rook triples the subtracted contribution is precisely the old normalized bracket divided by four. If an old rook triple disappears, one vector is zero and \(B\ge0\) by (8). Keeping that nonnegative term in (9) and bounding the comparison error yields
\[
 \boxed{\quad D'-\mathbb E\theta L'/4\ \ge\
          E_*-(3a'-1)^2-3\eta-\tfrac34\eta^2>2\cdot10^{-7}.\quad} \tag{11}
\]
This also covers the unperturbed tree.

**PROVED · Box coefficients in (6) of Turn 63.** The following occurrence rule specifies \(\lambda\) without any optimization. Expand (7) over the tree with each node weighted by the cube of its absolute mass. For each term \(b(1\pm\langle f,g\rangle)\) add \(b/2\) to each of its two unordered active spokes, including multiplicities. Treat a zero spoke as a constant. Use this same rule for a vanished rook term and for the comparison error, writing \(4\pm B=(1\pm1)+\sum_{\rm cyc}(1\pm\langle f,g\rangle)\) with coefficient \(|w'-w^0|/4\) times the ordered sampling weight and the sign of \(w'-w^0\). For the row comparison add \(3x_i\eta_i x_j e_{ij}/4\) to spoke \(ij\) for each ordered occurrence, \(\eta_i=\sum_jx_j e_{ij}\). Indeed
\(\eta_i^2-\|\sum_j x_j(W^0_{ij}-W'_{ij})u'_{ij}\|^2\)
is the boxes with these weights before the \(3x_i/4\) factor, plus a weighted variance of signed vectors. All residual constants in (11) are nonnegative. This gives a quadratic identity on the row subspace, so the claim is stronger than just checking the mutated orientation.

### 3.2. KILLED · Ignoring the old rook triples or using a uniform multiplier

In the unsaturated binary witness, newly active edges have vector zero. Every new active triple involving one of them passes all four signed triangle tests by (8). All unchanged non-rook triples also pass the forward cuts, by the construction in §2. On each surviving active rook triple \(L=-1/2\). Thus any certificate on this prime gap must satisfy
\[
 \sum_{\{i,j,k\}\,\text{surviving rook}} 6x_i x_j x_k\theta_{ijk}
     \ \ge\ 8\big((3a'-1)^2-c_*-3\zeta\big)>0.                    \tag{12}
\]
Evaluate the proposed certificate at this vector and discard the nonnegative cut contributions elsewhere. In particular *all* non-rook forward cuts together are insufficient. For any constant multiplier between zero and one, the residual at the same vector interpolates between the negative defect and the repeated-index contribution minus \(h'^2\). The latter is negative since the probability of a repeated index is at most \(3/(Np)<h'^2\). For a constant multiplier above one, evaluate instead at the zero orientation, where all distinct-triple terms are nonnegative and the same repetition bound applies. This rules out every uniform multiplier on the prime binary examples.

### 3.3. PROVED · Exact cost of the cuts and both optima on the reference

On a normalized active triangle with cyclic vectors \(f,g,k\),
\[
 B+\tfrac12=\tfrac12\|f+g+k\|^2+
         \tfrac12\sum_{w\in\{f,g,k\}\ {\rm with\ multiplicity}}(1-\|w\|^2).
\]
Apply this in (9) to a fraction \(1-\gamma\) of every rook term, \(0\le\gamma\le1\). Use (10) with numerator multiplied by \(\gamma\). Denoting the full multiplier in (10) by \(\theta^*\), we get
\[
 D'-\mathbb E\gamma\theta^* L'/4
 \ \ge\ c_*+\gamma(E_*-c_*)-(3a'-1)^2-3\eta-\tfrac34\eta^2 .     \tag{12a}
\]
The missing rook terms are still nonnegative in the fraction \(\gamma\). In the fraction \(1-\gamma\) use the displayed square even on a vanished term. Add half the coefficient of each such normalized bracket to each active spoke's box price. This completes the SOS specification for the interpolated certificate.

For \(A_3\) and all its splittings the Pauli orientation attains (12a) for **every** \(\gamma\). Thus the exact minimum of \(\mathcal C\) without cuts is \(c_*\). With cuts it is \(E_*\). For attainment of the latter replace the three rook colors by signs \(+,+,-\) times one unit vector. Rows still cancel and every rook bracket becomes zero. All mixed brackets on joins still vanish. Pull back these orientations on splitting, with zero skew within each leaf.

Measure total price by \(\sum_{i<j<k}6x_i x_j x_k\theta_{ijk}\). On the reference the least total price certifying \(D\ge0\) over **arbitrary** nonnegative triangle multipliers is \(8(h_*^2-c_*)\). The lower bound follows by the witness as in (12) with zero error. Equality follows from (12a) and the full rook price \(8(E_*-c_*)\), at
\[
                 \gamma_*=\frac{h_*^2-c_*}{E_*-c_*}
                         =\frac{1126786259050631}{5412389464987659}.
\]
For the prime binary examples replace the numerator by
\((3a'-1)^2-c_*+3\zeta+3\zeta^2/4\). The resulting fraction is less than \(209/1000\). The total full price on surviving triples is at most the old full price. Consequently this explicit feasible price exceeds the lower bound (12) by at most \(48\zeta+6\zeta^2<1.61\cdot10^{-10}\). The same weight \(209/1000\) on all surviving rook triples also suffices, with zero elsewhere.

**BARRIER · Survivor A.** The witness is separated by (10). The primeness proof destroys exact modules, but the graph remains close in weighted row distance to the original tree. Equation (11) is a general comparison method for such perturbations. It does not assert a comparable reference tree for an arbitrary prime kernel.

## 4. PROVED · A direct star formula on non-modular gaps

Write \(\sigma^2=\mathbb E(d_i-g)^2\), \(Z=\mathbb E G_{ij}G_{jk}G_{ki}\). By expanding (1), the constant is \((1-3g+3\mathbb E d_i^2-Z)/4\). The variable part is \(-3\mathbb E W_{ij}\langle U_{\ell i},U_{\ell j}\rangle/4\). Split \(W_{ij}=1-G_{ij}\) and impose rows to obtain
\[
 D=h^2-h_+^2+\tfrac32\sigma^2-Z+
 \tfrac34\sum_\ell x_\ell\sum_{ij}G_{ij}p_i p_j
             (1+\langle u_{\ell i},u_{\ell j}\rangle),
 \qquad p_i=x_i W_{\ell i}.                                      \tag{13}
\]
The \(p_i\)'s in this section depend on the pivot. For each pivot choose nonnegative weights \(\alpha_{\ell Q}\) on subsets of its active spokes with
\(\sum_{Q\supseteq\{i,j\}}\alpha_{\ell Q}\le G_{ij}\) for \(i\ne j\). In a binary graph take cliques in the induced gap graph on the spokes. The certificate is
\[
 \boxed{\quad D\ge h^2-h_+^2+\tfrac32\sigma^2-Z+
 \tfrac34\sum_{\ell,Q}x_\ell\alpha_{\ell Q}
       \left[(\sum_{i\in Q}p_i)^2-2\sum_{i\in Q}p_i^2\right].\quad} \tag{14}
\]
Indeed on \(Q\) the ordered off-diagonal sum minus the bracket equals
\(\|\sum_{i\in Q}p_i u_{\ell i}\|^2+\sum_{i\in Q}p_i^2(1-\|u_{\ell i}\|^2)\).
The residual pairs use (8) and the diagonal terms are nonnegative constants and squares. Thus \(\theta=0\). For each pivot add
\[
 \frac34 x_\ell\left[
 p_i^2\sum_{Q\ni i}\alpha_{\ell Q}
 +p_i\sum_{j\ne i}p_j\left(G_{ij}-\sum_{Q\supseteq\{i,j\}}\alpha_{\ell Q}\right)\right]
\]
to the unordered box price of every active distinct spoke \(\ell i\). This is a fractional packing of **edges within stars**, permitting different packings at different pivots. The positive terms of (14) pay \(Z\) without an external boundary penalty. It even applies to nonuniform and soft instances.

One explicit choice depending only on the gaps works in all the following product calculations. List maximal cliques of the positive-gap support on the pivot's distinct active spokes. Start with residual capacities \(r_{ij}=G_{ij}\). Take clique sizes \(k\) in descending order down to three. At each size let \(n_{ij}\) count the listed size-\(k\) cliques containing the pair, and set
\(\alpha_{\ell Q}=\min_{\{i,j\}\subset Q}r_{ij}/n_{ij}\) for the cliques of that size. Subtract their usages simultaneously. A pair pays at most \(n_{ij}\) times its individual share, so no capacity becomes negative. For \(T(m)\) the large cliques exhaust the pairs before the three-letter triangles are reached. The sign test is the explicit right side of (14). By §2 it cannot pass universally.

### 4.1. PROVED · Explicit products

For a transitive uniform binary gap with zero gap diagonal write \(z=n^2 Z\), the number of ordered adjacent pairs inside the gap neighborhood of a pivot. Let \(b\) be the sum of \(k(k-2)\) over edge-disjoint \(k\)-cliques of its active spokes, with the same selection rule at each pivot. Then \(n^2 D\ge 3b/4-z\) on the positive branch.

| Gap | Score | \(z\) | \(b\) | Certified \(n^2D\) |
|---|---:|---:|---:|---:|
| \(K_4\square K_6\) | \(1/3\) | 26 | 60 | 19 |
| \(K_5\square K_5\) | \(17/50\) | 24 | 64 | 24 |
| \(K_3\square C_4\) | \(1/3\) | 2 | 3 | \(1/4\) |
| \(K_4\square C_4\) | \(11/32\) | 6 | 14 | \(9/2\) |

For the rook product the active distinct spokes form a rectangle of dimensions \(r-1,t-1\). Use its rows and columns, getting \(b=(r-1)(t-1)(r+t-6)\). For the other products use the complete fibers over the second coordinate. The contributing fiber sizes are \(r,r-1,r-1\), ignoring sizes below three. The lab proves primeness by closing each pair under outside distinguishers. Each addition is forced in every module containing the initial pair.

For \(T(m)\), vertices are pairs of letters and gaps mean intersection in one letter. For \(m\ge11\) the degree \(2(m-2)\) satisfies \(3d\le\binom m2\). The pivot neighborhood consists of two cliques of size \(m-2\) with a matching across, so \(z=2(m-2)^2\). On the disjoint pairs group edges by the letter of intersection. This gives \(b=(m-2)(m-3)(m-5)\) and \(3b/4>z\), since \(3(m-3)(m-5)-8(m-2)\) has positive coefficients in \(m-11\).

**PROVED · Parameter audit.** With the stated half diagonal, the Petersen complement has gap degree 6 on 10 sites. The displacement gap \(\operatorname{Circ}(11,[3,5])\) has degree 4 on 11. Neither has the prescribed mean gap. For \(\operatorname{Circ}(14,[3,4])\) no difference of two allowed displacements is allowed, hence \(Z=0\). The ordinary Clebsch gap also has \(Z=0\), as seen from the even subsets of five letters with symmetric difference of size four as adjacency. Two distinct such differences have symmetric difference of size two. These cannot serve as positive-\(Z\) regular tests at the specified score.

### 4.2. KILLED · The proposed subset packings on the four products

For \(A\) let \(m=|A|\), \(d_i^A=\sum_{j\in A}G_{ij}\), \(e=\sum_{i\in A}d_i^A\), \(s_2=\sum_{i\in A}(d_i^A)^2\). Let \(z_A\) count ordered internal gap triangles and
\(b_A=\sum_{i,j\in A,k\notin A}G_{jk}W_{ij}W_{ik}\).
Regularity kills \(f_i\) in Turn 63 (8). In units \(n^3\), the incremental price \(l_A-\ell_A\) of (9) there with \(j_A=-Z_A\) is
\[
  Q_A=\frac{(m^2-3e)^2}{4m}-z_A+
             \tfrac94(s_2-e^2/m)-\tfrac32 b_A-m/4 .
\]
Even the best uniform row-free lower bound on \(J_A\) can add at most
\(3(me-2s_2+z_A)/4\), by testing internal \(U=0\), which satisfies every triangle cut. Call the resulting upper bound \(Q_A^+\).

| Gap in preceding order | \(Q_{V\setminus N_G(v)}\) | \(Q^+_{V\setminus N_G(v)}\) | All maximal independent \(Q_A=Q_A^+\) |
|---|---:|---:|---|
| \(4\times6\) rook | \(-630\) | \(-405/2\) | \(-93\) |
| \(5\times5\) rook | \(-696\) | \(-192\) | \(-150\) |
| \(K_3\square C_4\) | \(-48\) | \(-27/2\) | \(-27,-21\) |
| \(K_4\square C_4\) | \(-285/2\) | \(-51/2\) | \(-51,-45,-39\) |

The lab computes the counts directly, enumerating the maximal independent sets by exact include/exclude recursion. All nonnegative combinations of these particular increments are nonpositive. This kills an improvement over the diagonal term by these families alone. On some rows of the table the diagonal already suffices with full triangle cuts. It is the cut-free sign in §4.1 that needs the extra payment.

## 5. PROVED · A two-trace implication for all positive arguments and all cutoffs

Let \(a\ge1/3\) and use the actual scalar matrix. Define
\[
 F_M(R)=\sum_{k\ge3}T_kR^k/k,\quad
 \mathcal B=(1-aR)(e^R-Re^{(1-a)R}+(1/2-a)R^2 e^{(1-2a)R}-1),
\]
\[
 G_q(h;M)=[R^q]e^{hR}F_M(R)-h^{q-1}/q!,\qquad h_q=(qa-1)_+.
\]
Use the integrated pair capacity \(g=1-2a\ge0\). Put
\[
 J_4=D+\frac{3}{2(4a-1)}T_4,\qquad B=1/a,\qquad
 b_k=(1-ka)(1-k(1-a)^{k-2}+\tbinom{k}{2}(1-2a)^{k-2}).
\]
Define
\[
 \begin{split}
 H(a)&=\max_{0\le u\le1}\sum_{k=4}^8\frac{6b_k}{k!a^{k-3}}u^{k-4},\\
 I(a)&=\max_{4\le q\le7,\ q\in\mathbb Z}
              \frac{6a^3B(q-B)^2}{q(q-1)(q-2)} .
 \end{split}
\]
A sufficient scalar condition for **both** goals is
\[
              D\ge0,\qquad J_4\ge \max(H(a),I(a)).                \tag{15}
\]
To see the real-axis assertion, \(b_k=k![R^k]\mathcal B\) and \(b_3=h^2\). For \(k\ge9\) the bracket is positive by \(k(2/3)^{k-2}<1\), so \(b_k\le0\). With \(u=aR\in(0,1)\), use the nonnegative trace series, convergent by the row sum. Then
\[
 \frac6{R^3}(F_M-\mathcal B)\ge D+\tfrac32RT_4-uH(a)
                            \ge u(J_4-H(a)),
\]
since \(4a-1\ge a\). This is a use of Turn 63 (16) that drops even \(T_5\).

For \(q\ge4\) keep just the cubic and quartic in \(q!G_q\). Dividing the required inequality by \(\binom q3 h_q^{q-3}\) gives the sufficient test
\[
       2T_3+\frac{3(q-3)}{2(qa-1)}T_4
             \ge \frac{6a^3 B(q-B)^2}{q(q-1)(q-2)} .
\]
The quartic multiplier is nondecreasing in \(q\) because \(B\le3\). From \(q=7\) onward the right side is nonincreasing. Indeed
\((q+1)(q-B)^2-(q-2)(q+1-B)^2\) has nonnegative coefficients in \(q-7,3-B\) and positive constant 3. This proves (15), including \(q=3\) directly.

### 5.1. PROVED · Retaining two terms of the cubic certificate

For the gaps \(A_3\), (4) and (5), and every finite splitting preserving the gap and total masses of types, I claim
\[
                  J_4>13/250,\quad H(a)<11/250,\quad I(a)<51/1000. \tag{16}
\]
Throughout this proof \(a\) is the score of the actual gap. The numerical comparisons are rational. For \(H\), if \(c_j=6b_{j+4}/((j+4)!\,a^{j+1})\), the maximum of the nine numbers
\(\sum_{j\le\min(i,4)}c_j\binom ij/\binom8j\), \(0\le i\le8\), is an upper bound by the Bernstein basis. The lab checks these nine numbers and the four terms of \(I\) for the explicit scores. The inequalities remain the same after splitting since the score is unchanged.

Use the comparison orientation of §3 on the reference tree. In its top composition call the two sides \(A,B\), each with two cells, of masses \(u,u\) and \(v,v\), respectively. Put \(p_0=1249/5000\). Directly from (2), \(\min(u,v)>p_0\). On the cross rectangle write \(S=U^0|_{A\times B}\) in **scalar** coordinates, with the conditional laws on the two sides. Set
\[
 f=\mathbb E_B S,\quad k=\mathbb E_A S,\quad
 V=\mathbb E_A f^2+\mathbb E_B k^2,\qquad
 t=\mathbb E_{A,B}\sigma\tau S ,
\]
where \(\sigma,\tau\) label the two cells on each side. Let \(m_{\sigma\tau}\) be the four cross means. Orthogonal projection on the constant and sign functions on each side gives
\[
              \tfrac14\sum m_{\sigma\tau}^2\le t^2+V.             \tag{17}
\]

Inside each of the four cells the conditional gap is regular of degree \(g_i\) with least eigenvalue at least \(-9/50\) in the weighted inner product. Here is an explicit check. A cell is \(A_2\) or \(S_{256}\), itself composed of opposite equal copies of masses \(p\). The gap operator splits into copy constants and centered functions in each copy. On an opposite pair of copy constants the smaller eigenvalue is \(g_i-2p\). On its centered spaces the norm is at most \(g_i-p\) by the constant internal row sum and symmetry. For the two cells and both choices of \(p\), (2) gives \(\max(2p-g_i,g_i-p)<9/50\) and \(1-g_i-9/50>12/25\). Splitting adds only null directions.

For any scalar signs \(s\in[-1,1]\) on such a cell of conditional mean \(m\), centering gives
\[
       \mathbb E_{i,i'} W^0_{ii'}(1-s_i s_{i'})
              \ge (1-g_i-9/50)(1-m^2),
\]
where the degree denotes that of the cell. Indeed the centered quadratic of \(W^0\) is bounded above by \(9/50\) times the variance. For one cross block, integrate this estimate first with signs toward a fixed outside point and then with the roles exchanged. The sum of the two centered conditional-mean variances is at most \(1-m_{\sigma\tau}^2\) by orthogonality in the product law. The two resulting factors \(1-\mathbb E(\text{conditional mean})^2\) therefore sum to at least \(1-m_{\sigma\tau}^2\).

Keep the external squares in (7) at the root. They contribute at least \(6p_0^3 V\), since each external skew sum is the opposite side mass times its conditional mean. Keep also the four cross blocks of \(L_i^{\rm ext}\) just estimated. Each pays at least \((3/4)p_0^3(12/25)(1-m_{\sigma\tau}^2)\). All other terms are covered by (9) and nonnegative scalar triangles. Use (11) with its positive margin and (17) to obtain
\[
                D\ge \tfrac{93}{1000} V+
                           \tfrac{22}{1000}(1-t^2-V).            \tag{18}
\]
In lowering the second coefficient one first uses the nonnegative \(1-\sum m_{\sigma\tau}^2/4\), then applies (17).

### 5.2. PROVED · The quartic rectangle

Use two independent points on each side and write the four entries in rectangle order \(S_{11},S_{21},S_{22},S_{12}\). Put \(\mu=\mathbb E S\). Expansion gives
\[
 \mathbb E(1+S_{11})(1-S_{21})(1+S_{22})(1-S_{12})
       =1-2V+2\mu^2+\operatorname{tr}((SS^*)^2)
       \ge 1-2V+t^4 .                                           \tag{19}
\]
The operator \(S\) uses the conditional probability measures. Odd terms cancel by interchanging the sampled rows or columns. Opposite pairs are independent, and adjacent products give the two conditional second moments. The trace dominates the fourth power of the operator norm, which dominates \(t^4\) since both sign functions have norm one.

Use only alternating side patterns in \(T_4\) of the reference. Their prefactor is \(2(2u)^2(2v)^2/16\). Reference scalar rates \(C^0=W^0(1+u')/2\) differ from actual rates by at most \(e_{ij}\). Telescoping four factors changes the trace by at most \(4\eta\). By (2), (4), (5), the prefactor times \(3/(2(4a-1))\) exceeds \(35/1000\), as checked even with \(u,v\) replaced by \(p_0\). If the right side of (19) is negative, use nonnegativity instead. Combining (18) and (19) gives
\[
 J_4\ge \frac{57-22t^2+35t^4+V}{1000}-18\eta
       \ge \frac{57-22^2/140}{1000}-18\eta>13/250 .              \tag{20}
\]
This proves (16) and hence the full scalar conclusions on the mutations. All inequalities use aggregate costs uniform over the actual orientations, including arbitrary variation among the copies.

**BARRIER · Scope of the lift.** Formula (15) is general. A certificate of \(D\ge0\) alone does not furnish the second estimate by this argument. The geometry of the reference supplies (18) and the rectangle supplies (19). There is no fourth trace specified by the degree-two edge Gram data alone. The calculation establishes no unrestricted implication from the cubic sign alone.

## 6. PROVED · A finite score and mass identity at a hypothetical negative minimum

Use the least failing order in the scalar half-diagonal domain and a global negative minimum there with free masses and score. Use the equalized representative and finite prices of [Turn 53 §4](dag_turn53_global_datg.md). Thus \(x>0,\ h>0,\ C_{ii}=1/2,\ P=CXC,\ t_i=(CXCXC)_{ii},\ T=T_3,\ \tau=ah-T\). For \(i\ne j\) put \(b_{ij}=b_{ji}\ge0\) for the capacity price and \(s_{ij}=P_{ji}+b_{ij}-\pi_i\). The conditions used here are
\[
 \pi\ge0,\quad x^T\pi=h,\quad C^TX\pi=t+\tau\mathbf1,\qquad
 s_{ij}\ge0,\quad C_{ij}s_{ij}=0,\quad b_{ij}G_{ij}=0 .           \tag{21}
\]
In particular \(\beta_{ij}=C_{ij}(\pi_i-P_{ji})\) is nonnegative off the diagonal. Write \(\mathcal P(z)=z^T\beta z\).

Let \(z\) be signed, \(y=x-z\ge0,\ m=\mathbf1^Tz,\ S=1-m>0,\ Z_d=\operatorname{diag}z\). Use an absolute new score \(a+b\) with \(h+m+3b\ge0\), before dividing by \(S\). Let \(C'\) be a legal new rate matrix on the remaining sites, with the prescribed diagonal and that score. On surviving rows define
\[
 Y=\operatorname{diag}y,\quad L=(C'-C)Y,\quad L\mathbf1=Cz+b\mathbf1=w,
 \quad N=CY,\quad U=N+L,\quad R_z=C Z_d C .
\]
For a deleted site use zero row and column in \(L\). Sums weighted by \(y_i\) need no row equation at a deleted site. Define
\[
 \begin{split}
 E&=\sum_{ij}y_i L_{ij}(P_{ji}-\pi_i),\\
 K(z,b)&=(m+3b)^2-2hm(m+3b)+3Dm^2+6\mathcal P(z)+6b\,\pi^Tz,\\
 \Delta&=2\operatorname{tr}U^3-S(h+m+3b)^2-S^3D.
 \end{split}
\]
Then \(E\ge0\) even for signed changes. In fact its first part \(\sum y_i L_{ij}s_{ij}\) is nonnegative since \(s_{ij}>0\) forces the old rate to vanish. Its other part is
\(-\sum_{i<j} b_{ij}y_i y_j(C'_{ij}+C'_{ji}-C_{ij}-C_{ji})\ge0\) on surviving pairs.

The exact identity is
\[
 \boxed{\begin{aligned}
 0\le\Delta={}&6E+6\operatorname{tr}((N+L/3)L^2)
         -6\sum_{ij}y_i L_{ij}(R_z)_{ji}-K(z,b)\\
      &-2\operatorname{tr}((CZ_d)^3)+m(m+3b)^2+m^3D .
 \end{aligned}}                                                   \tag{22}
\]
If a site disappears then \(\Delta\ge-S^3D>0\) by smaller-order validity. Otherwise normalization and global minimality give the sign. The trace of \(N^3\) expands as
\(T-3z^Tt+3\sum z_i z_j C_{ij}P_{ji}-\operatorname{tr}((CZ_d)^3)\).
The first added trace \(6\operatorname{tr}(N^2 L)\) has prices \(y_i(P_{ji}-(R_z)_{ji})\). The part at \(\pi\) is
\(6(z^TC^TX\pi+bh-\sum z_i\pi_i(Cz)_i-b\pi^Tz)\).
Apply (21) and \(6\tau=2h-h^2-3D\). The remaining trace terms give the first line of (22). In particular one cannot drop the \(6b\pi^Tz\) term when moving the score.

### 6.1. PROVED · A linear test allowing overlapping heads at positive premiums

Suppose \(L\ge0\) uses gaps on surviving sites. Solve a **linear** minimization with row demands \(w_i\), zero diagonal and
\[
 L_{ij}/y_j+L_{ji}/y_i\le G_{ij}\quad(i\ne j).
\]
For each receiving row \(j\), let
\(q_{ji}=\max_{k:\,y_k>0,\ G_{jk}>0}(C_{ki}+G_{ki}/3)\), using zero for the empty maximum. The minimum of
\[
 \sum_{ij}y_i L_{ij}\left[P_{ji}-\pi_i-(R_z)_{ji}+w_jq_{ji}\right]
\]
must be at least
\[
 \frac{K(z,b)+2\operatorname{tr}((CZ_d)^3)-m(m+3b)^2-m^3D+
               \mathbf1_{\{\min y_i=0\}}S^3|D|}{6}.              \tag{23}
\]
Infeasibility gives infinite minimum. Indeed \((N+L/3)_{ki}\le y_i(C_{ki}+G_{ki}/3)\) and the second step out of \(j\) has total \(w_j\). This bounds the positive quadratic term in (22) from above for every feasible policy. The discount \(-(R_z)_{ji}\) is retained even when row \(j\) itself needs repair. Restricting the allowed second steps permits the corresponding restriction in \(q_{ji}\).

### 6.2. PROVED · A quantitative strengthening of the support cover

Now take a nonnegative direction \(z\ne0\), \(b=0,\ w=Cz\), and
\[
 H_i=\{j\ne i:G_{ij}>0,\ P_{ji}=\pi_i\},\quad
 A_i=\{v:C_{iv}>0\},\qquad \mathscr R=\{i:H_i=\varnothing\}.
\]
A first-order nonnegative tight repair exists **if and only if**
\(\operatorname{supp}z\cap\bigcup_{i\in\mathscr R} A_i=\varnothing\).
Necessity follows from row demands. For sufficiency choose any one tight head per affected row and send its demand there. At scale \(\epsilon\) every changed pair has fixed positive initial slack. Equation (22) at second order gives Turn 63 (29).

There is a way to eliminate all policy choices from a necessary test. For affected \(i\) put
\[
 M_i(z)=\min_{j\in H_i}\left[
             w_j\max_{k\in H_j} C_{ki}-(R_z)_{ji}\right],          \tag{24}
\]
where the first term is zero at \(w_j=0\) and an empty maximum of rates is taken as zero. Assume the tight repair exists. Choose each first step to attain the minimum. Whichever second step the chosen policy actually uses, its return is bounded by the corresponding maximum. Hence
\[
 \boxed{\quad 6\sum_{i:w_i>0}x_i w_i M_i(z)
   \ge K(z,0)\ge 3g(1-g)m^2-3a(1-a)\sum_i z_i^2 .\quad}          \tag{25}
\]
For the last inequality \(P_{ii}\le\sum_jx_j C_{ij}(1-C_{ij})\le a(1-a)\) by capacity and Jensen. Also \(Z\le\mathbb E d_i^2\), so (13) gives \(D\ge-g^2+\sigma^2/2\) and \(1-2h+3D=3g+3D\ge3g(1-g)\). This spread criterion uses no additional score window. The exact \(K(z,0)\) may be stronger.

When \(K(z,0)>0\), every policy must have returning two-step paths with
\(\sum_{ijk}x_i L_{ij}L_{jk}\mathbf1_{\{C_{ki}>0\}}\ge K(z,0)/6\)
for its direction matrix \(L\). More specifically the set where **every** available first step admits a second step beating the discount has \(x_iw_i\)-mass at least \(K(z,0)/(6\max_j w_j)\), by (24)–(25). Acyclicity of the tight arrows alone is insufficient. A path \(i\to j\to k\) can have \(C_{ki}>0\) without any return arrow in the tight graph. The sufficient vanishing condition is absence of a closing old rate on each supported two-step path.

For \(z=e_v\) outside the rigid exit union define
\[
 S_v=\{i:C_{iv}>0,\ \forall j\in H_i,\ C_{jv}>0
                      \text{ and }\max_{k\in H_j}C_{ki}>C_{vi}\}.
\]
Then
\[
 \sum_{i\in S_v}x_i C_{iv}(1-C_{vi})\min_{j\in H_i}C_{jv}
       \ge \frac{1-2h+3D+3(\pi_v-P_{vv})}{6}.                    \tag{26}
\]
Indeed (24) factors as the minimum of
\(C_{jv}(\max_{k\in H_j}C_{ki}-C_{vi})\). Outside \(S_v\) this is nonpositive. Inside, bound the second factor by \(1-C_{vi}\). In particular the right side less \(x_v/4\) is a lower bound on the contribution required from **other** rows. In the positive-curvature setting of Turn 63 (21) the right side is strictly positive. Thus its support cover has a quantitative alternative at every vertex outside the rigid exit union.

### 6.3. PROVED · Score changes force gaps in both price lists

At fixed masses let \(F\ge0\) be off-diagonal with all row sums one. For \(t>0\) such that \(C+tFX^{-1}\) is feasible, (22) gives
\[
       \sum x_iF_{ij}(P_{ji}-\pi_i)\ \ge\ t/2 .                  \tag{27}
\]
The sum is over \(i,j\). Indeed \(\operatorname{tr}((CX+tF/3)F^2)\le1\), since the intermediate rates are feasible and \(F^2\) is stochastic. The target has curvature \(9t^2\), compared with at most \(6t^2\) from this trace. The same calculation when \(C-tFX^{-1}\) is feasible and \(h-3t\ge0\) gives
\[
       \sum x_iF_{ij}(\pi_i-P_{ji})\ \ge\ t/2 .                  \tag{28}
\]
Consequently some row has no tight gap and some row has no positive off-diagonal exit at price \(P_{ji}=\pi_i\). For either assertion, otherwise make one free choice per row and use sufficiently small \(t\) in the corresponding inequality. The two rows may be different.

A rigid row has all positive off-diagonal rates saturated by (21). Its direct increase premium
\(\delta_i=\min_{j:G_{ij}>0}(P_{ji}-\pi_i)\)
is strictly positive or infinite. More precisely, let \(m_i(s)\) be the least cost per unit of filling \(s\) from its gaps at prices \(P_{ji}-\pi_i\), with capacity \(x_jG_{ij}/2\) per head. Whenever all rows can fill \(s>0\),
\(\sum_i x_i m_i(s)\ge s/2\) by (27), since reserving half in each direction ensures pair feasibility. One can instead use the coupled capacities in §6.1 with \(z=0\). These are constraints on the *amount* of positive slack needed.

### 6.4. PROVED · Transferring demand out of rigid rows

Rigid rows can sometimes raise their scores without opening any new pair. Let \(\mathscr F=V\setminus\mathscr R,\ \rho=x(\mathscr R)\). For \(i\in\mathscr R,\ j\in\mathscr F\) allow a transfer when \(C_{ji}>0\). Moving a unit of weighted capacity from \(j\to i\) to \(i\to j\) costs
\[
       \kappa_{ij}=P_{ji}-\pi_i-(P_{ij}-\pi_j)=s_{ij}\ge0 .       \tag{29}
\]
This uses \(s_{ji}=0\). In particular any bidirectional pair crossing the partition offers a zero-price transfer.

Choose \(q_{ij}\ge0\) on these transfers with \(\sum_j q_{ij}=x_i\) for rigid rows. Write \(n_j=\sum_i q_{ij}/x_j\) for flexible rows and \(\nu=\max_j n_j\), taking zero on rigid rows and for an empty maximum. Each flexible row chooses a tight-gap probability \(p_{jk}\). Form a signed score direction \(F=F^+-F^-\) by adding
\[
 F^+_{ij}\mathrel{+}=q_{ij}/x_i,\qquad
 F^-_{ji}\mathrel{+}=q_{ij}/x_j,\qquad
 F^+_{jk}\mathrel{+}=(1+n_j)p_{jk}                              \tag{30}
\]
with the last addition once per flexible row. Thus \(F\mathbf1=\mathbf1\). The transfers preserve pair sums and the other increases are on gaps. The old reverse entries paying for transfers are positive, so \(C+tFX^{-1}\) is legal for small \(t>0\). For every feasible such \(t\),
\[
 \boxed{\quad
 \sum_{ij}q_{ij}\kappa_{ij}\ \ge\
 t\left[\tfrac32-(1+\rho)(1+\nu)
       +\tfrac12\sum_{ij}q_{ij}^2(1/x_i+1/x_j)\right].\quad}      \tag{31}
\]
To prove it put \(M_t=CX+tF/3\). Then \(0\le(M_t)_{ki}\le x_i\) and \((M_t)_{ii}=x_i/2\). The negative part in (30) goes only from flexible to rigid, so \((F^-)^2=0\). The positive part has maximum row sum \(1+\nu\) and weighted total \(1+\rho\). Consequently \(\operatorname{tr}(M_t(F^+)^2)\le(1+\rho)(1+\nu)\). The two subtracted mixed products are nonnegative before subtraction. Just their diagonal reversals pay at least the half-sum in (31). Insert this upper bound on \(\operatorname{tr}(M_t F^2)\) into (22) with \(z=0,\ b=t,\ L=tF\). The linear cost is \(t\sum q_{ij}\kappa_{ij}\), proving the formula.

**PROVED · A weighted Hall obstruction.** If \(\rho<1/2\), some nonempty \(S\subseteq\mathscr R\) has
\[
       x(S)>\frac{1/2-\rho}{1+\rho}\ x(N_0(S)),                  \tag{32}
\]
where \(N_0(S)\) is its flexible neighborhood by zero-price transfers. Indeed if all inequalities were reversed weakly, a source supplying \(x_i\) to each rigid row, unrestricted zero-price transfer edges, and flexible sink capacities \(x_j(1/2-\rho)/(1+\rho)\) would have a full flow by the cut criterion. That flow has \((1+\rho)(1+\nu)\le3/2\). The diagonal term in (31) is strictly positive since (27) has already forced a rigid row. This contradicts zero cost. Thus even when (26) is vacuous because rigid exits cover every site, a small rigid set needs a bottleneck in the reverse-rate transfers. Positive-premium alternatives still obey (31).

## 7. OPEN · What the two obstructions leave

For prime regular gaps, (6) rules out a general zero-cut proof. Equations (10)–(12) show exactly where the useful cuts lie for this mutation. The star bound (14) and the comparison (11) cover different non-modular inputs. I do not know how to choose the charged triangle types or a close reference for an arbitrary kernel.

For a negative scalar minimum, (23) is a finite linear necessary test, (25) forces weighted returns and (31) permits signed transfers even when the direct tight-gap test is infeasible. A row can still be isolated from all zero-price transfers. Neither stationarity nor the support cover as used here rules that out. A universal contradiction would require an additional argument forcing a sufficiently cheap feasible change, or another global certificate. There is no unrestricted capstone conclusion here.

**PROVED · Reproduction.** The lab evaluates the recurrences, finite packing counts, pair closures, coefficient inequalities and algebraic checks using integers, fractions and symbolic arithmetic. The uniform prime example has \(117263424000000000000\) vertices. Its exact verification uses counts and the proof of primeness in §2.4, without materializing that matrix.

~~~sh
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn64_global_datg_lab.py
~~~
