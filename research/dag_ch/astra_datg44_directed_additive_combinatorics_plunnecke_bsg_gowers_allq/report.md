# Directed growth, overlap and box norms under short return exclusion

**Directed Algebraic and Topological Graph Theory · Pillar 44 · All integer cutoffs \(q\ge2\)**

## Abstract

Minimizing closed-ball expansion over the full vertex set always gives one. On a prescribed seed we prove a weighted Plünnecke inequality with two local Hall constants at each level. One ratio minimizer works simultaneously at every radius. The exponents are best possible even for acyclic graphs, by a construction with two independently colored sets of pairs. A cycle with one branching vertex shows why control of commutation matters even on strong prime graphs.

We give weighted Caccetta–Häggkvist tests using a transitive comparison graph with exceptional rows, a cover by families of similar neighborhoods, and low second moments or box norms. A quantitative extraction theorem controls common neighborhoods and accounts for the cost of retaining the entire union of the selected rows. We distinguish alternating rectangles, directed diamonds and returns, and compute a third-order cube using independent permutations of the target space.

Finally, two strong prime graphs on \(2q+9\) vertices have identical labeled degree pairs, all uniform overlap moments, both families of box norms defined here and all alternating complete bipartite counts. One has game value one and the other has explicitly smaller value. A larger construction matches every directed pattern of any prescribed bounded size simultaneously. The unrestricted conjecture remains open.

## 1. Setting and inputs

Graphs are finite, nonempty, simple and loopless. Write \(n=|V|\), \(A_{xy}=1_{x\to y}\), \(O(x),I(x)\) for open out- and in-sets, \(\Gamma X=X\cup O(X)\), \(B_rX=\Gamma^r X\), \(B_r(x)=B_r\{x\}\). A graph is \(q\)-free if its directed girth \(g\) exceeds \(q\), allowing \(g=\infty\). Equivalently there is no positive closed walk of length at most \(q\), by shortening between repeated vertices. In particular the graph is oriented. Reflexive steps are used only for balls. A module is seen uniformly in each direction by every outside vertex. Prime means there is no proper module of size at least two.

For \(M=I+qA\) put
\[
 v=v_q(D)=\max_{w\in\Delta_V}\min_x(Mw)_x
         =\min_{p\in\Delta_V}\max_y(M^\top p)_y .
\]
The second equality is finite minimax. A nonnegative cover \(Mx\ge\mathbf1\) and packing \(M^\top y\le\mathbf1\) of common mass \(T\) certify \(v=1/T\) by normalization. We use **weighted CH on a graph** for \(v\le1\). Uniform \(w\) then gives \(n\ge1+q\delta^+\). The repository's [soft-kernel predicate](../../../LeanCH/DATG/Core.lean#L401) has a different signature. The universal equivalences are discussed in [Pillar 11, Theorems 3–4](../astra_datg11_directed_flag_algebras_limits_and_digraphons_allq/report.md). We presume no equivalence between the two tests on one fixed graph.

Write \(I(n,d)\) for forward steps \(1,\ldots,d\) on the cyclically ordered vertices, \(C_g=I(g,1)\), and \(E_m\) for an independent graph. Substitution \(G[H_i]\) puts a complete join on each outer arc. We use [Pillar 15, §1](../astra_datg15_operadic_substitution_and_grand_allq_unification/report.md) for preservation of freeness and its game rule, which assigns diagonal \(v_q(H_i)\) to the quotient with off-diagonal part \(qA_G\).

## 2. What a magnification ratio can measure

Let \(w\) be a positive measure unless indicated otherwise. For a nonempty seed \(S\) define
\[
 D_r(S)=\min_{\varnothing\ne X\subseteq S}\frac{w(B_rX)}{w(X)}.
\]
For counting measure these are cardinality ratios. With zero weights use only positive denominators.

**Proposition 1 (profiles and substitution).** The requested \(\alpha_{r,w}=D_r(V)\) equals one for every \(r\). Its minimizers for \(r\ge1\) are exactly the positive-mass sets with \(w(B_rX\setminus X)=0\). Under positive weights these are the nonempty successor-closed sets, hence only \(V\) on a strong graph. On \(I(qd+1,d)\), \(d\ge1\), at fixed size \(a\) and \(1\le r\le q\) the least expansion size is
\[
                       \min(n,a+rd).
\]
If \(n-a>rd\), exactly the consecutive sets attain it. Otherwise every set of that size does. On a consecutive seed of length \(s\) the counting ratio is \(\min(n,s+rd)/s\), uniquely at the seed.

In a substitution let \(V_i\) be the cells, \(S_i=S\cap V_i,\ b_i=w(V_i)\). For a nonempty set \(J\) of indices with \(S_i\ne\varnothing\), let \(P_r(J)\) be the outer vertices reached from \(J\) in **one through \(r\)** steps. For each touched cell record
\[
 \mathcal L_i=\{(w(X_i),w(B_r^{H_i}X_i)):\varnothing\ne X_i\subseteq S_i\}.
\]
The seeded profile is the minimum over \(J\) and the indicated choices of
\[
 \frac{\sum_{j\in P_r(J)} b_j+\sum_{i\in J\setminus P_r(J)} z_i}
      {\sum_{i\in J} a_i},\qquad (a_i,z_i)\in\mathcal L_i.        \tag{1}
\]
All minimizers are recovered by retaining the attaining choices and their witnesses. For positive weights each \(i\in J\cap P_r(J)\) uses all of \(S_i\). For a trial ratio \(c\), minimizing numerator minus \(c\) times denominator at fixed \(J\) separates over cells.

*Proof.* Extensivity and the choice \(V\) settle the first assertion. In an interval graph, gaps of lengths \(l\) between successive chosen points contribute \(\min(l,rd)\) new points each. Their sum is at least \(\min(n-a,rd)\), with equality as stated. The resulting lower ratio strictly decreases with \(a\). In a substitution a walk using an outer edge ends in a completely accessible cell, since the last join can choose any endpoint and the outer path alone suffices. A walk with no join stays in its child. This gives (1), including cells hit from a different selected cell. \(\square\)

### 2.1. Local commutation and a common minimizer

Use successive copies of \(V\) with \(x\rightsquigarrow y\) for \(y\in\Gamma\{x\}\). At level \(i\) take the three layers \(A_0=B_{i-1}S,\ U_0=B_i S,\ Z_0=B_{i+1}S\). Neighborhoods \(N^\pm\) refer to adjacent layers only. Define \(L_i^+\) as the least number at least one such that for \(a\rightsquigarrow u\) and \(T\subseteq N^+(u)\),
\[
 w(T)\le L_i^+ w(N^+(a)\cap N^-(T)).
\]
Define \(L_i^-\) by reversing the three layers and all arrows. Put \(\kappa_i=L_i^+L_i^-\). Their logarithms are additive commutation defects. At unit weights and factor one these are exactly the two Hall conditions for commutative graphs. A two-step path always supplies a middle vertex, so the constants are finite. A bound on the full graph works on the displayed layers since every alternative middle reached from the first layer is retained.

The background is Petridis's [weighted separating cuts](https://arxiv.org/abs/1101.2532) and [subset-ratio argument](https://arxiv.org/abs/1101.3507). We propagate an inequality for every subset of the next image.

**Theorem 2 (propagation with defects).** Let \(X\) be any minimizer for \(D_1(S)=K\). For every \(h\ge1\),
\[
 \boxed{\quad D_h(S)\le\frac{w(B_hX)}{w(X)}
                \le K^h\prod_{i=1}^{h-1}\kappa_i^{h-i}.\quad}        \tag{2}
\]
More precisely, at step \(j\), every \(T\subseteq B_j X\) satisfies
\[
 w(T)\le\lambda_j w(N^-(T)\cap B_{j-1}X),\qquad
 \lambda_j=K\prod_{i<j}\kappa_i .
\]
This holds without symmetry or a restriction on cycles. For \(q\)-free graphs all radii through \(q\) use the same \(X\).

*Proof.* First remove from \(X\) all predecessors of \(T\). The remaining set has image in \(B_1X\setminus T\) and expands by at least \(K\), also when empty. Subtract from \(w(B_1X)=K w(X)\).

For the induction write \(A'=B_{i-1}X,\ U=B_iX,\ Z=B_{i+1}X,\ \lambda=\lambda_i,\ c=\kappa_i\lambda\). Suppose the next assertion fails. Choose an inclusion-minimal maximizer \(W\subseteq Z\) of the positive maximum of
\(w(W)-c w(N^-(W)\cap U)\). Put \(Y=N^-(W)\cap U\). For every nonempty \(T\subseteq Y\),
\[
 w(N^+(T)\cap W)>c\,w(T),\qquad
 w(N^-(T)\cap A')\ge w(T)/\lambda .                              \tag{3}
\]
Indeed deleting its neighbors from \(W\) strictly lowers the objective and removes at least \(T\) from the predecessor set. The other inequality is the induction hypothesis.

Work in \(A',Y,W\), using \(d^\pm\) for the mass of neighbors there and \(e(F,G)\) for the sum of \(w_xw_y\) over edges between consecutive layers. Every alternative middle between \(a\in A'\) and \(z\in W\) belongs to \(Y\). Hence on \(a\rightsquigarrow u\rightsquigarrow z\),
\(d^+(a)\ge d^+(u)/L_i^+\) and \(d^-(z)\ge d^-(u)/L_i^-\), by applying the two conditions to the restricted neighbors. Integrate the second inequality of (3) on positive superlevel sets of \(d^+(u)\) and the first on those of \(d^-(u)\). The degree comparisons imply
\[
 e(A',Y)\ge e(Y,W)/(\lambda L_i^+),\qquad
 e(Y,W)>c\,e(A',Y)/L_i^- .
\]
For instance the predecessors of \(\{u:d^+(u)>t\}\) have degree greater than \(t/L_i^+\). Strictness in the second integral holds on an interval of positive length since \(Y\ne\varnothing\) and every member has a predecessor. The estimates contradict the definition of \(c\). Taking the entire image at each step and multiplying proves (2). \(\square\)

### 2.2. Sharp exponents and failure without commutation

Fix integers \(h\ge2,\ m,l\ge1\). Take layers of subsets of \([N]\) of sizes \(j=k,\ldots,k+h\). Give each member one of \(r\) colors, each pair inside one of \(m\) colors, and each pair of the complement one of \(l\) colors. An arc adds a member and preserves every datum defined at both ends. The graph is acyclic. Layer sizes are
\[
 F_j={N\choose j}r^j m^{\binom j2}l^{\binom{N-j}2}.
\]
For seed the bottom layer, \(D_s=\sum_{t=0}^s F_{k+t}/F_k\) for \(s\le h\). Each exact shadow relation is biregular by permuting names and independently permuting each color alphabet at each site. Every compatible extension exists, so double counting gives the lower bound for each subset and the whole seed attains it.

Here \(L_i^+\le m,\ L_i^-\le l\). Across \(x\to y=x+a\), route the endpoint \(y\) through \(x\), and each \(z=y+b\) through the intermediate \(x+b\) using inside data from \(z\) and outside data from \(x\). Only the inside color of \(ab\) is lost in recovering \(z\) from this intermediate and the fixed edge. In reverse the only lost datum is the outside color of \(ab\). Wait edges use the identity. These maps have the asserted congestion even on restricted layers. With \(N=k^2,\ r=l^N\) and \(k\to\infty\), the successive size ratios
\[
 F_{j+1}/F_j=\frac{N-j}{j+1}\,r\,m^j l^{-(N-j-1)}
\]
diverge and each successive quotient of ratios tends to \(ml\). Consequently \(D_h/D_1^h\to(ml)^{\binom h2}\). This proves sharpness for constant upper bounds on the two factors independently.

At the opposite extreme give a directed \(n\)-cycle extra arcs from 1 to \(3,\ldots,m+2\), with \(m\ge2,\ n\ge m+k+q+2\). Its girth is \(n-m\). It is strong and prime. An entering cycle edge of a proper nonsingleton module must have tail 1, the only vertex that could hit every member. Then 1 lies outside, and an exiting cycle edge is impossible since the members have distinct unique successors. On \(S=\{1-k,\ldots,0\}\), \(k\ge1\),
\[
 D_1=1+1/k,\quad D_2=\min\{1+(m+2)/k,\ 1+2/(k-1)\}>D_1^2,           \tag{4}
\]
omitting the second option at \(k=1\). Each nonempty subset gains at least one and then at least two points along the cycle. Containing 0 adds the \(m\) further points at step two. The full interval and its prefix attain the respective bounds. The first minimizer is unique and its second ratio is unbounded for fixed \(k\). Across \(0\to1\) the \(m+1\) targets \(2,\ldots,m+2\) have only middle 1. On the full graph the two factors are \(m+1,2\), the reverse witness being \(m+2\to m+3\) with predecessors \(1,m+1\). For the upper bounds use the maximum open degree in each direction. The middle endpoint covers all proper successors, and if the wait endpoint is requested too there is a second middle, the initial vertex. Wait edges are immediate.

### 2.3. A direct game test from the local Hall constants

The proof of Theorem 2 used only consecutive triples of layers. Thus each step may use its own relation, as long as all image layers and Hall constants are formed with those relations. This allows an alternating step that translates upper growth into a packing of rows.

Give the vertices positive masses \(\mu\). From each singleton \(x\) take one closed forward step and then one closed reverse step. The three sets are
\[
 \{x\},\quad F_x=\Gamma\{x\},\quad
 C_x=\{y:F_y\cap F_x\ne\varnothing\}.
\]
Use the Hall constants of this triple, with the actual orientations of its two steps. Set \(K_x=\mu(F_x)/\mu_x,\ P_x=K_x^2 L_x^+L_x^-\). Then
\[
 T=\left\lceil\sum_x P_x^{-1}\right\rceil,\qquad
                    v_q(D)\le q/T .
\]
In particular \(\sum P_x^{-1}>q-1\) suffices. The letter \(C_x\) denotes a set of competing rows, so the reverse step is essential here.

Indeed (2) gives \(\mu(C_x)\le P_x\mu_x\). Assign independent exponential clocks of rates \(\mu_x\), selecting a vertex if it is earliest in \(C_x\). Its selection probability is \(\mu_x/\mu(C_x)\), by integrating \(\mu_x\exp(-t\mu(C_x))\). Selected closed out-sets are disjoint, since two intersecting rows compete with one another. Some selection has at least \(T\) rows. Their uniform law charges every column at most \(q/T\), including its diagonal cost. The argument can equally use the exact probabilities before the Hall bound. It is a sufficient test and makes no assumption about transitive symmetry.

For instance on \(C_n+\{0\to2\}\) with counting measure, away from \(x=0,1,2\) the two possible middle sites have the usual cycle predecessor sets. Both factors are one. For the forward condition the two predecessors of either middle site can use different middles, since \(x\) can use both. The backward condition has only the starting singleton to match. Thus \(P_x=4\) at each of these \(n-3\) sites. Already \(n\ge4q\) suffices for the strict test. This is a global packing of closed rows, distinct from the rooted open-row condition of [Pillar 4, Theorem 4](../astra_datg4_beyond_hamidoune_submodular_isoperimetry_allq/report.md).

## 3. Commuting with a family of permutations

An upper estimate for ball growth does not by itself give the lower growth required in CH. We now give a second, permutation-based defect with both a compression inequality and a rigidity theorem. The permutation family need not commute internally.

For a permutation \(\sigma\) let \(b(\sigma)\) count the arcs of the symmetric difference between \(D\) and \(\sigma D\). Suppose \(X\) minimizes the counting ratio on \(S\) at step one, with value \(K\). For any list of permutations,
\[
 \left|\Gamma\bigcup_j\sigma_j X\right|
       \le K\left|\bigcup_j\sigma_j X\right|+\sum_j b(\sigma_j).       \tag{5}
\]
Indeed if \(Y\subseteq X\) consists of the inputs already covered in the new copy, the new image costs at most
\(|\Gamma(\sigma X)|-|\Gamma(\sigma Y)|\). Upper bound the first term by \(|\Gamma X|\) plus gained incidences, and lower bound the second by \(|\Gamma Y|\) minus lost incidences. Their combined error is at most \(b(\sigma)\). Use \(|\Gamma Y|\ge K|Y|\) and sum. Thus if \(B_iX\) is such a union with cost \(b_i\), one gets the same-set bound \(K^h|X|+\sum_{i=1}^{h-1}K^{h-1-i}b_i\) at step \(h\). The union hypothesis matters.

Let \(G\) be a transitive permutation group and set
\[
 B=\mathbb E_{\sigma\in G}\sigma A\sigma^{-1},\qquad
 L=\|A-B\|_F^2=\sum_{xy}B_{xy}(1-B_{xy})=\tfrac12\mathbb E_G b(\sigma).
\]
These equalities follow from orbital averaging, an orthogonal projection. Let \(H\) have the arcs with \(B_{xy}>1-1/q\), write \(d=d^+(H)\), and put
\[
 U=\{x:O_D(x)\subseteq O_H(x)\},\qquad k=n-|U|,\qquad a=1+qd .
\]

**Theorem 3 (exceptional rows and equality).** For \(q\)-free \(D\), the graph \(H\) is \(q\)-free, \(a\le n,\ k\le qL\), and
\[
 |B_j^H(x)|\ge1+jd\quad(0\le j\le q),\qquad
 v_q(D)\le a/(n-k)\quad(k<n).                                     \tag{6}
\]
Thus \(k\le n-a\) suffices, in particular \(qL\le n-a\) suffices. Under the former hypothesis equality \(v=1\) holds exactly when

* \(U\) is a single component of \(H\) of order \(a\) and \(D[U]=H[U]\),
* every outside vertex sends to at least \(d+1\) points of \(U\).

If \(H\) is strong this requires \(D=H\) at tight order. For positive degree the component is a tower of tight intervals when \(q>2\), and a vertex-transitive tournament at the orientation endpoint. With \(H\) a strong forward interval, equality requires precisely \(I(qd+1,d)\).

*Proof.* A proposed cycle of length at most \(q\) in \(H\) has positive probability of surviving intact in \(\sigma D\) by the strict threshold and a union bound. This is impossible. The transitive ball bound is [Pillar 2, Theorem 3](../astra_datg2_nonnormal_operator_resolvent_lovasz_allq/report.md), in the symmetry setting of [Pillar 26, Theorem 2](../astra_datg26_continuum_extremizer_u0_and_variational_allq_strike/report.md). Each orbital outside \(H\) contributes its actual number of arcs of \(D\) times \(1-B_{xy}\ge1/q\) to \(L\). This bounds even the number of exceptional arcs by \(qL\). Uniform row mass on \(U\) gives each column at most \(a/|U|\), since \(H\) has both degrees \(d\).

If \(v=1\), then \(|U|=a\). Columns off \(U\) score strictly below one, so every optimal column law \(w\) is supported on \(U\) and every row in \(U\) binds. In \(M_{D[U]} w_U=\mathbf1\) the determinant and all Cramer numerators are one modulo \(q\). Thus every coordinate there is positive. Every column in \(U\) must now bind against the uniform row law, requiring all \(d\) predecessors in \(H\) to be present in \(D[U]\). Counting edges forces all \(H\)-successors internal as well. A balanced graph has no edges between strong components, by summing degrees on a source component and iterating. Each component of \(H\) is transitive and has at least \(a\) vertices by the same ball bound. Hence \(U\) is one component. Its uniform law is the unique solution. The outside rows must then hit at least \(\lceil a/q\rceil=d+1\) points there. Conversely these conditions certify equality with the two uniform laws on \(U\). The classification is [Pillar 39, Theorem 1](../astra_datg39_directed_nonabelian_harmonic_analysis_uncertainty_allq/report.md), applied to that component. \(\square\)

A local version uses a symmetric generating law \(\nu\) on \(G\). When the invariant complement is nonzero, let \(\gamma\) denote the least eigenvalue of \(I-\mathbb E_\nu\operatorname{Ad}\sigma\) off the invariant matrices. Then \(2\gamma L\le\mathbb E_\nu b(\sigma)\). Indeed the quadratic form is half the mean squared displacement, and its kernel consists precisely of the invariant matrices. This gives a test using the generators in (5).

For a sharp row budget take \(D=C_n+\{0\to2\}\), \(n\ge q+2\), and the rotations. Then \(H=C_n,\ k=1\). At \(n=q+2\) the budget is exhausted, the full uniform dual fails and (6) is strict by rigidity. The one-hub proof above gives primality and the unequal in- and outdegrees at 0 imply nonnormality by comparing the two Gram diagonals. In fact for all such \(n\)
\[
 v=1/Z,\qquad Z=\frac{n-1}{q+1}+\frac{1-(-1/q)^{n-1}}{(q+1)^2}.
\]
Row 0 dominates row 1 entrywise and can be dropped by the minimizer. Column 1 is then dominated by column 2. Rows \(1,\ldots,n-1\) and columns \(2,\ldots,n-1,0\) leave \(qI\) plus the unit subdiagonal. Its unit cover has entries \((1-(-1/q)^i)/(q+1)\) for \(1\le i\le n-1\). Reversal gives the packing. Both sum to \(Z\). At \(n=2q+2\) even \(qL\le n-a\) holds, since \(L=1-1/n\).

The row budget depends on the available integer slack. A fixed positive edit radius at tight order would have a different consequence, by the localization equivalence of [Pillar 31, Theorem 7](../astra_datg31_directed_stability_supersaturation_flag_limits_allq/report.md).

## 4. From overlap to a set with controlled expansion

Use a probability \(w\), writing \(a_z=w(I(z)),\ b_x=w(O(x)),\ p=\sum w_x b_x\). For \(k\ge1\) define
\[
 E_k^+=\sum_z w_z a_z^k,\qquad E_k^-=\sum_x w_x b_x^k.
\]
Independently sampling \(k\) tails, \(E_k^+\) is their expected common target mass. Thus under uniform weights the two full spectra are just the two degree distributions in moment form. In our row convention \(Ae_x\) is an incoming column. Outgoing row inner products use \(A^\top e_x\). The two-path collision with fixed ends is a different quantity, \(\|A^2\|_F^2\) at counting weights.

We will also use a tail law \(\mu\) and target law \(\nu\) separately. Write \(a_z=\mu(I(z)),\ p=\mathbb E_\nu a,\ E=\mathbb E_\nu a^2,\ e=p-E\) in that setting. Define \(\Delta(x,x')=\nu(O(x)\triangle O(x'))\). For sets of positive mass put
\[
 d_R(F,G)=\log\frac{\nu(F\cup G)}{\sqrt{\nu(F)\nu(G)}} .
\]
This is a metric modulo null sets. In the triangle through \(H\), let \(u=\nu(F\cup H),v'=\nu(H\cup G),h=\nu(H)\). Then \(\nu(F\cup G)\le u+v'-h\le uv'/h\). Separation follows from the geometric mean. Moreover
\[
 \mathbb E_{\mu^2}\Delta=2e,\qquad
 \nu(F\triangle G)\le2\nu(F\cup G)(1-\exp(-d_R(F,G)))\le2d_R(F,G). \tag{7}
\]
The identity counts opposite binary entries and the inequality uses AM–GM.

**Theorem 4 (a neighborhood form of Balog–Szemerédi–Gowers extraction).** Suppose \(p>0\), set \(\eta=E/p\), and take \(0<\theta<1\).

1. There is a common-head class \(X=I(z)\) of mass at least \(\theta\eta\) with
\[
 \frac{\nu(O(X))}{\mu(X)}
 \le \frac{U}{(1-\theta)\eta},\qquad
 U=\frac1p\sum_z\nu_z a_z\,\nu\{y:I(y)\cap I(z)\ne\varnothing\}.   \tag{8}
\]
In the common-law case one can also choose a class of mass at least \(\eta\) whose head satisfies \(w(B_{q-1}(z))\le1-\eta\) on a \(q\)-free graph. For any such head of positive weight some \(0\le j<q-1\) has
\(w(B_{j+1}(z))/w(B_j(z))\le((1-\eta)/w_z)^{1/(q-1)}\).

2. For \(0<t<1\) put \(Y=\{z:a_z\ge t\}\). The total missing mass in \(V\times Y\) is at most \(e/t\), and the total edge mass outside it is at most \(e/(1-t)\). In particular \(\nu(Y)\le p+e/t\). For \(r>0\) there is a class \(X\) of mass at least
\[
 1-\frac{e}{r\min(t,1-t)}
\]
all of whose rows differ from \(Y\) by at most \(r\) in \(\nu\)-mass. Their pairwise distances \(\Delta\) are at most \(2r\). If \(\nu(Y)>r\), their \(d_R\) are at most \(\log((\nu(Y)+2r)/(\nu(Y)-r))\). To keep the **whole** open union inside \(Y\) and still miss at most \(r\) per row, one may instead take
\[
 \mu(X)\ge1-\sum_{0<a_z<t}a_z-\frac{e}{tr},\qquad
 \frac{\nu(O(X))}{\mu(X)}\le\frac{p+e/t}{\mu(X)}                 \tag{9}
\]
whenever the mass bound is positive. For the same law this also bounds closed doubling by one plus the last ratio.

3. If the rows have positive target mass \(\mu\)-almost surely and the mean \(d_R\) between rows is at most \(\epsilon\), some row ball of radius \(r>0\) has mass at least \(1-\epsilon/r\) and diameter at most \(2r\) in that metric. Applying (7) in both directions gives a two-sided version. For common \(w\), let \(e_\pm=p-E_2^\pm\). There is a class of mass at least \(1-2(e_++e_-)/r\) with both its row and column profiles within total symmetric-difference radius \(r\) of one center. Every member agrees with the center on exterior incidences except on total mass at most \(r\).

*Proof.* Draw \(z\) with probabilities \(\nu_z a_z/p\). The mean mass of \(I(z)\) is \(\eta\), and its mean open image mass is \(U\). On classes of mass at least \(\theta\eta\) the unnormalized contribution to the first mean is at least \((1-\theta)\eta\). Taking a ratio of the sums gives (8). Alternatively take a largest class among positive-probability outcomes. No predecessor of its head lies in the indicated ball, by return exclusion. Telescope successive ball ratios.

For part 2 sum \(1-a_z\le a_z(1-a_z)/t\) on \(Y\), and \(a_z\le a_z(1-a_z)/(1-t)\) off \(Y\). The combined mean mismatch is at most \(e/\min(t,1-t)\) since the two sums use disjoint parts of \(e\). Markov's inequality gives the first class. The union of two rows costs at most \(\nu(Y)+2r\) and each has mass at least \(\nu(Y)-r\). For (9) restrict to the support of the tail law and discard every tail incident to a light nonzero column, then discard tails missing more than \(r\) of \(Y\). The union bound and the missing mass estimate suffice. In part 3 choose a center with at most the mean cost and apply Markov and the triangle inequality. \(\square\)

The theorem concerns the incidence relation itself. There is no group difference set implicit in (8). In (9) the unweighted sum over exceptional targets is material. For example take \(m\) tails with uniform tail law, a common head of target mass \(1/2\), and \(m\) private heads sharing the other half. Each row hits the common head and its own private head. This acyclic example has \(e=(1-1/m)/(2m)\), yet retaining a fraction \(c\) of the tails adds \(c/2\) to the common union. Closeness of individual rows alone cannot make this addition vanish.

### 4.1. A game test from high local overlap

For a set \(X\) of \(m\ge2\) vertices use uniform tails there and uniform targets on \(V\). In either chosen direction put
\[
 H_X=m^2 n(p_X-E_X)=\sum_z d_X(z)(m-d_X(z)),\qquad
 c_X=\max\{1,\lfloor H_X/(m-1)\rfloor\},                         \tag{10}
\]
where \(d_X(z)\) counts selected rows hitting column \(z\). Set \(c_X=1\) for singletons. One may always truncate \(c_X\) at \(m\). The direction can vary by set.

**Theorem 5 (overlap cover).** For a sinkless \(q\)-free graph of girth \(g\), let \(t_X\ge0\) give a fractional cover of the vertices, so \(\sum_{X\ni v}t_X\ge1\) at every vertex. Then
\[
                 \sum_X t_X c_X<g+\lceil g/2\rceil
                 \quad\Longrightarrow\quad v_q(D)\le1 .           \tag{11}
\]
One may replace \(g\) on the right by \(q+1\). For a sink the conclusion holds directly.

*Proof.* In a failure take an induced-minimal failure \(F\). By [Pillar 4, Lemma 13](../astra_datg4_beyond_hamidoune_submodular_isoperimetry_allq/report.md) it is strong and both neighborhood families in it are antichains. Thus \(s=|F\cap X|\) rows in \(X\) are pairwise incomparable even on the full column set. The sum of their unordered pairwise Hamming distances is at least \(s(s-1)\). Each other row contributes at least \(s\) against them if \(s\ge2\). Indeed it differs from all, or equals one and differs in at least two places from each of the others. The sum over all unordered pairs is \(H_X\), proving \(s\le c_X\). Summing with the cover gives the upper bound on \(|F|\).

We detail the lower bound since [Pillar 22, Theorem 7.3](../astra_datg22_multicover_trace_hypergraphs_and_minimal_rigidity_allq/report.md) states a stronger estimate under global minimality. Only its shortest-cycle argument is needed here. Take a shortest cycle of \(F\) of length \(b\ge g\), indexed modulo \(b\). It has no chord. Suppose there are \(k<b/2\) remaining vertices. They induce a DAG. The case \(k=0\) passes by uniform averaging. Otherwise some cycle indices send outside, by strength. Let \(S\) be those indices. An arc has private head (indegree one) exactly when its tail has outdegree one, by the two antichains. Thus \(S+1\) is precisely the set of cycle vertices receiving from outside.

From any \(i\in S\) follow an exit to a sink of the outside DAG. It has at least two cycle targets since a sole target already has a cycle predecessor. Choose a target \(j+1\) with \(j\ne i\). This gives a transition \(i\to j\) in \(S\). Every such path with \(s'\) internal outside vertices satisfies \([j-i]_b\le s'\) by closing along the cycle, including when \(j+1=i\). Consider a shortest cycle of positive transitions, allowing all such paths. Its advances sum to at least \(b\), so two paths meet outside. Exchange suffixes at that meeting. The DAG prevents repetitions. This splits the list into two shorter cyclic lists. Any list of length at least two still has distinct indices and positive advances, contradicting minimality. The original cycle must therefore have length two, impossible since its advances sum to \(b>2k\). This proves \(|F|\ge b+\lceil b/2\rceil\) and (11). \(\square\)

In particular exact twins cost one, and \(H_X<2(m-1)\) still costs one. The conclusion uses induced incomparability, without contracting an approximate module. This distinction is relevant to the exact module dichotomy for continuum maximizers in [Pillar 26, Theorem 6](../astra_datg26_continuum_extremizer_u0_and_variational_allq_strike/report.md).

**A prime high-overlap family.** In cyclic order take cells \(U,P,L\), followed by \(q-2\) singletons. Let \(U\) have two vertices, \(L=[t]\), and \(P=\binom{[t]}2\), \(t\ge5\). Use only forward joins to the next cell, complete except that one edge of \(U\to P\) is omitted and a pair in \(P\) hits its complement in \(L\). Every vertex has a predecessor and a successor. All vertices can reach \(U\) and every arrival from its preceding cell can reach all of \(U\), so the graph is strong. Its girth is \(q+1\). A proper module meeting two cells is impossible, since an entering edge would have to reach members in different cells. Within each nonsingleton cell, distinct outgoing or incoming signatures distinguish all pairs. The graph is prime and nonnormal (the two vertices in \(U\) have equal indegrees and different outdegrees). Use incoming profiles on \(U,P\) and outgoing profiles on \(L\). The three defects \(H_X\) are \(0,|P|-1,0\). The cover costs \(q+1\). With \(q\) fixed and \(t\to\infty\), \(E_2^+/p\to1\) under uniform weights. Indeed almost all edges go from \(P\) to \(L\) and every head in \(L\) has indegree \(\binom{t-1}2\sim n\). The largest indegree makes the uniform dual fail for large \(t\).

## 5. Directed uniformity and exact evaluation

A matrix has two arguments. Higher additive cubes on a step set, as in [Pillar 39, §8.2](../astra_datg39_directed_nonabelian_harmonic_analysis_uncertainty_allq/report.md), use extra structure. We specify two graph-intrinsic conventions. Both retain the source and target roles. Work with real \(f\), usually \(A-p\) with \(p\) the edge density for the given independent vertex laws. Define
\[
 c(x,x')=\mathbb E_y f(x,y)f(x',y),\qquad
 b(x,x')=\mathbb E_y f(x,y)^2f(x',y)^2.
\]
The **rectangular norm** \(R_k^{2m}=\mathbb E_{x,x'}c(x,x')^m\), \(m=2^{k-1}\), \(k\ge2\), uses the alternating \(K_{2,m}\), all arrows from the pair to the \(m\) targets. This belongs to the [graph norm framework of Hatami](https://arxiv.org/abs/0806.0047). In particular \(R_2^4\) is the squared Hilbert–Schmidt norm of \(FF^*\) for the integral operator \(F\) with kernel \(f\). Equivalently \(R_2\) is its Schatten 4-norm. For the mixed rectangular inequality, integrate each column pair first. Hölder in the two tails reduces to the \(L^m\)-norms of the mixed correlations of two functions \(f_1,f_2\). Expanding the even power and applying Cauchy–Schwarz in the \(m\) targets bounds each such norm by \(R_k(f_1)R_k(f_2)\). Multilinear expansion gives the triangle inequality. Positivity follows from the diagonal on positive atoms. The norms increase with \(k\) by power means. Use full-support laws or work modulo null entries.

For **permutation cubes** use uniform vertices, and lift to a genuine \(k\)-variable function
\[
 F_k(x,y,\sigma_3,\ldots,\sigma_k)=f(x,\sigma_3\cdots\sigma_k y)
\]
on two vertex spaces and \(k-2\) independent uniform permutation spaces. Define \(U_k(f)^{2^k}\) by taking two independent copies of each variable and averaging the product over all \(2^k\) corners of this lift. These are Gowers box norms of the specified lifts. No enumeration or group operation on the vertices is chosen. One may also reverse all arcs and apply the same definitions.

**Theorem 6 (cube calculus).** Both hierarchies start at \(u=U_2=R_2\), and \(U_{k+1}\ge U_k\). For \(n>1\),
\[
 U_3^8=\mathbb E_{x,x'}\left[c^4+\frac{(b-c^2)^2}{n-1}\right],
 \qquad R_3^8=\mathbb E_{x,x'}c^4.                                \tag{12}
\]
For a single point take the evident constant norm. At every order the uniform norms depend only on the multiset over pairs \(x,x'\) of the histograms of \(f(x,y)f(x',y)\) over \(y\).

*Proof.* In a mixed box average, fixing the other coordinates makes the two faces in one coordinate independent. Apply Cauchy–Schwarz to the two face averages in the remaining variables. Each resulting squared face average is the box expression with that face duplicated. Repeating on the other coordinates bounds the mixed expression by the product of the individual norms. This proves the triangle inequality by expansion, and a squared face average proves nonnegativity. When the last coordinate is a new permutation, the old cube averaged with this permutation fixed has its old value, by a change of the two \(y\)'s (rightmost permutation). Jensen on the squared face average proves monotonicity. Thus positivity follows from \(U_2\).

Fix \(x,x'\), write \(a_y=f(x,y)f(x',y)\). Conditional on \(y_0=y_1\), the expectation of \(a_{\sigma y_0}a_{\sigma y_1}\) is \(b\). Otherwise it is \((nc^2-b)/(n-1)\). Averaging the squares gives (12). In a higher cube the remaining product after pairing the \(x\)'s depends only on \(a\). A relabeling of \(a\) is absorbed into both copies of the leftmost permutation, or into the target variables at order two. \(\square\)

**Three orientations.** In uniform matrix normalization the alternating square, diamond and directed return respectively have totals
\[
 n^{-4}\|ff^\top\|_F^2,\quad n^{-4}\|f^2\|_F^2,\quad
 n^{-4}\operatorname{tr}(f^4)
\]
where \(f^2\) here is matrix multiplication. The diamond uses two forward paths with common start and end. The absolute return is at most the diamond by Cauchy–Schwarz. The diamond is at most the alternating square since its numerator is \(\langle f^\top f,ff^\top\rangle_F\). The latter gap is exactly \(\|f^\top f-ff^\top\|_F^2/(2n^4)\). Thus even equality of the first two is a normality condition. All counts allow repeated vertices.

### 5.1. Intervals, cyclic joins and unequal substitutions

For any pair of rows with out-masses \(r,s\) and common mass \(t\), the four probabilities in order \(11,10,01,00\) are
\[
 (t,r-t,s-t,1-r-s+t).
\]
Take their dot product with \(((1-p)^2,-p(1-p),-p(1-p),p^2)\) for \(c=t-p(r+s)+p^2\), and with the entrywise squares for \(b\). In particular write \(b_p(t)\) for this second dot product when \(r=s=p\). Define
\[
 \mathcal A_{N,d}\phi=\frac{\phi(d/N)+2\sum_{j=1}^{d-1}\phi(j/N)
                       +(N-2d+1)\phi(0)}{N}.
\]
For \(I(N,d)\), \(N=qd+1\), \(p=d/N\), the exact answers are
\[
 \begin{split}
 U_2^4&=\frac{2d^3+d}{3N^3}-p^4,\qquad
 R_k^{2m}=\mathcal A_{N,d}[(t-p^2)^m],\\
 U_3^8&=\mathcal A_{N,d}\left[(t-p^2)^4+
     \frac{(b_p(t)-(t-p^2)^2)^2}{N-1}\right].                     \tag{13}
 \end{split}
\]
The distribution of \(t\) follows by intersecting two length-\(d\) intervals at each displacement. The fourth moment agrees with Pillar 39, §8.1. On \(C_g[E_h]\), \(g>q\), use \(\mathcal A_{g,1}\), \(p=1/g\), **replacing the correction denominator by \(gh-1\)**. Two rows have common mass \(1/g\) exactly when they are in the same cell. Thus \(U_2^4=(g-1)/g^4\). The permutation cube sees replication even where the rectangle does not.

For \(G[H_i]\) let \(\rho_i\) be the cell probabilities, \(e_i=\sum_{j:i\to j}\rho_j\), and \(r_x^i,t_{xx'}^i\) the internal row and intersection masses in normalized child laws. Then \(r_x=e_i+\rho_i r_x^i\), \(p=\sum_x w_x r_x\), and
\[
 t_{xx'}=
 \begin{cases}
 e_i+\rho_i t_{xx'}^i &x,x'\in V_i,\\
 \sum_{h\in O_G(i)\cap O_G(j)}\rho_h+
  [j\to i]\rho_i r_x^i+[i\to j]\rho_j r_{x'}^j &x\in V_i,\ x'\in V_j,\ i\ne j .
 \end{cases}                                                       \tag{14}
\]
Each target cell contributes either its full mass, an internal mass, or zero, proving the formula. Use (12) with the **global** center and order for uniform cubes. The same data give all rectangles for arbitrary positive laws and \(E_k^-\) by averaging \(r_x^k\), with the reverse calculation for \(E_k^+\). The row triples retain exactly the information needed for the histogram evaluation, even for nonregular children.

### 5.2. Comparison with an additive cube when labels are available

For clarity, on \(I(N,d)\) the usual additive \(U^2\) of the centered step function has the first value in (13) as its fourth power. The usual additive \(U^3\) admits the following separate two-sum evaluation. Write \(J=[1,d]\subset\mathbb Z/N\), and for each \(a\) take the ordered list
\[
 (T_1,T_2,T_3,T_4)=(J\cap(J-a),J,J-a,\mathbb Z/N),\qquad
 \lambda=(1,-p,-p,p^2).
\]
Then
\[
 \|1_J-p\|_{U^3_{\rm add}}^8
 =\frac1{N^4}\sum_{a,b\in\mathbb Z/N}
    \left(\sum_{i,j=1}^4\lambda_i\lambda_j
                 |T_i\cap(T_j-b)|\right)^2 .
\]
All sets are circular intervals or empty, so the entries require only endpoint comparisons after cutting at zero. This specializes the opposite-face formula of [Pillar 39, equation (19)](../astra_datg39_directed_nonabelian_harmonic_analysis_uncertainty_allq/report.md), since the product along an \(a\)-edge is \(\sum_i\lambda_i1_{T_i}\). For \(C_g[E_h]\) use \(N=g,d=1\), as the increment mask on \(\mathbb Z/g\times\mathbb Z/h\) ignores the second coordinate. The permutation version in (12) instead makes sense for every substitution and requires no choice of increment labels.

## 6. Return estimates and two low-energy tests

Use a common law \(w\) and \(F\) the integral operator of \(f=A-p\) on \(L^2(w)\), so \(Fh(x)=\sum_y w_y f(x,y)h(y)\). Write \(\Pi h=\mathbb E_w h\), interpreted as a constant function. Put
\[
 s=p(1-p),\quad a^2=E_2^--p^2,\quad b^2=E_2^+-p^2,\quad
 u=R_2(f),\qquad T_\ell=\operatorname{tr}(p\Pi+F)^\ell .
\]
Here \(a,b\) are nonnegative scalars, distinct from the pair functions in §5. The trace is exactly the independently weighted directed closed-walk density. We give finite-size and density-dependent bounds separately.

**Theorem 7 (uniformity obstructions).** With uniform vertices and \(n>1\), for \(m=2^{k-1}\)
\[
 R_k^{2m}\ \ge\
 \frac1n\left(s^m+\frac{|nb^2-s|^m}{(n-1)^{m-1}}\right).            \tag{15}
\]
For an oriented graph with \(p>0\), equality holds exactly for regular graphs in both directions with constant off-diagonal row codegree. In particular \(U_2^4\) has the bound (15) at \(m=2\), and \(U_3^8\) has (15) at \(m=4\) plus the exact nonnegative correction in (12).

For any common law and integer \(\ell\ge3\), let
\[
 P_\ell=\sum_{\substack{1\le j<\ell,\ t\ge1\\2t\le j,\ t\le\ell-j}}
 \frac{\ell}{t}{j-t-1\choose t-1}{\ell-j-1\choose t-1}
 p^{\ell-j}(ab)^t u^{j-2t}.
\]
Then
\[
 |T_\ell-p^\ell|\le P_\ell+
 \begin{cases}
 \sqrt{s}\,u^2 &\ell=3,\\
 u^\ell &\ell\ge4 .
 \end{cases}                                                       \tag{16}
\]
In (16) one can replace \(ab\) by \(u^2/\sqrt2\), then \(u\) by any higher norm above it. Hence **strictly less than \(p^\ell\)** on the right for any \(3\le\ell\le q\) forces a cycle of length at most \(q\). For \(p>0\) the increasing right side after replacement gives an explicit positive root threshold. For instance every \(q\)-free graph of density \(p>0\) throughout the range \(q\ge3\) satisfies
\[
 u^2\ge p^3/(\sqrt{s}+3p/\sqrt2).
\]
For regular graphs with uniform vertices all mixed terms vanish, giving \(u^4\ge p^5/(1-p)\) whenever the third return is forbidden and \(u\ge p\) whenever a return of length at least four is forbidden. In the uniform setting any increasing density-only lower bound can use \(p\ge\delta^+/n\). The displayed third-return bound is increasing since after dividing by \(p^3\) both denominator terms decrease.

*Proof.* The mean of the diagonal correlations \(c(x,x)\) is \(s\), and the mean over all pairs is \(b^2\). Apply Jensen separately on and off the diagonal. Equality requires constant diagonal and constant off-diagonal. The diagonal is \(p^2+(1-2p)|O(x)|/n\), so \(p<1/2\) forces constant row degree. Now \(F\mathbf1=0\), hence the Gram is singular. A constant diagonal and off-diagonal matrix is singular only if the rows coincide or the constant direction is in its kernel. Identical rows would be zero by looplessness. Thus \(F^*\mathbf1=0\), proving column regularity. The converse follows from the codegree formula.

Expand the trace in cyclic binary words. A mixed word with \(j\) letters \(F\) has \(t\) positive runs between blocks of \(\Pi\). A singleton run vanishes since \(\langle\mathbf1,F\mathbf1\rangle=0\). A run of length \(r\ge2\) contributes at most \(ab\,u^{r-2}\), by taking the two end vectors and bounding the operator norm by \(u\). Mark one run start in \(\ell\) ways, compose the \(j\) letters into parts of size at least two and the other letters into positive parts, then divide by \(t\). This gives \(P_\ell\). For the pure term, \(\|F^2\|_{HS}\le u^2\) by the diamond inequality, valid in weighted orthonormal coordinates. Pair with \(F\) of Hilbert–Schmidt norm \(\sqrt{s}\), or with \(F^{\ell-2}\) of Hilbert–Schmidt norm at most \(u^{\ell-2}\) when \(\ell\ge4\). Finally write \(F\) in constant and mean-zero blocks. Its scalar block is zero and its two off-diagonal vectors have lengths \(a,b\). In \(FF^*\) the scalar block is \(b^2\), and the other diagonal block dominates the rank-one matrix of the vector of length \(a\). Thus \(u^4\ge a^4+b^4\ge2a^2b^2\). This proves (16). \(\square\)

**Sharpness and the first cutoff.** Directed cycles of order \(n>q\) attain (15) at every order. Among regular graphs it reads \(s^m(1+(n-1)^{1-m})/n\). Even at positive limiting density there is no dimension-free positive \(U_k/p\) threshold forcing a two-cycle. For primes \(N\equiv3\bmod4\) use differences that are nonzero squares. There are arbitrarily large such primes by factoring four times a product of previously found primes minus one. Since \(-1\) is a nonsquare, this is a regular tournament. Distinct rows have \((N-3)/4\) common targets. Indeed the quadratic character correlation is \(-1\) by the bijection \(y\mapsto(y-x)/(y-x')\) off \(x'\) onto the field minus 1. Expanding the two square indicators off the two exceptional points gives the claim, since the two omitted linear character values cancel. Thus (15) is attained. For each fixed cube order, the two target copies under the \(2^{k-2}\) words of permutations are pairwise equal with probability \(1/N\) for each distinct pair of positions. For different words expose a permutation used in just one word, and for the same word use the independent initial targets. Outside collisions the tuple is uniform over distinct values by simultaneous relabeling. Sampling with replacement differs on bounded products by \(O_k(1/N)\) by the union bound. Hence \(U_k^{2^k}=R_k^{2^k}+O_k(1/N)\), which tends to zero here. This also explains why a quantitative bound for every \(q\) must acknowledge the two-cycle endpoint. The sharpness assertion concerns (15). Optimal mixed-word coefficients remain open.

### 6.1. Accumulating the forbidden moments

For a \(q\)-free graph with both degrees \(d>0\) and no codegree assumption, put \(p=d/n\). One has the further all-horizon bound
\[
                  (u/p)^4\ge \tfrac12\lfloor q/4\rfloor .           \tag{17}
\]
Indeed \(A/d\) is a contraction by Jensen. On the mean-zero space its eigenvalues \(\lambda_i\) satisfy \(\sum_i\lambda_i^j=-1\) through \(q\), by the forbidden traces. For \(L=\lfloor q/4\rfloor\) and \(|z|\le1\),
\[
 \operatorname{Re}\sum_{j=1}^L(1-j/(L+1))z^j\ge-|z|/(1+|z|).
\]
On the circle one plus twice the real sum is \(|\sum_{r=0}^L z^r|^2/(L+1)\), nonnegative of mean one. Its Poisson average at radius \(r<1\) is at least \((1-r)/(1+r)\) by the minimum of the Poisson kernel, giving the inequality also inside. Sum at \(z=\lambda_i^4\). The left side totals \(-L/2\), and \(\sum|\lambda_i|^4\le(u/p)^4\) by triangularizing and retaining the squared Gram diagonal. The normalized fourth power on \(C_{q+1}\) is \(q\), so the order in \(q\) is sharp. This controls a sum of singular moments. The minimum non-Perron eigenvalue radius \(1/d\) at free order in [Pillar 18, §2](../astra_datg18_directed_expanders_mixing_cutoff_allq/report.md) controls a different quantity.

### 6.2. A computable certificate on the original graph

**Corollary (low energy and box tests).** Suppose the graph is sinkless and \(q\)-free. Set
\[
 c=1-\frac{2}{2q-1},\quad h=\lfloor1/c\rfloor,\quad
 R^2=n\big(hc^2+(1-hc)^2\big)-1 .
\]
If \(nc\le1\), weighted CH holds. Otherwise each of
\[
       \frac1n+q(p+bR)\le1,\qquad
       \frac1n+q(p+uR)\le1                                         \tag{18}
\]
suffices, using uniform statistics. Higher norms can replace \(u\). The first test is stronger since \(b\le u\).

*Proof.* Suppose all scores of a probability \(w\) exceed one. It cannot be concentrated on one point, since that point would score one. At \(x\) set \(s_x=w(O(x))>(1-w_x)/q\). Average the scores of those successors against their unnormalized \(w\)-masses. No successor sends back to \(x\). Internally each unordered pair contributes at most \(q w_iw_j\) and diagonal terms sum to \(\sum w_i^2\), so the internal contribution is at most \(q s_x^2/2\). Thus
\[
 s_x<q s_x^2/2+q s_x(1-w_x-s_x),\qquad
 1<(q-1/2)(1-w_x).
\]
Every \(w_x<c\). Filling the cap greedily maximizes the squared norm, since transferring mass from a smaller to a larger coordinate until one hits a bound increases the sum of squares. Hence \(\|nw-\mathbf1\|_{L^2(\mathrm{unif})}\le R\). Uniform averaging of the scores gives at most \(1/n+q(p+\langle F^*\mathbf1,nw-\mathbf1\rangle)\), proving (18). \(\square\)

On the prime chord family of §3, \(p=(n+1)/n^2,\ b^2=(n-1)/n^4\), so the energy test works for \(n\ge3q+2\). The raw alternating count is \(n+5\) (one enlarged diagonal square and two cross terms beyond the cycle count). Thus \(u\le(n+5)^{1/4}/n+p\le3n^{-3/4}\) for \(n\ge5\), and \(R\le\sqrt n\). For example \(n\ge(5q)^4\) suffices for the box test.

There is also a version using the cycle-law polytope \(\mathcal C(D)\) of [Pillar 25, Theorem 7](../astra_datg25_directed_hypergraphs_tensors_and_higher_spectral_allq/report.md). Its one-edge consequence gives \(p_\pi>(1-1/g)/q=c_0\) for some \(\pi\in\mathcal C(D)\) if \(v>1\). Thus if at every such law \(u_\pi^4\le c_0^2(1-c_0)^2/n\), weighted CH holds. Indeed for any law, diagonal terms give \(u_\pi^4\ge\sum_x\pi_x^2 c(x,x)^2\ge p_\pi^2(1-p_\pi)^2/n\), and orientation gives \(p_\pi<1/2\). One can also exclude \(p_\pi>c_0\) using (16) after substitution of \(u_\pi^2/\sqrt2\) for \(ab\), testing that its right side at \(c_0\) is at most \(c_0^\ell\) for some allowed \(\ell\). After division by \(p^\ell\) each nonzero term decreases strictly with \(p\). These tests use one common law at a time. They do not infer directed returns from an alternating-square count alone.

## 7. Simultaneous blindness at the game boundary

The next construction modifies the source reflection of [Pillar 33, Theorem 8](../astra_datg33_directed_random_matrix_theory_girko_and_typical_qfree_allq/report.md) and [Pillar 39, Theorem 9](../astra_datg39_directed_nonabelian_harmonic_analysis_uncertainty_allq/report.md). Complementary targets balance the individual row degrees. An entrance and distinct exits make the graph strong and prime without an outer product.

**Theorem 8 (a prime pair).** For every \(q\ge2\) there are strong prime nonnormal \(q\)-free graphs \(D_0,D_1\) of order \(2q+9\) with the same

* labeled in- and outdegrees, hence both uniform overlap spectra at all orders,
* \(\alpha_r\) and its minimizers for every positive radius,
* \(R_k,U_k\) for every \(k\ge2\), centered or raw, in either direction,
* all alternating \(K_{a,b}\) homomorphism and injective counts, all directed diamond totals and all traces of words in the adjacency and its transpose.

Yet \(v_q(D_0)=1\) and \(v_q(D_1)=(1+1/(N^2h))^{-1}<1\), with \(N=2q+1\) and the positive rational \(h\) specified below.

*Construction.* Use a parameter \(d\ge2\) for later use, with \(d=2\) in the theorem. Start with the core \(B=I(N,d)\), \(N=qd+1\), indexed from 0. Add \(u\), four vertices \(S=\{s_0,s_1,s_2,s_3\}\) and three vertices \(t_1,t_2,t_3\). Write \(J=[1,d]\) and \(h_1=d+1,h_2=d+2,h_3=2d+1\), reducing core sites modulo \(N\). Add the following arcs and no others.

* The sole core entrance is \(0\to u\). The vertex \(u\) sends to \(J\cup\{h_1\}\) and all of \(S\).
* Every \(s\in S\) sends to \(J\). Each \(t_i\) sends to \(J\cup\{h_i\}\).
* In state 0 the sources in \(S\) hitting \(h_i\) are \(\{s_0,s_i\}\), and those hitting \(t_i\) are the complementary pair. In state 1 interchange the two pairs for each \(i\).

We allow extra common exits from \(S\) to any subset of \([d+3,2d]\), empty when \(d=2\).

*Geometry.* Every vertex reaches the core and is reached from it. A closed walk entirely inside the core needs at least \(q+1\) steps, and the exterior is acyclic. A core excursion starts at 0. Returning through \(u\) alone advances at most \(d+1\le2d\), through \(u,S\) at most \(2d+1\), and through \(u,S,t_i\) at most \(2d+1\). Use the positive integer representative even if \(2d+1=N\). In every case the advance is at most \(d\) times the length. A closed walk therefore has positive total advance divisible by \(N\), proving freeness.

For primality at \(d=2\), the core is prime. For a pair at clockwise distance \(2\le j\le\lfloor N/2\rfloor\), the predecessor of the first distinguishes them and is forced into any module containing both. A consecutive pair \(i,i+1\) forces \(i+3\) by outgoing incidence, then \(i+2\) since \(i+1\) reaches it and \(i+3\) does not. Iterate. A module intersects the core in a module. If it contains the core, it contains \(u\) since only 0 sends to \(u\) from the core. Every \(s\) is then forced by \(u\to s\) and the absence of core arcs into \(S\). Each \(t_i\) is forced by its nonempty proper core exit set. If it contains exactly one core point, at least one of that point's two core predecessors distinguishes it from any exterior member. In a disjoint module \(u\) is distinguished by the entrance, and with \(u\) outside, \(S\) and the \(t_i\)'s cannot mix. Within each class the core exit sets are distinct. Finally each \(s\) has indegree one and outdegree five, proving nonnormality.

*Matching statistics.* Each \(s\) chooses exactly one of \((h_i,t_i)\) for each \(i\). The degrees are unchanged on every label. With \(Q=J_4/2-I_4\) on \(S\) (here \(J_4\) is all ones) and identity elsewhere, \(Q\) is orthogonal and fixes constants. It complements the two-element column supports on \(S\), and incoming columns indexed by \(S\) are identical. Thus globally
\[
                         A_1=QA_0=QA_0Q .                          \tag{19}
\]
This proves the trace and diamond assertions also after centering. It preserves \(\mathbf1^\top W(A,A^\top)\mathbf1\) for each word \(W\), so even arbitrarily oriented path and cycle homomorphism counts match at all lengths. Column Gram matrices agree entrywise.

For a tuple of rows all in \(S\), the switch is just the simultaneous exchange of the three column pairs. If a tuple has an exterior-to-\(S\) row, such rows hit no \(t_i\), and together have at most two **common** optional heads. In fact no individual such row hits all three, since a length-\(d\) core interval cannot contain both \(d+1\) and \(2d+1\), and the other rows hit at most one. On any two optional coordinates the four source signatures give each binary pair once in either state. Permute the \(S\)-entries of the tuple to match the signatures on the relevant coordinates, leaving the other rows fixed. This bijection preserves repetitions and the number of common targets. Taking powers or falling factorials proves the two biclique assertions. For injective counts the common targets already avoid all chosen tails by looplessness.

In particular for row pairs the bijection preserves each row size and the intersection. These data determine the entire histogram in Theorem 6. For reversed pairs use the unchanged column Gram matrix. All box assertions follow. Proposition 1 gives the magnification assertion.

*Exact game.* We give the certificates for general \(d\). If every exterior row hits at least \(d+1\) core sites, uniform mass on the core works on both sides since \(q(d+1)\ge N\) and an exterior column receives at most one core arc. This applies to state 0 and to either state with a common extra exit.

In state 1 with no extra, \(s_0\) hits only \(J\) in the core. Put
\[
 R=(I+qB)^{-1},\quad b=q\mathbf1_J,\quad a^\top=b^\top R
    =e_0^\top-e_0^\top R,\quad h=\max_i a_i,\quad
 a_j=h,\quad \tau=1/(Nh).
\]
The inverse exists by reduction modulo \(q\). From \(a^\top(I+qB)=b^\top\) and column sums \(N\) we have \(h\ge q/N\), hence \(\tau\le1/q\). Define on the core
\[
 x=N^{-1}\mathbf1+\tau R e_j,\qquad
 y=N^{-1}\mathbf1-\tau a .
\]
Extend \(x\) by zero, \(y\) by \(\tau\) at \(s_0\) and zero elsewhere. All entries are nonnegative since every entry of the circulant \(R\) is at least \(-h\) by its zeroth row. Core cover scores are \(\mathbf1+\tau e_j\), and all new rows cover since \(b^\top x=qd/N+\tau h=1\). On core columns the contribution \(\tau b\) cancels the subtracted term in the packing. The column \(u\) receives \(q y_0\le1\) since core column 1 already receives that much. Columns \(s_i\) receive at most \(\tau\), and columns \(t_i\) at most \(q\tau\). Both masses equal \(1+\tau/N\) using \(R\mathbf1=R^\top\mathbf1=\mathbf1/N\). This proves the values. \(\square\)

The matching of moments uses the uniform law. Requiring the same \(E_2^+(w)\) as a function of **every labeled law** would determine \(A\) itself. By homogeneity the simplex determines the polynomial, in which the coefficient of \(w_x^2w_z\), \(x\ne z\), is \(A_{xz}\) by looplessness.

### 7.1. Any finite motif horizon

**Corollary (bounded patterns).** Given any integer \(L\ge1\), there are strong \(q\)-free graphs of equal order matching all directed homomorphism, injective and induced counts on patterns with at most \(L\) ordered pairs tested (present or absent). They also match all the statistics of Theorem 8. Their values are one and strictly below one, respectively. Primality is claimed only for the small pair.

*Proof.* Put \(m=L+1,\ d=m+2,\ g=q+1\). Use the \(m\)-fold lexicographic power of \(C_g\) as base. Slots are words \(z\in(\mathbb Z/g)^m\), with arcs determined at the first differing coordinate. Put one gadget of §7 in each slot. Use the common extra exit \(d+2+i\) precisely when \(z_i\ne0\), for \(1\le i\le m\). In graph A switch exactly the slots with \(\sum z_i=1\bmod g\), in graph B exactly those with sum zero. All joins remain complete. The only slot without extras is 0. Strength and freeness follow by projection. Each slot still has matching labeled degrees and its own reflection fixing constants. These reflections respect complete joins. For the common-target argument, external rows from another slot see either all or none of a chosen slot. Apply the proof slotwise to local rows, using the three column exchanges when only \(S\) is locally represented. This preserves pair histograms and all alternating counts as before.

Fix the internal gadget label of each pattern vertex. A tested pair can consult at most one extra-exit coordinate, determined solely by its internal labels. Choose an unused coordinate \(j\). Translate **all** assigned slots by \(-e_j\). This preserves equality, the outer adjacency, and all consulted extra exits, and carries the switching rule of A to that of B. The map is bijective for these fixed labels, preserves distinctness and works for absent edges too. Summation proves the assertion. In particular fixing a vertex horizon \(r\) and using \(L\ge r(r-1)\) matches every induced pattern through that order.

For the values, evaluate the substitution from the bottom up. At a cycle node with child values \(0<c_i\le1\), the unit cover recurrence is
\[
                 x_{i+1}=(1-c_i x_i)/q .                           \tag{20}
\]
Each map sends \([0,1/q]\) into \((0,1/q]\) and has Lipschitz constant at most \(1/q\). The cyclic composition has a unique fixed point there, rational by the affine formula. The reverse recurrence gives a positive unit packing of the same mass by pairing the two equalities. Summing gives \((q+1)\sum x_i=g+\sum(1-c_i)x_i\), so the node value \(1/\sum x_i\) is one exactly when all children have value one. Graph A has only such children. In graph B the distinguished slot has the smaller value from Theorem 8 and the strict loss propagates up its ancestral path. Equations (19)–(20) and the unit certificates give exact evaluation without expanding the tower. \(\square\)

This strengthens the finite-information separation in a different direction from the flag horizon discussion of [Pillar 31, Theorem 8](../astra_datg31_directed_stability_supersaturation_flag_limits_allq/report.md). Even on the side \(v\le1\), a fixed finite motif list cannot recognize equality. The size of the graph depends on the horizon. There is no assertion about two fixed finite graphs matching patterns of unbounded size.

## 8. Verification and scope

Run [the standalone verifier](verify_astra_datg44.py) from the project root.

~~~bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg44_directed_additive_combinatorics_plunnecke_bsg_gowers_allq/verify_astra_datg44.py
~~~

Only integers and rational numbers enter the mathematical checks. Norms are compared by their even powers, and logarithmic distances by multiplicative inequalities after clearing denominators. The packing simplex uses rational pivots and checks the recovered cover and packing against the original incidence lists. The switch and chord certificates are also built from their formulas independently of the simplex. Primality is tested by starting with each pair and repeatedly adjoining outside vertices distinguishing members. Any module containing the pair must contain that closure.

| Check | Finite coverage |
|---|---|
| Magnification | All sets and equality cases on interval orders through 11 in the tested grid, 14 weighted propagation tests, four colored layer systems, 14 alternating Hall packings and 49 orbital comparisons |
| Overlap and game | 24 weighted extractions, 14 multiplicative distance tests, seven prime high-overlap and seven low-energy parameter choices, 299 cover and packing pairs across the suite |
| Substitution | 17,338 individual ball images on seven unequal substitutions, internal and cross-cell profile formulas with two laws, and 429 cyclic equalizers including the towers |
| Uniformity | 28 interval and cyclic-join profiles, seven literal permutation averages, 16 independent eight-factor additive cube comparisons, 132 forbidden trace expansions and six tournament equality controls |
| Blindness | Nine prime pairs at \(q=2,3,4,5,6,7,8,11,14\), all common-target subset histograms for the three smallest pairs, 73 reflection checks including larger gadgets, six finite-horizon pairs with four fully expanded graphs |

For the large chord the row intersection histogram is evaluated symbolically in \(n\). For the largest towers the verifier checks the translation on coordinates, the individual gadget certificates and the bottom-up game calculation. It does not enumerate all patterns. The quantified conclusions are paper proofs. These computations give reproducible finite checks, with no claim of Lean certification or literature-wide priority.

Two distinctions limit the conclusions. First, a large overlap moment is a statement about columns sampled with a specified law. Controlling the full expansion of similar rows costs the exceptional incidences in (9). Second, the positive game certificates depend on locations of exceptional rows, a cover by specified classes, or a quantitative norm threshold. The prime pair precludes recovering the sharp value from the listed global summaries. Both members satisfy weighted CH. The construction gives no counterexample to CH, and the criteria do not exhaust all \(q\)-free graphs.

