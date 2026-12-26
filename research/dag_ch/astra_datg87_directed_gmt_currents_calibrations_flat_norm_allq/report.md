# Directed currents, calibrated fillings and the weighted girth game

**Pure DATG · Pillar 87 · Every integer \(q\ge2\)**

## Abstract

The mass of a smallest nonzero integral circulation equals girth. Its filling can be infinite, even at the sharp girth threshold. We compute the obstruction on circular intervals, describe how a neighboring block kills it under substitution and distinguish the Plateau profile from cut profiles and Whitney flat mass. In the circle limit the flat gauges converge on arbitrary signed densities. The proof transfers bounded measurable calibrations to finite grids using independent perturbations within cells.

We realize the weighted game as a calibrated packing and as distance to a positive cycle cone. Two sufficient conditions use the least perimeter and the least positive filling area of exterior links. They are incomparable on strong prime examples with a unique saddle and arbitrarily large least denominator. A separate construction keeps cut and filling data and dipole spectra fixed while varying the value. We give sharp recovery thresholds.

Two comparisons have intrinsic limits. Whenever weighted CH holds, the unrestricted allowance systems of Pillar 49 can encode a rational winning law by clearing denominators. The numerical excess of Pillar 26 cannot be positive for oriented kernels at cutoff two. We prove the relevant impossibilities alongside the strict separations. This paper leaves unrestricted Caccetta–Häggkvist open.

## 1. Currents and calibrations

### 1.1 The complex and the units

A digraph is finite, nonempty, simple and loopless. Write \(V,E,A,n\) for vertices, arrows, adjacency in tail rows and order, and \(O(x),I(x)\) for successors and predecessors. Put \(g=q+1\). Membership in \(\mathrm{QFree}(q)\) excludes directed circuits of lengths \(1,\ldots,q\). A closed walk contains a simple cycle by cutting at repeats, so the same exclusion holds for positive closed walks. In particular there are no opposite arrows.

We use the **ordered directed flag complex**. A \(k\)-flag \([x_0,\ldots,x_k]\) has arrows from every earlier to every later entry. Real currents are coefficient arrays on these flags, integral currents have integer coefficients, and positive currents have nonnegative coefficients. We retain signs even though opposite flags are absent. Deletion with alternating signs gives
\[
 \partial[x_0,\ldots,x_k]=\sum_{i=0}^k(-1)^i[x_0,\ldots,\widehat{x_i},\ldots,x_k],
 \qquad \delta=\partial^\top .                                      \tag{1}
\]
Set \(\partial_0=0\). Two deletions in opposite orders cancel, so \(\partial^2=\delta^2=0\). These chains also lie in the regular path complex since every face is allowed. We use only flag faces for fillings. Combinations of paths with cancelling missing shortcuts in a larger complex can change the answer.

Use costs \(a_\sigma,b_\sigma>0\) in the forward and negative directions. Unless specified, they are \(1,2\) in positive dimensions and \(1,1\) in dimension zero. Put \(u_\pm=\max(\pm u,0)\), and define
\[
 \mathbf M(T)=\sum_\sigma(a_\sigma T_{\sigma,+}+b_\sigma T_{\sigma,-}),
 \quad \mathbf N(T)=\mathbf M(T)+\mathbf M(\partial T),\quad
 \|\phi\|^*=\max_\sigma\{\phi_\sigma/a_\sigma,-\phi_\sigma/b_\sigma,0\}.
                                                                    \tag{2}
\]
The empty maximum is zero. These asymmetric gauges are positively homogeneous and subadditive by the scalar formulas. A normal current has finite \(\mathbf N\), automatic here. A cycle is in \(\ker\partial\), and a circulation is a positive one-cycle. The real Whitney and Plateau problems are
\[
 \mathbb F(T)=\inf_S\{\mathbf M(T-\partial S)+\mathbf M(S)\},\qquad
 \operatorname{Fill}(T)=\inf_{\partial S=T}\mathbf M(S).
                                                                    \tag{3}
\]
An empty infimum is \(+\infty\). Subscripts \(\mathbb Z\) require integral competitors on integral data. Fillings may be signed. Coercivity gives attainment of finite minima, also on the lattice by finiteness of bounded boxes.

### 1.2 Exact mass, flat and filling duality

**Theorem 1 (finite Federer–Fleming mass/comass duality).** In the appropriate degrees,
\[
\begin{aligned}
 \mathbf M(T)&=\max_{\|\phi\|^*\le1}\phi(T),\\
 \mathbb F(T)&=\max_{\|\phi\|^*,\,\|\delta\phi\|^*\le1}\phi(T),\\
 \operatorname{Fill}(T)&=\sup_{\|\delta\phi\|^*\le1}\phi(T),\\
 \min_S\mathbf M(T-\partial S)&=\max_{\|\phi\|^*\le1,\,\delta\phi=0}\phi(T).
\end{aligned}                                                       \tag{4}
\]
The third supremum is attained when finite. In the second line equality for a decomposition requires and suffices that \(\phi\) saturate the residual and \(\delta\phi\) saturate the filling coefficient by coefficient. In the third, \(\delta\phi\) is a closed calibration of the minimizing filling. In the fourth a closed calibration certifies least mass in the homology class.

**Proof.** The scalar bound holds with equality at \(a_\sigma\) on a positive coefficient and \(-b_\sigma\) on a negative one. A linear image of the mass unit ball is the convex hull of the images of \(e_\sigma/a_\sigma,-e_\sigma/b_\sigma\) and zero. It contains a relative neighborhood of zero in the range. At a nonzero target in the range divide by its least cost to obtain a boundary point. To find a support there take exterior points tending to it in the range, choose nearest points of the compact convex body, and pass to a limit of the normalized differences. Their inner products with displacements into the body are nonpositive by differentiation of squared distance. The limiting support value is positive by the neighborhood property, so normalize to one. At zero take zero. A target outside the range is separated by multiples of its orthogonal component. Apply this argument to \(L(R,S)=R+\partial S\) with sum cost, to \(L=\partial\), and to the quotient map modulo boundaries. In the quotient the pullbacks annihilate every boundary. Scalar equality gives the claims. \(\square\)

For positive-only fillings retain only \(\delta\phi\le a\). Indeed use the convex hull of zero and the positive atoms. Separate a target strictly outside each scaled hull by its nearest point, rescaling the functional to support one on the unit hull (arbitrarily large if the support is zero). Increasing the scale to the infimum proves equality of the supremum. Real bounds certify integral optima whenever met by integral chains. We assume no general integer duality.

**Exact evaluation rule.** For a bounded polar in \(b\) coordinates, list each set of \(b\) independent active equalities, solve by determinants, discard infeasible solutions and take the maximum pairing, using zero in dimension zero. A maximizer with deficient active rank can move both ways in an active null direction, necessarily at constant objective, until a new constraint binds. For the filling polar first test membership in the image, then restrict to a complement of \(\ker\delta\), where boundedness follows from injectivity. For integral flat mass enumerate \(\mathbf M(S)\le\mathbf M(T)\). For integral filling diagonalize the boundary matrix over the integers by row and column operations. Move a nonzero entry to the first position, divide entries in its column and row with remainder by integer row and column additions, and swap any nonzero remainder into the pivot. Absolute pivots decrease on such swaps. Once the row and column are cleared, repeat in the remaining matrix. These operations are invertible over the integers, so divisibility and zero rows decide solvability. Enumerate up to the cost of the resulting witness. These rules also evaluate higher flats including the tetrahedral term of \(\mathbb F_2\).


### 1.3 Sharp directed bounds and the Plateau convention

Under the standard costs the constant edge cochain \(1\) has coboundary \(1\) on every triangle. In every positive degree its coboundary is zero or one. Hence
\[
 \mathbb F(T)=\mathbf M(T),\qquad
 \operatorname{Fill}(T)\ge\mathbf M(T)\qquad (T\ge0).              \tag{5}
\]
For nonpositive currents use the constant \(-2\) in positive degrees. For two-fillings of positive one-cycles equality in the lower bound holds precisely when a positive filling exists, by strict loss on negative faces. A Harvey–Lawson calibration in this complex is a closed cochain of comass at most one attaining the mass of its current. For the flat problem we also allow the bounded coboundary in (4). Such a test need not be closed. A positive one-cycle can be flat-minimizing and homologous to zero.

A nonzero circulation has a positive cycle in its support by following positive exits. Subtract the least coefficient around it and continue, losing an arrow each time. This gives an integral decomposition on integral data. Thus the minimum mass of a nonzero integral circulation is girth (infinite on an acyclic graph), at least \(g\), with equality precisely when a \(g\)-cycle occurs. Real multiples have no such mass threshold. Also a positive path back along an arrow has length at least \(q\), sharp on \(C_g\).

The **directed Plateau profile** records the volumes of simple directed cycles at each length \(\ell\), with multiplicity and infinity. Its lower envelope takes the minimum at each length. We also consider the least volume over all nonzero integral circulations and the ratio
\[
 \mathcal P(D)=\inf_{0\ne T\in C_1(\mathbb Z),\,T\ge0,\,\partial T=0}
              \operatorname{Fill}(T)/\mathbf M(T).                  \tag{6}
\]
One may require integral fillings throughout. In the explicit models below both conventions agree for directed cycles. The bound one is sharp on a cycle with a common outgoing cone point. Indeed \(\partial\sum T_{uv}[u,v,z]=T\) by circulation, at cost \(\mathbf M(T)\). An incoming cone works as well. Adding a sink does not shorten cycles.

## 2. Dipoles, cut calibrations and coarea

Let \(d_{1,2}\) allow an arrow forward at one and backward at two, with infinity across components. For distinct \(u,v\),
\[
 \operatorname{Fill}([v]-[u])=d_{1,2}(u,v),\qquad
 \mathbb F_0([v]-[u])=\min(2,d_{1,2}(u,v))=2-[u\to v].
                                                                    \tag{7}
\]
A shortest path and the option of paying for both endpoints give the upper bounds. The distance from \(u\) capped at \(K\) has increments in \([-2,1]\) by the two path inequalities. Let \(K\) increase for filling, or take \(K=2\) and subtract one for flat mass. This proves the bounds even integrally. Thus *labelled* standard flat dipoles specify adjacency. Spectra below are multisets. For positive transports the proof without the reverse constraint gives ordinary directed distance.

In fact a whole signed zero-current \(T\) has a simple formula. On the bipartite graph of arrows from negative to positive sites give each endpoint capacity \(|T_i|\). Let \(\nu\) be the maximum transported mass subject to these capacities. Then
\[
                   \mathbb F_0(T)=\sum_i|T_i|-\nu.                 \tag{7a}
\]
Indeed such shipments cost one per unit and remove two units of residual mass. For the reverse bound connect a source to the negative vertices and the positive vertices to a sink at their given capacities. Give the intervening arrows capacity \(1+\sum|T_i|\). The cut calibration proved below shows that \(\nu\) is the least weight of an endpoint cover. A minimum cut cannot sever an intervening arrow, so its negative sites on the sink side and positive sites on the source side cover all arrows. Conversely placing precisely the covered endpoints on those sides gives the cover cost. Give uncovered sites their signs and covered sites and zeros price zero. The only forbidden increment is \(+2\), ruled out by the cover. This flat test proves (7a). Integral capacities admit integral shipments by augmenting from zero along positive residual paths, increasing the bounded total by at least one at each step.

For \(U\subseteq V\) put \(P(U)=|E(U,U^c)|,\ B(U)=|O(U)\setminus U|\). Denote their minima at size \(k\) by \(E_D(k),B_D(k)\). Include zero at both endpoints. For real \(f\),
\[
 \sum_{uv\in E}(f_u-f_v)_+=\int_{\mathbb R}P(\{f>t\})\,dt .          \tag{8}
\]
Each edge contributes for a level interval of this length. The vertex formula uses \(\sum_v(\max_{u\in I(v)\cup\{v\}}f_u-f_v)\), by the same intervals.

**Cut calibration.** For capacities \(c_e\ge0\), a flow \(0\le j\le c\) with \(\partial j=b([t]-[s])\) bounds every separating outgoing cut below by \(b\), by summing divergences. It calibrates one exactly when outgoing edges are saturated and incoming edges empty. Maximize \(b\) in the compact flow box, then take the vertices reachable from \(s\) by forward unused capacity or backward positive flow. The sink is absent since a simple residual path could be augmented by its positive bottleneck. The reachable shore satisfies both equalities. With unit capacities minimize over ordered pairs for minimum nontrivial perimeter. The cochain \(-\delta1_U\) is closed and its positive part selects the saturated arrows. Prescribed cardinalities need not give terminal minima.

## 3. Tight intervals and exact signed formulas

Write \(I(n,d)\) for arrows of steps \(1,\ldots,d\) modulo \(n\), \(n\ge2d+1,\ d\ge1\). Forward progress gives distance \(\lceil r/d\rceil\) at offset \(1\le r<n\) and girth \(\lceil n/d\rceil\), attained by splitting \(n\) into that many allowed steps. At \(n=qd+1\) this is \(g\). Both degrees are \(d\), so the uniform row and column laws have score one for \(I+qA\).

For signed dipole transport at offset \(r\) the exact cost is
\(\min(\lceil r/d\rceil,2\lceil(n-r)/d\rceil)\).
A lift of any path to the line has net displacement either at least \(r\) or at most \(-(n-r)\), so forward or backward steps alone give the respective lower bound, and both monotone routes exist. Use (7) for the flat truncation.

### 3.1 Winding, normal form and signed fillings

**Theorem 3.1 (interval classes).** Put \(e_{i,r}=[i,i+r]\), \(L=\sum_i e_{i,1}\), and \(w(e_{i,r})=r/n\). Integral first homology is freely generated by \(L\), with coordinate \(w\). For every signed integral or real cycle \(T\),
\[
 \operatorname{Fill}(T)<\infty\ \Longleftrightarrow\ w(T)=0.
                                                                    \tag{9}
\]
This includes integral solvability on integral data. Every nonzero circulation is unfillable, its flat mass is its length, and \(\mathcal P=+\infty\). Least real mass at winding \(b\) is \((n/d)(b_++2b_-)\). For integral \(b\ne0\) least integral mass is \(\lceil n|b|/d\rceil\) times one or two according to its sign.

**Proof.** A flag triangle is precisely two steps \(a,b>0\) with \(a+b\le d\), since \(2d<n\). Hence \(w\) is closed. Put
\[
 H_{i,r}=\sum_{j=1}^{r-1}[i,i+j,i+j+1],\quad
 \partial H_{i,r}=\sum_{j=0}^{r-1}e_{i+j,1}-e_{i,r}.
                                                                    \tag{10}
\]
Adding \(\partial\sum T_{i,r}H_{i,r}\) replaces every edge by its unit path. A cycle on the rim has constant coefficient, equal to \(w(T)\) by closure. This proves the first assertions. The cochains \(nw/d,-2nw/d\) calibrate the two real bounds, attained by scaled step-\(d\) circulations with the appropriate sign. Integral positive winding needs at least \(\lceil nb/d\rceil\) positive edges counted with multiplicity, and negative winding needs the corresponding negative edges. A closed walk splitting \(n|b|\) into that many steps gives equality with the appropriate sign. \(\square\)

For all signed inputs use edge prices \(u_{i,r}\) and
\[
 \mathcal U=\{u:-2\le u_{i,a}+u_{i+a,b}-u_{i,a+b}\le1
                    \quad(a,b\ge1,\ a+b\le d)\}.
\]
Then
\[
 \mathbb F_1(T)=\max_{\mathcal U,\,-2\le u\le1}\sum T_{i,r}u_{i,r},
 \quad
 \operatorname{Fill}(T)=\max_{\mathcal U,\ u_{i,1}=0}\sum_{i,\,r>1}T_{i,r}u_{i,r}
 \quad(\partial T=0,\ w(T)=0).                                    \tag{11}
\]
For the second equality subtract the closed cochain taking each edge to the sum of the unit prices along its expansion. This preserves all constraints and the pairing. The remaining polar is bounded recursively by the inequalities with \(b=1\). Thus (11) is a finite maximum of determinant expressions by §1.2, of dimension \(n(d-1)\) for filling. In the integral problem (10) gives a bounding cost. For example \(\partial H_{i,r}\) has flat and filling costs \(r-1\), and its negative has both costs \(2(r-1)\), by the fan and constant calibrations \(1,-2\). Before flattening the first mass is \(r+2\) for \(r>1\). More generally both costs of \(\partial S\) equal \(\sum S\) for any positive triangle array \(S\), by the same proof.

For the simple-cycle table form \(K_{ij}=A_{ij}z_j\) in the commutative ring with \(z_i^2=0\). Sum coefficients of \(\operatorname{tr}K^\ell\) and divide by \(\ell\). Each surviving walk has distinct cyclic positions and each cycle has exactly \(\ell\) starts. That many copies of \((\mathbb F,\operatorname{Fill})=(\ell,\infty)\) occur. This coefficient rule handles gaps in the length spectrum. It counts the crossing entries in §4 as well, by subtracting the internal traces.

### 3.2 Two exact profiles

For \(a=\min(k,n-k)\),
\[
 E_{I(n,d)}(k)=\sum_{j=1}^d\min(j,a),\qquad
 B_{I(n,d)}(k)=\min(d,n-k)\quad(1\le k\le n).
                                                                    \tag{12}
\]
In particular the minimum nontrivial edge cut is \(d\). For vertices the unoccupied gaps after occupied runs contribute \(\min(d,\text{gap})\) each. Merging gaps cannot increase the sum and one run realizes the minimum.

For edges we include the circular rearrangement argument underlying [Pillar 78, Lemma 3.1](../astra_datg78_directed_variational_gamma_convergence_free_boundary_allq/report.md). Internal arrows count unordered pairs within circular distance \(d\). Choose a point of the geometric circle at distinct distances from the vertices, and reflect about any diameter permuting the vertices. In each interchanged pair put the larger indicator on the side of the chosen point. For two representatives in that semicircle the mutual distance is at most the distance to the other's reflection. In angular coordinates \(s,t\in[0,\pi]\) this is \(|s-t|\le\min(s+t,2\pi-s-t)\). Thus pairing larger indicators together cannot decrease the number of internal pairs, by subtracting the two sums of products. Fixed points and pairs within an orbit contribute unchanged. Any distance inversion can be swapped by the diameter exchanging those two sites. Every operation changing the set strictly decreases the sum of distances to the chosen point. Finiteness gives a consecutive maximizing set. For \(k\le n/2\) it has \(\sum_{j=1}^d(k-j)_+\) internal arrows. For larger \(k\) take complements, since equal in- and outdegrees imply equal cut directions. This proves (12).

## 4. Substitution, cyclic towers and sharp perimeter profiles

### 4.1 Substitution with all boundary data retained

Let \(X=G[H_i]\), with nonempty children on disjoint sets \(V_i\) of sizes \(n_i\). Keep their internal arcs and put all of \(V_i\times V_j\) over \(i\to j\). We work with oriented graphs. A closed walk either stays inside a child or projects, after suppressing stationary steps, to a positive closed walk in the base. Base cycles lift on representatives. Thus the girth is the minimum of the base and child girths, including infinity. In particular membership in \(\mathrm{QFree}(q)\) is equivalent to membership of every input.

Write \(E_D(s)\) for the minimum number of arcs leaving an \(s\)-set and \(B_D(s)\) for the minimum size of its external out-neighborhood. In each line minimize over integers \(0\le x_i\le n_i\) summing to \(s\), and put \(J=N_G^+(\{i:x_i>0\})\), allowing intersection with the support. Then
\[
\begin{split}
 E_X(s)&=\min_x\left[\sum_i E_{H_i}(x_i)+
                    \sum_{i\to j}x_i(n_j-x_j)\right],\\
 B_X(s)&=\min_x\left[\sum_{i\in J}(n_i-x_i)+
                    \sum_{i\notin J} B_{H_i}(x_i)\right].
\end{split}                                                     \tag{T1}
\]
Indeed the cross arcs count independently. An externally hit child contributes its entire unselected part to the vertex boundary. Every remaining internal minimum can be attained independently. Reversal gives the incoming laws.

Here is the chain version. A flag breaks uniquely into consecutive nonempty child flags over a base flag. A child cannot recur after a different child, since that would require opposite arrows. Conversely every such concatenation works. Thus a base flag \((i_1,\ldots,i_h)\) contributes the direct sum of
\[
 \bigotimes_{j=1}^h C_{b_j-1}(H_{i_j}),\qquad
 b_j\ge1,\qquad \sum b_j=k+1                                      \tag{T2}
\]
to \(C_k(X)\). Delete a vertex in factor \(j\) with its local alternating sign times \((-1)^{\sum_{l<j} b_l}\), dropping the factor and its base vertex when \(b_j=1\). At dimension zero take the ordinary zero boundary. Mass adds over these arrays entry by entry.

In particular there is an exact minimization using only the internal functionals and the mixed arrays. Write \(T=(T_i,T_*)\) for the internal and mixed parts of a \(k\)-current, and let \((D_i U,D_*U)\) be the boundary of a **mixed** \((k+1)\)-array by (T2). With \(\mathcal L\) either flat cost or exact filling cost, set \(c_{\mathbb F}=\mathbf M\) and \(c_{\rm Fill}(z)=0\) at zero and \(+\infty\) elsewhere. Then
\[
 \mathcal L_X(T)=\min_U\left\{\mathbf M(U)+c_{\mathcal L}(T_*-D_*U)
             +\sum_i\mathcal L_{H_i}(T_i-D_iU)\right\}.             \tag{T3}
\]
For instance the mixed triangles are precisely \([a,b,y],[x,u,v]\) over a base arrow, with an internal edge \(a\to b\) or \(u\to v\), and triples over base triangles. The first type contributes \([a,b]\) internally and \([b,y]-[a,y]\) externally. The second contributes \([u,v]\) and \([x,u]-[x,v]\). This records the actual endpoints needed for cancellation. After fixing \(U\), the remaining filling variables live in disjoint children, proving (T3) in both directions over either the reals or the integers. Empty feasible sets have cost infinity. Finite sublevels bound the filling arrays, so finite infima are attained. The same proof handles degree zero with no mixed target coordinates and degree two with tetrahedra. The laws are associative under refinement. Flattening a nested flag concatenates exactly the same vertex lists with the same signs, and minimizing successively over disjoint groups of variables gives the simultaneous minimum. The counting proof of (T1) has the same property.

For \(d_{1,2}\) between different children take exactly the base \(d_{1,2}\). Inside a nonisolated child truncate the internal cost at three, and inside an isolated child keep the internal cost. Indeed projecting away stays never increases cost, and each cross path lifts with arbitrary endpoints. A projected nonempty return costs at least three by orientation, attained by leaving and reversing one incident edge. Thus on a cyclic tower take the first differing digit, of forward offset \(r\). Use \(\min(r,2(g-r))\) there, with an additional cap of three if the digit is below the top. This follows because a simple path on the underlying cycle takes one of its two arcs. Formula (7) applies again.

### 4.2 Which cycles fill?

Projection \(p\) to the base sends each flag using distinct children to the corresponding base flag, and the others to zero. It commutes with boundary. Among faces of a repeated-child flag the only possible surviving projections come from deleting one of a unique doubled pair, and then they cancel. A choice of representatives defines a chain section \(j\).

Suppose now that every child is connected after forgetting orientations and the base has no isolated vertices. Then
\[
 p_*:H_1(X)\longrightarrow H_1(G)\quad\text{is an isomorphism over }
 \mathbb Z\text{ and }\mathbb R.                                  \tag{T4}
\]
Indeed an internal cycle cones to any vertex in an adjacent child, by appending it for an outgoing join or prepending it for an incoming join. The internal edge has sign \(+\) in either triangle, and the cross terms cancel by zero boundary. Choose a signed internal path \(P_x\) from the representative to \(x\). For an internal edge \([x,y]\) the difference from \(P_y-P_x\) is an internal cycle. For a cross edge the triangles along the two paths give
\[
 [x,y]\equiv [j p(x),j p(y)]-P_x+P_y\pmod{\partial C_2}.
\]
In detail, moving the tail from \(a\) to \(b\) along \(a\to b\) subtracts \([a,b]\), and moving the head adds that edge, with signs reversed for a backwards traversal. Summing on a cycle cancels the paths. This proves (T4) since \(pj\) is the identity. Coning also shows that an internal nonnegative circulation has filling cost equal to its mass whenever its child has a neighbor. Indeed the constant edge cochain 1 evaluates to 1 on each triangle boundary, giving the lower bound. The same holds on the negative ray by the constant \(-2\).

Let \(X_m=C_g^{\circ m}\), \(X_0\) a singleton, \(m\ge1\), \(g\ge q+1\) (allowing a larger base length in this section), \(N=g^m\), \(L=g^{m-1}\). Its girth is exactly \(g\). The top cycle has no flag triangles, and its cycles as chains are constant multiples of the oriented circuit. For a 1-cycle \(Z\) let \(w\) be the sum of cross coefficients divided by \(g\). This is the common projected coefficient. Thus \(Z\) fills exactly when \(w=0\), including integrally for integral input. In class \(w\) the minima of mass and flat cost coincide and are
\[
 g\bigl(w_++2(-w)_+\bigr).                                       \tag{T5}
\]
Projection is mass contracting by subadditivity and kills triangle boundaries here. A representative circuit multiplied by \(w\) attains the bound. In particular the shortest positive representative of one turn has length \(g\), sharp at \(g=q+1\).

For \(m=1\), the minimum positive filling and (6) are infinite. For \(m\ge2\), they are respectively \(g\) and one by girth and the cone on a shortest internal cycle. The following table concerns simple directed circuits of length \(s\). Each row gives **all** lengths of its type. The interval is empty if its upper endpoint is smaller than its lower endpoint.

| Location | Lengths | Flat cost | Filling cost | Filling cost / length |
|---|---|---|---|---|
| Inside a top child | \(g\le s\le L\) | \(s\) | \(s\) | \(1\) |
| Crossing top children | \(g\le s\le N\) | \(s\) | \(+\infty\) | \(+\infty\) |

The first row follows by coning and the second by positive winding. The constant 1 certifies both flat costs. To realize every length in the second row, write it as a sum of \(g\) integers from \(1\) through \(L\) by distributing the excess over \(g\). Use the corresponding initial segments of the lexicographic lists of child words. At a successor the first changed digit advances by one, so each segment is a directed path. Joining cyclically works by the complete cross arcs. Applying this construction within one child gives the first row. Hence the minimum filling at each attainable length is the smaller applicable entry. For walks or nonnegative circulations with repetitions the internal versus crossing dichotomy still holds by the same certificates. For \(m\ge2\), internal positive real circulations attain ratio one at every positive mass by scaling.

For a genuinely signed flat calculation let \(a\to b\) and \(u\to v\) be internal edges over successive children. Suppress brackets on edges and put
\[
 Z=au+bv-av-bu=\partial([a,b,v]-[a,b,u]),\qquad
 \mathbf M(Z)=6,\qquad\mathbb F(Z)=\mathrm{Fill}(Z)=3.             \tag{T6}
\]
The displayed filling costs 3. Give \(au,bv\) value 1, \(av,ab,uv\) value \(-1\), all other edges zero. The coboundary on \(abu,abv,auv,buv\) is respectively \(-2,1,1,-2\). Every other triangle sees at most one supported edge. Thus this flat test pairs to 3. The example also applies to any substitution with those two edges over one base arrow.

The same four vertices support a two-dimensional example. For the tetrahedron \(\sigma=[a,b,u,v]\), both \(\partial\sigma\) and \(-\partial\sigma\) have mass 6. Their flat and filling costs are respectively 1 and 2. For the first test put one quarter of the incidence signs on the four faces. For the second put minus one half of those signs there. Extend both by zero. Their coboundaries on \(\sigma\) are 1 and \(-2\), and any other tetrahedron shares at most one face since an oriented clique has at most one flag ordering. These tests match the single-tetrahedron fillings.

### 4.3 A digit formula for the vertex boundary

Write \(E_m=E_{X_m}\), \(B_m=B_{X_m}\), so both profiles vanish at zero and at full size, including for \(m=0\). For \(1\le s\le N\) write \(s=tL+r\) with \(1\le r\le L\). Then
\[
 B_m(s)=
 \begin{cases}
 L-r & t=g-1,\\
 L+B_{m-1}(r)& t<g-1 .
 \end{cases}                                                     \tag{T7}
\]
For \(t=g-1\) every block is occupied and externally hit. For \(t<g-1\), put an optimal \(r\)-set first, followed by \(t\) full blocks and then empty blocks. This realizes the claimed upper bound. If \(k\) blocks are occupied, the union of the set and its out-neighbors covers their \(k\) whole successor blocks. For \(k\ge t+2\) this gives at least \(2L-r\) boundary vertices, enough since \(B_{m-1}(r)\le L-r\). For \(k=t+1<g\) take the first block after a gap, of occupancy \(a\ge r\). In addition to the \(k\) successor blocks the closed neighborhood contains at least \(a+B_{m-1}(a)\) vertices there. This is at least \(r+B_{m-1}(r)\), since the minimum closed neighborhood size is nondecreasing by taking subsets. Subtract \(s\) to finish.

### 4.4 Two adjacent blocks suffice for the edge profile near either end

For every level the degree in either direction is \((N-1)/(g-1)\), by summing the successive join sizes. Thus \(E_m(s)=E_m(N-s)\) by cutting a regular digraph and summing its degree balances. If the base is a tournament then so is the tower, and
\(E_m(s)=s(N-s)/2\) by subtracting the \(\binom{s}{2}\) internal arcs from total outdegree on the set.

Otherwise \(g\ge4\). Write \(e=E_{m-1}\) and \(\bar e(a)=e(a\bmod L)\). The entire profile is given by reflection and
\[
\begin{split}
 E_m(s)&=\min_{\substack{a+b=s\\0\le a,b\le L}}
             \{Ls-ab+e(a)+e(b)\}, &&0\le s\le 2L,\\
 E_m(s)&=L^2+\bar e(s), &&2L\le s\le N-2L .
\end{split}                                                      \tag{T8}
\]
In particular the edge minimizers need not be lexicographic initial segments. For \(C_g^{\circ2}\), \(g\ge4\), at size \(g\) a whole block costs \(g^2\), whereas the optimum is \(g^2-\lfloor g^2/4\rfloor+2\). Indeed every proper nonempty part of a directed cycle has at least one leaving arc, attained by a consecutive segment, and balancing two positive parts maximizes their product.

**Proof.** We prove at the same time that \(E_m\), extended periodically modulo \(N\), is subadditive. This holds at level zero. Assuming the assertion for \(\bar e\), (T1) minimizes
\[
 Q(x)+\sum_i e(x_i),\qquad
 Q(x)=Ls-\sum_i x_i x_{i+1}=\sum_i x_i(L-x_{i+1}).              \tag{T9}
\]
Two nonadjacent strictly partial blocks can be redistributed at fixed sum until one becomes empty or full. Choose the endpoint that does not increase \(Q\), which is affine along this segment. The internal costs cannot increase at either endpoint by periodic subadditivity. Repetition leaves at most two partial blocks, adjacent if two, since the underlying base has no triangle.

For \(s\le2L\) a pair of occupied blocks can always be made adjacent. The only remaining case of three occupied blocks is a full block and two partial ones of sizes \(a,b\) with \(a+b\le L\). Their total neighbor product is at most \(L(a+b)\), since at most two of the three pairs are adjacent and \(ab\le\min(La,Lb)\). Combining \(a,b\) next to the full block costs no more. This proves the first line. For \(2L\le s\le N-2L\) the compressed vector has both a full and an empty block. Along the forward segment from full to empty use
\(x_i(L-x_{i+1})\ge L(x_i-x_{i+1})\).
Thus \(Q\ge L^2\), while the internal sum is at least \(\bar e(s)\). A run of full blocks followed by the remainder and zeros attains both bounds.

It remains to close the induction on subadditivity. For every \(0\le u\le N\),
\[
 \bar e(u)\le E_m(u)\le L^2+\bar e(u).
\]
The lower bound follows from (T9), and the upper bound from filling consecutive blocks, with reflection near \(N\). On \(0\le u\le2L\) the lower bound improves by \(f(u)=Lu-u^2/4\) since \(ab\le u^2/4\). By symmetry it suffices to prove \(E_m(x+y)\le E_m(x)+E_m(y)\) for \(0\le x\le y\) and \(x+y\le N\). Indeed if the sum exceeds \(N\), complement both arguments modulo \(N\) and reorder.

* Suppose \(y\le N/2\). If \(y\ge2L\), its middle formula supplies the full \(L^2\) in the upper bound for the sum, and the \(\bar e\) terms suffice by induction. If \(y<2L\le x+y\), then \(f(x)+f(y)\ge L^2\) since \(f(u)\ge Lu/2\) on this range. Otherwise \(x+y<2L\). Take optimal pairs \((a,b),(c,d)\) for \(x,y\). If both \(a+c,b+d\) fit, put these sizes next to one another. Their product is at least \(ab+cd\) and their internal cost is no greater. If \(a+c>L\), place \(a+c-L,L,b+d\) consecutively. The two neighbor products sum to \(L(a+c-L+b+d)\ge ab+cd\), and periodic subadditivity pays for the two partial blocks. Interchanging pair coordinates handles the other overflow.
* Suppose \(y>N/2\). Set \(w=N-y\), \(z=w-x\). We need \(E_m(z)\le E_m(w)+E_m(x)\). For \(w\ge2L\) this follows from the middle formula and \(\bar e(z)\le\bar e(w)+\bar e(x)\) by symmetry. Otherwise take an optimal pair \(a\ge b\) for \(w\). For \(x\le a\), use \(a-x,b\) for \(z\). The cross cost \(L(a+b)-ab\) is nondecreasing in either coordinate, and \(e(a-x)\le e(a)+\bar e(x)\). For \(x>a\) we have \(0\le z<b\). Put all \(z\) in one block. Its cross cost \(Lz\) is at most \(L(a+b)-ab\), and \(e(z)\le e(a)+e(b)+\bar e(x)\).

This proves subadditivity and (T8) at every height. \(\square\)

## 5. Digraphons and an exact Whitney limit

### 5.1 Normal currents on measurable flags

Let \(W:[0,1)^2\to[0,1]\) be measurable. For \(2\le j\le q\) require the integral of the cyclic product of \(j\) copies to vanish. This is equivalent to the same requirement for the support \(S=1_{W>0}\) by nonnegativity. Use Lebesgue product measure on
\[
 \Omega_k=\{(x_0,\ldots,x_k): S(x_i,x_j)=1\ (i<j)\}.
\]
Our normal currents are signed \(L^1\) densities extended by zero. The boundary is the alternating sum of deletion marginals, the cochains are \(L^\infty\), and the comass box and mass integral use (2). Fubini gives the transpose formula, support on faces, \(\partial^2=0\) and \(\|\partial T\|_1\le(k+1)\|T\|_1\). These definitions ignore changes on null sets. A chosen pointwise representative also admits finite integer sums of atomic flags with (1). This latter integral theory depends on the representative. Integer-valued densities alone are not a chain complex, since taking a marginal need not preserve integer values.

**Proposition 5.1.** The first two lines of (4) hold with maxima in this density model. Closed calibrations give the infimum of mass modulo boundaries in the fourth line. For filling, the polar in (4) gives the relaxed cost
\[
 \lim_{\epsilon\downarrow0}\inf_{\|\partial S-T\|_1\le\epsilon}\mathbf M(S).
                                                                    \tag{13}
\]
We make no closed-range assumption.

**Proof.** The first line follows by measurable sign selection. For the second, the primal flat gauge is sublinear and bounded above by \(2\|\cdot\|_1\). The same is true of the quotient infimum. Both infima are sublinear by adding or scaling competitors, and both are bounded above by mass by taking the other current to be zero. Each has a supporting linear functional at \(T\). Start on the span of \(T\) with the value of the gauge there at \(T\), which is dominated also on negative multiples. To extend a dominated linear form \(l\) by one vector \(x\) for sublinear bound \(p\), choose its value in
\[
 [\,\sup_y(l(y)-p(y-x)),\ \inf_z(p(z+x)-l(z))\,]
\]
over the previous subspace. Subadditivity makes this interval nonempty and scaling proves domination. Extend over a countable dense set and then by continuity. Such a set is supplied by rational step functions on dyadic boxes restricted to the support. Indeed measurable sets can be approximated in measure by finite unions of boxes by the covering definition of Lebesgue measure and truncation, and simple functions by truncation and rounding.

For completeness the resulting \(L^1\)-bounded form is integration against a bounded function. On each restricted dyadic atom take its indicator value under the form divided by its measure, zero on null atoms. These functions are uniformly bounded by the operator bound. Coarser averages of finer ones give the coarser functions, so squared \(L^2\) distances telescope as differences of squared norms. The \(L^2\) limit has the same bound (a subsequence converges almost everywhere by taking summable norm differences), and represents the form by density. Testing on \(R\) and \(\partial S\) gives exactly the two comass boxes by testing indicators of violations of either sign. For the quotient both signs of every boundary have zero cost, forcing closure. Conversely the pairing gives the lower bounds.

For (13) use the \(L^1\)-closure of the convex image of the filling unit ball under \(\partial\). Its gauge equals (13) by scaling, including at zero by boundedness of \(\partial\). To separate a point outside any positive multiple of this closed convex set, add an open ball of radius smaller than its distance. The resulting open convex neighborhood of zero has continuous sublinear gauge, bounded above by the inverse radius times the norm. A supporting form at the point as just constructed has value at least one there and strictly smaller supremum on the original multiple, since the added ball has positive support. Rescaling as in §1.2 proves (13). \(\square\)

### 5.2 Convergence on the tight grids

Take \(a=1/q\), \(W_q(x,y)=[0<(y-x)\bmod1<a]\) on the unit circle. No positive sum of at most \(q\) allowed increments reaches one. Let \(n=qd+1\) and \(W_n\) be the step support of \(I(n,d)\) on consecutive cells of length \(1/n\). Away from the two boundary lines the indicators converge pointwise. The same holds on flags of every fixed dimension, by the finite pair test.

Lift a finite array \(T_n\) to \(\widehat T_n\) by spreading each coefficient uniformly on its cell product, with density \(n^{k+1}T_n\) there. Deletion commutes with lifting and masses are preserved. Integration over cell products is a left inverse on the step complex, commutes with deletion and contracts both signed masses by subadditivity. Consequently both flat and filling infima for lifted inputs in the step density complex equal the finite real values.

**Theorem 5.2 (strong density limit).** Fix \(k\ge0\). Whenever \(\widehat T_n\to T\) in ambient \(L^1\), with \(T\) on \(\Omega_k(W_q)\),
\[
 \mathbf N(T_n)\to\mathbf N(T),\qquad
 \mathbb F_{I(n,d)}(T_n)\to\mathbb F_{W_q}(T).
                                                                    \tag{14}
\]
Every density \(T\) has such a sequence. For \(T=\partial S\) with \(S\ge0\) a triangle density, one may in addition arrange
\(\operatorname{Fill}(T_n)\to\operatorname{Fill}(T)=\int S\).
Every nonzero positive one-cycle in the limit has infinite filling cost even in (13).

**Proof.** Average over the grid boxes and discard boxes outside the finite flags. The average converges in \(L^1\), first for finite box indicators by bounding boundary strips, then by contraction and density. Discarding loses \(o(1)\) by flag convergence and integration against \(|T|\). This gives the recovery sequence. Boundary continuity and the Lipschitz bound two for mass in \(L^1\) give the normal assertion. Approximate any continuum competitor \(S\) in degree \(k+1\) in the same way. The residual converges too, giving the upper limit for flat mass.

For the lower limit take a continuum flat calibration \(\phi\) from Proposition 5.1. Set \(\eta=1/(2q)\) and replace vertex \(i\) by an independent uniform point in
\[
 J_i=[i/n,(i+\eta)/n).
\]
Every allowed step stays strictly inside the continuum band since \(1-\eta>0\) and \(d+\eta<n/q\). Average \(\phi\) on each such product of narrow intervals over a finite flag. The result \(\phi_n\) satisfies the same comass bound. Its coboundary is the average of \(\delta\phi\), since the unused coordinate integrates out. Null exceptional sets cause no issue because all averaging measures have densities. The pairing equals
\[
 \phi_n(T_n)=\int \widehat T_n\,\phi\,\rho_n,\qquad
 \rho_n(x)=\prod_{j=0}^k\eta^{-1}1_{\cup_iJ_i}(x_j).
                                                                    \tag{15}
\]
The factors have mean one on each grid cell. Thus \(\rho_n\) integrates against every \(L^1\) function to its integral in the limit, first for boxes by boundary strips, then by the uniform bound \(\eta^{-(k+1)}\) and density. Replace \(\widehat T_n\) by \(T\) using this bound and extend \(\phi\) by zero. The limit is \(\mathbb F(T)\), as needed. The positive filling assertion follows by approximating \(S\) itself and taking boundaries, since the constant edge calibration gives equality. Finally the forward increment is bounded, strictly positive on the band and additive on every flag triangle since \(2a\le1\) with strict step inequalities. Its multiples detect any nonzero positive current and annihilate boundaries, proving the last assertion. \(\square\)

For explicit normalizations the full edge and triangle densities \(1_{\Omega_1},1_{\Omega_2}\) have masses
\[
 \frac dn\longrightarrow a,\qquad
 \frac{d(d-1)}{2n^2}\longrightarrow\frac{a^2}2                      \tag{16}
\]
when lifted from coefficients \(n^{-2}, n^{-3}\) on all corresponding flags. Indeed the two steps of a triangle sum to at most \(d\). At a step \(r\) the boundary coefficient of the triangle array is \((2(d-r)-(r-1))/n^3\) by counting both short sides and the long side. The limiting density is \(2a-3t\) at displacement \(t\in(0,a)\). Its flat and filling costs are \(a^2/2\), despite the sign change. The edge density is boundary-free by translation, with flat cost \(a\) and infinite filling. The convergence concerns density currents. Atomic representatives require separate choices.

The continuum outgoing edge profile at mass \(s\) is
\[
 \inf_{\mu U=s}\int_{U\times U^c}W_q
       =\int_0^a\min(t,s,1-s)\,dt.                                 \tag{17}
\]
Approximate the shore by unions of grid cells, using the majority in each cell, with symmetric difference tending to zero by the averaging argument. The cut error is at most twice that difference plus \(\|W_n-W_q\|_1\). Divide (12) by \(n^2\) and pass to the Riemann sum. Consecutive cells converging to a single arc give the reverse bound. For the external vertex profile the answer is \(\min(a,1-s)\) for \(s>0\), zero at zero. To prove this let \(K\) be the closed set of points whose every open neighborhood meets \(U\) in positive measure. A countable interval basis shows \(U\subset K\) modulo null sets. A point is hit in positive measure exactly when its preceding open arc of length \(a\) meets \(K\). All of \(K\) except possibly the right endpoints of gaps is hit, since absence of a predecessor in the arc gives such a gap. Each complementary gap of length \(l\) contributes \(\min(l,a)\). Thus the closed neighborhood has measure at least \(\mu K+\min(1-\mu K,a)\), and an arc attains the bound.


## 6. The score as a calibration and a flat distance

Let \(M=I+qA\), \(\Delta=\{p\ge0:\sum p_i=1\}\). For clarity \(p\) is the minimizing row law and \(w\) the maximizing column input. We use
\[
 v=v_q(D)=\max_{w\in\Delta}\min_i(Mw)_i
         =\min_{p\in\Delta}\max_y(M^\top p)_y.                      \tag{18}
\]
Here is the separation argument used below. For a compact convex set of vectors \(K\), let \(t=\min_{x\in K}\max_i x_i\). For \(s<t\) take closest points of \(K\) and the closed lower orthant with upper corner \(s\mathbf1\). They exist by compactness and coordinatewise clipping. Their difference toward \(K\) is nonzero, nonnegative and supports the two sets on opposite sides by differentiating squared distances along segments. After normalizing its sum to one it gives an average at least \(s\) throughout \(K\). Pass to a convergent subsequence as \(s\uparrow t\). The reverse bound holds for any average. Apply this to \(K=M^\top\Delta\). This also proves the same assertion for any finite list of affine tests jointly on a compact convex domain. All optima exist. Uniform input gives \(1+q\delta^+\le n\) if \(v\le1\), and homogeneity gives the weighted inequality at every nonnegative input.

For substitution the reduced matrix is \(\operatorname{diag}(v_q(H_i))+qA_G\). Indeed split each reduced law by optimal conditional laws in the children. Internal contributions give the required lower bound for rows and upper bound for columns, while cross terms are constant within each block. Apply (18) to these matching bounds. In particular the tower in §4 has value \((1+q(N-1)/(g-1))/N\) by regularity. It is tight for \(g=q+1\).

### 6.1 A closed calibration and a capacity

Add a hub \(o\) and spokes \(e_i=[o,i]\). Form the positive currents
\[
 H_y=e_y+q\sum_{i\to y} e_i,\qquad U=\sum_i e_i .
\]
For each column allow the atom \(H_y\) at unit cost. An exact one-form \(\phi=\delta f\), \(f(o)=0\), is admissible if its spoke prices are nonnegative and \(\phi(H_y)\le1\) for every \(y\). It automatically has edge comass at most one on this coned graph, since \(0\le f(i)\le1\), and is closed. This is the positive polar of the score atoms, with the explicit additional order constraint. Then
\[
 \max_\phi\phi(U)=\min\{\textstyle\sum_y c_y:c\ge0,\quad
                            \sum_y c_y H_y\ge U\}=1/v .              \tag{19}
\]
In fact spoke values form a vector \(r\ge0\) with \(M^\top r\le\mathbf1\). Normalize by its sum and apply (18), or scale an optimal \(p\) by \(1/v\). The covering inequalities say \(Mc\ge\mathbf1\), so the analogous argument with \(w\) proves the minimum. Uniform input gives \(v>0\). Equality in the pairing requires all positively purchased atoms to saturate and all overcovered spokes to carry zero price, by summing nonnegative slacks. Thus \(v\le1\) exactly when there is such a calibration with \(\phi(U)=1\), by scaling down if needed.

### 6.2 Separation from the cone of boundary-free currents

Complete each spoke to a circuit by a private directed return \(P_y\) of \(q\) edges from \(y\) to the hub, retaining \(D\). This auxiliary graph is still \(q\)-free, since a circuit through the hub uses at least one spoke and a whole return, and internal return vertices admit no other passage. Put \(\mathcal Z_+=\{Z\ge0:\partial Z=0\}\). At threshold \(\lambda\ge0\), with \(L=M^\top p\), define
\[
 T(p,\lambda,s)=\sum_y(L_y+s_y)e_y+\lambda\sum_y P_y,\qquad s\ge0.
\]
The slack permits unused capacity to circulate. Without it one would test equality of all loads. In the indicated asymmetric order,
\[
\begin{split}
 d_\lambda(p)&=\inf_{s\ge0,Z\in\mathcal Z_+}\mathbb F_1(T(p,\lambda,s)-Z)
                =\sum_y(L_y-\lambda)_+,\\
 d_\lambda(p)&=\max_{U'\subset V}\{L(U')-\lambda|U'|\}\\
 &=\max_{U'\subset V}\{p(U')+q\sum_{x\in U'}p_x d^+(x)
          -q P_p(U')+q P_p(V\setminus U')-\lambda|U'|\},
\end{split}                                                        \tag{20}
\]
where \(P_p(B)=\sum_{i\in B,j\notin B}p_i A_{ij}\). Here and below subset maxima allow both endpoints.

**Proof.** Use \(s_y=(\lambda-L_y)_+\) and \(Z=\lambda\sum_y(e_y+P_y)\). Only the positive excess on the spokes remains. For the reverse inequality put \(f=1\) on overloaded heads and zero elsewhere. The closed test \(\delta f\) has comass at most one, annihilates \(Z\), and pairs to at least the excess for every \(s\). This is genuine separation by a hyperplane whenever the excess is positive. Choosing all positive coordinates proves the middle line. Split incoming mass into internal arrows and entrances, and subtract exits from the total outflow of the shore to obtain the last line. \(\square\)

Consequently
\[
 v=\min\{\lambda:\min_{p\in\Delta}d_\lambda(p)=0\},\qquad
 \min_{p\in\Delta}d_\lambda(p)
   =\max_{0\le z\le1}\{\min_i(Mz)_i-\lambda\sum z_i\}.                \tag{21}
\]
Apply the separation proof of (18) to the finite list of shore tests on \(p\). Mixtures of indicators fill the cube, since a vector there is the integral of its superlevel indicators, giving (21). A positive optimum at one is equivalent to \(v>1\), by normalizing \(z\) and conversely testing an optimal \(w\). For uniform \(p\), (20) is \(\sum_y(1+q d^-(y)-n\lambda)_+/n\). Interchanging the two roles gives the pointwise test on an input \(w\) as well. Explicitly put spoke coefficients \((Mw)_i\) and allow positive slack on the **returns** of coefficient \(\lambda\). The minimum of \(\mathbb F_1(Z-T)\) over this slack and \(Z\) is \(\sum_i(\lambda-(Mw)_i)_+\). Raise the smaller returns to the spoke levels, use cycles at the resulting return levels, and test with the indicator of deficient heads. This vanishes precisely for a feasible floor at \(w\).

### 6.3 A sharp coarea defect

For a strong digraph \(Y\) of order \(b>1\) put
\[
 C(Y)=\max_{0<k<b}\frac{b-k}{b E_Y(k)},\quad
 V_Y(f)=\sum_{ij\in E(Y)}(f_i-f_j)_+,\quad
 R_Y(f)=\overline f+C(Y)V_Y(f).
\]
For one vertex take \(C=0\). For \(U_t=\{i:f_i>t\}\) in \(Y\),
\[
 R_Y(f)-\max f
 =\int_{\min f}^{\max f}
 \left[
 C(Y)(P(U_t)-E_Y(|U_t|))+
 C(Y)E_Y(|U_t|)-\frac{b-|U_t|}{b}
 \right]dt\ \ge0.                                                  \tag{22}
\]
Indeed (8) gives the first term before subtraction and integrating the missing proportions gives \(\max f-\overline f\). Both losses are nonnegative. Equality holds exactly when every proper nonempty level between consecutive distinct values minimizes perimeter at a maximizing size. Testing an indicator of a minimizing shore at a maximizing size proves optimality of the constant. This directed evaluation bound uses all cardinalities, and the two losses distinguish defective shape from defective size.

## 7. Two criteria from exterior links

Fix a nonempty induced strong \(X\subseteq V\), allowing one vertex. For \(x\in X\) let \(L_x=D[O(x)\setminus X]\). For the following tests require nonempty links to be strong of order at least two. Give an empty link unit price in either test. For a nonempty link define two different prices
\[
\begin{aligned}
 a_x^{\rm cut}&=\min_{\varnothing\ne U\subsetneq L_x}P_{L_x}(U),\\
 a_x^{\rm area}&=\min_{0\ne Z\ge0,\ \partial Z=0,\ Z\in C_1(L_x;\mathbb Z)}
             \operatorname{Fill}_{D[\{x\}\cup L_x]}(Z).
\end{aligned}                                                       \tag{23}
\]
The cut price is the minimum over terminal pairs of the maximum flow value in §2. The area price is the least mass of a nonzero integral circulation in the link, hence its girth. Indeed every such current has the positive cone filling at \(x\), and the constant cochain calibrates it even if the ambient filling space is enlarged to all of \(D\). The two prices therefore measure a least separating cut and a least integral spanning surface. Neither requires a score optimization.

**Joint variational interpretation.** Give a unit budget to distribute on \(X\). In the cut problem the adversary chooses a site and a separating shore there, paying its perimeter times the site's share. In the area problem the adversary chooses a site and an integral spanning problem as in (23), paying the least area times the share. At an empty site the cost is the share itself. For either choice of \(a\), the optimal guaranteed payment and the unique allocation are
\[
 \theta=\left(\sum_{x\in X}1/a_x\right)^{-1},\qquad
 p_x=\theta/a_x\ (x\in X),\quad p=0\text{ off }X.                   \tag{24}
\]
Guaranteeing \(s\) requires each share at least \(s/a_x\). Summing proves the bound and forces equality, and the indicated allocation attains it. In particular one cannot reweight the sites after seeing the score error.

**Theorem 7 (perimeter criterion and Plateau criterion).** Use (24) with the respective price in (23). Put \(f=M^\top p\). In each test the sufficient inequalities are
\[
 R_X(f|_X)\le1,\qquad
 q\theta\max_{y\notin X}\sum_{x\in X\cap I(y)}1/a_x<1,              \tag{25}
\]
where the empty exterior contributes zero. They imply \(v_q(D)\le1\). The first test uses cut calibrations at two scales. The second tests the obstruction to cheap integral filling in each link against the coarea budget on the support. The cut coefficient in (22) cannot be decreased for general fields.

Under either hypothesis, there is a **strictly positive** \(w\in\Delta\) with \(Mw\ge\mathbf1\) exactly when
\[
 X=V,\quad d^-(y)=(n-1)/q\quad\text{for every }y,\qquad
 M^{-1}\mathbf1>0.                                                 \tag{26}
\]
It is then uniquely \(M^{-1}\mathbf1\), all scores bind and the unique dual is uniform. More generally, allowing zeros, equality \(v=1\) holds exactly when \(f|_X=\mathbf1\), \(w_X=M_X^{-1}\mathbf1>0\), and \(q A_{V\setminus X,X}w_X>\mathbf1\) at every exterior row. Both optimal laws are then unique, supported on \(X\).

**Proof.** Equation (22) bounds all interior loads and (25) gives strict exterior slack. Pair with any input. At value one an optimal input must vanish off \(X\), and every interior score binds since \(p|_X>0\). For any induced \(Y\), \(M_Y\equiv I\bmod q\), hence its determinant and every determinant with one column replaced by ones are \(1\bmod q\). Thus it is invertible and \(M_Y^{-1}\mathbf1\) has no zero coordinate. This proves positivity on \(X\), so all interior loads bind. Exterior scores cannot equal one because their numerators over \(\det M_X\) are multiples of \(q\). Conversely these conditions give a probability since \(p_X^\top M_Xw_X=\sum_x(w_X)_x=1\), and its scores give the matching bound. Strict exterior score gaps force every optimal dual onto \(X\), and the transpose system gives uniqueness. For positive equality necessarily \(X=V\), where (24) is uniform, reducing the load condition to (26). \(\square\)

These are sufficient tests using only induced link geometry, the support perimeter profile, and aggregate variation and entrance bounds. They can be applied with a search over supports. Their distinguishing feature is the forced allocation from independent geometric minimization. The unrestricted polar (19) has no such restriction.


## 8. Prime separations and the limits of comparison

### 8.1 Two exterior geometries on the same vertex set

Take \(t\ge1,\ L\ge2\) integral and put
\[
 g=q+1,\quad h=qt+1,\quad d_i=L+i,\quad n_i=qd_i+1
 \quad(0\le i<h),\qquad X=I(h,t)[I(n_i,d_i)] .                      \tag{27}
\]
Write \(X_i\) for cell \(i\). To each \(x=(i,j)\) attach a disjoint private interval
\(Z_x=I(g n_i,s_i)\). All labels in the cell and private interval are cyclic in their own sizes. The only arrows involving different pieces besides the core joins are as follows.

* The parent \(x\) points to all of \(Z_x\).
* Each private vertex points to every core vertex in every base successor cell of \(i\) and to \((i,j+1),\ldots,(i,j+d_i+1)\).
* Private label zero has the additional exit \((i,j+d_i+2)\).

The two graphs differ only in the private steps. The following are the prices on \(X\) and results **even allowing the support to be reselected**.

| Graph | \(s_i\) | \(a_x^{\rm cut}\) | \(a_x^{\rm area}\) | Perimeter (25) | Plateau (25) | Uniform dual on any subset |
|---|---:|---:|---:|---|---|---|
| A | \(n_i\) | \(n_i\) | \(g\) | yes | no | no |
| B | \(g\) | \(g\) | \(n_i\) | no | yes | no |

**Theorem 8.** Both graphs are strong, prime, irregular on both sides, nonnormal and \(q\)-free. The two rows of the table hold for all parameters in (27). In both the unique saddle at value one is
\[
 p_x=w_x=\frac1{h n_i}\quad(x\in X_i),\qquad p_z=w_z=0\quad(z\notin X).
                                                                    \tag{28}
\]
Both have global directed cut distortion strictly greater than \(q\). For either graph, any successful integral placement certificate of Pillar 49 must use a grid divisible by \(h\,\mathrm{lcm}_i(n_i)\). This least grid exceeds any prescribed polynomial in the order along suitable subfamilies, at each fixed cutoff.

**Proof of the graph assertions.** Strength follows from the core and the entrances and exits. A walk crossing base cells advances by at most \(t\) per arrow after projecting private vertices to the parent cell. A positive multiple of \(h\) takes more than \(q\) arrows. A private cycle has length at least \(\lceil g n_i/s_i\rceil\ge g\). For a remaining return start at a core vertex in a single cell. Each private excursion starts at its parent and advances between one and \(d_i+2\le2d_i\) in at least two steps. Ordinary core steps advance at most \(d_i\). A walk of length at most \(q\) would have total advance in \([1,qd_i]\), impossible. At private vertices the outdegree exceeds the indegree, since there is just one external entrance and many exits. Hence \(AA^\top\ne A^\top A\) on the diagonal. Outdegrees differ by the exceptional exit. Indegrees among private vertices are \(s_i+1\), whereas a core site receives at least \(g n_i\) private arrows from the preceding parent in its own cell. Thus indegrees vary too.

A module is a set to which every outside vertex has uniform incidences in each direction. A graph is prime if its only modules are empty, singletons and the whole graph. Each \(I(b,s)\) used here is prime. Indeed a nonempty proper module has an outside predecessor by strength and so lies in a window of \(s\) consecutive positions. Lift the window to the integers. If \(u\) is its first occupied site, \(u-s\) lies outside and hits just \(u\) in the module, since \(2s<b\). Thus it is a singleton.

For any module its intersection with the core is a core module. The cells it meets in the core form a base module by testing missed cells. If every cell is met, an omitted core site would see included points of successor and predecessor cells differently. Hence all core sites belong, then every private vertex belongs by nonuniform incidences with the core. If just one core cell is met, the core intersection is a point or that cell by primeness. No private vertex can join it, since each of the at least two core points of a preceding cell hits the included core point but only one core vertex in the entire graph can hit that private vertex. A whole core cell alone is split by the private entrance of one parent. Finally if only private sites belong, their outgoing core sets must agree. Each shows the unique partially hit cell, then the parent from the beginning of the proper consecutive segment of length at most \(2d_i<n_i\). Thus there is just one private interval, prime internally, and its full set is split by the exceptional exit. This proves primeness.

**Proof of the table.** With (28) the internal contribution in a core cell is \(1/h\) and the base contribution \(qt/h\), on both sides. At a private vertex of label \(l\) the score and load are
\[
 1+\frac{q-1+q[l=0]}{h n_i},\qquad \frac q{h n_i}.                 \tag{29}
\]
Strict gaps force all optimal laws onto \(X\). Positivity on \(X\) of the displayed pair forces both binding systems for any other optima, so invertibility as in Theorem 7 proves uniqueness. The law is nonuniform on its support. In particular **every** successful test (25) must use \(X\), since it supplies a dual positive exactly on its proposed support. On \(X\) the links are the private intervals. Equation (12) and the girth formula give the table. In the successful column (24) gives (28), the load variation vanishes, and (29) supplies strict slack. In the unsuccessful column the forced allocation is uniform on \(X\). This proves incomparability. The construction uses the support argument of [Pillar 78, §9](../astra_datg78_directed_variational_gamma_convergence_free_boundary_allq/report.md) with a different varying quantity. Every entrance set, exit set and private order is unchanged between A and B. Only the internal perimeters and least filling areas interchange.

### 8.2 Which older tests can be separated?

**Global distortion.** As in [Pillar 42, Theorem 1](../astra_datg42_directed_quasimetrics_cut_cones_flow_cut_allq/report.md), let \(c_1\) be the least \(c\) allowing \(d\le f\le c d\) for ordinary directed distance \(d\) and a nonnegative combination of \([u\in S,v\notin S]\). For every such cut the skew is \(1_S(u)-1_S(v)\). Thus on a directed cycle the sum of approximating lengths equals the reverse sum. All reverse distances on arrows are at least \(q\). For a private exit \(z\to(i,j+1)\) the reverse distance is at least \(q+1\). Indeed any return must pass through the parent \(x\) to enter \(Z_x\), and getting to \(x\) already costs \(q\) or more since \(x\to(i,j+1)\). There is a return in \(q+1\) steps, using \(q\) steps of size \(d_i\) to reach \(x\), then one entrance. Summing over this circuit yields \(c_1\ge q+1/(q+2)\). The global unit-arc cut hypothesis with round trips at least \(g\) is likewise impossible, since forward sums are at most cycle length and reverse sums at least \(q\) times length. These are global distortion separations. Pillar 42 also allows different price networks at different roots. Global skew does not rule those out.

**Submodular flows and the exact price of integrality.** We spell out the relevant content of [Pillar 49, Theorem 7](../astra_datg49_discrete_convex_analysis_murota_submodular_flows_allq/report.md). At grade \(B\) it seeks an integral placement \(0\le z\le u\) of total \(B\) meeting capacities of cells covering each incoming set for a total price at most \(\lfloor(B-u_y)/q\rfloor\). Thus \(z_y+qz(I(y))\le B\). In the two-network version the common placement follows by joining the first supply network to the reversed second through port arcs of capacities \(u_i\). A cut assigns each port to a severed port arc or to a side separating it from its supply. In detail, take \(P\) the first ports on the sink side, \(Q\) the first ports on the source side with second port on the sink side, and \(R\) all remaining indices. The cut costs at least \(r_1(P)+u(Q)+r_2(R)\), where \(r_a\) is maximum delivery to the indicated ports alone. Thus the partition test forces capacity \(B\) or more. Augmenting from zero on integral residual paths in §2 gives an integral flow of \(B\), stopping at that total. In the cyclic potential version integral prefix differences give the placement. Indeed for a jump from \(i\) to \(j+ln\) of cost \(c\) use adjusted cost \(c-lB\) on residues. Backward unit arcs cost zero before adjustment. No negative circuit follows from the winding test since original costs are nonnegative. Shortest labels from an added zero source are integral (remove nonnegative circuits), solve all difference bounds and extend by \(p_{i+n}=p_i+B\). Their successive differences are nonnegative and obey every interval cap including singleton allowances.

By uniqueness, \(z/B\) must be (28). The necessary and sufficient grid divisibility is therefore
\[
 B_*=h\,\mathrm{lcm}(n_0,\ldots,n_{h-1})\mid B.                     \tag{30}
\]
For sufficiency take \(u=Bp\), singleton covers, and independent supplies \(u_i\) to each port on both sides. All partition sums equal \(B\), and the same placement has cyclic prefixes satisfying the singleton version. More generally **every** graph with \(v\le1\) admits such data at some grade. The feasible row simplex cut by \(M^\top p\le1\) has a rational point by the active-rank argument of §1.2 applied to rational constraints. Clear denominators and repeat the singleton construction. Thus strict separation from unrestricted existence in Pillar 49 is mathematically impossible.

The loss at bounded grades can be arbitrarily large. For \(i<j\), \(\gcd(n_i,n_j)\mid j-i\) since \(n_i\) is coprime to \(q\). Successively adjoining integers to an lcm divides their product by at most the product of all pairwise gcds, as seen prime by prime. Consequently
\[
 B_*\ge \frac{h(qL+1)^h}{\prod_{i<j}(j-i)},\qquad
 |D|=\sum_i n_i(1+g n_i).                                          \tag{31}
\]
For any fixed degree \(b\) choose \(h=qt+1>2b\), then let \(L\) grow. The denominator product is fixed and the order is quadratic in \(L\). This excludes all placements on every grid up to any prescribed polynomial bound, on both infinite families. The lower bound concerns the grade. It gives no comparable lower bound on bit complexity.

**An all-grade flow separation.** There is also an obstruction independent of the grid. In the flow test prescribe on just one side equal supply \(B/N\) at each vertex \(y\), available to its entire predecessor list \(I(y)\), where \(N=|D|\). Allow arbitrary second-side data, covers and diagonal allowances. Even real common placement fails. All supplies must be used since their sum is \(B\). Any successful placement divided by \(B\) would equal (28). Each supply at \(y\in Z_x\) must therefore go to \(x\), its only predecessor in the support. For a parent in the largest cell \(n_*=n_{h-1}\), this would imply
\[
       \frac{g n_*}{N}\le\frac1{h n_*}.
\]
But \(g h n_*^2-N=g\sum_i(n_*^2-n_i^2)-\sum_i n_i>0\). Indeed the first term is at least \(g n_* q h(h-1)/2\), greater than \(h n_*\). This excludes a specified full-list submodular flow at every scale, alongside (30) for the unrestricted lists.

**Continuum excess.** The sign in [Pillar 26, (5) and (34)](../astra_datg26_continuum_extremizer_u0_and_variational_allq_strike/report.md) concerns \(q e(S)-1\) for the indicated kernel, with \(e=\int S\). Its application to a regular *global maximizing kernel* is not a graph-by-graph sufficient condition. Here are rigorous comparisons with its finite step data and its all-input mean bound.

In a positive-mass independent step realization write \(\mu\) for cell masses and \(N(F)=\bigcup_{i\in F}O(i)\). At root \(x\) minimize
\[
 c_x(F)=\mu((O(x)\cup N(F))\setminus F),\quad F\cap I(x)=\varnothing .
\]
Filling every partially occupied cell cannot increase cost or violate the pin. For whole cells a least minimizer \(K_x\) exists since the forced closed expansion \(F\cup O(x)\cup N(F)\) preserves unions and maps intersections into intersections, so minimizing sets are closed under intersection. In the measurable version a partially occupied cell at a minimizer cannot be hit by the forced expansion from \(O(x)\cup N(F)\), since filling it would strictly improve. Removing all such partial cells therefore cannot raise cost. This proves that the finite least set works modulo null sets as well.

Write \(\kappa_x=c_x(K_x)\), \(\partial_x=(O(x)\cup N(K_x))\setminus K_x\), and mark \(x\to y\) when \(y\in K_x\). Let \(D_0\) consist of marks with \(x\notin N(K_y)\). Put \(L_y\) equal to the mass left in \(\partial_y\) after removing \(O(y)\setminus K_y\) and the sources of marks into \(y\) outside \(D_0\). These charges are disjoint by orientation and the latter lie in the boundary by the pin. Hence \(\int\kappa=e-\mu^2(D_0)+\int L\). Also \(C_x=1-\mu O(x)-(q-1)\kappa_x\ge0\), since the sets reached in positive lengths up to \(j<q\) avoid \(I(x)\), and after the first step the next \(q-1\) increments each cost at least \(\kappa_x\). Thus
\[
 q e-1=(q-1)(\mu^2(D_0)-\textstyle\int L)-\int C.                   \tag{32}
\]
In both families, choose an arrow \(x\to y\) and give each endpoint mass \((1-\epsilon)/2\), spreading \(\epsilon=1/(16q)\) positively on the rest. Then \(F=\{y\}\) costs at most \(\epsilon\) at \(x\) while omitting \(y\) costs at least \(\mu_y\). At \(y\) the empty set costs at most \(\epsilon\), while hitting \(x\) by \(N(K_y)\) costs at least \(\mu_x\) by the pin. Thus \(\mu^2(D_0)\ge(1-\epsilon)^2/4\). The sufficient zero-marked-descent sign argument from (32) fails at **every** cutoff.

For the direct mean comparison fill each diagonal cell by \(W_q\) instead. Projecting mixed walks as in §4 proves freeness, and the degree on cell \(i\) is \((M\mu)_i/q\). Thus
\[
 q e-1=\mu^\top M\mu-1\ \ge\ (1-\epsilon)^2(q+2)/4-1.              \tag{33}
\]
For \(q>2\) this is positive since \(q+2\ge5\) and \(1-\epsilon\ge31/32\). Hence even though (25) holds, the test requiring nonpositive mean excess at every input fails. At \(q=2\) every oriented support has \(S+S^\top\le1\) almost everywhere, so \(2e\le1\). Strict separation from that numerical sign at every cutoff is impossible. A mean bound implies a minimum bound by averaging, with no converse in (33). Neither the step comparison nor (32) asserts anything about which kernel globally maximizes the floor.

**Other interfaces.** In [Pillar 10, §5](../astra_datg10_directed_quantum_walks_and_nonhermitian_topology_allq/report.md) the displacement controls cycle means in a lift. Here it is a cochain on actual flags. Its vanishing on triangle boundaries is the precise condition needed in (9), and the internal displacement obstruction disappears upon coning. Equation (22) uses the directed variation of Pillar 78 but its equality test concerns the two perimeter losses. No obstacle or spectral convergence premise enters (14) or (25).

## 9. Simultaneous blindness with finite fillings

A spectrum here is a multiset with multiplicities. A labelled ordered matrix of unit-price dipoles already determines every arc. We exhibit identical spectra at **every** residual price, identical labelled cut functionals and identical joint cycle data. We then quantify exactly how much one more measurement must distinguish.

### 9.1 Construction and common data

Take
\[
 m\ge q+2,\qquad h\ge 2q+1\text{ odd},\qquad
 q\le k\le h-q\text{ even},\qquad 1\le r\le K=\lfloor m/2\rfloor .
 \tag{B1}
\]
Such a \(k\) exists because the interval contains consecutive integers. On \(\mathbb Z/h\) let \(U\) have all steps \(+1\) and the chord \(0\to k\). Let \(V\) have all steps \(-1\) and **the same chord**. In \(D_r\) substitute these cells into the directed cycle \(C_m\), with \(V\) at \(0,r\) and \(U\) elsewhere. Comparisons between spacings keep \(q,m,h,k\) fixed.

**Theorem 9.1 (common geometry).** The \(K\) graphs are strong and \(q\)-free. They have pairwise distinct scores, even up to taking opposites. The following data are common.

| Observation | Extent of agreement |
|---|---|
| Unit directed cuts | Every labelled shore and every real potential |
| Edge and exterior vertex isoperimetry | Both orientations, all cardinalities, also at prescribed cell counts |
| Simple directed cycles | Joint histogram of length, filling volume and flat norm, real and integral |
| Vertex dipoles | Ordered-pair histogram at every common residual price, including pure transport |

**Proof of the geometric assertions.** Travelling around the base reaches every vertex. A cycle using a join traverses at least \(m\) joins. Each cell, in its own forward coordinate, is \(C_h\) with one chord of offset \(j=k\) or \(h-k\). Its only simple cycles have lengths \(h\) and \(h-j+1\), since the only choice is at zero. Both lengths exceed \(q\). Removing a segment between repeated visits reduces a closed walk to a simple cycle, proving freeness. The map \((i,x)\mapsto(r-i,k-x)\) sends each arc to a reversed arc and preserves the set of marked cells. Each graph is self-opposite.

Changing a cell reverses only the ordinary cycle. The change in the sum of \((f(x)-f(y))_+\) over its arcs is, up to sign, \(\sum_x(f(x)-f(x+1))=0\). Indicators give all labelled cuts. For \(t_i\) selected vertices in cell \(i\), put \(b_0(t)=[0<t<h]\). The exact minimum outgoing edge cut and minimum number of outside successors are respectively
\[
 \sum_i\big[b_0(t_i)+t_i(h-t_{i+1})\big],\qquad
 \sum_i\begin{cases}h-t_i&t_{i-1}>0,\\ b_0(t_i)&t_{i-1}=0.\end{cases}
 \tag{B2}
\]
Indeed a nonempty proper cell selection has an internal exit and a consecutive run in its own direction avoiding zero has precisely one. The joins account for the remaining terms, covering every outside vertex of a cell if its predecessor is active. Reverse the indices and avoid the chord head for incoming versions. Minimize over \(\sum t_i=t\) for the ordinary profiles. Thus the cut agreement uses the cycle-reversal identity of [Pillar 49, §7](../astra_datg49_discrete_convex_analysis_murota_submodular_flows_allq/report.md), while the profiles and fillings here can be computed on arbitrarily many cells.

A directed cycle of length \(L\) inside a cell bounds the sum of the \(L\) flags \([x,y,z]\) over its arcs \(x\to y\), with a fixed \(z\) in the next cell. The cone edges telescope. The constant edge cochain one has coboundary one on every triangular flag. Pairing it with any filling gives the lower bound \(L\), and pairing with any flat decomposition gives the same lower bound on total cost. Thus internal filling volume is exactly \(L\), with ratio one. The join indicator is closed. A triangular flag cannot use three distinct base cells, and with two cells the two join terms cancel. Hence any directed cycle meeting a join is unfillable. All directed cycles have flat norm \(L\) by the same constant cochain and the zero filling term in the flat decomposition. These statements hold over both coefficient rings. In particular the finite filling multiplicities are \(m\) at \(h\), \(m-2\) at \(h-k+1\) and two at \(k+1\), with no others.

Even the multiplicities of the infinite entries agree. For a cell \(H\), let \(P_{H,a}(X)\) count ordered lists of \(a\) mutually vertex-disjoint nonempty directed simple paths, permitting one-vertex paths, with exponent the total number of vertices. The generating polynomial of simple cycles using joins, counted up to cyclic change of start, is
\[
 \sum_{a=1}^{h}\frac1a
 P_{U,a}(X)^{m-2} P_{V,a}(X)^2 .                                  \tag{B3}
\]
Indeed a simple cycle crossing the base \(a\) times splits at joins into \(a\) paths per cell. Distinguish an entrance into cell zero and order paths in each cell by the resulting traversal. Conversely every list choice concatenates in this order since each join is complete. There are exactly \(a\) choices of distinguished entrance for each cycle. This proves (B3), including cycles that make several turns.

For ordered distinct vertices let \(d_*(x,y)\) be shortest path cost allowing forward steps of cost one and backward steps of cost two. For a dipole with residual price \(\lambda>0\) per vertex unit the flat cost is
\[
 F_{0,\lambda}(\delta_y-\delta_x)=\min(2\lambda,d_*(x,y)).
 \tag{B4}
\]
A path or the raw dipole realizes the upper bound. The potential \(u\mapsto\min(2\lambda,d_*(x,u))-\lambda\) has absolute value at most \(\lambda\) and arc increments in \([-2,1]\), giving the reverse bound even on disconnected graphs with infinite distances. For different cells at forward offset \(l\), \(d_*=\min(l,2(m-l))\). A projected path can discard stays and loops, and either simple base route lifts with prescribed endpoints. Within one cell the cost is its internal distance truncated at three. Indeed leaving and returning costs at least three by the base geometry, and one join followed by a backward join costs three. The histogram therefore depends only on cell counts. At unit price each row even has the same labelled number of entries of each value across the family, since its ones are precisely the outgoing arcs and reversing cell cycles preserves every outdegree.

### 9.2 The game distinguishes every spacing

We give the saddle calculations to isolate the information responsible for the loss. Put \(s=-1/q\), \(T(t)=(1-t)/q\), \(g=q+1\), and
\[
 B=\sum_{i=1}^{h-1}T^i(0)
   =\frac{h-1}{g}+\frac{1-s^{h-1}}{g^2},\qquad
 c=\frac{T^{h-k-2}(0)-T^{h-1}(0)}{q+s^{h-1}-s^{h-k-2}} .
 \tag{B5}
\]
The two cell values are
\[
 a=v_q(U)=B^{-1},\qquad
 b=v_q(V)=\left(B+c\frac{1-s^h}{1-s}\right)^{-1},
 \qquad 0<b<a<1.                                                    \tag{B6}
\]
To see this, write the chord offset in the cell's forward direction as \(j\). Solve the row equations of \(M=I+qA\) at level one outside row zero, starting with \(x_1=t\) and using \(x_{i+1}=T(x_i)\) through \(x_h=x_0\). The excess at row zero is
\[
 E_j(t)=qt+T^{h-1}(t)-T^{j-2}(t).
\]
This follows by replacing \(q x_j\) by \(1-x_{j-1}\). Since \(T^i(t)=(1-s^i)/g+s^i t\), the excess at zero input is positive for even \(j\) and negative for odd \(j\). Indeed \(h-1\) is even and \(j-2<h-1\). Its slope is positive and \(E_j(1)>0\) by \(T([0,1])\subset[0,1/q]\). For even \(j=k\), use \(t=0\). A dual vector has \(y_0=0\), \(y_i=T^{h-i}(0)\) for \(1\le i<h\). Its column loads equal one except at column one, where the load is \(y_1<1\). The chord contributes zero. Both sums are \(B\). For odd \(j=h-k\), choose the unique root \(t=c\in(0,1)\). Then all rows bind and reflecting this positive vector by \(i\mapsto j-i\) gives the transpose solution. The sum increases from \(B\) by \(c\sum_{i=0}^{h-1}s^i\). Dividing each pair by its common sum gives matching game bounds. Finally \(B>(h-1)/g>1\).

Write \(a_i=b\) at the marks and \(a_i=a\) elsewhere. The reduced score matrix is \(N=\operatorname{diag}(a_i)+qA(C_m)\). Indeed, given cell masses for either strategy, split each according to its corresponding optimal cell law. Each row receives the same outside contribution as its reduced row, with at least the prescribed inside contribution. Each column receives at most its reduced load by the transpose statement. Thus matching reduced bounds lift to matching bounds. The equations \(Nx=\mathbf 1\) read \(x_{i+1}=(1-a_i x_i)/q\). Each map preserves \([(q-1)/q^2,1/q]\) and their full composition is affine of absolute slope less than one. It has a unique fixed point there, since the displacement is nonnegative at the left endpoint and nonpositive at the right. Iterating in the opposite direction does the same for the transpose. Their sums coincide by pairing, so \(S_r=\sum_i x_i=1/v_q(D_r)\).

Put \(z=-a/q\), \(u=b/a-1\), \(D=1-z^m(1+u)^2>0\). Unrolling one turn and summing over endpoints gives
\[
 q D S_r=\sum_{l=0}^{m-1}z^l
 \big[m+2lu+u^2\{(l-r)_++(l-m+r)_+\}\big].                          \tag{B7}
\]
Indeed in the product on each window of \(l\) consecutive cells a mark multiplies by \(1+u\). Each mark occurs in \(l\) windows. Windows containing both encounter them at separation \(r\) or \(m-r\), with exactly the two indicated counts. This is a two-mark instance of the cyclic product expansion in [Pillar 42, §8](../astra_datg42_directed_quasimetrics_cut_cones_flow_cut_allq/report.md), now with equal-size cells and finite fillings. For \(r<t\le K\),
\[
 S_r-S_t=
 \frac{u^2 z^{r+1}(1-z^{t-r})(1-z^{m-r-t})}
 {qD(1-z)^2}\ne0 .                                                  \tag{B8}
\]
For the subtraction we may extend both quadratic coefficients to all \(l\ge0\), as they coincide for \(l\ge m\). Use \(\sum_{l\ge0}z^l(l-j)_+=z^{j+1}/(1-z)^2\), obtained by multiplying two geometric series. Both exponents in the parenthetical factors are positive. This proves the distinctness and, by self-oppositeness, the non-isomorphism in either orientation. In particular \(D^+=D_2\), \(D^-=D_1\) give \(v_q(D^+)>v_q(D^-)\). \(\square\)

### 9.3 Minimal extra measurements

**Theorem 9.2 (recovery).** On the family (B1) with the four outer parameters known, any single additional statistic sufficient to recover the score from the common data has at least \(K\) outcomes. This is attained by **one** calibrated current cost. The minimum fixed-length binary budget is \(\lceil\log_2 K\rceil\).

**Proof.** The lower bound follows from (B8). The two special cells can be specified intrinsically in the graph on which the measurement is taken. Same-cell vertices have at least \(h\) common successors. Distinct cells have at most two, since the only possible overlap is an internal successor set against a join. In each cell the unique excess tail and excess head identify the chord, and deleting it reveals its forward offset on the cycle. The special cells have odd offset. Return only the least mass of a current transporting a unit between these cells in either direction, with endpoints free in the respective cells. This is exactly \(r\) by the projected path calculation and the shortest-distance calibration in (B4) without truncation. Formula (B7) recovers the value. Encoding \(r-1\) attains the budget. The measurement reports no cell labels or chosen endpoints. For the indicated pair a single bit suffices and is necessary. \(\square\)

If the same scalar uses a flat dipole at residual price \(\lambda\), it reads \(\min(r,2\lambda)\). Its exact threshold for recovering all \(K\) possibilities is \(2\lambda>K-1\), since otherwise the last two outputs coincide and above this level the list is strictly increasing.

There is also a universal sharp threshold for a specified observation scheme. If the added datum is the **labelled** ordered dipole array at a common price \(\lambda\), it recovers every score precisely for \(\lambda>1/2\). Then by (B4) off-diagonal entries equal to one identify exactly the arcs and hence determine the game. At or below the threshold the whole off-diagonal array is constant, so even in conjunction with all the common observations in Theorem 9.1 it fails. These minimality assertions distinguish the information budget on a fixed family from the price threshold for a universal array. They impose no comparison between arbitrary real encodings.

## 10. Exact verification and scope

The [standalone verifier](verify_astra_datg87.py) uses Python standard-library integers and rational arithmetic. All ranges below are regression checks. The arguments above carry the universal quantifiers, including the limit and the infinite families. The verifier contains no random samples, external solvers, imported project modules or finite-precision tolerances.

| Subject | Independent finite checks |
|---|---|
| Intervals | 54 grids with \(2\le q\le10,\ 1\le d\le6\). All flags through triangles, signed rim reduction, winding walks, marginal and comass averages in (15)–(16), discrete cuts versus (17). Exhaustive shores on 21 grids, trace versus cycle search for orders at most ten. |
| Signed duality | Primal and dual linear certificates for both signs of fans, all offsets from zero and the essential rim on \(I(5,2),I(7,2),I(7,3)\). The rim filling problem returns an unbounded dual ray. |
| Substitution and towers | A heterogeneous base with mixed faces through tetrahedra. Tower base lengths 3 through 9, heights through 4, 3 or 2 as size permits. Direct shore enumeration through order 16, comparison with uncompressed count vectors when \((L+1)^g\le150000\), periodic subadditivity, dipole routes, all claimed simple lengths, signed cones, rectangles and tetrahedra. |
| Game and cuts | All \(3^6\) oriented graphs on four labels, retaining 2,907 free graph/cutoff pairs through cutoff six. Both directions of the score current test, every shore in (20), least sets in (32), 342 paired optimization suites. All 66 strong graphs receive exhaustive terminal flow, vertex cover and coarea checks. |
| Separation | Three full pairs in the table below. Bit-set reachability through the cutoff, uniqueness certificates, actual predecessor lists, forced supply, distortion witnesses, cone chains and link flows. Additionally 352 cases with \(2\le q\le12,\ 1\le t\le4,\ L\in\{2,7,31,125\}\) in both modes. |
| Blindness | Eight choices of the outer parameters and every spacing for each, 24 graphs. Exact cell and lifted saddles, paired differences, reverse isomorphisms, all dipole distances and thresholds, finite cone chains, degree and skeleton equality. Ordered path packing through cell size nine, with independent crossing-cycle search through two base turns on the smallest model. |

| Total order per graph | Core order | Least grade \(B_*\) | Number of graphs |
|---:|---:|---:|---:|
| 486 | 21 | 945 | 2 |
| 1,380 | 45 | 225,225 | 2 |
| 2,342 | 46 | 29,120 | 2 |

The linear checker uses rational pivots only to **find** witnesses. For \(\max\{c^\top x:Ax\le b,\ x\ge0\}\) it verifies nonnegative \(x,y\), feasibility of both sides and equal objectives. The sandwich \(c^\top x\le y^\top Ax\le y^\top b\) proves optimality. For an unbounded polar it checks a nonnegative improving ray with nonpositive constraint image, starting at feasible zero. Free cochains use the difference of two nonnegative vectors. The two opposite inequalities in the resulting dual force the exact chain equation, which is checked again. No inference relies on a solver status.

For module testing, any module containing a pair must contain all vertices distinguishing either direction of that pair. Repeatedly add every distinguisher between one fixed initial site and each newly forced member. When none remains, every exterior vertex has uniform incidences with the fixed site and hence with the set. This is the least module of the pair. The verifier checks every pair in both order-486 graphs and all translation classes of pairs in each constituent interval of all three pairs. At larger orders the proof of Theorem 8 assembles the constituent tests, using the checked private incidence signatures.

**Reproduction.** Run from the repository root with the command below.

```bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg87_directed_gmt_currents_calibrations_flat_norm_allq/verify_astra_datg87.py
```

The timed run exited **0** with **0 warnings** and **0** `__pycache__` directories under this pillar. GNU time reported **8.38 s wall time** and **30,608 KiB peak RSS**.

The scope is the directed flag complex with the costs in (2), strong density convergence in (14), and the observation schemes of §9. In particular (13) is relaxed, the power of unrestricted integral allowances precludes an absolute separation in §8, and the two link criteria supply no universal choice of support on an arbitrary free graph.

