# Directed causal diamonds at a forbidden return time

**Pure DATG · Pillar 76 · Every integer \(q\ge2\)**

## Abstract

A return cutoff gives a partial order on events with clocks. Forgetting the clocks can destroy both antisymmetry and transitivity. We compute what survives this projection, including interval volumes, coherent chain counts, maximal elapsed times and the Benincasa–Dowker layer operator. The formulas compose over unequal substitutions. A single budget of endpoint-marked diamonds recovers every strong graph. In contrast, even the statistics of all individual diamonds and all one-sided cones can miss the weighted game value. We compute the discrepancy and the least joint observation depth that detects it.

Two sufficient conditions for weighted Caccetta–Häggkvist use the links of the projected geometry. One charges external incidences along successive last exits. The other bounds a quadratic overlap of long paths with prescribed terminal edges. We characterize positive equality and separate the conditions in both directions on strong prime graphs that defeat every uniform subset dual. The results are conditional criteria. They leave the unrestricted conjecture open.

## 1. Events, marks and clocks

Let \(D=(V,E)\) be a nonempty finite simple digraph, with tail-row adjacency \(A\), open successor and predecessor sets \(O(x),P(x)\), and \(n=|V|\). Throughout, \(D\in\mathrm{QFree}(q)\) means there is no positive closed walk of length at most \(q\). Equivalently the girth exceeds \(q\), allowing infinity, by taking a shortest positive closed subwalk. Thus each walk of length at most \(q\) is simple. Write \(d\) for directed distance with infinite distance allowed, \(g=q+1\), and
\[
 M=I+qA,\qquad
 v_q(D)=\max_{w\ge0,\ \sum w=1}\min_x(Mw)_x .
 \tag{1.1}
\]
The maximum exists by compactness. A probability \(p\) with \(M^\top p\le c\mathbf1\) gives an upper bound \(c\) by averaging. A probability scoring at least \(c\) everywhere supplies the opposite bound. In particular \(v_q\le1\) implies \(1+q\delta^+\le n\) by uniform play. Positive equality means a **strictly positive** maximizing probability with all scores at least one in a case proved to have value at most one. We use \(M\equiv I\pmod q\), so its determinant and every entry of \(\operatorname{adj}(M)\mathbf1\) are one modulo \(q\), also for the transpose. Thus \(M^{-1}\mathbf1\) exists and has no zero coordinate.

### Theorem 1.1. Local order and its projection

On \(V\times\{0,\ldots,r\}\), \(r\le q\), put \((x,i)\preceq(y,j)\) if \(d(x,y)\le j-i\). In the exact clock order require a walk of length \(j-i\) instead. Both are partial orders. The projected interval from \((x,0)\) to \((y,r)\) in the two orders is respectively
\[
 A_{\le r}(x,y)=\{z:d(x,z)+d(z,y)\le r\},\qquad
 I_r(x,y)=\{z:\exists a+b=r,\ (A^a)_{xz}(A^b)_{zy}>0\}.
 \tag{1.2}
\]
In particular \(A_{\le r}=\bigcup_{j=0}^r I_j\). A strict pair means distinct endpoints. A **link at budget** \(r\ge1\) is an arc whose closed \(A_{\le r}\) has size two. Equivalently it admits no alternative path of length \(2,\ldots,r\). The link-reduced exact diamonds use (1.2) on the graph of these links, with the link budget specified separately. This simultaneous deletion need not preserve reachability within a budget.

For the projected relation \(R_r(x,y)=[d(x,y)\le r]\) the diagnostics are exact.
* A reversal on two distinct marks requires the two distances to sum to at least \(g\). In fact \(R_r\) is antisymmetric exactly when the girth exceeds \(2r\).
* For \(r\ge1\), transitivity fails exactly when some finite distance equals \(r+1\). A particular failure is a triple with both successive distances at most \(r\) and the end distance greater than \(r\). Composition into the summed budget always holds.
* Along any list with total successive distance at most \(q\), each positive sublength \(h\) costs at least \(g-h\) in reverse. The order of a list of distinct marks with such a witness is a genuine linear time order on that witness.

**Proof.** Concatenation proves transitivity with clocks, and a comparison at equal times forces equal marks. Splitting at an event gives (1.2), with unused time available for waiting in the first order. A detour has a strict interior mark by simplicity. For the warning on reduction, take a transitively closed directed path of length \(r+1\), \(r\ge2\). Only consecutive edges survive. Two short opposite paths concatenate to a return, and any circuit of length at most \(2r\) splits into two nonempty pieces of length at most \(r\). A failed composition gives a finite distance exceeding \(r\), whose shortest path has a prefix of distance \(r+1\). Conversely split such a prefix after the first step. The final assertion follows by closing the subwalk. In particular \(C_g\) already has both directions in \(R_q\), and a directed path of length \(q+1\) already fails transitivity. \(\square\)

### 1.2. What the abundances count

Use strict ordered endpoint pairs, once each, and let \(K_r(x,y)=|A_{\le r}(x,y)|-2\) for nonempty diamonds. Set
\[
 N_{D,r}(X)=\sum_{0<d(x,y)\le r}X^{K_r(x,y)},\qquad
 T_r(x,y)=\max\{j\le r:(A^j)_{xy}>0\}.
 \tag{1.3}
\]
The empty maximum is absent. The coefficient \(N_k\) counts intervals with \(k\) **interior** marks. For full size use \(X^2N\), adding \(nX\) if singleton intervals are included. For exact time use \(I_r\) and sum only over nonempty strict pairs. Proper time \(T\) counts steps. Its distribution is the histogram of the displayed maxima, keeping unreachable pairs separate.

A coherent chain in a diamond is an ordered tuple of distinct marks occurring in that order on a **single** admissible walk between the endpoints. Count the tuple once, independent of witnesses. Write \(C_k\) for the number of such \(k\)-tuples, \(C_0=1\). For global chains omit the fixed endpoints and budget the walk between first and last marks. These counts are different from \(N_k\). For strict endpoints put
\[
 F_{uv}(z)= [0<d(u,v)\le q]z^{d(u,v)},\qquad
 H_k(x,y;r)=[z^{\le r}](F^{k+1})_{xy}.
 \tag{1.4}
\]
A zero entry is defined before exponentiation at infinity. Brackets sum the indicated coefficients. Then \(H_k\) counts chains of \(k\) interior marks and the closed chain polynomial is
\[
 (1+t)^2\sum_{k\ge0} H_k t^k,\qquad
 C_k^{\rm global}(r)=[z^{\le r}]\mathbf1^\top F^{k-1}\mathbf1\quad(k\ge1).
 \tag{1.5}
\]
Indeed the least cost of a fixed tuple is the sum of its gap distances. Shortest witnesses concatenate without repetition. Endpoints are optionally marked. For exact time replace each gap by its set of possible positive lengths, compose gaps by set sum truncated at \(q\), and count a tuple if the resulting set contains \(r\). Equivalently use a formal basis \(e_S e_T=e_{(S+T)\cap[0,q]}\), unit \(e_{\{0\}}\), \(e_\varnothing=0\), and sum coefficients with \(r\in S\). Lengths are nonnegative so truncation is associative. This avoids counting the same tuple at several feasible allocations.

We report the exact local Myrheim–Meyer data \(R_k=C_k/C_1^k\), on the closed diamond or using \(H_k/H_1^k\) on a nonempty interior. For a scalar dimension use the conventional flat comparison of [Roy, Sinha and Surya, equations (9)–(11)](https://arxiv.org/pdf/1212.0631), taken here as a definition. For \(u\ge1\) put
\[
 f(u)=\frac{u}{4}\int_0^1 t^{u/2-1}(1-t)^{u-1}\,dt,
 \qquad \widehat u=f^{-1}(R_2).
 \tag{1.6}
\]
This beta integral equals \(\Gamma(u+1)\Gamma(u/2)/(4\Gamma(3u/2))\) by substituting the sum and proportion coordinates in the product of the two defining gamma integrals and integrating by parts once. With \(t=s^{2/u}\), \(f=\tfrac12\int_0^1(1-s^{2/u})^{u-1}ds\) decreases strictly and continuously from \(1/2\) to zero, by pointwise comparison and bounded convergence. Use infinity at zero and report an out-of-range ratio above \(1/2\). No estimate is assigned to an empty sample. At integer \(u\) integration by parts gives \(f(u)=\frac12\prod_{j=1}^{u-1}2j/(u+2j)\), so even the bracketing comparisons are rational. This calibration makes no claim of an embedding or a continuum limit.

For comparison in every chain degree, take the flat reference curve of the same convention,
\[
 \chi_j(u)=\frac1j\left(\frac{\Gamma(u+1)}2\right)^{j-1}
 \frac{\Gamma(u/2)\Gamma(u)}{\Gamma(ju/2)\Gamma((j+1)u/2)}.
 \tag{1.7}
\]
Here \(\chi_1=1\) and \(\chi_2=f\). At positive integer dimensions the entire reference is rational, with
\[
 \frac{\chi_{j+1}(u)}{\chi_j(u)}
 =\frac1{j+1}\prod_{a=1}^{u-1}\frac{2a}{ju+2a}.
 \tag{1.8}
\]
Indeed the ratio of gamma factors involving \(j\) is
\(\Gamma(ju/2)/\Gamma(ju/2+u)=1/\prod_{a=0}^{u-1}(ju/2+a)\)
by integration by parts in the gamma integral. Cancel the factor at zero to obtain (1.8). In particular \(\chi_j(1)=1/j!\), \(\chi_j(2)=1/(j!)^2\). Equations (1.4)–(1.8) allow comparison at the same dimension in every degree, even if no one dimension fits the observed curve.

## 2. Tight intervals and cyclic towers

Write \(L_b=I(qb+1,b)\) for the circulant with steps \(1,\ldots,b\) on \(n=qb+1\) labels, \(b\ge1\). The sum of \(q\) steps cannot wrap. A circuit with steps \(b\) repeated \(q\) times and then 1 has length \(g\), and both uniform laws give value one.

### Theorem 2.1. The entire interval profile

Let \(s=[y-x]_n>0\) and \(1\le r\le q\). A diamond exists exactly for \(s\le rb\), with \(d=\lceil s/b\rceil\) and \(T_r=\min(s,r)\). With \(k=r-1\),
\[
 K_r(s)=
 \begin{cases}s-1&s\le kb,\\
 k(b-t+1)&s=kb+t,\ 1\le t\le b,
 \end{cases}\quad
 \frac{N_{L_b,r}(X)}n=\sum_{j=0}^{kb-1}X^j+\sum_{a=1}^b X^{ka},
 \quad
 \frac{\sum_{x,y:\ 0<d\le r} Z^{T_r(x,y)}}n
 =\sum_{j=1}^{r-1}Z^j+(rb-r+1)Z^r .
 \tag{2.1}
\]
The interior chain curve is
\[
 H_j(s;r)=[u^s z^{\le r}]\left(\frac{(u+\cdots+u^b)z}{1-zu^b}\right)^{j+1},
 \qquad R_j=\frac{H_j+2H_{j-1}+H_{j-2}}{(K_r+2)^j}.
 \tag{2.2}
\]
Negative indices give zero. Globally \(C_j=n b^{j-1}\binom r{j-1}\) for \(j\ge1\). For exact length require \(r\le s\le rb\), use the same chain formula on those displacements, and sum just their monomials in (2.1). With link budget at least two only the unit cycle remains, so exact length \(r\) gives \(n\) linear diamonds of size \(r+1\).

**Proof.** Every feasible walk lifts to an increasing list of integer offsets ending at \(s\). Each gap \(h\) realizes every length between \(\lceil h/b\rceil\) and \(h\), by successively splitting steps. The sum of the two ceiling costs at a cut is at most \(\lceil s/b\rceil+1\). In the last band the possible interior cuts are the disjoint integer intervals \([(i-1)b+t,ib]\), \(1\le i\le k\), by fitting the first part into \(i\) steps and the rest into \(r-i\). This proves (2.1). The generating function for one positive gap is the series in (2.2). A list with feasible minimum also reaches every time up to \(s\), proving the exact assertion. For global marks distribute a total at most \(r\) into \(j-1\) positive costs by choosing their increasing partial sums in \([1,r]\). Each cost allows \(b\) displacements. Every nonunit arc splits in two. \(\square\)

### Theorem 2.2. Cyclic towers

In \(C_g[H_i]\), write \(n_i=|H_i|\). Let \(B_i^\pm(x,a)\) be the closed directed balls within the child and let \(b_i^\pm\) denote their sizes. For \(y\in H_{i+h},\ 1\le h\le r\), the contribution to \(N\) of the ordered block pair \((i,i+h)\) is
\[
 X^{\sum_{j=1}^{h-1}n_{i+j}}
 \left(\sum_{x\in H_i}X^{b_i^+(x,r-h)-1}\right)
 \left(\sum_{y\in H_{i+h}}X^{b_{i+h}^-(y,r-h)-1}\right).
 \tag{2.3}
\]
Sum over \(i,h\) and add the child polynomials. Let \(l_i^+(x),l_i^-(y),l_i\) be longest walk lengths capped at \(q\) starting, ending, or unrestricted in the child. Then
\[
 T_r(x,y)=\min\left(r,h+l_i^+(x)+\sum_{j=1}^{h-1}l_{i+j}+l_{i+h}^-(y)\right).
 \tag{2.4}
\]
The cross-time histogram sums \(Z^{T_r(x,y)}\) over these pairs and the internal histograms add. For the chain curve use (1.4) with diagonal blocks \(F_i\) and off-diagonal blocks \(z^h J\) at gap \(h\), where \(J\) is all ones of the required shape. Explicitly, for a matrix \(U=(I-tF)^{-1}\), the \((i,i+h)\) block through cost \(q\) is
\[
 z^h\sum_{0=a_0<\cdots<a_p=h} t^p
 U_{i+a_0}^{\rm int}J U_{i+a_1}^{\rm int}J\cdots J U_{i+a_p}^{\rm int},
 \quad U_j^{\rm int}=(I-tF_j)^{-1}.
 \tag{2.5}
\]
Extract \([t^{j+1}z^{\le r}]\) at the chosen pair to get \(H_j\), then use (2.2)'s ratio. For independent children the closed polynomial reduces to \((1+t)^2\prod_{a=1}^{h-1}(1+n_{i+a}t)\). For tight children \(L_{b_i}\), ball sizes are \(1+ab_i\) for \(0\le a\le q\), the lengths in (2.4) all equal \(q\), and each internal series uses the gap coefficients of (2.2).

**Proof.** A cross walk must advance exactly \(h\) times. It may spend the remaining budget freely inside the visited children. Every intermediate vertex is available, while an endpoint child uses the corresponding ball. All shorter lengths down to zero for each stay are available by taking prefixes or suffixes. Group the marked gaps by changes of block to get (2.5), since their cross costs telescope. Independent phases allow at most one mark apiece. The tight specializations follow from the displacement rule. \(\square\)

## 3. Substitution with all clocks retained

For a nonempty child at each base vertex form \(D=G[H_1,\ldots,H_m]\) by retaining internal edges and making each base edge a complete directed join. A closed walk using a join projects after suppressing stays to a closed base walk no longer than itself. Child circuits embed and base circuits lift, proving the minimum rule for girth. Assume all inputs are free at the given cutoff. No short walk can leave and revisit a child. Thus all formulas below are compatible with repeated substitution. More explicitly, a traversal at any node of a substitution tree divides uniquely into successive child runs, and flattening such runs gives exactly the same walks and marks. A singleton acts as unit.

### Theorem 3.1. Volume and time laws

For different children \(i,j\) put \(h=d_G(i,j)\). Omit the pair if \(h>r\). Write
\[
 W_{ij}(r)=\sum_{a\ne i,j:\ d_G(i,a)+d_G(a,j)\le r}n_a,
 \quad
 U_i^\pm(X,l)=\sum_{x\in H_i}X^{b_i^\pm(x,l)-1}.
\]
The diamond from \(x\in H_i\) to \(y\in H_j\) is the disjoint union of all children contributing to \(W\), \(B_i^+(x,r-h)\), and \(B_j^-(y,r-h)\). Consequently
\[
 N_{D,r}=\sum_i N_{H_i,r}+
 \sum_{i\ne j:\ h\le r}X^{W_{ij}(r)}U_i^+(X,r-h)U_j^-(X,r-h).
 \tag{3.1}
\]
The proper time for the same pair is
\[
 \max_{i=i_0\to\cdots\to i_s=j,\ 1\le s\le r}
 \min\left(r,s+l_i^+(x)+l_j^-(y)+\sum_{a=1}^{s-1}l_{i_a}\right).
 \tag{3.2}
\]
Sum one monomial per endpoint pair after taking this maximum, adding the child histograms. In (1.4) the cross block is \(z^hJ\) truncated above \(q\). These rules give the full abundance, time and chain profiles.

**Proof.** Cross distances equal base distances by projection and arbitrary lifting. Within a child every distance up to the cutoff agrees with the internal one. Applying (1.2) to the three positions of a mark gives the union, including the residual budgets at both ends. The maximum over the possible runs is attained since the stays can independently be shortened to any length down to zero. This proves (3.1)–(3.2) and the matrix rule. \(\square\)

### Exact clocks and link reduction

For a direct transfer of exact diamonds, let \(P\) be the vertex by child membership matrix, \(C=\operatorname{diag}(A_{H_i})\), \(R=(I-zC)^{-1}\). Work modulo \(z^{q+1}\). Then
\[
 (I-zA_D)^{-1}
 = R+\sum_{s=1}^q z^s R P A_G (P^\top R P A_G)^{s-1}P^\top R .
 \tag{3.3}
\]
Indeed \(A_D=C+P A_G P^\top\), and each word with \(s\) joins has \(s+1\) runs. Use the support of each entry for (1.2) and the exact basis following (1.5). Concretely, for each strict pair with \(r\) in its support, sum \(X^{\sum_z[r\in S_{xz}+S_{zy}]-2}\) where \(S\) includes zero on the diagonal. The link mask at budget \(a\) keeps just entries with 1 but no \(2,\ldots,a\) in their support. Apply the ordinary finite geometric series to this masked adjacency to count the reduced diamonds. The mask can split a complete join. For instance, substitute an edge and a singleton at the two ends of a base edge. Only the second vertex of the first child retains its link to the singleton at budget two. These operations are exact functions of the child matrices, with no assumption of homogeneous children.

### Theorem 3.2. Recovery and its boundary

Fix **one** radius \(1\le r\le q\). For an ordered pair \(x\ne z\) form the section
\[
 F_{xz}=\{y:z\in A_{\le r}(x,y)\}=B^+(z,r-d(x,z)),
 \tag{3.4}
\]
with negative budgets empty. At any \(z\) whose forward eccentricity \(\max_{y:\ d(z,y)<\infty}d(z,y)\) is at least \(r-1\), the in-neighbors are precisely the labels of maximal nonempty sections among \(x\ne z\). If none are nonempty there is no entrance. The reverse test holds at a tail of backward eccentricity at least \(r-1\). Thus the single labeled family determines both the graph and (1.1) on every strong free graph. It suffices even to retain the sizes of the sections. With all budgets the first nonempty budget of each strict pair gives its distance if at most \(q\), with all larger distances initially censored. Budget one alone recovers the arcs and hence all distances by path search.

**Proof.** Formula (3.4) follows from (1.2). Any nonempty section implies an entrance, and each entrance gives the radius \(r-1\) ball. Every smaller ball is strictly smaller under the eccentricity condition by taking a shortest prefix. For a strong graph with at least two vertices take a predecessor of \(z\). Its distance from \(z\) is at least \(q\) by the return constraint. The singleton case is immediate. The same proof in reverse gives the other test. \(\square\)

The assumption has content. Take four vertices \(a,b,c,d\) with \(a\to b\to\{c,d\}\), and optionally add both edges from \(a\) to \(c,d\). Every labeled diamond at the single budget \(q\) is unchanged. The only new routes are shortcuts across an existing two-step route. Yet the values before and after are \((2+1/q)^{-1}\) and \(1/2\). Indeed minimize total nonnegative mass at row threshold one, whose reciprocal is the value by scaling. Both sinks require one each. Before adding edges, the first row also requires \(w_a+qw_b\ge1\), minimized in cost by \(w_b=1/q\). Afterwards the two unit sink masses suffice. In a different loss of information, the ordinary topology generated by all closed diamonds including diagonals is discrete because it contains all singletons. Even the unclocked relation \(R_q\) on a strong graph may be universal, for example on \(L_b\) and on any \(C_g[L_{b_i}]\). There is a value gap even between strong graphs with identical \(R_q\). Delete just \(0\to2\) from \(L_b\) for \(b\ge4\). The unit cycle survives. Displacement 2 costs at most two, and all other shortest distances persist. For a final remainder 2 following a full step, replace \((b,2)\) by \((b-1,3)\), avoiding any use of step 2. Thus \(R_q\) stays universal. The uniform dual now has a strict column at 2. Value one would force all rows to bind, hence all primal coordinates to be positive by §1, a contradiction. The labeled diamonds still detect the change by (3.4). Section 8 quantifies the further loss from forgetting joint incidence.

## 4. Timelike chains and spacelike slices

Use ambient distances even on a selected set of marks. A **chain** is a set that admits an ordering on one walk of length at most \(q\). A **slice** is a set whose distinct points are pairwise spacelike, meaning both directed distances exceed \(q\). Include the empty set in both families \(\mathcal C,\mathcal A\). A slice intersects any chain at most once, and every pair that fails to be spacelike is a two-point chain. A clique of such pairs can nevertheless lack a common walk. Write
\[
 c_j=\max_{C_1,\ldots,C_j\in\mathcal C}|\bigcup C_i|,\qquad
 a_j=\max_{S_1,\ldots,S_j\in\mathcal A}|\bigcup S_i|,\qquad a_0=c_0=0.
 \tag{4.1}
\]
Thus \(a_1\) is width and \(c_1\) counts marks, one more than maximum elapsed time. Let \(\theta,\chi\) be the least indices reaching \(n\) for \(c,a\), respectively. Both families are hereditary, so disjoint sets suffice in (4.1).

### Theorem 4.1. Two partition bounds with a sharp error estimate

For \(k\ge1\), put
\[
 \widehat a_k=\min_{\Pi\text{ chain partition}}\sum_{T\in\Pi}\min(k,|T|)
     = n-\max_{0\le j\le n}(c_j-kj),\qquad
 \widehat c_k=n-\max_{0\le j\le n}(a_j-kj).
 \tag{4.2}
\]
The latter is the analogous minimum over slice partitions. Let \(\tau\) be the least number of marks whose removal leaves the chain family of a partial order on the remaining marks, with distances still measured in the original graph. Then
\[
 0\le \widehat a_k-a_k\le\tau,\qquad
 0\le \widehat c_k-c_k\le\tau .
 \tag{4.3}
\]
In particular \(a_1\le\theta\) and \(c_1\le\chi\), with both equalities in the poset case. Equality at the lower end of either estimate holds exactly when there are \(k\) disjoint sets from the family being maximized and a partition from the opposite family such that every part of size at most \(k\) is covered and every larger part meets all \(k\) sets. The upper estimate for \(\widehat c_1-c_1\) is sharp even on strong graphs.

**Proof.** Intersection in at most one point gives the inequalities from below and the stated optimality certificate by summing the losses on the parts. In a partition the saving from singleton cost is the sum of \(|T|-k\) on parts of size greater than \(k\), bounded by the maximum in (4.2). Conversely take disjoint sets realizing \(c_j\), discard empty parts and fill the rest with singletons. The saving is at least \(c_j-kj\). This also proves the exchanged formula.

Here is a proof of both poset equalities. In a finite strict order build nodes \(s,t,x^-,x^+\) for all elements \(x\), with unrestricted arcs
\[
 s\to x^-,\qquad x^+\to t,\qquad x^+\to y^-\quad(x<y),
\]
of profit zero and unit-capacity arcs \(x^-\to x^+\) of profit one. Add a return arc \(t\to s\). Nonnegative integral circulations decompose into disjoint chains, one per unit of return flow, since deleting the return leaves an acyclic network. Conversely each such family gives a circulation. All flows are bounded by the number of elements.

For an optimal integral circulation, keep unsaturated arcs in the forward direction with their profits, and include the reverse of every used arc with negated profit. No positive-profit cycle remains, since moving a unit around it would improve the circulation. Hence integer potentials \(p\) exist with \(p_v\ge p_u+h\) on each residual arc \(u\to v\) of profit \(h\). Take maximum walk profits from a new source with zero arcs to all nodes, deleting nonpositive cycles, and shift to \(p_s=0\). Adding \(p_u-p_v\) to each original profit leaves the objective unchanged by conservation. A positive adjusted profit forces saturation and a negative one forces zero flow. Thus the optimum is the sum of capacity times positive adjusted profit over finite-capacity arcs.

Write \(d_x=p_{x^+}-p_{x^-}\). Always \(p_{x^-}\ge0\), \(p_{x^+}\le p_t\), and \(p_{y^-}\ge p_{x^+}\) if \(x<y\). The elements with \(d_x>0\) split into at most \((p_t)_+=\max(p_t,0)\) antichains by the positive integer \(p_{x^+}\), which strictly increases along comparable pairs of these elements. The number of remaining elements is at most \(R=\sum_x(1-d_x)_+\).

* With unrestricted return of profit \(-k\), one has \(p_t\le k\) and the optimum is \(R=\max_j(c_j-kj)\). Thus \(a_k\ge n-R=\widehat a_k\).
* With return capacity \(k\) and profit zero, the optimum is \(c_k=R+k(p_t)_+\). Partition by the preceding antichains and put remaining elements in singletons. The partition cost is at most \(c_k\), giving \(\widehat c_k\le c_k\).

On deleting \(\tau\) marks as specified, the slices restrict precisely to the antichains because two-point chains determine them. Both maxima can only decrease under restriction and either optimal partition there extends by \(\tau\) singletons. This proves (4.3). Sharpness follows below. \(\square\)

### Theorem 4.2. Exact substitution for every union size

For \(D=G[H_i]\), take \(S_1,\ldots,S_k\) among the slices of \(G\). Then
\[
 a_k(D)=\max_{S_1,\ldots,S_k}\sum_i a_{m_i}(H_i),\qquad
 m_i=|\{j:i\in S_j\}|.
 \tag{4.4}
\]
In particular width is maximum slice weight in the base with weights \(a_1(H_i)\), and \(\chi\) is the smallest number of base slices meeting every demand \(\chi(H_i)\) in multiplicity.

For chains use \(c_D(t_1,\ldots,t_k)\), the same union maximum with individual budgets \(0\le t_j\le q\), also allowing the empty list. For each \(j\) choose an empty list or an ordered list \(P_j\) of distinct blocks and a budget \(u_{ji}\ge0\) at every listed block, all integral. Require
\[
 \sum_{(i,h)\text{ consecutive in }P_j}d_G(i,h)+\sum_{i\in P_j}u_{ji}\le t_j .
\]
Then
\[
 c_D(t_1,\ldots,t_k)=\max_{P,u}\sum_i c_{H_i}\big((u_{ji})_{j:i\in P_j}\big).
 \tag{4.5}
\]
Equal budgets \(q\) recover \(c_k\) and hence \(\theta\).

**Proof.** Distinct blocks have cross distances given by the base. A walk leaving and returning to a block would project after suppressing stays to a forbidden short closed walk. This gives (4.4) by projecting each slice and then choosing optimal internal slices independently on its appearances. In (4.5) project just the marked blocks, grouping consecutive marks from each. The internal subwalks and the shortest distances between successive marked blocks meet the budget. Conversely realize the optimal internal marks on the assigned walks, using a singleton in place of an empty selection if needed. Join successive blocks by shortest base paths, with arbitrary vertices in intermediate blocks. Complete cross incidence permits all joins. The budget prevents any repeated block after suppression of stays. This proves both directions. \(\square\)

### 4.3. Exact profiles and wraparound defects

Set \(L=q+1\). In a tower \(C_L[H_i]\), distinct phases are always comparable in both directions. Hence \(a_k=\max_{\sum m_i\le k}\sum_i a_{m_i}(H_i)\), width is the largest internal width, and \(\chi=\sum_i\chi(H_i)\). In (4.5) the external cost for a nonempty list is the sum of its successive positive clockwise gaps, necessarily less than \(L\). Here \(c_1=L\) by visiting every phase. For independent phases of sizes \(b_i\) sorted as \(b_{(1)}\ge\cdots\ge b_{(L)}\), one has
\[
 a_k=\sum_{h=1}^{\min(k,L)} b_{(h)},\qquad c_k=\sum_i\min(k,b_i).
 \tag{4.6}
\]
Indeed a chain takes at most one point per phase and every such selection fits by starting at the first selected phase in a fixed linear listing. Partition into chains by the ordinal number in each phase and into slices by phase. These partitions attain both bounds by counting cells of the array of phase rows, left justified with row lengths \(b_{(h)}\).

For the tight interval \(I(qb+1,b)\), put \(n=qb+1\). Every pair is comparable since every positive displacement is a sum of at most \(q\) allowed steps. Consecutive blocks of at most \(L\) vertices fit and no chain can be larger. Thus
\[
 a_k=\min(k,n),\quad c_k=\min(kL,n),\quad
 \widehat c_k=n,\quad \widehat a_k=\lfloor n/L\rfloor\min(k,L)+\min(k,n\bmod L).
 \tag{4.7}
\]
The last identity follows from (4.2) by testing the two integers bordering \(n/L\). A poset restriction must be a total order since all pairs are comparable, so it retains at most \(L\) marks. Any \(L\) consecutive marks work. Hence \(\tau=n-L=\widehat c_1-c_1\).

More generally for the directed cycle \(C_m\), \(m\ge L\), let \(b=\lfloor m/L\rfloor\). Then
\[
 c_k=\min(m,kL),\qquad a_k=\min(m,kb),\qquad
 \theta=\lceil m/L\rceil,\qquad\chi=\lceil m/b\rceil .
 \tag{4.8}
\]
Chain packing uses consecutive blocks. A slice needs circular gaps at least \(L\), hence has size at most \(b\). For \(k\le L\), take the first \(k\) residue classes modulo \(L\) on the first \(bL\) positions. For \(k>L\) and \(kb\le m\), use the \(k\) residue classes on the first \(kb\) positions modulo \(k\). Otherwise, when \(k>L\) and \(kb>m\), split the circle into \(b\) consecutive blocks of lengths between \(L\) and \(k\), possible since \(bL\le m\le bk\). Use position in the block as color. Repeated positions have circular gaps at least \(L\).

For \(m>3q\) every pairwise comparable set fits a chain. Relative to one of its points all others are within \(q\) clockwise or counterclockwise steps. If the two extreme offsets span more than \(q\), the opposite gap is at least \(m-2q>q\), a contradiction. Yet whenever \(L\nmid m\), (4.8) gives both \(\theta>a_1\) and \(\chi>c_1\). Thus even perfect agreement between cliques and chains leaves a global obstruction to both partition equalities.

## 5. The retarded layer operator

Use integer dimension \(d_0\ge2\) independent of width \(b\) and cutoff \(q\), with \(h=\lfloor d_0/2\rfloor+1\). We use the conventional Benincasa–Dowker–Glaser coefficients in units of the positive off-diagonal prefactor, with unit discreteness length. The coefficient convention is taken from [Glaser, §§1–2](https://arxiv.org/pdf/1311.1701). We give the defining data explicitly. The extension to a projected cutoff diamond is our convention. We make no continuum approximation.
\[
 P(u)=\prod_{i=1}^h(1+d_0u/(2i)),\quad
 c_j=\sum_{a=0}^j(-1)^a\binom ja P(a),\qquad
 T=\begin{cases}\binom{2l}l/(2l+2)&d_0=2l,\\
 2^{d_0-1}/(d_0+1)&d_0\ \text{odd}.
 \end{cases}
 \tag{5.1}
\]
In these units the diagonal is \(-T\). Indeed the even ratio in factorial notation is \(l(2l-1)!/((l+1)!l!)\), giving (5.1). The alternating binomial transform is a signed finite difference, so \(c_j=0\) for \(j>h\). More explicitly, expand \(P(u)\) into ordinary powers. The \(j\)-th forward difference of \(u^a\) at zero counts onto functions from \(a\) objects to \(j\) boxes by inclusion-exclusion. Thus \((-1)^jc_j>0\) through \(h\). Binomial inversion gives \(P(u)=\sum_{j=0}^h(-1)^jc_j\binom uj\), first on nonnegative integers by canceling the alternating inner binomial sum and then as polynomials. In particular \(\sum c_j=P(-1)\).

For \(L_j(y)=\{x:0<d(x,y)\le q,\ K_q(x,y)=j\}\), define the normalized operator, scalar and action by
\[
 (B^{(d_0,q)}\phi)(y)=-T\phi(y)+\sum_j c_j\sum_{x\in L_j(y)}\phi(x),
 \quad \mathcal R(y)=-2(B\mathbf1)(y),\quad
 S_{\rm BD}=\tfrac12\sum_y\mathcal R(y)=nT-\sum_jc_j N_j.
 \tag{5.2}
\]
The last identity counts each strict pair once. To use a common physical scale on the operator, multiply by \(\beta_{d_0}/\ell^2\), and scale the curvature and action accordingly, with a further volume factor if desired. All results below concern (5.2). Scalar flatness means vanishing at every vertex. Action zero alone is a weaker equation. On a single directed edge at dimension two, (5.1) gives \(T=1/2,c_0=1\), so the two curvatures are \(1,-1\).

**Substitution.** Denote the coefficient functional by \(\mathcal L(X^a)=c_a\). Diagonal blocks of \(B\) are the child operators. The entry at row \(y\in H_j\), column \(x\in H_i\), \(i\ne j\), vanishes for \(s=d_G(i,j)>q\). Otherwise it is
\[
 c_{W_{ij}(q)+b_i^+(x,q-s)+b_j^-(y,q-s)-2}.
 \tag{5.3}
\]
The action is the sum of child actions minus \(\mathcal L\) applied to the cross sum in (3.1). Both statements follow from the disjoint union in Theorem 3.1, giving the field operator even on nonconstant fields.

### Theorem 5.1. An exact sign classification on tight intervals

Set \(k=q-1\), extend \(c_j\) by zero above \(h\), and put
\[
 U=\min(k,h+1),\qquad V=\min(b,1+\lfloor h/U\rfloor),\qquad
 E_{U,V}=T-\sum_{j=0}^{UV-1}c_j-\sum_{i=1}^V c_{Ui}.
 \tag{5.4}
\]
Then
\[
 (B\phi)(y)=-T\phi(y)+\sum_{s=1}^{qb}c_{K_q(s)}\phi(y-s),
 \qquad \mathcal R=2E_{U,V},\qquad S_{\rm BD}=nE_{U,V}.
 \tag{5.5}
\]
In particular the following finite list of disjoint regimes per dimension specifies the entire flat locus and both signs, without constructing graphs. For \(1\le U\le h+1\) take \(q=U+1\) if \(U\le h\) and the whole ray \(q\ge h+2\) otherwise. For \(1\le V\le1+\lfloor h/U\rfloor\) take \(b=V\) except that the last entry represents all \(b\ge V\). Keep a cell as flat precisely when its rational entry (5.4) is zero, and otherwise give it that entry's sign. This is a finite arithmetic classification for variable dimension, with no extrapolation from a bounded search. All odd dimensions have **empty** flat locus. The same holds in even dimension \(2l\) whenever \(\binom{2l}l/(l+1)\) is odd. The ray \(q\ge h+2\) always has positive curvature.

Here are complete low-dimensional sign tables encoded by **half** the curvature. Each row lists widths \(1,2,\ldots\), with the last value repeated forever. The row index is the clock spacing \(k\) of the second sum, independent of dimension.

| \(d_0\) | \((c_0,\ldots,c_h)\) | \(k=1\) | \(k=2\) | \(k=3\) | \(k\ge4\) |
|---:|---|---|---|---|---|
| 2 | \(1,-2,1\) | \(3/2,5/2,3/2\) | \(1/2,-1/2\) | \(1/2\) | \(1/2\) |
| 3 | \(1,-27/8,9/4\) | \(27/8,9/2,9/4\) | \(9/8,-9/8\) | \(9/8\) | \(9/8\) |
| 4 | \(1,-9,16,-8\) | \(9,2,-6,2\) | \(-7,-15\) | \(1,9\) | \(1\) |

**Proof.** Translation and (2.1) give the two sums with \(k,b\) in place of \(U,V\). Once \(kb>h\) the first sum has stabilized and extra multiples contribute zero. This proves the clipping and the table by substitution. For even dimension \(P(a)=\binom{h+la}h\) is integral for integer \(a\ge0\), giving the parity obstruction. On the ray the answer is \(T-P(-1)\). The product vanishes in even dimension. In odd dimension \(d_0=2h-1\), the absolute numerator factors in \(P(-1)\) are one extra 1 and the odd numbers through \(2h-3\) (equivalently \(|P(-1)|=(2h-3)!!/(2^h h!)\)). This is less than one, whereas \(T\ge1\) by induction on odd dimension.

Here are details excluding flatness in every odd dimension. Put \(D=2^h h!\) and \(Q(a)=DP(a)\). The number \(T=2^{2h-2}/(2h)\) has odd reduced denominator since \(2h-3\ge\nu_2(h)\) for \(h\ge2\) (use \(\nu_2(h)\le h-1\)). For even \(a\ge0\), \(P(a)\) is an integer. For odd \(a\), \(Q(a)\) is odd. Consequently \(Dc_1\) is odd and \(Dc_j\) for \(j\ge2\) is even, since odd-index binomial coefficients in row \(j\) sum to \(2^{j-1}\). The index 1 occurs once in (5.4) unless \(k=1,b\ge2\), excluding all other cases after multiplication by \(D\).

In the exception the sum subtracted from \(T\) is \(2\sum_{j=0}^{b-1}c_j+c_b-1\). At \(b=2\) it is \(4-4P(1)+P(2)\), which has even reduced denominator since \(8\mid D\) and \(Q(1)\) is odd. At \(b\ge3\) the doubled prefix times \(D\) is 2 modulo 4. For odd \(a\), \(Q(a)\equiv Q(1)a^h\pmod4\) by factoring \(a\) from each factor modulo 4. Thus \(Dc_b\) modulo 4 is \(-Q(1)\) times \(2^{b-1}\) for even \(h\), or times \(b2^{b-2}\) for odd \(h\), by summing \(a\binom ba\) over odd indices. This leaves only \(b=3\) with \(h\) odd. The sum there is \(6-9P(1)+5P(2)-P(3)\). For \(h=3,5\) it is respectively \(59/4,-51607/32\). For \(h\ge7\), each factor ratio in \(P(3)/P(2)\) is at least \(13/10\), and \((13/10)^7>5\). The sum is negative. This completes the proof. \(\square\)

### Theorem 5.2. A prime curvature perturbation

For \(b\ge3\) delete the arc \(0\to1\) of \(L_b\), giving \(J_b\). This strong prime graph has unequal degrees and is outside the regular interval family. With \(a=2,\ e=(q-1)b+1\),
\[
 N_{J_b,q}-N_{L_b,q}=-1+2\sum_{s=a}^{e}(X^{K_q(s)-1}-X^{K_q(s)}).
 \tag{5.6}
\]
The action change is \(c_0-2\sum_{s=a}^e(c_{K_q(s)-1}-c_{K_q(s)})\). For the full operator remove entry \((1,0)\) and add \(c_{K_q(s)-1}-c_{K_q(s)}\) at both \((s,0)\) and \((1,1-s)\) for every displayed \(s\). Multiplication of the change by \(-2\mathbf1\) gives the curvature change.

**Proof.** All other distances up to the budget persist. At a displacement greater than \(b\) take steps of size \(b\) and a final remainder if needed. A remainder of one can be combined with one full step and replaced by steps \(2,b-1\). No route of at most \(q\) steps survives from 0 to 1. Thus an interior mark can only be lost at \((0,y)\) through mark 1 or at \((x,1)\) through mark 0. In the first case one needs \(d(1,y)\le q-1\). In the second one needs \(d(x,0)\le q-1\). Accordingly the displacement range is **all** \(2\le s\le(q-1)b+1\). The operator and polynomial follow by subtracting one mark in precisely these entries and dropping the deleted pair. Strength and primeness are proved by the common argument in §7. \(\square\)

## 6. Two weighted criteria

Use the **two-step links** throughout this section. They are exactly the arcs with no interior in their two-step diamond. Form their weak components \(V_i\), including isolates. Both tests use this intrinsic decomposition. Cross arrows can be incomplete and no quotient freeness hypothesis is imposed.

### Theorem 6.1. Criterion A by external charges along link cycles

Require the link graph to be a disjoint union of directed cycles. Let there be \(m\) cycles, of lengths \(n_i\). Measure forward lengths in each link order. At \(x\in V_i\) let \(f(x)\) be its furthest **internal** exit and \(a(x)\) the positive advance to it. The following two inequalities suffice for \(v_q\le1\).
\[
 \begin{split}
 &\sum_{t=0}^{q-1} a(f^t x)< n_i\quad(x\in V_i),\\
 &\sum_{i\ne j}\max_{x\in V_i} F_i(x,y)\le m-1\quad(y\in V_j),\qquad
 F_i(x,y)=\sum_{t=0}^{q-1}[f^t x\to y].
 \end{split}
 \tag{6.1}
\]
Positive equality holds exactly under the following three conditions.

1. Each internal graph is \(L_{b_i}\) in its link order.
2. For each outside target \(y\), each sending component sends either all its vertices or none to \(y\). Exactly \((m-1)/q\) components send all.
3. Let \(e_{ij}\) count these targets in \(V_j\) for source \(i\ne j\), and put \(e_{ii}=0\). The equations
\[
 W_i+q\sum_{j\ne i}e_{ij}W_j/n_j=1
 \tag{6.2}
\]
have a strictly positive solution. It sums to one and the unique positive equality law is \(w_x=W_i/n_i\).

**Proof.** Take any probability \(w\). Start at a maximum atom \(x_i\) in each component. Average the scores of its \(q\) successive rows \(x_i,f x_i,\ldots,f^{q-1}x_i\), obtaining \(s_i\). The half-open forward intervals, excluding each start and including its last exit, are disjoint by (6.1). They miss \(x_i\) and contain all internal exits of their respective rows. The diagonal contribution is at most \(w_{x_i}\). Thus
\[
 s_i\le w(V_i)+\sum_{y\notin V_i}F_i(x_i,y)w_y,
 \qquad m\min Mw\le\sum_i s_i\le1+(m-1).
 \tag{6.3}
\]
This uses actual external hits along the trace. Replacing a partially occupied join by a full join can increase the second charge.

Suppose \(w>0\) and \(Mw\ge\mathbf1\). Every choice of maxima realizes equality throughout. For each such start all \(q\) row atoms are maximal, the internal exits fill their intervals, and the union covers the component except the start. Hence \(f^q x\) is the immediate predecessor of \(x\) for every maximum. Since \(q\ge2\), \(f\) preserves the maxima, so the predecessor does too. They are the whole component. Thus \(f^q\) is the predecessor permutation and \(f\) commutes with it. A map commuting with a full cycle is a rotation, as its value at one point determines all others. Full coverage now gives \(qa=n_i-1\), proving condition 1.

Each chosen start realizes every external maximum by positivity. Subtract consecutive length-\(q\) sums along \(f\) to see that the incidence of a fixed outside column at \(x\) equals its incidence at \(f^qx\). This proves the all-or-none assertion. The column budget binds, giving condition 2. Every row occurs as a start and binds, yielding (6.2). Conversely summing (6.2) gives \(m\sum W_i=m\) by condition 2. The displayed law scores one everywhere. Uniqueness follows from invertibility of \(M\). \(\square\)

### Theorem 6.2. Criterion B by quadratic overlap of proper-time paths

Find a positive probability \(p\) constant within each weak link component, with arbitrary masses between components. At each target \(y\) separately, distribute \(p_x\) units for every \(x\to y\) among paths of **exact length** \(q\) ending with \(x\to y\). An empty menu for a required edge fails. For \(z\ne y\) let \(L_y(z)\) be the total path mass visiting \(z\). Require
\[
 \mathcal E_y=\sum_{z\ne y} L_y(z)^2/p_z\le 1-p_y\qquad(y\in V).
 \tag{6.4}
\]
This suffices for \(v_q\le1\). It is a finite convex feasibility test. For each target the equivalent test against arbitrary nonnegative prices \(u_z\) is
\[
 \left(\sum_{x\to y}p_x\min_{\gamma:\ \mathrm{last}(\gamma)=xy}
                  \sum_{z\in\gamma\setminus\{y\}} u_z\right)^2
 \le (1-p_y)\sum_{z\ne y}p_z u_z^2 ,
 \tag{6.5}
\]
where the same length restriction applies. Positive equality, and in fact value one, occurs exactly when
\[
 L_y(z)=p_z\quad(z\ne y,\ \text{all }y),
 \qquad M^{-1}\mathbf1>0 .
 \tag{6.6}
\]
In this case the two unique optimal laws are \(M^{-1}\mathbf1\) and \(p=M^{-\top}\mathbf1\). If the forward version also passes with the same masses, equality is equivalent to complete occupancy in both directions, and the two laws coincide.

**Proof.** Paths have \(q\) distinct nonterminal marks. Thus \(\sum_{z\ne y}L_y(z)=q p(P(y))\). In fact one has the identity
\[
 2(1-(M^\top p)_y)=
 1-p_y-\mathcal E_y+\sum_{z\ne y}(L_y(z)-p_z)^2/p_z .
 \tag{6.7}
\]
This proves the bound and identifies every source of loss. Convexity follows by writing \(a^2/b=\sup_t(2ta-t^2b)\) for \(b>0\), since the routing equations are linear. Cauchy–Schwarz proves (6.5) from (6.4). Conversely at fixed positive \(p\) minimize \(\mathcal E_y\) on the compact product of path simplices. Set \(u_z=L_y(z)/p_z\) there. Moving an infinitesimal amount from a used path to any alternative has nonnegative derivative, so each used path minimizes its price. Now (6.5) says \(\mathcal E_y^2\le (1-p_y)\mathcal E_y\), proving sufficiency even if the minimum is zero.

At value one every row binds against an optimal law by positivity of \(p\). The inverse observation in §1 forces that law to be strictly positive, hence all columns bind. Equation (6.7) gives complete occupancy. Conversely (6.6) gives \(M^\top p=\mathbf1\), so pairing shows the positive inverse vector has sum one. All optimal opponents must bind, giving uniqueness. With forward occupancy as well we have \(Mp=\mathbf1\). Conversely if both tests pass at equality, the reverse upper certificate \(Mp\le\mathbf1\) binds by pairing with \(M^\top p=\mathbf1\). \(\square\)

The unrestricted distribution of mass among paths matters. Shortcuts between marks are allowed. Distinct paths can share vertices and an individual load can exceed its local mass when there is slack in (6.4). The reverse shortest-chain test of [Pillar 34, §6](../astra_datg34_directed_incidence_hopf_algebras_and_chromatic_symmetric_allq/report.md) instead uses rank-increasing paths and individual capacities. The last-exit argument in [Pillar 56, Theorem 6](../astra_datg56_directed_coarse_hyperbolic_cat0_helly_allq/report.md) treats a single circular order. The additions here are the simultaneous charges (6.1) across intrinsic link cycles and the path energy with its exact price dual (6.4)–(6.7). We claim separation of the specific hypotheses proved below.

### 6.3. What the two budgets allow

For A take a directed \((q+2)\)-cycle with a shortcut \(0\to2\) as base. Replace each vertex by a \(g\)-cycle and implement each join by sending just label 0 to the whole next child. Freeness follows by projection, since the shortest base circuit has length \(q+1\). Every cross edge splits through an internal predecessor of its head. The link cycles are the children. Every trace takes \(q\) consecutive unit steps, so each sending child charges at most one to a target. Even two senders fit the budget \(q+1\). Completing the joins would charge \(2q>q+1\) at phase 2, and the uniform base dual fails there as well.

For B take the directed cycle of length \(n=4q-1\) with the single shortcut \(0\to2\). The girth is \(n-1\) and the links are the unit cycle. Use uniform mass and take the backward unit continuation of every prescribed terminal edge. Away from 2 the energy is \(q/n\). At 2 the two lists have \(q-1\) common points and two private points, giving \((4q-2)/n=1-1/n\). Individual capacities are impossible for **any** positive masses. Vertex 0 already bears its entire capacity as an immediate predecessor of 2, and all paths via 1 must use it again. The arrival through 1 also has no rank-two shortest extension. This separates the energy mechanism from full-length disjoint-copy tests.

## 7. Prime separations at every cutoff

Fix any \(b\ge3\). Use \(g=q+1\) cyclic phases numbered from zero. Phase 0 is \(L_{b+1}\). Phases other than 0 and 1 are \(L_b\). From each phase to the next include the entire join except \(0_i\to0_{i+1}\), where the subscript denotes the phase and the numeral the internal label. **Keep the join entering phase 0 complete.** There are no other cross edges. Use either of these choices in phase 1.
\[
 \begin{array}{c|l}
 D_A & \mathbb Z_{qb+2},\ \text{steps }1,\ldots,b\ \text{and one extra arc }0\to b+1\\
 D_B & J_b=L_b-\{0\to1\}
 \end{array}
 \tag{7.1}
\]

### Theorem 7.1. Incomparability and classical obstructions

For every pair of parameters both examples are strong, prime, irregular in each direction and nonnormal. Both have girth \(g\) and \(v_q<1\). The entries in the following table concern success of the named tests.

| Family | A | B | Any uniform subset dual | Pillar 48 scalar or rooted covers | Pillar 56 Theorems 6, 7, 8 |
|---|---|---|---|---|---|
| \(D_A\) | yes | no | no | no | no |
| \(D_B\) | no | yes | no | no | no |

**Geometry and primeness.** Cross movement requires a full circuit to return. The stretched phase cannot close in at most \(q\) steps, since a simple circuit uses its extra edge at most once and gains at most \(qb+1\). The other phases are free by deletion or step sums. The surviving transversal circuits have length \(g\). All phases are strong by the unit cycle, except that in \(J_b\) the circuit \(1,2,\ldots,qb,1\) and the detour \(qb,0,2\) suffice. The joins then give strength.

A module is a set to which each outsider has constant incidence in each direction. In a strong graph every nonempty proper module has an external predecessor. Internally such a module lies in a forward segment of at most \(d+1\) consecutive labels for step bound \(d\) (normally just \(d\)). If the extreme labels are \(a,a+t\) with \(1\le t\le d\), the outsider \(a-d\) sees just the first extreme. Here \(n_i>2d\) and step \(d\) survives. The only exception is the stretched phase when \(a-d=0,t=1\). Then \(a+t+d\) is exterior and receives from the second extreme alone. This proves internal primeness, including Theorem 5.2.

In the whole graph an exterior predecessor confines a module to its own and the next phase. If both are met, an entrance from the phase before these two distinguishes them. Hence a proper nonsingleton module would be a full phase, distinguished by an incident missing cross edge. Both degree sequences vary already at ordinary and exceptional labels of the end phases of the incomplete joins. At label 0 of phase 0 the indegree and outdegree differ if the adjacent sizes are equal. In \(D_A\) the next phase has one extra vertex and the preceding phase has ordinary size, so use a **nonzero** label of phase 0 there. A difference of degrees gives unequal diagonals of \(AA^\top\) and \(A^\top A\).

**Links and criterion A.** Every cross arc admits a two-step route by first moving within its source phase, since there are at least two internal exits and at most one fails to join the target. Internal two-step witnesses cannot leave their phase. On a full or stretched interval the links are precisely unit steps, by step sums and splitting. In \(J_b\) the surviving unit steps form a spanning undirected path, and \(-1\to1,0\to2\) are additional links since their sole possible splits used the deletion. Hence the weak link components are exactly the phases. A fails on \(D_B\) because the links do not form cycles. On \(D_A\) a trace advances at most \(qd\) in a regular phase, at most \(qb+1\) in the stretched one. Indeed before a first wrap the extra advance occurs at most once. Each target has at most one external sending phase and its charge is at most \(q=m-1\). This proves A.

For a direct strictness certificate on \(D_A\), give each phase total mass \(1/g\), uniformly except in the stretched phase where label 0 is omitted and the other \(qb+1\) labels share its phase mass equally. Call the support \(S\). External column contributions are at most \(q/g\). Inside the stretched phase the extra edge has zero tail mass, so internal contributions are at most \(1/g\), strictly less at the omitted column and at label 1, which lost a predecessor. The regular phases contribute exactly \(1/g\) internally. At value one the column law would vanish off \(S\) and bind all rows on \(S\), so its restriction would be \(M_{SS}^{-1}\mathbf1\). The congruence of §1 makes every coordinate nonzero, contradicting the strict column at label 1.

**Criterion B.** Write \(P_i\) for the mass of phase \(i\). On \(D_A\) any admissible \(p\) must satisfy \(P_i+qP_{i-1}\le1\) in each regular phase by a nonzero column. The extra target \(b+1\) in the stretched phase gives a strict inequality of that type since \(1+q(b+1)>qb+2\). Summing is impossible.

On \(D_B\) use \(P_i=1/g\) uniformly inside each phase. At a target \(y\) in a phase of step bound \(d\), route each surviving internal predecessor \(y-a\), \(1\le a\le d\), backward through
\[
 y-a,\ y-a-d,\ldots,y-a-(q-1)d.
 \tag{7.2}
\]
These lists are disjoint by the integer offsets \(1,\ldots,qd\). Every subsequent reverse step survives. For external arrivals start with the uniform masses on the preceding phase, omitting any predecessor missing its terminal edge. Continue backward through each of the other \(q-1\) external phases. Between two consecutive phases of sizes \(u,v\) use a coupling of uniform laws. Start all entries at \(1/(uv)\), and at an incomplete join subtract this amount at \((0,0),(1,1)\) and add it at \((0,1),(1,0)\). This preserves both marginals and avoids the hole. Condition on the current point to get transition probabilities. Starting from a submeasure of the uniform law scaled by \(1/g\) yields another such submeasure at every step by nonnegativity. The external lists visit each other phase once and never enter the internal lists. Thus \(L_y(z)\le p_z\) everywhere and (6.4) holds. A missing join makes a column strict, so Theorem 6.2 excludes value one. With complete joins and all phases regular the same construction fills all slots, and both laws with these phase masses score one. This gives positive equality in both criteria, including unequal phase sizes.

### 7.2. Excluding every uniform subset

If a uniform law on \(S\ne\varnothing\) were a dual at one, let \(r_i=|S\cap V_i|\), \(s=\sum r_i\). Multiply all column inequalities by \(s\). We claim
\[
                     q r_{i-1}+r_i\le s\quad\text{for every }i .
 \tag{7.3}
\]
In a regular phase sum the inequalities over the phase. The internal contribution is \(n_i r_i\) and a single join hole loses at most \(q\). In \(J_b\) the internal deletion loses at most a further \(q\). Since \(n_i>2q\), division and integrality prove (7.3).

In the stretched phase abbreviate \(n=n_i,r=r_i\), write \(u=[0_i\in S]\) and \(v=[0_{i-1}\in S]\). The internal sum is \((n-1)r+qu\). A violation of (7.3) requires \(n-r\le q(v-u)\) and the excess can be at most one since \(n>q\). If \(r=n\), the extra target has internal load \(1+q(b+1)>r-1\) and full cross load, impossible. Otherwise \(a=n-r\in[1,q]\), \(u=0,v=1\). The internal loads must be at most \(r-1\) off label 0 and at most \(r-1+q\) there. Total slack in these inequalities equals \(q-a\). Each selected column off 0 has load congruent to 1 modulo \(q\), hence slack congruent to \(-a\). If \(a<q\), at least two such columns each consume at least \(q-a\). If \(a=q\), an unselected nonzero column has load divisible by \(q\) and bound congruent to 1, despite zero slack. Both are impossible.

On summing (7.3) we obtain equality everywhere, since \(m=g\). The recurrence around the cycle forces a common \(r>0\) (subtract \(s/g\) and iterate multiplication by \(-q\)). The complete entrance into phase 0 forces every internal column there to have load exactly \(r\), by the phase sum. Since \(M_0^\top\) is invertible and sends ones to \(n_0\mathbf1\), its indicator vector must equal \((r/n_0)\mathbf1\). This requires \(r=n_0\), impossible in a smaller phase.

### 7.3. Precise comparison with earlier geometry

In every phase take a circuit of length \(g\) avoiding label 0. Use \(q\) maximal steps and a final 1 in regular and deleted phases, a final 2 in the stretched phase. Translation avoids zero since \(n_i>g\). The exceptional arc or deletion then plays no role. There is no chord, since it would close a shorter circuit. These vertices induce the complete tower \(C_g[C_g,\ldots,C_g]\).

* For [Pillar 48, Theorems 4–5](../astra_datg48_directed_coloring_dichromatic_sperner_netcoding_allq/report.md) an induced DAG meets at most \(q\) of these phases and at most \(q\) of their vertices apiece, since one vertex from each phase already forms a circuit. Fractional acyclic cover cost is therefore at least \(g^2/q^2\) by summing unit demands there. This exceeds \(q/(q-1)\) since \(q^2-q-1>0\), hence also exceeds \(g/q\). Even omission probabilities bounded by \(1/q\) would give a larger expected count than \(q^2\). This excludes rooted covers and the sink budgets \(p_i+qe_i\le1\). It also excludes a partition into \(q\) cyclically indexed DAGs with only internal or one-phase-forward arcs, since omitting a random phase would work. A map to any tight interval would likewise work by pulling back the deletion of a uniformly rotated consecutive block of its step width. The remainder is acyclic because no step can cross the deleted block.
* For [Pillar 56, Theorem 6](../astra_datg56_directed_coarse_hyperbolic_cat0_helly_allq/report.md) put \(P_w(x,z)=d(x,w)+d(w,z)-d(x,z)\). Take \(w=0\) in phase 0 of step bound \(d_*=b+1\), \(y=d_*+1\) there, and nonzero \(x,z\) in the preceding and following phases. Both middles give two-step geodesics, violating compulsory passage. The three products \(P_w(x,z),P_w(x,y),P_w(y,z)\) are \(0,2,q-1\) by internal distances. Thus twice the ordered defect, the maximum of the lesser adjacent product minus the direct product, is at least \(\min(2,q-1)\). This excludes the strict half-unit test, and also the weak half-unit test whenever its girth requirement \(g>4\) holds.
* For Theorem 7 there, use all vertices of the induced tower as singleton paths. In each phase two distinct open rows of the tower intersect in the next phase, have private internal successors, and miss a common point outside their union. The same holds in reverse. All four crossing witnesses persist in the ambient graph, so the selected labels lie in both crossing 2-cores (iteratively delete vertices of degree below two). Their path graph is strong of girth \(g\) and both degrees \(g+1\), with underlying degrees greater than two. This realizes the obstructing system with zero path cost.
* For Theorem 8 there, every Isbell strip \(U_x\) contains all actual exits. Indeed for every contact \(y\), \(x\to z\) implies \(d(z,y)\ge d(x,y)-1\). A selected set with strip multiplicity \(B\) and size at least \(1+qB\) would give a uniform subset dual, excluded in §7.2 regardless of contact point. The shortest-cycle averaging variant also requires a uniform subset dual.

These are failures of the named hypotheses. They do not preclude applying different tests or first changing the graph.

## 8. Identical diamond statistics with different weighted values

### Theorem 8.1. Two exceptional phases

For **every** \(q\ge2\) and \(m\ge2\), put \(n=2q+4\). Form \(D_h\) with phases indexed modulo \(n\), of sizes \(s_0=s_h=m\) and all others one. Make each phase independent and put all arrows from each phase to the next, with no other arrows. Use
\[
 U=D_{q+1},\qquad V=D_{q+2}.
 \tag{8.1}
\]
Both graphs are strong. Moving forward reaches every vertex, taking a full circuit if necessary. Every step advances exactly one phase, so girth is \(n\). They are nonisomorphic even allowing reversal, as their two exceptional phases have different unordered gaps. Indeed the phases are intrinsically the equivalence classes of equality of open out-neighborhoods, and also of equality of open in-neighborhoods.

The two graphs have identical multisets of all single directed diamonds, sorted even by budget, exact travel time and the isomorphism type of the order with endpoints distinguished. They have the same interval and chain counts, all associated Myrheim–Meyer ratios, proper times and global BD actions **simultaneously in every dimension**. Their weighted values satisfy
\[
 \frac1{v_q(U)}-\frac1{v_q(V)}
   =\frac{(1-1/m)^2(-1/q)^{q+2}}{q(1-q^{-n}/m^2)}.
 \tag{8.2}
\]
Thus take \((D^+,D^-)=(U,V)\) for odd \(q\) and \((V,U)\) for even \(q\) to obtain \(v_q(D^+)>v_q(D^-)\).

**Proof of the statistical assertion.** All ordered pairs of distinct vertices reachable within the cutoff have a unique feasible length \(t\in[1,q]\). Their closed diamond consists of the two fixed endpoints and the full intervening phases. Its order is the ordinal sum of those independent levels, since increasing phase distance realizes every comparison and a reverse trip would exceed the cutoff. Every partial chain extends to a path of length \(t\) by choosing arbitrary vertices of the skipped levels. All adjacent-level arrows are links, with no shortcuts. Every window of \(t+1\) phases has at most one exceptional phase. Here is the entire table, with the constant term in the chain polynomial counting the empty tuple.

| Window type | Endpoint pairs | Interior size | Closed chain polynomial | Proper time in steps |
|---|---:|---:|---|---:|
| Ordinary or exceptional endpoint | \(a_t=n-2(t+1)+4m\) | \(t-1\) | \((1+z)^{t+1}\) | \(t\) |
| Exceptional interior | \(b_t=2(t-1)\) | \(t+m-2\) | \((1+z)^t(1+mz)\) | \(t\) |

Indeed exactly two starts put an exceptional phase at any fixed offset. The four endpoint cases each give \(m\) choices, and an interior exceptional phase gives one pair. Each level of size \(s\) contributes \(1+sz\). For budget \(r\le q\) the interior abundance over strict pairs is therefore
\[
 \sum_{t=1}^r\big(a_t X^{t-1}+b_t X^{t+m-2}\big).
 \tag{8.3}
\]
For exact length take the single summand. Singleton diagonals contribute separately \(n+2(m-1)\) points. All other pairs are empty at this budget and their number follows by subtraction. For global distinct marked chains of at least two vertices, group by their first and last points and replace the polynomial in each row by itself times \(z^2/(1+z)^2\) to force both endpoints. This gives the global chain counts without repetitions. Per-diamond ratios, including those on just the interiors when defined, agree term by term in the table. The BD layer totals are the coefficients of (8.3), with the same point count for the diagonal. Consequently even arbitrary common linear layer coefficients give equal global actions. The whole rooted past cone through depth \(q\), considered up to isomorphism and then counted over all roots, also has the same distribution, by the window argument below.

**Proof of the game gap.** Put \(c_i=1/s_i\) and let \(T\) be the matrix acting by \((Tu)_i=c_i u_i+q u_{i+1}\). A phase mass \(u_i\) spread equally over its vertices incurs precisely this marked row score. Likewise equally spread dual masses give \(T^\top\). Both equations \(Tu=\mathbf1\), \(T^\top p=\mathbf1\) have strictly positive solutions. In the first, propagate \(u_{i+1}=(1-c_i u_i)/q\) around the circle. Each step takes \([0,1/q]\) into \([(1-1/q)/q,1/q]\), and the circuit is affine of absolute slope at most \(q^{-n}<1\). It has a unique fixed point there by the endpoint signs and strict slope bound. Reverse direction for the second. Pairing gives \(\sum u_i=p^\top Tu=\sum p_i\). Normalizing and lifting both laws now certifies the exact reciprocal value \(W_h=\sum u_i\).

Expanding the recurrence through a full circuit and summing gives
\[
 W_h=\frac{\sum_{t=0}^{n-1}(-1/q)^t P_t(h)}
                {q(1-q^{-n}/m^2)},\qquad
 P_t(h)=\sum_i\prod_{j=0}^{t-1}c_{i+j}
   =n-2t e+e^2\big((t-h)_++(t-n+h)_+\big),
 \quad e=1-1/m .
 \tag{8.4}
\]
The empty product is one and \(x_+=\max(x,0)\). The circuit multiplier is \((-1/q)^n\prod c_i=q^{-n}/m^2\). For the product sum expand the two possible factors \(1-e\). Each exceptional phase occurs in \(t\) windows. Windows containing both in either order have respectively \((t-h)_+\) and \((t-(n-h))_+\) possible starts. Since \(t<n\), these classes are disjoint. For the two choices of \(h\) the overlap counts differ only at \(t=q+2\), where the first exceeds the second by one. This proves (8.2). \(\square\)

### Theorem 8.2. The first distinguishing joint observation

Measure the cost of a rooted observation by the **sum** of past and future depths \(a+b\), with \(0\le a,b\le q\). At a given cost allow the histogram over all roots of the full rooted induced graph on the root, its past through \(a\) and its future through \(b\), with signed distance layers marked. Histograms at different splits are kept separately, forgetting the common root identity between observations. For the pair (8.1) the minimum distinguishing cost is exactly \(q+1\). At that cost a single Boolean suffices for **any** split, namely
\[
 \exists x:\quad |\{y:d(y,x)=a\}|=|\{z:d(x,z)=b\}|=m .
 \tag{8.5}
\]
Equivalently the least possible maximum of the two depths is \(\lceil(q+1)/2\rceil\).

**Proof.** For \(a+b\le q\), the underlying word of phase sizes in the window has length \(a+b+1\). It has either no exception or just one at some offset, with exactly two starts for each offset and all other starts ordinary. A start is counted with weight equal to the center phase size, because there are that many possible roots. The marked induced graph is determined by the word, replacing the center phase by the single root. No omitted arc can wrap around such a short window. Even ambient directed distances truncated at \(q\) between the marked points are determined, since reverse travel between levels costs at least \(n-q>q\). Thus every allowed histogram through total cost \(q\) agrees. At \(a+b=q+1\) both depths are positive. The two spheres are precisely the whole outer phases. They can both be exceptional exactly in \(U\), by its gap of \(q+1\). Balancing the depths gives the maximum-depth claim. This is minimality for the specified observations, with no assertion of an intrinsic order on arbitrary encodings. The extra information is the incidence of two short cones at a common marked point. \(\square\)

## 9. Verification and scope

The companion [exact verifier](verify_astra_datg76.py) is standalone. Run from the repository root.

```bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg76_directed_causal_sets_lorentzian_order_geometry_allq/verify_astra_datg76.py
```

The recorded run exited **0** with **0 warnings** and **0** `__pycache__` directories in the deliverable directory. Elapsed time inside the verifier was **16.717769831 s** by the integer nanosecond counter. Linux reported peak resident memory **25,168 KiB** by `VmHWM`. Timing and memory are observations of this run. All mathematical arithmetic uses integers and exact fractions.

| Area | Independent comparisons and finite ranges |
|---|---|
| Clocks and recovery | Reachability, transitivity witnesses and section maxima on paths, cycles and orders through cutoff 8. The strong deleted-shortcut example and the pair of DAG values use direct distances and score certificates. |
| Interval and chain laws | Cutoffs 2 through 7 and widths 1 through 5. Gap-series coefficients are compared with cardinalities, time and global chain formulas. Where \(b^q\le400\), all walks and all their distinct marked subtuples are enumerated. The calibration uses exact integral expansion and gamma-factor cancellation up to integer dimension 39. |
| Substitution | Cutoffs 2 through 5. Branching bases with shortcuts and an isolated vertex, cyclic bases, unequal children, and repeated substitution. Run convolutions are compared to actual walks, including exact time supports, diamond sets, block entries and actions. |
| Chains and slices | All 64 forward graphs on four ordered labels at cutoffs 2 through 4, mixed budgets and two base shapes. Cycle profiles through order 13, tight intervals through order 13, and independent towers through cutoff 9. Partition minima are enumerated through order 9 and deletion distance through order 6 on the tested graphs. |
| Curvature | Finite differences and cell clipping in dimensions 2 through 41. Actual operator entries for cutoffs 2 through 8, widths 1 through 6, dimensions \(2,3,4,5,8,11\), with the unit deletion where \(b\ge3\). |
| Weighted separation | Both variants at every cutoff from 2 through 7 and widths 3 through 5, totaling 36 prime graphs and 18 corresponding positive equality towers. Also both examples of §6.3 through cutoff 9. |
| Blindness | 27 pairs at cutoffs 2 through 10 with \(m\in\{2,3,5\}\). Checks include the diamond polynomials, joint cone histograms, positive equalizers in original coordinates, the reciprocal gap and direct actions in dimensions 2 through 13. Equality of the full layer vectors is independent of dimension. |

For primeness the verifier starts with each pair and adds every vertex distinguishing two current members in either direction. Such a vertex is forced into any containing module. On stopping the resulting set is itself a module, so reaching the whole graph for all pairs is equivalent to primeness. An already certified pair inside the growing set allows early termination. For the uniform-subset obstruction the program checks the summed and modular inequalities and additionally enumerates every subset of each tested phase up to size 14. Path probabilities in (7.2) and the interphase couplings are propagated by their exact marginals. This suffices because the cost uses the sum of path weights visiting each vertex, and the phase order prevents a second visit.

The proofs give the all-cutoff assertions. The sign classification in even dimensions is a finite test per dimension, with the explicit exclusions in Theorem 5.1. No uniform nonvanishing assertion for all remaining even dimensions is needed or inferred. The information threshold in Theorem 8.2 uses its stated cost and observation model. The weighted criteria are sufficient, and no unrestricted proof of Caccetta–Häggkvist is claimed.
