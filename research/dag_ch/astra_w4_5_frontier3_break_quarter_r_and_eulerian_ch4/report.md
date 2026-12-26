# Missing pairs, shadow coverage and the averaged triangle LP

Wave 4, Slot 5. All general results below are mathematical arguments. The [companion program](verify_astra_w4_5.py) checks the numerical certificates and finite examples. We use [W2](../astra_w2_3_frontier3_global_fpm_and_lpcob/report.md) and [W3](../astra_w3_3_frontier3_spectral_and_lpcob_closure/report.md) with their respective equation numbers.

| Problem | Result | Scope |
|---|---|---|
| Weighted Eulerian CH(4) | Sufficient if at least \(1/5\) of the off-diagonal pair mass is missing from \(E\cup E^2\) | Every finite order, real weights |
| Maximum score variance | Sharp universal lower envelope \(\delta^2/3\) at limiting missing mass \(\delta\) | Exact finite structural formula and asymptotically sharp examples |
| Completion tests | All three W3 tests can fail simultaneously, even with exponentially many completions and energy tending to equality | Explicit regular circulants |
| Shadow coverage, its dual and fractional perfect matching | \(\mu>5r/17\) | Every regular tournament, \(r\ge1\) |
| Same three conclusions | \(\mu\ge71r/250=.284r\) | Sufficiently large \(r\) |
| Fractional perfect matching alone | \(\mu\ge133r/500=.266r\) | Sufficiently large \(r\) |
| Matching below the quarter | W3's scalar lower bound fails already at \(.26r\). Local Hall can fail by a linear amount at \(\mu/r\to1/4\) from above | Separate scalar and realizable obstructions |
| Averaged LP, arbitrary scores | \(c_e\ge n/8\) on every arc | Explicit but very large cutoff \(n\ge10^{30\cdot10^{12}}\) |
| Averaged LP, arbitrary scores | \(c_e\ge471n/4000=.11775n\) apart from at most \(\epsilon n^2\) pairs | Sufficiently large \(n\), with quadratic objective margin |

The unrestricted weighted inequality, a global matching theorem below \(r/4\), and the all-order \(n/8\) LP criterion remain open here. In the regular notation \(n=2r+1\), \(c_e\) counts cyclic triangles containing \(e\), and \(\mu=\min_e c_e\). The random-tournament scale for a single arc is about \(n/4\), or \(r/2\). Indeed each third vertex closes it with probability \(1/4\). Even the **mean** over arcs in every regular tournament is \((r+1)/2\). To see the mean, each outgoing star has \(r^2-\binom r2\) arcs from the outgoing to the incoming neighborhood, by regularity. We use \(r/4\) as the requested minimum-count benchmark.

## 1. Eulerian weights and the freedom to complete

Restrict to the positive support of the probability vector \(p\). Let \(E\) be oriented with no directed cycle of length at most four and let \(d_i=p(O_E(i))=p(I_E(i))\). Put
\[
 z=\sum_i p_i d_i,\quad P_j=\sum_i p_i^j,\quad
 H=E\cup E^2,\quad B=E^2\setminus E,\quad
 \beta=\sum_{ij\in B}p_i p_j,\quad \delta=1-P_2-2(z+\beta).
\]
Here \(E^2\) means reachability in exactly two steps. Opposite requirements would form a closed walk of length at most four, so \(H\) is oriented. A forward shortcut can already be marked. For example the steps 1 and 2 modulo 9 give \(0\to1\to2\) and \(0\to2\) without any short cycle. Thus only \(B\) adds new arcs. We seek \(4z+P_2\le1\).

### 1.1. A direct two-step bound

**Theorem 1.** One has \(\beta\ge3z/5\), hence
\[
 4z\le \tfrac54(1-P_2-\delta).
 \tag{E1}
\]
In particular \(\delta\ge(1-P_2)/5\) suffices. The argument for the expansion uses orientation, balance and the absence of cyclic triangles in the marked neighborhoods. The exclusion of short cycles is needed when packing the resulting pairs in \(H\).

**Proof.** Suppose \(z>0\). Choose \(E\) or its reversal with equal probabilities, and then a directed edge \(ij\) of that orientation with probability \(p_i p_j/z\). Its initial vertex has law \(p_i d_i/z\), and conditional on \(i\) the endpoint \(j\) has the normalized weights on the current out-neighborhood \(A_i\). Use the current orientation also for \(B\). Set
\[
 b=p(O_B(i))/d_i,\quad R=d_j/d_i,\quad
 t=p(A_i\cap O_E(j))/d_i,\quad u=p(A_i\cap I_E(j))/d_i .
\]
All sampled degrees are positive. Conditional on the orientation and \(i\), \(u,t\) are the normalized internal in- and outdegrees of \(j\) in \(A_i\). Denote this conditional expectation by a bar. Then
\[
 U=\overline u=\overline t\le1/2,\qquad R\le b+t,\qquad
 \mathbb E b=\beta/z,\quad \mathbb E\log R=0,\quad
 \mathbb E(u-u/R)=0 .                                        \tag{E2}
\]
The inclusion for \(R\) holds because every outgoing neighbor of \(j\) outside \(A_i\) is a strict two-step neighbor of \(i\). Balance gives identical endpoint laws. For the last cancellation, \(d_i u\) is the mass of intermediates on marked two-step paths from \(i\) to \(j\). Reversing the orientation and the sampled edge keeps this numerator and changes the denominator to \(d_j\).

Sample three vertices independently in \(A_i\). At most one of their six orders forms a directed path, since there are no cyclic triples. If the first sampled vertex is nonadjacent to both others, including equality as nonadjacency, no order works. That event has probability \(\overline{(1-u-t)^2}\ge(1-2U)^2\). Consequently
\[
 6\overline{ut}\le 1-(1-2U)^2,\quad
 \overline{\log R}\le\log(b+U),\quad
 \overline{u/R}\ge\frac{U^2}{\overline{uR}}\ge
 \frac{U}{b+2(1-U)/3}.                                       \tag{E3}
\]
Use Jensen and weighted Cauchy, interpreting the last bound as zero if \(U=0\).

For \(b\ge0,\ 0\le U\le1/2,\ b+U>0\), the scalar inequality we need is
\[
 b-\tfrac35\ \ge\
 \tfrac25\log(b+U)+\tfrac32 U\left(1-\frac1{b+2(1-U)/3}\right).
 \tag{E4}
\]
Indeed put \(x=b+U-1,\ y=b+2(1-U)/3-1\). The difference between the two sides is
\[
 \tfrac25(x-\log(1+x))+\frac{1.5 y^2-.9xy}{1+y}.
\]
If \(x\ge5/12\), then \(y\ge x-1/6\ge.6x\), which suffices. Otherwise the fraction is at least
\(-1.5(\sqrt{1+.6x}-1)^2\) by minimizing over \(1+y>0\). For \(0\le x\le5/12\), use \(x-\log(1+x)\ge x^2/(2(1+x))\) and \(1+\sqrt{1+.6x}\ge2\). For \(x=-v\in(-1,0]\), use \(x-\log(1+x)\ge v^2/2+v^3/3\). On \(0\le v\le1/2\) the square-root denominator \(1+\sqrt{1-.6v}\) is at least \(1.8\), and on \(1/2\le v<1\) it is at least \(1.6\). The logarithm bounds follow by integration, and the rational comparisons are checked in the program. Averaging (E4) with (E2)–(E3) proves the theorem. \(\square\)

### 1.2. Maximizing the score variance

Write \(K^H\) for the signed matrix with zeros on missing pairs, \(a_i=\sum_j p_j K^H_{ij}\), \(M_{ij}\) for the indicator of an off-diagonal missing pair and \(m_i=\sum_jp_j M_{ij}\). For a tournament completion \(Q\), use signed matrix \(K\), scores \(s=Kp\), Gram entries \(g_{ij}=\sum_kp_kK_{ik}K_{jk}\) and \(V(Q)=\sum_i p_i s_i^2\). With \(\langle\ ,\ \rangle_p\) the weighted Euclidean product,
\[
 \sqrt{\max_Q V(Q)}=\max_{\|f\|_p=1}
 \left(\langle f,a\rangle_p+\tfrac12\sum_{ij}p_i p_j M_{ij}|f_i-f_j|\right).
 \tag{E5}
\]
W3 §5 gives the weighted conclusion if the left side is at least \(1/3\), equivalently if some completion has \(V\ge1/9\). Dualize the norm and maximize each missing sign independently. In particular a maximizing completion can be taken from a linear order on the missing pairs, with higher \(f\) first.

Ordering missing pairs by independent continuous random priorities gives
\[
 \max_Q V(Q)\ \ge\
 \|a\|_p^2+\tfrac13\sum_i p_i m_i^2+
        \tfrac23\sum_{ij}p_i p_j^2 M_{ij}\ \ge\ \delta^2/3 .    \tag{E6}
\]
Two comparisons at one vertex have expected sign product \(1/3\) for different neighbors and one for equal neighbors. This proves the formula and the mass-only threshold \(\delta\ge1/\sqrt3\). That threshold alone is redundant for (E1), but it answers the extremal score question.

**Sharpness as a function of mass alone.** At every limiting \(\delta_0\in[0,1]\) there are balanced 4-free examples with \(\delta\to\delta_0\) and maximum variance tending to \(\delta_0^2/3\). The construction allows very small vertex weights and need not have large marked mass.

On \(N\) base vertices, \(N\) odd, take a symmetric circulant missing graph by independently including both steps \(\pm j\), \(1\le j\le(N-1)/2\), with probability \(\delta_0\). There are choices whose adjacency matrix differs from \(\delta_0 J\) by \(o(N)\) in ordinary operator norm, with \(J\) all ones. Indeed each Fourier eigenvalue is a sum of independent bounded multiples \(2\cos(2\pi kj/N)\) of the indicators. The expectation differs from the corresponding eigenvalue of \(\delta_0 J\) by at most one. The bounded-sum exponential inequality and a union bound at deviation \(N^{2/3}\) suffice. Orient each complementary step pair by choosing one of its steps throughout. This partial tournament has zero base scores.

Realize each prescribed base arc by a two-edge path through its own new vertex, with no other marked arcs. Use common base weight and common auxiliary weight with auxiliary mass \(o(1)\), positive whenever auxiliaries exist. Both types balance, since the base orientation is regular on its support. Any directed cycle projects to a base cycle of at least three arcs and has at least six links. Among base vertices the forced pairs are exactly the prescribed ones. Auxiliary mass changes the maximum variance by \(o(1)\), uniformly over completions, by boundedness and rescaling of base scores.

For the uniform base measure, the missing term of (E5) differs from \(\delta_0\mathbb E|f_i-f_j|/2\) by \(o(1)\) uniformly on the unit sphere. Clip \(f\) to \([-L,L]\) at a mean absolute cost at most \(1/L\). Write the absolute difference of clipped values as the integral of separation indicators over the level cuts. Each cut has normalized discrepancy \(o(1)\) by the operator norm, so first take \(N\to\infty\) and then \(L\to\infty\). The unrestricted half mean difference is at most \(1/\sqrt3\), by integrating the increasing quantile against \(2t-1\) and using Cauchy. This proves the upper bound, and (E6) supplies the lower bound. In particular no smaller fixed threshold on raw missing mass can guarantee condition 1 throughout this class.

### 1.3. A weighted census with the discarded terms retained

Here is a finite identity for every completion. Put \(D=\sum p_i d_i^2,\ B_0=\sum p_i^2d_i\). Count triples of distinct vertices with product weights, once per unordered triple. Let \(J_0\) count gaps in the marked out-neighborhoods, with the center weight included. Let \(L_0\) count transitive triples of \(Q\) whose only mark is the long arc, and \(U_0\) cyclic triples without marks. Then
\[
 \boxed{\quad D+B_0+2(J_0+L_0+U_0)+V(Q)/4=(1-P_3)/12.\quad}  \tag{E7}
\]
For an arc \(i\to j\) write \(c^p_{ij}\) for the weight of its cyclic returns and \(\tau^p_{ij}\) for that of its forward intermediates in \(Q\). Comparing weighted outgoing neighborhoods gives
\(c^p_{ij}-\tau^p_{ij}=(p_i+p_j+s_j-s_i)/2\).
Summing over marks with edge weights cancels the score differences by balance and contributes \(B_0\) from the endpoints. Fully marked triples have weight \((D-B_0)/2-J_0\), counted at their sources. Counting at sinks gives the same gap total. A transitive triple with marked long arc and one other mark is exactly a gap at a marked source or sink. Thus the sum of weighted forward counts on marks is \((D-B_0)/2+J_0+L_0\). Every cyclic triple contains at most one mark, by the forced chords. Its total weight over all triples is \((1-P_3-3V)/24\), by expanding the cyclic sign indicator on independent samples and removing the all-equal term. These counts give (E7).

In particular set \(D_*=\operatorname{Var}_p(d_i+p_i/2)\). A sufficient condition for the target is
\[
 D_*+2(J_0+L_0+U_0)+V/4
 \ \ge\ (1-P_3)/12+P_3/4-(1+P_2)^2/16 .                    \tag{E8}
\]
Indeed \(D+B_0=(z+P_2/2)^2+D_*-P_3/4\). For a completion-free test one may drop \(L_0,U_0\) and insert the first lower bound in (E6) for \(V\), using a maximizing completion. Equation (E7) explains why maximizing variance alone has a limit. The increase in \(V/4\) is exactly offset by the decrease in \(2(L_0+U_0)\).

### 1.4. Direct weighted Gram bounds

Write \(\mathbb E\) for independent sampling with law \(p\). On unordered pairs let \(X\) indicate marks, \(Y=2X-1\) and \(C=4c^p\), setting all three diagonals to zero. Put \(L=P_2+4z-1\). Then
\[
 \boxed{\quad\mathbb E Y_{ij}g_{ij}=L+(1-P_3)/3+V+16U_0.\quad} \tag{E9}
\]
Indeed, \(C_{ij}=1-g_{ij}-K_{ij}(s_i-s_j)\) off the diagonal, by expanding the return indicator. Thus \(\mathbb E C=1-P_3-3V\), and \(\mathbb E YK_{ij}(s_i-s_j)=-2V\) by balance. Also \(\mathbb E YC=-\mathbb E C/3-16U_0\) by counting cyclic triples with zero or one mark separately. Since \(\mathbb E Y=L\), these identities give (E9). In particular the coefficient \(1/2\) of \(P_3\) in W3 condition 2 can be lowered to \(1/3\), even before crediting unmarked triangles.

One can retain a further loss using just the completion and the support \(H\). For any vertex potentials \(\alpha_i\) put
\(Z_{ij}=g_{ij}-K_{ij}(\alpha_i-\alpha_j)/2\) off the diagonal and zero on it. For each cyclic triple \(T\) let \(p_T\) be the product of its vertex weights. For the arcs of \(T\) put
\(a_e=(Z_e)_+/c_e^p,\ b_e=(-Z_e)_+/c_e^p\). Define
\[
 d_T=\min\left(\{4+\sum_{e\in T}a_e\}\ \cup\
       \{b_f+\sum_{e\in T\setminus\{f\}}a_e:f\in T\cap H\}\right)
\]
where \(T\) denotes its three arcs in the sums. Then
\[
 L\le\mathbb E|Z|-\sum_i p_i\alpha_i s_i
           -(1-P_3)/3-V-4\sum_T p_T d_T .                   \tag{E10}
\]
In fact \(\mathbb E Yg=\mathbb E YZ-\sum p_i\alpha_i s_i\). The loss \(\mathbb E(|Z|-YZ)\) charges each unmarked arc \(ij\) by \(4p_i p_j(Z_{ij})_+\), and each marked one by the same expression with \(-Z_{ij}\). Discard arcs without returns, then distribute the charges over returns in proportion to their weights. After adding \(16U_0\), each triple pays at least \(4p_T d_T\) since any single mark must lie in \(H\). The denominators are positive on these triples. This proves (E10) without any restriction on the size of the atoms. In particular at zero potentials a sufficient test without the triangle correction is
\(\sum_{i\ne j}p_i p_j|g_{ij}|+P_3/3\le1/3+V\).


### 1.5. Failure of the three tests together

Take \(n=4k+1\), uniform weights, and mark steps \(1,\ldots,k\) cyclically. Balance is immediate and four steps cannot wrap. The energy \(P_2+4z\) equals one. Here \(H\) is the entire rotation with steps \(1,\ldots,r=2k\). Its scores vanish, and \(g_{i,i+j}=1-4j/n\) for \(1\le j\le r\) by counting row disagreements. Thus the left side of W3 condition 2 is
\[
 (2r^2+1/2)/n^2>1/3
\]
even at \(k=1\). In any order the first \(r\) vertices receive at least \(r,r-1,\ldots,1\) backward arcs respectively, and the natural order attains this bound. Thus the backward weight alone exceeds \(331/10125\), so condition 3 also fails even before adding \(P_2/8\). The target holds with equality here. In particular the three W3 criteria do not exhaust even the equality case.

There is an obstruction even with genuine completion freedom. For \(n=4k+1\ge129\) delete step 1 from the marking. Then \(H\) has exactly steps \(2,\ldots,2k\), leaving \(n\) independent binary choices. The energy is \(1-4/n\). Relative to the rotation, each row changes in at most two coordinates. Every completion has
\[
 V\le16/n^2,\qquad \sum_{i\ne j}p_i p_j|g_{ij}|\ge2r^2/n^2-8/n,
 \qquad \#H_{\rm back}\ge r(r+1)/2-n
\]
in every order for the last inequality. These bounds violate all three tests strictly. For lengths \(2\le j\le\lfloor n/16\rfloor\) the return count is at most \(j+4\), since the rotation has \(j\) returns and only the two endpoint rows matter. This is below \(.11775n\) throughout the stated range. In an equal circular blowup each cross count scales exactly by the block size. Thus even the blowups have a positive density of exceptional pairs, uniformly in the choices. This rules out a deduction of the minimum or a vanishing exceptional density from density and score balance alone. It leaves open what the additional **strict violation** hypothesis would force.

## 2. Regular tournaments

Let \(O(v),I(v)\) denote the outgoing and incoming neighborhoods in a regular tournament \(T\). The graph \(G_T\) has the arcs of \(T\) as vertices, adjacent when they occur in a common cyclic triangle. At a pivot \(v\) put a nonnegative matrix \(P^{(v)}\) on \(I(v)\times O(v)\), supported on \(y\to i\) at entry \(iy\), with row and column sums at most one. Shadow coverage means that every \(i\to v\) receives at least one from its direct row plus all entries \(P^{(y)}_{vi}\) at \(y\) completing \(i\to v\to y\to i\). Multiplying the dual constraints \(\alpha_{iv}+\beta_{vy}\ge\pi_{iv}+\pi_{yi}\) by the entries and summing gives \(\sum(\alpha+\beta)\ge\sum\pi\) for nonnegative data. This is \((*_{\rm DUAL})\).

For an independent set of arcs each entry transfers its mass from at most one selected arc among \(iv,yi\) to its neighbor \(vy\). The column bounds give \(|N(A)|\ge |A|\) for every independent \(A\). For an arbitrary set \(S\), the independent set \(S\setminus N(S)\) has neighbors in \(N(S)\setminus S\), so Hall holds in the bipartite double cover. Averaging a perfect matching bijection with its transpose gives the fractional perfect matching.

### 2.1. Two obstructions near the matching threshold

A fractional perfect matching in \(G_T\) assigns nonnegative weights to pairs of arcs sharing a cyclic triangle, with incident sum one at every arc. The following two negative results distinguish the scalar charge argument and the local matching construction from this global goal.

**The scalar argument.** In the [W3 §2](../astra_w3_3_frontier3_spectral_and_lpcob_closure/report.md) relaxation, even perfect optimization of the final tangents cannot prove the desired pivot surplus at \(\kappa=13/50=.26\), or at any \(0<\kappa\le.26\), with the same reference vector of outside density \(1/5\) and the same inequalities. This is an obstruction to deriving W3 (2.5) from its stated scalar lower bound. It asserts no realization of the relaxed data.

For clarity the relevant constraints are as follows. With sizes normalized by \(r\), \(d,q\) are the marked outdegree and free indegree at a pivot. A free arc is one outside the neighborhood of the marked independent set. Set \(h=d+q-1\). The rectangle sizes \(s,b\) bound \(d,q\) respectively. Of the \(d\) marked heads, mass \(u\) consists of sinks and mass \(t=d-u\) remains. The second sample covers \(j=d-y\) marked heads and \(z\) other vertices for size \(w=j+z\). Put
\[
 A=.09,\ B=.64,\ M=.68-\kappa,\quad
 L=(B-M)/(B-A),\quad K=(B-A)/M,\quad \epsilon=M-As-Bb.
\]
The relaxation requires \(Ab+Bs,As+Bb\le M\), \(d\le s,\ q\le b,\ h\ge0,\ 0\le y\le d,\ 0\le z\le1-d\), and
\[
 \mathcal P=w+\frac{(2q-b)^2}{b}+\frac{(2d-s-j)^2}{s-j}
               +\frac{(z+b-2q+2d-s)^2}{2-z-b-s}\le2-4\kappa.
\]
W3 (2.6) bounds the reverse charge minus \(h\) from below by
\[
 \frac{u^2}{2-u}-h+
 K\left[t(L-d/2+y/2-4z/5)-\sqrt{(1-L)\epsilon t(y+z+u)}\right].
\]
Take
\[
 (d,q,s,b,y,z,u)=(.55,.48,.58,.54,.07,.09,0).
\]
At \(\kappa=.26\) the constraints hold with \(\mathcal P=56783/59250<.96\). The radicand is \(3663/3125000>.034^2\). Replacing the square root by .034 leaves the bracket positive and the full expression below \(-.01\). For smaller \(\kappa\) the constraints relax, \(L,K\) decrease and the radicand increases, so the same upper bound applies. Using nonnegativity of the charge alone also yields no positive surplus. A proof proceeding from these scalar estimates would need more information or different estimates.

**Realizable local obstruction.** For every sufficiently large \(r\) there exists a regular tournament with \(\mu\ge r/4\), with \(\mu/r\to1/4\) along the family, and with a pivot at which ordinary local Hall fails. Indeed its Hall deficiency can be linear in \(r\). This does not refute global shadow coverage or fractional perfect matching.

Take a pivot \(v\) and four classes \(X,Z,W,Y\) of sizes \(x,x,r-x,r-x\), respectively, with
\[
 x=\lfloor(2-\sqrt2-r^{-1/8})r\rfloor,\quad a=x/r,\quad b=1-a,\quad
 L=W\cup Y,\qquad s=a/(2b).
\]
Prescribe \(X,W\to v\to Z,Y\) and \(X\to Z\). In the local bipartite graph at \(v\) the rows \(X\) have neighbors only in \(Y\), so the deficiency is at least \(2x-r\). Independently orient every remaining pair, using mean signs \(-s\) on \(X\times L\), \(s\) on \(Z\times L\), and zero otherwise. A mean sign \(m\) means probability \((1+m)/2\) of the forward direction.

The expected signed degrees are bounded in absolute value by one. Ignoring the pivot column, the squared norms of the mean rows divided by \(r\) on \(X,Z\) are
\[
 f(a)=a+2bs^2=a+\frac{a^2}{2(1-a)}\le1-r^{-1/8}
\]
since \(f(2-\sqrt2)=1\) and \(f'\ge1\). On \(L\) they are \(2as^2\le2-\sqrt2\). For distinct nonpivot rows the expected inner product is the inner product of their means by independence at each third vertex. Thus it is at most \(rf(a)+1\) by Cauchy for large \(r\), and reaches \(rf(a)+1\) on two vertices of \(X\). Dividing by \(r\), the expected inner products against the pivot are \(a,a,-2as\) on \(X,Z,L\) respectively.

Choose an outcome where all degrees and all distinct row inner products are within \(r^{2/3}\) of expectation, and every ordered pair of distinct nonpivot vertices \(i,j\) has at least \(r/200\) intermediates \(\ell\in L\) with \(i\to\ell\to j\). Such outcomes exist for large \(r\). For a fixed pair the terms at different third vertices are independent and bounded. Each eligible intermediate in \(L\) works with probability at least \(1/64\), since \(s<3/4\), and \(|L|>4r/5\) for large \(r\). The exponential bounds for sums of independent bounded variables followed by a union bound over \(O(r^2)\) tests give the claim.

Regularize while preserving all prescribed pairs. For a vertex \(i\) above outdegree \(r\) and a vertex \(j\) below it, reverse both arcs of a path \(i\to\ell\to j\) as above. The pivot stays regular. Never use a vertex as intermediate more than \(\lceil r^{3/4}\rceil\) times. There are \(O(r^{5/3})\) steps in total because each reduces the sum of positive deviations by one. At any stage \(O(r^{11/12})=o(r)\) vertices have reached the cap. A vertex occurs as an endpoint only \(O(r^{2/3})\) times, since endpoint corrections are monotone and intermediate use preserves degree. Thus \(O(r^{3/4})\) incident arcs per vertex have changed, destroying at most \(O(r^{3/4})\) of the original paths at a given pair. A permitted intermediate always remains.

In the final tournament the largest distinct row inner product is \(rf(a)+O(r^{3/4})\), since a change in either row affects the product by at most two. This maximum is below \(r\) for large \(r\) and divided by \(r\) tends to one. Regularity gives the exact identity \(\sum_k K_{ik}K_{jk}=2r+1-4c_{ij}\), proving the claim.

**Finite check.** The verifier also constructs a separate example on \(283\) vertices with \(r=141,\ \mu=36>r/4\), \(x=71\) and local deficiency at least one. Its first two blocks use quadratic-residue steps modulo \(71\). The remaining block of size \(141\), including the pivot, uses one step from each pair of opposite nonzero residues. Each vertex in the first block beats the pivot and 34 other vertices of the remaining block, and the corresponding vertex of the second block has the complementary pattern there. The script specifies the choices by integer recurrence and checks all degrees, pair orientations, return counts and the forbidden local rectangle directly.

### 2.2. Fractional perfect matching at \(133r/500\)

**Theorem.** For all sufficiently large \(r\), every regular tournament with \(\mu\ge.266r\) admits a fractional perfect matching of \(G_T\).

Use the notation of the preceding scalar obstruction with \(\kappa=.266\). We refine [W3 §2](../astra_w3_3_frontier3_spectral_and_lpcob_closure/report.md) by keeping the error on the complement of the nonsink heads. This pays for part of the error on the heads themselves.

Suppose a sequence of violations exists. As in W3, take an independent set of marked arcs larger than its open neighborhood, and call the arcs outside that neighborhood free. Write \(d,a\) for marked outdegree and indegree, \(p,q\) for free outdegree and indegree, all divided by \(r\). The sums of \(h=d+q-1\) and \(h'=a+p-1\) over vertices are equal and positive. Charge a marked arc \(vi\) the amount \((-h'_i)_+/a_i\), and write \(Q_v\) for the sum sent by \(v\), divided by \(r\). Thus \(\sum_v Q_v\le\sum_i(-h'_i)_+\).

We apply the sampling and rectangle estimates of W3 §§2.1–2.3, which use the variable count bound \(\mu/r\ge\kappa\) and require here only \(\kappa>.01\) to sample at pivots with both sides nonempty and \(h\ge-.01\). More explicitly, consider sequences of typical such pivots with \(\liminf h\ge0\), passing to subsequences for scalar limits. The free predecessors and marked successors \(Y\) of the pivot are contained up to negligible deletions in \(D,E\) of normalized sizes \(b_0,s_0\) respectively, with \(D\to E\) up to \(o(r^2)\) pairs. The second sample gives \(W\subseteq O(v)\) containing the ends of all but \(o(r^2)\) free arcs from \(Y\), with \(j=|W\cap Y|/r,\ w=|W|/r\) in the limit. W3 (2.1)–(2.4) give the preceding scalar constraints with \(s\le s_0,\ b\le b_0\), and
\[
 s_0\le 1-L,\qquad s_0\le (M-Ab)/B .
\]
These follow from \(A b_0+B s_0\le M\) and \(b_0+s_0\ge1\).

The sinks in \(Y\) have \(p_i\le r^{-1/3}\). Write \(J\subseteq E\) for the other heads in \(E\), and \(U=E\setminus J\), of limiting masses \(t=d-u\) and \(m=s_0-t\). W3's charge argument before (2.6) gives
\[
 \liminf (Q_v-h_v)\ge
 \frac{u^2}{2-u}+1-d-q+
 K\left[tL-\limsup\frac1r\sum_{i\in J}p_i\right].
\]
Indeed the sinks have negligible internal marked arcs, which yields the first term by Cauchy on their marked indegrees. For nonsinks \(A p_i+B a_i\le M+o(1)\) by the one-sided variance bound, hence \((-h'_i)_+/a_i\ge K(L-p_i)-o(1)\).

For \(J,U\) write \(e_J,e_U\) for the mean incoming indicator minus the reference \(g_E\), equal to one on \(D\), \(1/2\) on \(E\), and \(1/5\) elsewhere. Use inner products divided by \(r\). Splitting the variance as in W3 (2.2), retaining **both** terms, gives
\[
 t\|e_J\|^2+m\|e_U\|^2\le s_0(M-As_0-Bb_0)+o(1)
     \le(1-L)\epsilon+o(1).
\]
The within-group variance lower bound loses at most two rows. Vanishing groups may be assigned zero weighted error. Counting internal arcs in \(J\) and cross arcs between \(J,U\) gives
\[
 t\langle e_J,\mathbf1_J\rangle=o(1),\qquad
 t\langle e_J,\mathbf1_U\rangle+m\langle e_U,\mathbf1_J\rangle=o(1).
\]
Thus \(t\langle e_J,\mathbf1_W\rangle\) can be tested against \(\mathbf1_W-\mathbf1_J-\mathbf1_U/2\) on the first group and \(-\mathbf1_J/2\) on the second, with respective weights \(t,m\). The squared test norm is
\[
 t\big(w+t+m/2-|W\cap J|/r-|W\cap E|/r\big)+o(1)
 \le t(y+z+m/2)+o(1)
\]
because the intersections have limiting size at least \(t-y,j\), respectively. The reference win sum on \(W\) is at most \(d/2-y/2+4z/5\) in normalized units. By Cauchy the scalar lower bound of W3 (2.6) therefore holds with the square root **replaced** by
\[
 \sqrt{(1-L)\epsilon\,t\left(y+z+\frac{M-Ab}{2B}-\frac t2\right)} .
\]

The relaxed obstruction in §2.1 still applies at \(\kappa=.26\) since \((M-Ab)/B=.5803125>t\) and \(u=0\), making this new radicand larger there. Even taking the better of the two estimates does not certify positive surplus at that point.

Here is the rational certificate for a surplus \(>10^{-4}\). In the table divide endpoints by 100 and all other entries by \(10^6\).

~~~text
lo hi      V      F      C      H      P      N
 0 20 891333 461967  38149 814761 293020 345836
20 30 834186 453424 105241 799621 342961 266051
30 35 803073 422881 138366 793108 376105 217890
35 38 792455 399695 148676 786465 388332 189046
38 40 788162 391580 154103 782227 394285 171058
40 42 780381 381936 164791 785503 406114 167297
42 45 769454 368062 178940 787185 423360 148221
45 50 760098 352973 201330 788875 447413 109836
50 60 767239 337833 242819 794680 476718  15686
~~~

Take the interval containing \(t\le1-L<.60\), of midpoint \(m_0\). Upper bound the new square root by
\[
 H\epsilon+\frac{1-L}{4H}
  \left[t\left(y+z+\frac{M-Ab}{2B}-m_0\right)+\frac{m_0^2}{2}\right]
\]
by Young's inequality and \((t-m_0)^2\ge0\). Lower bound the sink term by \((4/(2-N)^2-1)u-2N^2/(2-N)^2\). Add \(P(\mathcal P_{\rm lin}-R)\le0\), where \(R=2-4\kappa\) and each quotient \(a_*^2/b_*\) in \(\mathcal P\) is replaced by \(2\theta a_*-\theta^2 b_*\), using \(V,F,C\) in order. These are W3's affine tests with the new error term. After substituting \(u=d-t,\ j=d-y,\ w=j+z\), check the endpoints of the \(t\) interval, then \(y\in[0,d],z\in[0,1-d],q\in[1-d,b],d\in[1-b,s]\), then the vertices \((s,b)=(L,1-L),(1-L,L),(M/(A+B),M/(A+B))\). At each step the expression is affine in the tested variable, finally jointly affine in \(s,b\). Relaxing \(u\ge0\) for the endpoint check is harmless. All \(864\) tests exceed \(10^{-4}\).

For completeness the summation works with this smaller positive margin. By subsequences, some fixed \(0<\xi<1/40000\) gives \(Q_v\ge h_v+1/20000\) eventually at every typical two-sided pivot with \(h\ge-\xi\). Otherwise one obtains a contradicting sequence with \(\liminf h\ge0\). Let \(P_\pm\) be the sums of the positive and negative parts of \(h\), with primes for \(h'\). Counting \(k\) such pivots gives \(P'_-\ge P_++k/40000-o(r)\) since positive \(h\) requires both sides. Reverse the tournament to get \(P_-\ge P'_++k'/40000-o(r)\). Both total surpluses are positive, forcing \(k,k'=o(r)\) and then \(P_+,P_-=o(r)\). Some vertex has positive \(h'\), hence more marked predecessors than outgoing neighbors of the marked set in \(G_T\). One marked predecessor forces at least \(\mu\) such outgoing neighbors via its returns. Thus at least \(\mu\) distinct tails have \(d>0\). All but \(o(r)\) of these tails have \(h\ge-\xi\) and must have \(q=0\), hence \(d\ge1-\xi\). They receive no marked arcs, so among any \(l\) such tails all \(\binom l2\) internal arcs are unmarked. This forces \(l\le1+2\xi r\), a contradiction.

### 2.3. Shadow coverage at every order

**Theorem 2.** If \(r\ge1\) and \(\mu>5r/17\), shadow coverage holds. Thus so do its dual and fractional perfect matching.

We use W3 §3 as a prior theorem, including its cut estimates. Its bounds at \(r\ge500\) suffice since \(.294<5/17\). For \(r<500\) put \(M=\lfloor5r/17\rfloor+1\). Omit orders already covered by W3, i.e. \(M\ge\lfloor8r/27\rfloor+1\) or \(r\ge160,\ M\ge.296r\) or \(r\ge300,\ M\ge.295r\). This leaves 146 values of \(r\). We handle 145 by a strengthened cut calculation and \(r=27\) by an intersection argument.

**Coupling the two sides of a cut.** For \(i\to v\to y\to i\) start with the baseline \(a(2g-c_{yi})_+/r^2\) at \(P^{(v)}_{iy}\). Choose \((a,g/r)=(2.90,.38)\) for \(r=44,61\), and \((2.55,.40)\) otherwise. These give row and column loads at most \(a(2g/r)^2/2\le1\), since among \(d\) active closing arcs with a common endpoint the counts sum to at least \(d+\binom d2\) by transitive paths and regularity. Use each positive remaining coverage deficit as a direct row demand. It fits the available row capacity. Fractional Hall for these demands and the residual columns is sufficient, by the flow min-cut theorem. A full column neighborhood suffices by total capacity.

At a nontrivial cut take positive-demand rows \(X\), neighboring columns \(Y\), complementary columns \(Z\) and complementary rows \(W\). Write \(x,z,b,w\) for the sizes of \(X,Z,Y,W\), and \(h=x+z-r\). Thus \(X\to Z,\ b=r-z,\ w=r-x\), and \(b,w\ge M\). Baseline contributions within \(X\times Y\) cancel. The required inequality is \(aF\ge hr^2\), where
\[
 F=\sum_{i\in X}c_{iv}(2g-c_{iv})_+-
     \sum_{y\in Y,u\in W:\ y\to u}(2g-c_{yu})_+ .
\]
In each side's notation put \(C=\sum_{i\in X}c_{iv}\), with side 2 reversing all arcs and swapping \(X,Z\) and \(Y,W\). Let \(S_b(L)\) be the sum of squares of \(b\) integers of total \(L\) differing by at most one. Define \(L_j\) by [W3 (3.5)](../astra_w3_3_frontier3_spectral_and_lpcob_closure/report.md) **omitting** its last distance-to-integers term. Explicitly set
\[
 (\alpha,B,j)=
 \begin{cases}
 (6g-3b+M-x,\ Mx(b-M+x),1)&\text{side 1},\\
 (2g-2b+4M-x,\ Mx(x-2M),2)&\text{side 2}.
 \end{cases}
\]
Then set
\[
 L_j=\alpha C+B+x^2(x/4-g)-wg^2+S_b(xb-C)
   +x(b-M-g)+x^2/2-C+x/4+j(C-Mx)^2/x,\qquad
 D_j=wg-C+x(x+1)/2 .
\]
We claim
\[
 2F\ge L_1+L_2+\frac{(D_1-D_2)^2}{b+w}.                    \tag{F1}
\]
Indeed the unrounded square in W3 (3.3) contributes on each side \(\sum_{u\in W}(d_u+p_u-g)^2\) to the bound for \(2F\). Here \(d_u\) counts active links \(y\to u\) and \(p_u\) counts wins of \(X\) over \(u\). The latter sum to \(C-x(x+1)/2\). Crucially the total of the \(d_u\) is the **same** active-pair count \(D\) on both sides. By Cauchy the two squares contribute at least \((D-D_1)^2/w+(D-D_2)^2/b\), proving (F1) by minimization. All other terms are those of W3 (3.3)–(3.5), where \(g\) enters only by the baseline and completion of the square.

For reproducibility here are the bounds used in the finite check. With \(P=x(x-2h-1)/2,\ U=x\lfloor x^2/4\rfloor+xP-Mx(x-1)\) and \(V=(b+w)U-P^2\), require \(P,V\ge0\) and
\[
 \begin{gathered}
 \max(Mx,x(x+1)/2)\le C\le xb,\quad
 [(b+w)(xb-C)-bP]^2\le bwV,\\
 S_b(xb-C)+S_w(C-x(x+1)/2)\le U .
 \end{gathered}                                               \tag{F2}
\]
These are W3 (3.6), from summing row distances within \(X\). Test first if any rectangle with \(h=1\) survives the first line on both sides. If none does, ordinary Hall holds by shrinking any deficient rectangle. Otherwise check \(1\le x,z\le r-M\). W3 (3.2) first bounds \(F\) below by
\[
 \max(0,Mbx+(2g-M-b)C)-2g^2bw/(b+w)
\]
using side 1. Use its worse endpoint on the integer interval, then minimize each \(L_j\) with \(S_b\) relaxed to \((xb-C)^2/b\) and the final square dropped, at the nearest allowed integers to the stationary point. If necessary enumerate the remaining \(C\)'s on both sides, apply all of (F2) and use (F1). The checker scales \(L_j\) by \(10^4\), rounds lower bounds down and uses \(100a,100g\) as integers. All cuts pass.


**The order \(55\) argument.** Here \(r=27,\ M=8\). Call a pivot near if some nonempty \(X\subset I(v), Z\subset O(v)\) satisfy \(X\to Z,\ x+z\ge27\). Call it deficient if strict inequality occurs. Choose a maximum-sum rectangle at each near pivot.

We first record the finite size bounds. If \(k\) rows have \(\ell\) common wins, write \(p=k(27-\ell)-\binom k2,\ s=55-k-\ell\). Then
\[
 8k(k-1)\le k(k^2-1-\mathbf1_{2\mid k})/4+kp-S_s(p).         \tag{F3}
\]
Indeed two rows differ in \(2c_{ij}\) positions by regularity. A column of weight \(a\) contributes \(a(k-a)\) to the sum of unordered distances. The internal columns have total \(\binom k2\), giving the first term by integer equalization. The common wins give zero, and the remaining columns have total \(p\). Reversal gives the common-loss version. We use this only with \(s>0\). The checker finds the following upper bounds \(B(k)\) on common wins for \(1\le k\le19\), in order,
\[
 27,19,19,18,18,17,17,16,16,16,16,15,15,15,15,15,15,14,14 .
\]
As \(x,z\le19,\ z+1\le B(x),\ x+1\le B(z)\), the only near types are \((13,14),(14,13),(14,14)\). Only the last is deficient.

For two distinct pivots \(v,w\), let \(k=|X_v\cap X_w|\), \(l=|Z_v\cap Z_w|\). If either is at least two, use
\[
 |(Z_v\cup\{v\})\cup(Z_w\cup\{w\})|\le B(k),\qquad
 |(X_v\cup\{v\})\cup(X_w\cup\{w\})|\le B(l)                 \tag{F4}
\]
whenever the corresponding intersection is nonempty. The two unions have sizes at least \(z_v+z_w+1-l\) and \(x_v+x_w+1-k\), since at most one pivot can belong to the other pivot's same-side set. The checker enumerates the two intersection sizes in (F4). For two identical types \((13,14)\) the augmented \(Z\)-union has size at most 15, forcing the two augmented \(Z\) sets to coincide, impossible since the pivots would beat each other. The reverse applies to \((14,13)\). If either pivot is deficient, both unions have size at most 15. The other pivot would have to be in both augmented sets of the deficient pivot, whose only common element is that pivot. Thus these pairs are impossible as well.

For any pair with \(k,l\le1\), the two opposite intersections \(X_v\cap Z_w,\ X_w\cap Z_v\) cannot both be nonempty. A nonempty one of size \(t\) has rows with at least \(z_v+1\) fixed wins and \(x_w+1\) fixed losses, interchanging the names if necessary. Those columns are disjoint. Bounding all other column contributions by \(t^2/4\) gives \(8(t-1)\le(55-z_v-x_w-2)t/4\). Thus \(t\le6\), or \(t\le5\) if one pivot is deficient. The sets \(X_v\cup Z_v\cup\{v\}\) and its counterpart meet in at most 10 vertices, or 9 with a deficient pivot, including the two possible pivot contributions.

Fix a deficient pivot if there is one. Every other near pivot has small same-side intersections with it. Any two such others must have a same-side intersection of at least two with one another, or the three sets would have union size at least \(29+28+28-9-9-10=57>55\). By (F4) these others have distinct types among the three possibilities, and a deficient one can have no companion among them. Thus there are at most three near pivots.

At each near pivot choose a maximum local matching. Its deficit is at most one by the rectangle sizes and Hall's theorem. For each uncovered row \(iv\), split one unit equally among all non-near \(y\in C_{iv}=O(v)\cap I(i)\), at the entries \(P^{(y)}_{vi}\). There are at least five choices. At any such donor at most \(3/5\) total capacity has been used. Fill the remaining row capacities there by fractional Hall. A nonempty row set with nonfull neighborhood has at least one extra neighbor by non-nearness, enough for all capacity losses. For a full neighborhood total remaining capacities agree. This covers all arcs. If no pivot is deficient, local perfect matchings already suffice. This completes Theorem 2. \(\square\)

### 2.4. Asymptotic shadow coverage at \(71r/250\)

**Theorem.** For all sufficiently large \(r\), regular tournaments with \(\mu\ge.284r\) admit shadow coverage, hence \((*_{\rm DUAL})\) and a fractional perfect matching of \(G_T\).

We strengthen [W2 §4.1](../astra_w2_3_frontier3_global_fpm_and_lpcob/report.md) by separating the squared error outside a reference rectangle from the squared error inside it. Only outside error pays for enlarging the reference sets. Inside each set the errors have mean tending to zero, which makes a large family of high-error vertices more expensive.

**Setup.** Suppose there is a sequence of failures with \(r\to\infty\). Use sizes divided by \(r\) and pair counts divided by \(r^2\). For a pivot \(v\) call nonempty \(X\subset I(v), Z\subset O(v)\) with \(X\to Z\) a rectangle, and write \(H=x+z-1\) for its excess, using lower-case letters for normalized sizes. Call a pivot deficient if some \(H>0\), and \(\alpha\)-near if some \(H\ge-\alpha\). Put
\[
 \kappa=.284,\quad \lambda=.022,\quad \nu=.0001,\qquad
 R=2-4\kappa=.864,\quad S=2-16\kappa/5=1.0912,\quad L=2\kappa-1/8=.443.
\]
Select one rectangle at each \(\lambda\)-near pivot, maximizing \(H/x\) if deficient and \(H\) otherwise. Both sizes are at least \(\kappa-\lambda\), by the local degree bounds.

We use [W2 §2, (1)–(4)](../astra_w2_3_frontier3_global_fpm_and_lpcob/report.md) with these constants. For all but \(o(r)\) selected pivots, called typical, the chosen rectangle is contained up to \(o(r)\) deletions in disjoint supports \(D,E\) with \(D\to E\) except for \(o(r^2)\) pairs. For \(s=d+e\) one has \(1+H\le g(s)+o(1)\), \(g(s)=(s+\sqrt{Rs})/2\). This is the sampled two-cell projection bound of W2. For any such supports let \(p_D,p_E\) be the mean outgoing indicator on \(D\) and the mean incoming indicator on \(E\), respectively. The reference vectors \(g_D,g_E\) take values \(1/2\) on their own set, one on the other set, and \(1/4\) elsewhere. With \(F_D=\sum_v(p_D(v)-g_D(v))^2/r\) and \(F_E\) defined correspondingly, W2's variance bounds give in the limit
\[
 F_D+F_E\le\eta=\tfrac58(S-s),\qquad
 s/2-\eta\le d,e\le s/2+\eta .
 \tag{D1}
\]
These variance bounds also hold for the original rectangles themselves. In particular every deficient rectangle has \(H\le S-1\) and \(x\ge L+9H/8\) in the limit. All limiting comparisons below can be read along convergent subsequences of the bounded scalars. Bounds over pivots are uniform up to vanishing errors by choosing a sequence of offending pivots otherwise.

**Support extensions.** First suppose typical \(\nu\)-near pivots exist along the sequence. Choose as reference \(D,E\) the sampled supports of largest \(s\) among them. For any typical \(\lambda\)-near pivot denote its supports by \(D',E'\). Since \(g(1.048)<1-\nu,\ g(1.018)<1-\lambda\), (D1) yields
\[
 s\ge1.048,\quad 0\le\eta\le.027,\quad .497\le d,e\le.551,\qquad
 s'\ge1.018,\quad d',e'\ge.463 .
\]
A cross-intersection such as \(D\cap E'\) has negligible size. Otherwise \(E\cap D'\) is negligible by the opposite directions on their product. The outgoing rows of \(D\cap E'\) are then fixed on \(E,D'\) up to negligible errors, so their normalized variance is at most \((2-e-d')/4<\kappa\), contradicting the minimum pairwise squared distance \(2\kappa r\). The same reasoning applies in reverse. Since \(s+s'>2\), some same-side intersection has positive limiting size. If it is \(D\cap D'\), those rows beat \(E\cup E'\) up to negligible errors. If this union has size \(m\) in normalized units, the remaining \(2-m\) columns have mean total wins \(1-m\). Cauchy bounds their variance by \((1-m)/(2-m)\), giving \(m\le(1-2\kappa)/(1-\kappa)<.604\). This forces positive intersection on the other side as well. Reversal thus gives both same-side union sizes at most .604.

Let \(U\) be the limiting contribution to \(F_D+F_E\) of columns **outside** \(D\cup E\). For \(a=|D'\setminus D|/r,\ b=|E'\setminus E|/r,\ h=a+b\) in the limit, the new columns are outside the reference supports up to negligible loss. Almost all new columns in \(D'\setminus D\) have \(p_E\ge |E\cap E'|/|E|-o(1)\), and conversely. Since \(|E\setminus E'|/r\le.604-.463\), the deviation above \(1/4\) is at least \(.75-(.604-.463)/.497>.46\). In addition \(|E\cap E'|/r=e'-b\ge.463-b\). The two deviation bounds for the two types of new columns are therefore at least \((.463-b)/.551-.25\) and \((.463-a)/.551-.25\), respectively. Taking their weighted average and using \(2ab\le h^2/2\), then Jensen, gives
\[
 U\ \ge\ h\,\max\{.46,\ (.463-h/2)/.551-.25\}^2 .
\]
Consequently \(h\le h_2\) where
\[
 h_0=U/.46^2,\qquad
 h_{i+1}=U/\max\{.46,\ (.463-h_i/2)/.551-.25\}^2
 \qquad(i=0,1).
 \tag{D2}
\]

**Counting pivots.** For a typical selected pivot with \(H\ge-\alpha\), the incidences \(X\to v\to Z\) give
\[
 d(1-p_D(v))+e(1-p_E(v))\le s-1+\alpha+h_2+o(1).
\]
For \(\alpha=\lambda,0\) put
\[
 b_\alpha=\frac{s-1+\alpha+h_2}{s/2-\eta},\qquad
 P_\alpha=
 \frac{\eta-U}{(1/2-b_\alpha)^2+(\eta-U)/s}
  +\frac{U}{2(3/4-b_\alpha/2)^2}.
 \tag{D3}
\]
The numerical check below ensures \(b_\alpha<1/2\). The normalized number of \(\lambda\)-near pivots is at most \(P_\lambda\) in the limit, and that of deficient pivots is at most \(P_0\).

Indeed the two nonnegative shortfalls \(1-p_D(v),1-p_E(v)\) have sum at most \(b_\alpha+o(1)\). Outside \(D\cup E\) the two squared deviations cost at least \(2(3/4-b_\alpha/2)^2-o(1)\) together. Inside \(D\) take just \(p_D-1/2\), and inside \(E\) take just \(p_E-1/2\). These chosen deviations have total sum \(o(r)\), by counting internal arcs. If a normalized mass \(q\) of internal pivots has deviations at least \(1/2-b_\alpha-o(1)\), Cauchy on these vertices and on the remaining internal vertices gives
\[
 \eta-U\ge (1/2-b_\alpha)^2(q+q^2/(s-q)).
\]
The case \(q=s\) is excluded by the mean. Solving proves (D3), including the vanishing contribution of exceptional pivots.

**Donor capacities.** For typical deficient pivots the choice of reference and \(g'(s)<.73\) on \(s\ge1.048\) give \(H\le H_*:=.73(s-1.048)\) in the limit for their selected rectangles. Thus their maxima of \(H/x\) are at most \(\Delta=H_* /(L+9H_*/8)\). The exact checks establish
\[
 \kappa-P_\lambda>S-1,\qquad P_0\Delta<\lambda(\kappa-P_\lambda)
 \tag{D4}
\]
throughout \(0\le U\le\eta\le.027\). To reproduce them bisect the \((\eta,U)\) square in both coordinates, discarding boxes below feasibility and capping the upper endpoint of \(U\) by the upper endpoint of \(\eta\). With \(\eta\in[a,b]\), \(U\in[u,v]\), use \(S-8a/5\) for the upper bound on \(s\), \(S/2-9b/5\) for the lower bound on \(s/2-\eta\), and \(v\) in (D2), which is increasing in \(U\). Require the two upper bounds on \(b_\alpha\) to be below \(1/2\). The first term in (D3) increases in \(\eta-U\) at fixed \(s,b_\alpha\), so use \(b-u\) there and \(v\) in the second numerator. Use the upper bound on \(s\) for \(\Delta\). The checker accepts 196 boxes at maximum depth five.

Now use all vertices outside the \(\lambda\)-near set as donors. At every deficient pivot \(v\), fractional Hall first covers every row to at least \(1-\max H/x\) by the definition of the maximum over deficient rectangles. Augment to maximum total without decreasing row sums, using augmenting paths after clearing denominators. The total remaining deficit is \(r\max H\) by the minimum cut, with this maximum taken separately. Give all other non-donors perfect local matchings.

Split each remaining deficit of an arc \(xv\) equally among donor vertices \(y\) in \(C_{xv}\), placing those amounts at entries \(P^{(y)}_{vx}\). There are at least \((\kappa-P_\lambda-o(1))r\) choices. Each donor row has usage at most \((S-1)/(\kappa-P_\lambda)+o(1)<1\) by total deficit at \(v\). Each donor column has usage at most \(P_0\Delta/(\kappa-P_\lambda)+o(1)<\lambda\), using the uniform typical bound on individual deficits and the negligible number of exceptional pivots. Thus all inequalities hold for sufficiently large indices. At each donor fill the remaining row capacities by fractional Hall. A nonempty set of rows with nonfull neighborhood has at least \(\lambda r\) excess neighbors, enough for all losses in columns. For a full neighborhood the total residual capacities on the two sides agree.

If there are no typical \(\nu\)-near pivots on a subsequence, instead exclude just the \(\nu\)-near set as non-donors. It has size \(o(r)\) and contains all deficient pivots. Then row usage is at most \((S-1)/\kappa+o(1)<1\), column usage is \(o(1)<\nu\), and the same filling argument applies. This exhausts the cases.

## 3. Two spectral bounds for the averaged LP

For a tournament let \(K\) denote its sign matrix, positive on arcs and zero on the diagonal. Averages are uniform with replacement, and matrix multiplication as an operator uses normalized counting measure. Let \(\sigma=K\mathbf1,\ G=KK^\top\) in this convention. Use \(X=x_e,\ Y=2x_e-1,\ C=4c_e/n\) symmetrically on the two entries of each arc, with zero diagonals. The averaged constraints are
\[
 0\le x\le1,\qquad \sum_j K_{ij}X_{ij}=0,\qquad
 c_ex_e+\sum_{\triangle\ni e}\sum_{f\in\triangle\setminus\{e\}}x_f\le c_e.
\]
Here triangles are cyclic. Our goal is \(\mathbb E Y\le0\), equivalently \(2\sum_e x_e\le\binom n2\).

We use two identities from [W3, §1.1](../astra_w3_3_frontier3_spectral_and_lpcob_closure/report.md). On \(i\to j\) one has \(C_{ij}=1-G_{ij}-\sigma_i+\sigma_j\) by counting third vertices. Summation of the constraints yields \(\mathbb E YC\le-\mathbb E C/3\). Expanding and using balance gives
\[
 \langle Y,G\rangle\ge(1-n^{-2})/3+\mathbb E\sigma^2+\mathbb E Y .
 \tag{S1}
\]
Indeed \(\mathbb E C=1-n^{-2}-3\mathbb E\sigma^2\) and \(\mathbb E Y_{ij}K_{ij}(\sigma_i-\sigma_j)=-2\mathbb E\sigma^2\).

### 3.1. Direct finite bound with an explicit order cutoff

**Theorem.** For \(n\ge 10^{30\cdot10^{12}}\) the averaged bound holds whenever every \(c_e\ge n/8\). This is a finite sufficient bound with an extremely large cutoff. It gives no all-order conclusion at \(n/8\).

The new step is a tensor-power estimate on projected row norms. It uses a single positive semidefinite test and no regularity partition. The leading-plane contradiction below follows [W2, §5](../astra_w2_3_frontier3_global_fpm_and_lpcob/report.md), with errors made explicit.

Take **any** orthogonal projection of the rows of \(K\) in normalized Euclidean space into \(d\le10^{12}\) dimensions. Write \(u_i\) for the projected vectors in orthonormal coordinates and \(F\) for their Gram matrix. Then
\[
 \#\{i:\|u_i\|^2>.50001\}\le10^6D,\qquad D=10^{29\cdot10^{12}} .
 \tag{S2}
\]
To prove this, restrict to this set of size \(b>0\). Lift \((u_i,\sigma_i)/\sqrt2\) to a unit vector \(z_i\) by adding one nonnegative coordinate. Let
\[
 W_{ij}=\left(\frac{1+\langle z_i,z_j\rangle}{2}\right)^{10^{26}}.
\]
This is a positive semidefinite matrix by the binomial expansion into monomial Gram matrices. Its rank is at most \((10^{26}+1)^{d+2}\le D\) by counting coordinate exponents. It has trace \(b\) and entries in \([0,1]\), so \(\sum W_{ij}\ge\sum W_{ij}^2\ge b^2/D\). Moreover \(\sum W_{ij}(F_{ij}-G_{ij})\le0\) since \(G-F\) is positive semidefinite.

If the base in \(W_{ij}\) is at least \(1-10^{-12}\), then
\(\|u_i-u_j\|^2+|\sigma_i-\sigma_j|^2\le8\cdot10^{-12}\). For distinct such vertices \(G_{ij}\le.5+3\cdot10^{-6}\) by the count hypothesis, while \(F_{ij}>.50001-4\cdot10^{-12}\). Thus \(F_{ij}-G_{ij}\ge6\cdot10^{-6}\). Elsewhere the weight is at most \(\exp(-10^{14})\), except for the diagonal. It follows that
\[
 6\cdot10^{-6}b^2/D\le3b+3b^2\exp(-10^{14}).
\]
Using \(e^3>10\) gives (S2).

Decompose the real skew operator into orthogonal two-dimensional planes with singular values \(\lambda_j\) in decreasing order. Retain those with \(\lambda_j\ge10^{-6}\). Their total dimension is at most \(10^{12}\) by the Hilbert–Schmidt bound \(\mathbb E K^2_{ij}\le1\). For the Gram contributions \(G_j\), write \(T_j=2\lambda_j^2\), so \(\|G_j\|_{\rm HS}=T_j/\sqrt2\). By (S2) and the order hypothesis, the retained mass \(M=\sum_{\rm ret} T_j\) is at most .500021. The discarded Gram part has Hilbert–Schmidt norm at most \(10^{-6}\), by summing the fourth powers. If the objective fails, (S1) requires retained correlation \(>.333332\), so \(T_1>.44\) by Cauchy and \(\sum_{\rm ret}T_j^2\le MT_1\).

Recall the elementary plane bound \(\langle Y,G_j\rangle\le2T_j/3\). In a plane write \(G_j(i,h)=r_i r_h u\) with \(u=\cos(\theta_i-\theta_h)\). The equal eigenvalues give \(\mathbb E r_i^2=T_j,\ \mathbb E r_i^2e^{2\mathrm i\theta_i}=0\). Use
\[
 |u|+p(u)=\tfrac23+\tfrac7{18}\cos(2(\theta_i-\theta_h))
                    -\tfrac1{18}\cos(4(\theta_i-\theta_h)),\qquad
 p(u)=\frac{(1-|u|)(2|u|-1)^2(|u|+2)}9 .
\]
After weighting by \(r_i r_h\), Bessel for the orthogonal vectors \(r,r e^{2\mathrm i\theta}\) bounds the first two terms by \(2T_j/3\), and the last term has nonpositive mean.

The total loss from \(2M/3\) is \(<.000016\), so \(a=\langle Y,G_1\rangle/T_1>.6666\). Orthogonal projection off \(G_1\) bounds the other retained correlation by \(\sqrt{1/2-a^2}(M-T_1)\le.24(M-T_1)\). Consequently \(M-T_1<.00004,\ T_1>.4999\) and the residual skew operator after removing the first plane has norm \(<.0045\).

By (S2) and averaging, more than \(8n/9\) first-plane vectors have squared norm in \([.45,.50001]\). Some sector of angle \(\pi/4\) contains \(b\ge n/9\) of them. Every internal Gram entry of this plane exceeds .30. Let \(L\) be the sum of \(1-x_e\) over internal arcs. The plane loss is at least \(1.2L/n^2\).

Write \(v_i\) for the first-plane vectors and \(\bar v\) for their sector mean. The first skew plane has entries \(\pm\det(v_i,v_j)/\sqrt{T_1/2}\) with a common sign. The determinants against \(\bar v\) have mean zero and range at most \(.501\pi/4\), by bounding the sines on both sides of its direction by the angles. Thus their root mean square is at most \(.501\pi/8\). Applying the residual operator to the sector indicator, the root mean square of the internal signed scores divided by \(b\) is at most
\[
 .501\pi/(8\sqrt{.4999/2})+9(.0045)<1/2.
\]
Subtracting transitive triples counted at their sources gives more than \(b^3/100\) cyclic triangles, since their number is \((b^3-b-3\sum_i s_i^2)/24\) for internal signed scores \(s_i\). Sum the off-diagonal parts of the averaged constraints over internal arcs. Each internal triangle contributes twice its sum of \(x\). Therefore \(6b^3/100\le(n+2b)L\), contradicting \(1.2L/n^2<.000016\) since \(b\ge n/9\).

### 3.2. A stronger asymptotic threshold

**Theorem.** There are absolute \(\epsilon,\gamma>0\) such that for all sufficiently large \(n\), at most \(\epsilon n^2\) pairs with \(c_e<471n/4000=.11775n\) imply \(2\sum x_e\le\binom n2-\gamma n^2\). Scores are unrestricted. We first use the compression lemma of W3. Section 3.3 gives a separate spectral replacement for that step.

We detail the changes to [W3, §§1.1–1.5](../astra_w3_3_frontier3_spectral_and_lpcob_closure/report.md). For any symmetric weights \(0\le W\le1\),
\[
 \mathbb E W(1-X)C\ge\tfrac83\mathbb E W_{ij}W_{ik}\chi_{ijk}
\]
where \(\chi\) indicates a cyclic triple. Indeed multiply each arc constraint by \(W_e\) and replace \(x_f\) by the smaller \(W_f-W_f(1-x_f)\) on other arcs. The error costs at most twice the diagonal allowance. For a skew array \(H\) in \([-1,1]\) use \(4\chi(H)=1-H_{ij}H_{ik}+(H_{ij}-H_{ik})H_{jk}\). We improve the permissible support of the weighted triangle test. Set
\[
 \tau=.84,\qquad \rho=1.156.
\]
When \(W\) vanishes for \(H_{ij}^2>\tau\),
\[
 4\mathbb E W_{ij}W_{ik}\chi(H)_{ijk}\ \ge\
       \rho\,(\mathbb E W_{ij}(\tau-H_{ij}^2))^2 .
 \tag{S3}
\]
Fix \(i\) and sample \(j,k\) independently proportional to \(W_{ij}\), skipping zero rows. Let \(U=H_{ij}\), with independent copy \(U'\), mean \(a\), second moment \(y\) and variance \(v\). The conditional mean of \(4\chi(H)\) is at least \(1-a^2-\mathbb E|U-U'|\). The quantile formula for the mean difference gives \(\mathbb E|U-U'|\le2\sqrt{v/3}\) by Cauchy against \(2t-1\) on \([0,1]\). Minimizing over \(0\le v\le y\) yields \(1-2\sqrt{y/3}\) for \(y\le1/3\) and \(2/3-y\) otherwise.

The additional bound uses the endpoints of the support. For \(R=\sqrt\tau\) one has \(R|u-u'|\le R^2-uu'\) on \([-R,R]^2\), by factoring. Hence the conditional mean is also at least
\(1-R+(1/R-1)a^2\ge.083\).
Together these bounds give \(\rho(\tau-y)^2\). The checker uses 4096 equal subintervals of \(\sqrt{3y}\) below \(y=1/3\) and intervals of length \(10^{-4}\) above, bounding the decreasing sides at opposite ends. Multiply by the squared row weight and apply Jensen. This proves (S3).

Suppose the theorem fails along \(n\to\infty\) with \(o(n^2)\) exceptions and \(\mathbb E Y\ge-o(1)\). Apply W3 (1.4) with \(A=.529=1-4(.11775)\). Its argument only uses \(G_{ij}\le A+|\sigma_i-\sigma_j|\) on good distinct pairs. It supplies a skew block matrix \(H\) in \([-1,1]\) with Gram diagonal at most \(A\), Gram error \(o(1)\) in mean absolute value, and \(o(1)\) error replacing \(\chi\) by \(\chi(H)\) in the weighted test for block weights. The block means \(s_i\) of \(\sigma_i\) have mean absolute error \(o(1)\).

Use the preceding plane notation on \(H\) and write \(T=T_1,\ S=A-T,\ a=\langle Y,G_1\rangle/T,\ b=\sqrt{1/2-a^2},\ \delta=(2/3-a)T\). In limiting scalar inequalities, passing to subsequences as necessary, (S1) and Cauchy give \(1/9\le AT/2\), so \(T>.42\). Also
\[
 1/3+\mathbb E\sigma^2\le aT+bS.
\]
Indeed the actual residual Gram mass is at most \(S\). If \(a\le1/2\), the right side is at most \(A/2+.21(A-.42)<1/3\). Hence \(a\ge b,\ a\ge a_0=1/(3A)\), \(b<.321\). Substitution gives \(a\ge a_0+.58S\). The tangent to \(b(a)\) at \(a_0\) has slope below \(-1.95\), hence
\[
 b\le.321-1.13S,\qquad
 \delta+\mathbb E\sigma^2\le2A/3-1/3-(2/3-.321+1.13S)S .
 \tag{S4}
\]
The last right side is negative at \(S=A-.479\) and decreases thereafter. Thus \(T\ge.479\) eventually.

For clarity here are the exact scalar certificate and the implication from (S3). Normalize first-plane lengths as \(r_i=\sqrt A\,l_i\), so \(l_i\le1\). Set \(g=l_i l_j,\ u=\cos(\theta_i-\theta_j),\ h=|s_i-s_j|,\ k=|H_{ij}|\). Use
\[
 q=.6,\quad d=.084,\quad \lambda=.27,\quad B=4A\rho/(3q),\quad
 C^*=1+A-A(1+u)g+h,\quad
 W=\mathbf1_{k^2\le\tau}\min(1,qgu_+/C^*).
\]
The residual Gram entries are bounded by \(A(1-g)\) by Cauchy, so \(\mathbb E(C-C^*)_+=o(1)\). Thus (S3) and the weighted test give \(2A\mathbb E gu_+(1-X)\ge B(\mathbb E W(\tau-k^2))^2-o(1)\). The plane loss bounds \(A\mathbb E gp(u)+2A\mathbb E gu_+(1-X)\) from above up to \(O(1/n)\), accounting for the diagonal. Taking a tangent to the square at \(d\) gives
\[
 \delta+\mathbb E\sigma^2+\lambda S+Bd^2
 \ge\mathbb E\big[A gp(u)+2BdW(\tau-k^2)+h^2/2+
                  \lambda(k-|H_1(i,j)|)^2\big]-o(1).
 \tag{S5}
\]
Here \(\mathbb E h^2/2\le\mathbb E\sigma^2\), and the skew remainder has squared norm at most \(S\).

Let \(P(u)=10^{-7}\sum_{j=0}^{12}v_j\cos(j\arccos u)\), with coefficients
\[
 (293300,367212,223210,271349,286265,150409,0,
   69219,88861,26906,0,8662,721).
\]
The integrand in (S5) is at least \(g^2P(u)\). To verify this, for \(u\le0\) check \(A p(u)\ge P(u)\). For \(u\ge0\) set
\[
 c=A\sqrt{2(1-u^2)/.479},\qquad
 f=\max\left(0,\max_y\left[
 2Bd\min(1,qu(2/y-(1-Au)/y^2))
          -(2Bdqu)^2\tau/(2y^4)\right]\right),
\]
over \(y\in\{.77,.82,.90,1,1.1,1.2,1.3\}\). The tangent \(1/C^*\ge2/y-C^*/y^2\) and \(2y\ge1+A\) imply
\[
 \min(1,qgu/C^*)\ge g^2\min(1,qu(2/y-(1-Au)/y^2))-gquh/y^2 .
\]
Completing the square in \(h\) now pays \(g^2 f(\tau-k^2)_+\), using \((\tau-k^2)_+^2\le\tau(\tau-k^2)_+\). Since \(|H_1(i,j)|\le gc\le c\), it suffices to check
\[
 A p(u)+\min_{k\ge0}\{\lambda(k-c)_+^2+f(\tau-k^2)_+\}\ge P(u).
\]
The checker implements the rational interval method of W3 §1.5. The minimum is zero for \(c\ge\sqrt\tau\) or \(f=0\). Otherwise use \(k=\lambda c/(\lambda-f)\) if \(f<\lambda\) and this point lies in \([c,\sqrt\tau]\), and \(\sqrt\tau\) otherwise. Use upper bounds on \(c\), lower bounds on \(f\), integer square roots rounded outwards at scale \(10^{10}\), and the midpoint bound on \(P\) with derivative at most \(10^{-7}\sum j^2v_j\). On \(l\le |u|\le h\) the lower numerator for \(9p(u)\) is \(2+11l^2-4h^4-9h\). On the positive half the first term for each candidate in \(f\) uses the left endpoint and the subtracted term the right endpoint. The upper bound for \(c\) uses the left endpoint. The minimized cost decreases in \(c\) and increases in \(f\). Interval bisection accepts 12,277 intervals with maximum depth 16.

All coefficients are nonnegative, so \(\mathbb E g^2P(u)\ge p_0(T/A)^2\) for \(p_0=.02933\), by writing each harmonic mean as a squared modulus. Combining (S4) and (S5), using \((T/A)^2\ge1-2S/A\), forces
\[
 0\ge p_0-Bd^2-(2A/3-1/3)
       -(\lambda+2p_0/A+.321-2/3)S+1.13S^2 .
\]
The minimum over all real \(S\) exceeds .00013 by exact arithmetic. This contradiction proves the asymptotic assertion.

### 3.3. Removing regularity from the asymptotic proof as well

Here is an alternative to the compression step in §3.2. It uses two spectral cutoffs. The weight depends only on the first cutoff. At the second cutoff its action on the remaining skew operator is controlled by separated products. The proof keeps the same constants and does not require an entrywise bound on a spectral truncation.

Take the same putative sequence of violations with \(o(n^2)\) exceptions, and \(A=.529\). Pass to a subsequence along which all the skew singular values \(\lambda_j(n)\) converge to \(\lambda_j^*\), indexing by planes and padding by zeros. For a fixed \(p\) with \(\lambda_p^*>0\), let \(H\) be the first \(p\) skew planes of \(K\), with Gram matrix \(F\). Write
\[
 R_p^2=\sum_{j>p}2(\lambda_j^*)^2 .
\]
These tails tend to zero since every finite partial sum of the full series is at most one. We first let \(n\to\infty\) and then increase \(p\) through the positive limiting planes, taking all such planes if there are only finitely many. There is at least one such plane by (S1), since \(\|G\|_{\rm HS}\le\lambda_1(n)\). Also \(\|G-F\|_{\rm HS}\le\lambda_{p+1}(n)\).

For fixed \(p\) and \(\eta>0\), only \(o(n)\) indices have \(F_{ii}>A+\eta\). Indeed apply the proof of (S2) to this set. If it has positive density along a subsequence, use a fixed closeness threshold \(1-t\) on the base, with \(4t+\sqrt{8t}<\eta/2\). On close, distinct, nonexceptional pairs the gap \(F_{ij}-G_{ij}\) is at least \(\eta/2\). Take a fixed power \(k\) so large that \(3(1-t)^k<\eta/(4(k+1)^{2p+2})\), assuming \(0<\eta<1\). The rank argument gives a contradiction after dividing by the square of the set size, since diagonals and exceptional pairs contribute \(o(1)\). In particular \(\sum_j2(\lambda_j^*)^2\le A\). This proves the mass and diagonal estimates needed in (S4) without block compression. More precisely, the Cauchy and residual bounds hold on each fixed head up to the discarded Gram error \(\lambda_{p+1}(n)\). The first plane is common to all heads. Pass to limits in its scalar parameters and the score variance along a further subsequence and then let \(p\) increase as specified to get (S4).

For each fixed \(p\) take a symmetric weight \(0\le W\le1\) given by a fixed continuous function of the two vertices' retained plane coordinates, their scores and the retained singular values. Require \(W_{ij}=0\) when \(H_{ij}^2>\tau\). The coordinates are the Gram vectors in each plane, with bases chosen so that the skew entries are determinants divided by the positive singular values. They lie in a compact ball and all retained denominators stay away from zero. We claim that
\[
 \limsup_n\| W\circ(K-H)\|_{\rm op}\le R_p ,
 \tag{S6}
\]
where \(\circ\) denotes entrywise multiplication. Keep \(W\) fixed as a function of the first \(p\) planes but split the residual skew operator again after \(L>p\) planes. The intermediate planes cost at most their Hilbert–Schmidt norm, even after multiplication by \(W\), so in the limit they cost at most \(R_p\). Uniformly approximate the weight to accuracy \(\xi\) by a finite sum of separated products \(f(i)g(j)\) with bounded factors independent of \(L\), using polynomial approximation on the compact parameter set. Global singular values can be included among the parameters of \(f\). For the tail beyond \(L\) the approximation error costs at most \(\xi\) in Hilbert–Schmidt norm. Each separated term acts by left and right diagonal multiplication, so these terms together cost at most \(C(p,W,\xi)\lambda_{L+1}(n)\) in operator norm. Let \(n\to\infty\), then \(L\to\infty\), then \(\xi\downarrow0\). This proves (S6).

In \(4\chi(K)\) replace only the two entries incident with \(i\) by their entries in \(H\), keeping \(K_{jk}\). The weighted mean error is at most \(4\|W\circ(K-H)\|_{\rm op}\), besides \(O(1/n)\) for repetitions. For the quadratic product this follows by factoring the difference of squared weighted row means, since both \(W\circ H\) and \(W\circ K\) are bounded by one entrywise. For a linear term, for example, fix \(k\) and bound the bilinear form with matrix \(W\circ(K-H)\) against \(W_{ik}\) and \(K_{jk}\). The proof of (S3) applies to the resulting mixed expression since it only needs \(|K_{jk}|\le1\) and the support bound on the two incident entries. Thus the required weighted triangle lower bound holds up to a vanishing error in the specified order of limits.

To apply this argument to (S5), take \(s_i=\sigma_i\), clip \(l_i=\min(1,r_i/\sqrt A)\), and replace the cutoff indicator in \(W\) by a function of \(H_{ij}^2\) equal to one up to \(\tau-\zeta\), linear down to zero at \(\tau\), and zero thereafter, for fixed \(0<\zeta<\tau\). This is a continuous weight. Indeed \(gu\) is the dot product of the radially clipped, normalized first-plane vectors, even at zero lengths. The clipped vectors differ from their unclipped versions by \(o(1)\) in mean for fixed \(p\), since \(r_i^2\le F_{ii}\le1\) and the diagonal excess above \(A\) tends to zero in mean. Thus the first-plane loss, the relation \(\mathbb E l_i^2=T/A+o(1)\), and the determinant bound for \(|H_1(i,j)|\) have only vanishing mean errors. More explicitly, one may use the determinants of the clipped vectors scaled by \(A\sqrt{2/T}\) throughout (S5), since \(T\ge.479\) eventually and \(k\) is bounded for fixed \(p\). The squared skew remainder has limiting mean at most \(S\). For the Gram remainder use
\[
 |(F-G_1)_{ij}|
 \le \tfrac12(F_{ii}-r_i^2+F_{jj}-r_j^2)
 \le A(1-g)+\tfrac12\big((F_{ii}-A)_++(F_{jj}-A)_+\big).
\]
Consequently the mean of \((C-C^*)_+\) tends to zero after the two limits, by the Gram tail bound. Finally the continuous taper changes \(W(\tau-k^2)\) by at most \(\zeta\) pointwise from the hard cutoff. All uses of the cutoff after the triangle estimate are through this product. Taking \(n\to\infty\), increasing \(p\), and finally sending \(\zeta\downarrow0\) recovers the same scalar contradiction. The two-cutoff argument gives no practical order bound.

## 4. Verification and limits

Run from the repository root.

~~~sh
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_w4_5_frontier3_break_quarter_r_and_eulerian_ch4/verify_astra_w4_5.py
~~~

The standalone checker uses the Python standard library, integers and rational numbers. The measured run exited with code 0 in 9.40 seconds with 15,356 KiB peak resident memory, empty stderr, zero warnings and no bytecode cache in this directory. The process also ran under a 560,000 KiB virtual memory limit.

| Check | What is verified |
|---|---|
| Eulerian formulas | The scalar comparisons in (E4), 1,440 priority orders on two weighted examples, (E7) and (E9) on examples, subdivision and rotation checks |
| Matching | Exact relaxed point, the 283-vertex tournament and all 864 affine endpoint evaluations |
| Finite shadow | The order-55 intersection bounds and 145 additional degree values, with 74,748 size pairs reaching the quadratic calculation and 56 reaching the coupled check |
| Asymptotic shadow | 196 accepted rational boxes of depth at most five for (D4) |
| Spectral | Finite exponent and norm comparisons, the two ranges in (S3), 12,277 accepted intervals through depth 16, and final margin \(118736877071353/889369678125000000\) |

The program checks the displayed arithmetic and finite objects. The graph reductions, sufficiency of the interval bounds, probabilistic existence arguments and limiting steps are proved in the text, with the indicated uses of W2 and W3. No Lean formalization or full enumeration of large tournaments is claimed.

The strict-counterexample regime for the weighted problem would have \(\delta<(1-P_2)/5\) by (E1) and would have to evade (E10) for every completion and potential. The rotation examples do not enter that regime of strict violation. For matching, the local Hall examples do not disprove the global independent-set inequalities. For the averaged LP, neither the explicit cutoff nor the asymptotic bound settles the remaining finite orders at \(n/8\).

