# Triangle matchings, shadow coverage and averaged cycle constraints

## Results

Write \(n=2r+1\) in the regular case and let \(\mu\) be the minimum number of cyclic triangles on an arc. These are sufficient conditions.

| Conclusion | Hypothesis | Range |
|---|---|---|
| Fractional perfect matching of \(G_T\) | regular, \(\mu\ge 5r/18\) | sufficiently large \(r\) |
| Shadow coverage and its dual, hence also matching | regular, \(\mu\ge 36r/125\) | sufficiently large \(r\) |
| Both conclusions | regular, \(\mu\ge\min(623r/2000,153r/500+1)\) | every \(r\) |
| Averaged LP bound | \(\mu\ge 24999n/200000\), with arbitrary scores, even with the sparse exceptions in §7 | sufficiently large \(n\) |
| Averaged LP on rotations with changes at both ends | arbitrary short changes and the long changes specified in §6, including all long changes when the short changes balance | explicit finite bounds |
| Distinct optima on the same six vertices | averaged \(143/14\), pointwise \(112/11\), binary \(0\) | exact |

Section 7 also gives matching and shadow criteria allowing a vanishing proportion of low-count pairs, with no linear lower bound on the individual counts. In particular the LP result applies to sufficiently large regular hosts with \(\mu\ge r/4\). It concerns balanced flows and does not imply a matching for arbitrary independent sets. I found no counterexample to the averaged bound or the shadow inequality. Neither universal statement, the all-regular matching problem nor unrestricted integral layering is settled here.

Starting points were [U3, §§1–5](../astra_u3_frontier3_lpcob_weighted_eulerian_ch4/report.md), [U6, §7](../astra_u6_sovereign_datg_field_and_full_ch_synthesis/report.md) and [Wave 16, §§2–3](../wave16_s4_frontier3_dpt_strict_fpm_halfht/report.md). U3's \(5/16\) threshold concerns perfect matchings at every pivot. Below we sample common neighbors, then use either a reverse count at the heads of marked arcs or a matching extension at other pivots. The LP argument in §5 is independent of the matching proofs.

## 1. Conventions

For a tournament \(T\) put \(m=\binom n2\). Write \(O(u),I(u)\) for its out- and in-neighborhoods. For \(e=uv\), meaning \(u\to v\), put \(C_e=O(v)\cap I(u)\), \(c_e=|C_e|\), \(\tau_e=|O(u)\cap I(v)|\). Triangles are cyclic unless qualified. In a regular tournament \(c_e=1+\tau_e\) and \(|O(u)\triangle O(v)|=2c_e\) by counting both differences of rows of weight \(r\). Reversal preserves all counts \(c_e\). Orders at most one are vacuous.

The vertices of \(G_T\) are arcs, joined when in a common triangle. A fractional perfect matching gives every vertex incident load one with nonnegative edge weights. It exists exactly when every independent \(A\) has \(|A|\le|N(A)|\). Necessity follows by counting loads. In the bipartite double cover, an arbitrary left set \(S\) has \(S\setminus N(S)\) independent with neighbors in \(N(S)\setminus S\). This proves Hall's condition. Average a matching bijection with its transpose.

At \(v\), the bipartite graph \(B_v\) joins \(x\in I(v)\) to \(y\in O(v)\) if \(y\to x\). A shadow certificate consists of nonnegative matrices supported there, row and column sums at most one, with
\[
 \sum_{y\in C_{xv}}P^{(v)}_{xy}+\sum_{y\in C_{xv}}P^{(y)}_{vx}\ge1 .
\]
This proves \((*_{\rm DUAL})\) by multiplying \(\alpha_{xv}+\beta_{vy}\ge\pi_{xv}+\pi_{yx}\) by the corresponding entries and summing to get \(\sum(\alpha+\beta)\ge\sum\pi\) for nonnegative data. These are exactly the dual inequalities for maximizing minimum coverage, with \(\sum\pi=1\) from the free minimum variable. Each entry sends its value to \(vy\) from whichever of \(xv,yx\) belongs to an independent \(A\). At most one does. Columns cap all receipts by one, recipients belong to \(N(A)\), and each marked arc sends at least one. Thus matching follows.

We use fractional Hall for row demands and column capacities. An assignment meeting all demands exists if every row set has demand at most the capacity of its neighborhood. Put demands and capacities at the ends of a flow network and infinite capacities in the middle, then take the minimum cut.

## 2. Rectangles at typical pivots

In this section and §§3–4.1 take arbitrary sequences \(r\to\infty\) with \(\mu\ge\kappa r\). Normalize sizes by \(r\) and pair counts by \(r^2\). Write \(|D|_r=|D|/r\). All terminating decimals are exact.

### 2.1. Variance

For any \(a\) rows \(u_i=\mathbf1_{O(i)}\) with mean \(p\), the sum of squared deviations from \(p\) is the sum of squared pair distances divided by \(a\), hence at least \((a-1)\mu\). This holds also for incoming rows.

Let disjoint \(D,E\) of normalized sizes \(d,e\) bounded below by a positive constant have \(D\to E\) except for \(o(r^2)\) pairs. Put
\[
 s=d+e,\quad S=2-16\kappa/5,\quad L=2\kappa-1/8,\quad R=2-4\kappa .
\]
For outgoing rows on \(D\) take reference vector \(g_D\) equal to \(1/2\) on \(D\), 1 on \(E\), and \(1/4\) elsewhere. On \(E\) take incoming rows and interchange the sets. Write \(p_D,p_E\) for their means and \(F_D=\|p_D-g_D\|^2/r\), similarly \(F_E\). Then
\[
 F_D\le\epsilon_D+o(1),\quad
 \epsilon_D=\frac5{16}+\frac{d-e}4-\frac5{16}(s-1)-\kappa ,
 \qquad \epsilon_D+\epsilon_E=\frac58(S-s).                   \tag{1}
\]
Indeed the mean squared distance to \(g_D\), divided by \(r\), is \(d/4+(2-s)/16+(1-e-d/2)/2+o(1)\) by counting remaining wins. Subtract within-group variance. For any \(J\subseteq E\) of normalized size \(j>0\),
\[
 j\|p_J-g_E\|^2/r\le e\epsilon_E+o(1),                         \tag{2}
\]
where \(p_J\) averages incoming rows. Split around the two means on \(J,E\setminus J\), losing at most two rows in the variance lower bound. In particular
\[
 s\le S+o(1),\qquad \min(d,e)\ge L+\tfrac98(s-1)-o(1)
                         =s/2-\tfrac58(S-s)-o(1).             \tag{3}
\]
For a complete rectangle \(X\to Z\) with \(X\subset I(v), Z\subset O(v)\) both nonempty, each size is at most \(1-\kappa\) by minimum degrees in \(B_v\). Thus if \(x+z\ge1-\lambda\) with fixed \(\lambda<\kappa\), (1)–(3) apply to \(X,Z\) themselves.

### 2.2. Sampling lemma

Choose at most one such rectangle per pivot, with \(x,z\) bounded below. Except for \(o(r)\) pivots we can enlarge it up to \(o(r)\) deletions to disjoint \(D,E\) with \(D\to E\) except for \(o(r^2)\) pairs. Crucially the signed row \(k_v=\mathbf1_{O(v)}-\mathbf1_{I(v)}\) satisfies
\[
 \sum_{U=D,E}\frac{(\sum_{i\in U}k_v(i))^2}{r|U|}\le R+o(1).
                                                                    \tag{4}
\]
Consequently \(x+z\le g(s)+o(1)\), where \(g(s)=(s+\sqrt{Rs})/2\), by taking negative sign on \(D\) and positive on \(E\) and applying Cauchy.

Suppose also that for each \(y\in Z\) a set \(P_y\) fixed independently of the pivot satisfies \(P_y\subseteq O(v)\). For a chosen \(J\subseteq Z\cap E\) of normalized size bounded below, possibly depending on the first sample, one can form \(W\subseteq O(v)\setminus(D\cup E)\) so only \(o(r^2)\) incidences from \(y\in J\) to \(P_y\) lie outside \(D\cup E\cup W\). Then one may **add** \(|W|_r\) on the left of (4).

To prove this, sample \(k\) points from \(Z\) independently with replacement and take \(D\) their common in-neighbors, so \(X\subseteq D\). A vertex missing proportion \(p\) of \(Z\) contributes in expectation \(|Z|p(1-p)^k\le |Z|/(k+1)\) missing pairs. With probability at least \(3/4\) there are at most \(4n|Z|/(k+1)\) missing pairs by Markov. Take \(E\) to consist of vertices outside \(D\) missed by at most \(n/\sqrt k\) rows of \(D\). Only \(O(n/\sqrt k)\) points of \(Z\) are lost, since at most \(2n/\sqrt k+1\) points inside \(D\) can pass this test by counting internal arcs. For the refinement sample another \(k\) points from \(J\) and unite their \(P_y\) outside \(D\cup E\) to form \(W\). The same expectation and Markov argument bounds uncovered incidences by \(4n|J|/(k+1)\) with conditional probability at least \(3/4\).

For a fixed tuple the test sets are fixed. Project the rows \(2u_i-\mathbf1\) onto the span of the test-set indicators. In units of \(1/\sqrt r\) the original rows have norm \(\sqrt{n/r}\) and any two have inner product at most \(n/r-4\kappa\). Partition the bounded projection ball of dimension at most three into finitely many cells of diameter \(\xi\). The squared norm of the mean of \(a\) original rows is at most \(n/r-4\kappa+4\kappa/a\). Thus for fixed tolerance \(\zeta>0\), taking \(\xi\) small enough, only \(O_\zeta(1)\) rows can have squared projection norm above \(R+\zeta\). Changing the diagonal coordinate to zero costs \(o(1)\). The projection term on \(W\) is exactly \(|W|_r\) for an eligible pivot.

For fixed \(k\), each pivot has a positive fraction (depending only on \(k\) and the size lower bounds) of all \(n^k\) or \(n^{2k}\) tuples passing the tests. If \(J\) is too small one may use dummy second samples and the separate test \(W=\varnothing\). Counting pairs of tuples and exceptional rows proves only \(O_{k,\zeta}(1)\) pivots lack a good choice. Taking \(k\to\infty,\ \zeta\to0\) sufficiently slowly gives uniform vanishing errors. Explicitly, at stage \(i\) use \(k=i,\zeta=1/i\) only after the exceptional bound divided by \(r\) falls below \(1/i\).

## 3. Matching at \(5/18\)

**Theorem 1.** Every sufficiently large regular tournament with \(\mu\ge5r/18\) has a fractional perfect matching of \(G_T\).

Assume a sequence of violations with independent sets \(A\), neighbors \(N=N(A)\), and \(|A|>|N|\). Call the arcs outside \(N\) free, including all of \(A\). At each vertex use normalized degrees
\[
 d=\mathrm{out}_A,\quad a=\mathrm{in}_A,\quad
 p=\mathrm{out}_{\rm free},\quad q=\mathrm{in}_{\rm free},
 \qquad h=d+q-1,\quad h'=a+p-1 .
\]
The two sums of \(h,h'\) coincide and are positive. At \(v\) the free predecessors \(X\) beat all marked successors \(Z\), since otherwise a free arc neighbors a marked one. Reversal gives the rectangle of marked predecessors and free successors. We use \(D_0,E_0\) for the normalized sizes of the sampled sets \(D,E\) to avoid conflict with the degrees. Here
\[
 \kappa=5/18,\quad L=31/72,\quad S=10/9,\quad R=8/9 .
\]

Charge each arc \(vy\in A\) the amount \(\delta_y/a_y\), where \(\delta_y=(-h'_y)_+\). Write \(Q_v\) for the sum of these charges divided by \(r\). Thus \(\sum_vQ_v\le\sum_y\delta_y\). We prove that for typical pivots with \(q,d>0\) and \(h\ge-o(1)\),
\[
                         Q_v\ge h+.002                         \tag{5}
\]
Here and below, an assertion at \(h\ge-o(1)\) means along every sequence with \(\liminf h\ge0\). Apply the sampling lemma in advance on \(h\ge-.01\) with both sides nonempty. We can pass to subsequences on which all bounded scalar parameters converge and do calculations at their limits. This convention suppresses only vanishing errors.

Call a head \(y\in Z\) a sink for this count if \(p_y\le r^{-1/3}\). Write \(b\) for their normalized number. Their contribution to \(Q_v\) is at least \(b^2/2\) in the limit. Indeed \(a_y\le1\), \(\delta_y\ge1-a_y-p_y\), and among the sinks all but \(o(r^2)\) internal arcs are unmarked because \(d_y\le p_y\). For a remaining head, applying the one-sided variance calculation of (1) to the free successors in the reversed rectangle gives
\[
 p_y\ge L+\tfrac98 h'_y-o(1).
\]
Only the free side must grow for this inequality, since its within-group error is at most \(\kappa/(p_y r)\) in addition to rounding. Thus \(a_y\le1-L+\delta_y/8+o(1)\), and
\[
 \delta_y/a_y\ \ge\ \tfrac54(L-p_y)_+-o(1)
\]
since \((8/9)/(1-L+1/8)=32/25\). No division by a vanishing lower bound on \(a_y\) is used.

At our pivot, (3) applied to \(X,Z\) gives \(d,q\ge L+9h/8\). By (4), \(h\le g(S)-1<.053\). If \(b\ge1/3\), the sink bound already gives (5). Otherwise let \(J\) be the remaining heads lying in \(E\), of limiting size \(j=d-b\ge L+9h/8-b>.097\). Use the refined sampling lemma with \(P_y\) the free successors of \(y\). Indeed every such successor must be beaten by \(v\), since \(vy\in A\). Set
\[
 V=E\cap O(v),\quad l=|V|_r=d+o,\quad w=|W|_r,\quad y_0=S-s .
\]
Here \(o=l-d\ge0\) is a scalar at the limit, distinct from the asymptotic notation \(o(1)\). From (3), \(1\le s\le S\), \(D_0,E_0\le9/8-L-s/8\le1-L\). Thus \(2q>D_0\) and \(2l>E_0\). By (4)
\[
 w+\frac{(2q-D_0)^2}{D_0}+\frac{(2l-E_0)^2}{E_0}\le R,
 \qquad 0\le w\le R-(2-S)^2/S<.18.                          \tag{6}
\]
Apart from negligible incidences, free successors of \(J\) lie in \(V\cup W\), since \(D\to E\) with negligible error. Internal wins in \(J\) sum to \(j^2/2\) in normalized units. On \((V\setminus J)\cup W\), (2) for incoming rows bounds the deviation in wins from reference levels \(1/2,3/4\). Consequently
\[
 \limsup\frac1r\sum_{i\in J}p_i
 \le j(l/2+3w/4)+\sqrt{j E_0(5y_0/8)(o+b+w)}
 \le j(l/2+3w/4)+1.73 j y_0+.052(o+b+w).                   \tag{7}
\]
The last step uses \(E_0\le1-L\) and Young's inequality.

For transparency the required tangent calculation is given explicitly. Put \(\rho=.9,\ \sigma=2/S-1-1/(16\rho),\ \tau=2/S-1+1/(16\rho)\), \(f(t)=2t+t^2\). Use \((2q-D_0)^2/D_0\ge4\sigma q-f(\sigma)D_0\), and the analogous bound with \(\tau,l,E_0\). Since \(4\rho(\tau-\sigma)=1/2\), (6) gives
\[
\begin{split}
 L-l+d/2-\rho w
 &\ge L-\rho R+4\rho\sigma(1+h)+(4\rho\tau-1)o\\
 &\hspace{8mm}-\rho f(\sigma)s-\rho(f(\tau)-f(\sigma))E_0\\
 &\ge .015+2.63h+1.73 y_0+2o .
\end{split}                                                   \tag{8}
\]
In the last line substitute \(E_0\le S/2+y_0/8\). The constant is \(2039/129600\) before rounding down. Combining (7)–(8), dropping a nonnegative multiple of \(o\) and writing \(U=.015+2.63h+.15w\), gives
\[
 Q_v-h\ge b^2/2+\tfrac54[(L+9h/8-b)U-.052(b+w)]-h
 \ge\tfrac54[(L+9h/8)U-.052w]-\tfrac{25}{32}(U+.052)^2-h .
\]
The last expression is the minimum of the preceding quadratic over real \(b\). It is separately concave in \(h,w\). Its four corner values on \([0,.053]\times[0,.18]\) all exceed .003. This proves (5) with room for the limiting errors.

To finish, the subsequence argument gives a constant \(\xi>0\) such that for all sufficiently large indices (5) with margin .001 holds at every sampled typical pivot with \(d,q>0,\ h\ge-\xi\). Otherwise take increasingly late counterinstances with \(h\ge-1/i\). All positive pivots have both sides nonempty. Write \(P=\sum h_+\), \(M=\sum(-h)_+\) and use primes for the reverse sums. If \(t\) counts typical pivots with \(d,q>0,\ h\ge-\xi\), summing the charge bound (shrinking \(\xi\) below .0005) gives \(M'\ge P+.0005t-o(r)\). Reversal gives \(M\ge P'+.0005t'-o(r)\). Since \(P>M,\ P'>M'\), both \(t,t'\) are \(o(r)\), whence \(P,M=o(r)\).

Some reverse positive vertex has more incoming marked than outgoing neighbor arcs. One incoming marked arc forces at least \(\mu\) outgoing neighbors. Thus at least \(\mu\) distinct vertices have \(d>0\). All but \(o(r)\) of these have \(h\ge-\xi\) for any fixed small \(\xi\), so all but \(o(r)\) have \(q=0\) and \(d\ge1-\xi\). Such vertices receive no marked arcs. If there are \(k\) of them, their omitted outgoing arcs include all \(\binom k2\) internal arcs, forcing \(k\le1+2\xi r\), a contradiction. \(\square\)

## 4. Shadow coverage

### 4.1. The large-order bound

**Theorem 2.** Every sufficiently large regular tournament with \(\mu\ge .288r\) admits shadow coverage.

Take \(\kappa=.288,\ R=.848,\ S=1.0784\). Call a vertex \(\lambda\)-near if it has a nonempty rectangle as in §2 with \(H=x+z-1\ge-\lambda\). Call it deficient if some \(H>0\). Use \(\lambda=.011,\ \nu=.0001\). Choose one rectangle at each near vertex, maximizing \(H/x\) if deficient and otherwise maximizing \(H\). Apply (4). All limits below are along subsequences as in §3, with exceptional pivots counted separately.

For typical near vertices, \(g(s)\ge.989\), so \(s\ge1.0392\) and both support sizes are at least .4951 by (3). If there are typical \(\nu\)-near vertices, fix a reference \(D,E\) of maximum sampled \(s\) among them at each order. Write \(d,e\) for its normalized sizes and put \(\eta=.625(S-s)\). Then
\[
 s\ge1.0542,\quad \eta\le.015125,\quad
 d,e\ge.511975,\quad F_D+F_E\le\eta .
\]
These follow from \(g(s)\ge.9999\) and (1)–(3). Every typical deficient pivot has \(H\le g(s)-1\le .725(s-1.0544)\) by \(g(1.0544)<1\) and its derivative on this range. For **every** deficient pivot (3) on the original rectangle gives \(x\ge.451\) and maximum \(H\le.0784\) in the limit.

We bound the density of near pivots. Compare any typical near support \(D',E'\) to the reference. The cross-intersection \(D\cap E'\) has negligible size. Otherwise its rows beat \(E\) and lose to \(D'\) up to negligible errors, forcing \(E\cap D'\) negligible. Their normalized variance is then at most \((2-e-d')/4<.288\), impossible. The same proof interchanges the two supports. Since \(s+s'>2\), at least one same-side intersection has positive limiting size. If it is \(D\cap D'\), its rows beat \(E\cup E'\) of normalized size \(u\), with negligible exceptions. On the remaining \(2-u\) columns the mean wins total \(1-u\), so Cauchy bounds variance by \((1-u)/(2-u)\). Hence \(u\le.596\), forcing positive intersection also on the \(E\) side. Reversing the calculation gives both union sizes at most .596. In particular \(|D\setminus D'|_r,|E\setminus E'|_r\le.101\).

Almost every column in \(D'\setminus D\) is outside \(E\) and has \(p_E\ge1-.101/e-o(1)\) because \(D'\to E'\) with negligible errors. The symmetric statement holds on \(E'\setminus E\). Each costs at least \(.55^2\) in the unnormalized sum of squared reference errors, since \(.75-.101/.511975>.55\). Therefore
\[
 |D'\setminus D|_r+|E'\setminus E|_r\le\eta/.55^2
\]
in the limit. The actual pivot \(v\) has \(X\to v\to Z\) with \(X,Z\) inside \(D',E'\) up to negligible deletions. Thus
\[
 d(1-p_D(v))+e(1-p_E(v))\le s-1+\lambda+\eta/.55^2\le.1152 .
\]
The last expression before the bound decreases with \(s\). For deficient pivots replace \(\lambda\) by zero, giving .1042. Both means are at least .774, or .796 respectively. At least one reference level at this column is at most \(1/2\). Counting squared errors shows the normalized numbers \(P,P_0\) of near and deficient pivots satisfy
\[
 P\le\eta/.274^2,\qquad P_0\le\eta/.296^2 .                 \tag{9}
\]
These bounds are uniform up to \(o(1)\), since any sequence of offending support pairs has a subsequence with all scalar sizes and intersections converging. The exceptional \(o(r)\) pivots add zero in the limit.

Use as donors all vertices outside the near set. At a deficient pivot \(v\) set \(\delta_v=\max H/x\) over deficient rectangles. Fractional Hall gives a partial matching covering every row at least \(1-\delta_v\), since the largest possible \(Z\) for \(X\) is the complement of its neighborhood. Augment to maximum total without decreasing row sums, by clearing denominators and augmenting in the flow network. The total deficit is \(r\max H\) by the minimum cut. Other non-donors use perfect matchings.

For each remaining row deficit on \(xv\), divide it equally over donors \(y\in C_{xv}\), placing these amounts at \(P^{(y)}_{vx}\). At least \((.288-P-o(1))r\) choices exist. Each donor row has usage at most \(.0784/(.288-P)+o(1)<1\). Each donor column has usage at most
\[
 \frac{P_0(.725/.45)(.024-1.6\eta)_+}{.288-P}+o(1)<.011.
\]
Here typical \(\delta_v\) use the maximum sampled \(s\), exceptional ones are at most one. If \(\eta>.015\), there are no typical deficient pivots in the limit since \(g(s)<1\), so the column bound is zero in the limit. For \(0\le\eta\le.015\) substitute (9). The quadratic
\[
 .011\cdot.45\cdot.296^2(.288-\eta/.274^2)-.725\eta(.024-1.6\eta)
\]
has positive leading coefficient and negative discriminant. At a donor fill all remaining rows by fractional Hall. If a nonempty row set has nonempty complementary columns, the neighborhood exceeds it by more than \(.011r\), enough for all column losses. For a full neighborhood compare the equal total residual capacities on the two sides.

If no typical \(\nu\)-near pivot exists along a subsequence, exclude just the \(\nu\)-near set as non-donors. It has size \(o(r)\), so the same argument gives column usage \(o(1)<\nu\) and row usage below one. This completes both cases and proves coverage. \(\square\)

### 4.2. Every finite order

**Theorem 3.** Shadow coverage holds for every regular tournament with
\[
        \mu\ge\min(623r/2000,\ 153r/500+1).
\]
This finite proof includes two bounded integer checks implemented in the companion script. Here \(x,z,h,b,w,s\) are **counts** until explicitly rescaled.

First recall the local bound. A Hall failure gives \(X\to Z\) as above, shrinkable to \(x+z=r+1\), and we may reverse to have \(x\le z\). Each row in \(X\) beats \(v,Z\), leaving \(x(x-3)/2\) wins outside \(X,Z,\{v\}\) in total. Thus \(x\ge3\). Counting row distances by columns and using Cauchy on the \(r-1\) remaining columns gives
\[
 \mu\le F=\frac{x}{x-1}\left(\frac x4+\frac{x-3}2-\frac{(x-3)^2}{4(r-1)}\right).
\]
Writing \(t=x-3,\ j=r-2x+1\), the difference \((5r+1)/16-F\) times \(16(x-1)(r-1)\) equals
\((5t+10)j^2+(8t^2+38t+56)j+24t+64>0\).
If \(16\mu\ge5r\), integrality thus requires equality and \(r\) even. Then \(j\ge1\) and the polynomial exceeds \((t+2)(2t+4+j)=(x-1)(r-1)\) by direct expansion in \(t,j-1\). This excludes equality. Perfect matchings at all pivots suffice.

Otherwise start each allowed entry at \(4/(7r)\). Each arc already receives \(8c_e/(7r)\) from direct and shadow entries. Require residual direct row loads \((1-8c_e/(7r))_+\) and use column capacities \(1-4c_f/(7r)\). These row targets fit the residual row capacities. For fractional Hall it suffices to test sets \(X\) of positive-demand rows. If the neighborhood is full, total residual row capacity equals total residual column capacity. Otherwise write \(Y=N_{B_v}(X), Z=O(v)\setminus Y,\ h=x+z-r,\ b=r-z,\ w=r-x,\ s=b+w\). Write \(C_X=\sum_{i\in X}c_{iv}\), \(C_Z=\sum_{i\in Z}c_{vi}\). Each side's full sum is \(r(r+1)/2\), by regularity and counting wins within one neighborhood. Hall becomes
\[
                    4(2C_X+C_Z)\ge 2r(r+1)+7rh.              \tag{10}
\]
For a proposed integer minimum \(M\), \(1\le x,z\le r-M\). Put
\[
 P=x(x-2h-1)/2,\quad
 V=s\{x\lfloor x^2/4\rfloor+xP-Mx(x-1)\}-P^2.
\]
There are \(P\) wins from \(X\) to \(Y\cup(I(v)\setminus X)\), with \(xb-C_X\) on \(Y\). Summing \(d_i(x-d_i)\) over columns of win counts \(d_i\), bounding internal columns by \(\lfloor x^2/4\rfloor\) each, and using Cauchy separately on the two remaining groups gives
\[
 [s(xb-C_X)-bP]^2\le bwV.
\]
Thus negative \(P,V\) are impossible and
\(C_X\ge\max(xM,x(x+1)/2,xb-\lfloor(bP+\sqrt{bwV})/s\rfloor)\), the middle bound using \(xb-P\). Swap \(x,z\) for \(C_Z\). For \(r<320\) the script substitutes the ceiling of the stated minimum and checks (10) on every remaining size pair.

For \(r\ge320\), put \(A=x/r,\ B=z/r,\ t=1/r,\ k=\mu/r,\ K=.306,\ s'=2-A-B,\ b'=1-B,\ w'=1-A\). Here \(K+t\le k<5/16\). In normalized units the same variance calculation gives
\[
 p=(A/2-(A+B-1)-t/2)/s',\quad
 \Delta=A/4+s'p(1-p)-k(1-t/A)\ge0,\quad
 C_X/r^2\ge A[b'(1-p)-\sqrt{b'w'\Delta/s'}].
\]
This is the preceding squared inequality with the internal floor relaxed. The tangent \(p(1-p)\le1/16+p/2\) gives
\[
 \Delta\le(10-A-9B)/16-K+\max(0,5/(16A)-5/4)/320,\qquad
 1-p\ge(2-A)/(2s').
\]
On a rectangular box the first upper bound decreases in each argument, the second lower bound increases, and \(b'w'/(b'+w')\) increases in both factors. The verifier subdivides the unit square dyadically. It drops boxes outside \(A,B\le1-K\), uses \(C_X/r^2\ge KA\) and the displayed bounds at conservative endpoints, and checks (10) divided by \(r^2\) at the upper right for the right side with \(t=1/320\). A negative upper bound for \(\Delta\) excludes a box. An explicit depth limit causes failure if any box remains unproved. All operations round outwards with integers. This finishes the finite check. \(\square\)

## 5. The averaged LP without regularity

Let \(B\) be the arc-by-triangle incidence matrix, \(D=BB^\top,\ c=B\mathbf1\). Maximize \(2\sum x_e\) for \(0\le x\le1\) with incoming and outgoing mass equal at each vertex. The averaged condition is \(Dx\le c\), the pointwise one \(B^\top x\le\mathbf1\). For binary \(x\) the two conditions coincide, since a marked arc uses its entire diagonal allowance and cannot meet another mark in a triangle. Pointwise always implies averaged. For the latter, symmetric multiplication and balance give the upper bound
\[
 J(w,\theta)=\sum c_e w_e+\sum_{uv}(2+\theta_u-\theta_v-(Dw)_{uv})_+,\qquad w\ge0.
\]
Taking the minimum is exact by finite LP duality. For pointwise use triangle weights \(z\), replacing \(Dw\) by \(Bz\) and the linear term by \(\sum z\).

**Theorem 4.** For all sufficiently large \(n\), every tournament with
\(\mu\ge24999n/200000\) satisfies \(2\sum x_e\le m\) in the averaged LP.

### 5.1. A finite spectral test

Let \(K\) have entries \(+1\) on arcs, \(-1\) on reverse arcs and zero diagonal. Put \(s=K\mathbf1,\ G=KK^\top/n\). Use matrix inner product \(\langle U,V\rangle=n^{-2}\sum U_{ij}V_{ij}\) and its associated norm. Put \(Y_{ij}=2x_e-1\) on both orientations of each pair, diagonal zero. A violation implies
\[
              \langle Y,G\rangle>(1-1/n^2)/3+\|s\|_2^2/n^3 .       \tag{11}
\]
Indeed \(nG_{uv}=n-4c_e-(s_u-s_v)\) on \(u\to v\). Sum \(Dx\le c\) to get \(3\sum c_e x_e\le\sum c_e\). Use balance, \(\sum_{uv}(s_u-s_v)=\|s\|_2^2\) over arcs and \(2n\sum_{uv}G_{uv}=\|s\|_2^2-n(n-1)\), then substitute \(\sum x>m/2\). In particular the mean absolute entry of \(G\) bounded by the right side suffices at any order.

Decompose the real skew matrix \(K\) into orthogonal two-dimensional rotation planes, using the real spectral theorem on \(-K^2\) and pairing a unit vector with its normalized image. Write \(G=\sum_i G_i\), each \(G_i\) a scalar times a rank-two orthogonal projection, with \(T_i=\operatorname{tr}(G_i)/n\) in decreasing order. Then \(\sum T_i=(n-1)/n,\ \|G_i\|=T_i/\sqrt2\), and the corresponding piece of \(K\) has operator norm \(n\sqrt{T_i/2}\).

We need the sharp elementary estimate
\[
             \langle Y,G_i\rangle\le n^{-2}\sum |(G_i)_{ab}|
                                      \le 2T_i/3.                \tag{12}
\]
Write \(G_i\) as the Gram matrix of plane vectors \(r_a(\cos t_a,\sin t_a)\), so \(\sum r_a^2=nT_i\) and \(\sum r_a^2 e^{2\mathrm i t_a}=0\) by equal eigenvalues. For \(u=|\cos t|\),
\[
 u\le(2+11u^2-4u^4)/9
   =2/3+(7/18)\cos(2t)-(1/18)\cos(4t)
\]
since the difference is \((1-u)(2u-1)^2(u+2)/9\). Multiply by \(r_a r_b\) and sum at \(t=t_a-t_b\). The last harmonic has nonpositive contribution. Orthogonality of the vectors \((r_a)\) and \((r_a e^{2\mathrm i t_a})\) gives
\((\sum r_a)^2+|\sum r_a e^{2\mathrm i t_a}|^2\le n\sum r_a^2\) by Bessel. This proves (12).

### 5.2. Controlling the spectral mass and excluding equality

Suppose violations exist for unbounded orders. Retain all planes with \(\sqrt{T_i/2}\ge10^{-6}\), writing \(T\) for the sum of retained \(T_i\). The omitted \(G\) has norm at most \(10^{-6}\) by summing \(T_i^2/2\). The number of retained planes is bounded independently of \(n\).

We claim \(T\le.500021\) eventually, with all but \(o(n)\) retained Gram diagonal entries at most .500021. Indeed, project the rows of \(K/\sqrt n\) onto the retained planes. Their Gram matrix is the retained part of \(G\). Group the vertices by \(s_v/n\) in fixed intervals of length \(10^{-7}\), then by cells of diameter \(10^{-7}\) in the projected unit ball of bounded dimension. Within one cell different original rows have inner product at most \(1-4\mu/n+10^{-7}\le.5000201\). The squared norm of their mean is at most this plus the reciprocal of the cell size. The projected rows are within \(10^{-7}\) of the projected mean. Thus apart from a bounded number of rows the squared norms are at most .5000205, proving both claims by averaging.

For large \(n\), (11) gives retained inner product at least .333332. Cauchy implies \(T_1\ge2(.333332)^2/.500021>.44\). By (12) the **total** gap from \(2T/3\) is at most .000016. Hence \(\langle Y,G_1\rangle/T_1>.6666\). Projecting \(Y\) orthogonally off \(G_1\) leaves norm at most \(\sqrt{1-2(.6666)^2}\). Its inner product with the remaining retained planes is bounded by this times \((T-T_1)/\sqrt2\), hence by \(.24(T-T_1)\). Therefore
\[
 T-T_1<.00004,\quad T_1>.4999,\qquad
                  \|K-K_1\|_{\rm op}<.0045n,                  \tag{13}
\]
using also \(T\ge(3/2).333332\). Here \(K_1\) is the first plane piece. This is where the pairing of eigenvalues matters.

Write \(G_1\) as the Gram matrix of \(u_i\in\mathbb R^2\). All but \(o(n)\) satisfy \(\|u_i\|^2\le.501\), and by (13) more than \(8n/9\) lie between .45 and .501 in squared norm. Some angular sector of width \(\pi/4\) contains a set \(U\) of \(b\ge n/9\) such vertices. Each internal pair has \(G_1(i,j)>.30\). If \(M=\sum_{e\ {\rm internal}}(1-x_e)\), the gap in (12) on the first plane alone is at least \(4(.30)M/n^2\). Thus \(M\le.000016n^2/1.2\).

On the other hand, \(K_1(i,j)=\pm\det(u_i,u_j)/\sqrt{T_1/2}\) with one global sign. With \(\bar u\) the mean over \(U\), the root mean square of \(\det(u_i,\bar u)\) is at most \(.501\pi/8\). Indeed these determinants have mean zero and range at most \(.501\pi/4\) by bounding the two sines on opposite sides of the mean direction by the corresponding angles. Variance is at most range squared divided by four. Applying (13) to \(\mathbf1_U\) shows that the root mean square of the internal signed scores divided by \(b\) is at most
\[
             \frac{.501\pi}{8\sqrt{.4999/2}}+9(.0045)<.5 .
\]
For internal signed scores \(s'_i\) the number of triangles equals \((b^3-b-3\sum(s'_i)^2)/24\), by subtracting the transitive triples counted at their sources. This exceeds \(b^3/100\) for large \(b\). Sum the off-diagonal parts of \(Dx\le c\) over internal arcs. Each internal triangle contributes twice its sum of \(x\), while the available right side is at most \(nM\). Hence \(6b^3/100\le(n+2b)M\), giving \(M\ge2n^2/(100\cdot9^3)\), a contradiction. This proves Theorem 4. The size bound implicit in the projection partition is very large. No small-order cutoff is inferred. \(\square\)

## 6. A finite two-sided perturbation theorem

**Theorem 5.** On the rotation of order \(2r+1\), reverse a set \(U\) of arcs of clockwise lengths \(1,\ldots,j\), \(j\ge1\), and a set \(F\) of lengths \(r-k,\ldots,r\), \(k\ge0\). Let \(K=j+k\), and let \(\delta_a\) be incoming minus outgoing degree in the **original** short arcs selected for reversal. Suppose
\[
 r\ge29000K^3,\qquad
 \delta_a-\delta_b\le s\quad\text{for each }ab\in F
                   \text{ of original length }r-s .            \tag{14}
\]
Then the averaged LP bound holds. If \(F\) is empty one can take \(r\ge7600j^2\), with no condition on \(U\). If \(U\) balances, (14) allows every \(F\). For instance, any tiling of a turn by lengths in \(1,\ldots,j\) gives a balanced cycle of short arcs, with no translation invariance required.

### 6.1. Leakage and the cost of a far pair

Use nonnegative weights on unordered pairs read in final directions, with incident sum two at each vertex. Write \(R_a,B_a\) for their outgoing and incoming totals and take \(\theta_a=(B_a-R_a)/2\). Define
\[
 L_{uv}=\sum_{z\in O(u)\cap O(v)}w_{vz}
       +\sum_{z\in I(u)\cap I(v)}w_{zu}.
\]
Then \(L_e\le4\), \(Dw=cw+R_v+B_u-L_{uv}\) on \(uv\) and \(2+\theta_u-\theta_v=R_v+B_u\). Summing the residuals gives U3's identity
\[
 J=\sum_e w_e(n-2-\tau_e)-\sum_e\min(c_e w_e,L_e),           \tag{15}
\]
because each weight contributes to the other short side's \(L\) in each transitive triple where it is a short side.

Index \(v_i=ir\bmod n\) and \(g_{i,s}=\{v_i,v_{i+2s+1}\}\) for \(0\le s\le K\), writing \(H_i=g_{i,0}\). Let \(\mathcal S\) consist of all these pairs of original length \(r-s\). Every \(c_e\) on \(\mathcal S\) is at least \(D_*=r-3K-3\). Its reference count with only its own direction fixed is \(r-s\) or \(r-s-1\), and at either endpoint at most \(K+1\) links of a required original direction can be lost.

First imagine subtracting **all** \(L_e\) on \(\mathcal S\), with weights supported there. After subtracting the budget \(m=nr\) (total weight \(n\)), the coefficient of a pair \(g_{i,s}\) originally \(a\to b\) becomes
\[
 \begin{cases}
 s-\delta_a+\delta_b,&\text{unchanged},\\
 -s-1+\delta_a-\delta_b,&\text{reversed}.
 \end{cases}                                                   \tag{16}
\]
To check this, for the final arc \(u\to v\) count a saving for an intermediate vertex of a forward two-path or for another \(\mathcal S\) pair forming the two short sides with this arc. The \(\mathcal S\)-neighbors of the two endpoints are disjoint, since two far steps place a vertex within \(2K+1\) of the start. At a third vertex \(z\) paired to \(u\) in \(\mathcal S\) there is a saving exactly when \(z\to v\), independently of the far link's direction. At a vertex paired to \(v\) the criterion is \(u\to z\). Else the criterion is the forward path. Thus other far flips have no effect. Set \(a=0,b=r-s\). The far neighbors of \(a\) are the interval \([r-K,r+K+1]\). For the unchanged pair those beating \(b\) precede it and are beaten by \(a\), hence are already forward intermediates. Reflection \(z\mapsto b-z\) gives the other endpoint. Without short changes the saving is therefore \(r-s-1\). For the reversed pair, at a far neighbor of \(a\) the criterion \(b\to z\) adds the \(s\) vertices \(b<z\le r\) to the forward paths. Reflection adds another \(s\) at the other endpoint. The reference saving is then \((r-s)+2s=r+s\), giving \(-s-1\) in (16). For short changes near \(a\), write \(z=a\pm h,\ 1\le h\le j\). In the unchanged case \(a-h\) is a far neighbor of \(b\), and \(a+h\) is one if \(s+h\le K\), otherwise it already beats \(b\). Thus the saving changes by the change of the indicator \(a\to z\). In the reversed case \(s\le k\), so all these vertices are far neighbors of \(b\). Reflection gives the other endpoint's contribution. The net change in savings is the short outdegree change at the final tail minus that at the final head, proving (16).

### 6.2. Corrections and missing leakage

In \(H\)-indexing abbreviate \(\delta_{v_i}\) to \(\delta_i\), set \(V=\sum_i(\delta_i-\delta_{i+1})_+\), and \(t=4/D_*\). An operation of size \(b\) on \(g_{i,s}\), \(s\ge1\), adds \(b\) there and \((-1)^{h+1}b\) on \(H_{i+h}\) for \(0\le h\le2s\). All incident totals are preserved by cancellation. Start with unit \(H\) weights.

* Perform an operation of size \(1/8\) on \(g_{i,1}\) whenever \(\delta_{i+1}>\delta_{i+2}\).
* On every flipped non-\(H\) far pair perform an operation of size \(b_s=1/[24K(s+1)]\).
* Let \(\mathcal M\) consist of all \(H\)'s and all pairs just targeted. Let \(\mathcal Z\) contain the non-\(H\) pairs in \(\mathcal M\) and every non-\(H\) pair in \(\mathcal S\) forming the two short sides of a transitive triple with a member of \(\mathcal M\). Perform a size \(t\) operation on each pair in \(\mathcal Z\).

Each \(H\) retains at least \(1-3/8-1/12-tK(K+2)\ge1/2\), by counting \(2s+1\) operation intervals of index \(s\) through it. All supported pairs have \(c_e w_e\ge4\). Writing \(f_0,f_1\) for the numbers of flipped \(H\)'s and other far pairs, \(f=f_0+f_1\),
\[
                 |\mathcal Z|\le V+8|U|+7K f .                \tag{17}
\]
Originally two far arcs cannot both be short sides, since their lengths would sum strictly between \(r\) and \(n\). For two unchanged pairs the third link must therefore have been flipped in \(U\), since the third length is at most \(2K+1\) in one direction. Each such chord meets at most four \(H\) pairs and four index-one pairs. A flipped far pair meets at most \(4K+2\) other far pairs and may itself need inclusion. This proves (17). The leakage omitted by actually using (15) instead of full subtraction on \(\mathcal S\) is at most \((4K+2)t|\mathcal Z|\), since only supported pairs outside \(\mathcal M\) can contribute to an unsupported pair.

Evaluate (16) first using unchanged coefficients everywhere. The unit \(H\) cost telescopes. The cost per unit operation is
\[
       s-2\sum_{h=0}^{s-1}(\delta_{i+2h+1}-\delta_{i+2h+2}).
\]
The first operations save at least \(V/8\) by integrality. The \(t\) operations cost at most \(t[K|\mathcal Z|+K(K+1)V]\), since each adjacent difference occurs at most \(s\) times per index \(s\), and the two variations agree around the circle. For a flip, the coefficient change in (16) is at most \(-1\) by (14). Count this on the final \(H\) masses and on the \(b_s\) portion only of flipped non-\(H\) pairs. The resulting cost per unit of the \(b_s\) operations is
\[
       -s-1+2\sum_{h=0}^{s}(\delta_{i+2h}-\delta_{i+2h+1}).
\]
Summing the errors costs at most \(V/12\), since each difference occurs at most \(s+1\) times for that index. Hence
\[
 J-m\le t[(5K+2)|\mathcal Z|+K(K+1)V]-V/24-f_0/2-f_1/(24K).
                                                                    \tag{18}
\]

### 6.3. Recovering short triangle savings

Let \(N\) count original two-paths in \(U\) whose shortcut is not in \(U\). The two reversed links give a triangle with that shortcut. We use
\[
                         |U|\le4jV+4N .                        \tag{19}
\]
For a vertex \(x\) let \(p_x,q_x\) be its in- and outdegrees in \(U\). With \(x\) in \(H\)-indexing put \(M_x=\sum_{h=1}^{2j}(\delta_{x-h}-\delta_{x-h+1})_+\), so \(\sum M_x=2jV\). A short step of length \(h\) moves by \(-2h\) in this indexing. Thus \(\delta_y-\delta_x\le M_x\) on each \(xy\in U\). For such an arc, \(p_y\ge p_x+1-m_{xy}\), where \(m_{xy}\) counts paths \(z\to x\to y\) in \(U\) missing the shortcut. Also \(\sum_{xy\in U}q_y\le\binom{q_x}2+N_x\) for fixed \(x\), where \(N_x\) counts missing shortcuts from \(x\), by counting arcs among its successors. Subtracting gives
\[
 q_x M_x\ge\sum_{y:xy\in U}(\delta_y-\delta_x)
           \ge q_x(q_x+3)/2-N_x-\sum_{y:xy\in U}m_{xy}.
\]
Divide for \(q_x>0\), sum and bound each total error by \(N\). This proves (19).

Call a reversed short arc \(d\to a\) clean if the original four links \(a\to a+r,\ d-r\to d,\ d\to a+r,\ d-r\to a\) were unchanged. Its residual in the dual is \(L_{da}\ge1\) from the two \(H\) weights. At most \(2j f_0+2f_1\) short arcs fail this test, since for a non-\(H\) far change its length fixes the short length. Each short arc occurs in at most \(2j\) counted paths. Keeping \(\theta\) fixed, add \(u=1/(128K^2)\) to every clean reversed short arc. Its \(c_e\le j-1+2(K+1)\le3K+1\) by counting possible changes to the reference reversed count. No triangle has three reversed short arcs, since three positive short lengths cannot wrap around. Thus extra coverage at each such arc is at most \(2c_e u\le1\). Its own diagonal contribution offsets its linear cost exactly. Each counted path with both links clean saves at least another \(u\) by off-diagonal coverage, and no other residual increases.

Substitution of (17), (19) in (18) now gives
\[
 J-m\le t[224K N+233K^2 V+49K^2 f]-V/24-N/(128K^2)
                              -15 f_0/32-f_1/(96K).
\]
For the claimed cubic constant we can instead use the following tighter bound on the \(N\) coefficient. With \(p_x,q_x\) as above, paths with a shortcut in \(U\) inject into unordered pairs of outgoing arcs at the start and also into unordered pairs of incoming arcs at the end. Subtracting the average of these bounds from \(\sum p_xq_x\) gives \(N\ge |U|-\sum\delta_x^2/2\), since \(p_x^2+q_x^2\ge p_x+q_x\). Further
\[
 \sum\delta_x^2=\sum_{ab\in U}(\delta_b-\delta_a)\le j(j+1)V
\]
by telescoping the backward intervals of lengths \(2h\) for \(1\le h\le j\). This gives the alternative upper bound with the bracket replaced by \(56K N+65K^3 V+49K^2 f\). Now \(D_*\ge28672K^3\) suffices term by term. When \(F=\varnothing\) there are no \(b_s\) operations, all short reversals are clean and one may use \(u=1/(8j)\). The bound using (19) becomes \(t[224jN+233j^2V]-V/8-N/(8j)\le0\) for \(D_*\ge7456j^2\), as asserted. \(\square\)

## 7. Sparse exceptions, substitution and layering

The sampling and spectral arguments have versions with no growing lower bound on the **minimum** count. Here a sparse exception condition refers to a sequence of tournaments of unbounded order. Each conclusion holds eventually along that sequence.

**Theorem 6.**

1. Theorem 4 still holds if all but \(o(n^2)\) pairs satisfy its count hypothesis. In fact there are absolute constants \(\epsilon,\gamma>0\) and \(n_0\) such that at most \(\epsilon n^2\) exceptions and \(n\ge n_0\) imply \(2\sum x_e\le m-\gamma n^2\).
2. For regular hosts suppose all but \(o(r^2)\) pairs have \(c_e\ge5r/18\). Suppose also that for some fixed \(\xi>0\), every \(B_v\) satisfies Hall **on both sides for sets of size at most \(\xi r\)**. Then \(G_T\) has a fractional perfect matching. In particular the small-set hypothesis follows if the number of exceptional arcs in each incoming or outgoing star is at most \(\mu\). This permits \(\mu=1\).
3. For regular hosts suppose all but \(o(r^2)\) pairs have \(c_e\ge .288r\). Let \(F\) contain the exceptions, with maximum incident degree \(o(r)\). If the arcs in \(F\) admit a shadow certificate using only triangles entirely in \(F\), then the entire tournament admits one. In particular one may take an arc-disjoint union of directed triangles of maximum incident degree \(o(r)\) as \(F\).

**Proof.** For part 1 the only use of the minimum was to bound the mean row norm in each fixed projection cell of §5.2. For a cell of positive limiting proportion the exceptional ordered pairs contribute \(o(1)\) to that squared norm. Cells of vanishing proportion together contain \(o(n)\) rows, since the number of cells is bounded. Equivalently one may pass to a subsequence where their proportions converge, padding the dimensions with zeros. The rest of the proof applies even to \(2\sum x_e\ge m-o(n^2)\), since (11) then loses only \(o(1)\) and the later inequalities have strict numerical margins. If the strengthened conclusion failed, take \(\epsilon=\gamma=1/i,\ n_0=i\) successively to contradict this statement.

For parts 2 and 3, (1)–(3) persist for macroscopic sets. In (2) even a small subgroup causes only \(o(1)\) normalized error. Indeed if there are \(b_r=o(r^2)\) exceptional unordered pairs, a subgroup of size \(a\) loses at most \(2\kappa r\min(a,b_r/a)\) in the unscaled variance sum. For (4) fix the tolerance and partition the projection ball as before. For any test tuple, a cell of size \(a\) has the additional error \(O(b_r/a^2)\) in its squared mean bound. Thus at most \(O_\zeta(1+\sqrt{b_r})=o(r)\) bad rows occur per tuple. The same counting and slow diagonal choice work.

For part 2 put \(\kappa=5/18\). Every vertex has only \(o(r)\) incident arcs with \(c_e<\kappa r/3\), uniformly. Otherwise the row-distance triangle inequality gives a macroscopic set of neighbors with **all** mutual pairs exceptional. In a putative obstruction any positive \(h\) with \(d,q>0\) has both sides larger than \(\xi\), by small-set Hall. The same holds in reverse. Apply the sampled proof of (5) only on \(d,q\ge c_0\), for a fixed \(0<c_0<\min(\xi,\kappa/10)\). This includes every positive pivot. In the sink test replace \(r^{-1/3}\) by
\[
 \max(r^{-1/3},(b_r/r^2)^{1/4}).
\]
This still tends to zero, and on the non-sink side the error from exceptional pairs in the variance per row divided by \(r\) is \(o(1)\) uniformly. Thus the two charge sums again imply \(P,M,P',M'=o(r)\) and only \(o(r)\) typical near-zero pivots in the sampled range. A reverse positive vertex has at least \(\xi r\) marked predecessors. All but \(o(r)\) of these incident arcs have \(c_e\ge\kappa r/3\), forcing at their tails \(q\le1-\kappa/3\) and hence \(d\ge\kappa/3-o(1)\) apart from \(o(r)\) tails (use \(M=o(r)\)). The tails with \(q<c_0\) have \(a\le q<c_0\) and \(d\ge1-c_0-o(1)\) outside those exceptions. Among \(k\) such tails, at most \(kc_0r\) internal arcs are marked, and at most \(k(c_0+o(1))r\) are omitted. Hence \(k/r\le4c_0+o(1)\). Choose \(c_0<\xi/8\) as well. There are still macroscopically many tails in the sampled range with \(h\) tending to zero, a contradiction. For the star criterion, any set of size at most \(\kappa r\) either contains a nonexceptional row, or has size at most \(\mu\) and any one row suffices. This also works on the other side.

For part 3 first reserve the certificate on \(F\). At a pivot delete the rows and columns belonging to \(F\), keeping **all** links between the retained rows and columns, even if the closing arc belongs to \(F\). An additional shadow receipt on that closing arc is allowed. These bipartite graphs have side sizes between \((1-t)r\) and \(r\) for some \(t=o(1),\ t\ge1/r\), and minimum degree at least \((.288-t)r\). Empty rectangles are still exact. The following adjustment handles the unequal sides.

Set a direct target \(1-\sqrt t\) on each retained row. Choose near vertices, their sampled rectangles and donors as in §4.1, using the retained graphs, the original \(r\), and the same \(H=x+z-1\). At a non-donor the target deficiency of a row set with a full neighborhood is zero. For any other positive deficiency, both \(x,z\) are bounded below by minimum degree. Its normalized amount is at most \(H+t-x\sqrt t\le H\) for large \(r\). Hence only vertices with positive \(H\) can have deficits. As in §4.1 meet a uniform row floor reduced from the target by the maximum relative deficiency and then augment up to the target capacities. The total deficit divided by \(r\) is at most the maximum positive \(H\), and the deficit of each row is bounded by the maximum positive \(H/x\). These are precisely the bounds used in the packing argument. All the estimates there apply because its near rectangles still have both sizes bounded below.

Send these deficits through donor pivots on retained rows and columns as before. For every retained \(xv\), deletion excludes at most \(2tr\) choices of \(y\in C_{xv}\), by the incident-degree bound on \(F\) (increase \(t\) if needed). The strict donor margins therefore persist. Now place \(t^{1/4}/r\) on every retained corner at donors only. Each retained arc receives shadow at least \((.288-P-o(1))t^{1/4}>\sqrt t\) from this allocation alone, with \(P=o(1)\) in the second donor case. Its use of any row or column is \(o(1)\). The donor row usages are still below their targets and the strict column margins still give Hall for non-full neighborhoods. For a full neighborhood the total row target is at most the number of columns, and previous entries subtract equal amounts from the two totals. Fill the residual donor targets. This covers all retained arcs, including the intentionally omitted \(\sqrt t\). For an arc-disjoint union of directed triangles one gets the reserved certificate by placing one at every corner of each chosen triangle. \(\square\)

**Substitutions.** Suppose a quotient has order \(b\to\infty\), all but \(o(b^2)\) pairs have \(c_e\ge b/8\), and the sizes of arbitrary inner tournaments have maximum/minimum ratio at most \(25000/24999\). A cross arc over a good pair has at least \(b\min k_i/8\ge24999n/200000\) returns through other blocks. The exceptional cross pairs and internal pairs total \(o(n^2)\). Part 1 applies with **arbitrary internal divergences**. The inner blocks may be transitive, and the host minimum may be zero. For an equal-size substitution into a regular quotient, fractional perfect matchings of quotient and blocks lift by copying each quotient corner weight divided by the common block size to every corresponding triple of vertices, and using the inner matchings unchanged. The same formula lifts shadow matrices since rows, columns and coverage sum over the remaining coordinate. These last lifts require the indicated inner certificates.

**Integral consequence.** On any host satisfying the averaged bound, let \(R\) be any subset of arcs meeting each directed triangle at most once. The largest number of arcs in a balanced subset of \(R\) equals
\[
             \min_{h\in\mathbb Z^V}\sum_{uv\in R}(1+h_u-h_v)_+ .
\]
Indeed take a maximum balanced subset, with residual cost \(+1\) on unused forward arcs and \(-1\) on reversals of used arcs. No residual cycle has positive cost, since toggling would improve it. Maximum walk costs from a new zero-cost source give finite integer labels satisfying \(h_v\ge h_u+\mathrm{cost}(uv)\) on residual arcs. These realize equality by telescoping over the used arcs, and arbitrary labels give an upper bound by the same telescoping. The marking is feasible for the LP, so this minimum is at most \(m/2\).

For the connection to Eulerian girth, two consecutive marked arcs force their forward chord in the host, excluding cycles of length three or four in the marking. Conversely one can orient all two-step chords of an oriented graph of this girth consistently, since an opposite requirement would give a short closed walk. Complete the remaining pairs arbitrarily. A universal binary bound thus gives \(4|E|\le n(n-1)\) for all such Eulerian graphs. It also gives \(\sum p_i^2+4\sum_{ij\in E}p_i p_j\le1\) for probability weights with equal incoming and outgoing neighbor mass at every vertex. For rational weights proportional to integers \(a_i\), replace \(i\) by a block of \(4M a_i\) vertices, omitting zero blocks. Use complete joins for the given arcs and internal forward cyclic steps \(1,\ldots,M a_i-1\). Balance holds and no walk of at most four steps can wrap inside a block or project to a nonempty closed walk. Divide the binary bound by the squared order and let \(M\to\infty\). Rational approximation on the positive support follows by linear elimination in the rational balance equations. Uniform weights give the converse. The present host criteria only justify applying these arguments when the necessary completions meet the criteria.

### A finite bound from a nearly transitive order

**Theorem 7.** Delete \(k\) vertices and order the remaining \(t=n-k\ge3\) vertices. Let \(W\) be the sum of the lengths \(j-i\) of all backward arcs \(j\to i\) in that order. Every box-constrained balanced flow satisfies \(2\sum x\le m\) if
\[
 \frac{10W}{t^3}+\frac{7k}{4t}+\frac{k^2}{4t^2}\le\frac{47}{300}.
\]
In particular a feedback vertex set of size at most \(2n/25\) suffices, with no triangle constraints. This gives all orders for that class, since smaller remaining orders in the stated special case are transitive.

Take \(H=t/5\), potential \(i/H\) on retained vertices and \((t+1)/(2H)\) on deleted vertices. By balance, \(\sum x\) is bounded by the sum of positive parts of \(1+\theta_u-\theta_v\). The forward order contributes at most
\[
 \sum_{d=1}^{t-1}(t-d)(1-d/H)_+\le
 \int_{1/2}^{H}(t-u)(1-u/H)\,du
 \le 7t^2/75-t/2+3/4 .
\]
The integrand with the cutoff at \(H\) is convex, so the centered unit intervals give the first inequality. Each reversal costs at most \(2d/H\) extra. Cross arcs cost at most \(k(t+\lfloor t^2/4\rfloor/H)\) by summing absolute deviations from the midpoint. The deleted part costs at most \(\binom k2\). Subtract these upper bounds from \(n(n-1)/4\) to obtain at least
\(t^2(47/300-7k/(4t)-k^2/(4t^2)-10W/t^3)+(n-3)/4\).
For \(W=0,k/t\le2/23\) this is nonnegative. \(\square\)

## 8. Exact separations and search record

### 8.1. Three optima on six vertices

Use the following arc order, writing \(ij\) for \(i\to j\).
\[
 02,\ 03,\ 05,\ 10,\ 13,\ 15,\ 21,\ 32,\ 34,\ 35,\ 40,\ 41,\ 42,\ 52,\ 54 .
\]
The seven triangles in zero-based arc indices are
\((0,6,3),(1,8,10),(2,14,10),(4,7,6),(4,8,11),(5,13,6),(5,14,11)\).
The next table lists integer numerators with one common denominator per column. Prices in the last row are **negative** potentials in the convention of §5.

| Certificate | Averaged | Pointwise |
|---|---|---|
| Denominator | 28 | 11 |
| \(x\) | 0,18,2,13,13,0,15,0,3,28,7,11,3,12,18 | 0,7,1,5,5,0,6,0,1,11,3,4,1,5,7 |
| Arc or triangle multipliers respectively | 60,45,0,0,0,21,0,39,0,0,0,10,0,0,23 | 20,20,6,18,0,12,28 |
| \(-\theta\) | 33,29,−35,22,21,0 | 16,18,−10,14,12,0 |
| Primal and dual value | \(143/14\) | \(112/11\) |

For each column add the mass of each listed triangle to its three arcs and compare with the incidence counts for the averaged test, or compare the masses individually for the pointwise test. In the dual add the triangle price to its three arcs, using the sum of its incident multipliers as price in the averaged case. Summing the prices and positive residuals gives the indicated values. The binary optimum is zero. A nonempty balanced marking would contain a simple marked cycle of length at least five. Every vertex on it must have at least two outgoing and two incoming neighbors among the cycle vertices by the forced two-step chords. Vertex 2 has only one out-neighbor, so it cannot occur. In its absence vertex 1 has only one in-neighbor, leaving at most four vertices. For an independent check the verifier loops over \(1\le b<2^{15}\), discards any mask with two set bits in one of the seven triples, and counts masks with all six outgoing-minus-incoming differences zero. The count is zero. Thus even the **optima** are strictly different, all below \(m=15\).

### 8.2. Regular separation and a divergence cost

Use the regular \(T_{11}^{\rm noD}\) with groups \(0,X=(1,2,3),Z=(4,5,6),H=(7,8,9,10)\), both triples cyclic in order. Use \(X\to Z\to H\to X\), \(\{0\}\to Z\cup\{9,10\}\), and \(X\cup\{7,8\}\to\{0\}\). Inside \(H\) take \(8\to7,9\to10,7\to9,10\to7,9\to8,10\to8\). At 0 the rows \(X\) have only columns \(9,10\). The function **nod** in the verifier specifies an exact half-integral shadow family and matching primal and dual certificates with
\[
        \mathcal L_{\rm av}=808/19,\qquad
        \mathcal L_{\rm pt}=42,\qquad m=55 .
\]
Arcs are sorted lexicographically. Write each directed triangle in cyclic order starting at its least vertex and sort the resulting triples lexicographically. Each contributes its three cyclically rotated corners in sequence. The arrays specify all nonzero entries and check each row, column and arc separately. The difference \(10/19\) is present despite regularity and shadow coverage.

The gap also occurs at unbounded orders. If a quotient \(Q\) has vertex-transitive inner tournaments \(S_i\) of common order \(b\), each LP optimum equals
\[
                 b^2\mathcal L(Q)+\sum_i\mathcal L(S_i)
\]
for its own choice of constraints. Average a maximizer under the product of the inner automorphism groups. Cross entries become block constants. Internal divergence is constant on each block and sums to zero, so each block and the quotient balance separately. Triangles are internal or use three blocks, and the averaged cross constraints scale by \(b\). Conversely lift the quotient solution and join internal optima. Thus substituting equal rotations into this regular example amplifies the gap by \(b^2\).

For general blocks the exact interaction is via the divergence vector. With cross assignment \(z\), restrict each inner optimum to divergence equal to the negative cross divergence on that block, and maximize their sum plus the cross objective. This follows by splitting all triangle and box constraints as above. To see an actual optimization cost, split vertex zero of the five-vertex rotation into \(0\to1\), renumbering the other vertices \(2,3,4,5\) in order. The averaged optimum is \(12\), achieved with mass \(2/3\) on the new internal arc. Requiring balance inside each block forbids this arc and gives exactly \(32/3\). The two pairs of matching certificates are in **examples**. Thus the zero-divergence restriction loses \(4/3\) even on a round host. Neither this example nor the separation above violates the budget.

### 8.3. Search and verification limits

The deterministic exact search in **cyclic_sweep** covers every labeled cyclic step choice on \(\mathbb Z/(2r+1)\) for \(1\le r\le10\), up to global reversal (fix step 1). For each step \(a\) the reduced averaged constraint is
\[
       \sum_{b\in S:\,-a-b\in S}(x_a+x_b+x_{-a-b})
              \le |\{b\in S:-a-b\in S\}| .
\]
Translation averaging is exact for this LP and gives automatic balance. The verifier solves the resulting box LP by integer tableau pivots, and checks the final primal and dual directly. A separate augmenting-path search tests the local graph at zero, whose row and column steps \(a,b\) are compatible exactly when \(-a-b\in S\). Translation gives all pivots. Of 1,023 step choices, 46 attain the averaged budget and all 1,023 have local perfect matchings. These are counts of step choices, not isomorphism classes.

Exploratory numerical LP searches also used the rotations of orders 7, 9, 13 and 15 and the regular order-11 example. For each start I tried 40 proposals in each of three searches, single-arc and regular triangle reversals maximizing the averaged value, and triangle reversals minimizing the shadow dual value with \(\sum\pi=1\). I also screened equal transitive and mixed transitive/cyclic substitutions, \(P_L[B]\) with \(L=3,5\) and product order at most 35, and \(C_3[S,1,1]\) with \(S=P_7,P_9,T_{11}^{\rm noD}\). No violation surfaced. These numerical screens are discovery work only. No proof uses a numerical solver or a rounded inequality. The exact checker reproduces the stated certificates and finite counts, not these heuristic searches.

Run from the repository root.

~~~sh
/home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_w2_3_frontier3_global_fpm_and_lpcob/verify_astra_w2_3.py
~~~

The checker also verifies the numerical inequalities in §§3–6 and the feedback-set constants, the 526,694 remaining finite size pairs and 34,585 dyadic boxes in §4.2 (maximum depth 15), and both the direct dual and leakage formulas for two order-231 tests of §6. The short-only example gives \(m-J=5525/212\), the two-sided example \(1190433/13184\). These examples are below the sufficient size cutoffs and directly test the construction. The proofs of the asymptotic and parametric assertions are mathematical arguments above. The executable does not prove their universal quantifiers.

The final measured run of this script under the command above took 2.89 seconds with peak resident memory 22,960 KiB under a 650,000 KiB virtual-memory limit. It exited with code 0, emitted no warnings and left no bytecode cache.
