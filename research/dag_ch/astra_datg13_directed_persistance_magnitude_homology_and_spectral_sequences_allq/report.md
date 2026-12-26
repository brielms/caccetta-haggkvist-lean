# Directed magnitude homology at the first permitted return

**Directed Algebraic and Topological Graph Theory · Pillar 13**

*Interval circulants, substitution, persistence and weighted Caccetta–Häggkvist*

## Abstract

The first off-diagonal column of an oriented interval circulant \(I(n,d)\), \(n>2d\), occurs at its directed girth. Its size depends on the last distance sphere. Its contribution to the second page is always a single class in homological degree two. We compute the entire bigraded series, all later pages and the length barcode. The proof uses a linear resolution on the directed line and a first-order lift of the resolution after imposing the cyclic relation.

For a lexicographic substitution we give a tensor formula with a finite correction when a shortest path can leave a fiber and return to it. At the Caccetta–Häggkvist threshold, replacing each vertex of a tight interval by a tight cycle preserves the entire unlabelled magnitude series of the corresponding larger interval. Even the ranks on every page agree. Rooted homology separates them. Conversely, magnitude homology separates the arc-reversal pair whose path Hodge Laplacians agree in every degree.

Two results concern arbitrary integer cutoffs \(q\ge2\). Under uniqueness of two-step geodesics, a gap in just \(MH_{2,*}\) through \(q\) implies full diagonal concentration there and the weighted CH inequality. A second criterion tests the cone of arc cycles that already bound at scale \(q\). **Unrestricted ordinary and weighted CH remain open here.** The general results are paper proofs over \(\mathbb Q\). The [standalone verifier](verify_astra_datg13.py) provides independent finite calculations. No Lean verification or claim of priority is made.

### Main formulas

Write \(I(n,d)=C_n^{1,\ldots,d}\), \(n-1=ad+r\), \(0\le r<d\), \(b=d-r\), \(y=xt\), and \(P_X=\sum_{k,\ell}\dim MH_{k,\ell}(X)x^kt^\ell\).

| Invariant | Formula | Scope |
|---|---|---|
| \(P_{I(n,d)}/n\) | \(\displaystyle\frac{1+y}{1-(d-1)y-x^2t^{a+1}(b-r y)}\) | \(1\le d<n\) |
| Series of \(E^s\) | \(\displaystyle\frac{1+y}{1-x^2t^{a+1}}\) | \(n>2d,\ 2\le s\le a\) |
| Nonzero differentials after \(d^1\) | \(d^a\) of rank one from \((2m,m(a+1))\) for every \(m\ge1\) | \(n>2d\) |
| Series of \(E^{a+1}=E^\infty\) | \(1\) | \(n>2d\) |
| \(P_X\) for \(X=I(qu+1,u)[C_{q+1}]\) | \(P_{I(qD+1,D)}\), \(D=u(q+1)+1\) | \(u\ge1\) |
| \(\dim MH_{2,q+1}(z,z)\) | \(2\) on \(X\), \(1\) on the single interval | every root \(z\) |

We use **homological degree first, length second** throughout. In particular a page arrow of index \(s\) lowers the first coordinate by one and the second by \(s\).

## 1. The filtration and its two edges

Let \(D=(V,E)\) be finite, nonempty, simple and loopless. Write \(n=|V|\), \(A\) for outgoing adjacency, \(O(v)\) for the out-neighbors, \(\delta^+=\min_v|O(v)|\), and \(\rho\) for directed distance, with infinity for unreachable pairs. Directed girth \(g\) is infinite on a DAG. The hypothesis \(\mathrm{QFree}(q)\) means \(g>q\). For nonnegative weights set \(W=\sum_v w_v\). Our targets are
\[
 \min_v\{w_v+q w(O(v))\}\le W,\qquad n\ge q\delta^++1.               \tag{1}
\]
The second follows from the first by unit weights.

We use the graph magnitude of [Leinster](https://arxiv.org/abs/1401.4623), the categorification of [Hepworth and Willerton](https://arxiv.org/abs/1505.04125) and its [enriched version](https://arxiv.org/abs/1711.00802). For the filtered comparison see [Asao](https://arxiv.org/abs/2201.08047) and Hepworth and Roff on [reachability](https://arxiv.org/abs/2312.01378) and [bigraded path homology](https://arxiv.org/abs/2404.06689). Their directed-cycle computation is the \(d=1\) case below. Our algebraic approach is related to [Asao and Ivanov on derived functors](https://arxiv.org/abs/2402.14466) and [Ivanov and Mukoseev on diagonal digraphs](https://arxiv.org/abs/2405.04748). We give the resolutions needed here explicitly.

### 1.1. Length, endpoints and Euler characteristic

The normalized reachability chains \(RC_k\) have basis the words \(p=(v_0,\ldots,v_k)\) with successive entries distinct and
\[
 |p|_\rho=\sum_{j=1}^k\rho(v_{j-1},v_j)<\infty .
\]
Use alternating deletion, starting with sign \(+\), with adjacent repeats set to zero and \(\partial_0=0\). This is the normalized chain complex of the reachability preorder. The two faces separating a doubled letter cancel, so the quotient by degeneracies is legitimate. The triangle inequality preserves \(F_L=\langle p:|p|_\rho\le L\rangle\), with \(F_{-1}=0\). On
\[
 MC_{k,\ell}=(F_\ell/F_{\ell-1})_k
\]
only internal deletions survive, exactly when the two adjacent distances add to the merged distance. This defines \(\partial^{\rm mag}\) and \(MH_{k,\ell}=H_k(MC_{*,\ell})\). Both split over ordered endpoints \(v,w\). At \((0,0)\) the matrix of dimensions is the identity. Write \(\mathsf P_D(v,w)\) for the endpoint series, so \(P_D=\mathbf1^\top\mathsf P_D\mathbf1\).

With \(Z(t)_{vw}=t^{\rho(v,w)}\), \(t^\infty=0\), one has the matrix identity
\[
 \boxed{\ \mathsf P_D(-1,t)=Z(t)^{-1},\qquad
 \operatorname{Mag}(D;t)=P_D(-1,t).\ }                              \tag{2}
\]
Indeed \((Z-I)^k\) counts exactly the corresponding words by length. At length \(\ell\) only \(k\le\ell\) occur, so the geometric inverse is a finite Euler calculation in each coefficient. This recovers [Pillar 7, §§6–7](../astra_datg7_directed_ricci_curvature_and_magnitude_allq/report.md) and requires no analytic convergence.

### 1.2. Pages and persistence

The length filtration gives
\[
 E^0_{k,\ell}=MC_{k,\ell},\qquad E^1_{k,\ell}=MH_{k,\ell},\qquad
 d^s:E^s_{k,\ell}\longrightarrow E^s_{k-1,\ell-s},\qquad
 E^\infty_{k,\ell}=\operatorname{gr}_\ell H_k(RC).                   \tag{3}
\]
In degree \(k\) all lengths are at most \(k(n-1)\), which gives degreewise convergence. For strong \(D\), prepending a fixed vertex contracts the augmented reachability complex. Thus only \(H_0=\mathbb Q\) survives. For a general digraph the target need not be contractible.

Let \(A_k^{\rm walk}\) be the span of arc walks and \(\Omega_k=A_k^{\rm walk}\cap\partial^{-1}A_{k-1}^{\rm walk}\), with \(\Omega_0=RC_0\). At length \(k\) in degree \(k\) every step is an arc. Each forbidden regular face has one jump of distance two, hence is exactly a row of the length-preserving boundary. There is no incoming chain of degree \(k+1\). The remaining boundary of a kernel element is entirely of length \(k-1\), so
\[
 E^1_{k,k}=\Omega_k,\qquad d^1|_{\Omega}=\partial^{\rm GLMY},\qquad
 E^2_{k,k}=H_k^{\rm GLMY}.                                           \tag{4}
\]
This is the unreduced convention of [Pillar 1, §§1–4 and 9](../astra_datg1_glmy_path_homology_and_directed_hodge_allq/report.md). In particular ordinary path homology occupies one diagonal on page two. Later incoming arrows can kill it.

We also use the following elementary dictionary. In each degree order the basis by nondecreasing length and eliminate boundary columns from left to right, using the latest nonzero row as pivot. Each nonzero reduced column of length \(\ell\) in degree \(k\) with pivot length \(p\) contributes one rank to \(d^{\ell-p}_{k,\ell}\). If \(p<\ell\) it gives a persistence interval \([p,\ell)\) in \(H_{k-1}(F_L)\). A zero-length pair cancels on page zero. Indeed the changed source columns and the normalized reduced boundaries can be used as vectors of a filtered basis. Each boundary is a cycle with a distinct leading row, which must itself have reduced to zero in its own boundary matrix by \(\partial^2=0\). Complete these cycles by the remaining zero columns. This triangular basis splits the complex into pairs and singletons, where the assertions follow immediately. All changes in a given degree involve finitely many columns. This proves the dictionary also for our unbounded complex.

## 2. Interval circulants in all bidegrees

In \(I(n,d)\) the positive residue \(j<n\) has distance \(\lceil j/d\rceil\), by lifting to positive steps and taking as many full steps as possible. Similarly \(g=\lceil n/d\rceil=a+1\). The graph is \(q\)-free exactly when \(n>qd\).

**Theorem 2.1.** With the notation of the main formulas, put \(z=x^2t^{a+1}\), \(c=d-1\). Then
\[
 \boxed{\quad P_{I(n,d)}=n\,\frac{1+y}{1-cy-z(b-r y)}.\quad}          \tag{5}
\]
Each pair \(m,j\ge0\) contributes to bidegree \((2m+j,(a+1)m+j)\) with multiplicity
\[
 n\sum_{i=0}^{\min(j,m)}
 \binom mi b^{m-i}[d(b-1)]^i
 \left\{\binom ji c^{j-i}
 +\mathbf1_{j>i}\binom{j-1}i c^{j-1-i}\right\}.                       \tag{6}
\]
Omit the second term when \(j\le i\) and use \(0^0=1\). For \(a>1\) the bidegrees determine \(m,j\) uniquely. Every listed position occurs for \(d>1\). For \(d=1\) only \(j=0,1\) occur. When \(a=1\) the positions coincide along the diagonal and the series per vertex simplifies to \(1/(1-dy+r y^2)\).

In particular a tight interval \(n=qd+1\) has
\[
 \frac{P}{n}=\frac{1+y}{1-(d-1)y-dx^2t^{q+1}},\quad
 \frac{\operatorname{Mag}}n=\frac{1-t}{1+(d-1)t-dt^{q+1}}.             \tag{7}
\]
It is diagonal through length \(q\), and \(\dim MH_{2,q+1}=nd\). In general for \(a>1\) the first off-diagonal rank is \(nb\) at \((2,a+1)\). Evaluation of (5) at \(x=-1\) gives \(n/(1+d\sum_{i=1}^a t^i+r t^{a+1})\), as required by the distance spheres.

### 2.1. The algebra on the line

Use \(K=\mathbb Q\). Filter \(K[S]\) by degree at most \(Ld\) at level \(L\). Its associated graded algebra is
\[
 B=K\oplus\bigoplus_{j\ge1} z_0^j R,\qquad R=K[u]/(u^d).
\]
Here \(z_0\) has internal degree one, and \(z_0^j u^e\) represents the leading class of \(S^{jd-e}\), \(0\le e<d\). A deficit sum at least \(d\) lowers length and gives zero. Taking the quotient by \(S^n-1\) before passing to associated graded gives
\[
 A_* = B/I,\qquad
 I=z_0^{a+1}\langle 1,u,\ldots,u^{b-1}\rangle
       \ \oplus\!\!\bigoplus_{j\ge a+2}z_0^j R.                      \tag{8}
\]
Indeed \(1,S,\ldots,S^{n-1}\) are an adapted basis of the filtered quotient. A wrapped positive exponent loses at least one length unit. At a fixed starting vertex, successive positive residues of a word now identify \(MC\) with the reduced bar complex of \(A_*\) with trivial coefficients on both sides. Its internal merges multiply exactly on geodesic equality, with the bar signs. Consequently \(P/n\) counts \(\operatorname{Tor}^{A_*}(K,K)\) by degree and internal length. This is a one-start calculation, with all terminal vertices summed.

Write \(J=B_{>0}\), and let \(M\langle s\rangle\) raise internal degrees by \(s\). The cover \(B\langle1\rangle^d\to J\) sends \(e_i\) to \(z_0u^i\), \(0\le i<d\). Its kernel is \(J\langle1\rangle^{d-1}\). Indeed all constant coordinates vanish, and on positive coordinates \(a_0=-\sum_{i>0}u^i a_i\), with arbitrary remaining coordinates. Multiplication by \(u\) on \(J\) is \(B\)-linear. Iterating gives a minimal linear resolution, with Tor series
\[
 F=P^B_K=\frac{1+y}{1-cy}.
\]
Here \(P^B_M\) counts \(\operatorname{Tor}^B(M,K)\). The same argument for the \(b\) generators of \(I\) in (8) gives kernel \(J\langle a+1\rangle^{b-1}\), since the first generator fills all higher degrees by multiplication. Thus
\[
 P^B_I=t^{a+1}\bigl(1+(b-1)F\bigr),\qquad
 P_U=x P^B_I,\quad U=\operatorname{Tor}^B_{>0}(A_*,K).                \tag{9}
\]
Every \(U_i\) has internal length \(i+a\). We will use this single excess of length over degree twice.

### 2.2. A resolution of the cyclic quotient

Here are details of the multiplicative resolution used in the proof. Put \(V=B_1\), \(W_0=K\), \(W_1=V\) and let \(W_i\subset V^{\otimes i}\) be the intersection of the kernels of all adjacent multiplications. These are the cycles in bar degree and length \(i\), since different multiplication positions give disjoint degree patterns. They are closed under deconcatenation into \(W_j\otimes W_{i-j}\), by the same kernel equations, and under the signed shuffle product. For the latter, multiplications across shuffles of different words cancel in transposed pairs by commutativity, and the others come from the original cycles.

The complex \(B\otimes W\), with differential multiplying the first letter into the coefficient, resolves \(K\). Indeed it embeds into the one-sided free bar resolution, and after reduction modulo \(J\) induces an isomorphism on homology by the linear resolution just proved. Filtering by coefficient degree proves the same before reduction, since each internal length has a finite filtration. It is a differential graded algebra under coefficient multiplication and shuffle. The Leibniz rule groups shuffles by which word supplied the first letter. The ordinary free bar resolution used here is exact by the extra degeneracy inserting the coefficient as first bar entry after separating its constant term.

Suppose \(a\ge2\). Put \(C=A_*\otimes W\) with that differential. Its homology is \(K\oplus U\). Choose homogeneous cycle representatives \(\nu(v)\) linearly for \(v\in U\). Their coefficients belong to \((A_*)_a\). Every product of two representatives vanishes already on chains, since \(2a>a+1\). Let \(sU\) raise homological degree by one, retaining length. On the free \(A_*\)-module
\[
                   C\otimes T(sU)
\]
use the differential of \(C\) and, on a nonempty word, add
\[
 c'\otimes sv\,w\longmapsto (-1)^{|c'|}c'\nu(v)\otimes w .           \tag{10}
\]
Here and below \(|c'|\) means homological degree. The cycle and product identities give square zero. Filter by word count. After taking \(H(C)\), the next differential pairs \(1\otimes sv\,w\) with \(v\otimes w\), killing all but the empty unit. This proves exactness in positive degrees, with degree-zero homology \(K\). Every coefficient in the differential has positive degree, so the resolution is minimal. Its series is
\[
 \frac{F}{1-xP_U}=\frac{F}{1-x^2t^{a+1}(1+(b-1)F)},
\]
which simplifies to (5).

For \(a=1\) use deficit letters \(0,\ldots,d-1\). A nonzero product of two letters has the unique normal representative \((0,h)\) with \(b\le h<d\) their deficit sum. Replace every other pair by its normal representative or zero. A replacement with a nonzero changed output decreases lexicographic order, and no length-three word has two consecutive normal pairs since \(b\ge1\). The irreducible words give exactly the basis of (8). Filter the reduced bar at fixed length by the lexicographic order of concatenated normal words. At a fixed concatenation, cuts are compulsory at nonnormal pairs and optional at normal pairs. The graded differential erases precisely the optional cuts. If any cut is optional, toggling the first such cut by insertion when absent, with its deletion sign, contracts this complex. Otherwise one diagonal class remains. The resulting page is entirely in degree equal to length and cannot support another differential at fixed length. The counts of words avoiding all \(r\) normal pairs satisfy \(h_0=1,h_1=d,h_j=dh_{j-1}-r h_{j-2}\), since appending \(0\) is always legal for this avoidance problem. This proves the dense case.

Finally expand (5) as
\[
 \frac Pn=\sum_{m\ge0}z^m\frac{1+y}{1-cy}
      \left(b+\frac{d(b-1)y}{1-cy}\right)^m.
\]
The binomial theorem gives (6) and positivity gives the support. \(\square\)

## 3. From magnitude to reachability in every degree

**Theorem 3.1.** Assume \(a\ge2\) and put \(h=a+1\). For \(2\le s\le a\) the only nonzero groups are
\[
 E^s_{2m,mh}=K,\qquad E^s_{2m+1,mh+1}=K\qquad(m\ge0).                \tag{11}
\]
After \(d^1\) the only nonzero arrows are the isomorphisms
\[
 d^a:E^a_{2m,mh}\xrightarrow{\ \sim\ }E^a_{2m-1,(m-1)h+1}
                       \qquad(m\ge1).                                \tag{12}
\]
From \(E^{a+1}\) on, only \(K\) at \((0,0)\) remains. For \(n=qd+1\) the page in (12) is \(q\), including \(q=2\).

The issue is to compute \(d^1\) on *all* of (5). Knowing the diagonal and the abutment alone would leave many possible cancellations.

### 3.1. Removing translations

If two digraph maps \(f,g\) (allowed to collapse arcs) satisfy \(f(v)=g(v)\) or \(f(v)\to g(v)\) at every vertex, the usual prism
\[
 [v_0,\ldots,v_k]\longmapsto
 \sum_{j=0}^k(-1)^j[fv_0,\ldots,fv_j,gv_j,\ldots,gv_k]
\]
raises length by at most one. Its boundary anticommutator is \(g_*-f_*\). The part raising length by one anticommutes with the length-preserving differential. Taking the length-zero part of the anticommutator on magnitude homology therefore expresses \(g_*-f_*\) as a \(d^1\)-homotopy. The two maps agree from page two onward.

Apply this to the identity and translation by one. The averaging idempotent of the finite translation group acts as the identity on \(E^2\), so it suffices to compute the invariant subcomplex. Indeed this idempotent splits the filtered complex and hence every page. An orbit average is indexed by successive nonzero residues. Dropping the first or last step forgets that residue, and merging two steps adds their residues modulo \(n\), with a zero residue degenerate. This is the normalized two-sided bar of
\[
       \mathcal A=K[S]/(S^n-1)
\]
with both augmentations \(S\mapsto1\), filtered by total length of the letters. In normalized bars one can use \(S^j\bmod K1\) or its centered representative \(S^j-1\) in the augmentation ideal. Expanding the centered products yields the two end faces by telescoping. Make the triangular filtered coordinate change \(T=S-1\). The powers \(T,\ldots,T^{n-1}\) have the same adapted lengths \(\lceil j/d\rceil\), and the augmentation is now \(T\mapsto0\).

### 3.2. Two auxiliary complexes

Write \(\mathcal B=K[T]\) with the degree filtration of §2.1. Its associated graded is still \(B\), now using powers of \(T\). Inside the one-sided bar resolution over \(\mathcal B\) take \(\mathcal B\otimes W\) on the linear letters \(T,\ldots,T^d\). This is a filtered differential graded subalgebra. To see the differential assertion, the first face lands in \(\mathcal B\otimes W_{i-1}\) by deconcatenation. Among the internal products, exponents above \(d\) cancel by the defining equations of \(W_i\). The remaining terms are linear words in degree \(i-1\). Their forbidden products vanish by the square-zero identity of the internal bar differential, projecting onto each position of an exponent above \(d\). Thus they belong to \(W_{i-1}\). Shuffle closure was proved in §2.2. The associated graded is the free resolution there, so the filtered complex resolves \(K\) as well, by successively lowering the filtration of a cycle.

Consider the two base changes
\[
 \mathcal W=K\otimes_{\mathcal B}(\mathcal B\otimes W),\qquad
 \mathcal C=\mathcal A\otimes_{\mathcal B}(\mathcal B\otimes W).
\]
The first has only a length-one drop, called \(\alpha\). Its homology is \(\operatorname{Tor}^{K[T]}(K,K)\), given by the two-term resolution with map \(T\). Hence \(H(W,\alpha)\) consists of one copy of \(K\) at each of \((0,0),(1,1)\).

The second has associated graded \(C\) and first page \(K\oplus U\). Let \(\beta\) be its \(d^1\) on \(U\). There is no arrow of index one between \(U\) and the unit. All positive groups have excess \(a\), so a differential of index \(s>1\), lowering excess by \(s-1\), could only hit the unit. The augmentation to \(K\) splits off this unit. On the other hand
\(\mathcal A=K[T]/((1+T)^n-1)\) has a two-term free \(\mathcal B\)-resolution whose defining polynomial augments to zero. Therefore
\[
                      H(U,\beta)=K_{(1,a+1)}.                         \tag{13}
\]
These convergence arguments take place in filtrations finite in each chain degree after base change.

### 3.3. Why the first differential splits

We give the first-order comparison explicitly. It prevents any unaccounted term mixing different numbers of the suspended factors in (10).

For a split filtered space replace a map or product that lowers length by \(j\) by \(\epsilon^j\) times that component, over \(R_1=K[\epsilon]/(\epsilon^2)\). Give \(\epsilon\) internal degree one. This is the Rees construction modulo \(\epsilon^2\), with basis vectors in their original lengths. Denote the resulting algebra and complex by \(\mathcal A_1,C_1\). All modules so obtained are free over \(R_1\). The connecting map in homology for reduction modulo \(\epsilon\), identifying its kernel with the reduction shifted by one in length, is precisely \(d^1\). Indeed lifting a graded cycle and dividing its boundary by \(\epsilon\) gives the length-one drop modulo graded boundaries.

Lift \(\nu\) to \(\nu_1:U\to C_1\) so that
\[
                 d\nu_1(v)=\epsilon\nu_1(\beta v).                   \tag{14}
\]
This is possible linearly on a homogeneous basis. For any initial lift the difference divided by \(\epsilon\) is a graded boundary by the definition of \(\beta\). Subtract \(\epsilon\) times a filling. Coefficients of the leading and correction terms are in lengths \(a\) and \(a-1\), respectively.

First take \(r=0\), which includes every tight interval. Products \(\nu_1(v)\nu_1(w)\) vanish. The only possible coefficient lengths before the \(\epsilon\) factors are \(2a,2a-1\), both above the maximum \(a\). Form
\[
                       C_1\otimes_{R_1} T_{R_1}(sU\otimes R_1)
\]
with the tensor differential, where the word differential is the derivation \(\delta(sv)=-\epsilon s\beta v\). Add (10) with \(\nu_1\). On \(1\otimes sv\,w\) the single-letter terms in the square cancel by (14), the two-letter term is a product of representatives, and the suffix terms cancel by the tensor signs. This gives a complex.

For completeness, if \(r>0\) the maximum coefficient length is \(a+1\). The same construction works whenever \(2a-1>a+1\). In the remaining case \(a=2,\ r>0\) a pair product can be \(\epsilon P(v,w)\), where \(P\) has coefficient length three in \(C\). It is a cycle by (14) and the vanishing of leading products. Its excess is three, so it bounds by (9). Choose a bilinear filling
\[
          dH(v,w)=-(-1)^{|v|}P(v,w)
\]
of coefficient length two. In addition to (10) consume the first two letters \(sv\,sw\) by multiplying the coefficient \(c'\) on the right by \((-1)^{|c'|}\epsilon H(v,w)\). Its boundary cancels the pair term. All terms involving both a filling and a representative vanish since \(2+2>3\) in the graded coefficient algebra. Two fillings or a filling and \(\delta\) contribute \(\epsilon^2=0\). This proves square zero also for the partial last sphere.

In every case the augmented complex reduces modulo \(\epsilon\) to the resolution in §2.2. Its subcomplex multiplied by \(\epsilon\) is another copy of that augmented resolution with shifted length, hence the lifted complex is a free resolution of \(R_1\) over \(\mathcal A_1\). Its comparison with the normalized free bar resolution preserves internal grading. Explicitly, lift the identity of the augmentation inductively on free generators to construct comparison maps in both directions, and lift the differences of the composites from the identity in the same way to obtain homotopies. All lifts can be chosen homogeneous by exactness in each length. The bar resolution here is free since the augmentation ideal has a free \(R_1\)-basis of the adapted lifts of \(T^j\), \(1\le j<n\). Its multiplication and differential are exactly those of the filtered bar modulo \(\epsilon^2\). Thus, after base change to the augmentation, the comparison identifies the connecting maps as well as the homology of the reductions.

Every consumed prefix has positive coefficient length, even in the corrections. Augmenting kills all such terms. We have proved, for the invariant part,
\[
 (E^1,d^1)\ \cong\
       (W,\alpha)\otimes T(sU,-s\beta),                               \tag{15}
\]
where the word differential acts on each letter with the tensor signs. Taking homology over the field and using (13) proves (11). By §3.1 this is already the full second page.

The only possible arrows after page one between the positions in (11) are (12). The odd positions could reach the preceding even ones only by a drop of one. Since \(I(n,d)\) is strong, convergence forces every arrow in (12) to be an isomorphism. This proves Theorem 3.1. \(\square\)

For \(a=1\) the first page is diagonal by Theorem 2.1. All arrows of index at least two are then impossible by bidegree, and strong connectivity gives \(E^2=E^\infty=K_{(0,0)}\).

### 3.4. All scales

The full barcode of \(H_k(F_LRC)\) for \(a\ge2\) now follows from §1.2. There is one infinite bar in degree zero born at zero. For each \(m\ge1\) there is one bar
\[
                 [(m-1)h+1,mh)\quad\text{in degree }2m-1.             \tag{16}
\]
All other positive lifetimes are one. More explicitly, let \(B_{k,\ell}\) and \(D_{k,\ell}\) be the coefficients in (5) and (11) respectively, using zero outside the support. The number of bars \([\ell-1,\ell)\) in degree \(k-1\) is \(R_{k,\ell}=\operatorname{rank}d^1_{k,\ell}\). Rank-nullity gives \(B_{k,\ell}-D_{k,\ell}=R_{k,\ell}+R_{k+1,\ell+1}\), \(R_{0,\ell}=0\). Thus the explicit bottom-up formula is
\[
                 R_{k,\ell}=\sum_{j=1}^k(-1)^{j-1}
                          (B_{k-j,\ell-j}-D_{k-j,\ell-j}).             \tag{17}
\]
In particular one degree-one class born at scale one persists to scale \(a+1\), where the first relation winding around the circle kills it. For the dense case use only the infinite bar and (17) with the page-two series \(1\).

## 4. Lexicographic substitution, including shortest paths outside a fiber

Let \(X=G[H_i:i\in V(G)]\) have nonempty disjoint fibers, all original internal arcs, and all arcs from fiber \(i\) to fiber \(j\) whenever \(i\to j\). No orientation or connectivity assumption is needed. Let \(g_i\) be the shortest positive closed-walk length at \(i\) in \(G\), possibly infinite. Between different fibers the distance is \(\rho_G(i,j)\). The metric within fiber \(i\) is
\[
              D_i(v,w)=\min\{\rho_{H_i}(v,w),g_i\}.                   \tag{18}
\]
Indeed consecutive changes of fiber give a base walk, and any such walk lifts with prescribed extremes. This also proves \(g(X)=\min(g(G),\min_i g(H_i))\). For an extended integer quasimetric such as \(D_i\) we use §1.1 verbatim. In particular \(MH_{1,\ell}\) can occur for \(\ell>1\) in a capped metric, even though it vanishes there in a graph metric.

Put \(B=\mathsf P_G\), now a matrix of endpoint series, \(R=\operatorname{diag}(P_{D_i}-1)\), and write
\[
 {\cal S}=\mathbf1^\top\left[B+B R\bigl(I-(B-I)R\bigr)^{-1}B\right]\mathbf1 .
                                                                         \tag{19}
\]
The inverse is formal since \(B-I\) has positive length.

**Theorem 4.1.** If \(\rho_{H_i}(v,w)<g_i\) for all \(i\) with finite \(g_i\) and all \(v,w\in H_i\), then \(P_X={\cal S}\). More generally this equation holds coefficientwise below every finite return cap. For arbitrary fibers, (19) is the dimension series of a bigraded space \(\mathcal H\) equipped with the explicit differential \(\mathcal D\) in (20) below. The exact series is
\[
             P_X={\cal S}-(1+x)\sum_{k\ge1,\ell\ge0}
                       \operatorname{rank}\mathcal D_{k,\ell}\,x^{k-1}t^\ell .
\]
The map \(\mathcal D\) can be computed from the separate factors, their contractions and the incidence of equalities in (18).

### 4.1. The tensor decomposition

Keep total length fixed and filter by the sum of the distances on transitions between different fibers. Write the magnitude differential as \(d_0+\Delta\), where \(d_0\) preserves this latter sum. Split each word into maximal runs in individual fibers.

* An internal face within a run uses the magnitude differential of \(D_i\). Erasing the end of a nonsingleton run next to another fiber strictly decreases total length, since the cross distance is independent of the particular letter.
* Erasing a singleton run between two distinct base neighbors is a base geodesic deletion. On its fiber it acts by augmentation.
* If both neighbors lie over \(i\), deletion of a singleton over \(j\) preserves total length exactly when their actual letters \(v,w\) are distinct and
\[
          \rho_G(i,j)+\rho_G(j,i)=g_i=D_i(v,w).
\]
The sum is at least \(g_i\) and the new distance at most \(g_i\), proving the equivalence. These signed deletions, merging two runs, constitute \(\Delta\) and lower external length by \(g_i\).

In each singleton space split off the neutral vector \(|H_i|^{-1}\sum_{v\in H_i}[v]\). Call the augmentation kernel and every run of two or more vertices marked. They form the positive mark factor, namely \(MC(D_i)\) with its neutral degree-zero line removed. No magnitude boundary can delete an endpoint of such a factor. Unmarked positions are neutral singletons. The word of marks is preserved by \(d_0\).

For zero marks the complex is \(MC(G)\). With marks indexed by \(i_1,\ldots,i_s\), the intervening neutral positions form the following factors, alternating with the mark factors in word order.

1. Before the first mark take the sum of base magnitude complexes ending at \(i_1\), with the starting index arbitrary.
2. Between marks take \(MC(G;i_j,i_{j+1})\) in positive edge degrees, deleting the identity at coinciding anchors. Even two marks over the same base point require a nonempty excursion.
3. After the last mark take all base magnitude complexes starting at \(i_s\).

Anchors of these factors are formal. Their actual letters are supplied by the adjoining marked runs. A degree-zero outer gap adds no letters. All degrees count edges, so an internal deletion at index \(j\) in one factor has absolute index \(j\) plus the preceding edge degrees. These are exactly the tensor signs. The expansion of singleton spaces is a direct sum before taking homology, and concatenation gives its inverse. Künneth over \(K\) gives \(\mathcal H=H(d_0)\) with series (19). This is the magnitude counterpart of [Pillar 1, Theorem 4.1](../astra_datg1_glmy_path_homology_and_directed_hodge_allq/report.md). There the gap complexes impose forbidden-face equations and their endpoint deletions matter. Here the gaps are ordinary endpoint magnitude complexes.

### 4.2. The finite correction

Choose in each \(d_0\) summand a contraction to homology, with inclusion \(\iota\), projection \(\pi\) and degree-one map \(h_0\) satisfying \(d_0h_0+h_0d_0=1-\iota\pi\), \(\pi\iota=1\), \(\pi h_0=h_0\iota=h_0^2=0\). This amounts to choosing representatives and inverses from boundaries to complements of cycles, preserving external length. Define
\[
 J'=(1+h_0\Delta)^{-1}\iota,\qquad
 \boxed{\quad \mathcal D=\pi\Delta J'
      =\sum_{j\ge0}(-1)^j\pi\Delta(h_0\Delta)^j\iota .\quad}          \tag{20}
\]
The sums terminate separately at every length. To verify the formula, substitute \(J'=\iota-h_0\Delta J'\) and \(d_0\Delta=-\Delta(d_0+\Delta)\). They give
\[
        (1+h_0\Delta)(d_0+\Delta)J'=\iota\pi\Delta J'.
\]
Hence \(J'\) intertwines the differentials and \(\mathcal D^2=0\) since \(\pi J'=1\). On associated graded for external length it induces the given homology isomorphism. Finite filtered comparison proves the assertion about \(P_X\) by rank-nullity. In particular simply inserting capped fiber series in (19) without the correction can fail. Evaluating at \(x=-1\) removes the whole correction, consistent with the scalar substitution law of Pillar 7. \(\square\)

For example take a base directed cycle of length \(g\ge3\) with one independent pair as a fiber and all other fibers singletons. The two ordered pairs of distinct letters in that fiber give classes at \((1,g)\) for \(d_0\). A triple through a different fiber whose base distances sum to \(g\) maps to each such pair under \(\Delta\). At length \(g\) the correction has rank two from degree two. Thus both \((1,g)\) and \((2,g)\) lose two dimensions.

### 4.3. A collision through every page

If all fibers equal \(H\), there is no cap equality, and \(B\) has constant row sum \(A_G=P_G/|G|\), (19) becomes
\[
             P_X=\frac{|G|A_G P_H}{1-(A_G-1)(P_H-1)}.                 \tag{21}
\]
This applies in particular to vertex-transitive bases with fiber diameter below the return length. Put \(h=q+1,\ m=qu+1,\ D=uh+1,\ N=mh=qD+1\). Compare
\[
         X=I(m,u)[C_h],\qquad Y=I(N,D),\qquad u\ge1.
\]
Here \(C_h\) is consistently directed. Its diameter is \(h-1\), and its series is \(h(1+y)/(1-x^2t^h)\). With \(A_u\) the per-vertex series in (7), (21) gives
\[
 \left(\frac{P_X}{N}\right)^{-1}
       =\frac h{P_{C_h}}+\frac h{A_u}-h
       =\frac{1-(D-1)y-Dx^2t^h}{1+y}.
\]
**Thus \(P_X=P_Y\) in every bidegree.** The same computation permits a common tight interval fiber \(I(qe+1,e)\) of diameter \(q\), replacing \(h\) in the size formula by \(qe+1\) and \(D\) by \(u(qe+1)+e\).

There is a second reason for agreement on later pages. For any substitution over \(I(m,u)\) choose a section of the projection onto the base. Projection is a digraph map allowing collapsed arcs. Follow projection by rotation by one and then the section. Every vertex points to its image under this composite. On the base the rotation itself is adjacent to the identity. The prism argument of §3.1 makes projection an isomorphism from page two onward.

For the specific pair \(X,Y\) there are exactly \(D\) targets per start at each distance from one through \(q\), so even their chain counts agree. Their page dimensions agree from \(E^1\) onward, as do the ranks of all \(d^s,\ s\ge1\), by (11), (12), (17). The ranks for \(d^0\) follow recursively from chain and homology dimensions at fixed length. Their reachability barcodes agree. Section 5 shows where the missing information lies.

### 4.4. A different answer for the Hodge-isospectral pair

In [Pillar 1, Theorem 8.1](../astra_datg1_glmy_path_homology_and_directed_hodge_allq/report.md), the same base \(G=I(qu+1,u)\) has constant fibers \(C_s\) or \(J_s\), where \(s=\max(4,q+1)\) and \(J_s\) consists of the path \(0\to1\to\cdots\to s-1\) and the extra arc \(0\to s-1\). Reversal of one cycle edge gives isometrically isomorphic GLMY complexes. Put \(M=|G|\). The difference, in the order \(G[J_s]\) minus \(G[C_s]\), is
\[
 \Delta\dim MH_{2,s-1}=
 \begin{cases}
       M,&s-1<q+1,\\
       -5M,&s-1=q+1 .
 \end{cases}                                                         \tag{22}
\]
In particular the full unlabelled series does distinguish these pairs.

To see this, at length \(s-1\) the long path in \(J_s\) has all proper subpaths geodesic. Its internal cuts give two-step words spanning one class, since consecutive cuts are equated by three-step words and the final shortcut kills the outgoing face. No other path has that length, and a directed \(C_s\) has zero \(MH_{2,s-1}\). In the capped calculation any newly introduced distances of length \(s-1\) cannot be steps of a word with two or more steps at this length. In (19) all mixed terms of degree two built from two degree-one factors have length two, since the only additional degree-one classes can be at the cap itself. Terms using solely the base degree two have identical multiplicities. This gives \(+M\) before correction.

Only when \(s=4,\ q+1=3\) is a correction needed. At the cap itself a merger must have exactly three letters and no surrounding positive length. It maps onto every degree-one class of length three arising from an unreachable pair within a fiber. The six forward pairs of \(J_4\) are reachable and the six reversed pairs are unreachable. The three-step distances on \(C_4\) all factor internally and give no such class. There is no correction into degree two at that length. Subtracting \(6M\) proves (22).

## 5. The closed summand and first returns

### 5.1. The precise comparison

Fix \(x\). Let \(g_x\) be the shortest positive closed-walk length through \(x\), with value infinity when no return exists. Let \(\mathcal R_x(L)\) be exactly the complex of [Pillar 1, §9.2](../astra_datg1_glmy_path_homology_and_directed_hodge_allq/report.md). Its degree \(p\) words are \(p+1\) letters different from \(x\), with successive letters distinct, of length at most \(L\) after adjoining \(x\) at both ends. It uses ambient distances, unaugmented interior deletion and zero boundary on a single letter. Put \(\operatorname{gr}_\ell\mathcal R_x=\mathcal R_x(\ell)/\mathcal R_x(\ell-1)\).

**Theorem 5.1.** For \(0<\ell<2g_x\) and \(k\ge2\),
\[
 \boxed{\qquad MH_{k,\ell}(D;x,x)
       \cong H_{k-2}(\mathcal R_x(\ell),\mathcal R_x(\ell-1)).\qquad}   \tag{23}
\]
At all positive lengths the right-hand chain complex embeds, shifted by two, as the subcomplex with no interior occurrence of \(x\). The full closed complex is the direct summand of \(MC\) for the ordered endpoint pair \((x,x)\). In general its additional words cannot be discarded.

**Proof.** Adjoin the endpoints and multiply in degree \(p\) by \((-1)^p\), compensating for the shift in deletion index. Erasing the only interior letter never preserves positive length. Otherwise the surviving deletions are exactly the faces on the relative complex. An interior \(x\) costs at least two positive returns. This proves (23). More generally split at *every* occurrence of \(x\). In positive length this identifies the underlying graded space with the sum of ordered tensor products of one or more shifted first-return pieces, lengths adding to \(\ell\). Filter by number of pieces. The graded differential acts on the separate pieces, and the only other faces erase a separating \(x\) on geodesic equality. These merge adjacent pieces with the original deletion signs. This describes the full complex and its comparison spectral sequence at every length. \(\square\)

The construction is natural for pointed distance-nonincreasing maps \(f:(D,x)\to(D',x')\) with \(f^{-1}(x')=\{x\}\). Apply the map to each letter, setting degeneracies and, on associated graded, strict length drops to zero. The fiber condition ensures that interiors still avoid the root. The full endpoint construction alone needs no fiber condition. The splitting by endpoints is a magnitude splitting. The two outer faces on reachability chains generally change endpoints.

A sharp example at \(2g_x\) works on every \(C_h,\ h\ge3\). The loop \((0,1,0,1,0)\) is a magnitude cycle at \((4,2h)\). Modulo the one-piece subcomplex it represents the product of the two first-return classes in degree two. Indeed the first return order is a simplex and has ordinary \(H_0=K\). The two-piece quotient thus has just one class in degree four. By (5) and translation symmetry the full degree-four group at this length has dimension at most one per start, so projection is an isomorphism there. The quotient has no degree-five homology. Exactness shows that the one-piece group in degree four is zero.

### 5.2. First detection and rooted ranks

At length \(g_x<\infty\), the earlier level is empty. A shortest return has geodesic proper segments and no interior repetition, since a shortening would give a shorter return. Each vertex in it has a fixed rank \(\rho(x,v)\). The order on these vertices is
\[
    v\prec w\quad\Longleftrightarrow\quad
       0<\rho(v,w)=\rho(x,w)-\rho(x,v),
       \qquad \rho(x,v)+\rho(v,x)=g_x
\]
with the same membership equality for \(w\). Transitivity follows from the triangle inequalities. A chain expands to a shortest return and every face of a shortest return gives such a chain. Thus (23) computes **ordinary** simplicial homology of this order complex at the first level. In particular
\[
 g_x=\min\{\ell>0:MH_{2,\ell}(x,x)\ne0\},\qquad
 \mathrm{QFree}(q)\ \Longleftrightarrow\
 \bigoplus_{x,\ 2\le\ell\le q}MH_{2,\ell}(x,x)=0.                      \tag{24}
\]
The minimum of the empty set is infinite. Unreduced degree zero is essential.

For the tight pair of §4.3, each shortest return in \(X\) either stays in one cycle or has exactly \(q+1\) external steps. The corresponding interiors are disjoint. For an interval of degree \(u\), shortest returns have increments \(u-a_i\) with nonnegative deficits of sum \(u-1\). Faces specify ranks in \([q]\) and weakly increasing partial sums in \([0,u-1]\), with arbitrary colors among \(h\) copies in an external fiber. [Pillar 1, Theorem 9.1](../astra_datg1_glmy_path_homology_and_directed_hodge_allq/report.md) computes their reduced homology by ordering facets lexicographically. Only the top rank occurs, with one contribution for each facet in which every rank is a strict jump or has nonzero color. Choosing the jump positions and values gives the following entire closed column at \(\ell=q+1\) for each root.

| Graph | \(k=2\) | \(k=q+1\) | Other \(k\) |
|---|---:|---:|---:|
| \(Y=I(N,D)\) | \(1\) | \(\binom{D-1}q\) | \(0\) |
| \(X=I(qu+1,u)[C_h]\) | \(2\) | \(\sum_{j=0}^q\binom qj\binom{u-1}j h^j(h-1)^{q-j}\) | \(0\) |

The extra component in \(X\) is the simplex of the internal cycle. Both total \(MH_{2,q+1}\) ranks are \(ND\). Consequently the off-root ranks are exactly \(N(D-1)\) and \(N(D-2)\) in the order of the table. This is the cancellation hidden by summing over endpoints.

## 6. What the girth exclusion forces

### 6.1. A short-length calculus

Throughout this section assume \(\mathrm{QFree}(q)\). A repeated letter in a finite-length word would give a positive closed walk by expanding the segment between its occurrences into shortest paths. Hence **all words of length at most \(q\) are injective**, even before taking homology. The same argument gives
\[
 \rho(v,w)+\rho(w,v)\ge q+1\quad(v\ne w).
\]
The endpoint column at the first permitted length has a more precise description. At \(\ell=q+1\) a repeated letter must be the two endpoints. Its entire chain summand is described in §5. All other generators have distinct letters. In particular the positive-length diagonal entries of \(Z^{-1}\) vanish through \(q\), and
\[
 [t^{q+1}]\,(Z^{-1})_{xx}=\chi(\mathcal R_x(q+1))
\]
with zero for the empty complex. The sign is positive because the degree shift is two.

For every graph, \(MH_{1,1}\) is the arc space and \(MH_{1,\ell}=0\) for \(\ell>1\), since a longer shortest jump factors. In particular \(MH_{1,2}\) never gives an obstruction. For endpoints \(v,w\) put \(p_{vw}=|O(v)\cap I^-(w)|\), where \(I^-(w)\) denotes the in-neighbors. Then
\[
 \dim MH_{2,2}(v,w)=p_{vw}-[\rho(v,w)=2].
                                                                         \tag{25}
\]
There is exactly one sum equation for a jump of distance two, and no degree-three chain of length two.

Here is an explicit test for the next group and every \(MH_{2,\ell}\). For fixed \(v,w,\ell\) take a vertex for each cut \(u\ne v,w\) with \(\rho(v,u)+\rho(u,w)=\ell\). For each regular four-letter word \((v,u,u',w)\) of length \(\ell\), join the two resulting cuts if both internal faces survive. If only one survives, mark its vertex. Write \(c\) for the number of connected components with no marked vertex. Then, for \(\ell\ge2\),
\[
                \dim MH_{2,\ell}(v,w)=c-[\rho(v,w)=\ell].             \tag{26}
\]
Indeed the two faces enter with opposite signs, so the quotient by incoming boundaries freely identifies cuts in each component and annihilates marked components. For geodesic endpoints every subsegment is geodesic, there are no marks, and the final differential is one surjective sum equation. Otherwise it is zero. At \(\ell=3\) this construction uses just arc walks of three steps to impose the relations.

The scalar Euler coefficients \(c_\ell=[t^\ell]\operatorname{Mag}\) satisfy
\[
 \begin{aligned}
 c_0&=n,\qquad c_1=-|E|,\qquad
 c_2=\sum_v |I^-(v)|\,|O(v)|-\#\{(v,w):\rho(v,w)=2\},\\
 c_3&=\dim MH_{2,3}-\dim MH_{3,3}.
 \end{aligned}                                                       \tag{27}
\]
In any range of diagonal concentration they equal \((-1)^\ell\dim\Omega_\ell\). The exclusion of short returns alone does not give this conclusion.

**Examples at arbitrary length.** For \(L\ge3\) let \(J_{L+1}\) be the acyclic path of length \(L\) with the endpoint shortcut. Every proper interval of the path is uniquely geodesic. At length \(L\) the only words are the subdivisions of the long path with at least one cut. Deleting all but one cut is allowed and erasing the last is forbidden. This is the ordinary simplex chain complex shifted by two, giving just \(MH_{2,L}=K\) at that length. At intermediate lengths \(2,\ldots,L-1\) all contributing path segments are uniquely geodesic, giving augmented simplices and zero homology. In particular \(c_L=1\). The same construction works for any \(L\le q\) in the indicated range, and for \(L=q+1\). Disjoint unions make the rank arbitrarily large. Taking the directed Cartesian product with \(j\) single arcs also produces a nonzero group at \((2+j,L+j)\). Indeed the product distance is additive and the magnitude Künneth theorem for box products applies over the field, as in [Hepworth–Roff](https://arxiv.org/abs/2404.06689). All these products are DAGs. Thus every position \(2\le k<\ell\), even on the first permitted column, can occur on the promised domain.

For a negative coefficient at any \(L\ge4\), take \(J_L\) times a single arc. The inverse distance matrix of a Cartesian product is the tensor product of the inverses, and the arc has magnitude \(2-t\). The coefficient at \(L\) is \(-1\), since the maximal length in \(J_L\) is \(L-1\). At \(L=3\) a transitive tournament on four vertices gives \(-1\) directly. Thus both signs occur at every length from three onward.

### 6.2. A low-degree gap with a weighted consequence

We next isolate a class in which the entire short bigrading follows from degree two. Call a walk **locally geodesic** if every consecutive pair of arcs is geodesic. Under the girth hypothesis this means there is no chord skipping one intervening vertex. Say that two-step geodesics are unique if every ordered pair at distance two has exactly one middle vertex. By (25) this is equivalent to
\[
            MH_{2,2}(v,w)=0\quad\text{whenever }v\not\to w.             \tag{28}
\]
There is no restriction on multiplicities over arcs.

**Theorem 6.1.** Under (28) and \(\mathrm{QFree}(q)\), the following conditions are equivalent.

1. \(MH_{2,\ell}=0\) for every \(3\le\ell\le q\).
2. Every locally geodesic walk of length at most \(q\) is the unique geodesic between its endpoints.
3. \(D\) is diagonally concentrated through length \(q\).

Under these conditions \(\dim MH_{\ell,\ell}(v,w)\) for \(1\le\ell\le q\) counts the arc walks from \(v\) to \(w\) for which **every** pair of consecutive arcs admits a shortcut. Moreover (1) holds for every nonnegative weight. In a sinkless graph a stronger conclusion holds for each prescribed \(x\). There are \(q\) distinct rows with pairwise disjoint out-neighborhoods, all avoiding \(x\).

**Proof of equivalence.** Assume condition 1 and induct on the length \(j\) of a locally geodesic walk \(P\). Lengths one and two follow from simplicity and (28). For \(3\le j\le q\), each proper subwalk is uniquely geodesic by induction. The \(j-1\) internal cuts of \(P\) give a connected component in (26), since consecutive cuts are related by a common three-step subdivision. Any four-letter relation incident to one of these cuts must subdivide one of its two geodesic segments. Uniqueness forces that subdivision to be on \(P\), and the other face survives because the other proper subwalk is geodesic. The component is therefore unmarked and isolated. If \(P\) is longer than the distance, this gives a class. If there is a different geodesic of the same length, it contributes a disjoint component, since sharing an interior cut would force agreement on both sides. Either possibility contradicts condition 1. This proves condition 2.

Under condition 2 every step of a magnitude word of length \(\ell\le q\) expands uniquely into arcs, giving a walk \(P\). A magnitude deletion preserves the expanded walk by uniqueness. The allowed subdivisions of \(P\) have a compulsory cut at each position admitting a shortcut across that position. All other cuts are optional, since each remaining block is locally geodesic. The differential erases optional cuts with the deletion signs. As in §2.2, a single optional cut gives a contraction. With no optional cut the walk contributes one class in degree \(\ell\). This proves the formula and condition 3, which immediately implies condition 1.

**Proof of packing.** Suppose first that there is no sink. We prove the stronger conclusion by induction on the order, using condition 2. In an induced subgraph a locally geodesic walk is still locally geodesic in the ambient graph, since all arcs among its vertices are retained. The unique-geodesic conclusion descends to the induced graph. Girth exclusion descends as well.

Start with \(x_0=x\). While \(i<q-1\), try to choose \(x_{i+1}\) a sink in the induced graph on \(O(x_i)\). Such a choice has the following property. There is no walk of length \(1,\ldots,q-1\) from \(x_{i+1}\) to a vertex of \(O(x_i)\). Indeed take a shortest such walk if one exists. It has length at least two by the sink choice and is geodesic. Prefix the arc from \(x_i\). There is no shortcut at the new first junction by the sink choice. This makes a locally geodesic walk of length at most \(q\) whose endpoints are adjacent, contradicting condition 2.

If the procedure reaches \(q\) rows they are distinct by girth. A common head of rows \(i<j\) would give just such a walk of length \(j-i\) from \(x_{i+1}\). No row hits \(x\), by girth again.

If the procedure stops at \(x_i\) with \(i\le q-2\), take a terminal strongly connected component \(T\) in the graph on \(O(x_i)\). There is no sink there, so \(|T|>1\) and the induced graph on \(T\) is sinkless. It has smaller order since \(x_i\notin T\). Apply induction there with any anchor to obtain \(q\) distinct rows having disjoint internal out-sets. All their targets within \(O(x_i)\) lie in \(T\) by terminality. A common target outside \(O(x_i)\) would give two different two-step geodesics from \(x_i\), since the target cannot equal \(x_i\). This contradicts (28). None of the rows can hit \(x\), which would close a walk of length \(i+2\le q\). This completes the induction, including the case where no smaller sinkless graph exists.

Finally choose \(x\) of maximum weight and let \(S\) denote the resulting rows. Then
\[
 \sum_{v\in S}(w_v+q w(O(v)))\le q w_x+q(W-w_x)=qW.                  \tag{29}
\]
A minimum is at most the average. If there was a sink its own row already suffices. This proves (1), with zeros allowed. \(\square\)

The descent inside a terminal component matters. Take a source pointing to every vertex of \(C_{q+1}\). The source has no sink among its heads. A locally geodesic walk from the source has at most one step, and all rim walks through length \(q\) are unique geodesics. Thus Theorem 6.1 applies although the shortcut triangles make \(\Omega_2\ne0\). No strictly positive GLMY-closed arc form exists here, since summing the triangle boundaries puts the positive rim cycle in the boundary space. This example separates the two methods in this chapter.

### 6.3. A criterion using only the arrows into degree one

Let \(Z_1\) denote the ordinary incidence cycle space on arcs and define
\[
    B_L=C_1^{\rm arc}\cap\partial(F_L RC_2),\qquad L\ge1 .
\]
Use real coefficients for inequalities. Then \(B_1=0\), \(B_2=\partial\Omega_2\), and
\[
 E^L_{1,1}=Z_1/B_L\quad (L\ge2),\qquad
 \operatorname{im}(d^L_{2,L+1})= B_{L+1}/B_L
                         \ \subseteq\ Z_1/B_L.                       \tag{30}
\]
Indeed an arc cycle is born by level one, and bounding at level \(L\) is precisely membership in \(B_L\). Equivalently, by the filtered basis of §1.2 a pair ending at length \(L+1\) with target length one has drop \(L\). There are no outgoing differentials from \((1,1)\) after page one. At length two a boundary consisting entirely of arcs is exactly the forbidden-row kernel calculation.

For \(L\le q\), \(B_L\) is also the span of differences of the arc sums of **any two** directed walks of length at most \(L\) with the same endpoints. A fan of triangles based at the initial vertex fills the difference of a walk and its single endpoint jump, within filtration \(L\). Conversely fix a shortest arc realization of each jump, using itself for an arc. Replacing the edges of any triangle by these realizations gives two such walks. Extend linearly to any filling with arc boundary. The replacement fixes that boundary, proving the reverse containment.

**Theorem 6.2.** Each of the following hypotheses on a \(q\)-free graph suffices for the weighted and ordinary inequalities (1).

* \(B_q\cap\mathbb R_{\ge0}^{E}=\{0\}\).
* There exists a strictly positive GLMY-closed arc form and all \(d^s_{2,s+1}\), \(2\le s<q\), vanish.
* There are no transitive triangles and \(MH_{2,\ell}=0\) for \(3\le\ell\le q\).

Keeping the positive form in the second hypothesis, one may replace the arrow condition by equality of the degree-one diagonal ranks between \(E^2\) and \(E^q\).

**Proof.** The second condition gives \(B_q=B_2\) by (30), and hence the first by pairing against the positive form. In the third case the constant arc form annihilates \(\partial\Omega_2\) by (25), and the arrows in question have zero source. For the first condition, separation of the subspace from the compact probability simplex gives a strictly positive \(\lambda\in B_q^\perp\) when there are arcs. Equivalently project the simplex onto \(B_q^\perp\) and use its nearest point to the origin. By the walk characterization, \(\lambda\) is additive across every shortcut through length \(q\).

A sink is immediate. Otherwise start at a maximum-weight vertex \(x_0\) and repeatedly choose an outgoing arc of maximum \(\lambda\)-value. If rows \(x_i,x_j\), \(0\le i<j<q\), have a common head \(v\), the walk from \(x_i\) along the choices to \(x_j\) and then to \(v\) has length at most \(q\). Its value strictly exceeds that of its first arc, but must equal the value of \(x_i\to v\). This contradicts maximality. The rows avoid \(x_0\) by girth, so (29) applies. \(\square\)

The greedy argument is the one of [Pillar 1, §7](../astra_datg1_glmy_path_homology_and_directed_hodge_allq/report.md). Equation (30) identifies the precise successive enlargements of the persistent boundary space. \(B_q\) can impose more equations than shortcut relations alone. For example two parallel directed paths of equal length at least three, disjoint except for their endpoints, impose an equality at that length with no shortcut anywhere. The second and third tests need no information about arrows landing in higher degrees.

### 6.4. The return that kills a path class

There is an equivalent cycle formulation of the first hypothesis in Theorem 6.2. When directed cycles exist, the convex hull of their arc vectors in \(E^q_{1,1}\) must avoid zero. In fact a nonzero nonnegative circulation decomposes into a positive sum of simple directed cycles by repeatedly following positive arcs to a repetition and subtracting the minimum flow around the resulting cycle. Since \(B_q\subseteq Z_1\), normalization of the coefficients and (30) give the equivalence. Testing the nonvanishing of each vector separately would miss positive dependencies.

For a first permitted cycle \(C=(v_0,v_1,\ldots,v_{q+1}=v_0)\), form the fan
\[
       f_C=\sum_{i=1}^{q}[v_0,v_i,v_{i+1}]\in F_{q+1}RC_2,
       \qquad \partial f_C=\sum_{i=0}^{q}[v_i,v_{i+1}].              \tag{31}
\]
Every proper segment is geodesic. Only the last triangle has length \(q+1\), and its leading class under (23) is the component of the vertex \(v_q\) in the first-return order. The boundary in (31) has length one. By the definition of a filtered differential, the fan therefore represents a class on page \(q\) whose \(d^q\) is the image of the arc cycle modulo \(B_q\). This assertion allows a zero class on both sides. Under the cone hypothesis the image is nonzero, so the rooted class survives and supports a genuine higher differential. This gives a direct connection between the first-return summand, a weighted CH certificate and the loss of a GLMY class.

### 6.5. Applying the criteria at equality

For \(I(qd+1,d)\) give each arc its forward increment. Two walks of length at most \(q\) with common endpoints have the same increment sum, since their positive sums are at most \(qd<n\). This is a strictly positive element of \(B_q^\perp\), so the weighted result applies. Taking unit weights gives equality. In (31) the form evaluates to \(n\), since a return of \(q+1\) steps winds exactly once. Thus the fan gives an explicit generator for the first isomorphism in (12).

There is a useful substitution consequence even where the positive-form argument no longer applies. Suppose a base and all its fibers satisfy weighted (1) at the same \(q\). Give a base vertex its total fiber mass and take a successful base row. Inside its fiber take a successful internal row. Adding the unchanged external term proves (1) for the substitution. Thus the tight cycle substitutions and arbitrary iterations of tight intervals satisfy weighted CH. Their common unlabelled bigrading does not explain positivity of the base form inside the fibers. In fact any internal directed cycle bounds already in \(B_2\) if the fiber has a common external successor, by summing the shortcut triangles to that successor. Hence the tight cycle substitution is diagonal through \(q\) and still fails the first test in Theorem 6.2.

## 7. What is lost, and what remains open

### 7.1. Reversal loses the minimum even near equality

The endpoint matrix \(\dim MH_{1,1}(v,w)=A_{vw}\) recovers every weighted row. With the endpoints forgotten even the full filtered complex can lose the minimum. For the opposite graph reverse a word of degree \(k\) and multiply by \((-1)^{k(k+1)/2}\). This intertwines alternating deletion, since a face of index \(i\) moves to \(k-i\), and preserves total length because all distances reverse. It is a filtered chain isomorphism. It exchanges ordered endpoints and preserves the closed summands root by root.

For any \(q,d\ge2\), start with \(I(qd+1,d)\). Adjoin a new vertex \(z\) with sole incoming arc \(0\to z\) and \(O(z)=O_{\rm old}(0)\). The result is strong. Any simple cycle using \(z\) shortens by replacing \(0\to z\to v\) by \(0\to v\), so the girth remains \(q+1\). Its order is \(qd+2\) and its minimum outdegree is \(d\). Its opposite has the same order and girth and minimum outdegree one. Both have the same unlabelled \(MH\), the same scalar magnitude, the same spectral sequence up to isomorphism, and the same rooted closed ranks. Even the high-degree side has just one vertex of slack. The example concerns information loss. Neither graph violates CH.

### 7.2. Open questions

1. Does diagonal concentration through \(q\) alone imply weighted CH on the \(q\)-free domain? In Theorem 6.1, uniqueness is used both to prevent cuts escaping a component and to lift disjoint neighborhoods out of a smaller induced graph. A replacement must account for both uses. Section 6.5 rules out simply deriving the positive form from concentration.
2. Can the correction (20) be expressed solely in terms of additional operations on endpoint homology, with no choices of contractions? Formula (19) without correction is insufficient even for an independent pair. Formula (20) is exact but can require chain data.
3. Can higher rooted ranks force a useful weighted packing when two-step geodesics have many alternatives? Equation (24) detects the forbidden lengths exactly. It does not count disjoint successor sets. The reversal example cautions against trying to recover the directed minimum just from closed ranks.

## 8. Exact finite record

Run from the repository root with the specified interpreter.

```bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg13_directed_persistance_magnitude_homology_and_spectral_sequences_allq/verify_astra_datg13.py
```

The script uses the Python standard library. It builds distances by breadth-first search, generates regular words by degree and length and uses sparse integer elimination with nonzero rationally invertible column scalings. It uses exact fractions for the contraction in (20) and for weight tests. No modular rank heuristic, real-valued tolerance or extrapolation enters a dimension.

* The endpoint calculation constructs the magnitude boundary directly. It checks both the chain and homology Euler matrices against an independent formal inverse of \(Z\).
* A second calculation uses the **full** normalized filtered boundary, checks \(\partial^2=0\), records every pivot length difference and reconstructs the pages. The cells in its page one must agree with the independent endpoint calculation. Through a cutoff \(L\) all recorded pairs with source length at most \(L\) are exact. Page \(s\) is compared with the infinite answer in the safe region \(\ell+s-1\le L\), since later columns could supply incoming arrows beyond that region. Unpaired generators at the cutoff are never assumed to live forever.
* The substitution test separately expands (19), removes mergers in a direct calculation, and for a capped example computes (20) using triangular rational splittings. It checks \(\mathcal D^2=0\) and agreement with the actual magnitude homology. At length three, the example with fibers an independent pair, a directed triangle and a singleton over a directed triangle loses two dimensions in each of degrees one and two.
* The family test varies \(2\le q\le7\) with \(u=1\). It uses one start for a vertex-transitive graph and all starts in a single base block for the reversal comparison. The degree-two computations include the full incoming degree-three matrix. Independent interior words check (23) below the double return and the discrepancy there on a directed cycle.
* For \(2\le q\le8\) the verifier checks the cone construction, all anchors of its packing, rational weights, and the long bypass. It separately spans differences of walks at each scale to check (30), then tests the fan (31) on the cone and on a tight interval. It compares the filtered reductions of the near-tight reversal example in §7.1 at \((q,d)=(5,2)\).

The specified command exited with status zero and no warnings. The recorded peak resident set was 90,136,576 bytes on this Linux run, below the 600,000,000-byte limit. The verifier checks the limit on each run.

The following are selected full reductions. An entry \((s,k,\ell)\) means one rank from source \((k,\ell)\) on page \(s\). The table lists every arrow with \(s\ge2\) in each indicated cutoff.

| Graph | \(L\) | Total generators through \(L\) | Higher arrows |
|---|---:|---:|---|
| \(I(5,2)\) | 7 | 7,065 | \((2,2,3),(2,4,6)\) |
| \(I(11,2)\) | 7 | 23,925 | \((5,2,6)\) |
| \(C_6\) | 12 | 21,894 | \((5,2,6),(5,4,12)\) |
| \(I(13,2)\) | 8 | 85,137 | \((6,2,7)\) |
| \(I(8,3)\) | 6 | 28,320 | \((2,2,3),(2,4,6)\) |
| \(I(9,3)\) | 5 | 8,640 | \((2,2,3)\) |
| \(I(6,4)\) | 5 | 10,146 | none |
| \(I(5,4)\) | 4 | 1,705 | none |
| \(C_3[C_3]\) | 5 | 25,425 | \((2,2,3)\) |

For example \(I(11,2)\) gives Euler coefficients \(11,-22,22,-22,22,-22,44,-88\) through length seven. At the first return length there are \(22\) classes in bidegree \((2,6)\), eleven with equal endpoints and eleven with distinct endpoints, in addition to \(22\) on \((6,6)\). Just one class at \((2,6)\) survives to the second page and it dies on page five. These finite reductions test the proofs. The universal claims depend on the arguments in §§1–7.

