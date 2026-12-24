# Full CH via a recursive host and a positive coefficient inequality

**[CONJECTURE] Status.** Full Caccetta–Häggkvist remains open here. For each integer \(q\ge3\), the target is `LiteralAllQCH q` in [Core.lean](../../../LeanCH/DATG/Core.lean). Every nonempty finite oriented graph with \(q d^+(i)\ge n\) at every vertex should have a directed cycle of length at most \(q\). Call a graph with no such cycle *q-free*. Paths and walks follow the row-to-column direction of the adjacency matrix.

**[PROVED] Main reduction.** Start with the circle on \(2q+1\) points with steps 1 and 2. Repeat one operation on families of sets, defined in §2. Full CH is equivalent to a bound on the weight of lists of words on antichains in these hosts. The bound in §4 has positive terms, a prescribed finite word length for each size parameter, and no unknown vertex law. A failure of CH would give a violation by a factor greater than two. At the same time it would force a particular determinant sign, a surplus of cycle covers with an odd number of cycles, and the spectral constraint in §5, all on **the same induced matrix**.

**[PLAN] Reading guide.** The purpose of the recursive host is to make a proof by induction on the description of a graph available. Section 3 proves the descent while the sets admit compatible interval hulls. The essential unsolved step is to control the cost of changing the choice of a witness at a repeated letter when hulls cease to be compatible. Section 6 gives a simultaneous dual certificate for this cost and a second strategy using vertices outside the support. The reduction does not give an efficient decision procedure or establish the proposed coefficient inequality.

## 1. [PROVED] Supported weights, minimality, and a sign that survives positive excess

All proofs below are finite-dimensional. A status tag on a heading covers its results and their proofs until the next tag. In a graph with adjacency \(A\), a law \(w\) passes the strict test at \(b\) if \((Aw)_i>b\) on its positive support. A law is a nonnegative vector of sum one. We always allow restriction to an induced support.

For fixed \(q\), CH is equivalent to the absence of such a test at \(b=1/q\) on all q-free graphs. Indeed, a literal counterexample becomes strict by replacing each vertex by a directed \((q+1)\)-cycle and each old arc by a complete join. The new order is \(N=n(q+1)\), and each new degree is \((q+1)d_i+1\). A short cycle using any join projects to a nonempty short closed walk, which contains a short cycle by taking a shortest positive closed subwalk. Conversely, approximate a strict law on its support by positive rationals while keeping the finitely many strict inequalities. Replace vertices by independent sets of sizes proportional to those rationals, with complete joins. This gives a literal counterexample. A homomorphism preserves the strict test on pushing the law forward, since each old out-neighborhood maps into the new one.

### 1.1. [PROVED] Sign lemma for real matrices

Let \(K\) be any real square matrix of order \(h\) with \(Ku>0\) for some \(u\ge0\), and no such witness for any proper nonempty principal submatrix. Then
\[
 H=K^{-1}\ge0,\qquad (-1)^{h+1}\det K>0.                  \tag{1}
\]
The sign is also the sign of \(\det(K+cJ)\) for every \(c\ge0\), where \(J=\mathbf1\mathbf1^T\).

First \(u>0\) by restriction. If \(Kv\ge0\) and some \(v_i<0\), increasing \(t\) from zero up to the first zero of \(u+tv\) gives a strict witness on a smaller support. This vector is nonzero because its image is strictly positive. Applying the result to both signs of a kernel vector and to preimages of the coordinate vectors proves the inverse assertion. Write \(L=\mathbf1^TH\mathbf1>0\). Then \(p=H^T\mathbf1/L>0\) has sum one and \(p^TK=\mathbf1^T/L\). By multilinearity, the determinant of \(B=K+cJ\) is \((1+cL)\det K\) (two replaced columns give zero). Take \(c\) large enough that \(B>0\).

Here is an elementary signed covering argument. For each subset \(S\), let \(M_S\) have column \(B_{:j}\) on \(S\) and \(e_j\) otherwise. Put
\[
 f(y)=\sum_{S:\det M_S\ne0}(-1)^{|S|}\operatorname{sgn}(\det M_S)
                  [y\in M_S\mathbb R_+^h].
\]
For every \(r>0\), integrating \(e^{-r^Ty}f(y)\) over the positive orthant gives
\[
 \sum_S\frac{(-1)^{|S|}\det M_S}{\prod_j(r^TM_S)_j}
 =\det\left(\operatorname{diag}(1/r)-B\operatorname{diag}(1/(B^Tr))\right)=0 .
\]
Indeed change variables on each nonsingular cone, expand by columns, and use the left null vector \(r\). This implies \(f(a)=0\) at each positive point of local constancy. For completeness, differentiate \(m\) times in each rate (a polynomial times a decreasing exponential is integrable locally uniformly in the rates). Set \(r_i=m/a_i\) and normalize the resulting product density proportional to \(\prod y_i^m e^{-r_i y_i}\). Integration by parts gives means \((1+1/m)a_i\) and variances \((m+1)a_i^2/m^2\). The probability outside any fixed neighborhood of \(a\) tends to zero by the second moment bound. Since \(f\) is bounded, the zero expectations converge to \(f(a)\).

At \(a=\mathbf1\) only the empty and full cones occur. Indeed a representation gives \(z\ge0\) supported in \(S\), \(Bz\le\mathbf1\) with equality on \(S\). For nonempty \(S\), pairing with \(p\) gives \((c+1/L)\sum z_i\le1\), so \((Kz)_i=1-c\sum z_j>0\) throughout \(S\). Proper \(S\) is impossible. The empty and full representations are interior, the latter using \(B^{-1}\mathbf1=H\mathbf1/(1+cL)>0\). The other cones are closed, since every generating column is nonnegative with positive sum, so coefficients of a convergent image sequence are bounded. Thus \(0=f(\mathbf1)=1+(-1)^h\operatorname{sgn}\det B\). This proves (1).

**[PROVED] Consequence for the existing coupling route.** With \(K=I+qA-J\), this gives \((-1)^{h+1}\det(I+qA)>0\) at every vertex-minimal strict weighted failure, including zero inverse diagonals. This corrects the conclusion of [Carbon §2.1](../carbon_front_ab_analysis/report.md). Two complementary solutions can force a sign because their signed sum is zero. The direct argument above requires no assertion about degrees of complementarity maps.

### 1.2. [PROVED] Move the sign to actual cycle covers

For the rest of the report use the strict **zero-diagonal** test on a q-free graph and \(K=A-bJ\), \(b>0\). The matrix conclusions below also hold without q-freeness, except for the lower bound on cycle lengths. Choose an induced support of minimum size passing the test. Applying (1) with \(c=b\) gives
\[
 (-1)^{h+1}\det A>0,\qquad
 x=A^{-1}\mathbf1>0,\quad p=A^{-T}\mathbf1>0,\quad
 s=\sum x_i=\sum p_i=\frac L{1+bL}<1/b .                    \tag{2}
\]
Both formulas for the vectors follow by multiplying \(H\mathbf1/(1+bL)\) and its transpose analogue by the respective matrices. The graph is strongly connected, since a proper terminal component would retain the strict test upon restriction and renormalization.

No two distinct rows are comparable coordinatewise. Strict inclusion contradicts \(Ax=\mathbf1\), equality contradicts nonsingularity. Columns obey the same rule by \(p\). In the determinant expansion a permutation with \(r\) cycles has sign \((-1)^{h-r}\). Thus on this support **odd-cycle-count covers outnumber even-cycle-count covers**, with every component of length at least \(q+1\). Odd here refers to the number of components regardless of their lengths. This is where removing the diagonal matters.

## 2. [PROVED] One sequence of hosts suffices at each q

Write \(O_G(v)\) and \(I_G(v)\) for the outgoing and incoming neighbors of \(v\). For a graph \(G\) write \(C(T)=\bigcap_{v\in T}O_G(v)\), using the whole ground set for an empty intersection. Use the following operation \(R\).

* A vertex is a maximal pair \((T,U)\) with \(T\times U\subseteq A(G)\), maximal under enlargement in either coordinate. Thus \(U=C(T)\) and \(T=\bigcap_{u\in U} I_G(u)\).
* The arrow \((T,U)\to(T',U')\) means \(U\cap T'\ne\varnothing\).

Include empty sides when maximal. Every complete pair enlarges to a maximal one by finiteness. Such enlargement preserves existing arrows. Let \(L(G)\) be the directed line graph, with arcs of \(G\) as vertices and consecutive arcs as arrows. Then
\[
 L(F)\longrightarrow G\quad\Longleftrightarrow\quad F\longrightarrow R(G)
                                                               \tag{3}
\]
where arrows between graphs denote homomorphisms. A coloring of the arcs of \(F\) into \(G\) gives at each vertex the set of incoming colors and the set of outgoing colors. These form a complete pair, which we enlarge. Conversely choose a color on each arc in the intersection defining its image arrow. Consecutive colors are adjacent. The same choice on a closed walk shows that \(R\) preserves q-freeness, including absence of loops and digons. Sending \(i\) to an enlargement of \((\{i\},O(i))\) also gives \(G\to R(G)\).

This is the arc graph right adjoint of [Foniok and Tardif, Definition 3.1 and Proposition 3.2](https://arxiv.org/pdf/1304.2204#page=4), restricted to maximal pairs. The qualitative symbolic dynamics precedent is the extension and marker results in [Salo and Törmä, §3.3](https://villesalo.com/article/CToSD.pdf#page=9). The finite construction needed here follows directly.

Put \(G_0=C_{2q+1}^{1,2}\), \(G_{k+1}=R(G_k)\). The base is q-free since a walk of length \(1\) through \(q\) advances by at least one and at most \(2q\).

### 2.1. [PROVED] Explicit window bound

Every q-free graph \(F\) of order \(N\) maps into \(G_{2(N+3)q}\). Vertices of \(L^k(F)\) are walks of \(k\) edges with arrows given by shifting the window by one edge. On a finite walk, equal vertex labels never occur at positive distance at most \(q\). Process labels in order from 1 to \(N\), marking all positions of the current label at distance greater than \(q\) from every earlier mark. Marks are separated by at least \(q+1\), every position lies within \(q\) of a mark, and consecutive marks have gaps in \([q+1,2q+1]\). After label \(i\), status at a position depends only on its radius-\(iq\) neighborhood, by induction on the scan.

Give all marks color zero modulo \(2q+1\). In a gap of size \(g\) use \(2q+1-g\) steps of size two followed by \(2g-(2q+1)\) steps of size one. They add to one full turn. With radius \(r=(N+3)q\), the center of a walk of \(2r\) edges has marks bracketing it within distance \(2q+1\), and all the needed statuses are independent of further extension. For two adjacent windows do the marking on their union. It gives the same two central colors as the separate rules, and the intervening step is one or two. This proves \(L^{2r}(F)\to G_0\), hence the claim by (3). The argument allows sources and sinks.

In a minimum strict support of a positive-level host, the first sets \(T_i\) form an antichain under inclusion. Otherwise the corresponding incoming columns would be comparable. The second sets are likewise incomparable. By §1, **CH at q is equivalent to absence of a strict supported test on these antichains at all depths**. In particular, a graph of least failing order can be replaced in the tower by a matrix satisfying all of (2).

### 2.2. [PROVED] A size bound on how late a fixed excess can first occur

The previous bound can be used independently of the size of the initial graph. Suppose a law has every supported out-mass at least \(b+\eta\), with \(b=1/q\), \(0<\eta<1\). Take any integer \(M\ge 2/\eta\) with \(M e^{-M\eta^2/8}<1\). Then there is a strict test on at most \(M\) vertices and hence in \(G_{2(M+3)q}\).

Indeed draw \(M\) labels independently. Conditional on a given draw, the number of hits among the other \(M-1\) draws is a sum of independent indicators of common mean at least \(b+\eta\). Its expectation exceeds \(Mb\) by at least \(M\eta-1\ge M\eta/2\). For each centered indicator the log moment generating function has value and derivative zero at zero and second derivative a tilted Bernoulli variance, at most one. Thus the lower tail at distance \(M\eta/2\) is at most \(e^{-M\eta^2/8}\) by applying the exponential bound with parameter \(\eta/2\). A union bound gives a sample with all strict scores. Replace repeated labels by independent copies, or use their empirical law. The embedding to later levels follows from \(G\to R(G)\).

## 3. [PROVED] Descent while cyclic hulls are coherent

Let \(p_0=2q+1\). On the cyclic group of this order let \(D_l\) have all nonempty intervals of sizes at most \(l\). An arrow from \([a,b]\) to \([c,e]\) exists if there are integer lifts with
\[
                       c\le a+2,\qquad e\ge b+1 .                 \tag{4}
\]
Then \(D_1=G_0\). There are no loops for the lengths used below. On an active support, if an interval lies in another, transfer all its mass to that container and discard it. Enlarging a target preserves every incoming arrow by (4). The containing vertex could not have pointed to the smaller one, since that would give a loop. Hence strict scores survive. On an antichain the starts are distinct and (4) implies \(a<c\le a+2\), since \(c\le a\) would give containment. Projection to starts maps this support to \(G_0\).

For clarity, every supported probability on \(G_0\) has a supported row with \(w_i+q w(O_i)\le1\). A sink suffices. Otherwise go from each occupied point to its farthest occupied successor within two steps. On a cycle of this choice map with \(r\) vertices and \(h\) turns we have \(2r\ge(2q+1)h\), hence \(r\ge qh+1\). The successive half-open arcs (start excluded, end included) cover every point exactly \(h\) times and capture all occupied successors of their starts. Summing the closed scores gives at most \(1+qh\le r\). This proves the required strict-test exclusion on every \(D_l\) used here.

Suppose \(2l<p_0\). Every active vertex \((\mathcal F,\mathcal U)\) of \(R(D_l)\) with both sides nonempty maps to an interval of size at most \(l+1\). In fact any \(Y=[c,e]\in\mathcal U\) puts every member of \(\mathcal F\) in the single window \([c-2,e-1]\) of size at most \(l+1\). Take the hull of their union in this window. The two extreme occupied points have forward distance at most \(l\). A different such window containing both cannot reverse their order, since the complementary distance exceeds \(l\). Thus the hull is independent of the window (a singleton is immediate). For an arrow to a second family choose \(Y\) also in that family's first set. The source hull points to \(Y\) by (4), and the target hull contains \(Y\). This gives the required arrow in \(D_{l+1}\).

Consequently all depths \(k\le q\) satisfy the supported bound. If a strict witness existed, restrict to its terminal strong component \(F\). From \(L^k(F)\to D_1\) use (3) once, project into \(D_2\), and repeat to obtain \(F\to D_{k+1}\). Every line iterate has both incoming and outgoing arcs at every state, so empty sides never intervene. At greater depths one would need a consistent choice of lifts obeying (4) with every incident interval. The proof of independence of the window stops at the half-circle threshold.

**[PLAN] Why the distinction matters.** The depth bound in §2 grows with the input. The proof through depth \(q\) alone cannot imply CH. Also a context-free rule allowing descent from every good arbitrary host would have to work for \(G=L(F)\), since \(F\to R(L(F))\) by (3). The next section keeps the full intersection information at the top level.

## 4. [PROVED] A positive coefficient criterion with a finite separation margin

For a binary adjacency matrix \(A\) on \(h\) vertices put \(d_i=\sum_j A_{ij}\). For \(t>0\) and integer \(m\ge0\) define
\[
 Z_m(A,t)=[z_1^m\cdots z_h^m]\prod_{i=1}^h
 \frac{1}{d_i+t-\sum_j A_{ij}z_j}.                            \tag{5}
\]
This counts one ordered word per row, with row \(i\) using letters from \(O_i\), and exactly \(m\) occurrences of every letter across all words. An empty word is allowed. The weight is \(\prod_i(d_i+t)^{-1-|w_i|}\) by the geometric series. All contributions are nonnegative. The total length is \(hm\), with no restriction on individual row lengths.

**[CONJECTURE] The coefficient bound.** At every level of §2, on each nonempty induced antichain (at level zero take arbitrary subsets), the following holds for every \(t>0\) and integer \(m\ge0\).
\[
             |\det A|\, Z_m(A,t)\,(1+t)^{q(m+1)}\le1 .          \tag{6}
\]
It suffices to ask for this on strongly connected antichains with \((-1)^{h+1}\det A>0\). One can even replace \(|\det A|\) by 1 on those matrices.

**[PROVED] Equivalence and quantitative version.** Each of these formulations is equivalent to CH at the chosen \(q\). In the restricted formulation with factor 1 it suffices to use just the following parameters for every integer \(N\ge q+1\).
\[
  k=2(N+3)q,\quad h\le N,\quad K_0=2N+1,\quad t=1/K_0,\quad
  m=64K_0^3\lceil\log_2 K_0\rceil.                            \tag{7}
\]
If a literal counterexample has order \(n\), the choice \(N=n(q+1)\) gives a left side **greater than 2**, even with the factor 1. The total word length in (7) is \(O(N^4\log N)\). The host itself can be much larger.

### 4.1. [PROVED] Upper estimate

For any matrix in (5) one has the exact identity
\[
 Z_m(A,t)=\int_{u\ge0} e^{-t\sum_i u_i}
          \prod_j \frac{e^{-(A^Tu)_j}(A^Tu)_j^m}{m!}\,du .      \tag{8}
\]
Expand each exponential in \(\int_0^\infty e^{-(d_i+t)u_i}\exp(u_i\sum_j A_{ij}z_j)\,du_i\). The geometric coefficients follow by integration by parts and only finitely many products contribute at each multidegree. Collecting the letters first gives (8).

Assume CH at \(q\). Singular matrices are immediate in (6). Otherwise every column is nonzero. There exists \(y\ge0\) with \(Ay\le\mathbf1\) and \(\sum y_i=q\). Here are details to fix the orientation. If the compact convex hull of the columns of \(A\) misses \(\{v:v_i\le1/q\}\), take a closest pair \(c,d\) in these two sets (for fixed \(c\), clip each coordinate to get \(d\)). The vector \(r=c-d\ge0\) is nonzero. Differentiating squared distance along segments from \(c\) gives \(r^T A_{:j}\ge r^Tc>r^Td=\sum r_i/q\) for every \(j\). Thus normalized \(r\) passes the strict test on the reverse graph, impossible by §1. A convex combination in the box, scaled by \(q\), gives \(y\).

Each \(y_j\le1\) because some row hits it. Change variables \(v=A^Tu\) in (8). Since \(y^Tv\le\sum u_i\), enlarge the integration region to the entire positive orthant after replacing the exponential by \(e^{-t y^Tv}\). Hence
\[
 |\det A|Z_m(A,t)\le\prod_j(1+t y_j)^{-m-1}
                    \le(1+t)^{-q(m+1)}.                       \tag{9}
\]
The last step is concavity of \(\log(1+t y)\) between zero and one. Since the nonzero determinant is integral its magnitude is at least one. The same proof works whenever the reversed graph has no supported strict test.

### 4.2. [PROVED] Lower estimate without an inverse condition number

Use the strictification in §1 and map that graph into the host in (7). Its minimum out-mass is at least \(1/q+1/N\). Use an induced support of least size for the slightly lower threshold \(b=(1+1/(2N))/q\). By (2) it is a strongly connected antichain and
\[
               A^Tp=\mathbf1,\quad p>0,\quad s=\sum p_i<q(1-t).
\]
In (8) take just the box \(m p_i\le u_i\le m p_i+1/h\). Every coordinate of \(A^Tu\) belongs to \([m,m+1]\). On this interval the factor \(e^{-v}v^m/m!\) is at least \(1/(9m)\) for \(m\ge1\). Indeed \(\log m!\le\int_1^m\log x\,dx+\log m\) gives the bound \(e^{-2}/m\), and \(e<3\) by the exponential series. Therefore
\[
 Z_m(A,t)\ge(9hm)^{-h}e^{-t(ms+1)},\quad
 \log\big(Z_m(A,t)(1+t)^{q(m+1)}\big)
 \ge mqt^2/2-h\log(9hm)-t .                                   \tag{10}
\]
We used \(\log(1+t)\ge t-t^2/2\), by differentiation. With \(l=\lceil\log_2 K_0\rceil\), the first term is \(32qK_0l\). Since \(h\le K_0,\ l\le K_0,\ 576\le2^{10}\), we have \(\log(9hm)\le (10+5l)\log 2\le15l\). Thus the right side exceeds \(\log 2\). This proves the equivalences. No convergence rate for an extremal sequence or lower bound on any equilibrium coordinate is needed.

**[PROVED] An exact way to isolate the remaining issue.** When \(Ax=\mathbf1\) with \(x>0\) and \(A\) invertible, the first inequality in (9) can instead be written as an identity
\[
 |\det A|Z_m(A,t)=\prod_j(1+t x_j)^{-m-1}
             \Pr\{A^{-T}V\ge0\},                              \tag{11}
\]
where the independent \(V_j\) have densities \((1+t x_j)^{m+1}v^m e^{-(1+t x_j)v}/m!\) on \(v\ge0\). This follows because now \(x^Tv=\sum u_i\) exactly on the image cone. At a putative failure the box in (10) contributes inside that cone.

**[PROVED] Exact growth rate near zero.** If also \(p=A^{-T}\mathbf1>0\), then for each sufficiently small fixed \(t>0\),
\[
 \lim_{m\to\infty}\frac{-\log(|\det A|Z_m(A,t))}{m+1}
                        =\sum_j\log(1+t x_j).
\]
Indeed \(V_j/(m+1)\) has mean \(1/(1+t x_j)\) and variance \(1/((m+1)(1+t x_j)^2)\) by integration by parts. The inverse transpose applied to the mean vector is strictly positive at zero, hence also for all small \(t\) by continuity. The second moment bound in each of the finitely many coordinates then gives probability tending to one in (11). This proves the limit. Its right derivative at zero is \(s\). In particular, a proof based only on exponential decay of this cone probability at small fixed \(t\) cannot work on the minimal supports. A useful estimate on (5) would need to use the incidences before the change of variables.

## 5. [PROVED] A forced nonreal mode on the same support

Here is a separate restriction on the matrices one must handle in (7). It also applies without any host representation. Suppose (2) holds with \(s\le q\) and \(A\) is q-free. Write \(P=A\operatorname{diag}(x)\), \(r=\lfloor(q-2)/4\rfloor+1\), and \(T_r(z)=(1+z+\cdots+z^{r-1})/r\). Then a nonreal eigenvalue \(\lambda\) of \(P\) satisfies
\[
  |\arg\lambda|>\frac{\pi}{2q},\qquad
  |1-\lambda|\le \frac{2}{r}\sqrt{\frac{8s}{r}}.               \tag{12}
\]
In particular the distance is \(O(1/q)\) with an absolute constant. At small \(q\) the displayed distance bound can exceed the disk diameter.

**Proof.** The matrix is stochastic, so \(1\) is an eigenvalue and all eigenvalues lie in the unit disk by the maximum-coordinate estimate. Counting algebraic multiplicities,
\[
 \sum |\lambda|^2\le\sum_{ij}x_i A_{ij}^2 x_j=s,\qquad
 \sum \lambda^j=0\quad (1\le j\le q).
\]
For the first inequality use the similar matrix with entries \(\sqrt{x_i}A_{ij}\sqrt{x_j}\). An orthonormal change of basis makes it upper triangular by choosing a unit eigenvector and repeating on the complementary compression. Its sum of squared entry moduli is unchanged. The second equality follows from absence of closed walks and triangularization.

Put \(H_r(z)=\sum_{j=2}^{r-1}(1-j/r)z^j\). For \(|z|\le1\),
\[
                 r|zT_r(z)|^2\le 8|z|^2+2\Re H_r(z).            \tag{13}
\]
Indeed \(1+2\Re\sum_{j=1}^{r-1}(1-j/r)z^j-r|T_r(z)|^2\) equals
\((1-|z|^2)\sum_{j=1}^{r-1}|1+\dots+z^{j-1}|^2/r\), by expansion. If \(|z|\ge1/2\), use \(1+2|z|\le8|z|^2\) and \(|zT_r|\le|T_r|\). For \(|z|<1/2\), use \(|H_r|\le2|z|^2\) and \(|T_r|\le2/r\). Hence \(\sum|\lambda T_r(\lambda)|^2\le8s/r\).

Now \(z^2T_r(z)^4\) has nonnegative coefficients and degrees from 2 through at most \(q\). Its trace sum vanishes, and one Perron term contributes 1. The terms with negative real part must contribute at least 1 in total modulus. Each corresponding eigenvalue is nonreal, since the polynomial is nonnegative on the real axis. It lies outside \(|\arg z|\le\pi/(2q)\), since every monomial has nonnegative real part in that sector. Over these eigenvalues the total modulus is at most \((8s/r)\max |T_r(\lambda)|^2\). Use \(|T_r(z)|\le2/(r|1-z|)\) to obtain (12).

**[PROVED] Link to the walk observation.** For any stationary law \(\pi\) and \(Pf=\lambda f\) normalized by \(\sum\pi_i |f_i|^2=1\), a stationary walk satisfies
\[
 \mathbb E|f(X_j)-\lambda^j f(X_0)|^2=1-|\lambda|^{2j}.
\]
Expand the square using the conditional mean \(P^j f\). A stationary law exists by taking a convergent subsequence of Cesàro averages of a starting law, whose one-step difference tends to zero. Its support is closed and hence full here by strong connectivity. This gives a phase observable with a controlled one-step error. It gives no pointwise circular order on the arcs.

## 6. [PROVED] What must be transferred between levels

Fix a first failing depth at the strict threshold \(1/q\), and a minimum strict support there. Write its vertices as \((T_i,U_i)\) over the preceding graph \(G\), and use \(x,p,s\) from (2). The two sides of each pair are nonempty by strong connectivity. Write \(W=\bigcup_j T_j\). The following test permits different representatives on different occurrences of the same letter.

For each \(j\) choose a nonempty \(W_j\subseteq T_j\), set \(W'=\bigcup_j W_j\), and choose distributions \(\theta_j\) on \(W_j\). On the parent use the mass
\[
             y_v=\sum_j x_j\theta_j(v),\qquad \sum y_v=s .
\]
For \(u\in T_i\cap W'\) define
\[
 D_i(u)=\sum_{j:i\to j}x_j\theta_j(W_j\setminus O_G(u)),\qquad
 E_i(u)=\sum_{j:i\not\to j} x_j\theta_j(O_G(u)).
\]
Here the second sum includes \(j=i\). Since \(Ax=\mathbf1\), exactly
\[
                 y(O_G(u))=1-D_i(u)+E_i(u).                   \tag{14}
\]
In particular the difference is independent of the choice of \(i\) containing \(u\). Every choice of the \(W_j\) and the distributions must have a used \(u\) with
\[
                 D_i(u)-E_i(u)\ \ge\ 1-s/q>0.                  \tag{15}
\]
Otherwise the normalized law passes the strict test at the preceding level. There is also a **single law** \(\alpha\) on \(W'\), valid for every choice of the distributions on these fixed sets, such that
\[
 \sum_j x_j\max_{v\in W_j}\alpha(I_G(v)\cap W')\le s/q.         \tag{16}
\]
Indeed take the convex hull of all vectors of row masses on \(W'\) obtained by varying the distributions. It is compact and convex and misses the open orthant of scores strictly above \(s/q\). Separate from scores at least \(s/q+1/l\) by the closest-pair proof of §4.1 with inequalities reversed. Normalize the nonnegative separator and take a convergent subsequence as \(l\to\infty\). Maximizing the average row score independently in each \(j\) gives (16). Conversely (16) prevents a simultaneous strict improvement on \(W'\). Reversing the graph interchanges the two sides of the pairs and uses \(p\). For the reverse version one must know the previous level also passes the reverse test. This holds here because reflection reverses \(G_0\), and an arc-reversing bijection induces one on maximal pairs by swapping their two images.

### 6.1. [PROVED] A simultaneous alternative for all choices of representatives

Here is a version allowing the masses of the letters themselves to change. It first uses only those parent arcs guaranteed for **every** source representative. This restriction makes it possible to eliminate all the distributions in one step.

Let \(b>0\), let \(A\) be minimal for the strict test at \(b\), and let \(H=(A-bJ)^{-1}\). Suppose each head \(j\) has a nonempty set \(T_j\) of representatives. On their union \(W\) give each \(v\) a column \(B_v\) of guaranteed incidences, with \(0\le B_v\le A_{:j}\) for every \(j\) such that \(v\in T_j\). In the tower put \((B_v)_i=[v\in U_i]\). This is exactly the test that every member of \(T_i\) points to \(v\), by maximality. Call \(v\) private to \(j\) if it belongs to \(T_j\) alone.

Exactly one of the following two outcomes occurs.

1. There are **private** representatives \(g(j)\in T_j\) and a law \(w\) such that \(\sum_j w_j B_{g(j)}>b\mathbf1\).
2. There is a single law \(\alpha\) on the rows such that
\[
              \alpha^TA_{:j}\ge b\quad\text{for all }j,\qquad
              \alpha^TB_v\le b\quad\text{for all }v\in W .      \tag{17}
\]

Moreover outcome 1 occurs whenever **any** law \(z\) on \(W\) has \(Bz>b\mathbf1\). To see this, rescale such a law to a nonnegative vector \(a\) with \(Ba\ge\mathbf1\), \(\sum a_v<1/b\). If more than \(h\) columns are used, take a nonzero dependence supported on them and choose its sign to make its coordinate sum nonpositive. Move along it until a positive coordinate vanishes. This keeps \(Ba\) and never increases the sum. Repeat to obtain at most \(h\) columns and renormalize. Assign each used representative to any head that admits it. Moving its mass to that head only increases row scores in \(A\). Every assignment must use all \(h\) heads, since otherwise restriction gives a strict test on a proper principal support. Thus exactly \(h\) columns are used, and each is private, since moving a shared column to a different admissible head would omit one head.

For the stronger first inequality in (17), put \(d_{jv}=A_{:j}-B_v\) for \(v\in T_j\). Consider the convex hull of
\[
                       e_j-Hd_{jv}.                           \tag{18}
\]
If it misses the strictly positive orthant, the separation argument of (16) gives a nonzero \(r\ge0\) with \(r^T(e_j-Hd_{jv})\le0\) for all choices. Normalize \(r^TH\) to a law \(\alpha^T\). Before normalization its product with \(A-bJ\) is \(r^T\ge0\), and its product with \(B_v-b\mathbf1\) is nonpositive by (18). This proves (17).

Otherwise take convex weights on the pairs \((j,v)\) giving a strictly positive vector in (18). Let \(a_j\) be their totals per head, and let \(D_{:j}\) be the conditional average of \(d_{jv}\) there, chosen arbitrarily among the available columns at zero mass. Then \(a>HDa\ge0\), so all heads actually have positive mass. In the norm \(\|u\|_a=\max_i |u_i|/a_i\), \(HD\) contracts by at most \(\max_i(HDa)_i/a_i<1\). Thus
\[
                 w=\sum_{k\ge0}(HD)^kH\mathbf1>0,\qquad
                 (A-D-bJ)w=\mathbf1 .
\]
Normalizing \(w\) and distributing it by the conditional weights gives a strict law on \(B\). The preceding argument makes it private and deterministic after reweighting. This cannot coexist with (17). This proves the alternative.

**[PROVED] Exact deletion test.** For any fixed nonnegative loss matrix \(D\le A\), \(A-D\) passes the strict test at \(b\) on some support if and only if there exists \(a>HDa\ge0\). Indeed a strict test must use every head by minimality of \(A\). Multiply its strict inequality by \(H\), which is nonnegative with no zero rows. The converse is the series proof above. Equivalently the spectral radius of \(HD\) is less than one. Necessity follows from the contracting norm. For sufficiency, triangularize as in §5 and rescale the triangular basis by successive powers of a small positive number to make every strictly upper entry arbitrarily small. The resulting maximum absolute row sum is below one, so \(\sum_{k\ge0}(HD)^k\mathbf1\) converges and supplies \(a\). Thus losses along an entire sequence of incidences can be tested together.

### 6.2. [PROVED] What a first failure forces in both directions

At a first failing level, outcome 1 would send a strict law to the parent via \(j\mapsto g(j)\), since \(g(i)\in T_i\) guarantees the indicated arcs. Hence (17) holds at \(b=1/q\). In fact it holds at **every** \(1/q<b<1/s\), since \(x/s\) still witnesses strictness and the proper subsets still fail it. At each such \(b\) every certificate in (17) has full support. Otherwise the first inequalities give a strict test at \(1/q\) on a proper subset in reverse. A strict test on a reversed subset implies a forward one there, by taking a minimal reversed support and using its transpose vector in (2). This also proves the minimality needed to apply the entire alternative in reverse, with \(T,U\) interchanged. At \(b=1/q\) one can still conclude \(|\operatorname{supp}\alpha|\ge q+1\), since every column in that support receives a positive arc from the support and following incoming arcs must give a cycle.

For **every** selector \(g\), even one chosen after seeing \(\alpha\), one and the same law forces
\[
 \sum_j x_j\sum_{i:\,i\to j,\ g(j)\notin U_i}\alpha_i
      \ \ge\ \sum_j x_j(\alpha^TA_{:j}-b)=1-bs .               \tag{19}
\]
This uses \(Ax=\mathbf1\) and (17). Thus searching for better random representatives under the common-arc rule cannot settle a first failure. A descent proof must use additional parent arcs, change the presentation of the support, or exclude these simultaneous certificates using the structure of earlier levels. In (14) an arc can contribute even when only the **chosen** member of \(T_i\) sees its endpoint. This is precisely the information discarded in (17).

### 6.3. [PROVED] An additional test at the maximum of a level

At a first failing depth there is another useful choice of support. Maximize the minimum supported out-mass over the **whole level**, writing \(\beta>1/q\) for its maximum. This exists by maximizing the minimum over each fixed nonempty set on its closed simplex, then dropping zero coordinates. Choose a smallest support attaining the maximum. It may differ from the smallest support strict at \(1/q\). Let \(b_*\) be the maximum of \(1/q\) and the best values on its nonempty proper subsets. Then \(b_*<\beta\). For \(b_*<b<\beta\), §1 gives the same \(A,x,p,s\) throughout the interval. In fact \(1/s=\beta\), since the normalized \(x\) attains \(1/s\) and \(1/s>b\) for all these \(b\). The certificate and loss bound (17)–(19) apply throughout this interval, with full support of the separating laws by the proper-subset bound at \(b_*\).

For any complete pair \(S\times R\) in the parent, one necessarily has
\[
 \min\left\{
    \sum_{i:U_i\cap S\ne\varnothing}p_i,\ 
    \sum_{j:T_j\cap R\ne\varnothing}x_j
 \right\}\le1 .                                               \tag{20}
\]
The pair can be enlarged to a vertex of the level. If it is already in the optimal support after enlargement, both enlarged scores are one. Otherwise apply the following more general perturbation result.

Take arbitrary distinct outside vertices of this level and write the induced adjacency in blocks \(\left(\begin{smallmatrix}A&B\\ C&D\end{smallmatrix}\right)\). There is no nonzero vector \(z\ge0\) on the outside vertices with all of
\[
 \begin{split}
       p^TBz&>\mathbf1^Tz,\\
       (Cx)_i&\ge1\quad (z_i>0),\\
       ((D-CA^{-1}B)z)_i&\ge0\quad(z_i>0,\ (Cx)_i=1).
 \end{split}                                                  \tag{21}
\]
Indeed assign masses \(x-\epsilon A^{-1}Bz\) on the old support and \(\epsilon z\) outside. For small positive \(\epsilon\) the old masses remain positive. All old scores are one, and all used new scores are at least one by the last two lines. Total mass is \(s+\epsilon(\mathbf1^Tz-p^TBz)<s\), so normalizing beats \(\beta\). If both scores in (20) exceeded one, a single enlarged vertex with unit outside mass would satisfy (21), a contradiction. In the tie case, (21) still tests the signed interaction of multiple new vertices.

**[PLAN] A concrete alternative to descent.** Work with this maximizing support. For every subset \(S\) of the parent, it suffices in (20) to take \(R=C(S)\), since all other admissible right sides are contained in it. Compute the inclusion-minimal \(S\) whose first score exceeds one. Every such \(S\) must have second score at most one. The minimal sets suffice by monotonicity in opposite directions. For ties retain the corresponding maximal pairs and apply (21) jointly, using the actual arcs between them. This gives a way to search for a contradiction entirely at one level. It uses parent intersections even between vertices absent from the original support.

**[CONJECTURE] A sufficient local-to-global claim.** At a positive level, for every induced antichain with (2) for some \(b>1/q\), either some proper subset already supports minimum out-mass at least \(1/s\), or there is a complete pair violating (20), or there are outside vertices and a vector satisfying (21). This would rule out a smallest maximizing support at the first failing level. The unresolved point is to force one of these alternatives from the recursive structure of the parent. The argument does not assume that a failed search for a single pair decides the joint test.

**[PLAN] The next induction.** Use (5) to group words by how their occurrences can be represented in the previous alphabet. For a head \(j\), a list of tails using that letter has a common representative precisely when their \(U_i\)'s meet \(T_j\) simultaneously. Individual incidences only give pairwise tests against \(T_j\). Keep the entire list of subsets \(U_i\cap T_j\) with multiplicities. For a trial \(W_j\), compute all parent arcs in (14), including the extra hits \(E_i\). Replacing those hits by zero weakens the desired descent. Inequality (16) certifies infeasibility for a particular choice of the sets. The choice of sets can remove rows from the parent. A single optimization requiring every parent row to improve would impose additional constraints.

**[CONJECTURE] A sufficient induction step.** At every positive level of the tower, for every strongly connected antichain satisfying (2) at \(b=1/q\), at least one orientation admits nonempty \(W_j\) for which
\[
    \min_{\alpha\in\Delta(W')}\sum_j x_j\max_{v\in W_j}
                   \alpha(I_G(v)\cap W')>s/q
\]
with the corresponding transposed data in the reverse orientation. By (16) this excludes a first failure. This claim concerns the tower specifically. It has no independent proof here. It would be circular to choose the parent law by assuming that a bad parent already exists.

**[PLAN] Relation to DATG.** The sign in §1 strengthens the minimality information of [module 5](../../../LeanCH/DATG/AllQTower.lean). The tower uses walk windows before any endpoints are identified, in the spirit of [modules 27–28](../../../LeanCH/DATG/WalkCovarianceAndWitnessBridge.lean). The word sum tracks all multiplicities with positive coefficients. Section 1 uses the cancellations in the signed cover expansion only on a minimal support. The graph-level induction goes directly to the literal target. No implication from an Eulerian or a fixed-cutoff bound to unrestricted CH is assumed. The earlier [minimum-fragment analysis](../astra_c5_atoms_allq_pb_oai/report.md) is a reason to preserve the same target at all incidences. The [inverse and reversal audit](file:///mnt/c/Users/briel/ch-corpus/drive/CH_ReversalAudit_20261109.md) supplies prior context for the support argument. The proofs here do not use its results as black boxes.

## 7. [PROVED] Finite checks and their scope

The deterministic [verifier](verify_full_ch.py) uses the Python standard library, integer bit sets, rational arithmetic and a fixed seed for the walk samples. Running the following from the repository root produced PASS, exit code 0 and zero warnings.

~~~bash
python3 -B -W error research/dag_ch/astra_full_ch_sovereign/verify_full_ch.py
~~~

| Check | Range or count |
|---|---|
| Mixed cones, determinant expansion and minimal-support controls | All 760 labelled oriented graphs of orders 1 through 4, with 442 minimal supports across the two threshold controls |
| Host construction | Full iterations to depth \(q\) for \(q=3,4,5\), plus 2,940 sampled marker transitions, 3,059 active hulls and 546 mass identities over \(3\le q\le9\) |
| Word coefficients | 60 independent row-series and column-integral comparisons, with cutoff estimates for \(4\le N\le500\) |
| Representative alternative | 32 list systems, 243 selectors and 33 scaled losses on a five-vertex matrix at \(b=3/8\) |
| Outside vertices | 10,880 parent subsets on the first four base circles and three exact perturbation sizes on an enlarged directed 11-cycle |
| Spectral argument | 1,356 rational complex disk tests and closed-walk trace checks for \(3\le q\le13\) |

The threshold controls exercise the algebra independently of the girth assumptions. The word computations use small degrees, with (7) checked through its scalar estimates. The universal arguments are the proofs above. The finite tests do not verify (6) at every level, prove either conjecture in §6, or establish full CH. No Lean verification was run.
