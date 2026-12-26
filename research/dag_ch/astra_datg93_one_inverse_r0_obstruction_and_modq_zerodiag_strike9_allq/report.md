# Blank rows, deletion discrepancy and positive equality at directed girth

**Pure DATG · Pillar 93 · All-cutoff investigation 9**

## Abstract

The blank-row obstruction has a stronger consequence than existence of a discrepant prime factor. At a minimum failure on the counting boundary, **every** regular filling is itself strong and prime. This conclusion persists through arbitrary sequences of legal row replacements. Among any \(d+1\) one-head omissions at most two transpose equalizers have at most two levels. We derive exact signed tests and exclude entire cyclic and thin-layer classes. A deterministic search finds no spare head in its specified regular domains. The signed minima on the closest tested antichains with one further row short are strictly negative.

If the centered inverse has zero diagonal throughout, at least \(n-1\) deletions have unequal laws, and for even cutoff all do. Three exceptional vertices admit a bounded-exponent lifting argument. Equal minima force excess strictly above \(2q\) for \(q\ge11\). We give a separate arithmetic restriction for unequal minima. At positive equality we improve the two-color threshold when both laws vary and exclude three common primitive weights in arithmetic progression at \(3q+1\). Two constructive weighted criteria separate in both directions on strong prime irregular graphs at every \(q\ge2\).

The unrestricted blank-row test, the simultaneous zero diagonal, existence of an irregular prime positive pair for \(q\ge3\), and general Caccetta–Häggkvist remain unresolved.

## 1. Conventions and the minimum-order argument

The starting questions are [Strike 5, §§4–8](../astra_datg74_prime_positive_tight_rigidity_and_woodbury_strike5_allq/report.md) and [Strike 7, especially §12](../astra_datg83_prime_discrepant_tight_and_cover_bottleneck_strike7_allq/report.md). We call these P74 and P83. The results used in the proofs are derived below. Graphs are finite, nonempty and simple. For integer \(q\ge2\), free means no positive closed directed walk of length at most \(q\), equivalently no cycle of those lengths by taking a shortest closed subwalk. This excludes loops and digons. Use tail rows \(A\), exit and entrance sets \(O_x,I_x\), order \(n\), degrees \(d_x^\pm\), all-ones column \(\mathbf1\), and
\[
 M=I+qA,\qquad N=M-\mathbf1\mathbf1^\top,\qquad
 v_q=\max_{w\in\Delta}\min_i(Mw)_i
     =\min_{p\in\Delta}\max_j(M^\top p)_j.                    \tag{1.1}
\]
Here \(\Delta\) denotes column probabilities and \(x(S)=\sum_{i\in S}x_i\). For (1.1) separate the convex hull of the columns from the open orthant strictly above the first optimum. A separating normal pointing into the orthant has nonnegative coordinates by unboundedness, so normalizes to a probability giving the upper bound. Pairing gives the opposite inequality. Extrema exist by compactness.

Passage \(v_q\le1\) is weighted CH, certified by a dual \(p\in\Delta,\ N^\top p\le0\). Uniform input then gives \(q\delta^+\le n-1\). Failure means \(Nx>0\) for some \(x\ge0\). A positive tight pair consists of positive probabilities with \(Mw=M^\top p=\mathbf1\). Pairing with a positive opponent forces all constraints to bind at any optimum. Since \(M\equiv I\bmod q\), also on all principal sets, these solutions are unique. The adjugate applied on either side to ones has entries \(1\bmod q\), so no coordinate of an equalizer with load one vanishes. Rational congruences here and below use denominators coprime to the modulus. At \(q=2\), orientation gives \(x^\top Mx\le(\sum x_i)^2\) for nonnegative \(x\), excluding failure.

A module has identical incidence to every outsider in both directions at all its members. Prime means no proper nonsingleton module. Nonnormal means \(AA^\top\ne A^\top A\). A minimum minimizes order among free failures at the given cutoff and then arc count at that order. We call a graph saturated when every missing nonloop arc creates a forbidden cycle. The phrase “both open antichains” means that no exit set is contained in that of a distinct vertex and likewise for entrance sets. We use both orientations, with
\[
 \delta^\pm=\min d^\pm,\qquad z^\pm=d^\pm-\delta^\pm\mathbf1,\qquad
 r^\pm=n-1-q\delta^\pm,\quad E^\pm=\sum_i z_i^\pm .            \tag{1.2}
\]

**Lemma 1.1 (the boundary family).** At a minimum with \(r^+=0\), put \(d=\delta^+\). Exactly one row \(i\) has degree \(d+1\), all others have degree \(d\), and every deletion of an exit at \(i\) is positive tight with uniform \(w\). Conversely, given a free outdegree-\(d\) positive tight graph at \(n=qd+1\), any safe addition produces a failure. If this order and arc count are the two minima, then all free outdegree-\(d\) graphs obtained by repeatedly replacing **any one row** by a legal row of size \(d\) are positive tight and have a spare legal head somewhere.

**Proof.** At minimum order every strict witness has full support by restriction. If \(Ny\ge0\) and \(y\) has a negative coordinate, add a multiple of \(y\) to a strict witness until the first zero, a contradiction. Applying this to both signs of a kernel vector and then to inverse columns shows \(T=N^{-1}\ge0\). Cofactors give \(\operatorname{adj}N\equiv(1-n)I+\mathbf1\mathbf1^\top\bmod q\) by direct evaluation at \(I-\mathbf1\mathbf1^\top\). Thus all off-diagonal entries are positive, and so are all diagonals for \(n\equiv1\bmod q\). The products \(T\mathbf1,T^\top\mathbf1\) give strict witnesses for both orientations. They give positive equalizers after normalization since applying the centered matrix gives a constant. A proper terminal component would inherit strict failure on restriction, so the graph is strong. Any safe enlargement still fails by monotonicity and has the same order.

At arc minimality an arc \(a\to b\) requires \(qT_{ba}\ge1\), since otherwise deleting it gives the nonnegative inverse
\(T+qT_{:a}T_{b:}/(1-qT_{ba})\) by multiplication. Applying that inverse to ones would still give strict failure. Here \(N\mathbf1=qz^+\), so \(qTz^+=\mathbf1\). At any head of an excess vertex the arc bound already accounts for at least one unit. Strict positivity forces \(z^+=e_i\). Hence \(T_{:i}=\mathbf1/q\), and for any \(j\in O_i\), row \(T_{j:}\) annihilates \(N-qe_i e_j^\top\). Its normalization and the uniform right law prove the deletion claim.

A dual after a safe addition would also pass before it. Uniqueness at positive equality forces the old positive law, which strictly overloads the added column. To change a regular row, add a new desired head and remove an unwanted one. The intermediate graph is a minimum by the two specified minima, so the preceding argument applies. Legal heads are determined by returns stopping on first hitting the tail, hence are independent of that row. The deleted head is now spare. Repeating proves the assertion. \(\square\)

**Theorem 1.2 (primality before contraction).** Any unsaturated free positive tight graph at the least failure order is strong and prime. It has both open antichains and diameter \(q\). This applies to every regular graph in Lemma 1.1. Thus a prime discrepant filling obtained below lives at the original order and retains the uniform side.

**Proof.** A proper terminal component would inherit strict failure on restricting and renormalizing \(w\). For a proper nonsingleton module \(S\), both conditional laws equalize internally because exterior contributions are constant. The two conditional scores coincide by pairing and have value \(v_S\le1\) by order. Collapse \(S\) with its common exterior incidences. The quotient is free since a simple cycle at the collapsed point lifts through any member. The aggregated right law scores one except for \(1+w(S)(1-v_S)\) at the point. A dual exists by order. Pairing forces all its loads to bind since the aggregated column law is positive. The dual is then strictly positive by the adjugate observation, forcing \(v_S=1\). Aggregation of the left law now gives the other equality as well.

Both smaller positive tight graphs are saturated by Lemma 1.1's addition argument. A missing arc within \(S\) is therefore unsafe there. Any other missing arc projects to a missing quotient arc. Its short return lifts by common exterior incidences, prescribing the member of \(S\) if it is an endpoint. So the original graph is saturated, a contradiction.

An inclusion \(O_x\subseteq O_y\) at distinct vertices makes \(y\to x\) safe if absent, since a short return would close by changing its first tail to \(y\). With that arc present \(y\) strictly outscores \(x\) on any positive input. This contradicts positive equalization either in the starting graph or in an enlarged minimum-order failure. The same argument on entrances uses the left equalizers. It applies also to any free enlargement, by the inverse argument of Lemma 1.1. For \(x\ne y\) with \(x\not\to y\), some exit of \(x\) has distance at most \(q-1\) to \(y\). Otherwise every missing arc from \(y\) into \(O_x\) could be added simultaneously, creating a forbidden inclusion. This proves diameter at most \(q\), with equality by the return required at every arc. \(\square\)

## 2. The one-inverse obstruction

Let \(q\ge3,\ d\ge4,\ n=qd+1\). In a free graph \(A_0\) leave \(i\) blank, all other rows of size \(d\). Put \(U=V-\{i\}\) and
\[
 P=\{j\in U:\operatorname{dist}_{A_0}(j,i)\ge q\},\quad m=|P|,
 \quad H=(I+qA_0)^{-1},\quad h=H e_i,\quad b^\top=\mathbf1^\top H .
\]
Infinite distances count. Every subset of \(P\) is legal, since a simple cycle through \(i\) uses a single exit there. Assume \(m\ge d+1\) unless explicitly allowing the boundary \(m=d\). For \(J\in\binom Pd\) use \(M_J\) for the filled matrix and \(p^J=M_J^{-\top}\mathbf1\), initially signed. Write
\[
 c_{jk}=q(h_j b_k/b_i-H_{jk}),\quad
 R^J_k=b_k/b_i+\sum_{j\in J}c_{jk},\quad
 L_k=b_k/b_i+\sum_{\nu=1}^d c_{(\nu)k},                         \tag{2.1}
\]
sorting over \(P\) increasingly, and defining \(c\) on all vertices for identities. Call \(L_k>0\) for all \(k\ne i\) the test (P83, 12.1).

### 2.1. Conservation and the exact signed alternative

**Theorem 2.1.** With \(B=(I+qA_0-\mathbf1\mathbf1^\top)[U,U]\) we have
\[
\begin{aligned}
 H\mathbf1&=(\mathbf1+(n-1)h)/n,&
 b(V)&=1+(n-1)b_i/n,\\
 c_{ji}&=0,\quad c_{i:}=q(b^\top/b_i-e_i^\top),&
 \sum_j c_{jk}&=0,\qquad \sum_k c_{jk}=q(h_j/b_i-1/n),\\
 R_i^J&=1,\qquad R^J=p^J/p_i^J,&
 R^J(V)&=(1+q h(J))/b_i=1/p_i^J,\\
 (R_U^J)^\top B&=(\mathbf1_U-q\mathbf1_J)^\top,&
 c_{j,U}B&=q(\mathbf1_U^\top/n-e_j^\top)\quad(j\in U).
\end{aligned}                                                   \tag{2.2}
\]
The test is equivalent to positivity of every \(p^J\). It is also equivalent to the following single implication for **all signed** \(f\) with \(f_i=0\):
\[
 0\ne f,\quad f_x+q f(O_x)\ge f(V)\ (x\ne i)
 \quad\Longrightarrow\quad f(V)>q\max_{J\in\binom Pd} f(J).
                                                                    \tag{2.3}
\]
The matrix \(c[U,U]\) is nonsingular. In particular the normalized laws \(R^J\) span an affine space of dimension \(m-1\) when \(m>d\).

**Proof.** The blank matrix applied to ones gives \(n\mathbf1-(n-1)e_i\). Multiply by \(H\) and sum to get the first line. Substitution gives the second, using \(H_{i:}=e_i^\top\). The filled equation gives \((p^J)^\top=b^\top-qp_i^J\mathbf1_J^\top H\), whose entry \(i\) gives the stated scalar. The sum of \(p^J\) is one since \(M_J\mathbf1=n\mathbf1\). Thus positivity of the ratios is sufficient as well as necessary. Minimizing one column at a time is exact. Removing row and column \(i\) in the centered equation gives the first identity on the last line. For the second, multiply the definition of \(c_{j:}\) by the blank matrix, then subtract its row sum in every column.

Now \(B\) is invertible since \(\det B\equiv1-|U|\equiv1\bmod q\). The matrix with rows on the far right of (2.2) is invertible since \(|U|<n\). The differences of \(d\)-subset indicators span all zero-sum vectors on \(P\), by exchanging one head. This proves the dimension. Finally \(B f_U\) ranges over the entire nonnegative orthant under the weak inequalities in (2.3). The last line of (2.2) pairs this vector with \(R_U^J\) to give \(f(V)-q f(J)\). Test on the unit vectors for necessity of each strict sign in the converse. \(\square\)

**Corollary 2.2 (integer obstructions).** For \(1\le t<d\), take any set \(W\subset V\) of size \(qt+1\). If every nonblank row hits \(W\) at most \(t\) times, the test requires
\[
               |P\cap W|\ \ge\ m-d+t+1 .                         \tag{2.4}
\]
In particular \(m\le d+(q-1)t-[i\in W]\). For \(t=1\) one may take any \(q+1\) columns with pairwise disjoint blank predecessor sets. Dually, if every nonblank row hits \(W\) at least \(t\) times on \(W\) and at least \(t+1\) times off \(W\), then \(|P\cap W|\le t\).

**Proof.** On a regular filling, pairing the scores of \(\mathbf1_W\) with a positive left equalizer gives \(|W|\). In the first case a filling hitting \(W\) at most \(t\) times gives all scores at most \(|W|\), and strictly less outside \(W\). Minimizing the intersection gives (2.4). In the second case any choice hitting \(W\) at least \(t+1\) times gives all scores at least \(|W|\) with a strict score at \(i\). The same obstructions follow from (2.3) by shifting either sign of the indicator to vanish at \(i\), since centered regular rows kill constants. \(\square\)

To use (2.3) on a rational direction one only needs the \(d\) largest entries on \(P\). For example on \(f=\mathbf1_X-\mathbf1_Y\), for disjoint \(X,Y\subset U\), the maximum is
\(\min(d,|P\cap X|)-\max(0,d-m+|P\cap Y|)\), by taking positives first and negatives last. No point of zero mass is allowed in (12.1).

### 2.2. Residues and the number of laws with few levels

Write \(a=A_0^\top\mathbf1\). For any integer \(s\ge1\),
\[
 H\equiv\sum_{\ell=0}^{s-1}(-q)^\ell A_0^\ell\pmod{q^s},\quad
 b_k/b_i\equiv1+q(a_i-a_k)+q^2\big[((A_0^\top)^2\mathbf1)_k
 -((A_0^\top)^2\mathbf1)_i+a_i^2-a_i a_k\big]\pmod{q^3}.          \tag{2.5}
\]
The first congruence follows by multiplication and the second by division of the column sums. For \(j\in P\), \(h_j\equiv0\bmod q^q\) and \(c_{jk}\equiv-qH_{jk}\bmod q^{q+1}\), by absence of short returns. Thus all \(p_i^J\equiv b_i\bmod q^{q+1}\). Applying the same expansion to the filling gives
\[
 p_k^J\equiv 1-q(a_k+[k\in J])\pmod{q^2}.                         \tag{2.6}
\]
The filled equation and the congruence for its coordinate at the blank tail give
\[
             p_k^J\equiv b_k-q b_i\sum_{j\in J}H_{jk}
                    \pmod{q^{q+2}} .                              \tag{2.7}
\]
Every diagonal of \(H\) is one modulo \(q^{q+1}\) by freeness, as is the determinant of each blank or filled uncentered matrix, since a nonidentity permutation term contains a cycle. In particular unequal indegrees modulo \(q\) force unequal weights.

**Theorem 2.3 (number of two-level solutions).** Among **all** fillings at most one has fewer than three distinct indegrees. Consequently all others have at least three stable colors. For those with indegree spread below \(q\), three different indegrees force three different entries of \(p^J\). Without any spread condition, if the nonblank rows are distinct, then among the \(d+1\) omissions from any fixed \(D\in\binom P{d+1}\) at most **two** have at most two different entries of \(p^J\). Consequently at least
\[
            \left\lceil\frac{d-1}{d+1}\binom md\right\rceil       \tag{2.8}
\]
fillings have three or more left levels. Positivity is unnecessary for these bounds.

**Proof.** Two indegrees in a regular filling straddle their integer mean \(d\) strictly. Between two fillings every indegree changes by at most one, and some vertex stays unchanged since \(n>2d\). Thus two two-valued profiles would have the same low and high classes, with one level unchanged and hence both by the mean. This fixes the filling. A uniform profile and a two-valued one cannot share an unchanged vertex. The stable-color statement follows at the first degree refinement, and the spread assertion follows from (2.6).

Write \(y\) for the indegrees with the whole \(D\) installed and abbreviate the law omitting \(s\) by \(p^s\). Call an omission small if \(p^s\) has at most two levels. Its degrees \(y-e_s\) have at most two residues modulo \(q\). Suppose three distinct omissions are small. Then \(y\) itself has at most two residues. Indeed a decrease can remove at most one residue, and from three residues each of the three omissions would have to remove a singleton class, impossible at \(n>3\).

At least two of the three omitted vertices have the same residue \(r\). After either omission both \(r,r-1\) occur, and every original residue belongs to this pair. Put \(H_*=\{x:y_x\equiv r-1\bmod q\}\). By (2.6) and normalization, each small omission of residue \(r\) has the exact form
\[
 p^s=\mathbf1/n+\lambda_s\left(\mathbf1_{H_*\cup\{s\}}-
                    (|H_*|+1)\mathbf1/n\right),\qquad\lambda_s\ne0 . \tag{2.9}
\]
For a fixed column \(k\ne s\) with \(y_k\ne d\), its equation has constant residual \(q(y_k-d)/n\ne0\) after inserting the uniform term. The multiplier of \(\lambda_s\) depends on \(s\) only through \([s\to k]\), since column \(k\) is unchanged. Therefore two such omissions with matching incidence to \(k\) have equal multipliers \(\lambda_s=\lambda_t\). Subtract their equations outside columns \(s,t\). Equation (2.9) forces rows \(s,t\) identical there. Equal row sizes and absence of a digon force identical rows everywhere, impossible.

If all three omissions have residue \(r\), some \(k\) outside the three has \(y_k\ne d\). Otherwise \(d\equiv r\) or \(r-1\), and \(1=\sum(y_x-d)\equiv3(r-d)\) would be zero or three modulo \(q\), impossible. Two of the three agree at \(k\). If the third omission has residue \(r-1\), it is the only vertex of that residue, since its decrease introduces \(r-2\). Summing \(y\) gives \(r\equiv d+2\), so all \(y_k\ne d\). There is a column outside the first two vertices missed by both their rows since \(n-2>2d\). This again gives equal multipliers. Double count incidences between \(d\)-subsets and their \((d+1)\)-extensions to obtain (2.8). \(\square\)

In particular, at a minimum on this boundary all but at most one filling are **strong prime discrepant** examples with uniform right law, and (2.8) forces a large subfamily with at least three left levels. Equal laws would require all indegrees \(d\). Each discrepant example is nonnormal by the argument in §4.1.

## 3. Distance, cyclic orders and the exact search

### 3.1. Return shells and an obstruction at a high column

**Proposition 3.1.** Suppose (12.1) holds and put \(b_*=\min_x a_x\) for the blank indegrees. Then \(b_*\ge1\) and
\[
 m\le qd-\max\left\{q-1,\ \lfloor(q-1)/2\rfloor b_*,
                  \ 2(q-1)[b_*\ge2]\right\}.                     \tag{3.1}
\]
At a minimum on the boundary one has \(b_*\ge2\), the blank incoming sets are an antichain, and all of \(P\) lies at distance exactly \(q\) to \(i\). With \(L_j^{\rm ret}\) the exact return layers, \(1\le j\le q\), each point of \(P\) hits \(L_{q-1}^{\rm ret}\), and
\[
 \#\{y\in P:\operatorname{dist}_{A_0}(y,x)\le q-1\}\ge m-d+1
                    \qquad(x\ne i).                              \tag{3.2}
\]
In particular \(|O_x\cap P|\le d-1\) for \(x\ne i\).

**Proof.** Each head can be omitted. A zero indegree would require mass one in a positive probability. In the reverse of a regular filling the positive ball of radius \(q-1\) at \(i\) has size \(qd-m\) and minimum ambient outdegree at least \(b_*\). Walking gives \(q-1\) points, and §6.1 gives \(2(q-1)\) when \(b_*\ge2\). For the remaining bound take \(b_*\) copies of the root and the positive ball. Copy the root exits, keep the old rows at distances \(1,\ldots,q-2\) and reset each last-layer row to all copies. This has degree floor \(b_*\) and cutoff \(q-1\), since a cycle through a copy uses at least \(q\) steps and every other cycle was present. The stationary estimate of §6.1 gives the bound after subtracting the copies.

At a minimum use Theorem 1.2 on all fillings. A singleton incoming set would force its member to have only one exit by the incoming antichain, impossible. An inclusion in the blank incoming sets survives upon omitting the head of the smaller set. Shortest returns to \(i\) never use its row. Conversely shortest paths from \(i\) to \(x\) must, after the first step, stay off \(i\). Every \(d\)-set must therefore contain a starting point as in (3.2), with distance zero permitted. Members of \(O_x\cap P\) cannot be such starting points by freeness. \(\square\)

**Theorem 3.2 (a forced internal cycle).** Install **all** \(P\) at \(i\), obtaining \(G\). This result only needs freeness and the specified row sizes. Write \(s=m-d>0\), take any \(x\), let \(F_j\) be its forward ball through \(j\) steps including \(x\), and put \(l_j=|F_j\setminus F_{j-1}|\). Then
\[
 \sum_{j=2}^{q-1}(d-l_j)_+
    \ \ge\ d_x^-(G)-d+s[x=i]+\sum_{j=2}^{q-1}(l_j-d)_+ .          \tag{3.3}
\]
For every term \(a=d-l_j>0\) the induced graph on \(F_{j-1}\) has minimum outdegree at least \(a\), and
\[
 |F_{j-1}|\ \ge\
 \max\{q+a,\ (\lfloor q/2\rfloor+1)a,\ (2q+1)[a\ge2]\}.          \tag{3.4}
\]
At least one vertex has indegree greater than \(d\). At **each** such vertex, \(F_{q-2}\) contains a directed cycle. Thus one acyclic such ball excludes the entire proposed blank graph. The conclusion also applies at \(i\) if \(a_i+s>d\).

**Proof.** The positive \((q-1)\)-ball avoids all predecessors and the root. Its first layer has size \(d+s[x=i]\), giving (3.3) by subtraction. All exits from \(F_{j-1}\) land in \(F_j\), proving the internal degree bound. In the induced graph choose a vertex of indegree at least \(a\). Its \(q-1\) successive endpoints, itself and its predecessors are disjoint. The other two bounds are §6.1. Positive minimum outdegree gives a cycle. The full indegree sum is \(nd+s\). \(\square\)

There is a stronger bound at a minimum. For any \(W\) with \(2\le |W|<n\) and \(b=|O_G(W)\setminus W|\),
\[
                      |W|\ge q(d-b)+2.                            \tag{3.5}
\]
Indeed restrict any regular filling to \(W\). Internal degree is at least \(d-b\). Order minimality and uniform input give \(|W|\ge q(d-b)+1\). At equality a dual on \(W\) must bind everywhere by pairing with the uniform law, hence is positive by adjugate residues. Thus every row has internal degree exactly \(d-b\) and sends to every one of the \(b\) outside heads. Collapsing \(W\) in the filling is safe since an excursion returning to a member of \(W\) can start at that same member. The quotient dual exists by order and the aggregated uniform right law scores at least one throughout, with strict inequality at any exterior vertex hitting some but not all of \(W\). Pairing forces all quotient loads to bind, hence its dual is positive and no strict score is possible. This makes \(W\) a module, contradicting Theorem 1.2. This proves (3.5). In particular use \(W=F_{j-1}\) in (3.3) or \(W=\bigcup_{k>j}L_k^{\rm ret}\) in the return shells. For the latter the boundary lies in \(L_j^{\rm ret}\), so
\[
                 q|L_j^{\rm ret}|\ge 2+\sum_{k=1}^j |L_k^{\rm ret}|
                       \qquad(1\le j<q).                         \tag{3.6}
\]
Equations (3.5)–(3.6) use minimum order, whereas (3.3)–(3.4) use no positivity.

### 3.2. A cyclic order allowing missing steps

**Theorem 3.3 (two-step reach across a skipped position).** On \(n=qd+1\) cyclically ordered vertices suppose a free graph has minimum outdegree at least \(d\). Fix \(x\). If every arc that passes strictly over \(x\) in its forward circular interval has its tail at distance at most two **to** \(x\), then \(d_x^-\le d\). If this condition holds at every vertex, the graph consists exactly of steps \(1,\ldots,d\).

**Proof.** Unroll from \(x\) at coordinate zero, using positive jumps in \([1,n-1]\). No walk of length at most \(q-1\) can reach coordinate \(n\) or higher. An exact hit violates freeness. At the first strict crossing, the prefix to its tail has length at most \(q-2\) and can close in at most two more steps. The crossing tail is distinct from \(x\), since one jump from zero cannot cross.

Among the reached coordinates through \(k-1\) steps take the largest. All its at least \(d\) exits advance to distinct new positions, for \(1\le k\le q-1\). Thus there are at least \((q-1)d\) positive endpoints, none predecessors of \(x\). This gives the bound. If it holds everywhere, counting makes both degrees \(d\) and every growth step exact. A hole strictly between a root and its farthest exit would fill by step two by the stated condition at the hole. This adds a point besides the \(d\) new ones counted from the farthest exit, contradicting exact growth since \(q-1\ge2\). \(\square\)

**Corollary 3.4 (simultaneous missing jumps).** Let \(1\le t,\ 4t\le d+1\). Retain all forward steps \(1,\ldots,h\) with \(h=d-t\). At minimum outdegree \(d\) and order \(qd+1\), freeness forces the full interval. In particular the full graph \(G\) of Theorem 3.2 cannot retain this shorter interval in **any** cyclic order. This allows \(t\) growing linearly with \(d\) in place of the single last jump in P83, Theorem 5.1.

**Proof.** Each tail has a maximum jump \(d+s_x\) with \(s_x\ge0\). Write \(M_*=\max s_x\). Its return along short steps has length in coordinates \((q-1)d+1-M_*\), which must exceed \((q-1)h\). Thus \(M_*\le(q-1)t\). Suppose \(M_*>t\). Follow maximum jumps starting at a maximizing tail, and let \(S_k\) be the sum of their excesses. Put \(a=\lfloor(M_*-1)/t\rfloor\ge1\). The first \(k\) with \(S_k>(q-k)t\) satisfies \(2\le k\le q-a\). At that crossing,
\[
 (q-k)t+1\le S_k\le(q-k+1)t+M_*\le(q-k)d+1.                    \tag{3.7}
\]
Indeed \(h\ge3t-1\) and \(ah\ge(a+2)t-1\ge t+M_*-1\). Thus the remaining distance to complete one turn is between zero and \((q-k)h\). It can be paid with at most \(q-k\) short steps, a contradiction. So every jump is at most \(d+t=h+2t\le2h+1\). Every skipped point can be reached in at most two short steps, and Theorem 3.3 finishes. \(\square\)

The local version at \(x\) is useful without a retained backbone. At every high column in **every** cyclic order there must be an arc passing over it from a tail with no one- or two-step route to it. Neither a Hamilton cycle nor a group action is needed for this statement.

### 3.3. Deterministic search at the first spare head

The following is an exhaustive search within explicit masks. On \(\mathbb Z_n\) choose every set \(B_0\) of \(d-\ell\) nonzero displacements containing 1, for \(\ell=1,2\). Keep the free Cayley graphs. Let \(C\) be the additional displacements legal at zero. For \(\ell=2\) retain only masks with \(|C|\le5\). At zero add \(\ell+1\) elements of \(C\). At every other tail independently add \(\ell\) permitted translates of these optional displacements. The other rows need have no common symmetry. A blank graph represented in this domain has the mask at every nonblank tail and \(B_0\subseteq P\). Given those conditions, any spare head is detected, since one can install \(d+1\) heads including \(B_0\). No antichain restriction is needed for the zero counts.

At a partial assignment the available extra heads at a tail are exactly its optional translates missing from its reverse ball through \(q-1\). Choose a remaining tail minimizing their count, breaking ties by label. Try every allowed subset. Insufficient availability cannot be repaired by adding more arcs. Same-tail insertions are safe simultaneously, so induction on the unassigned rows proves completeness. The initial mask test forms the sums of one through \(q-1\) steps modulo \(n\), rejecting a zero sum or the negative of a mask step. This is exact by translation. The number of nodes counts recursive calls after choosing zero's row, including rejected calls.

Two controls use the same algorithm. The **boundary** gives zero only \(\ell\) extras. The **short** control gives zero its spare head and exactly one other tail one fewer extra. The latter deficiency is tried at every possible position, pruning only when it cannot cover all currently short rows. Blank zero again and deduplicate labeled matrices within each run. Test the nonblank antichain by ordinary inclusion. In the table \(B/E\) counts retained masks and masks allowing the initial spare choice, \(N\) counts spare-search nodes, \(R\) counts distinct boundary outputs, and \(S/A\) counts distinct short outputs and their antichains. A dash denotes a control outside the reported batch. **Every one of the sixteen spare searches has zero outputs.**

| \(q,d\) | \(\ell=1\) \(B/E\) | \(N\) | \(R\) | \(S/A\) | \(\ell=2\) \(B/E\) | \(N\) | \(R\) | \(S/A\) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
|5,4|10/8|199|3|68/4|4/4|37|2|1/1|
|6,4|12/9|247|4|246/6|4/4|44|3|2/2|
|7,4|12/9|509|4|582/6|6/6|46|3|2/2|
|5,5|14/9|230|–|–|23/10|74|3|2/2|
|6,5|20/12|318|5|328/8|27/15|108|5|4/4|
|7,5|10/6|2592|–|–|11/7|48|2|1/1|
|5,6|30/15|253|6|170/10|52/28|156|6|5/5|
|7,6|30/15|1510|6|–|40/28|171|6|–|

Every reported boundary output has an antichain of nonblank rows with \(m=d\) and \(R^J=\mathbf1\). For each short antichain \(m=d+1\). The set of observed values of \(\min_{k\ne i}L_k\) at each parameter is a singleton, listed below. No minimum over an empty class of exact spare candidates is assigned a numerical value.

| \(q,d\) | Exact short-control minimum |
|---|---:|
|5,4| \(-48373812544/43184777861\) |
|6,4| \(-47892779001311/43475617349479\) |
|7,4| \(-74254195006172881550017/68254803961856354157512\) |
|5,5| \(-2169712723031664/1979358315244391\) |
|6,5| \(-15391417774697475493025/14230220239859670543001\) |
|7,5| \(-16352522650379601517252/15272855636329748505719\) |
|5,6| \(-24728495918734247379/22859293570466090726\) |

For reproducibility, the program computes \(\det(I+qA_0)\) and its adjugate by fraction-free elimination on the matrix augmented by the identity. The pivots are leading principal determinants, units modulo \(q\). Each elimination replaces a trailing entry by the pivot times that entry minus its column multiplier times the pivot-row entry, divided exactly by the preceding pivot, initially one. The determinant formula for a bordered minor proves this recurrence by eliminating its common leading square over the rationals and taking the remaining two-by-two determinant. Back substitution multiplies each right side by the final determinant. The verifier checks all divisions and the entire product against the scaled identity. It then sorts the coefficients and independently enumerates every \(d\)-choice, checking every filled column equation on the cleared vector \(R^J\) and comparing **all** coordinate minima. The short control retains the ratio identity from multiplication by \(H\) but loses the automatic probability normalization. Its sign is diagnostic only.

**Proposition 3.5 (the short controls have one shape).** For every reported boundary control, multiplication by a unit of \(\mathbb Z_n\) identifies the graph with the blank interval. In the standard interval coordinates for the short antichains allow also the relabeling that shifts positions forward one step and then interchanges the labels 0 and 1, thus fixing 0, before multiplication by a unit. Each is the blank interval with the additional removal of \(-1\to0\), up to these relabelings. This finite identification is checked by constructing all the indicated images and comparing the entire row tuple. It explains the common minima within each parameter.

Here is a uniform sign proof for this model at **every** \(q\ge3,d\ge4\). The interval is free since \(q\) jumps advance at most \(n-1\). The shortened row has exits \(1,\ldots,d-1\), contained among full length-\(d\) intervals only in the rows at \(-1,0\), so the nonblank antichain survives. Now \(P=\{-1,1,\ldots,d\}\). Indeed the usual positive heads have return distance at least \(q\), and \(-1\) must wrap past zero before returning. From every other nonzero position the remaining distance is in \([2,(q-1)d]\) and can be split into at most \(q-1\) steps ending with a step of size at least two, for instance by taking the largest possible final step first.

For any filling using \(-1\), its predecessor set is the predecessor set of 0 together with \(-d-1\) and 0. Subtract the two equal-load equations, normalizing at 0. This gives
\[
 R^J_{-1}+qR^J_{-d-1}=1-q,\qquad
                         \min_{k\ne0} L_k\le-\frac{q-1}{q+1}.      \tag{3.8}
\]
The proof extends to any blank graph with \(I_i^0\subseteq I_y^0\) at a legal head \(y\). Choosing \(y\) gives \(R_y^J+qR^J(I_y^0\setminus I_i^0)=1-q\), hence an upper bound \((1-q)/(1+q|I_y^0\setminus I_i^0|)\) on the sorted minimum. This is a direct quantitative exclusion even without any order hypothesis.


### 3.4. Why the degree parameter starts at four

For completeness we give the degree-three ball argument from P83 §3.1, which also strengthens (3.1) to \(m\le qd-3(q-1)\) when \(b_*\ge3\). In a graph free at cutoff \(Q\ge3\) with minimum outdegree three, every positive ball through \(k\le Q\) steps has at least \(3k\) vertices. The statement concerns degree three uniformly over the cutoff.

Trim to three exits and take the least failing horizon \(k\) over all such cutoffs. Write \(S_j\) for exact layers and \(X_j=S_1\cup\cdots\cup S_j\). A sink of the acyclic first layer forces \(|S_2|\ge3\). If \(k=3\), put \(|S_2|=3+t\), so \(0\le t\le2\) and \(X_2\) has internal degree floor \(1+t\) since \(|S_3|\le2-t\). Some vertex has at least three internal predecessors when \(t\ge1\), by counting since the first layer retains degree three. At \(t=1\) the degree-two bound in §6.1 through radius two needs \(1+4+3>7\) points, and at \(t=2\) the preceding sink argument needs \(1+6+3>8\). Here each two-ball misses its root and its predecessors.

For \(t=0\) every first-layer sink hits all of \(S_2\) and each sink of the acyclic \(S_2\) must send back to \(S_1\). The head of a back arc has distance at least two inside \(S_1\) to its nearest sink, or there is a return of length at most three. The three vertices must therefore form a path without a skip, and only its first vertex can receive back arcs. This first vertex hits at least two vertices of \(S_2\), each able to follow a path to a sink there and then return. A shortest such return can use at most two points of \(S_2\), since only one lies outside the first vertex's exits. This is impossible.

Now \(k>3\). Set \(F=X_{k-1}\), \(Z=S_k\). Each \(a\in S_1\) reaches at least \(3(k-1)\) points other than itself inside \(X_k\) in at most \(k-1\) steps. It therefore misses at most one other point, including all its predecessors in \(F\). A source \(a\) in \(S_1\) must have a predecessor in \(F\). Otherwise both other vertices miss \(a\), since the penultimate points of their paths would lie in \(F\). A source among those two can have no predecessor in \(F\) besides \(a\). The remaining vertex would miss this second source too, since a path through \(a\) is impossible. Thus the first source has a unique predecessor \(x\in F\setminus S_1\). Also \(Z\ne\varnothing\), for otherwise \(F\) has degree floor three, and some vertex with three predecessors and its \((k-1)\)-ball require \(1+3+3(k-1)>|F|\) vertices.

On \(X_k-\{x\}\) redirect exits from \(F-\{x\}\) into \(x\) to \(a\) instead, and give each member of \(Z\) exactly the exits \(S_1\). Uniqueness of the predecessor and orientation prevent collisions and loops. A cycle through \(Z\) needs at least \(k\) steps by the layer labels. Any other simple cycle uses at most one redirection since all enter \(a\), and expanding it increases length by at most one. This graph is free at cutoff \(k-1\ge3\) and has order at most \(3k-2\). The \((k-1)\)-ball at a member of \(Z\) misses all of \(Z\), so \(|Z|=1\) by minimality. The \((k-2)\)-ball bound then forces every indegree to be at most three, hence exactly three by counting. Yet both other first-layer points have at most one predecessor from \(F\) and one from \(Z\), a contradiction.

Apply this result in reverse for (3.1). For \(d=1,2,3\) in Lemma 1.1, the positive \((q-1)\)-ball in the original orientation has size at least \(d(q-1)\) by walking, §6.1 or this argument. This forces every indegree at most \(d\), contradicting the extra arc. A zero minimum is impossible by strength. Thus the range in §2 covers every minimum on the counting boundary.

### 3.5. A simultaneous constraint on all blank rows

**Theorem 3.6 (maximizing indegree dispersion).** Connect free outdegree-\(d\) graphs on the fixed labels by single legal head exchanges. In any nonsingleton connected component choose \(R\) maximizing \(\Phi=\sum_y h_y^2\), where \(h_y=d_y^-(R)\) in this subsection. There is still a spare head. For any head \(y\) write
\[
 F_y=\{x\ne y:x\not\to y,\ \operatorname{dist}_R(y,x)\ge q\}.
\]
For **every** nonempty \(T_0\subseteq F_y\), choose an arbitrary old exit \(j_x\) at each \(x\in T_0\). Set \(f=|T_0|,\ b_j=\#\{x:j_x=j\}\). Then
\[
 2\sum_{x\in T_0}(h_{j_x}-h_y)\ \ge\ f^2+\sum_j b_j^2
                       \ \ge\ f(f+1).                            \tag{3.9}
\]
Consequently the installed row at every tail is the unique selection of the \(d\) largest indegrees among its legal heads. In particular if \(F_y\ne\varnothing\) then
\[
 |F_y|\le 2(\max h-h_y)-1,\qquad
 |\{x\in F_y:j\in O_x\}|\le (h_j-h_y)_+\quad(j\ne y).             \tag{3.10}
\]
A maximum-indegree column therefore has no missing legal entrance.

**Proof.** No state in a nonsingleton component is isolated. All indicated additions have the same head, so a simple cycle can use only one of them. Their joint installation is safe. Delete the chosen old exits to obtain another state in the component, since sequential exchanges only use arcs of that same free supergraph. The change of \(\Phi\) is \(2fh_y-2\sum b_jh_j+f^2+\sum b_j^2\). Maximality gives (3.9). A single change gives the strict ordering. Use all of \(F_y\) for the first bound of (3.10) and all tails sharing \(j\), paying only at \(j\), for the second. \(\square\)

For a minimum on the boundary, Lemma 1.1 and Theorem 1.2 apply throughout this component. In particular one may demand **simultaneously** the extremal inequalities, a spare head, the antichains, and (12.1) for every row having a spare choice. This conclusion is stronger than applying a separate extremal relabeling at each root.

One further restriction holds if instead we maximize a specified \(h_y\) over the component. Then \(F_y=\varnothing\). Fix a tail \(i\ne y\) with \(y\notin O_i\) and blank it. Let \(D_0\) denote this blank graph, \(P_i\) its legal heads and \(r=\operatorname{dist}_{D_0}(y,i)\). For every \(v\ne y,i\) outside \(I_y\) with \(\operatorname{dist}_{D_0}(y,v)>q-1\),
\[
  \#\{j\in P_i:\operatorname{dist}_{D_0}(j,v)\le q-2-r\}
                              \ \ge\ |P_i|-d+1 .                  \tag{3.11}
\]
Indeed \(r\le q-1\), so the row cannot take \(y\). All its replacements preserve maximality, hence have no missing legal entrance at \(y\). In every replacement there must be a path from \(y\) to \(v\) of length at most \(q-1\). A shortest such path must use the filled row exactly once, so its chosen head belongs to the set counted. Hitting every \(d\)-subset gives the inequality. The two maximizations need not select the same graph.

## 4. Zero diagonal, deletion discrepancy and the first two carries

Here and in §5 let \(q\ge3\). Take a free failure of minimum order and, at that order, minimum arc count. Write \(M=I+qA,\ N=M-J,\ T=N^{-1}\), and assume every \(T_{ii}=0\). All claims in these sections concern this hypothetical case. Put
\[
 d^+=A\mathbf1,\quad d^-=A^\top\mathbf1,\quad K=A-A^\top,\quad
 \delta^\pm=\min d^\pm,\quad z^\pm=d^\pm-\delta^\pm\mathbf1,\quad
 E^\pm=\mathbf1^\top z^\pm,\quad S=\operatorname{supp}(z^++z^-).
\]
Use \(e\) for the arc count. Rational congruences use denominators coprime to the modulus.

### 4.1. Minimum facts and an almost complete discrepancy count

For clarity we derive the minimum facts used below. Every strict witness \(Nx>0,\ x\ge0\) has full support by restriction. If \(Ny\ge0\) and some coordinate of \(y\) is negative, add a positive multiple of \(y\) to \(x\) up to its first zero to contradict this assertion. Applying this to both signs of a null vector and then to the inverse columns proves invertibility and \(T\ge0\). Off-diagonal entries are strictly positive since
\(\operatorname{adj}N\equiv(1-n)I+J\pmod q\), by cofactors of \(I-J\). Both \(T\mathbf1\) and \(T^\top\mathbf1\) therefore give strict witnesses in their respective orientations. A smaller reversed failure could similarly be reduced to minimum order among its induced failures and transposed back, so reversal preserves minimality. Restriction to a terminal strong component proves strength.

Every deletion \(D-i\) has positive tight laws by normalizing the row and column of \(T\) at \(i\), using \(TN=NT=I\) and the zero diagonal. These laws are unique since pairing with the opposite positive law forces equality in every constraint and the uncentered matrix is invertible modulo \(q\). Each deletion is saturated under safe arc insertions. A dual of the enlarged deletion would be the old unique positive dual and overload the new column, whereas a smaller failure is impossible. In a deletion an inclusion \(O_a\subseteq O_b\) of distinct out-rows makes the arc \(b\to a\) safe if absent, because a short return would close even faster on replacing its first tail by \(b\). With this arc present, row \(b\) strictly outscores \(a\) on a positive equalizer. Thus both open families in each deletion are antichains, and so are the original ones by deleting any third vertex. Both minima are at least two. Deleting a unique exit would leave a sink demanding all probability in a positive equalizer on more than one vertex. Reverse for entrances. In fact both are at least three. If \(O_a=\{x,y\}\), removing \(x\) makes \(y\) a private head by the antichain, forcing \(x\to y\) by its original indegree. Removing \(y\) forces the reverse.

For an arc \(a\to b\), if \(qT_{ba}<1\), direct multiplication gives the nonnegative inverse \(T+qT_{:a}T_{b:}/(1-qT_{ba})\) after its removal. Applying it to \(\mathbf1\) contradicts arc minimality. In particular the diagonal equation of \(NT=I\) gives
\((T^\top\mathbf1)_a\ge d_a^+-1\). Write \(X=T\mathbf1\). Since \(T N\mathbf1=\mathbf1\),
\[
 qTz^+=\mathbf1+(n-1-q\delta^+)X.                              \tag{4.1}
\]
If the coefficient of \(X\) were negative, then \(X\le\mathbf1\), contradicting the column sum floor upon summation. Neither high support can have fewer than two vertices by (4.1) at a zero diagonal, also applied in reverse.

**Theorem 4.1.** In at least \(n-1\) deletions the two laws differ. For even \(q\) all \(n\) do. More precisely a common-law deletion at \(i\) requires
\[
 d_j^+-d_j^-\equiv K_{ji}\pmod q\qquad(j\ne i).                  \tag{4.2}
\]
Consequently any set on which \(d^+-d^-\) is constant modulo \(q\), after discarding \(i\), must have identical incidence to \(i\).

**Proof.** On the deletion the inverse of the uncentered matrix applied to \(\mathbf1\) gives \(\mathbf1-q d^+_{\rm del}\bmod q^2\), and transposition gives the incoming version. Equality yields (4.2). Two such roots have identical incidence to each outsider since the three possible entries are distinct modulo \(q\). Their open out-rows are nested, a contradiction. Below we prove that \(d^++d^-\) is constant modulo \(q\). For even \(q\) this makes the left side of (4.2) constant modulo two. A shortest cycle through \(i\) exists by strength and has length at least four. Its vertex two steps after \(i\) is nonadjacent to \(i\), since a forward chord shortens the cycle through \(i\) and a reverse chord closes a triangle. The next vertex after \(i\) is adjacent, contradicting parity. \(\square\)

Each discrepant deletion yields a smaller strong prime nonnormal discrepant positive tight factor. Here are the details of this descent. A positive tight graph of smaller order must be strong, since restriction to a proper terminal component and renormalization strictly increases all its scores. For a proper nonsingleton module, both conditional laws have constant internal scores by identical outside incidence. Their constants agree by pairing and have value \(v_0\le1\) by minimum order. Contract the module with its common incidences, preserving freeness since a quotient cycle lifts. The aggregated right law scores one except at the contracted vertex, where it scores \(1+w(\text{module})(1-v_0)\). The smaller quotient has a dual. Pairing forces all its loads to be one, and this dual is positive since the adjugate numerators are one modulo \(q\). Hence \(v_0=1\) and both aggregated laws equalize. The conditional or quotient laws still differ since the original laws are their products. Descend until prime. A normal adjacency would give equal vertex degrees by the commutator diagonal, and commutation of \(K\) with \(M^{-1}\) would give \(K M^{-1}\mathbf1=0\), forcing identical laws. This improves the deletion count in Pillar 74, Theorem 6.2 in the simultaneous exception. The factors obtained need not be pairwise nonisomorphic.

### 4.2. The order and the unequal-minimum bands

Let \(H=M^{-1},\ x=H\mathbf1,\ y=H^\top\mathbf1,\ W=\mathbf1^\top x\). Since \(N\) is invertible, \(W\ne1\) (otherwise \(Nx=0\)). Multiplication gives \(T=H+xy^\top/(1-W)\). Truncating the inverse series at length \(q\) and using freeness on the diagonal gives
\[
 x_i y_i=(W-1)H_{ii}\equiv W-1\pmod {q^{q+1}}.                    \tag{4.3}
\]
In particular \(n=qt+2\) for an integer \(t\), and \(\delta^\pm\le t\) by (4.1). Write \(P=(d^+)^\top d^-\). The first two consequences are
\[
 d_i^++d_i^-\equiv e-t\pmod q,\qquad
 q\mid2t,\qquad
 P\equiv 2t/q+t(t-e)\pmod q.                                    \tag{4.4}
\]
Indeed reduction modulo \(q^2\) gives the first assertion. Summing over vertices yields \(2e\equiv2(e-t)\). Finally \(\sum_i(x_i-1)(y_i-1)\equiv(n-2)W\) by (4.3). The left side is \(q^2P\bmod q^3\) and the right side is \(qt(n-qe)\bmod q^3\).

**Theorem 4.2.** Set
\[
 Q=\begin{cases}q/2&q\equiv2\pmod4,\\ q&\text{otherwise},\end{cases}
 \qquad h=|\delta^+-\delta^-|,\qquad E=\min(E^+,E^-).
\]
Then \(Q\mid t\). For \(2E<n\) there is an integer \(j\) with
\[
 t+jq-h\le E\le t+jq.                                         \tag{4.5}
\]
In all cases \(E+h\ge Q\), and the larger excess sum is \(E+nh\ge Q+(n-1)h\). In particular the arithmetic obstruction to small excess at unequal minima acts on the smaller sum as well. It weakens for large gaps.

**Proof.** Only \(4\mid q\) requires further work for divisibility. In that case \(t\) is even. From (4.4),
\(P\equiv\sum_i d_i^+(e-d_i^+)\equiv e^2-e\equiv0\pmod2\).
The last formula of (4.4) forces \(2t/q\) even. For the band orient so that \(\delta^+=\alpha\ge\delta^-=\alpha-h\). The nonnegative sums \(s_i=z_i^++z_i^-\) have mean \(h+2E/n\) and are congruent to \(E+h-t\bmod q\), since \(e=n\alpha+E\). If \(2E<n\) their minimum belongs to \([0,h]\), giving (4.5). Its right endpoint is a positive multiple of \(Q\), since \(E>0\). Otherwise \(E\ge n/2>q\) by the degree floor. The identity for the other sum follows by subtraction. \(\square\)

For equal minima and \(2E<n\), (4.5) says \(E\equiv t\bmod q\). This uses the actual order, including the distinction between the two residue classes of \(t\) when \(q\equiv2\bmod4\).

### 4.3. A test after the restricted skew product is constant

Let \(S\ne V\), \(U=V\setminus S\), and put \(z^+=q^m u,\ z^-=q^m v\) with integer vectors and \(0\le m\le q-2\). Products of vectors in this paragraph are entrywise. Put \(a=Au,\ b=A^\top v,\ a_2=A^2u,\ b_2=(A^\top)^2v\), and similarly \(a_3,b_3\). The following vector is constant modulo \(q^{\min(4,q-m)}\):
\[
\begin{aligned}
 &u+v-q(a+b)+q^2(a_2+b_2)-q^3(a_3+b_3)\\
 &\hspace{5mm}-q^{m+1}\{uv-q(av+ub)+q^2(a_2v+ab+ub_2)\}.        \tag{4.6}
\end{aligned}
\]
Indeed \((1+q\delta^+)x=\mathbf1-q^{m+1}Hu\), and similarly for \(y,v\). Multiply, use (4.3), subtract the constant and divide by \(q^{m+1}\). The untruncated expression
\(Hu+H^\top v-q^{m+1}(Hu)(H^\top v)\) is constant modulo \(q^{q-m}\). Expansion yields (4.6).

At level zero take \(u=z^+,v=z^-\). Reduction on \(U\) shows \(u+v=q\ell\) for an integral vector. Dividing (4.6) by \(-q\) gives, modulo \(q\),
\[
 Ku-u^2-\ell\equiv C\mathbf1,\qquad
 nC\equiv(\delta^--\delta^+)E^+-3\sum_i u_i^2-\sum_i\ell_i.      \tag{4.7}
\]
The second relation uses \(\mathbf1^\top Ku=(d^--d^+)^\top u\). Beyond constancy of \(K[U,S]u\), for any two ordinary points the entries of
\[
 Ku+q\big[A^\top\ell-(A^2-(A^\top)^2)u\big]
 +q^2\big[(A^3-(A^\top)^3)u-(A^\top)^2\ell+ab\big]              \tag{4.8}
\]
must agree modulo \(q^{\min(3,q-1)}\). This follows by putting \(v=q\ell-u\) into the divided formula on \(U\), where \(u_i=v_i=0\). Thus a proposed nonzero first residue also constrains walk counts between the exceptional set and ordinary vertices. In (4.8) even the product term has a prescribed sign before reduction.

## 5. Three exceptional vertices and the next excess band

### 5.1. A bounded exponent suffices

Say a positive integer \(L\) kills the exterior kernel if, for every prime power \(p^b\), constancy of \(K[U,S]u\bmod p^b\) implies \(Lu=0\bmod p^b\). This statement only concerns the integral incidence matrix. A nonsingular square minor of the matrix of differences from a fixed ordinary row gives such an \(L\) by its absolute determinant, by the adjugate identity. One may take the gcd over all such minors.

**Lemma 5.1.** For every \(p^a\parallel q\) with \(a>\lambda=\operatorname{ord}_p L\), both degree excess vectors are divisible by
\[
 p^{a(q-1)-\lambda}.                                         \tag{5.1}
\]
Thus factors in the kernel exponent can cost a bounded number of digits even when the kernel itself is nontrivial.

**Proof.** Write \(u=z^+,v=z^-\) throughout. Assume both vectors are divisible by \(p^b\), starting at \(b=0\), and put \(R=\min(aq,a+b)\). The untruncated expression after (4.6) with \(m=0\) is constant modulo \(p^{aq}\). Its ordinary entries are zero modulo \(p^R\) since \(H-I\) is divisible by \(p^a\). It follows that \(u+v\equiv0\bmod p^R\) everywhere. On ordinary coordinates divide the same expression by \(-q\). Up to modulus \(p^{\min(a(q-1),a+b)}\) the result is \(Au+A^\top v\), since the higher linear terms gain \(p^a\) and each factor of the product already gains at least \(p^{a+b}\). Replacing \(v\) by \(-u\) now gives the required constancy. The exponent hypothesis improves \(b\) to \(\min(a(q-1),a+b)-\lambda\), until (5.1) is reached. \(\square\)

**Theorem 5.2.** Suppose \(q\ge6\). For \(|S|=2\) one can use \(L=1\). For \(|S|=3\) one can use \(L=60\), improved to \(2\) when some ordinary point misses all three exceptions in both directions. In particular for triples with \(\gcd(q,30)=1\) the full divisibility \(q^{q-1}\) holds unconditionally. In the noncoverage case the guaranteed divisor for both vectors is
\[
 \begin{cases}
 q^{q-1}&q\text{ odd},\\
 q^{q-1}/2&4\mid q,\\
 (q/2)^{q-1}&q\equiv2\pmod4.
 \end{cases}                                                 \tag{5.2}
\]
These are sufficient exponents. No claim of maximality is needed.

**Proof.** Order the exceptions topologically by putting an edge for each directed distance one or two between distinct exceptions. A cycle would give a closed walk of length at most \(2|S|\le q\). In the order chosen, an ordinary incidence row \(v\) with entries \(K_{xi}\) has no \(+1\) before a \(-1\), since that would give a reverse two-step path. Each exception occurs with both signs among the ordinary rows by the degree floor. The first vertex has only ordinary predecessors and the last only ordinary successors. The antichains require, for each other index \(j\), a row with \(v_1=1,v_j\ne1\) and one with \(v_{|S|}=-1,v_j\ne-1\) when the respective indices differ.

For a pair these witnesses include \((1,0),(0,-1)\). Also some ordinary point misses both. Indeed one distance is at least four since their sum is at least \(q+1\). On a shortest path in that direction the point two steps from the start misses both if the length is at most \(q\), by shortestness and freeness. To see the distance bound, for distinct vertices \(x,y\) without \(x\to y\), if every member of \(O_x\setminus O_y\) had distance at least \(q\) to \(y\), adding the corresponding arcs out of \(y\) would be safe simultaneously. The enlarged failure of minimum order cannot have nested rows. In fact for any order-minimum failure the full-support inverse argument of §4.1 gives a positive constant-score witness \(T\mathbf1\), and the arc forcing argument there makes a nested pair into a strict score comparison in a further safe enlargement. This proves the bound and the pair assertion.

For a triple with a missed ordinary point the constant is zero. Write the three coefficients as \(a,b,c\) in the chosen order. If \(a\ne0\), an ordinary predecessor of the first vertex cannot meet just that exception. The two antichain witnesses force \(a+b=a+c=0\). Similarly \(c\ne0\) implies \(a+c=b+c=0\). If either end is nonzero these identities force all entries equal and killed by two. If both ends vanish the middle also vanishes by a row meeting it. This proves (5.2) by Lemma 5.1.

For completeness the general triple bound uses a finite incidence calculation, given here with exhaustive pseudocode. Discard zero rows for this bound and let \(\mathcal V\) be the 19 nonzero triples allowed by the order. Every determinant from four rows \((v,1)\) has absolute value at most 10. The following table gives the full controls. A primitive coefficient vector over a prime power has a unit coordinate, which can be scaled to one. The remaining two coordinates are arbitrary. A feasible row set must lie in one of the tested fibers, and all witness requirements survive enlargement within that fiber.

| Modulus | Normalized vectors with a distinguished unit, counted with multiplicity | Fibers satisfying all witnesses |
|---:|---:|---:|
| 7 | 147 | 0 |
| 8 | 192 | 0 |
| 9 | 243 | 0 |
| 25 | 1875 | 0 |

Here is a reproducible finite proof of the bounds and the table. Index triples from one. The determinant in the first loop is the usual three-by-three determinant after subtracting the first row.
```text
V = all nonzero triples in {-1,0,1}^3 with no 1 before a -1
for every four-element subset {r,s,t,w} of V in lexicographic order
    record abs(det(s-r,t-r,w-r))
the set recorded is {0,1,2,3,4,5,6,7,8,9,10}
for m in [7,8,9,25]
    count = 0
    for i in [1,2,3], a in [0,m-1], b in [0,m-1]
        insert 1 at position i of (a,b) to get u
        for c in [0,m-1]
            F = all v in V with dot(v,u) congruent to c modulo m
            require both signs in each column of F
            for j in [2,3] require some v in F with v[1]=1 and v[j]!=1
            for j in [1,2] require some v in F with v[3]=-1 and v[j]!=-1
            count each fiber meeting all requirements
```
At modulus seven there is no nonzero solution, so the augmented rows have full column rank modulo seven (zero coefficients force zero constant). Some determinant is nonzero, coprime to seven, and of absolute value at most ten. This excludes every prime other than two, three and five from a kernel vector's additive order. A vector of order divisible by eight, nine or twenty-five in a prime-power modulus would, after dividing the common power of the prime from its entries and reducing, give a primitive solution at the indicated modulus. The table rules these out, leaving order dividing \(4\cdot3\cdot5\). \(\square\)

### 5.2. Excluding the endpoint at equal minima

**Theorem 5.3.** If \(q\ge11\) and \(\delta^+=\delta^-=\delta\), then \(E>2q\). More precisely \(E\ge3q\) when \(q\mid t\), and \(E\ge5q/2\) otherwise.

**Proof.** Suppose \(E\le2q\). Here \(t\ge q/2\), so \(2E<n\). By (4.5), \(E\equiv t\bmod q\). The nonnegative \(\ell_i=(z_i^++z_i^-)/q\) sum to \(2E/q\le4\), hence \(2\le|S|\le4\).

For at most three exceptions some ordinary point misses all of them. Otherwise
\(qt-1\le6\delta+2E\).
If \(q\mid t\), then \(t\ge q\) and \((q-6)t>4q+1\). Otherwise \(q\equiv2\pmod4\) and \(q\ge14\), with \(E\le3q/2\) and \((q-6)t>3q+1\). Both are impossible. The pair or triple divisibility of Theorem 5.2 now exceeds \(2q\).

Thus \(|S|=4,\ E=2q,\ q\mid t,\ t\ge q\) and all four \(\ell_i=1\) on \(S\). Write \(u=z^+|_S\), so \(0\le u_i\le q\). Equation (4.7) reads
\[
 K[U,S]u=C\mathbf1,\quad K[S,S]u=u^2+(1+C)\mathbf1,\quad
 2C=-3\sum u_i^2-4\qquad(\bmod q).                              \tag{5.3}
\]
Any common divisor of \(q\) and the four coefficients divides \(C\), hence divides one.

We first prove \(C=0\). Otherwise every ordinary point meets an exception. Let \(N_1\) count ordinary points meeting just one. If \(C\ne-C\), each exception can serve singleton incidences in at most one direction, so \(N_1\le4\delta+4q\). If \(C=-C\), eligible exceptions must have \(u_i=q/2\). Three such values force the fourth by the sum, contradicting the common divisor test. Thus \(N_1\le4\delta+2q\) in this case. Counting all incidences yields
\[
 2(n-4)\le8\delta+4q+N_1\le12\delta+8q,
\]
impossible since \((q-6)t>4q+2\).

Order the four exceptions by distances at most two as above, valid since \(8\le q\). If exactly three coefficients are nonzero modulo \(q\), one endpoint is active. Every ordinary predecessor of an active first endpoint must see all three active exceptions, because the active entries sum to zero and no proper nonempty subset of them does. This violates the incoming antichain. The same argument works for an active last endpoint using successors. A single active coefficient is impossible by the sum, and none by the common divisor test.

With two active entries they are \(a,-a\) modulo \(q\). At an inactive vertex the interior equation gives \(h'a=1\) with \(0<|h'|\le2\), a difference of two skew entries. At the vertex with residue \(a\), \(-fa=1+a^2\) with \(|f|\le1\). Thus \(q\mid (h')^2+fh'+1\), an integer between one and seven.

Finally suppose all four are active. Each ordinary predecessor of the first endpoint sees a zero-sum subset containing that endpoint. This subset is either a pair or the entire set, since the total vanishes. The antichain forces at least two different pairs, so the entries are two copies each of \(a,-a\), with \(a\) a unit modulo \(q\). Choose \(1\le a<q\) and signs \(\epsilon_i\) with two of each so that the actual entries are \(a\) for plus and \(q-a\) for minus. The exterior equation gives \(K[U,S]\epsilon=0\) **over the integers**, since each absolute value is at most four. On the interior every entry of \(K[S,S]\epsilon\) is congruent to the same number, hence equal to an integer \(h'\) with \(|h'|\le3\). In fact \(|h'|\le2\), since a row sum of absolute value three throughout requires all pairs joined, and then the first and last rows of the acyclic order sum against \(\epsilon\) to absolute value one. By summing columns exactly,
\[
 4h'=\sum_{i\in S}(d_i^--d_i^+)\epsilon_i=4(q-2a).
\]
Thus \(h'=q-2a\). From \(h'a\equiv1+a^2\) we obtain \(q\mid 4+3(h')^2\) by multiplying by four and substituting. For \(q\ge11\) this requires \(|h'|=2\) and \(q=16\). More generally for \(|h'|=2\) and \(4\mid q\), \(a=q/2\mp1\) gives \(a^2\equiv1\) and \(h'a\equiv-2\), incompatible with the equation for \(q>4\). This proves the exclusion.

If \(2E<n\) the stated stronger bands follow by (4.5). Otherwise \(E\ge n/2\), which suffices because \(t\ge q\) when \(q\mid t\), and \(t\ge q/2\) otherwise. \(\square\)

## 6. Positive tightness at small order and with few colors

Throughout this section \(q\ge3\) and the graph is strong and free. The two positive probability laws satisfy \(Mw=M^\top p=\mathbf1\). Inverses and laws have denominators coprime to \(q\), since \(M\equiv I\pmod q\). Hence \(w_i,p_i\equiv1\pmod q\) and \(n=qd+1\). Summing the equations gives
\[
                 \sum p_i d_i^+=\sum w_i d_i^-=d.                 \tag{6.1}
\]
A constant degree on one side is equivalent to uniformity of the corresponding solution, by invertibility. The next two results address different restrictions on the laws.

### 6.1. Two elementary growth bounds

Work in a graph free at cutoff \(Q\ge1\). Minimum outdegree two forces at least \(2j\) distinct positive endpoints within \(j\) steps of any root, for \(1\le j\le Q\). Induct on \(j\). In a failure at \(j\ge2\), each of two first neighbors reaches \(2j-2\) points distinct from itself inside a positive ball of size at most \(2j-1\), by the preceding bound. Thus each reaches the other. Yet neither has a predecessor in the positive \((j-1)\)-ball. Such a predecessor could be reached in at most \(j-1\) steps from the corresponding neighbor and close a short walk. The path from one neighbor to the other supplies exactly such a predecessor, a contradiction.

Put \(f=\lfloor Q/2\rfloor+1\). A graph of order \(s\) and minimum outdegree \(b\) satisfies \(fb\le s\). For the proof assume \(b>0\), let \(P\) choose a uniform exit and take a stationary probability \(\mu\), for instance a limit point of the Cesàro means of iterates of any probability. Write \(R_j(x)\) for the endpoints at positive odd lengths at most \(2j-1\), and \(F_j=\sum_x\mu_x\mu(R_j(x))\). Then \(F_1\ge b\sum_y\mu_y^2\) by \(bP_{xy}\le[ x\to y ]\). For \(j<f\),
\[
 P_z(R_{j+1}(x))\ge
 \sum_{y:z\in R_j(y)}P_{xy}+b\sum_yP_{xy}P_{zy}.                \tag{6.2}
\]
If the first sum is positive, \(x\) reaches \(z\) in at most \(2j\) steps so the left side is one. No first-sum term can have \(z\to y\) by freeness, hence the right side is at most one. Otherwise use \(bP_{xy}\le[x\to y]\). Averaging over independent \(x,z\sim\mu\) gives \(F_{j+1}\ge F_j+b\sum_y\mu_y^2\), proving the bound by Cauchy–Schwarz.

In a bipartite graph with shores of sizes \(u,v\) and constant positive cross degrees \(a_1,a_2\) out of the respective shores, assume also constant indegrees on each shore. Then
\[
                        f(a_1/v+a_2/u)\le2.                      \tag{6.3}
\]
In (6.2) average over independent uniform vertices \(x,z\) on the first shore, using \(b=a_1\). Uniform input gives uniform output on the opposite shore. Thus the fraction of cross pairs reachable from the first shore at stage \(j+1\) is at least the corresponding fraction from the second at stage \(j\) plus \(a_1/v\). Add the reversed estimate and iterate from the sum \(a_1/v+a_2/u\) at stage one. This proves (6.3).

### 6.2. First unequal walk count and two colors

**Theorem 6.1.** Suppose a partition into \(k\) cells is equitable in both directions, so counts into each cell are constant within each cell for exits and for entrances. Write \(t\) for the gcd of cell sizes and \(W_j=\mathbf1^\top A^j\mathbf1\). Either \(W_j=nd^j\) for every \(j\ge0\), or the first unequal count has
\[
                     1\le j\le k-1,\qquad qt\mid W_j-nd^j.       \tag{6.4}
\]
In particular with two cells of sizes \(at,bt\) in lowest terms, a discrepant pair with **both** laws nonuniform requires
\[
       q<d(a+b)<4d^2/3,\qquad n>1+q\sqrt{3q/4}.                 \tag{6.5}
\]
For any two-cell discrepancy, even with a uniform side, \(t<q\) forces \(\min(a,b)\ge2\). These conclusions apply to the stable partition obtained by iteratively refining by both neighbor color multisets.

**Proof.** With \(B\) the exit count matrix and \(s\) the column of cell sizes, consider
\[
 s^\top(I-xB)^{-1}\mathbf1-\frac n{1-dx}.
\]
Its series at zero has coefficients \(W_j-nd^j\), since the cell indicators span an invariant space. Its numerator over the product denominator has degree at most \(k\). At \(x=-q\) the expression vanishes by the probability normalization, with both denominators units modulo \(q\). A first nonzero coefficient at order \(k\) or later would leave at most one monomial in the numerator, impossible. For the first unequal coefficient, reduction of the numerator at \(-q\) modulo \(q^{j+1}\) gives divisibility by \(q\). Also \(t\mid W_j,nd^j\) and \(\gcd(t,q)=1\). This proves (6.4).

Both solutions are constant on cells by invariance and invertibility. If the two outdegrees differ and \(W_1=nd\), their means under the uniform law and under \(p\) agree by (6.1). Two distinct numbers determine their mixing proportions uniquely, making \(p\) uniform. Thus with two varying laws \(j=1\).

Put \(f=\lfloor q/2\rfloor+1\). Cross outdegrees are \(bc,ae\) respectively by double counting, for positive integers \(c,e\). Cross indegrees are \(be,ac\). If \(c=e\), both operators restrict identically to the cell space, implying equal laws. Relabel so \(c<e\). By (6.3), \(3\le c+e\le2t/f\). The internal regular degrees are at most \(at/f,bt/f\) by (6.2). Thus
\[
 W_1\le ((at)^2+(bt)^2)/f+abt(c+e)\le n^2/f<2nd .
\]
Here \(d>1\), since a strong free graph at \(q+1\) is a spanning cycle with no chord. Since \(W_1>0\), (6.4) gives \(qt\le|W_1-nd|<nd\), and \(a+b=n/t\le2n/(3f)<4d/3\). This gives (6.5). Finally, on the first cell form the relation of two-step walks through the second. It is free at cutoff \(\lfloor q/2\rfloor\) and has at least \(ae\ge2\) exits per vertex. Thus \(at\ge2\lfloor q/2\rfloor+1\ge q\). Reversal and exchange of cells give \(bt\ge q\) too. \(\square\)

For a control let \(q\) be odd and take a \((q+1)\)-cycle of slots, alternating singletons and internal \((q+1)\)-cycles, with complete joins to the next slot. A closed walk either stays inside or uses at least \(q+1\) joins. Equal slot masses, uniform inside, give both solutions since the internal score equals the slot mass and each adjacent slot contributes \(q\) times that mass. With \(t=(q+1)/2\) the two sizes are \(t,(q+1)t\). Here \(d=(q+3)/2\), and the two outdegrees \(q+1,2\) give \(W_1-nd=-tq(q-1)/2\). Thus (6.4) has nonzero content even for a common law. This example has modules. When one solution is uniform all walk counts agree with \(nd^j\), so (6.4) alone cannot exclude that case.

### 6.3. Three successive levels at the next order

**Theorem 6.2.** No strong prime free graph at \(n=3q+1\) has a common positive tight law with exactly three primitive entries in arithmetic progression, in particular \(b,b+q,b+2q\). Here primitive means integral after clearing denominators and dividing by the gcd. This excludes the first possible three-level range in Pillar 83, Theorem 3.4.

**Proof.** We first give the atom bound needed for the reduction. For a common law and a root of mass \(a\), split the other vertices by forward distance into layers \(1,\ldots,q\), putting all distances at least \(q\) in the last. Write \(u_j\) for their masses and \(c=(1-a)/q\). Then \(u_1=c,\ u_q\ge c\). Flow \(w_xw_y\) on each arc balances at each vertex by equality. Each proper nonempty layer prefix receives \(ac\) from the root and sends nothing to it. Outward flow is possible only from the last included layer to the next, so \(u_j u_{j+1}\ge ac\). The two lists \(u_1,\ldots,u_{q-1}\) and \(u_2,\ldots,u_q\) have means at most \(c\). Multiplying and applying AM–GM gives \(a\le c\). At equality all layer masses are \(c\), all successive joins are complete, and there is no backward flow between layers. Root incidences are complete on the prescribed layers. Each layer is a module, one necessarily nonsingleton here. Hence every atom is strictly less than \(1/(q+1)\).

This rules out a singleton exit or entrance by the equalizing equations. Both minima equal two by (6.1) and nonuniformity. Every degree is at most \(q+2\) since a positive ball of radius \(q-1\) omits the root and its predecessors, and likewise in reverse, by §6.1.

In primitive units all entries are equal modulo \(q\), by the integer equations. Write the putative progression as \(b,b+qt,b+2qt\) with \(\gcd(b,t)=1\). If the sum of all level indices is \(T\), a degree \(D\) at level \(k\) with neighbor index sum \(J\) satisfies \(b(D-3)=t(T-k-qJ)\). Taking \(D=2\) forces \(t=1\).

Let \(l,m,h\) count levels \(0,1,2\), let \(T=m+2h\), and take a degree-two tail of level \(e\) whose two targets have level sum \(K\). For any vertex of level \(k\), take degree \(D\) in either direction and level sum \(J\) of its neighbors in that direction. The primitive total is \(nb+qT\). Substitution gives
\[
 T=qK+e-b,\qquad b(D-2)=q(K-J)+e-k,\qquad
               b+q(K-2)+e>2.                                    \tag{6.6}
\]
The inequality is the strict atom bound on the high level after inserting the formula for \(T\). We have \(\gcd(b,q)=1\) by primitivity. Also \(2\le K\le4\) since \(T\ge3\) and the inequality excludes \(K\le1\). Set \(L=K-J\), so \(0\le L\le K\) by \(D\ge2\) and \(q>2\). Within each level the possible degrees agree modulo \(q\). Thus there is just one base pair \((D_k,J_k)\) per level, except that level \(e\) can use both \((2,K)\) and \((q+2,K-b)\), taking the first as base. Put \(L_k=K-J_k\).

In each orientation let \(z\) count uses of the larger alternative. Summing target levels equals summing levels weighted by the opposite degrees. The two numbers \(z_+,z_-\) therefore satisfy \(b z_++eq z_-=b z_-+eq z_+\). Since \(b\ne eq\), they coincide. With \((n_0,n_1,n_2)=(l,m,h)\) we obtain
\[
       \sum_{k=0}^2 n_k(kD_k-J_k)+(b+eq)z=0,\qquad 0\le z<n_e .    \tag{6.7}
\]
In particular \(\sum n_k kD_k+eqz\le Kn\).

**Reduction to bounded arithmetic.** We prove that no profile survives above \(q=48\). First suppose the vectors \((L_k)_k\) and \((e-k)_k\) are proportional. For \(e=1\) nonnegativity would give \(L_2=0\), impossible. For \(e=0\) write \(L_k=rk\) with \(r=1,2\), so \(D_k=2+uk\), \(bu=qr-1\) and \(u\ge1\). When \(r=2\), \(K=4\), and in the absence of the larger alternative the lows send only to highs and highs only to lows, contradicting strength. To handle the alternative as well, note that it requires \(b\le4\). Then \(D_1,D_2\ge2+(q-2)/4\) and \(T\ge2q-4\), contradicting \(\sum n_k kD_k\le4n\) for \(q>48\). For \(r=1\) equation (6.7) gives
\[
              2uh+bz=K-1+3b+q(1-uK).
\]
For \(u\ge2\) the right side is negative since \(b\le(q-1)/2\). For \(u=1\) we have \(b=q-1>K\) and \(2h=(4-K)(q-1)\). At \(K=2\) this makes \(m=3-q\le0\), at \(K=4\) it gives \(h=0\). At \(K=3\) every low hits a high and every high hits a low. Two-step walks via lows form a sinkless relation on \(h\) highs and yield a closed walk of length at most \(2h<q\).

For \(e=2\) there is a zero proportionality factor to check. If all \(L_k=0\), then \(b=1\) and the base degrees are \(4,3,2\). Equations (6.6) and (6.7) give
\[
 m=(q+1)K-2-(2q+1)z,\qquad 2h=3-K+(2q+1)z,\qquad l=(3-K)q+h.
\]
Positivity and integrality of \(h\) exclude \(z=0\), and \(m>0\) excludes \(z\ge2\). For \(z=1\), \(K=2\) gives negative \(m\), \(K=3\) gives odd \(2h\), and \(K=4\) gives \(l=0\).

For \(e=2\) nonzero proportionality gives \(L_k=r(2-k)\), \(D_k=2+u(2-k)\), \(bu=qr+1\), \(r=1,2\), \(u\ge1\). If \(b\le4\), each low has at least \(D_0-J_0\ge2+(2q+2)/4-4>6\) low exits. This contradicts §6.1 since \(l<6(\lfloor q/2\rfloor+1)\). Otherwise there is no alternative. If \(K=4\) highs are closed. If \(K=2\) lows are closed. In the remaining case \(K=3\) we have \(r=1\), \(b\le q+1\), \(T\ge2q+1\), hence \(l\le n-(T+1)/2\le2q\). Each low has at least \(D_0-J_0\ge3\) low exits, contradicting the degree-two bound.

In the nonproportional case, (6.6) makes \(b\) divide every minor \(L_i(e-j)-L_j(e-i)\). Some minor is nonzero and all have absolute value at most eight, hence \(b\le8\). For \(e=0\), \(D_1,D_2\ge2+(q-2)/8\) and \(T\ge2q-8\), contradicting \((2+(q-2)/8)(2q-8)>4n\) for \(q>48\). If \(e>0,L_0>0\), the internal minimum on lows is at least \(D_0-J_0\). It is below six by §6.1. Thus \(D_0\le5+J_0\le8\), contrary to \(b(D_0-2)\ge q+e\).

There remains \(e>0,L_0=0\), so \(b\mid e\).

* For \(e=1\) we have \(b=1,D_2=q+1,J_2=K-1\) by (6.6) and the degree cap. Thus \(2h(q+1)\le4n\) gives \(h<6\). But every high has at least \(q-2\) low neighbors in each direction, disjoint by orientation, while \(l=(3-K)q+1+h<q+7\).
* For \(e=2\) we have \(b\le2\), \(L_1=1\) since \(qL_1+1\le bq\) and \(L_1=0\) would make all three base \(L_k\) vanish, giving proportionality. Hence \(D_1=2+(q+1)/b\) and \(J_1=K-1\). We have \(m<24\) and \(z<6\) by \(mD_1+2z(q+2)\le4n\). For \(K=2\) every middle hits a middle, requiring \(m>q\). For \(K=3\) each base high hits a middle but each middle receives from at most one high, so \(h-z\le m\). This contradicts \(3q\le T=m+2h\le3m+2z<84\). We already have \(b=2\) from \(q+1\le bq\). For \(K=4\) highs would be closed without the larger alternative. Its use requires at least \(q\) low targets since \(J=2\). Thus \(q\le l=q+1-m/2\), so \(m\le2\). Yet \(J_1=3\) requires each middle to hit a middle.

**Finite arithmetic conclusion.** The verifier uses a single loop for all \(3\le q\le48\), with no separate cutoff arguments. Here is a reproducible specification including all pruning. For \(0\le e\le2,\ 2\le K\le4,\ 1\le b<qK+e\), impose coprimality and the inequality in (6.6). At each level list all \(L=0,\ldots,K\) for which \((qL+e-k)/b\) is an integer in \([0,q]\). Require nonempty lists and take the least \(L\) for the base pair. Loop through
\[
 \max(1,T-n+1)\le h\le\lfloor(T-1)/2\rfloor,\quad
 m=T-2h,\quad l=n-m-h.
\]
Solve (6.7) for \(z\), requiring integrality and the stated bounds, with \(z=0\) if there is no alternative. This leaves 103 profiles. For each level with only base uses, in increasing order, apply the first three tests below in order. Then apply tests 4–7 once per profile. The last column counts the first rejection.

| Test | Necessary condition | Rejected |
|---|---|---:|
| 1 | Put \(u_k=\max(0,D_0-J_0),\ J_1\bmod2,\ \max(0,J_2-D_2)\) for \(k=0,1,2\) respectively. Require \(n_k\ge(\lfloor q/2\rfloor+1)u_k\), also \(n_k>q\) if \(u_k\ge1\), and \(n_k>2q\) if \(u_k\ge2\). | 77 |
| 2 | \(2\max(0,D_k-J_k)\le l-[k=0]\). | 3 |
| 3 | Lows cannot have \(J_0=0\), highs cannot have \(J_2=2D_2\). | 0 |
| 4 | If \(z>0\), then \(q+2-K+b\le l-[e=0]\). | 0 |
| 5 | If \(e=2,K=3\), then \(h-z\le m\lfloor J_1/2\rfloor\). | 1 |
| 6 | If \(e=1,K=3\), then \(m-z\le hJ_2\). | 0 |
| 7 | If \(z=0,J_0>D_0,D_2>J_2\), then \(2h>q\). | 22 |
| | Survive | **0** |

Indeed \(u_k\) lower bounds internal outdegree by counting low targets, parity of middle targets and the necessary number of high targets respectively. Apply §6.1 and the existence of a cycle in a sinkless graph. Test 2 counts disjoint low neighbors in both directions, test 3 excludes a closed class and test 4 counts low exits of a large row. A base pair \((2,3)\) hits one high and one middle. Counting the resulting entrances gives tests 5 and 6. The last test is the two-step cycle argument above. This completes the finite proof. \(\square\)

The theorem uses both equalizations for the **same** measure. It does not exclude unequal gaps between three primitive values, more levels, or a discrepant pair at either of the first two candidate orders.
## 7. A dual flat on a prescribed set, uniformly over row completions

We give two sufficient tests for \(v_q(D)\le1\) for every \(q\ge2\). Both use the original game for the inequalities that certify passage. Their data can be prescribed before solving the game. The tests need no induction. Freeness specifies their intended domain.

**Theorem 7.1 (criterion A).** Fix a nonempty set \(K\) of tails containing a blank tail \(i\). Consider completions \(J\) consisting of a mandatory set and exactly \(t\) additional heads from a disjoint optional set. The sets avoid \(i\), and at least one completion is available. Compute just
\[
 H=(I+qA_0[K,K])^{-1},\qquad b^\top=\mathbf1^\top H.
\]
In particular \(b_i\ne0\), since reduction modulo \(q\) of the determinant and the cleared numerator gives one. Define, for a completion,
\[
 h=\frac{1+q\sum_{j\in J\cap K} H_{ji}}{b_i},\quad
 z^\top=h b^\top-q\sum_{j\in J\cap K} H_{j:},\quad m=z(K).
 \tag{7.1}
\]
Form the following affine functions of the head indicators,
\[
 z_k\ (k\in K),\qquad m-h,\qquad
 m-q\!\sum_{\ell\in K\setminus\{i\}:\ \ell\to k} z_\ell
       -q\mathbf1_{k\in J}\quad(k\notin K).                       \tag{7.2}
\]
For each function include the mandatory heads and add the \(t\) smallest optional coefficients to its constant. If the results are all nonnegative, **every** completion passes. The test is exact for simultaneous existence, separately on each completion, of a dual supported in \(K\) whose loads on \(K\) are all equal. Thus even the common level may vary. Mandatory and optional choices can also be made separately in disjoint classes by summing the separate minima.

**Proof.** By construction \(z_i=1\), and on the filled graph
\[
                  z^\top M[K,K]=h\mathbf1^\top .
\]
Indeed the blank product gives \(h\mathbf1^\top-q\mathbf1_{J\cap K}^\top\) and the added row restores the second term. The normalized vector \(z/m\), extended by zero, is a dual by (7.2), since \(m\ge1\). Conversely any such dual has a positive common load because some diagonal contribution is positive. Divide by that load to get \(M[K,K]^{-\top}\mathbf1\), which has no zero coordinate by the same cofactor congruence. Thus the original dual is positive throughout \(K\). Rescale to unit mass at \(i\). Multiplication by the blank inverse and the unit coordinate give exactly (7.1), and feasibility gives (7.2). Finally an affine form attains its minimum by taking the cheapest allowed heads. The quantifier is universal, so different inequalities may use different minimizing completions. \(\square\)

For a passing completion let \(p_*\) be the constructed dual. Game equality holds exactly when some probability \(w\) satisfies \(Nw\ge0\), with equality throughout \(K\), and is supported on the zero slacks among the last two types in (7.2), using \(m-h\) for each internal column. Indeed pairing an optimal right law with \(p_*\) forces both sets of equalities, and such a law proves the reverse bound. At a positive tight pair the test for that completion succeeds **iff** \(K=V\). Necessity follows from uniqueness of the dual by pairing with the positive right law and inverting \(M^\top\). Sufficiency follows from flatness. Equivalently, among passing completions a positive pair exists exactly when \(K=V,\ m=h\) and \(M^{-1}\mathbf1\) is a positive probability. This includes the directed \((q+1)\)-cycle with its actual row and uniform laws.

The freedom to use a proper \(K\), the exterior inequalities, and the variable common load are important here. A negative interior coordinate only refutes this specified flatness test. It need not refute passage.

## 8. Mixing repaired profiles before paying the column capacities

Contract a set \(S\), \(2\le |S|<n\), to a single point by existential incidences, dropping loops. Allow arcs within \(S\). Supply \(k\ge1\) dual probabilities \((y^a,s_a)\) on repaired quotients, with the same contracted set but possibly different arc deletions to restore freeness. Here \(y^a\) is extended by zero on \(S\), and \(s_a\) is the mass of the point. Only these profiles are needed. One may use arbitrary exterior subprobabilities with complementary masses instead. Set
\[
 B=M[S,V],\qquad c^a=\mathbf1-M^\top y^a .
 \tag{8.1}
\]
Always take \(M\) on the original graph. In particular a negative component of one \(c^a\) need not discard that profile.

**Theorem 8.1 (criterion B).** Construct a table with \(k\) columns. Include each coordinate row \((c^a_j)_a\). For every pair \(R\subseteq S,\ J\subseteq V\), \(1\le |R|=|J|\le |S|\), with nonsingular \(B[R,J]\), compute
\[
 u_J=B[R,J]^{-1}\mathbf1,\qquad u_{V\setminus J}=0.
\]
If \(u\ge0,\ Bu\ge\mathbf1\), include the cover row
\[
                        (\langle c^a,u\rangle-s_a)_a.             \tag{8.2}
\]
It suffices that **every set of at most \(k\) rows** can be made simultaneously nonnegative by a probability mixture of the columns, allowed to depend on the set of rows. This is necessary and sufficient for a dual lifting *some mixture* of the exterior profiles with its specified total block mass. In particular for two profiles compute the closed subinterval of \([0,1]\) cut out by each affine row. Reject an empty interval or a left endpoint larger than any right endpoint. The test uses minors of size at most \(|S|\) and comparisons of pairs of scalar bounds.

**Proof.** Write \(y,s,c\) for mixtures using the same coefficients. A lift requires exactly
\[
 x\ge0,\qquad B^\top x\le c,\qquad \mathbf1^\top x=s,               \tag{8.3}
\]
where \(x\) is on \(S\). Coordinate rows give \(c\ge0\). For such \(c\) maximize \(\mathbf1^\top x\) with the first two constraints. The feasible set contains zero and is compact by the diagonal bounds. Its optimum equals
\[
                   \min_{u\ge0,\ Bu\ge\mathbf1} c^\top u .       \tag{8.4}
\]
For an elementary verification the right side bounds every feasible value by multiplication. If \(t\) exceeds the primal optimum, \((c,t)\) is outside the cone of \((B^\top x+v,\mathbf1^\top x-r)\) with \(x,v,r\ge0\). This cone is closed since a convergent image sequence has bounded preimages by the diagonal bounds, nonnegativity and the last coordinate. Separating a point from a closed convex cone gives \((u,-\alpha)\) nonnegative on the cone and strictly negative on \((c,t)\). This separation follows also by subtracting the point from its nearest cone point and taking inner products, using scaling on the cone. Thus \(u\ge0,\alpha\ge0,\ Bu\ge\alpha\mathbf1\) and \(c^\top u<\alpha t\), forcing \(\alpha>0\). Divide by \(\alpha\) and decrease \(t\) to the optimum. A minimum is attained because entries of \(u\) above one can be truncated to one without spoiling a cover, as all positive entries of \(B\) are at least one.

A minimizer can be taken among the displayed minors. If the tight rows restricted to its positive support do not have full column rank, take a nonzero null direction on that support. Small changes of either sign preserve feasibility, so the cost is constant along this direction. Move in a sign that decreases a positive coordinate until another constraint binds. The new tight normal is independent of the previous tight normals, including those of the zero coordinates, because it is nonconstant on the direction. Iterate to full rank and select independent tight rows on the remaining support. This proves the claim. Consequently the cover rows test exactly whether the optimum reaches \(s\). Scaling down gives (8.3).

Finally each row cuts a closed convex subset out of the mixing simplex of dimension \(k-1\). If a minimal infeasible subfamily had more than \(k\) rows, for each omitted row choose a point satisfying the others in that subfamily. These points are affinely dependent. Splitting a dependence into its positive and negative parts gives two convex combinations on disjoint index sets with the same value. At each row one of the combinations avoids its omitted index, so the common value satisfies all rows, a contradiction. This proves the assertion about \(k\) rows. One can construct coefficients by enumerating intersections of independent active constraints in the simplex and then construct a maximizing \(x\) the same way on the bounded packing polytope. At an optimum lacking full active rank, moving in a feasible null direction as above preserves the objective until another independent constraint binds. Thus both searches terminate. \(\square\)

For independent \(S\) the rows of (8.3) give the block point capacities and original exterior capacities of Pillar 83, Theorem 9.1. Here the columns need no partition into two disjoint families. Interior arcs impose their full costs. In particular (8.2) is a fractional cover of the flexible rows, and its cost includes the diagonal. Testing profiles individually misses the simultaneous choice of a mixture.

**Equality.** For a successful mixture and lift \(p_*=y+x\), game equality is equivalent to a probability \(w\) with \(Nw\ge0\), binding on \(\operatorname{supp}p_*\), supported where \(B^\top x=c\), by the same pairing as in §7. At a positive tight pair the test succeeds exactly when
\[
                 p_{V\setminus S}\in
                 \operatorname{conv}\{y^a_{V\setminus S}:1\le a\le k\}.
                 \tag{8.5}
\]
Every successful lift must equal \(p\), hence saturates every original column, and conversely a representation lifts with \(x=p_S\) by total mass. For any successful instance, positivity of \(y\) on the exterior and of \(x\) on \(S\), saturation \(B^\top x=c\) and a positive probability \(M^{-1}\mathbf1\) are therefore necessary and sufficient for positive tightness. For each feasible cover \(u\) at such a lift its mixed surplus is exactly \(x^\top(Bu-\mathbf1)\). Thus it binds precisely when every flexible row binds. In particular the positive right equalizer gives zero surplus, even separately for each supplied profile since \(\langle c^a,w\rangle=1-\mathbf1^\top y^a=s_a\).

For an equality example with interior arcs, contract two consecutive vertices of a directed \((q+1)\)-cycle and erase all quotient arcs. Aggregate the uniform law. Transfer \(1/(2(q+1))\) between the point and one exterior vertex in the two opposite directions for the two profiles. Both are repaired duals. Neither endpoint lifts by uniqueness, and exactly the midpoint lifts. This also works for \(q=2\).

## 9. Opposite outcomes after one change of head

For each \(q\ge2\) and each integer \(m\ge8q+20\) put
\[
 n=m+2q+13,\qquad a=m+1,\quad d=m+3,\quad b=m+5,\quad c=m+6.
\]
The letters here denote labels. Start with the directed unit cycle on \(0,\ldots,n-1\). In the prefix \(0\le j<m\) add all four targets \(a,d,b,c\) to each row, except that the following rows have exactly the listed **extra** targets.

| Tail | Family I | Family II |
|---|---|---|
| \(0\) | \(a,b,c\) | \(b,c,c+1\) |
| \(2\) | \(a,d\) | \(a,d\) |
| \(4\) | \(a,b\) | \(a,b\) |
| \(6\) | \(c,d\) | \(c,d\) |
| \(8\) | \(b,c\) | \(b,c\) |

**Theorem 9.1.** On the data specified below the two criteria separate in both directions, and their successes are strict game bounds.

| Family | A | B | Uniform | 74 Thm 7.1 | 74 Thm 8.1 | 83 Thm 8.1 | 83 Thm 9.1 |
|---|---|---|---|---|---|---|---|
| I | passes | fails | fails | fails | fails | fails | fails |
| II | fails | passes | fails | fails | fails | fails | fails |

**Graph properties.** Both families are strong by the cycle. Apart from the wrap edge all arcs increase labels, and from \(c+1\) through the wrap the unit suffix is forced, already longer than \(q\). Each target has at least \(m-5\) predecessors and nontargets have at most two. Both degree sequences vary. A target has outdegree one, so the two Gram diagonals there differ and normality fails. The uniform dual fails at every target since \(1+q(m-5)>n\).

A proper nonsingleton module has an exterior predecessor by strength, so it fits in one row of size at most five. It cannot mix a target with a nontarget, since even after removing five predecessors some outside predecessor of the target misses the nontarget. A module of targets is split by the unit successor of its largest label, which receives from no other target. A pair of nontargets in one row is possible only as \(\{1,c+1\}\) in Family II, split by \(c\). This proves primality.

**Data for A.** Blank row zero. Use \(K=\{0,c,c+1,\ldots,n-1\}\), with mandatory heads \(b,c\) and two more from \(\{1,a,d,c+2\}\) in I, adjoining \(c+1\) to the options in II. These menus include the actual rows. Even the latest jump leaves a forced suffix longer than \(q\). In cyclic order the restriction has length \(L=2q+8\), with internal labels \(0,1,\ldots,L-1\) starting at 0 and then \(c\). In I the internal graph is this cycle with at most one chord \(0\to3\). In II the actual graph has chord \(0\to2\).

Write \(p'\) for the solution of the internal transpose equations with load one and \(f=1/(q+1)\). Without a chord all entries are \(f\). For a chord to \(t\), the deviations \(\xi_j=p'_j-f\) obey \(\xi_j=-q\xi_{j-1}\) except for the extra term \(-qp'_0\) at \(t\). Going around the even cycle gives
\[
 \xi_t=\frac{qp'_0}{q^L-1},\qquad
 \xi_{t-1}=-\frac{q^L p'_0}{q^L-1},\qquad
 \xi_0=(-q)^{L-t}\xi_t .                                       \tag{9.1}
\]
For \(t=3\), \(p'_0=f(q^L-1)/(q^L+q^{L-2}-1)<f\) and the smallest entry, at 2, equals \(f(q^{L-2}-1)/(q^L+q^{L-2}-1)>0\). In both cases in I the total mass is at least \((L-qf)/(q+1)>1\) by summing the equations. Exterior columns receive at most \(qp'_0<1\), since only row 0 can send to them. Normalizing proves strict passage uniformly. In II with \(t=2\), \(p'_0=f(q^L-1)/(q^L-q^{L-1}-1)>f\) and \(p'_1<0\). This excludes even the actual completion on this \(K\).

**Data for B.** Contract \(S=\{0,2\}\), creating a digon via 1, and erase all arcs at the contracted point. In the following display use masses multiplied by \(q\), so the full total is \(q\) and a scaled predecessor mass contributes that amount to an ordinary column load. For \(\theta=0,1\) supply the two profiles
\[
 qs=9/8,\quad q y_4=\theta/2,\quad q y_6=(1-\theta)/2,\quad q y_8=1/4,
 \qquad q y_{c+3+2j}=\frac{q-15/8}{q}\quad(0\le j<q),            \tag{9.2}
\]
zero elsewhere. The same formulas interpolate them. The repaired graph is acyclic as the wrap to 0 is removed. The positive exterior tails are pairwise nonconsecutive with separate private successors, each of scaled mass below one. Their other arrivals at \(a,d,b,c\) are respectively \(\theta/2,(1-\theta)/2,1/4+\theta/2,1/4+(1-\theta)/2\), each at most \(3/4\). The isolated point has mass less than one. These are repaired duals.

In I, every split sends the full \(9/8\) into \(a\) in load units, precluding B. In II put \(u=qx_0,\ v'=qx_2\) and \(h=\max(\theta,1-\theta)\). The necessary and sufficient restrictions for nonnegative splits are
\[
 u+v'=9/8,\qquad u\le3/4-h/2,\qquad v'\le1-h/2 .               \tag{9.3}
\]
Indeed the two bounds come from \(b,c\) and \(a,d\) respectively. The private successors and the extra head \(c+1\) only demand individual bounds of one, and the two diagonal columns have no positive exterior predecessor. Thus the full feasible interval is \([3/8,5/8]\). At the midpoint take \((u,v')=(7/16,11/16)\), giving load \(15/16\) on all four targets and strictly less than one everywhere else. This proves B with strict passage.

**Exact scope of the comparison.**

Here are the implications of the older tests used in the table. We include the spectral step so that the negative comparisons do not require a completeness assumption about any menu. In P74, Theorem 7.1 the signed correction of a seed makes the loads centered at zero on the selected columns by adding a linear combination of the selected actions. On our menu the selected residual block is triangular and invertible, so these coefficients are forced.

For P74, Theorem 8.1 write the matrix of centered menu rows as \(B-Z\), positive and negative parts separately. Put \(E_b=\{j:B_{bj}>0\}\). At column \(j\) the split assigns nonnegative slack \(f_{abj}\) from label \(a\) to labels \(b\) demanding there, with \(\sum_b f_{abj}\le Z_{aj}\). Success requires spectral radius at least one for **every** matrix obtained by independently choosing row \(b\) from the rows \((f_{abj}/B_{bj})_a,\ j\in E_b\).

If no mixture passes, separation of the compact residual hull from the nonpositive orthant gives a vector \(w\ge0\) with \(Bw>Zw\). Indeed a normal toward the hull is nonnegative by unboundedness of the orthant and can be chosen strictly separating by positive distance. Set \(s=Bw>0\). Average the candidate rows at \(b\) with weights \(w_jB_{bj}/s_b\), obtaining a nonnegative matrix \(Q\) with \(s^\top Q\le (Zw)^\top<s^\top\). The weighted sum norm \(\sum s_b|x_b|\) makes \(Q\) a strict contraction. Thus \(v=\sum_{j\ge0}Q^j\mathbf1>0\) exists. Choose in each row a candidate minimizing its product with \(v\). The selected matrix \(K\) satisfies \(Kv\le Qv<v\), so its radius is below one by the weighted maximum norm \(\max_b |x_b|/v_b\). This proves the necessary mixture implication directly.

A singleton deletion action at a root is a probability omitting it with all other loads at most one. In P83, Theorem 8.1 the active residual test is \(C h\le0\) on the selected roots, where \(C\) consists of the corresponding centered deletion rows restricted to those columns and \(h\) is strictly positive there. Indeed a signed price vector \(u\) of total at most \(r^+\) with \((A+I/q)u\ge z^+\) gives \(N(\mathbf1-u)\le0\) by expansion. On each root with \(1-u_i>0\) pair with its deletion action and replace negative entries of \(\mathbf1-u\) by zero. Only nonpositive coefficients are affected. The active set is nonempty since \(r^+<n\), and the surplus version directly tests these same inequalities after truncation. P83, Theorem 9.1 requires a lift (8.3) for its single prescribed exterior profile, by expanding the original column constraints.

* In Pillar 83, Theorem 9.1, use both listed profiles separately, allowing *every* split. Neither lifts in either family, by the preceding bounds. This is inside the network hypothesis. The nonempty flexible predecessor sets are singletons and possibly all of \(S\), partitioned into the singleton family and the full-set family. If the interpolated profiles are also supplied, the older network test succeeds in II.
* For the singleton inputs use the point laws at \(b-1,b\) on deletion of \(b,c\), respectively. These are valid since each has just the sole exit to its deleted column. Their centered block on \(b,c\) is
\[
                \begin{pmatrix}q-1&-1\\0&q-1\end{pmatrix}.     \tag{9.4}
\]
  For Pillar 74, Theorem 7.1, use the all-ones seed. Dividing each off-diagonal slack by its row overload gives a strictly upper triangular matrix with spectral radius zero. Any correction binding column \(b\) must subtract more than one copy of the first point law since \(1+q(m-5)-n>q-1\). The corrected coordinate at \(b-1\) is negative. The same applies to \(c\) if only its law is selected. Thus every nonempty subblock fails.
* For Pillar 74, Theorem 8.1, enlarge the two point laws by the two profiles (9.2) each split **uniformly** on \(S\), using shore \(V\setminus\{a,d,b,c\}\). They pass internally by the private-successor bounds and scaled block masses \(9/16\). Even allowing the uniform graph law as another mixture term, no mixture is a dual. The sum of the two uncentered loads at \(b,c\) is \(q,q+1\) for the point laws, \(2(9/16)+1=17/8\) for either split profile, and above two for the uniform law. At \(q=2\) the only possible mixture is the first point alone, which overloads \(b\). The necessary mixture implication just proved excludes the optimized split test.
* For Pillar 83, Theorem 8.1, allow arbitrary prices with required roots among the two supplied singleton actions. Even its surplus version cannot succeed. Indeed it requires a nonzero vector \(h\ge0\) on the available roots with active residual matrix times \(h\) nonpositive there. On omitted roots extend by zero, where nonpositivity holds by the off-diagonal signs. From (9.4) the last coordinate and then the first must vanish.

These are separations on the displayed inputs. Arbitrary replacement of the support, profiles, seeds or menu is outside the claim. In particular an unrestricted convex menu containing a successful new dual would trivially pass. \(\square\)


## 10. Verification and scope of the computations

The [standalone verifier](verify_astra_datg93.py) uses only integers, rationals and finite containers, importing from the Python standard-library modules `fractions`, `itertools` and `math` (integer gcd). No other project file, network service, solver, or input table is read. It requires assertions to be enabled. The mathematical proofs above cover the infinite parameter ranges. The finite proof steps and the numerical illustrations have different roles.

| Sections | What the program verifies |
|---|---|
| 2–3 | The sixteen stated masked searches, all specified controls, normal forms, inverse products, row and column sums, power-series residues including (2.7), and all sorted minima against direct column equations. The crossing inequality is checked for \(3\le q\le21,\ 4\le d\le31\) over all indicated \(t,M_*\). |
| 2, algebra only | For \(5\le q\le10,\ d=4\) take the blank cyclic mask with steps \(1,2,3,5\). Check the centered response in (2.2) and all \(d\)-subsets of the first six heads for the degree and level bounds. These matrices are used without a freeness assumption. |
| 3.5 | For \(2\le q\le12,\ 4\le d\le6\) take \(q+1\) independent phases of size \(d\), completely joined to the next. Switch from 1 through \(d-1\) tails in the first phase into its first vertex, dropping either a shared target or distinct targets. No short cycle can use the new arcs since they stay within a phase and cannot follow one another. Check the exact change of \(\Phi\). This control is outside the counting boundary and does not assume maximality. |
| 4–5 | All augmented incidence determinants and the four complete fiber tables of §5.1. For \(5\le q\le38\), check (4.6) on a nine-vertex acyclic matrix by a terminating inverse series, and (4.8) with signed synthetic data satisfying \(v=q\ell-u\). Check the terminal scalar restrictions in §5.2. These test algebra, without realizing a zero-diagonal failure. |
| 6 | The entire bounded arithmetic part of Theorem 6.2, including every rejection bin. The odd-cutoff alternating-slot control through 19 checks freeness, both laws, equitable counts and the first walk coefficients. |
| 7–9 | Cutoffs 2 through 10 at \(m=8q+20,8q+23\), both families for 36 graphs. The verifier tests all 6 or 10 row completions per graph, the sorted inequalities, both repaired profiles and the complete two-row minor table, all comparison witnesses, degrees, short returns, and every possible module inside an exit set. Nine directed cycles check positive equality, including the unique midpoint lift with an interior arc. |

From the repository root the command is

~~~bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg93_one_inverse_r0_obstruction_and_modq_zerodiag_strike9_allq/verify_astra_datg93.py
~~~

The externally timed run exited **0** in **12.73 seconds** with **16,192 KiB** peak resident memory. Warnings were errors, standard error was empty, and the output directory contained zero `__pycache__` directories or bytecode files. The timing measurement is external to the exact calculations.

## Final. Obstruction map and one test for Strike 10

| Branch | Consequence proved here | What remains |
|---|---|---|
| Arbitrary blank graph | Exact signed alternative (2.3), integer obstructions (2.4), column inclusion bound (3.8), forced cyclic interior at high columns, and cyclic rigidity up to \(4t\le d+1\). | The masked search did not produce a regular blank with a spare head. Negative short-control minima cannot be transferred to arbitrary regular rows. No universal sign theorem is proved. |
| Minimum with \(r=0\) | A whole component of regular **strong prime** positive tight fillings at the original order. At most one filling per blank has fewer than three indegrees. At least the fraction \((d-1)/(d+1)\) have three or more left levels. A single state in the component satisfies all of (3.9). | Arbitrary unequal left weights with uniform right law. Bound (6.5) requires both laws to vary. |
| Zero diagonal | At least \(n-1\) discrepant deletions, all for even \(q\). Equations (4.7)–(4.8) constrain specified residue vectors. For \(q\ge6\) the triple exponent divides 60, and drops to a divisor of two with a missed ordinary point. For equal minima \(E>2q\) at \(q\ge11\). Unequal minima obey (4.5) and \(E_{\max}\ge Q+(n-1)h\). | No general injection on triples at the exceptional prime factors, no general four-point lift, and no exclusion of large exceptional supports. The unequal-minimum gap can weaken the lower bound for the smaller sum. |
| Positive tightness | The first unequal walk count has the divisor in (6.4). Two discrepant varying laws on two cells require \(q<4d^2/3\). Three common primitive entries in arithmetic progression are excluded on a strong prime graph at \(3q+1\). | Arbitrary discrepancy at \(2q+1\), unequal gaps at \(3q+1\), and general two-color discrepancy are unresolved. No strong prime irregular positive tight example for \(q\ge3\) was constructed. |
| Weighted CH | Criteria A and B give explicit passing laws and equality tests at all cutoffs. The opposite strict successes in §9 occur with the stated menus. | No argument guarantees the required support or exterior profiles for arbitrary free graphs. These separations do not concern optimizing over all possible inputs. |

**One falsifiable test.** Fix \(q\ge3,\ d\ge4\). Take a strong prime free outdegree-\(d\) graph on \(qd+1\) points with both open antichains, diameter \(q\), at least one spare legal head, and (3.9) for every common head and every listed exchange. Does **some** tail \(i\) with a spare choice admit disjoint \(X,Y\subseteq V-\{i\}\), not both empty, such that for \(f=\mathbf1_X-\mathbf1_Y\)
\[
 \begin{aligned}
 f_x+q f(O_x)&\ge f(V) &&(x\ne i),\\
 q\big(\min(d,|P_i\cap X|)-\max(0,d-|P_i|+|P_i\cap Y|)\big)&\ge f(V)?
 \end{aligned}                                                    \tag{10.1}
\]
Here \(P_i\) is computed after blanking that tail. This is a finite signed set problem at each \((q,d)\). It tests only three coordinate values on a state constrained simultaneously at every head. An affirmative theorem eliminates the whole minimum \(r=0\) branch by Theorems 1.2, 2.1 and 3.6. A negative instance refutes the three-value restriction and can immediately be evaluated by (2.1). A single positive filling with a spare head would certify a failure by Lemma 1.1. Neither outcome is inferred from the finite searches above.
