

## 3. PROVED / KILLED / OPEN · Coordinating original faces

### 3.1 PROVED · A simultaneous exclusion for an arbitrarily long run at four

Use \(B=I+qA\) and \(L=I+\frac q{q-2}(J-I-A-A^T)\). The weak system is
\[
 0\le t\le1,\quad y\ge0,\quad\sum y\le1,\quad
 s=Bt-\mathbf1\ge0,\quad Lt=B^Ty.
\]
Strict means \(\sum y<1\). Test each equation \(s_i=0\) and \(y_i=0\) separately on the *original weak system*. An impossible face forces its partner equation. A batch imposes the forced equations simultaneously before retesting strictness.

Take the [Turn 49 §3](dag_turn49_trackA.md) attachments at \(q=4\). The core is \(C_N^{1,\ldots,d}\), \(N=4d+1\), with possible balanced core substitutions. Exterior group \(i\) receives from all core predecessors and sends to its position and all core successors. Any subset of eligible intergroup arcs may be present. Use **translated order**, with step \(d\) in the ordinary circle.

**Theorem 51C.** Suppose positions \(0,\ldots,h+4\) are occupied for some \(1\le h\le N-5\). If the original tests confine exterior prices to positions \(0,\ldots,h-1\), the simultaneous batch excludes strictness. The same conclusion holds if some *subset* of the forced price equations gives this confinement. The proof allows arbitrary legal interiors and arbitrary further occupied positions.

In particular, take **any consecutive run of arbitrary legal groups**, followed by four occupied groups with triangle-free underlying graph and preceded by a hole. Require that each occupied position elsewhere, including the last of the four, be followed by a hole or by a triangle-free group. For a run of length \(h+1\) with \(h\ge1\), (49C2) forces exactly the confinement needed here, possibly with further equations. Indeed, a feasible exterior zero slack requires a transitive triangle in the *next* group. The last arbitrary group and every later group in the specified run therefore lose their prices. The unrestricted portion can occupy all but five positions. A run of length one already falls under (49C2).

**Proof.** Use \(a,u\) for the core input and price totals, \(b,v\) for the exterior totals, and \(e\) for the core slack, averaged within balanced blocks. Write \(X=a+b,\ Y=u+v,\ H=X-Y\). The aggregation and the two-ball estimate of Turn 49 §3.1 give
\[
 BX=\mathbf1+e+b,\quad LX=B^TY+b+3v,\quad
 1-\sum Y=\frac{\sum(3v-e)}N,\qquad H_i\ge b_i+\tfrac53v_i
 \quad\text{at occupied }i.
\]
Here \(A,B,L\) refer to the unsubstituted core. Set \(U=B^{-1}\) and
\[
 M=3U+U^T-4J/N^2,\qquad P=3(U+U^T)-4J/N^2 .
\]
Substitute \(X=\mathbf1/N+U(e+b)\) in the second equation and use \(2L=4J-B-B^T\). This gives
\[
 2H=Me+Pb+6U^Tv.                                             \tag{51C1}
\]
Also \(\sum H=\sum(b+3v)/N\), so full occupancy already excludes strictness by summation. Otherwise \(h+5<N\). It suffices to construct \(r\ge0\) supported on the occupied run with
\[
 P r\le2r,\qquad (M^Tr)_l+2(Ur)_i-\tfrac{10}{9}r_i<0
 \quad(0\le i<h,\ 0\le l<N).                                  \tag{51C2}
\]
Indeed \(\rho=\max_l(M^Tr)_l\ge0\) by the row sums of \(M\). Multiply (51C1) by \(r^T\), bound the \(e\) term by \(3\rho\sum v\) and use the lower bound on \(H\). The result is impossible if \(\sum v>0\), a necessary condition for strictness. The inequality for \(b\) in (51C2) is global, even at positions with no price.

**PROVED · Exact inverse on five consecutive weights.** Use the vector
\(K=(3,8,14,8,3)\) on \(0,\ldots,4\), zero elsewhere. For the next three sequences use zero on negative indices and continue the final entry constantly to the right.
\[
 R=(3,8,14,20,23,24),\quad D=(0,4,16,28,40,48),\quad
 C=(24,64,112,280,384,432)/9 .
\]
For \(5-N\le t\le N-1\) one has
\[
 (UK)_t=-12+\frac{40-24t}{N}+\frac{36}{N^2}+R_t .             \tag{51C3}
\]
To see this, write \(Sx_i=x_{i+1}\). The ordinary shift is \(S^{-4}\), hence \(B(I-S^4)=4S-3I-S^4\) by telescoping. Apply the latter polynomial to the proposed right side of (51C3). The affine part is annihilated and
\(4R_{t+1}-3R_t-R_{t+4}=K_t-K_{t+4}\) on the integer line with \(K\) supported at \(0,\ldots,4\). It suffices to take representatives \(-4,\ldots,N-5\), since \(N\ge9\) and the affine drop of 24 at translation by \(N\) cancels the jump of \(R\) on the overlap. Thus the error after multiplying by \(B\) is constant, as \((4,N)=1\). The proposed column sums to \(36/N\), giving zero error. Invertibility also follows from \(\det B\equiv1\bmod4\).

Reflection gives \((U^TK)_t=(UK)_{4-t}\). Consequently
\[
 \begin{aligned}
 (PK-2K)_t&=-48/N+72/N^2-\xi_t,\\
 (M^TK)_t&=24+(48t-128)/N-D_t,\qquad
 2R_t-\tfrac{10}{9}K_t=C_t ,
 \end{aligned}
\]
where \(\xi=(0,4,16,4,0)\) on the five positions and zero elsewhere. These identities follow by direct substitution on the same representative range. In particular **every nonnegative sum of these translates pays for all exterior input**.

**PROVED · Combining translates.** Take \(r=\sum_{j=0}^h w_j K_{\cdot-j}\), with \(\sum w_j=N\). All needed differences of indices lie in the range of (51C3). The second expression in (51C2) is exactly
\[
 T_l+Z_i+72/N,\quad
 T_l=48l-\sum_j w_jD_{l-j},\quad
 Z_i=-48(i+1)+\sum_j w_j C_{i-j}.                             \tag{51C4}
\]
For \(h\le3\) take \(w_0=25/4,\ w_h=N-25/4\), with all others zero. Then \(Z_i\le-94/3\) and \(T_l\le23\). For the latter bound \(l\ge h+5\) gives \(48(l-N)\le0\). Earlier terms are largest at \(N=9\) since \(D\ge0\), and substitution up to \(h+4\) gives the bound. Thus (51C4) is negative.

For \(h\ge4\), one has \(N\ge13\) by exclusion of full occupancy. Start with the infinite profile
\[
 w_0=41/9,\quad w_1=w_2=0,\quad w_j=1\quad(j\ge3).
\]
Keep the entries before \(h\), put \(w_h=N-h-14/9\ge31/9\), and discard the rest. On the infinite profile one has
\[
 T_l\le268/9,\qquad Z_i\le-968/27 .
\]
In fact the differences of both sequences vanish from index 7 onward, since the coefficient sequences end in the constant 48 and all weights from index 3 are one. The lab evaluates the initial terms exactly. Truncation leaves all needed \(Z_i\) unchanged. For \(l\le h\) it also leaves \(T_l\) unchanged. At \(l=h+t,\ 1\le t\le4\), the extra weight at \(h\) compensates the lost terms because \((22/9)D_t\ge\sum_{s=0}^{t-1}D_s\). For \(l\ge h+5\) use \(T_l=48(l-N)\). Finally \(268/9-968/27+72/13<0\). This proves (51C2) and the theorem. \(\square\)

### 3.2 KILLED · Two consecutive original faces can both be feasible

**KILLED.** The assertion that consecutive zero-slack faces cannot both occur in the original list of feasible faces fails even with complete joins and **strict** witnesses. Use \(N=61,d=15\), singleton core positions, and groups on translated positions \(0,\ldots,6\) of sizes
\[
 (m_0,\ldots,m_6)=(1,80,80,1,1,1,1).
\]
Each is a transitive tournament and all eligible joins are present. The graph is legal by projection and strong by the contacts with the core. In the same graph there is one strict point zeroing every exterior slack at 0 and another zeroing every exterior slack at 1. These are separate points. **PROVED.** The original batch still excludes strictness by Theorem 51C with \(h=2\), since (49C2) forces price zero at positions 2 through 6.

**PROVED · Exact reconstruction.** The search uses a compression for a transitive group. For an interior of length \(m\) in forward order, write \(R=a_j-u_j\), \(v=v_j\). With complete joins the individual stationarity equation is
\[
 t_k=R-4v+y_k+4\sum_{l<k}y_l .
\]
For these witnesses it suffices to place all \(v\) on the last member, so \(b_j=mR-(4m-1)v\). The inputs before the last are \(R-4v\) and the last has \(R-3v\).

For each face \(p\) below the first three sets specify allowed supports, with all other entries zero. The final two sets specify required zeros.

| \(p\) | \(e\) | \(b\) | \(v\) | \(a=0\) | \(u=0\) |
|---|---|---|---|---|---|
| 0 | 1,3,4,57 | 1,2,3,4 | 2,4,5,6 | 0,59 | 0,1,2,60 |
| 1 | 2,3,4,5,58 | 0,2,3,4,5 | 5,6 | 1,60 | 0,1,2,3 |

Adjoin the scale \(c\) to the twelve unknowns. Put \(X=U(c\mathbf1+e+b),\ a=X-b,\ u=U^T(LX-b-3v)-v\). Impose \(c=1\), the six zeros in the last two columns, and the six equations for \(b_j\) just given at \(j\ne p\) among the occupied positions. The lab solves both square systems over the rationals, expands the actual 226-vertex graph and clears denominators to check every original inequality and equation, the two strict price sums and the specified zero faces. This construction certifies existence without any inference from floating-point feasibility.

**OPEN.** Strict survival of one original round for general attachments is unresolved. Equations (51C2)–(51C4) make the remaining support issue explicit. The proof uses an occupied run with five positions available beyond the possible price support. Several separated regions of possible prices need not have such a run.

### 3.3 PROVED · Strict noncore primes with unbounded minimum batch size at three

**Theorem 51D.** For each integer \(m\ge4\) there is a strong legal prime of order \(5m+15\) with a strict weak-system point. One original round excludes even weak feasibility. Yet every selection of at most
\[
 k_m=\left\lfloor\frac{96m-292}{627}\right\rfloor
\]
of the original forced equations admits strictness. In particular \(m=17\) requires at least three. There is **no constant upper bound** on the size of a smallest conclusive batch for strict noncore primes.

Let \(Q\) be the 20-position seed of [Turn 45 §7.4](dag_turn45_trackA.md), with indices starting at 0. Define \(J_*=\{2,6,10,14,18\}\). The only arcs between these positions are \(i\to i+4\) modulo 20. Replace each by an independent set of size \(m\), using common labels \(1,\ldots,m\). Keep the remaining positions singleton. On each of the five indicated joins omit the matching of equal labels. Keep all other joins complete.

**PROVED · Graph and noncore properties.** A forbidden short cycle would project to a forbidden closed walk in \(Q\). Deleting all five designated quotient arcs still leaves a strong graph, checked by reachability. Its paths lift, including positive-length return walks between members of a position. To check primeness, start with any two positions and repeatedly adjoin positions distinguishing previously included positions by their fixed incidences, ignoring every comparison using an incidence within \(J_*\). The lab checks that every pair closes to all twenty positions. Thus a module meeting two positions must meet all positions, since every vertex at a newly distinguishing position must be included. Each expanded position also distinguishes two singleton positions, forcing full inclusion. A module wholly within one expanded position cannot contain two vertices because the next matching distinguishes them.

Write \(D\) for the quotient matrix of just the five indicated arcs. On the subspace of vectors constant on each position the matrix \(I+A+2A^T-J\) of the expanded graph acts by
\[
 I+(Q+2Q^T-J)\operatorname{diag}(1,1,m,1,\ldots,1,1,m,1)-D-2D^T .
\]
On the complementary space of within-position deviations it acts as \(m-1\) copies of \(I-D-2D^T\) restricted to \(J_*\), since only the omitted matchings survive from the joins. Its determinant is therefore
\[
 (-22)^{m-1}\,11(73m+64)
 (16531m^4-19278m^3+14584m^2-4957m+1111)\ne0 .
\]
The lab computes both determinants and verifies positivity of the remaining factor by translation at \(m=4\). This excludes the diagonal weak points present in balanced-core attachment presentations.

**PROVED · Two common dual certificates.** Work at scale \(c>0\), with \(x,y\) the 20 input and price totals. Put
\[
 s=(I+3Q)x-c\mathbf1,\qquad E=(I+3(J-I-Q-Q^T))x-(I+3Q^T)y.
\]
Use \(z=1/m\). Averaging over each position gives \(S\ge0,\ T=0\). Off \(J_*\) these are \(s,E\), and on \(J_*\), for \(j=i+4,\ l=i-4\), they are
\[
 S_i=s_i-(1-z)x_i-3z x_j,\quad
 T_i=E_i+(1-z)(2x_i+y_i)+3z(x_j+x_l+y_l).
\]
Indeed the independent set changes the internal terms to \(3x_i-z(2x_i+y_i)\) in stationarity. Each omitted matching sees a \(z\) fraction of the adjacent totals in the averaged rows.

Define \(f=s_2-x_2-3x_6,\ g=\sum_{i\in J_*} y_i\). The following two inequalities hold coefficientwise, writing \(Z=c+\sum_i(x_i+y_i)\).
\[
 \begin{aligned}
 2S_3+2S_7+3S_{11}+2S_{15}+\beta^TT-5f&\le-2Z,\\
 S_8+2S_{19}+\eta^TT-49g&\le-Z,
 \end{aligned}
\]
where, in quotient order,
~~~text
beta = -1  0 -4 -1   0  0 -2  2   1  0  0  2   1 -1  1  1  -1 -2  0  0
eta  =  0 -8  4  3  -4 -6  0  1  -2 -6  0  2  -3 -6  0  4  -2 -5  2  3
~~~
The lab checks all coefficients at \(z=0,1/4\), sufficient by affinity. Thus \(f>0\). Each individual slack at position 2 is at least \(f\), since dropping all internal input and all input from position 6 can only lower it. Rotation by four gives the same conclusion throughout \(J_*\). The original tests force **every individual price** in those positions to zero. But \(49g\ge Z>0\), excluding the batch.

**PROVED · Withstanding arbitrary small subbatches.** The next construction makes the price loss depend only on the number of distinct labels prescribed zero. Use the homogeneous scale and totals
\[
 \begin{aligned}
 c&=6(10080m+5497), & a&=6(552m+411),& b&=3(573m+530),\\
 C&=2(312m-949),& d&=6(2106m+1066),& V&=6903m+3796 .
 \end{aligned}
\]
On each consecutive group of four positions take input totals \((a,b,C,d)\) and price totals \((0,0,V,0)\). Substitution gives \(T=0\), nonnegative singleton slacks and \(5V<c\). All input totals lie between zero and \(c\). The lab checks each polynomial identity, including the lower bound \(s_i-4C\ge0\) at expanded positions, by expanding at \(m=4\).

Let \(W=(2C+V)/m\). For any chosen set of \(k\le k_m\) labels use identical allocations in every expanded position. Give each chosen label input \(W/2\) and price zero. Give each other label
\[
 x'=\frac{C-kW/2}{m-k},\qquad y'=W-2x'.
\]
These are nonnegative because \(2C/W=(96m-292)/627\), \(k<m\) and \((m-k)y'=V\). They have the required totals. The value \(2x_{\rm label}+y_{\rm label}\) is \(W\) on **every** label. Hence each individual stationarity correction is
\((2C+V)-W+3W=(1+2/m)(2C+V)\), exactly its aggregate value. Each expanded slack is at least \(s_i-4C\). This verifies the full weak system with strictness after dividing by \(c\).

For \(m\) with \(k_m\ge1\), every individual price face thus admits strictness, including all singleton price faces. Only price equations can be forced. A subbatch of size at most \(k_m\) names at most \(k_m\) distinct labels, and the allocation just constructed meets all of it simultaneously. When \(k_m=0\) only the strict starting point is required. This proves Theorem 51D. \(\square\)

**BARRIER / OPEN.** Any strategy that always extracts a bounded number of original forced equations fails on this family. The full simultaneous test succeeds throughout it. General one-round exclusion for strict noncore primes at three remains open.


## 4. PROVED / KILLED / OPEN · Two predecessors, fractional rates and a necessary support enlargement

### 4.1 PROVED · The two-predecessor mass regime

Use the first failing order of the covering inequality \(L[z]\ge1\) for \(z\ge0,\ Bz\ge\mathbf1\), and minimize cost across all legal graphs at that order including reversals. Retain the single slack and mass hypothesis of [A49 §4.1](dag_turn49_trackA.md):
\[
 Bz=\mathbf1+t e_i,\quad B^T\mu=Lz,\quad z>0,\quad
 \mu\ge0,\quad\mu_i=0,\quad t>0,\quad m=L[z]=\sum\mu=1-\delta<1,\quad Z=\sum z\ge1 .
\]
Set \(v=z+h\mu,\ \gamma=qZ-1,\ x=z_i,\ C=O_i,\ F_*=F_i,\ I=I_i\).
Recall \(0<x<1/q,\ \gamma\ge k,\ B^Tv=\gamma\mathbf1-te_i,\ \gamma^2=1+qhm+2qxt,\ L[v]=m(1+qhm)\).

Suppose \(I=\{j,l\}\) and neither predecessor shares an exit with \(i\). By A49 §4.2 the predecessors are independent, \(A_*=O_j\setminus\{i\}\) and \(B_*=O_l\setminus\{i\}\) are nonempty disjoint subsets of \(F_*\), and after relabeling
\[
 P=v_j\ge Q=v_l,\quad P>x,\quad
 a=v(A_*),\quad b=v(B_*),\quad W=Pa+Qb,\quad
 Y=P+Q=(\gamma-x-t)/q\le(k-x)/q,\quad f=v(F_*).
\]
These structural inputs use saturation and the antichain property of tight exit sets. In particular each exit in \(A_*\) starts a return to \(i\) of length at most \(q-1\) from that exit, and the last predecessor must be \(l\). The converse holds for \(B_*\).

**PROVED · All cutoffs.** With \(\rho=(2q^2-2q+1)/q^3\),
\[
                   W>\frac{\rho Y}{2k(1+2hkq^2)}.                 \tag{51E}
\]
For \(x\le1/(2q^2)\), both exterior exit masses are at least
\((1-qx-Y)/q\ge(1-(q^2-1)x)/q^2>1/(2q^2)\)
by the tight forward rows. Otherwise use the reverse cost estimate in A49 before integrating the tail. After erasing \(I\cup\{i\}\) the cost on \(H=C\cup F_*\) satisfies
\[
 h(L[v_H]-G_0^2)\le-\rho qY/k+2qW,\qquad G_0=\gamma-qx ,
\]
using extension by zero. Erase also every destination receiving predecessor mass greater than \(x\). Their mass is at most \(W/x\), and all of \(C\) remains. The contact loss from \(i\) and the two predecessors at any remaining site is at most \(qx\), since the destinations are disjoint. Proper validity gives \(L[v_H]\ge(G_0-qW/x)_+^2\). Moreover \(G_0^2=k^2-qh\delta+qhx^2-2q^2xY<k^2\), since \(Y-hx/q=z(I\cup F_*)>0\). Combining proves (51E), linear in \(Y\) even as \(Y\) decreases.

**PROVED · Theorem at three.** Define \(\epsilon=\gamma-2,\ \tau=t-\epsilon=2-x-3Y\) and \(s=Q/x\). Then
\[
 \boxed{\,W>1/14,\qquad x<2/7,\qquad 0<s<4/9,\qquad 0<\tau<4/11\,}       \tag{51F}
\]
and the following coupled restrictions hold:
\[
 \begin{split}
  s(18-15Q-18x)+13x+22\tau&<8,\\
  21x+17\tau/3+s(6-14x-5Q)&<6 .
 \end{split}                                                        \tag{51G}
\]
Thus **exactly one** predecessor is heavier than the slack input. The second is below \(4x/9\). The total exterior escape has an absolute lower bound.

**Proof.** At three, \(A_*\to l\) and \(B_*\to j\) are complete by the return paths. No arc joins the two sets in either direction, since it would close a triangle. The incoming sets of both predecessors lie wholly in \(F_*\). In particular
\[
 \begin{split}
 f-a&\ge(\gamma-P)/3,\quad f-b\ge(\gamma-Q)/3,\quad
 f=m-x/3-\mu(C)\le m-x/3,\\
 b_0&=(1-3x-Q)/3\le b\le m-x/3-(\gamma-Q)/3 .
 \end{split}                                                        \tag{51H}
\]
The identity for \(f\) follows from \((Lz)_i=x+3z(F_*)=3\mu(I)\). The lower bound on \(b\) uses the tight row at \(l\). We have
\[
 3\delta=6x\tau-(4-6x)\epsilon-\epsilon^2,\qquad
 \gamma^2-6xt=4-3\delta ,
\]
so \(\tau>0\) and \(\delta\le2x\tau\).

Delete \(i\) in reverse and reduce \(j,l\) by \(r,u\), respectively, with
\(0\le r\le x,\ 0\le u\le\min(x,Q)\). All remaining reverse scores are at least \(G_0\), erasing zeros as well. No site loses more than \(3x\). Write \(D(r,u)\) for \(G_0^2\) minus the resulting cost. Then \(D(r,u)\le0\), and
\[
 \begin{split}
 D_0&=\delta\gamma^2+6mxt-6\gamma x+10x^2+6xf,\\
 D(r,u)&=D_0+2r(3m+1-P-3x-3a)+2u(3m+1-Q-3x-3b)\\
       &\hspace{12mm}-r^2-u^2-6ru .
 \end{split}                                                       \tag{51I}
\]
Indeed \(L=3J-B-B^T\) gives the two parentheses as \((Lv)_j,(Lv)_l\), and \(j,l\) are a gap.

If \(Q\ge x\), direct substitution gives
\[
 D(x,x)=x[(8-28x+20\tau)/3+6(f-a-b)]+\delta(4-3\delta-12x).
\]
Now \(0<\tau\le2-7x\) and \(f\ge a+b\). The last factor is at least \(4-6x(2-7x)-12x=42(x-2/7)^2+4/7\). This is impossible.

Thus \(Q<x\). Apply (51H) to \(D(x,Q)\), using the lower bound on \(f-a\) and the upper bound on \(b\). This gives
\[
 0\ge D(x,Q)\ge
 \tfrac{x}{3}\{s(18-15Q-18x)+13x+22\tau-8\}
 +\delta(4-3\delta-6x)+2\epsilon(x+Q).
\]
The coefficient of \(\delta\) is positive since \(\tau<2-4x\) and \(4-18x+24x^2>0\) for \(0\le x\le1/3\). This proves the first line of (51G). Its braced expression is concave in \(s\), with \(Q=sx\). At \(4/9\) and \(1\) it equals \(55x/27+22\tau\) and \(10-20x+22\tau\), respectively. Consequently \(s<4/9\), and then \(\tau<4/11\).

For a second estimate use the single-site reverse repair \(v+(t/3)e_j\) at threshold \(\gamma\). Global minimality gives \(2(Lv)_j\ge18mx-t/3\). On the light row use \((Lv)_l\ge1+\gamma-2x-2Q\) by (51H). Substituting both bounds and \(f\ge(\gamma-Q)/3+b_0\) in (51I) yields
\[
 0\ge x[21x-6+17\tau/3+s(6-14x-5Q)]
     +\delta(4-3\delta-18x^2)+\epsilon(2Q+5x/3).
\]
Here \(4-3\delta-18x^2\ge4-12x+6x^2>0\), and \(6-14x-5Q>0\) by \(s<4/9\). This proves the second line of (51G) and \(x<2/7\).

**PROVED · Erasure of the heavy destinations.** Suppose now \(W\le w_*=1/14\). Then \(P=(2-x-\tau)/3-Q>2/7\), hence \(a\le w_*/P<1/4\). Delete \(I\cup\{i\}\) and then all of \(A_*\) in reverse. Since \(Q<x\), the remaining threshold is at least \(G_0-3a>0\). Write \(M=v(H)=(\gamma+1)/3+m-x-Y\). The cost before removing \(A_*\) is
\[
 U=3M^2-2\gamma M+6[x(M-f)+W].
\]
This follows by pairing \(v_H\) with the surviving reverse scores. The removal saves at least \(6ab+3a^2-2(\gamma-3P)a\). Indeed all \(A_*,B_*\) pairs are gaps, and the internal reverse scores on \(A_*\) are at most \(\gamma-3P\). Thus
\[
 0\ge (G_0-3a)^2-U+6ab+3a^2-2(\gamma-3P)a.
\]
Insert \(f\ge(\gamma-Q)/3+b_0\), and put
\[
 c=4-4Qx+17x^2/3-2x\tau/3-34x/3-\tau^2/3-4\tau/3.
\]
Expansion bounds the last right-hand side below by
\[
 c-6W+(10x-10-8Q-2\tau)a+12a^2
 +6a(b-b_0)+\delta(2x+2\tau+4-3\delta)
 +4\epsilon^2/3+\epsilon(16/3-6x-8a).
\]
Every term after \(12a^2\) is nonnegative. The quadratic in \(a\) decreases on \([0,1/4]\), and \(b_0>0\). Consequently
\[
 0\ge c-6w_*+(10x-10-8Q-2\tau)A+12A^2,\qquad
 A=(w_*-Qb_0)/P\in[0,1/4].                                      \tag{51J}
\]

**PROVED · Rational certificate.** The lab excludes (51J) on the entire box \([0,2/7]\times[0,4/9]\times[0,4/11]\) of \(x,s,\tau\) subject to (51G). Bound \(Q=sx\) by endpoint products. Reject when either left side of (51G) is already too high, using lower endpoints of the factors and upper endpoints for subtracted variables. For an upper bound on \(A\) use the lower \(Q,b_0,P\) in its formula, rejecting a negative numerator. This bound stays below \(1/4\). Use it in the decreasing quadratic, the lower linear coefficient, and termwise lower bounds for \(c\). Bisect the side of greatest length weighted by \(7,1,2\), respectively. There are 1,113 nodes including internal nodes, depth at most 18, and least certified positive lower bound \(128133045329/18283644138912768\) on the tested leaves. This proves (51F).

**OPEN.** These are necessary conditions. They exclude the entire small-\(W\) region at three. They leave the asymmetric large-\(W\) case and shared exits unresolved, as well as the full conversion of a covering failure to a game.

### 4.2 PROVED / BARRIER · Testing all fractional rates

For \(q=3\) take a legal binary upper quotient. Allow independent rates in \([0,1]\) on each permitted arc, including internal arcs after substitution. As in A49 §4.3 assume each upper block has probabilities \(\sigma,\pi\) with
\(B_{\rm int}^T\sigma\le\mathbf1,\ B_{\rm int}\pi\le\mathbf1,\ L_{\rm int}\pi\ge\mathbf1\).
Singletons satisfy the hypothesis. For the opposite orientation impose the tests in that orientation. Below \(B,L\) denote the upper quotient matrices.

**PROVED · A support sum in both orientations.** For any nonempty set of quotient rows \(T\) let
\[
 R=\max B^T\mathbf1_T,\qquad C_0=\max B\mathbf1_T,\qquad
 D=\min L\mathbf1_T .
\]
If \(D|T|\ge R C_0\), there is no positive-input deficient complementary minimum in either box. Indeed the block totals \(x,y\) of input and multipliers at such a minimum would obey
\[
 S=Bx-\mathbf1\ge0,\quad G=B^Ty-Lx\ge0,\quad
 x,y\ge0,\quad d=1-\sum y>0 .
\]
This follows by increasing all rates to the upper support and averaging the two sets of rows with \(\sigma,\pi\), respectively. Thus \(|T|\le R\sum x\) and \(D\sum x\le C_0\sum y<C_0\). Reversal interchanges the two maxima.

This settles both full boxes for the **whole families** of sinkless primes in [T46 §3.3](dag_turn46_uhp_datg.md) and [T48 §3.3](dag_turn48_uhp_datg.md). Take all old sites for \(T\).

* In T46 there are \(N=2^j-1\) old sites, \(j\ge7\) in that construction. They have internal in- and outdegree \(j\). Every new site receives from at most one old site and hits at most \(j+1\) of them. Thus \(R\le3j+1,\ C_0\le3j+3,\ D\ge3N-6j-2\). Since \(N\ge16j\) by induction, the strict product test follows by expansion in \(j-7\).
* In T48 there are \(15l\) old sites with internal degrees four, \(l\ge9\). Each cycle site receives from one old site and hits \(4(l-2)\) old sites. The apex receives from one old site and hits none. Thus \(R=13,\ C_0=12(l-2),\ D=33l+21\), again with strict product inequality.

At orders 135 and 271 the lab reconstructs both graphs, checks legality, primeness, strong connectivity, sinklessness in every outgoing neighborhood and underlying four-clique exclusion. The triples \((R,C_0,D)\) are \((22,24,337)\) and \((13,84,318)\).

**BARRIER · The averaged disjunction itself has survivors.** Write
\[
 T_j=2(G_j-S_j)+4x_j+y_j,\qquad y_j=0\ \text{or}\ T_j\ge0 .       \tag{51K}
\]
This is A49 (49J) in doubled units, allowing expansion at every position. On the legal strong prime with row masks \((2,8,11,16,33,7)\), the following integer data have threshold 1146:
\[
 x=(147,333,1,271,292,138),\qquad y=(0,255,0,361,211,318).
\]
With threshold 1146 replacing one in \(S,d\), the deficit is one. Direct evaluation gives
\[
 S=(0,0,1108,1,1,435),\quad G=(627,0,77,0,0,0),\quad
 T=(1842,1587,-2058,1443,1377,0).
\]
This kills universal infeasibility of **the averaged relaxation**. The equality \(T_5=0\) at positive price already loses the strictly positive diagonal correction in the orientation bound of A49. These totals alone do not realize a minimum.

**PROVED · Strengthening on priced supports.** If each internal positive-price support satisfies reverse weighted CH, omit the final \(+y_j\) in (51K). Indeed at every positively priced site the reverse score on the sum of input and multipliers equals \(3\sum x-1\) by complementarity. On the priced support choose a site with internal upper reverse score on the prices at most \(y_j\). Its internal input contribution is at most \(3x_j\). The external contribution is at most the complete joins applied to \(x+y\). This proves the strengthened sign. It applies in particular to singleton blocks, and to any induced-priced restrictions covered by the appropriate proper-order hypothesis. The lab excludes both orientations of the six-site quotient with this stronger condition, in five nodes each.

**PROVED · Sampled stress test.** The seeded lab makes 48 proposals, alternating in a two-to-one ratio between saturating Hamilton cycles of random orders 10 through 23 and editing and resaturating the collective 20-site quotient. Both orientations of each strong prime output are tested with (51K), allowing every position to expand. All 74 oriented tests close, 45 requiring branching, in 474 total nodes with largest tree 23. At each split an integer feasible vector violates the selected disjunction, then the children impose either \(y_j=0\) or \(T_j\ge0\). Each exclusion uses the integer Farkas check of A39, proving \(d\le0\) on the homogeneous system. No failed floating-point optimization is used as evidence.

**OPEN.** This does not establish any genuinely deficient positive complementary minimum on a legal oriented support. At zero inputs additional stationarity multipliers can enter. The box exclusions concern positive-input minima only.

### 4.3 KILLED / PROVED · The predecessor transfer needs new support

Use the half-contact setting of A49 §4.4 at three. Write \(C=O_i\) for an induced cycle of length \(n=4\) or 5, \(I_*=I_i,\ D=F_i\). Each \(f\in D\) receives from at most two cycle sites. We seek a nonnegative pair of positive combined mass, \(X=\sum x,\ Z=\sum z\), satisfying
\[
 x_j+x(I_j)+2z(O_j)\le X,\qquad z_j+2x(I_j)+z(O_j)\le Z,\qquad
 B[D]z_D\le z(D)\mathbf1.                                         \tag{A1}
\]
On the following infinite families **every** solution must have
\[
                         z(C)+x(D)>0 .                            \tag{51L}
\]
In particular (49K) fails even if its maximum \(u\) is replaced by any larger upper bound. The obstruction survives freeing the cycle weights in \(x\), both apex entries, both predecessor vectors and the entire scale of the packed exterior. Adding cycle prices in \(z\) suffices.

**Construction.** Take \(N=40+60r,\ r\ge0,\ l=(N-1)/3\). Let \(D\) consist of an interval \(E\) on \(0,\ldots,3l\) with steps \(1,\ldots,l\), and any nonempty legal block \(U\). Put \(f=3l\). Include all joins
\[
                 \{l,\ldots,3l-1\}\longrightarrow U\longrightarrow f.
\]
Site \(j\in E\) receives from cycle positions \(j,j+1\) modulo \(n\), and each member of \(U\) receives from any zero, one or two cycle positions. No exterior site sends to the cycle. Use a directed square on \(I_*\), joined completely to the apex and to the first \(N/2\) sites of \(E\). The last \(N/2-l\) sites of \(E\) send completely to \(I_*\). The remaining joins are \(i\to C\) only.

**PROVED · Geometry and packing.** Both the full graph and \(D\) are strong. A triangle via \(U\to f\) would require \(f\) to hit a sender into \(U\), but its exits inside \(E\) are precisely \(0,\ldots,l-1\). No interval step from the first \(N/2\) sites reaches a sender to \(I_*\), and no other interblock triangle or digon is possible. The interval is legal since \(3l<N\). Both contact bands have at least \(n\) consecutive sites, giving all rotations of the two-parent signature. Every exterior packing of mass \(b\) satisfies
\[
                      N z(E)+6l z(U)\le Nb
\]
by summing its rows on \(E\). Thus \(z(U)=0\). Equality throughout \(E\) forces \(z_j=b/N\) there, by invertibility of its \(B\) modulo three. This law packs also at \(U\), since there each row sees just \(b/N\) in priced exits. In particular the packed law has precisely \(2/n\) of its mass in the exits of each cycle site. Failure of the old envelope cannot be attributed to an imbalance in this constraint.

**PROVED · Separation.** Suppose \(z(C)=x(D)=0\), and put
\[
 y=x(C)/n,\quad d=x_i,\quad r_*=x(I_*),\quad e=z_i,\quad p=z(I_*),
 \quad b=z(D),\qquad X=ny+d+r_*,\quad Z=e+p+b .
\]
The following five forms are nonnegative:
\[
 \begin{aligned}
 R_1&=n(Z-2y-2d)-2b,\\
 R_2&=2X-4e-2b-p-r_*,\\
 R_3&=20(X-2y-2p)-13b,\\
 R_4&=3(Z-4y-p)-b,\\
 R_5&=3(Z-4y-2r_*)-b .
 \end{aligned}
\]
Sum the second rows on \(C\) for \(R_1\). Average the first rows on the predecessor square for \(R_2\), counting each first-vector mass twice and each internal second-vector target once. For \(R_3,R_4\) average the two tests over \(n\) consecutive senders to \(I_*\), using \(l/N\ge13/40,\ (l+1)/N\ge1/3\). For \(R_5\) average the second tests over \(n\) consecutive receivers from \(I_*\). All these averages work with arbitrary cycle and predecessor weights.

In variable order \((y,d,r_*,e,p,b)\), the following integer multipliers on the five forms give strictly negative coefficient vectors:
\[
 \begin{array}{c|c|c}
 n&\text{multipliers}&\text{coefficients}\\ \hline
 4&(6,13,1,3,6)&(-12,-2,-3,-1,-11,-9)\\
 5&(8,27,1,13,8)&(-2,-6,-1,-5,-3,-1)
 \end{array}
\]
This proves (51L) and rules out (49K).

**PROVED · Full dual.** Set \(x_C=\mathbf1,\ z_C=\mathbf1/2,\ z_i=2\), zero elsewhere. The totals are \(n,2+n/2\). The apex loads are \(n,2+n/2\), the cycle loads \(3,3\), the predecessor loads \(4,2\), and exterior loads at most \(2,4\). Exterior packing holds with zero exterior mass. Thus cycle prices alone provide a sufficient enlargement. The lab solves both the homogenized (49K) system and unrestricted (A1) on six seeded instances with varying interiors, nonuniform degrees and cross-signature arcs, verifying the exclusions by integer duals and the solutions by integer primals. The five-row separation is universal on the displayed family. **OPEN** whether every half-contact graph admits unrestricted (A1).

