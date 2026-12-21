# Turn 52 · Short returns, independent triples and substitution

**OPEN.** I do not prove unrestricted Caccetta–Häggkvist (CH). I obtain an equivalent finite trace inequality and a stronger, sharp candidate. They use the same short-return tensor. The distinction between equivalence and sufficiency matters here.

**PROVED · Main reduction.** Fix *any* integers \(b\ge3,\ L\ge1\) and any \(\xi>0\). For a test graph require that every \(b\) distinct vertices, with any prescribed directions to a new vertex, have at least \(L\) simultaneous witnesses outside the tuple. Require \(n\ge b\). In particular the graph is strong and prime, and every arc lies in at least \(L\) directed triangles. Write \(d\) for its constant outdegree and \(T=\operatorname{tr} A^3\). Then CH(3) is **equivalent** to

\[
 \boxed{\qquad
 25\cdot12^6\,n^3 T\ \ge\ (3d-n)^6
 \qquad(0<3d-n<\xi n).\qquad}                                      \tag{1}
\]

Only loopless oriented graphs meeting the tuple test need be considered. This removes the zero-return condition entirely from the test class. The proof works at every cutoff, with a sum of short traces. It uses no quantitative hypothesis about a minimal counterexample.

**OPEN · Sharp candidate.** On the very same class, ask for
\[
                         2T\ \ge\ n(3d-n)^2.                       \tag{2}
\]
**PROVED.** This is equivalent to each of the following universal assertions, which are themselves **OPEN**.

* On every outregular oriented graph with \(n\le3d+1\), there are at least as many unordered nonadjacent pairs with a marked common successor as independent triples, counting all choices of the mark.
* For every zero-diagonal stochastic matrix \(R\) and positive vector \(u\) with \(R_{ij}/u_j+R_{ji}/u_i\le1\), writing \(U=\sum u_i\), one has \(2\operatorname{tr}R^3\ge U(3-U)_+^2\).
* The weighted inequality (13) below holds on every oriented graph. It is preserved under arbitrary heterogeneous lexicographic substitution. A least counterexample to that version must be prime.

**PROVED.** The sharp candidate implies CH(3). I do not prove the converse. The sixth power in (1) comes from a finite conversion of a small nonzero trace into a graph with zero trace. No smaller exponent than two can work in (2) in normalized units. Even the natural assignment proof of the independent-triple assertion fails.

**PROVED · Reading conventions.** Status labels govern the result and proof that follow them. “PROVED” on an equivalence does not assert its sides. “KILLED” specifies a false statement, “BARRIER” a limitation, and “OPEN” an unsettled assertion here. [The lab](dag_turn52_global_datg_lab.py) replays the finite calculations. Proofs with arbitrary parameters are given below.

## 1. PROVED · The tensor and the exact CH-equivalent inequality

Rows are tails. At cutoff \(q\ge3\), CH means that minimum outdegree at least \(n/q\) forces a directed cycle of length at most \(q\). We can restrict to nonempty loopless oriented graphs since a loop or digon already suffices. A legal graph has directed girth greater than \(q\). Write \(O_i,I_i,F_i\) for the out-neighbors, in-neighbors and distinct nonneighbors. On an oriented graph set
\[
 F=J-I-A-A^T,\quad B=I+qA,\quad K=B-J,\quad W=\sum x_i,\quad X=\operatorname{diag}x.
\]
Use \(T_j(A,x)=\operatorname{tr}((AX)^j)\), and omit \(x\) for unit weights. The trace counts rooted closed walks. At three a directed triangle has three possible roots. For binary \(A\),
\[
 AXA=(AXA)\circ A+(AXA)\circ F+(AXA)\circ A^T,\qquad
 T_3=\sum_{ij}x_ix_j\big((AXA)\circ A^T\big)_{ij}.                 \tag{3}
\]
The diagonal of \(AXA\) vanishes. For positive weights the last matrix vanishes exactly when \(T_3=0\). We retain its mass when it does not vanish.

### 1.1. PROVED · The soft form, including every cutoff

Let \(C\) be any nonnegative matrix with zero diagonal and \(C_{ij}+C_{ji}\le1\). Its entries can give positive probability to both directions. Let \(x\) be a probability vector, let \(\min_i(Cx)_i\ge a>1/q\), and put
\[
 \eta=(a-1/q)/4,\qquad \mathcal T_q(C,x)=\sum_{j=3}^q T_j(C,x).
\]
Then CH at cutoff \(q\) is equivalent to the universal inequality
\[
           \boxed{\quad\mathcal T_q(C,x)\ \ge\
             \eta^{(5q-3)/2}/5^{q-1}.\quad}                       \tag{4}
\]
Here and below one can delete zero weights before the test. The case \(q=3\) has degree six in the excess and a cubic return on the left. The sum starts at three because the random orientation below excludes digons even when the two rates are positive.

**Proof from CH.** Set \(N=\lceil4\eta^{-5/2}\rceil\). Independently label \(N\) sites with law \(x\). Given the labels \(i,j\) on a pair, choose the forward arc with probability \(C_{ij}\), the reverse with probability \(C_{ji}\), and otherwise leave a gap. Use independent choices on unordered pairs. Conditional only on a site's own label \(i\), its outdegree is binomial with \(N-1\) trials and probability \((Cx)_i\).

Call a site bad if its degree is below \(N(1/q+2\eta)\). The mean exceeds or equals this threshold plus \(N\eta\), since \(N\eta\ge1\). For \(m\) independent centered Bernoulli variables of common variance \(v\), the fourth moment of their sum is
\(mv(1-3v)+3m(m-1)v^2\le3m^2\), by expansion. Thus the expected bad fraction is at most \(3/(N^2\eta^4)\le3\eta/16\).

For \(3\le j\le q\), the expected number of simple directed \(j\)-cycles is
\[
                  \frac{(N)_j}{j}T_j(C,x),                       \tag{5}
\]
where \((N)_j\) is falling factorial. Their sites are distinct so their unordered pairs are distinct. Site labels can repeat. If \(\mathcal T_q<\eta/N^{q-1}\), the expected number of bad sites plus short cycles is below \(2\eta N\). Choose a realization below that budget. Delete the bad sites and one vertex per short cycle. Some vertex remains, and every remaining vertex has more than \(N/q\) remaining exits. This contradicts CH. Now use \(N\le5\eta^{-5/2}\).

**Reverse proof, including the equality order.** A legal CH failure can be pruned to constant outdegree \(d\ge n/q\). Substitute a directed \((q+1)\)-cycle at each vertex, with complete joins prescribed by the base. The new degree is \((q+1)d+1\) on \((q+1)n\) vertices. Its density is strictly greater than \(1/q\). A short cycle contained in a cell is impossible, and its projection if it changes cells would give a short closed walk in the base. Uniform weights give a zero left side in (4). This also proves that using a strict excess in (4) loses no equality-order case. \(\square\)

**PROVED · Markov formulation.** Reduce each row of \(C\) proportionally to attain \(Cx=a\mathbf1\). All short traces can only decrease. Set \(R=CX/a,\ u=x/a,\ U=1/a\). Then \(R\) is stochastic and \(C_{ij}=R_{ij}/u_j\). Conversely these formulas with \(x=u/U\) reconstruct \(C,x\) from any admissible \(R,u\). Thus (4) tests
\[
 \sum_{j=3}^q U^{-j}\operatorname{tr}R^j
       \ge 5^{1-q}\left(\frac{1/U-1/q}{4}\right)^{(5q-3)/2},
       \qquad U<q.                                               \tag{6}
\]
On a support without digons, the least column allowances are \(u_j=\max_i R_{ij}\), discarding unused columns or taking a positive approximation. In particular, at three the questions concern the return trace versus the sum of column maxima, with the paired constraint retained when both directions are present.

### 1.2. PROVED · Restriction to primes with prescribed incidences everywhere

Denote the opening tuple condition by \(E(b,L)\). It also holds on shorter tuples by padding. A module is a vertex set whose members have identical incidences in both directions with every outside vertex. A prime has no proper nonsingleton module.

**Proof of the structural claims.** Every ordered pair has at least \(L\) intermediate vertices, \(L\) common successors and \(L\) common predecessors. This gives strength, at least \(L\) directed triangles through each arc, and the neighborhood conditions in both conventions. For instance \(i\to j\) has a common successor, giving an exit for \(j\) inside \(O_i\). An intermediate vertex gives an exit for \(i\) inside \(I_j\). A common predecessor handles the reversed out-neighborhood. If \(i,j\) are in a module and \(k\) is outside, every witness \(i\to w\to j\) must be in the module. Prescribing first \(w\to k\) and then \(k\to w\) contradicts uniform outside incidence. The test also embeds every tournament on at most \(b+1\) vertices by successive extension.

**Finite approximation lemma.** Let \(D\) be any \(d\)-outregular oriented graph of density \(a=d/n>0\). For any tolerance \(\epsilon>0\) there is an outregular oriented graph with \(E(b,L)\), density within \(\epsilon\) of \(a\), and each normalized trace \(T_j/N^j,\ 3\le j\le q\), within \(\epsilon\) of the corresponding trace \(T_j(D)/n^j\).

Take \(m\) independent clones at each vertex, using all prescribed joins, so \(N=mn\). Each normalized trace is unchanged. On each unordered pair independently reserve a directed arc with probability \(\rho\) in each direction, mutually exclusively. Choose \(\rho>0\) small with \(6\rho<a\). Reserved arcs override the blowup. The following conditions hold together with positive probability for a sufficiently large **finite multiple** \(N\).

1. Each vertex has at most \(2\rho N\) incoming and at most \(2\rho N\) outgoing reservations.
2. Every prescribed tuple has at least \(L\) witnesses using reserved arcs alone.

Indeed the fourth-moment bound above gives failure probability at most \(6/(N\rho^4)\) for the first condition. A fixed prescription has \(\operatorname{Bin}(N-b,\rho^b)\) witnesses. For \(N\ge b+L\) the union bound for the second is at most
\[
              (2N)^b L N^{L-1}(1-\rho^b)^{N-b-L}.
\]
Take a multiple for which the two bounds sum to less than one. This is possible by geometric decay.

Each row now has between \((a-2\rho)N\) and \((a+2\rho)N\) exits. Trim only unreserved arcs to \(d'=\lfloor(a-2\rho)N\rfloor\), which exceeds the number reserved per row for large enough \(N\). The number of changed ordered entries relative to the blowup is at most \(8\rho N^2+N\), including overwrites and trimming. Each changed entry affects at most \(jN^{j-2}\) rooted walks of length \(j\), by specifying its position. Choose \(\rho\) small and then \(N\) large so both \(2\rho+1/N\) and \(q(8\rho+1/N)\) are below \(\epsilon\). This proves the lemma. No coherence between separately found graphs is required.

**PROVED · Restriction theorem.** In (4) it suffices to test uniform laws on outregular graphs with \(E(b,L)\) and \(0<qd/n-1<\xi\). In fact a legal strict failure from §1.1 can first be substituted into each position of the interval \(C_{qk+1}^{1,\ldots,k}\). Its density excess \(qd/n-1\) is divided by \(qk+1\), and it remains legal by projection. Choose a positive excess strictly inside the required window. The left side of (4) is zero and the right side strictly positive. Use the lemma with a tolerance preserving that strict violation and the window. At three, clearing denominators gives (1). For \(q=3\) every arc of each resulting test graph lies in directed triangles even though the original hypothetical failure had none. \(\square\)

**BARRIER · Scope.** This theorem concerns all graphs passing a positive incidence test. The approximation changes the graph and does not preserve legality. It gives a contradiction if the proposed numerical inequality is proved on the new class. It gives no proof of that inequality by itself.


## 2. PROVED · The sharp question has four equivalent forms

The focus now is \(q=3\). No minimum-order hypothesis is needed. The sharp question on the probability kernels of §1.1 is

\[
          \boxed{\qquad 2 T_3(C,x)\ \ge\ (3a-1)_+^2.\qquad}       \tag{7}
\]

**OPEN.** I do not establish (7) universally. By row reduction it is equivalent to the stochastic assertion in the introduction. It would imply (4) at three. Here is the exact finite content of its coefficient.

### 2.1. PROVED · From soft rates to ordinary outregular graphs

**Exact rounding for the cubic.** It suffices in (7) to consider rational positive \(x\), rational rates and the actual minimum score \(a\). A strict violation persists under small rational approximations inside the probability simplex and pair triangles. Trim rows to equality. Write \(x_i=n_i/N\) with all \(n_i\) multiples of a common denominator \(D\) of the rates, enlarging \(N\) if needed.

Build independent cells of those sizes, with equally many copies of each residue modulo \(D\). For each unordered pair of cells \(i<j\), take a uniform random shift modulo \(D\), independently across pairs. Use the difference of the two residues plus the shift. A first set of \(D C_{ij}\) residues gives a forward arc and a disjoint set of \(D C_{ji}\) residues gives a reverse arc. Every row has exactly \(Na\) exits. A directed triangle must use three distinct cells, hence three independent shifts. Consequently
\[
                   \mathbb E\,T_3(A)/N^3=T_3(C,x).                \tag{8}
\]
Some realization does at least as well for minimization. This uses the cubic specifically. Longer walks can revisit a cell pair.

**Reduction of the sharp test class.** Thus (7) is equivalent to (2) on all outregular oriented graphs with \(3d>n\). Substituting such a graph at all positions of a legal interval of size \(M=3k+1\) divides the normalized trace by \(M^2\) and the excess by \(M\). Only triangles wholly within a cell survive. Every strict violation remains strict. Now apply the finite approximation lemma. This proves equivalence even with any fixed \(E(b,L)\) and arbitrarily prescribed open window as in (1).

### 2.2. PROVED · A finite correction that removes the diagonal error

Write \(h=1+3d-n\). A stronger-looking version of (2) is
\[
                 \boxed{2T\ \ge\ n h(h+1)\qquad(h\ge0).}          \tag{9}
\]
It implies (2) for positive excess. Conversely, substitute a regular tournament of odd order \(m\) into each vertex. One exists using steps \(1,\ldots,(m-1)/2\) on the circle. Its rooted trace is \(m(m^2-1)/8\), since subtracting \(m\binom{(m-1)/2}{2}\) transitive triples from \(\binom m3\) counts cyclic triples. The new trace and excess are
\[
 T'=m^3T+nm(m^2-1)/8,\qquad 3d'-n'=m(h+1/2)-3/2.
\]
Applying (2) when the excess is positive yields
\[
 2T-nh(h+1)\ \ge\ n\left[-3(h+1/2)/m+5/(2m^2)\right].
\]
A negative integer on the left is impossible by taking one odd \(m>3n(h+1/2)+3\). The case \(h=0\) was automatic. This proves exact equivalence. In particular at \(n=3d\) the stronger question asks for at least \(n/3\) directed triangles without marking a root.

**PROVED · Extremizers and optimal scale.** For the interval with steps \(1,\ldots,d\), \(2d<n\le3d\), a rooted cycle requires the three steps to total \(n\). The deficits from the maximum step are nonnegative and sum to \(3d-n<d\). Hence \(T=n h(h+1)/2\). The ratio \(2T/[n(3d-n)^2]=h(h+1)/(h-1)^2\) can be made arbitrarily close to one. At \(n=3d+1\), (9) is equality with zero trace. Substitution in §3 extends the boundary check to unequal iterated intervals.

### 2.3. PROVED · The independent-triple identity

Set \(G=I+F=J-A-A^T\) and define
\[
 Y=\sum_{\{i,j\}\ \mathrm{gap}}|O_i\cap O_j|,\qquad
 Z=\#\{\{i,j,k\}\ \text{pairwise nonadjacent}\}.
\]
Direct expansion with \(A\mathbf1=d\mathbf1\) gives
\[
 \boxed{3\operatorname{tr}(GAA^T)-\operatorname{tr}(G^3)
       =2T-n(n-3d)^2.}                                           \tag{10}
\]
For details let \(v=\|A^T\mathbf1\|^2,\ t=\operatorname{tr}(A^2 A^T)\). The two traces without coefficients on the left are
\[
 v-2t,\qquad n^3-6n^2d+3(3nd^2+v)-2T-6t,
\]
respectively. Both the indegree square and the transitive-triangle count cancel. Alternatively the same two traces are \(nd+2Y\) and \(n+3n(n-1-2d)+6Z\). Thus
\[
                  \boxed{2T=nh(h+1)+6(Y-Z).}                     \tag{11}
\]
In particular (9) is precisely \(Y\ge Z\) under its degree hypothesis. No indegree regularity is hidden here. In a legal counterexample with \(h>0\), (3) forces the strict imbalance \(Z-Y=nh(h+1)/6\). This gives a discrete location for the missing cubic mass. The linear and quadratic terms alone do not give (11).

### 2.4. KILLED · Assigning each independent triple to one of its three pairs

A proposed proof sends the unit at \(\{i,j,k\}\) fractionally to its pairs, using capacity \(|O_i\cap O_j|\) at pair \(ij\). This fails even when (9) holds with room to spare.

For any \(r\ge3\), take \(m=3r+1,\ d=m+3,\ n=3d,\ c=m+2-r\). Partition the vertices into \(i,j,H,R\), where \(|H|=m\). Put an interval of degree \(r\) on \(H\), and an interval of degree \(d\) on \(R\), possible since \(|R|=2d+1\). Give \(i,j\) two \(d\)-subsets of \(R\) as exits, intersecting in \(c\) vertices. Each member of \(H\) sends also to all of \(R\) outside their union. That set has size \(d-r\). Add no other arcs.

The \(m\) triples \(\{i,j,k\}\), \(k\in H\), are independent. Both pairs involving \(k\) have zero capacity. Pair \(ij\) has capacity \(c<m\). The shortage \(r-2\) is unbounded. At \(r=3\) the lab obtains
\[
                   (n,Y,Z,T)=(39,1191,385,2457).
\]
**BARRIER.** This kills the pair assignment on the full sharp test domain. The example contains triangles. It says nothing against the inequality on legal graphs. Charging a marked pair outside the triple is a genuinely different operation.

### 2.5. BARRIER · Why a bounded linear triangle correction cannot suffice

For \(0<\alpha<2\), no fixed \(C_0,C_1\ge0\) give
\[
             ((3d-n)/n)^\alpha \le C_0 T/n^3+C_1/n              \tag{12}
\]
on all oriented outregular graphs with positive excess. Take \(d=t^2,\ n=3t^2+1-t\) in the interval calculation. The left side has order \(t^{-\alpha}\), the right side at most order \(t^{-2}\). The same contradiction survives a fixed tuple condition by the approximation lemma, first taking an interval with strict margin against \(C_0T/n^3\) and then choosing the blowup large enough.

**PROVED · Certificate consequence.** Suppose a proposed identity upper-bounds the normalized excess by a sum of forbidden rooted triangle monomials, each multiplied by a function uniformly bounded in absolute value under uniform sampling, plus \(O(1/n)\) and terms nonpositive on **all** oriented outregular graphs. A fixed finite sum of such expressions implies (12) at \(\alpha=1\), by taking absolute values on the triangle contributions. This includes fixed normalized flag polynomials used as those multipliers, even with extra marked vertices. It excludes neither singular multipliers nor signs justified only on legal supports. In particular it is not a no-go theorem for every matrix sum of squares. The square in (2) passes this specific obstruction.


## 3. PROVED · The weighted cubic and its substitution law

Return to an arbitrary oriented binary matrix, without regularity. Put \(s=Kx,\ x>0\). At three take a parameter \(H\) such that \(0\le H\le s_i+x_i/2\) for every \(i\). The weighted sharp assertion is
\[
 \boxed{\quad
 \mathcal B_3(A,x,H)=2T_3(A,x)+\sum_i x_i (H-s_i)_+^2-WH^2
              \ \ge\ 0.\quad}                                   \tag{13}
\]
**OPEN** universally. The cap means that the target degree \((W+H)/3\) can be reached using at most half the mass of each vertex internally. This condition is part of the assertion.

**PROVED · Equivalence to (7).** Putting \(x=\mathbf1\), \(H=h+1/2\) on an outregular graph with \(h\ge0\) recovers (9) exactly. For the other direction, a strict failure can be taken rational. The cap inequalities and nonnegativity define a rational polyhedral cone, and the expression is continuous. A failure has \(H>0\).

Write \(r_i=H-s_i\). Choose a large common multiple \(M\) making \(m_i=Mx_i\), \(M(x_i+r_i)/3\) and \(M(W+H)/3\) integral. Substitute at vertex \(i\) the cyclic interval of order \(m_i\) with degree
\[
                    d_i=\max(0,M(x_i+r_i)/3-1).
\]
The cap ensures \(2d_i<m_i\). Every new outdegree is at least \(M(W+H)/3-1\). No directed triangle uses just two cells. The external rooted trace is \(M^3T_3(A,x)\). For \(r_i\le0\) the internal trace vanishes. For \(r_i>0\) the interval formula gives twice the internal trace at most \(m_i M^2 r_i^2\), since \(3d_i-m_i=Mr_i-3\) for sufficiently large \(M\). By (7), applied with uniform probability and the stated degree floor,
\[
           2T_3(A,x)+\sum_i x_i(r_i)_+^2\ \ge\ W(H-3/M)^2.
\]
Taking a single multiple large enough to make \(6WH/M\) less than the strict shortfall is impossible. This proves the equivalence with finite graphs only.

**PROVED · One endpoint suffices.** For fixed \(A,x\), (13) is concave in \(H\), since away from the knots its second derivative is \(-2\sum_{s_i\ge H}x_i\) and its first derivative is continuous. At zero it is nonnegative. Only \(H=\min_i(s_i+x_i/2)>0\) needs testing.

### 3.1. PROVED · Exact composition at every cutoff

Set \(r=q-1\). For this paragraph require no cycles of length **less** than \(q\), allowing cycles of length \(q\). Define
\[
 \mathcal B_q=r!\,T_q(A,x)+\sum_i x_i(H-s_i)_+^r-WH^r,
 \qquad s=(I+qA-J)x,\qquad 0\le H\le s_i+x_i/r.                  \tag{14}
\]
The internal cap follows from filling at degree at most \(x_i/(q-1)\). At three this is (13). The choice of coefficient has a direct check. In an interval with \((q-1)d<n\le qd\), each rooted \(q\)-return has step deficits totaling \(qd-n<d\), so there are \(\binom{qd-n+q-1}{q-1}\) per root. This is the rising-factorial counterpart of the power in (14).

Substitute graphs \(D_i\) into an oriented quotient \(D\) by complete prescribed joins. All factors have no cycle shorter than \(q\). Write \(w^{(i)}\) for the inner weights, \(x_i=\sum w^{(i)}\), and \(u^{(i)}=K_{D_i}w^{(i)}\). Each score of the product is \(s_i+u^{(i)}_j\). Every returning \(q\)-walk lies within a cell or changes cells at all steps. Thus
\[
 T_q(D[D_i],w)=T_q(D,x)+\sum_i T_q(D_i,w^{(i)}).                 \tag{15}
\]
**PROVED · Cap descent at three.** Let \(H_i=H-s_i\). The product cap bounds \(H_i\) by every \(u_j^{(i)}+w_j^{(i)}/r\). At three we have
\[
 \sum_j w_j^{(i)}(u_j^{(i)}+w_j^{(i)}/2)=
      \tfrac32\sum_j(w_j^{(i)})^2+3(w^{(i)})^TA_{D_i}w^{(i)}-x_i^2
        \le x_i^2/2.                                             \tag{16}
\]
This uses only orientation. Hence \(H_i\le x_i/2\), as required in the quotient. If \(H_i\ge0\), the product cap also gives the inner cap. Define the exact remainder
\[
 R_i=r!T_q(D_i,w^{(i)})+
       \sum_j w_j^{(i)}(H_i-u_j^{(i)})_+^r-x_i(H_i)_+^r .
\]
For \(H_i<0\) it is nonnegative without assumptions. For \(H_i\ge0\) it is exactly the inner test. Consequently
\[
             \mathcal B_q(D[D_i],w,H)=
                  \mathcal B_q(D,x,H)+\sum_i R_i.                \tag{17}
\]
At three, validity for all weights and admissible thresholds is closed under arbitrary substitutions. If a least-order failing graph had a proper nonsingleton module, both the module and its contraction would be smaller, and their substitution would pass. Thus the least failure is prime. The proof applies even when failures with triangles are considered.

**PROVED · Higher-cutoff quantifier.** Identity (17) always holds as an algebraic identity. The same closure proof at higher cutoffs needs only
\(\min_j(u_j^{(i)}+w_j^{(i)}/r)\le x_i/r\) in each cell. This is exactly the weighted CH inequality at cutoff \(r\), multiplied by \(q/r\), because
\[
 u_j^{(i)}+w_j^{(i)}/r-x_i/r
             =(q/r)\big(w_j^{(i)}+r(A_{D_i}w^{(i)})_j-x_i\big).
\]
It follows from ordinary CH at \(r\) by the following finite lift. Approximate strict weights rationally and scale by a large multiple \(M\) of denominators. At \(j\) use an interval of order \(Mw_j\) and degree \(\lfloor(Mw_j-1)/r\rfloor\). Its \(r\)-fold degree falls short of its order by at most \(r\). The strict quotient margins after multiplication by \(M\) absorb this loss. Projection preserves legality at \(r\). At \(r=2\) the needed inequality was proved directly above. At arbitrary \(q\), conditional descent requires no assumption that the inner or outer vertex sets have special local structure.

**BARRIER.** The weighted average (16) is specific to three. Nothing here derives CH at the next cutoff from CH at the preceding one alone.


## 4. PROVED · Transfer from a single threshold to the whole cubic

Use the prior normalization \(w=qx\) where \(x\) is the argument of the original threshold test. From this point write \(w\) for the actual cell masses, \(W=\sum w_i,\ s=Kw\). Put
\[
 \begin{aligned}
 V_*(w,b)&=\|(b\mathbf1-Aw)_+\|^2+F[w]/[q(q-2)]-b^2,\\
 \Phi_1(w,b)&=V_*(w,b)-\|(b\mathbf1-Aw-w)_+\|^2,
 \qquad F[w]=w^TFw .
 \end{aligned}                                                   \tag{18}
\]
Thus \(V_*(w,b)=V(w/q,b)\) in the question at three. We only use \(b=W/q\) in the next proof.

### 4.1. PROVED · An all-cutoff comparison with a strict equality test

Write \(r=q-1,\ f(x,s)=(x-s)_+^2-x^2-2xs/(r-1)\). Direct expansion gives
\[
              q^2 V_*(w,W/q)=\sum_i f(w_i,s_i).                  \tag{19}
\]
Indeed \(qAw=s-w+W\mathbf1\), and \(qF[w]=(q-2)(W^2-\|w\|^2)-2w^Ts\).

For \(x>0,\ H>0,\ H\le s+x/r\),
\[
 x\big((H-s)_+^r-H^r\big)
       \ \ge\ \frac{r-1}{2}H^{r-1} f(x,s),                     \tag{20}
\]
with equality exactly at \(s=0\).

**Proof.** If \(s>x\), then \(s+(r-1)x/2\ge H\), so the right side is at most \(-xH^r\). Equality of both estimates would require \(H=s+(r-1)x/2>s\) and \(H\le s\), impossible.

For \(s\le x\) put \(v=s/H\). After division by \(xH^r\) the claim is
\[
              (1-v)_+^r-1+rv\ge (r-1)H v^2/(2x).
\]
For \(v\le1\) multiply the tangent inequality
\((1-v)^{r-1}\ge1-(r-1)v\) by \(1-v\). This gives at least \((r-1)v^2\) on the left, and \(H\le(1+1/r)x<2x\). For \(v>1\) the right side is at most \((r-1)v/2<rv-1\). This proves the strictness claim. \(\square\)

Consequently, throughout the admissible domain,
\[
 \boxed{\quad
 \mathcal B_q(A,w,H)\ \ge\ r!T_q(A,w)
        +\frac{(r-1)q^2}{2}H^{r-1} V_*(w,W/q).\quad}             \tag{21}
\]
At \(H=0\) this follows directly. Thus a failing weighted cubic needs strict failure of the single central threshold, by at least the trace charge in (21). On legal graphs, a nonnegative central threshold implies the full range of tests (14). For \(H>0\) on such a graph, equality under this sufficient condition requires \(Kw=0\) and conversely.

**PROVED · Exact effect on the proposed minimal enemy.** For \(Bp=\mathbf1,\ P=\sum p_i=1-e,\ e>0\), put \(H=e\). Every \(s_i=e\), so
\[
                   \mathcal B_q(A,p,e)=r!T_q(A,p)-P e^r.         \tag{22}
\]
On a legal graph this is strictly negative. The same implication holds without equalizers by taking \(H=\min_i(Kw)_i>0\) on a positive strict law. Strict laws with zero coordinates can first be perturbed to positive ones. In particular the new test does not require stationarity of a clipped minimizer or hypotheses on proper induced subgraphs.

**PROVED · Legal versus illegal.** The trace-free part of (22) fails on *every* positive strict equalizer, including the directed triangle with \(p_i=1/4,\ e=1/4\). The full test pays \(2T_3=6/64\) there against \(Pe^2=3/64\). At its upper cap \(H=3/8\) it is sharp. In the regular interval examples of §2, deleting the return term from the sharp equality with \(h>0\) likewise gives strict failure. The separation is the vanishing of the last term of (3). A universal supersaturation inequality is meant to **charge** illegal triangles, so its paid version should hold on them.

### 4.2. PROVED · All tight cyclic intervals, all weights, and arbitrary nesting at three

For \(A=C_{qd+1}^{1,\ldots,d}\) take \(S\) to shift by \(d\), and \(v=(W/q)\mathbf1-Aw\). The \(q\) consecutive windows starting at a given position partition every label except that position. The middle \(q-2\) windows are exactly its gaps. Hence
\[
         w=Mv,\quad Fw=(q-2)(W/q)\mathbf1-Nv,\qquad
 M=\sum_{j=0}^{q-1}S^j,\quad N=\sum_{j=1}^{q-2}S^j.
\]
At the central threshold \(q(q-2)V_*=q(q-2)\|v_+\|^2-\langle w,Nv\rangle\). Since \(w\ge0\),
\[
 \langle w,Nv\rangle
 \le\langle w,Nv_+\rangle
 \le\langle Mv_+,Nv_+\rangle
 \le q(q-2)\|v_+\|^2 .
\]
The last step is Cauchy–Schwarz and the norm bound for a sum of permutations. This proof uses the translated partitions only. Equations (21) and (17) prove (13) for **every weighting of every finite iterated interval substitution at three**, including heterogeneous trees and arbitrary depths. At the tight laws, multiply the outer mass at each site by the inner probability law. The score addition in §3 gives zero at every coordinate, so the trace-free equality holds for every admissible \(H\). For general \(q\) the same iteration applies to tight interval trees because they are legal at \(q\) and satisfy weighted CH there by (21)–(22), inductively. This implies the weaker minimum condition at \(q-1\) needed for the next substitution.

**PROVED · Boundary consequence for ordinary graphs.** In a product with a legal quotient satisfying the central test at its vector of cell orders, suppose every cell is outregular and satisfies (9) when its own \(h_i\ge0\). If the product is outregular and \(h\ge0\), it satisfies (9). Indeed \(h_i=h-s_i\). At \(H=h+1/2\) the cap holds since \(h_i\le (w_i-1)/2\). For \(h_i\ge0\), \(h_i(h_i+1)=(H-s_i)^2-1/4\). For \(h_i<0\), zero is strictly greater than \((H-s_i)_+^2-1/4\). Sum, using (15) and (21). Equality requires \(s=0\), and then all cells must attain their own equalities. This is a finite rigidity statement for the sharp count, including products that themselves have many directed triangles.

### 4.3. OPEN · Removing the cap with a linear penalty at three

The search also tests a stronger proposal defined even when the positive cap domain is empty.
\[
 \mathcal E=2T_3+\sum_i w_i\left((H-s_i)_+^2-H^2
                 +2H(H-s_i-w_i/2)_+\right)\ \ge0
                       \qquad(H\ge0).                            \tag{23}
\]
**PROVED · Comparison.** One always has
\[
                   \mathcal E\ge 2T_3+(9H/2)\Phi_1(w,W/3).
\]
For one coordinate put \(x=w_i,\ s=s_i\). The additional upper clip in (19) subtracts \((-s)_+^2\) from \(f\). For \(s<0\) the difference before the new penalty is \(xs^2\). For \(s\ge x\), discarding the nonnegative first square leaves the difference \(xH(s+x/2-H)\), covered by the penalty. For \(0\le s\le x\) and \(s\ge H\), the difference is \(-xH^2+2Hxs-Hs^2/2\ge0\). In the remaining case it is \((x-H/2)s^2\). This is nonnegative for \(H\le2x\). Otherwise \(H-s-x/2>H/4\), and the penalty exceeds \(xH^2/2\), larger than the possible loss \(Hx^2/2\). Thus a legal failure of (23) would refute the two-cap inequality. I have no proof of (23) and do not assume that the penalty respects substitution.


## 5. PROVED · Exact checks and adversarial search

**PROVED · Replay protocol.** The standalone [Python lab](dag_turn52_global_datg_lab.py) uses integer arrays for bounded adjacency counts, Python integers for weighted polynomials, rational comparisons and symbolic polynomial checks. No floating optimizer or external solver is used. The full command is

```bash
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn52_global_datg_lab.py
```

**PROVED · Algebra checks.** The lab checks the two expansions in (10)–(11), the half-unit correction, the centered fourth moment, the transfer factors, the uncapped pieces and the translated windows. It enumerates a repeated-label sample for (5) and all shifts of a fractional paired example for (8). It expands the actual heterogeneous products for (15)–(17), checks the equalizer identity (22), reconstructs 32 nonuniform interval fillings and tests both directions of the trace accounting. The symbolic identities and arbitrary-order arguments above supply the general proofs. Sampled integer substitutions alone do not.

**PROVED · Exact global minimization in the threshold at each sampled weight.** For fixed \(w\) put \(o=Aw\). Multiply (18) by three. Between consecutive knots from \(0,W,o_i,o_i+w_i\), each test has form \(mb^2-2lb+k\). A hinge at \(t\) changes \((m,l,k)\) by \(\pm3(1,t,t^2)\). The sweep checks every endpoint and every interior convex stationary point \(b=l/m\). For \(V_*\) the derivative at \(W\) is nonnegative since \(\sum_i o_i\le(n-1)W\), and the curvature thereafter is nonnegative. For \(\Phi_1\) the stated domain ends at \(W\). The lab independently evaluates the original expressions at the rational minimizers.

For (23) it sweeps \(z=2H\) through the nonnegative knots from \(2s_i,2s_i+w_i\) and checks the final unbounded interval as well. It evaluates the original cubic at the minimizer and verifies the comparison to the central \(\Phi_1\). Values are normalized by \(W^2\) for (18) and \(W^3\) for (23). These are global minima over the scalar threshold **at the given weights**. No minimize-over-weights claim is implicit.

### 5.1. PROVED · Which graphs were actually tested

The two 14-label row masks and the Z31 seed are from [Turn 27](dag_turn27_trackA.md), inlined. The latter uses steps \(1,2,3,4,8,9,16,17\) modulo 31. Additional circulants start with powers of two modulo \(2^k-1\) and greedily add legal steps. The partial joins start from interval products and delete a different matching on consecutive cell pairs. Further proposals force an arc, remove a randomly chosen leg of every reverse two-path and saturate in shuffled order.

The hard filter checks looplessness, orientation, (3), strength, saturation, primeness and an underlying four-clique. Every arc \(i\to j\) must also pass **all three** incidence conditions
\[
             (AA^T)_{ij}>0,\qquad (A^2)_{ij}>0,\qquad
             (A^TA)_{ij}>0 .
\]
They test sinklessness of the out-neighborhoods, the in-neighborhoods in the original direction, and the out-neighborhoods of the reverse graph respectively. Every tested hard neighborhood contains a directed cycle, so its center has a wheel. Saturation checks both directions of every gap for a reverse two-path. Primeness closes each pair under distinguishing outsiders. The smallest module containing a pair is its closure because every forced addition must be in any such module and the terminal set is itself a module.

| Fixture | Saturated | Out | In | Reverse out | Strong prime |
|---|---|---|---|---|---|
| Mirror14, Relax14 | yes | no | no | no | yes |
| Z31, three additional binary-step circulants | yes | yes | yes | yes | yes |
| \(C_4^{\circ2}, C_4^{\circ3}\) | yes | yes | no | yes | no |
| Two matching-deleted products | no | yes | no | yes | yes |

**PROVED · Normalization check.** The exact signed equalizer sums are \(4630537/4477292\) on Mirror14, \(-484757/363443\) on Relax14 and \(31/25\) on Z31. Relax14 fails positivity. It is a bridge fixture only. In a nested four-cycle the innermost predecessor of a vertex has no further exit inside that vertex's in-neighborhood in the original direction. The tight examples remain required equality checks under the reversed convention as well.

### 5.2. PROVED · Finite search outcomes

Seeds 520019 and 520030 drive the legal searches. The first uses uniform, random positive and nearly clique-supported starts. Separate mutation runs minimize each of the three scalar minima, with occasional uphill moves. The second evolves graph and weight jointly, testing every retained graph against the full hard filter. Trial counts include repeat weights and do not count isomorphism classes.

| Search | Trials | Outcome |
|---|---:|---|
| 57 distinct labeled legal inputs | 14,364 | No negative minimum in (18) or (23) |
| Hard subset, 40 of those inputs | 10,080 | No negative minimum |
| Joint evolution, 145 proposals passing the filter | 2,030 | No negative minimum |
| 14 triangle-containing positive-equalizer controls | 5,040 | 4,215 negative \(\Phi_1\), 4,085 negative \(V_*\), no negative (23) |
| Outregular arc exchanges and cycle reversals | 15,336 | No \(Y<Z\), with 15,286 trials of nonconstant indegree |

The lowest normalized hard-subset values of \((\Phi_1,V_*,\mathcal E)\), separately, were
\[
 \left(\frac{101396}{15093147},\
       \frac{710642}{105652029},\
       \frac{198197031}{6476460544}\right).
\]
The two minima in (18) differed on 13,787 of the 14,364 trials. The illegal controls include the directed triangle and its substitutions, denser intervals and regular tournaments. Their uniform laws all have \(P<1\) and fail both old bridges. The lab also checks the exact trace change of each proposed outregular mutation, including rejected moves.

**BARRIER · Coverage.** Only 27 of the 14,364 legal trials admitted \(H>0\) under the cap in (13), **none** of the 10,080 hard-subset trials. Their test of (23) is meaningful without this cap. They give no affirmative evidence about (13) at a hypothetical strict enemy. At any such enemy (22) guarantees that the positive cap domain exists. A sparse mutation sample cannot establish that this domain is empty on all legal primes.

**PROVED · Positive-return tests.** On \(\mathbb Z/103\) use the nonzero square steps, then delete the first four or seven in increasing order. The minimum witness counts over all three-site direction prescriptions are respectively \(10,3,2\). Translation fixes the first site at zero for exact enumeration. The triples \((Y,Z,T)\) are
\[
        (0,0,136578),\quad (9064,206,106914),\quad
        (14214,1133,87138).
\]
The lab separately exercises a reserved overlay on 240 vertices and checks the walk edit bound. It does not infer a large-tuple guarantee for that particular sample.

## 6. OPEN · The single remaining universal inequality

For exact closure it is sufficient and necessary to prove (1), even if one fixes \(b=3\), any large witness demand \(L\) and a small positive window. One can instead try the sharp form, which asks whether
\[
       \sum_{\{i,j\}\ \mathrm{gap}}|O_i\cap O_j|
              \ \ge\ \tfrac16\operatorname{tr}F^3
\]
on all outregular orientations with \(n\le3d+1\). Section 2 establishes equivalence to the sharp weighted cubic, and §3 makes a least failure of that weighted assertion prime. The assignment obstruction rules out insisting that each triple consume only its own pairs. The interval obstruction rules out paying the linear excess by bounded multiples of forbidden cubic monomials. Neither obstruction decides the sign of the global difference. Unrestricted CH, the sharp inequality and universal validity of the two prior bridges remain open.

