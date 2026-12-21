# Turn 49 · Track A · Weighted limits, projections, conditioning and covering

**OPEN · Main target.** Unrestricted Caccetta–Häggkvist at \(q=3\) and for general \(q\ge3\) remains open. All first-failure results below are implications under their stated hypotheses. The [executive report](turn49_trackA_report.md) summarizes the results. The [offline lab](dag_turn49_trackA_lab.py) contains the finite certificates. The analytic arguments, including all limits and infinite-family claims, are in this text.

**PROVED · Conventions and reduction.** Legal graphs are finite, loopless and oriented with no directed cycle of length at most \(q\). Rows are tails. Write \(O_i,I_i,F_i\) for successors, predecessors and distinct nonneighbors. A prime graph has no proper nonsingleton module, meaning a set with identical incidence in each direction to every outside label. Use \(\mathbf1\) for the constant column, \(J=\mathbf1\mathbf1^T,\ M[x]=x^TMx,\ x(S)=\sum_{i\in S}x_i\), and
\[
 k=q-1,\quad h=q-2,\quad F=J-I-A-A^T,\quad B=I+qA,\quad K=B-J,\quad
 L=I+(q/h)F,\qquad hL=qJ-B-B^T.
\]
Additional symbols are local to sections. For \(x,b\ge0\) the clipped excess is
\[
 \mathcal V(x,b)=\|(b\mathbf1-qAx)_+\|_2^2+(q/h)F[x]-b^2 .
\]
Validity implies \(L[z]\ge1\) on \(z\ge0,\ Bz\ge\mathbf1\), since the clipped residual at one is bounded by \(z\). A cover there with mass \(Z<1\) has \(hL[z]\le qZ^2-2Z<h\), impossible. Thus \(Kx>0,\ x\ge0\) is excluded by scaling, and so is minimum outdegree at least \(n/q\). We refer to Track A notes by A and UHP notes by T, in particular [A47](dag_turn47_trackA.md) and [T48](dag_turn48_uhp_datg.md).

## 1. PROVED / OPEN · The volume of double pairs and sampling with small degrees

**PROVED · Main quantitative theorem.** In binary Branch 1, with the sequence hypotheses of A47 §1, we obtain
\[
 \boxed{\displaystyle
 \limsup ne\le\frac{406413735797}{6720000000000}<\frac{121}{2000}<\frac1{16}
 \quad(q=3),\qquad ne\longrightarrow0\quad(q\ge4).}                 \tag{49.1}
\]
The assertion at higher cutoffs is T46 §1. At three this improves A47's \(1/7\) and T48's \(5/36\). The new bound uses a joint distribution on four independent positions in the limit, at arbitrary order. Its proof makes no tail assumption. A second theorem below excludes a positive limit even with vanishing essential infimum under a lower-tail condition. **OPEN** whether \(ne\to0\) without further hypotheses at three.

### 1.1 PROVED · Inputs and the restricted Cauchy estimate

Write \(n_V,n_{\rm CH}\) for the first orders with negative clipped excess and a strict weighted \(K\)-witness, respectively. At a common first order \(n=n_V=n_{\rm CH}\), put \(H=K^{-1}\ge0,\ e=(1+\mathbf1^TH\mathbf1)^{-1},\ p=eH\mathbf1,\ \lambda=eH^T\mathbf1\). As in [T44 §3](dag_turn44_uhp_datg.md), the finite inputs are
\[
 Bp=B^T\lambda=\mathbf1,\qquad \sum p_i=\sum\lambda_i=P=1-e,\qquad
 p_i,\lambda_i\ge e/k .
\]
For asymptotics take any increasing orders of legal binary graphs with these identities, \(e>0\), clipped validity on all one-vertex erasures in both directions, and uniform validity at \(x_i=1/s,b=1\) on all legal orders \(s\) up to a bound tending to infinity. These hypotheses specify a uniform implication without postulating different least orders of the same conjecture. Where smaller-order tests at other thresholds are used we specify this separately.

At three take a subsequence \(ne\to E>0\), possible for a positive upper limit by the floors. For the forward law lift each label to an interval of mass \(p_i/P\) with the internal clockwise rule of length one third and put \(f_n=P/(np_i)\) there. A47 §§1.2–1.3 give, after rearrangement and extraction, a probability space \((\Omega,\nu)\) with kernel \(W\) and bounded density \(f\ge0,\ \int f=1\). Write
\[
 W\mathbf1=\tfrac13\mathbf1,\quad U=W+W^T\in\{0,1\},\quad G=1-U,\quad
 D=\mathbf1_{\{WW^T>0\}},\quad J_0=W(1-W),\quad d=D\mathbf1,\quad v=9J_0\mathbf1 .
\]
Products in the kernel definitions are pointwise. The available directions \(W>0\) have zero directed triangle integral. All identities and rooted statements are modulo null sets. Both \(D,J_0\) are symmetric. Here \(f_n\to f\) strongly in \(L^2\), while only cut convergence is needed for the kernels. The reversed law gives a separate such limit.

T48 (48.6) gives the clipped refinement of A47 (47.4), with \(u=f(x), w=f(y), p_0=W(y,x)\),
\[
 4E u^2\ \le\ \int C(p_0,u,w)\,d\nu(y),\qquad
 C(p_0,u,w)=9p_0(1-p_0)w-(1-p_0)w(3p_0-u/w)_+^2.               \tag{49.2}
\]
Use zero at \(w=0\). This uses the negative squares on the missing arcs in the weighted column erasure. The conditional row means are kept until passing to the limit on a fixed column cell, as in T48. For clarity about the constant, on a double put \(p_0=1/2+x_0,\ t=1/2+3x_0/8\). Apply \(z_+^2\ge2tz-t^2\) and use \(1-t\) on reversal. In the upper bound for \(C(p_0,u,w)+C(1-p_0,w,u)\) the coefficient of \(u\) is
\[
 17/8-3x_0^2(301+90x_0)/128 ,
\]
and that of \(w\) uses \(-x_0\). Both are at most \(R=17/8\). Off doubles both brackets vanish. Integration therefore gives \(4E\int f^2\le R\int f d\). Dropping clipping gives instead \(4E\int f^2\le\int f v\).

For any such bound \(4E\int f^2\le\int f V\) with \(V\ge0\), set \(B_+=\{f>0\}, M=\nu B_+,\ a_B=\int_{B_+}V,\ z_B=\int_{B_+}V^2\). Subtract \(1/M\) on that support and set \(w_0^2=M\int f^2-1\). Cauchy gives
\[
 4E(1+w_0^2)\le a_B+w_0\sqrt{M z_B-a_B^2},\qquad
 8E\le a_B+\sqrt{M z_B}.                                       \tag{49.3}
\]
The last step is the largest eigenvalue of the two-by-two symmetric form with diagonal \(a_B,0\) and off-diagonal \(\sqrt{M z_B-a_B^2}/2\). Since \(4Ef^2\le9J_0 f\), \(f=0\) on \(C_0=\{v=0\}\). Thus for \(a=\int v,z=\int v^2,c_0=\nu C_0\) the proposed \(8E\le a+\sqrt{(1-c_0)z}\) is correct. The stronger support version may use \(M<1-c_0\). For \(V=Rd\), put \(d_1=\int d,d_2=\int d^2\). The tangent inequality \(2\sqrt{M d_2}\le d_2/t+Mt\) at \(t=7/50\) yields
\[
 \boxed{\displaystyle E\le\frac{17}{64}
      \left(d_1+\frac{25}{7}d_2+\frac7{100}M\right).}             \tag{49.4}
\]

### 1.2 PROVED / BARRIER · Reorientation, thresholds and the dual

A legal reorientation \(W'\) keeps singles and gaps and splits unit mass measurably in the two directions on \(D\). For \(x\ge0\) bounded put \(m=\int x,\ b=3\operatorname*{ess\,inf} W'x\). Then
\[
 b\le m,\qquad 3G[x]\ge b^2 .                                   \tag{49.5}
\]
The second assertion here uses the full smaller-order clipped tests, available in the original first-failure formulation. The first uses only the uniform tests. In fact the first holds also with essential infimum over \(\{x>0\}\).

For \(m>0\) sample iid from \(x\,d\nu/m\). Direct each pair independently conditional on the points, using \(W'\). Rooted at one sampled point, the outgoing indicators are independent, with common mean \(W'x/m\) there. Bounded-variable concentration and a union bound control all rows at once to \(o(1)\) after division by sample size \(s\). All sampled graphs are legal almost surely. A strict lower bound above \(1/3\) would violate the uniform test at one, since the ordered gap fraction is then strictly below \(1/3\). For the second assertion take \(0\le b'<b\) and weights \(m/s\) at threshold \(b'\). With high probability the residuals vanish. The gap form converges in probability to \(G[x]\) by counting overlapping pairs in its variance. Pass to the limit and then \(b'\uparrow b\). The zero cases follow directly.

At a **row-balanced** \(W'\), meaning \(W'\mathbf1=1/3\), both laws touch at \(x=1\). With \(g=G\mathbf1\), either sign of the perturbation \(x=1+t\phi\) gives, for every bounded signed \(\phi\),
\[
 \operatorname*{ess\,inf} W'\phi
 \le \langle a,\phi\rangle
 \le \operatorname*{ess\,sup} W'\phi,\qquad a=g\ \text{or}\ a=\tfrac13\mathbf1 .
\]
Here \(3G[1+t\phi]=1+6t\langle g,\phi\rangle+3t^2G[\phi]\). This proves membership in the weak-* closed convex hull of \(W'^T\psi\), \(\psi\ge0,\ \int\psi=1\), by separation. Bounded tests suffice by truncation since those images and the two targets are bounded by one. This avoids differentiating a sum of \(s\) clipped squares, the obstruction in T48 §1.1.

**PROVED · Joint restriction.** The approximating probabilities can balance flows at the same time. For bounded antisymmetric \(T\) with \(|T|\le C W'(1-W')\) add \(tT\) to \(W'\) in the same calculation. The row derivative is \(W'\phi+T\mathbf1\), with uniformly \(O(t^2)\) remainder before taking an infimum. Thus for each target \(a\) the pair \((a,0)\) is in the closure of
\[
 \left(W'^T\psi,\ \big(\langle\psi,T\mathbf1\rangle\big)_T\right)
\]
in the product of the weak-* and coordinate topologies. Separation uses a single test function and a finite linear combination of the allowed \(T\)'s, still allowed. Any countably additive density representing this joint limit is constant across almost every double of \(W'\), by testing the sign of its difference times \(W'(1-W')\).

**BARRIER.** For a reorientation with nonconstant row sums, their mean stays \(1/3\) and the essential infimum drops strictly below \(1/3\). Neither equality at \(x=1\) survives. Hence this linearization does not prove the proposed dual for *every* reorientation. A weak-* limit of the images need not supply a density representing all row tests. Also the two limit spaces from \(p\) and \(\lambda\) cannot simply be identified. The bound below uses the covering law on restrictions, which holds for either orientation with only the uniform tests.

### 1.3 PROVED · A four-position certificate with two neighborhood restrictions

**PROVED · Local inequality.** For a typical root \(i\), let \(A_i\) be its single exits and \(T_i\) the positions having no available arc back to it, so \(T_i=A_i\cup G_i\) with \(G_i\) the gaps. Take one or two roots and set \(A_*=\bigcap A_i,\ T_*=\bigcap T_i\). If they have a common available exit set of positive measure then
\[
                      3\nu(T_*)-2\nu(A_*)\ge1.                    \tag{49.6}
\]
Indeed every typical common exit sends only into \(T_*\), by triangle exclusion. If \(\nu A_*=0\) use one such row. Otherwise apply the first law of (49.5) on the restriction to \(A_*\). Its internal row essential infimum is at most \(\nu A_*/3\), and all external exits cost at most \(\nu(T_*\setminus A_*)\). The one-root case always applies. For two roots it suffices to have sampled a third independent position as a common exit, since zero-measure intersections have zero chance of that event.

**PROVED · Exact inequality.** We claim
\[
                 d_1+\frac{25}{7}d_2\le\frac{16556690341}{105000000000}.
                                                                    \tag{49.7}
\]
Take four iid positions. Mark each pair as a gap, single, or double. On each double independently choose its actual direction with the probabilities of \(W\). In ordered view the colors are \(0\) for a gap, \(1,2\) for a forward or backward single, \(3,4\) for a forward or backward double. Write \(P(r),O(r),A(r),T(r)\) for membership in
\[
              \{1,3,4\},\quad\{1,3\},\quad\{1\},\quad\{0,1\}
\]
respectively. For each permutation \(i,j,k,l\) set
\[
 r=m_{ij},\quad b=m_{ik},\quad c=m_{jk},\quad a=m_{il},\quad z=m_{jl}.
\]
Three functions used at the ordered triple \((r,b,c)\) are
\[
 X_0=3O(a)-1,\quad X_1=3T(a)-2A(a)-1,\quad
 X_2=P(b)P(c)\big(3T(a)T(z)-2A(a)A(z)-1\big).
\]
Multiplied by any indicator of the triple, \(X_0\) has mean zero by the row equation, and \(X_1,X_2\) have nonnegative means by (49.6). Conditioning on the three points and their actual pair choices leaves \(l\) fresh.

Here is the rational verification rule, with the integer arrays in the lab named `S1_MULT` and `S1_GRAM`. Denote their multiplier entries by \(b_{j,r,b,c}\) and their three matrices by \(V_r\) for \(r=0,1,3\), taking every omitted entry or column as zero. Column indices use the stored lists. Sum over all 24 permutations the quantity
\[
 \frac{\mathbf1_{r\ge3}(7+25\mathbf1_{b\ge3})}{168}
 +\frac{1}{10^{10}}\left[
 (V_r^TV_r)_{5b+c,5a+z}-\sum_{j=0}^2 b_{j,r,b,c}X_j\right].        \tag{49.8}
\]
The first term has summed expectation \(d_1+25d_2/7\). For the Gram term, condition on \(i,j\) and their pair color. The two column indices are independent with the same law, so the expectation is a squared norm. All multipliers of kinds 1 and 2 are nonpositive. Thus the expectation of the score is at least the left side of (49.7).

The lab tests all \(5^6\) assignments to unordered pairs, discarding an assignment exactly when some ordered triple is an available directed triangle. There are 3,749 admissible labelings in 182 orbits. The maximum of (49.8) is exactly the right side of (49.7). All scores use integer dot products and rational denominators. The floating-point search for factors used successive linear cuts against negative eigenvectors of candidate moment matrices, then rounded factors. No solver status, approximate eigenvalue or inferred rank enters the certificate. This is a local moment identity for general kernels, with no bound on the order of the original graphs.

Substitution in (49.4), with \(M\le1\), proves (49.1). In fact one may **subtract** \(119(1-M)/6400\) from the displayed upper bound in (49.1), hence at least \(119c_0/6400\). Both orientations can be taken on a further common subsequence and the larger deduction used. This conclusion requires no matching of the two limit coordinates.

### 1.4 PROVED · Removing a sparse tail of nearly rigid rows

**PROVED · Theorem.** Let \(W\) be saturated with row integral \(1/3\) and zero directed triangle integral. Put \(r=J_0\mathbf1=v/9,\ F_r(t)=\nu\{r\le t\}\). If
\[
                              F_r(t)=o(t)\qquad(t\downarrow0),    \tag{49.9}
\]
some finite legal graph violates the uniform clipped test at one. In particular no positive lower bound on \(r\) is needed. We correct the ordinary sample **after** measuring its errors. Replacing all rows below a uniform concentration cutoff could cost too many positions.

**PROVED · Preparation.** Any positive set of mass \(a\) with zero \(J_0\)-cut has \(r\le a/4\) there. Thus \(a\le F_r(a/4)\) and such masses are bounded away from zero. Splitting along zero cuts terminates in finitely many components \(C_j\), \(1\le j\le m\), with no internal nontrivial zero cut. Each has a positive lower bound on the cut integral when both side masses exceed a fixed positive number. Indeed a weak \(L^2\) limit \(u\) of indicators along a putative vanishing sequence satisfies \(\int J_0(x,y)u(x)(1-u(y))=0\) on the component, by finite rectangle approximation. Symmetry and positive degree a.e. force \(u\) to be an indicator, a contradiction. Also finitely many independent sets cover all but arbitrarily small mass. The double neighborhoods are independent by triangle exclusion, and \(k\) iid such neighborhoods leave expected mass \(\int(1-d)^k\to0\).

Use the notation of A47 §1.5,
\[
 H_j(x,y)=1_{C_j}(x)W(x,y),\quad \phi_j(y)=\int H_j(x,y)\,d\nu(x),\quad
 \bar\phi_j=\nu(C_j)/3,\quad
 K_j=H_j-1_{C_j}(x)/3-\phi_j(y)+\bar\phi_j.
\]
Both marginals of \(K_j\) vanish. Put zero \(W\) between repeated copies of one point. In a list of \(s\) positions, \(n_j\) of them in \(C_j\), the total fractional exit discrepancy from the component is
\[
 \Delta_j=\sum_{i,l}H_j(x_i,x_l)-s n_j/3
     =s\sum_i(\phi_j(x_i)-\bar\phi_j)+\sum_{i,l}K_j(x_i,x_l).     \tag{49.10}
\]

Fix small \(\epsilon>0\). Use the finite reserve lemma proved in A47 immediately after (47.9). There is a finite list of typical anchors with \(r>0\), a \(\kappa>0\) and unbounded multiples \(s\) of three on which the following holds. Given \(s-M'\) typical points with centered profile sum of norm at most \(\kappa M'\), where \(M'\to\infty\), one may complete the list to \(s\) with repeated anchors to make that sum have norm at most \(2\epsilon\). This holds uniformly for all large \(M'\), including adaptive counts. The construction puts the mean in the relative interior of a finite hull of profiles, takes the lattice generated by a basis of anchor differences, and uses a finite \(\epsilon\)-net in the compact subgroup generated modulo this lattice by all typical differences. Choose \(s\) so that \(s\) times the mean minus \(s\) times a base anchor is within \(\epsilon\) of the lattice by recurrence. A real filling with all anchor proportions bounded below exists by the interior ball for small \(\kappa\). Rounding leaves bounded error. Exchange copies with the base anchor first by a net element and then by a lattice element, using boundedly many copies independently of \(M'\). The anchors come from a fixed countable typical list dense in the essential range, so all pair and triangle statements with one another and fresh draws hold simultaneously.

Put \(M_0=\lfloor\alpha\sqrt s\rfloor,\ N=s-M_0\), for small fixed \(\alpha>0\). Take the A47 stratified sample of \(N\) independent points, one from each equal stratum. Use a fixed finite partition by components, independent sets leaving exceptional mass at most \(\beta\), and \(L^2\) block predictors for \(H_j,\phi_j\) of errors at most \(\beta\). Include the cut approximation described below. Only boundedly many strata mix cells. With probability bounded away from zero the ordinary sample satisfies simultaneously
\[
 \left\|\sum_{i\le N}(\phi(X_i)-\bar\phi)\right\|\le C\beta\sqrt N+O(1),\qquad
 \left|\sum_{i,l\le N}K_j(X_i,X_l)\right|\le C\beta N+O(\sqrt N).
\]
For each anchor the absolute values of its row and column sums of \(K_j\) against the list are at most \(C'\sqrt N\). The leading constants depend only on the number of components and anchors. For the first and anchor estimates use independent variance bounds. For the second write \(\xi_i=\delta_{X_i}-\mathcal L(X_i)\). By centering the sum equals \(\sum_{i,l}\int H_j\,d\xi_i d\xi_l\). The diagonal vanishes on independent unmixed strata and costs at most \(4(\beta N+O(1))\) elsewhere. Off diagonal, only identical and reversed pairs contribute to the variance, at most \(2\beta^2N^2+O(N)\) in total by subtracting the block predictor and using the contraction of centering in squared mean. Chebyshev and a finite union bound give the assertions.

**PROVED · Adaptive deletions.** Mark \(i\) bad if \(r_i=r(X_i)<1/\sqrt s\), or if either of its ordinary \(W,J_0\) row sums differs from \(N/3,Nr_i\), respectively, by more than \(Nr_i/32\). Conditional on \(X_i\), omitting its own stratum changes means by \(O(1)\), and the fourth centered moments are \(O(N^2)\) by independence. Thus the conditional probability of a bad mark is at most
\[
               C_1\min\{1,(\sqrt s\,r_i)^{-4}\}.
\]
For \(p=2,4\) we have
\[
           \int\min\{1,(\sqrt s\,r)^{-p}\}=o(1/\sqrt s).          \tag{49.11}
\]
Indeed split at \(1/\sqrt s\) and then at its dyadic multiples. The term for band \(j\ge0\) after multiplication by \(\sqrt s\) is at most \(2^{1-j(p-1)}F_r(2^{j+1}/\sqrt s)/(2^{j+1}/\sqrt s)\). The ratio is bounded and tends to zero at fixed \(j\).

Consequently the bad count is \(o(\sqrt s)\) in probability, since the stratum laws average to \(\nu\). For each ordinary \(i\), conditional on \(X_i\), the second moments of the row and column sums of \(K_j\) are \(O(N)\), again by centering up to the single omitted stratum. Cauchy against the bad event, then (49.11) with \(p=2\), gives expected total absolute value of these sums over bad indices \(o(s)\). Thus with high probability deleting all bad positions changes the canonical sum by \(o(s)\), including the doubly subtracted bad square which costs \(O(\#\mathrm{bad}^2)\). It changes the centered profile sum by \(o(\sqrt s)\). This argument does not condition the surviving sample on an independence assertion.

Use \(M'=M_0+\#\mathrm{bad}\) anchors. Their cross terms against survivors are \(O(M'\sqrt s)+o(s)\) by the anchor estimates, and their internal cost is \(O((M')^2)\). First choose \(\alpha<1/256\) sufficiently small that the combined cost is at most \(\epsilon s\) for large \(s\). Then take \(\beta\) sufficiently small for the reserve condition and \(C\beta<\epsilon\). On the simultaneous events above, after the reserve correction (49.10) gives \(|\Delta_j|\le5\epsilon s\) for every component.

**PROVED · Cuts down to one position.** The remaining events have probability tending to one before alterations and are used uniformly over the permitted changes. By the fourth-moment estimate and a union bound at \(N^{9/10}\), all ordinary and anchor \(W,J_0\) sums differ from their means by \(o(s)\). Moreover in the final list each position has \(r_i\ge1/\sqrt s\) and
\[
 \left|\sum_l W(x_i,x_l)-s/3\right|\le sr_i/16,\qquad
                  \sum_l J_0(x_i,x_l)\ge15sr_i/16 .
\]
For survivors the ordinary error was at most \(Nr_i/32\) and removing, appending and changing the center costs at most \(2\alpha\sqrt s+o(\sqrt s)\). For the finitely many anchor types use their fixed positive degrees.

Choose small \(\eta>0\) with \(F_r(t)\le t/128\) up through \(8\eta\) and \(4\eta\) below all anchor degrees. In any set of \(u\le\eta s\) positions, at least \(u/2\) have \(r_i\ge4u/s\), simultaneously with high probability. This is immediate up to \(u=\sqrt s/4\). For larger \(u\) round it upward to a dyadic multiple \(L\) of \(\sqrt s/4\), so \(u\le L<2u\). Before removal the count below \(4L/s\) has mean at most \(L/32\) and variance at most its mean, by independent strata. With probability \(1-O(1/L)\) it is below \(L/4\), and the sum of the failure bounds tends to zero. No added anchor is below \(4u/s\). Hence \(S=\sum_{i\text{ on this side}}sr_i\ge2u^2\). Its \(J_0\)-cut is at least \(15S/16-u^2/4\ge11S/16\).

Within any component every cut with both sides at least \(\eta s\) has \(J_0\)-mass at least \(c s^2\) for some fixed \(c>0\). To see this choose a bounded block predictor of \(J_0\) with \(L^1\) error below one tenth the minimum continuum bound at side masses \(\eta/2\), ignoring vacuous components. Include its partition before sampling. On distinct ordinary positions the average absolute error has expectation at most the continuum error and variance \(O(1/N)\) by disjoint-pair independence. The predictor compares every ordinary cut with its union of strata, losing only \(o(1)\) in normalized mass from mixed strata and diagonals. Removed and added positions also cost \(o(1)\). In transferring a cut assign any missing portions of the component arbitrarily. The resulting continuum cut has both side masses at least \(\eta/2\). This proves the assertion for the final list.

**PROVED · Rounding.** Doubles stay inside components, so each \(\Delta_j\) is integral. Demand \(s/3\) exits per position modified by \(\operatorname{sgn}(\Delta_j)\) at \(|\Delta_j|\) distinct positions in that component. Choose \(\epsilon\) small compared to every component mass. The change from each fractional load is \(o(s)\) uniformly and at most \(sr_i/8\) for large \(s\). In a component the changes sum to zero. Thus on either side of every cut the magnitude of the net change is bounded by the \(J_0\)-cut, using the smaller side and the two bounds just proved. Both available directions on the crossing doubles have total fractional mass at least this cut. After fixed exits are subtracted, demands are nonnegative by the singleton bound, and no subset demands more than its incident double pairs. Match demand copies to distinct incident pairs by Hall. Their totals use every double pair, and all directions are legal. With \(D_*=\sum_j|\Delta_j|\) the excess is at most
\[
                  -3/s+15 D_*/s^2<0
\]
for \(25m\epsilon<1\), from \(9D_*/s^2\) for deficits and \(6D_*/s^2\) for the arc-count error. This proves the theorem.

### 1.5 PROVED / OPEN · Which tails survive

Since \(4Ef^2\le9\|f\|_\infty r\), (49.9) follows if \(\nu\{f\le t\}=o(t^2)\). In particular \(ne\to0\) when in **either** orientation
\[
 \lim_{C\to\infty} C^2 \limsup_{n\to\infty}\sum_{np_i>C}p_i=0.
\]
Indeed on \(\{f\le t\}\) one has \(f_n<2t\) except on mass tending to zero at fixed \(t\), and \(P>1/2\) eventually. Use \(C=1/(4t)\). This allows unbounded tails and follows, for example, from bounded \(\sum p_i(np_i)^{2+\delta}\) for fixed \(\delta>0\). For a positive limit each orientation must have \(\limsup_{t\downarrow0} F_r(t)/t>0\), possibly infinite. If \(c_0>0\) the mass deduction in §1.3 still applies. In addition T48 §§1.2–1.3 and (48.4) require infinite-rank exterior columns on the low-capacity exterior of every expanding flexible region. These are simultaneous necessary conditions. **OPEN** are arbitrary slower lower tails even when \(r>0\) a.e., and positive rigid mass. The present deletion estimate would no longer make the change of (49.10) negligible in those regimes.

### 1.6 PROVED · A simultaneous bound on the two exceptional sets

There is a way to couple the two limits while retaining their different base measures. Take the common lifted measure
\[
 \tau_n=(\nu_n+\xi_n)/2,\qquad
 \nu_n=p/P,\quad \xi_n=\lambda/P,\qquad \mu_n=\text{uniform counting},
\]
spreading each law uniformly inside each label. Use the same internal circle in the forward kernel and its transpose on reversal. Denote the densities of the three laws relative to \(\tau_n\) by \(a_n,b_n,c_n\). They are bounded, since \(a_n,b_n\le2\) and the floors bound \(c_n\) when \(E>0\). In A47's nested cut extraction include bins of all three densities and the two bounded ratios \(c_n/a_n,c_n/b_n\). Obtain strong \(L^2\) limits of the densities and the ratios, with notation \(a,b,c\) for the first three on a common probability space \((\Omega,\tau)\). Let \(\nu=a\tau,\xi=b\tau,\mu=c\tau\). On \(B_0=\{c>0\}\) we have \(a,b>0\) and the ratios are \(c/a,c/b\), by passing the bounded product identities to the limit.

For precision, a cut error against \(\tau_n\) still tends to zero when the two test indicators are multiplied by either density \(a_n,b_n\), by the level-set bound with factor four. Replacing a density by its limit costs \(o(1)\) in \(L^1\). The block limits for the two other measures thus represent the same kernel \(W\) on their respective supports, transposed for the reverse test. Equivalently on each fixed positive cell the conditional column mean converges in row \(L^1\) by the weighted rectangle estimate. This is the convergence needed in (49.2). Circle corrections in each law are unchanged. Thus the two erasure estimates and saturation apply on their own supports and agree on the meaning of the double indicator on \(B_0^2\).

Put \(d\kappa=1_{B_0}\min(a,b)\,d\tau,\ M_*=\kappa(\Omega),\ F_* = d\mu/d\kappa=\max(c/a,c/b)\) there. Dropping the clips in the two estimates gives **one common right side**
\[
 4E F_*^2(x)\le9\int J_0(x,y)\,d\mu(y)
             \le\tfrac94\int D(x,y)\,d\mu(y)\qquad(\mu\text{-a.e.}).
\]
In particular, with \(C_* =16556690341/105000000000\),
\[
 \boxed{\displaystyle
 E\le\min\left\{\frac{9}{32\int F_*^2\,d\mu},
                  \ \frac9{32}(C_*+7M_*/100)\right\},\qquad
 \frac1{\int F_*^2\,d\mu}\le M_*^2 .}                             \tag{49.12}
\]
Indeed \(D\) is triangle-free under \(\mu\). Its degrees under that law sum to at most one at the ends of an edge. Integration over edges and Cauchy bound its mean by \(1/2\). Integrating the last pointwise bound with \(\mu\) gives the first estimate, and Jensen on \(1/F_*\) gives the mass comparison. For the second, integrate instead with \(\kappa\) and use symmetry. Apply the same centered Cauchy calculation as (49.3) to the finite measure \(\kappa\), with \(\int F_*\,d\kappa=1\) and \(V=(9/4)D\kappa\), where \(D\kappa(x)=\int D(x,y)\,d\kappa(y)\). The first and second degree moments with respect to \(\kappa\) are bounded termwise by those under \(\nu\) by domination and nonnegativity, so (49.7) applies as an upper bound. Take the same tangent as in (49.4).

In particular \(M_*\le \lim\sum_i\min(p_i,\lambda_i)/P\) by strong convergence of the two densities. Formula (49.12) charges disjoint heavy tails even if neither law has a large rigid set on its own. It supplements (49.1), which retains the smaller clipping constant. Using that smaller constant directly after selecting the larger ratio at each column would require a new symmetrization.

**PROVED · Joint structural consequence of T48.** In each orientation T48 §1.3a covers the double support by countably many occupied rectangles with independent sides. T48 §1.6 separately excludes a translation-invariant circle limit. In the coupling above, restrict both rectangle covers to \(B_0^2\), transpose the reversed cover and take their common refinement. Both laws are equivalent to \(\mu\) on \(B_0\). The pointwise bound preceding (49.12) forces positive double integral there. Hence for every \(\varepsilon>0\) there is a rectangle in this refinement, possibly further restricted on each side, with double density above \(1-\varepsilon\) **under both laws**. To see this first restrict to \(1/L\le a/b\le L\) on both axes for some finite \(L\) retaining positive double mass, by monotone convergence. Within one positive rectangle approximate the double indicator in \(L^1(\nu^2)\) by finite rectangular conditional averages. Some subrectangle has missing fraction below \(\varepsilon/L^4\), since otherwise convergence on the positive double set is impossible. Comparing numerator and denominator separately transfers the estimate to \(\xi^2\). This gives simultaneous high density and full occupancy, without claiming that every pair in a subrectangle is double.

## 2. KILLED / PROVED · Host projections, adaptive shipments and the selector budget

### 2.1. PROVED · A criterion for adding roots with separate destinations

Use the binary legal graphs and radius \(h=q-2\) of [A47 §2](dag_turn47_trackA.md). For input masses \(x\ge0\) of total \(X\), a shipment moves each row's mass within its directed radius-\(h\) ball, allowing holds. With destination masses \(m\) of total \(X\), the goal is
\[
 qh(m^TAx)^2\le (x^TFx)(X^2-\|m\|_2^2).                    \tag{49R}
\]
This implies the radius inequality by Cauchy as in A47. In a binary disjoint projection, retained roots have host images preserving equal-or-adjacent pairs. Each host label has a disjoint nonempty set of actual landings. Every exit of a landing is retained and maps to a host exit of the landing's label. Retained roots can reach landings of the image and all its positive kernel destinations. Discarded roots can reach every landing set. The host kernel \(P\) is doubly stochastic, supported within the host radius, with
\(h(PA_D+A_D^TP^T)\le2F_D\).

Recall why this suffices. For a projected probability \(b\) let \(g=b^TF_Db,\ l=1-\|b\|^2\). Hold if \(qg\ge hl\), with cost \((l-g)/2\le l/q\). Otherwise ship by \(P\), costing at most \(g/h\). Both rules give (49R) on the host by contraction of the squared norm. Project the normalized retained input and give each discarded row the same host destination law as the aggregate of the retained rows. The actual cost per unit is bounded by the host cost times the retained mass, the gaps pay the host gaps times its square and splitting landings can only decrease squared norm. With zero retained mass all landing costs vanish.

**PROVED · Adding roots.** Take a block \(B\) of mass \(a\) with a shipment satisfying (49R) on \(B\), using destinations in \(B\) with no exits outside \(B\). Paths to them may use the whole graph. Each other row \(i\) has its own pool of reachable destinations disjoint from the block's destinations and from all other pools. Suppose the pool allows cost per unit \(d_i\) on the full input satisfying
\[
                  qh\,d_i^2\le4a\,G_i,\qquad G_i=x(B\cap F_i).
                                                               \tag{49P}
\]
Then (49R) holds globally. In particular, it suffices to have \(s\) destinations per pool with pairwise disjoint exit sets contained in \(B\cap F_i\), where \(4s^2\ge qh\). Indeed equal shares cost at most \(G_i/s\), and \(G_i\le a\).

To prove the lemma, write \(m_B\) for the block shipment. Reserve \(x_B^TF[B]x_B\) and \(a^2-\|m_B\|^2\) for its cost. Reserve \(2x_iG_i\) and \(2ax_i\) for the cost \(x_i d_i\) of each other row. These reservations fit respectively in the gap form and the squared-norm difference in (49R), the latter by disjointness and the upper bound \(x_i^2\) on the squared mass in each pool. Cauchy on the square roots of the reservations proves the claim. The block's input may determine its shipment and which destinations it uses.

### 2.2. KILLED / PROVED · Both projection tests fail on strong primes that admit adaptive shipments

**PROVED · Construction at five.** Start with \(a_0\to a_1\to\cdots\to a_5\to a_0\). Add three labels \(b,i,y\) and \(t\ge1\) parallel paths \(y\to u_r\to v_r\to w_r\to i\), internally disjoint. Add exactly
\[
 a_5\to y,\qquad y\to a_0,\qquad i\to b,\qquad
                 b,i\ \to\ \{a_0,a_1,a_2,a_3,a_4\}.
\]
The graph is strong. A cycle using a path must use the whole path and return from \(i\) to \(y\) via \(a_5\). The other cycles have length at least six. Each exit set is a DAG, including the ordered five-site path seen by \(b,i\). For one arm the outgoing masks in order \(a_0,\ldots,a_5,b,i,y,u_1,v_1,w_1\) are
\[
              (2,4,8,16,32,257,31,95,513,1024,2048,128).
\]
The lab verifies primeness by closing all pairs under distinguishing outsiders. Any module meeting a one-arm restriction twice contains it, hence contains every such restriction through the nine common sites. A proper nonsingleton module would therefore consist of internal vertices in distinct arms, at most one per arm. An internal neighbor in one arm distinguishes it. This proves primeness for every \(t\).

**KILLED · Disjoint projections.** Call a move from \(z\) to \(d\) safe if \(O_d\subseteq F_z\). In any disjoint projection of a graph without sinks the host has no sinks, hence at least \(q+1\) sites. No diagonal of \(P\) can be positive, since the kernel bound vanishes on arcs. Also \(P_{kl}\le2/h\) by testing any exit of \(l\). For a retained root \(z\), every reachable landing for a positive move from its image is safe. Otherwise an exit of the landing equal or adjacent to \(z\) would map to a nongap of the image, contradicting the kernel inequality.

At \(q=5\) each retained root therefore reaches at least two distinct safe landings and at least three landings including the hold. At both \(i\) and \(b\) the **only** safe destination within three steps is \(a_4\). The earlier cycle sites hit a neighbor, \(a_5,y\) hit \(a_0\), and \(b,i\) themselves also hit neighbors. Neither root can be retained. Consequently \(i\) and all \(w_r\) are barred as landings because they hit discarded roots. The ball of \(u_r\) is precisely \(u_r,v_r,w_r,i\), leaving only two possible landings. This rules out both retaining and discarding \(u_r\).

**KILLED · Arbitrary stochastic overlap in A47.** Its cost and gap tests for the kernel move imply, for the actual row-stochastic move \(T_P\),
\[
                    h\,x^TT_PA x\le x^TFx\quad(x\ge0).
\]
Indeed insert the projected input into the host kernel bound between the two tests. Testing on singletons and adjacent pairs forces safety of every positive move. Thus \(i\) must send everything to \(a_4\). Testing on \(e_i+e_{a_5}\) gives left side at least three and right side two. This argument allows any host order, any stochastic image matrix and even omission of the norm test.

**KILLED · A single fixed shipment for (49R).** Such a stochastic matrix must again use only safe moves, now by the zero right side on the same singleton and adjacent tests. At \(x=(1-z)e_i+ze_{a_5}\), the cost is at least \(z(1-z)\), the gap form is \(2z(1-z)\), and the norm difference is at most \(2z\) since at least \(1-z\) lands at \(a_4\). This would require \(15(1-z)\le4\) for \(0<z<1\), false already at \(z=1/4\).

**PROVED · Adaptive success for all inputs.** Apply (49P) with \(B\) all labels except the \(u_r\). On this block use the cycle as host with sole landings \(a_j\) at \(j\). Discard \(i,b\) within the block and project \(y,v_r,w_r\) to site zero, leaving the cycle fixed. Use probabilities \(2/3,1/3\) on shifts one and two. Three times the resulting adjacency cost matrix has weights \(2,1\) at offsets two and three, so its symmetrization has weight two on each gap. All retained adjacencies map to equal or adjacent sites. The extra landing exit \(a_5\to y\) maps correctly, and the discarded roots reach every site. In particular \(v_r\) reaches each of \(a_0,a_1,a_2\) through \(w_r,i\) in three steps. These are all the required zero-site destinations. No landing hits any \(u_r\).

Give \(u_r\) equal shares on \(v_r,w_r\), with exits respectively \(w_r,i\), distinct gaps of \(u_r\) in \(B\). Now \(4\cdot2^2=16>15\). This proves (49R). Thus the failure of the two A47 tests is a genuine separation, with an explicit input-dependent solution. The fixed-matrix obstruction does not exclude other adaptive rules or a finite menu of matrices.

### 2.3. KILLED · An independent disjoint-projection obstruction at four

The outgoing masks
\[
                    (14,60,8,16,160,192,388,256,5)
\]
give a strong prime legal graph with acyclic outgoing neighborhoods. The lab checks these facts and exhausts a **relaxation** of the binary projection criterion. Even the relaxed boards all fail. The witness discovery was sampled by adding legal arcs to a directed Hamiltonian cycle. The impossibility check on the stated graph is exhaustive.

To reproduce the exhaustion, enumerate partial partitions of the actual vertices into \(m\ge5\) nonempty landing sets and a possibly empty unused set. Name the parts in order of first occurrence. Let \(L_i\) be the set of landing labels reachable in two steps or fewer, and \(P_i\) the labels of landings that hit \(i\). Every \(L_i\) has size at least two, since a positive move cannot hold. Discard every \(i\) with \(P_i=\varnothing\) and \(L_i\) full. Doing so preserves any certificate, since no landing uses this root as an exit and it reaches every label. The others must be retained with image \(f_i\in L_i\setminus P_i\).

Record mandatory arcs \(P_i\to f_i\) and mandatory unordered adjacencies \(E\) from these arcs and all adjacent retained pairs with different images. Reject directed cycles of length at most four among mandatory arcs. Also reject \(4|E|>m(m-1)\), since summing the host kernel inequality gives \(q|A_D|\le m(m-1)\). Require the common reachable labels for each image class to include another label. After these checks, keep a board move \(k\to l\) only if \(l\ne k\), all roots of image \(k\) reach \(l\), and no mandatory exit of \(l\) is \(k\) or adjacent to \(k\) in \(E\). A doubly stochastic kernel requires a perfect matching on this enlarged board. Of 29,503 landing partitions, 25,020 pass the initial domain screens, and across all partitions just 102 image assignments reach the final matching test. None passes. Thus no numerical LP decisions are required.

**PROVED · An adaptive certificate at four.** In fact this graph satisfies (49R) for every input. Here is a general test that can share actual destinations across roots. For two reachable stochastic matrices \(H,T\), put
\[
 c=x^THAx,\quad d=x^TTAx,\quad l=\min_{M\in\{H,T\}}(X^2-\|M^Tx\|^2).
\]
It suffices that \(hd\le F[x]\) and \(2c+hd\le l\) throughout the orthant. If \(qd\ge l\), then \(c\le l/q\) since \(h=q-2\), and \(F[x]\ge hl/q\). Choose \(H\). Otherwise \(qd<l\) and \(qh d^2\le F[x]l\), so choose \(T\). The test follows from the overlapping comparison in A47 by taking its two moves, since the host hold cost is half its off-diagonal mass minus half its gap and the kernel contracts squared norm. It can also be checked directly without exhibiting a host.

For the stated masks take the following deterministic destinations in row order,
\[
 H=(2,1,2,3,4,7,8,7,8),\qquad T=(3,5,3,4,7,8,2,8,2).
\]
The lab constructs them by searching safe \(T\) and reachable \(H\) jointly. Neither destination hits its own root. On each unordered pair, the two \(T\)-to-opposite-root incidence indicators sum to at most the gap indicator. The four such indicators from both moves sum to at most one, and vanish whenever either move merges the two roots. This proves both quadratic comparisons by coefficients, since \(h=2\). **OPEN** whether the more specific A47 stochastic host representation exists on this graph at four.

### 2.4. PROVED · Cyclic cells with arbitrary backward joins away from their entries

For every \(q\ge4\), let \(N=q+1\). Use a core cycle \(c_i\to c_{i+1}\) indexed modulo \(N\). At each position put a satellite directed cycle \(x_{i,j}\to x_{i,j+1}\) of arbitrary length \(s_i\ge N\), indexing from zero modulo \(s_i\). Add
\[
 c_{i-1}\to x_{i,0},\qquad x_{i,j}\to c_i,c_{i+1}.
\]
Independently allow any subset of the backward joins
\[
               x_{i,j}\to x_{i-1,k},\qquad j\ge q-1,\quad
                                      0\le k\le s_{i-1}-q .
\]
There are no further arcs. These strong graphs have cyclic cells, and both directions of intercell incidence are possible.

A satellite-only cycle either stays in one cycle or winds backwards. A mixed cycle using a backward join must take an entry step and at least \(q-1\) internal steps before its first backward join after that entry. Other mixed cycles wind forward, since each step advances zero or one position and a departure from the core advances one. This proves legality. A core exit set has size two. In a satellite exit set, the chosen previous-cycle vertices induce a DAG and can only send toward the core among the other exits. The same-cycle successor also sends toward the core and possibly toward those previous-cycle vertices. The core pair is ordered. Thus every exit set is acyclic.

For primeness, two core members of a module force the whole core by primeness of the directed cycle, hence all satellites by their nonuniform incidences. A directed cycle of length at least four is prime because any proper nonsingleton module would have an entering outside arc but the outside tail has only one exit. Similarly two members in the same satellite cycle force that cycle and then its distinguishing core predecessor \(c_{i-1}\). If a module contains only one core label \(c_k\) and a satellite at \(i\), comparison of exits to the remaining core forces \(i=k\), and comparison of incoming core arcs forces \(j=0\). This rules out the whole satellite cycle case, and \(x_{k,1}\) distinguishes the possible pair. Satellites at different positions without any core member are distinguished by their two-site core exit sets.

The projection sending every site to its position uses just the core as landings. All adjacencies project to equal or adjacent sites. Each satellite can hit its own core and the next, so every shift \(1,\ldots,h\) is reachable within radius. Uniform shares on these shifts give the kernel since the shifted exit rows cover exactly the host gaps. Conversely **no direct kernel exists**. Every root reaching \(x_{i,s_i-1}\) within \(h\) belongs to that satellite cycle, since entry from outside leaves at least \(q-1\) internal steps. All such roots share exit \(c_i\) with this destination. Its entire safe column is empty.

### 2.5. KILLED · Dirty terminal arcs and clean selected nonterminals can each break a fiber

At three write \(S=\sigma^{-1}(j)\), where each \(\sigma i\) is a sink of the outgoing DAG at \(i\). Use \(w_i=\sum_{\sigma k=i}p_k,\ m_i=p(O_i\cap S),\ e_i=p(F_i\setminus(S\cup O_j))\). The local budget in [A45 §2](dag_turn45_trackA.md) is
\[
       L_S=p(S)^2+\sum_{i\in S}(-6p_i m_i+3p_i e_i+w_i^2-2p_iw_i).
\]
The following **local** examples use actual weights, exits, gaps and selectors in strong prime legal four-clique-free graphs with acyclic outgoing neighborhoods. Every row of \(S\) has the same score \(3(Ap)_i+w_i>p(V)\). Both (S5) inequalities hold, no two predecessor sets in the fiber are nested, and all members share a predecessor. These facts suffice to refute nonnegative payment from these local data alone.

Number the fiber from zero. Use one of three choices, writing \(\epsilon=1/1000\). All masses below are unnormalized. The last column is the unnormalized quadratic budget.

| Underlying fiber and selected member | \(p\) on \(S\) | \(L_S\) |
|---|---|---|
| Dirty arc, selected terminal 1 | \(1,1\) | \(-4997/5000\) |
| Clean path, selected nonterminal 0 | \(7/6,1,1\) | \(-12329/90000\) |
| Clean odd cycle, selected nonterminal 0 | \(7/6,1,1,\epsilon,\epsilon\) | \(-5801347/45000000\) |

Here are the full incidence instructions. Outside \(S\) include \(j,r,z,t,g\) with masses \(10,1,1,1,1\), one private \(d_k\) per member \(k\) of mass \(\epsilon/10\), and a set \(U\) specified below. Use only the following exits, with the selected head first in each list. Write \(D=\{d_k:k\in S\}\).
\[
 j:(z,r),\quad r:(g,D),\quad z:(t),\quad
 g:(z,S),\quad d_k:(z,k),\quad u:(r)\ (u\in U),\quad 0:(j,1).
\]
In the first case use one \(u\) of mass \(2/3\), with \(1:(j,u)\) and \(t:(1,0)\). The incoming selection of 1 hits 0, so the terminal arc is dirty. In the second and third cases use
\[
                   1:(j,2,U),\qquad 2:(j,t,U),\qquad t:(0).
\]
For the path, \(U\) is a single label of mass \(1/3\). For the odd cycle split it into \(u,v\) of masses \(1/6-\epsilon,1/6+\epsilon\), and add \(3:(j,0,4,u)\), \(4:(j,2,U)\). The underlying cycle is \(0,1,2,4,3,0\). In both clean cases every internal arc has zero dirty charge. In particular the incoming selection at the source 0 is compatible with all internal charges.

For the path the score is 34 at every member, \(m=(1,1,0)\), \(w|_S=(1,0,0)\), and \(e=(1/3,1,0)+(2\epsilon/10)\mathbf1\). At 0 the square and incoming selection give \(w_0^2-2p_0w_0=-4/3\), exceeding in magnitude the \(7/6\) paid by the \(1/3\) part of its gap charge. The lab recomputes all terms in all three graphs, including (S5), the common predecessor \(g\), and private witnesses of noncontainment. It also repeats the construction at \(\epsilon=1/10000\). Normalization divides the displayed values by \(p(V)^2\).

**BARRIER / OPEN · Quantifiers.** Scores are unequal outside \(S\), as the lab explicitly checks. The examples do not supply the global equalizer of a minimal failure or refute the global packing. The odd cycle already has a selected nonterminal, so it does not settle the bare prefix inequality for unselected triangle-free DAGs or its clean terminal-only version. A proof using the global equalizer, other fibers or additional minimality constraints remains possible.

**PROVED · Verification scope.** The lab exhausts the disjoint-projection relaxation only on the stated four-cutoff witness. It checks the five-cutoff arm construction on \(t=1,2,5,11\), testing every zero-one input on the one-arm graph and 100 additional integer inputs across the four graphs. It checks independently chosen backward joins at four cutoffs. The arbitrary parameters and all-input guarantees follow from the proofs above.

### 2.6 PROVED / KILLED · Connected negative fibers containing arbitrary triangle-free DAGs

The clean failure persists for unbounded chromatic number, depth and branching. Fix any nonempty finite DAG \(K\) with triangle-free underlying graph. Start from the clean path above and place \(K\) inside \(S\), using positive rational masses totaling \(\eta=1/1000\) on its vertices. Use the same \(g\) and add private \(d_k\)'s for them as before, with total additional private mass \(\eta\). From one source of each weak component add an arc to 2. Call these sources marked. For \(k\) in \(K\) let \(b_k\) be its outgoing mass within \(K\). Split \(U\) at the distinct interior breakpoints \(1/3-b_k\) of the interval \([0,1/3]\), using one site per positive-length piece with that length as mass. All old incidences to \(U\) hold on every piece. Each \(k\) sends to \(j\) as its choice, the prefix of \(U\) of length \(1/3-b_k\), and to \(t\) if unmarked. There are no other new arcs besides those specified by \(K\), the sources, and the extended \(g,D\) rules.

The fiber is connected and contains \(K\) induced. Every new row of \(S\) has exit mass \(10+1+1/3\) and receives no selections. Its external gap mass is
\[
     e_k=\mathbf1_{\rm marked}+b_k+p(D)-p_{d_k}\ge m_k .
\]
Thus (S5) holds on all new internal edges, since each end there has zero incoming selection. The old gaps increase by \(\eta\), and the only selected fiber member is still 0. The common and private predecessors persist. The increase of \(L_S\), writing \(s=19/6\) for the old fiber mass, is at most
\[
             2s\eta+\eta^2+3s\eta+3\eta(1+2\eta+3/10000)
                      <12329/90000 .
\]
The score 34 still exceeds total mass. This proves strict local failure independently of the order of \(K\).

**PROVED · Host conditions.** Every new site is reachable from the old part and returns to it. A triangle crossing out of \(K\) would need a return through \(g\) or a private predecessor, but no exit from \(K\) outside it sends to either. The enlarged private sets and the splitting of \(U\) create no triangle by their listed incidences. In the exits of \(g\) there is the triangle-free DAG \(S\) and the isolated \(z\). In the exits of a new fiber member, its successors in \(K\) are independent. The extra site 2, when present, has no adjacency to those successors, since they are not marked. The remaining exits \(j\), the prefix and possibly \(t\) are independent and can receive but cannot send within this exit set. All other exit sets stay triangle-free DAGs by the displayed lists. Thus the whole graph is legal with no four-clique and has acyclic outgoing neighborhoods.

For primeness choose one piece of \(U\) and keep it with the old vertices. This induced copy of the path example is prime. A module meeting it twice contains the copy, then every new vertex by its nonuniform incidence to that copy. Otherwise group the outside vertices into new fiber members, new private predecessors and remaining pieces. On the old core labels \(j,r,z,t,g\) their incidence patterns are distinct, even after omitting any one of those five labels. No new fiber member can match an old vertex outside their possible pair. Only the old fiber sends to \(j\), and those vertices have their own old private predecessors. For comparison with \(j\) itself use \(g\). A new private predecessor receives from \(r\) and sends to \(z\). Among old vertices other than \(r,z\) only the old private predecessors have both contacts, and these are distinguished by their old fiber target. For comparison with \(r,z\) use \(g,r\), respectively. A remaining piece of \(U\) can match only the chosen old piece, since it sends to \(r\) and receives from 1 and 2. Thus any proper nonsingleton module would lie within one of the three types, allowing all pieces in the last type. Two new fiber members are distinguished by their private predecessors, two private predecessors by their targets, and two pieces by a prefix ending between them. This proves primeness.

**BARRIER.** This extension preserves the same numerical cause of the deficit, a clean selected nonterminal. It gives no obstruction with only clean terminals selected.

**PROVED · Chromatic scope and checks.** For arbitrarily large chromatic number start with the undirected pentagon and iterate the Mycielski construction. Add independent twins adjacent to the old neighbors of their originals and a new vertex adjacent precisely to the twins. The graph stays triangle-free. In any coloring with as many colors as the original chromatic number, recolor each original having the new vertex's color with its twin's color. Those originals are independent, giving an impossible coloring of the old graph with one fewer color. Orient along a total order to obtain the required DAGs. The lab tests the extension on a path, an edgeless graph, a pentagon and its first two such extensions. The preceding proof applies at every order.

## 3. PROVED / KILLED / OPEN · Parallel conditioning

### 3.1 PROVED · A charge from two disjoint balls at four

Use the original weak system of [Turn 47 §3](dag_turn47_trackA.md). With \(A\) the adjacency, put
\[
 B=I+qA,\qquad L=I+\frac q{q-2}(J-I-A-A^T).
\]
At threshold one the constraints are \(0\le t\le1,\ y\ge0,\ \sum y\le1,\ s=Bt-1\ge0,\ Lt=B^Ty\). Strictness refers only to \(\sum y<1\). A round tests each face \(s_j=0\) and \(y_j=0\) **separately on this system**. An empty face forces the partner coordinate to vanish. The final strict test uses the entire batch.

Throughout §§3.1–3.3 take \(q=4\), the core \(C_{4d+1}^{1,\dots,d}\), and the attachments of [Turn 45 §7.1](dag_turn45_trackA.md). At position \(i\) the exterior group receives from all core predecessors and sends to the core block there and all core successors. Allow any subset of the eligible intergroup arcs, arbitrary legal interiors, and complete substitution of balanced core blocks with positive laws \(\pi\) satisfying \(B\pi=B^T\pi=1\). Use core input and price totals \(a,u\), exterior totals \(b,v\), and core slacks \(e\) averaged with those laws. With \(N=4d+1,\ D=a+b,\ Y=u+v\), the matrices below refer to the interval.
\[
 BD=1+e+b,\qquad LD=B^TY+b+3v,\qquad
 F=\operatorname{avg}(e+b),\qquad G=\operatorname{avg}(e+3b+6v),
 \qquad G-3F=2(1-\textstyle\sum Y).
\]
The stationarity subtraction (C2) of Turn 45 gives, at each member \(x\) of a group,
\[
 a_i-u_i\ \ge\ (L_i t)_x+4v_i-(B_i^T y)_x,                 \tag{49C1}
\]
where the subscript denotes restriction to that interior. The omitted terms are nonnegative missed-contact charges. In particular \(a_i-u_i\ge (L_i t)_x\), and one zero exterior slack forces all five totals \(a_i,b_i,u_i,v_i,e_i\) there to vanish by the same subtraction and the slack formula in Turn 45.

**PROVED.** At every occupied position,
\[
 a_i-u_i\ge \frac83v_i,\qquad a_i-u_i\ge b_i/\omega_i,
\]
where \(\omega_i\) is the ordinary clique number of the interior. In particular the first inequality retains the full core price cost.

To prove the price estimate, put any probability on a finite graph of directed girth greater than four, restricting first to its support. Let \(I_x,O_x\) be the incoming and outgoing masses, \(\delta=\min I_x,\ \mu=\mathbb E I_x=\mathbb E O_x\). Let \(R_x^-,R_x^+\) denote the masses reached in one or two steps backwards and forwards. Their sets are disjoint. In the incoming set the mass of oriented pairs is at most \(I_x^2/2\). A weighted average over its members gives \(R_x^-\ge\delta+I_x/2\) if \(I_x>0\). The zero case is immediate. On the outgoing side the corresponding estimate is
\[
 O_xR_x^+\ge O_x^2/2+\sum_{x\to z}p_z O_z .
\]
Indeed each outgoing neighbor can send at most \(R_x^+-O_x\) outside that set. Multiply the disjointness inequality by \(O_x\) and average. With \(H=\mathbb E(IO)\) and \(K=\mathbb E(O^2)\),
\[
 \mu\ge\delta\mu+\tfrac32 H+\tfrac12 K\ge3\delta\mu,
\]
using \(H\ge\delta\mu,\ K\ge\mu^2,\ \mu\ge\delta\). Thus \(\delta\le1/3\), also when \(\mu=0\).

Replace each price atom \(y_x/v_i\) by a uniformly weighted copy of \(C_{4r+1}^{1,\ldots,r}\), retaining all cross arcs. A short crossing cycle would project to a forbidden closed walk. The minimum incoming mass bound applies and \(r/(4r+1)\to1/4\). Taking a minimum over the original finite support yields \(\min_x(B_i^T y)_x\le4v_i/3\). This and (49C1) give the price estimate. The case \(v_i=0\) needs no normalization.

For the input estimate, the diagonal plus ordered nonedge mass of any probability is at least \(1/\omega_i\). Indeed for two nonadjacent positive atoms this expression is affine in the split at fixed sum. Moving all mass to one endpoint can only decrease it for a suitable choice of endpoint. Iteration leaves a clique, where the bound follows by Cauchy. Since \(L_i\) gives nonedges coefficient two, averaging (49C1) against the normalized input gives the claim, with \(b_i=0\) immediate.

### 3.2 PROVED · Every zero exterior slack requires a large next group

Here a step means \(+d\) on the original circle. A zero exterior slack at step 0 entails
\[
 \boxed{\,b_1\ \ge\ 2a_1+\frac{172613312}{5068657344}F\ >\ 2a_1.\,}  \tag{49C2}
\]
In particular the next group must contain a transitive triangle. If every occupied position is followed by an empty group or by a group with triangle-free underlying graph, **one original round excludes strictness for all widths**. More generally any successor with a proof of \(b_1\le2a_1\) suffices, including the tested groups in Turn 45. This permits arbitrary interiors at positions following holes. There is no occupancy fraction or gap-length condition.

**Proof.** Write \(W=D+2Y,\ g=e+3b+6v\). For shifts \(r=-12,\ldots,-1\), Turn 45's partition of the circle gives the two zero forms
\[
 A_r=4D_r-\sum_{j=0}^3(a-e)_{r+j}-4F,\qquad
 C_r=4W_{r+3}-\sum_{j=0}^3(W+g)_{r+j}+4G .
\]
Here is the complete multiplier specification for (49C2). Impose the five zeros at 0. On the nonnegative variables the following sum is coefficientwise nonpositive.
\[
 \ell^TA+m^TC+\sum c_r(3a_r-8v_r)+15945304352(G-3F)
 +5068657344(2a_1-b_1)+172613312F .
\]
The two vectors are in increasing shift order and the only nonzero \(c_r\) are listed in the indicated order.
~~~text
ell = 16780064 35047072 -56805471 -1659445 -7805948 -287173744
      26152269 -89609141 -1519399336 -527618736 -5702239512 -3801493008
m   = 50340192 38020960 -88361152 201360768 1063264 -467507488
      1445622472 -974925192 -1873219744 7185012352 -8236568184 -1267164336
c[-7,-4,-2,-1,1] = 265083456 1402522464 2924775576 2318720168 1267164336
~~~
The lab expands every coefficient. Index coincidences on shorter circles add coefficients. At a zero face \(F=0\) would give \(BD=1\), hence \(D=\mathbf1/N\) since \(\det B\equiv1\bmod4\). This violates \(D_0=0\). All the other inequality terms are nonnegative by §3.1. This proves (49C2). With triangle-free successors the original batch therefore forces \(v=0\), and \(G-3F=-2\operatorname{avg}e\le0\) excludes strictness. \(\square\)

### 3.3 KILLED · The individual implication fails on a genuine strict point

**KILLED.** Even access to the whole finite graph, the exact exterior equations and the global normalization cannot prove that every exterior slack is positive at four. The following example has complete allowed joins, one nonsingleton exterior group, and a strict weak-system point with one exterior slack zero. Consequently no fixed-radius translated proof of that implication can succeed from true necessary conditions alone.

Use \(N=61,d=15\), labeling the positions in translated order. The occupied set is
\[
 P=\{0,1,2,3,4,54,57,59,60\}.
\]
The group at 1 is a transitive tournament of order 120. The other eight groups and all core blocks are singletons. Use every allowed join. This is a strong legal graph on 189 vertices. Each group can reach its core position and is reached from a core predecessor. Legality follows by projection and the one-way order inside each position.

**PROVED · Exact specification of the point.** The following square rational system is a compact certificate. Take a scalar \(c\) and variables supported in the listed positions, setting all unlisted coordinates to zero.
\[
 \begin{array}{c|l}
 e&1,2,3,53,54,55,56,57\\
 b&1,2\\
 v&2,3,4,54,57,59,60
 \end{array}
\]
Use \(D=B^{-1}(c\mathbf1+e+b),\ a=D-b,\ u=B^{-T}(LD-b-3v)-v\). Solve the eighteen equations
\[
 \begin{gathered}
 c=1,\quad a_0=0,\quad u_j=0\quad(j=0,1,2,56,57,58,60),\\
 a_j-u_j=b_j+3v_j\quad(j\in P\setminus\{0,1\}),\qquad
 120(a_1-u_1)=b_1,\qquad 1000G=3001F .
 \end{gathered}
\]
The lab inverts this system over the rationals. The listed variables are positive and \(a,u\ge0\). Put \(b_1/120\) on every chain vertex and give them all price zero. On this interior \(L_1=I\), so the chain equation gives exactly (49C1) with equality, as do the singleton equations elsewhere. After clearing denominators the lab checks every original vertex equation, all input caps and inequalities, and the vanishing exterior slack at 0. The strict margin is \(1-\sum Y=F/2000>0\).

**PROVED · The batch still wins.** The surviving *individual* face at 0 does not give a survivor of a round. By (49C2) every group except 0 has forced price zero. Even the following relaxation of the simultaneous test forces \(v_0=0\). Use nonnegative \((c,v_0,a,u,e,b_P)\), the two core equations with \(c\) replacing one, \(v=v_0\mathbf e_0\), \(c\ge\sum Y\), and \(a_i-u_i\ge0\) on \(P\), strengthened to \(a_0-u_0\ge3v_0\) at the singleton. The lab reconstructs and verifies an integer dual on these 10 inequalities and 122 equalities, with resulting coefficient vector at most \(-K\mathbf e_{v_0}\), \(K>0\). Hence the claimed exclusion holds, even without any input caps. On this same occupied set the dual works if all groups away from 0 and 1 have triangle-free interiors, group 1 is arbitrary, and allowed joins are thinned arbitrarily on these positions. The singleton at 0 retains its stated lower bound.

**BARRIER / OPEN.** The failed implication concerns one face. The example does not rule out a translated argument coordinating several originally feasible faces. One-round exclusion at arbitrary occupancy and arbitrary interior structure remains open.

### 3.4 PROVED · A substitution theorem for noncore primes at three

The balanced averaging step in (47D) can be removed at many positions simultaneously. The key is to price positive and negative stationarity multipliers separately. This gives uniform certificates even when a substituted interior has no prescribed testing law.

**PROVED · General rule.** Take any legal upper quotient \(Q\) at three and a lower graph \(Q_-\subseteq Q\). Use all joins on \(Q_-\) and any bipartite subgraph on each remaining arc of \(Q\). There are no other joins. Write \(x,y\) for totals, \(c\) for the threshold, and use the quotient forms
\[
 s=(I+3Q)x-c\mathbf1,\quad d=c-\sum y,\quad
 E=(I+3(J-I-Q-Q^T))x-(I+3Q^T)y.
\]
Use a test \(T\) of singleton prices or singleton slacks whose outgoing joins are fixed in the slack case. Take \(\alpha,\lambda\ge0\), signed \(\beta,\gamma\), and define \(p_i=(\beta_i)_+\), \(m_i=(-\beta_i)_+\). A certificate is the coefficientwise inequality
\[
 \begin{split}
 \alpha^Ts+\lambda d+\beta^TE+\gamma^TT
 &+3\sum_{ij\in Q\setminus Q_-}
   [p_j(x_i+y_i)+(p_i-\alpha_i)_+x_j]\\
 &+\sum_i R_i\ \le\ -D_*c,\quad D_*>0 .                        \tag{49C3}
 \end{split}
\]
Use the following corrections according to the allowed replacement.

* For singletons or balanced blocks take \(R_i=0\).
* For any legal block with a universal source and a universal sink take \(R_i=m_i x_i\). This includes every nonempty transitive chain.
* For any legal block whatsoever take
\[
 R_i=(m_i+\alpha_i/2+2p_i)x_i+(p_i+m_i/2)y_i .
\]

Then the original system with \(T=0\) is impossible. The corrections are upper bounds, so a more expensive category also covers blocks satisfying a cheaper one.

**Proof.** Use a probability \(\sigma\) in a block to average the \(\alpha\) slack and positive \(p\) stationarity rows, and a possibly different \(\tau\) for the negative \(m\) stationarity rows. Complete external contributions coincide with the quotient contributions. Each missing tail-to-head incidence can increase the head stationarity term by at most \(3p_j\) times the tail input plus price, averaged over the head. For the head input it can increase the tail slack and stationarity combination by at most \(3(p_i-\alpha_i)_+\), averaged over the tail. The common \(\sigma\) in the latter calculation is important. Summing proves the optional-join bound.

The internal input and price columns have coefficients
\[
 \alpha B^T\sigma+pL\sigma-mL\tau,\qquad -pB\sigma+mB\tau,
\]
using the block matrices and dropping subscripts. The singleton coefficients are \(\alpha+p-m,\ -p+m\). For a balanced block choose its law twice. For the second category take \(\sigma\) at the sink and \(\tau\) at the source. Then \(B^T\sigma,L\sigma\le1,\ B\sigma\ge1,\ B\tau\le1\). Dropping the nonpositive input term costs at most the stated \(m x\).

For the third category skew minimax supplies \(\sigma,\tau\) with \((A^T-A)\sigma\le0,\ (A-A^T)\tau\le0\) on the interior. Indeed a finite skew-symmetric game has value zero by transposition and minimax. Orientation gives \(B^T\sigma,B\tau\le3/2\) since \(z+3(1-z)/2\le3/2\) for \(0\le z\le1\). Also \(0\le L\sigma\le3\). The two coefficients are thus bounded by \(3\alpha/2+3p,\ 3m/2\), giving exactly the displayed correction. The actual weighted sum is nonnegative on a feasible test at \(c>0\) and is at most the left side of (49C3), a contradiction. \(\square\)

**PROVED · A collective family.** Use the upper quotient \(G\) of [Turn 45 §7.4](dag_turn45_trackA.md) in zero-based order. The new lower quotient has tail masks
~~~text
34824 2052 637944 32784 524416 526465 769929 524288 526344 526344
526473 4104 136 524417 788617 128 526464 2185 563341 2049
~~~
Keep positions 2 and 6 singleton. At \(1,4,5,8,9,10,12,13,14,15,16,17\) take **arbitrary nonempty legal graphs**. At the remaining six positions take any balanced block or any legal block with a universal source and a universal sink. All 58 optional joins can be chosen independently, including nonuniform joins at the vertex level. Legality follows by projection. The lab checks integer multipliers in (49C3) after doubling to clear halves. The margins \(D_*\) for \(s_2,\ s_6,\ (y_2,y_6)\) are \(32695,\ 1466333,\ 570\), respectively. Both tested outgoing rows are fixed. Therefore a single original batch excludes even weak feasibility. This is an extension in permitted interior structure. The optional joins differ from those of (47D).

**PROVED · Strict prime instances requiring two equations.** Keep every join complete except \(0\to1\), and expand just 0 and 1. At 0 take a transitive chain of any positive length and at 1 any nonempty legal graph. Each original price face admits strictness. Indeed the lab checks on \(G\) strict integer witnesses at positive homogeneous scale with \(x_0=x_1=y_0=y_1=0\) and separately \(y_j=0\) for each \(j\). Extending by zeros throughout both blocks preserves every row, even on an arbitrary partial join between them. Thus no slack equation can be forced, and no single forced price equation excludes strictness. The pair above suffices. In particular the graph cannot have a balanced-core attachment presentation, which would supply a weak complementary point surviving every forced equation.

If the partial join has distinct rows and distinct columns the graph is also strong and prime. The quotient remains strong after omitting \(0\to1\), verified in the lab. Paths lift via the complete joins. For a module meeting two positions, adjoin every other position distinguishing the two by its fixed incidences and repeat, ignoring the ambiguous pair. Every vertex at each newly adjoined position must belong to the module. The lab checks closure to all positions for every initial pair. Each expanded position also distinguishes two positions outside \(\{0,1\}\), so it must be included in full even if it was initial. A module contained in just one expanded position cannot have two vertices by the distinct rows or columns. Taking equal sizes and omitting a perfect matching gives unbounded strict noncore primes, including glued transitive chains.

**OPEN.** This proves a structural exclusion, with no claim that every noncore prime admits the three certificates. Neither a bound of ten on the number of forced equations nor a universal one-round theorem follows.

## 4. PROVED / OPEN · Deletion in both directions, rate boxes and exterior packing

### 4.1 PROVED · A lower bound on total escape independent of the largest contact

Work at the first failing order for the covering inequality, with a cost minimum across all legal graphs at that order, including reversals. Use
\(B=I_{\rm mat}+qA,\ h=q-2,\ k=q-1,\ hL=qJ-B-B^T,\ Q(w)=w^TLw\).
Use [A47 §4.1](dag_turn47_trackA.md) with a single slack and mass at least one. Thus
\[
 Bz=\mathbf1+t e_i,\quad B^T\mu=Lz,\quad z>0,\quad t>0,\quad
 \mu\ge0,\quad\mu_i=0,\quad
 Z=\sum z\ge1,\quad m=Q(z)=\sum\mu=1-\delta<1 .
\]
In particular the mass assumption holds in the large return-cost regime of [A45 (P7)](dag_turn45_trackA.md). Define
\[
 I=I_i,\quad C=O_i,\quad H=C\cup F_i,\quad X=z_i,\quad
 \gamma=qZ-1,\quad v=z+h\mu,\quad Y=v(I),\quad f=v(F_i).
\]
We have \(0<X<1/q,\ \gamma\ge k,\ Y>0\). The equations give
\[
 B^Tv=\gamma\mathbf1-t e_i,\quad
 \gamma^2=1+qhm+2qXt,\quad Q(v)=m(1+qhm),\quad
 qY=\gamma-X-t.
\]
In particular \(Y\le(k-X)/q\), since \((\gamma-k)(\gamma+k-2qX)\ge0\) gives \(t\ge\gamma-k\). Proper validity in either direction implies that every nonzero nonnegative input on a proper induced set has some row score at most its mass. Otherwise division by the least score gives a cover of mass \(P<1\), with \(hQ\le qP^2-2P<h\). Applying this to the reverse of \(I\) and excluding triangles gives \(f\ge f_0=(\gamma-Y)/q\).

Write
\[
 u_a=v(I_a\cap I),\quad
 W=\sum_{a\in H}v_a u_a,\quad
 G_0=\gamma-qX,\quad
 \rho=(2q^2-2q+1)/q^3 .
\]
The following holds for **every** size and internal structure of \(I\).
\[
 \boxed{\quad 2qW+h\left[G_0^2-(G_0-q\sqrt{2W})_+^2\right]
              \ \ge\ \rho qY/k.\quad}                             \tag{49E}
\]
In particular \(2qW+2hqG_0\sqrt{2W}\ge\rho qY/k\). This excludes escape carried by arbitrarily light destinations at fixed \(q,Y>0,G_0\), even when the maximum incoming contact is large.

**Proof.** The cost calculation (E2) of A47 before its final proper restriction gives
\[
 h[Q_H(v_H)-G_0^2]\le -\rho qY/k+2qW-2qX(f-f_0).
\]
For \(\lambda\ge0\) discard also the destinations \(T_\lambda=\{a\in H:u_a>\lambda\}\). Every retained reverse score is at least \(G_0-q(\lambda+v(T_\lambda))\), since the loss from \(i\) is at most \(qX\). Cost decreases weakly on discarding coordinates, so proper validity gives a lower bound on \(Q_H\) of the squared positive part of this threshold. The same bound holds when all of \(H\) is discarded, since
\[
 v(H)\ge f_0+(1+t-X)/q=G_0/q+(1+t-Y+kX)/q>G_0/q .
\]
Now \(d=\min_{\lambda\ge0}(\lambda+v(T_\lambda))\) is attained at zero or a contact value. Integrating \(v(T_\lambda)\ge(d-\lambda)_+\) gives \(W\ge d^2/2\), proving (49E). The actual \(d\) and the term \(2qX(f-f_0)\) can both be retained.

**PROVED · The other direction.** Forward deletion of \(\{i\}\cup C\) tests a different set of arcs. Write \(U=I\cup F_i,\ P=z(U)=Y-hX/q,\ W_+=\sum_{a\in U}z_a z(O_a\cap C)\). Then
\[
 \boxed{\qquad
 2qk W_+\ge \min\{(1-qX-P)_+,\,kP\}^2 .\qquad}                    \tag{49F}
\]
Indeed discard additionally \(T=\{a\in U:z(O_a\cap C)>\lambda\}\). On a nonempty remainder the least score is at least \(1-qX-q\lambda-qz(T)\), while the remaining mass is \(P-z(T)\). Thus \(kz(T)\ge1-qX-P-q\lambda\). Allowing the empty remainder replaces the constant \(1-qX-P\) by its minimum with \(kP\). Integration gives (49F). The stronger cost test uses the exact identity
\[
 h Q_U(z_U)=qP^2-2P+2q[Xz(I)+W_+]
\]
and the squared positive part of the same threshold on every nonempty remainder.

Even when the right side of (49F) vanishes, the reverse law forces these same arcs into \(C\). Indeed some \(a\in C\) has internal reverse score at most \(v(C)\), hence
\[
 qv(I_a\cap U)\ge\gamma-qX-v(C)
 \ge \gamma-k+h\delta+k(1/q-X)+kY/q>0 .                          \tag{49G}
\]
Here \(v(C)=Z+hm-X-Y-f\), and the second step uses \(f\ge f_0\). In particular, if the exits from \(I\) avoid \(C\), then \(F_i\to C\) must carry this contact. The tests (49E) and (49F) apply simultaneously.

### 4.2 PROVED · Concentration on the predecessors and the two-predecessor alternative

Take any vector \(0\le r\le v|_I\), extended by zero, with \(R=\sum r>0\). Delete \(i\) in reverse and reduce \(v\) by \(r\), erasing any resulting zeros. Set
\[
 M_r=\max_{a\ne i:\ v_a>r_a}\left(X A_{ia}+r(I_a)+r_a/q\right),
 \qquad G_r=\gamma-qM_r\ge0 .
\]
The maximum includes every member of \(C\), so \(M_r\ge X\). Define the quantity
\[
 D=2\gamma X+hk^2 X^2-2XY
       +h\delta\left[G_0^2-qhX^2\right].
\]
Then
\[
 \boxed{\quad h(G_0^2-G_r^2)+2hq^2mX(Y-R)
           +h(1+t/(qR))Q(r)\ \ge\ D+2qX(f-f_0).\quad}           \tag{49H}
\]
This prices the partial deletion by a reverse repair in exactly its own direction.

**Proof.** The input \(v+tr/(qR)\) covers in reverse at threshold \(\gamma\), since the entire added mass lies on predecessors. Global minimality gives
\[
 2r^TLv\ge 2q^2mXR-\frac{t}{qR}Q(r)
\]
by expanding the cost against \(m\gamma^2\). The reduced input on the proper set has cost at least \(G_r^2\). Its cost is exactly
\[
 m(1+qhm)-X^2-2qXf/h-2r^TLv+Q(r)
\]
since there is no gap between \(i\) and \(I\). Substitute the repair bound, use \(\gamma^2=1+qhm+2qXt,\ t=\gamma-X-qY\), and collect terms. This gives (49H) without a bound on the price or the repair cost.

**PROVED · Structural consequence.** Let \(l=|I|\ge2,\ \alpha=1-2/(ql)\). If
\[
                      Y\le 2X/\alpha,                            \tag{49I}
\]
then some \(a\in H\) has \(X A_{ia}+v(I_a\cap I)>X\). Indeed take \(r=v|_I\). For \(S=\sum_I v_j^2,\ T=\sum_{j\in I}v_j v(O_j\cap I)\), the last term on the left of (49H) is
\[
 (\gamma-X)\left(Y-\frac{2(S+qT)}{qY}\right)
       \le \alpha(\gamma-X)Y.
\]
Now \(G_0^2-qhX^2>0\) since \(G_0\ge h\) and \(X<1/q\). The difference \(D-\alpha(\gamma-X)Y\) decreases in \(Y\) at fixed \(X,\gamma,\delta\). At \(Y=2X/\alpha\) it equals
\[
 X^2\left(hk^2-2(2-\alpha)/\alpha\right)
            +h\delta(G_0^2-qhX^2)>0
\]
since \(hk^2\ge4,\ \alpha\ge2/3\). Hence \(G_r<G_0\).

For **two predecessors**, either there is a common exit of \(i\) and some predecessor, or the following three conditions all hold.

* The two predecessors are independent.
* Each has a path to the other of length at most \(q-1\) starting with an exit into \(F_i\).
* At least one has \(v_j>X\).

For the first two claims use saturation and [A39 (7)–(8)](dag_turn39_trackA.md). In particular two distinct tight rows cannot have nested exit sets. If one predecessor \(j\) receives from the other \(b\), it must have an exit \(a\ne i\) since \(\{i\}\subseteq O_b\). Under the stated avoidance \(a\in F_i\). Saturation gives a path from \(a\) to \(i\) of length at most \(q-1\). Its last predecessor cannot be \(j\), by girth, and cannot be \(b\), since \(b\to j\to a\) would close a cycle of length at most \(q\). Thus the two are independent. Each now has an exit other than \(i\) for the same containment reason, and the same path argument forces the other predecessor at the penultimate step. No destination in \(F_i\) can receive from both, since \(I_i\subseteq I_a\) would force \(i\to a\) by saturation. Finally if both \(v_j\le X\), then (49I) holds but all the contacts on \(H\) are at most \(X\), a contradiction.

**OPEN.** The alternative still allows a heavy predecessor, and shared exits into \(C\) need not be common to the entire predecessor set. These estimates do not resolve all two-predecessor cases or establish a covering-to-game implication.

### 4.3 PROVED · Full independent rate boxes on arbitrarily large prime supports

At \(q=3\), use any of the following binary quotients, in **either orientation**. The 20-position quotient is [A45 §7.4](dag_turn45_trackA.md), the other masks are in [A39's fixtures](dag_turn39_trackA_lab.py). The node counts below include the roots and the terminal Farkas certificates.

| Quotient | Positions permitting nonsingleton blocks | Forward nodes | Reverse nodes |
|---|---|---:|---:|
| Collective 20 | All | 11 | 11 |
| Mirror14 | All | 1 | 1 |
| Relax14 | All | 11 | 17 |

At each position take any legal internal graph admitting probabilities \(\sigma,\pi\) with
\[
              B_{\rm int}^T\sigma\le\mathbf1,\qquad
              B_{\rm int}\pi\le\mathbf1,\qquad
              L_{\rm int}\pi\ge\mathbf1 .
\]
A common two-sided packing suffices by taking \(\sigma=\pi\), since \(L_{\rm int}\pi=3\mathbf1-B_{\rm int}\pi-B_{\rm int}^T\pi\). For the opposite orientation use the internal tests in that orientation. Use complete quotient joins as the upper support. Every individual rate, internal or external, can vary independently in **\([0,1]\)**. Throughout these boxes there is no positive-input local minimum of the forward covering cost below one, with any slack set. This includes any partial joins. In particular no positive complementary barrier of the type in A47 §4.2 occurs there.

**Proof.** On the rate graph write \(B',L'\) for the matrices. A positive local minimum at threshold one has multipliers \(\mu\ge0\) with
\[
 s=B'z-\mathbf1\ge0,\qquad B'^T\mu=L'z,\qquad
 \mu^Ts=0,\qquad \sum\mu=Q'(z)<1 .
\]
These follow by separating the feasible first variations, then pairing with \(z\). Thus
\[
 B'^T(z+\mu)=(3\sum z-1)\mathbf1-s.
\]
The important equality is on every positively priced row, **even if its upper-support forward row has large slack**.

Now use \(B,L\) on the binary quotient, and \(x,y\) for the block totals of \(z,\mu\). The following system is necessary:
\[
 \begin{gathered}
 x,y\ge0,\qquad d=1-\sum y>0,\qquad
 S=Bx-\mathbf1\ge0,\qquad G=B^Ty-Lx\ge0,\\
 T_j=[B^T(x+y)]_j-(3\sum x-1)+2x_j+y_j/2,\qquad
                     y_j=0\quad\text{or}\quad T_j\ge0 .          \tag{49J}
 \end{gathered}
\]
To prove \(S,G\ge0\), first increase the rates to their upper support, which increases forward scores and \(B'^T\mu-L'z\) entrywise. Average the forward rows within a block by \(\sigma\), and the stationarity rows by \(\pi\). Both internal \(B\)-terms are bounded above by their corresponding totals, and the internal \(L\)-term is bounded below by its total. The exterior terms are constant within the block.

When \(y_j>0\), average the actual reverse scores on \(z+\mu\) over the block with its own normalized price vector \(\mu^{(j)}/y_j\). The average is precisely \(3\sum x-1\). The internal input contribution is at most \(3x_j\), while orientation gives the sharper bound
\[
 (\mu^{(j)})^TB_{\rm int}^T\mu^{(j)}
 \le \|\mu^{(j)}\|^2+\tfrac32(y_j^2-\|\mu^{(j)}\|^2)\le \tfrac32 y_j^2
\]
by counting each unordered pair at most once. The exterior contribution is bounded by the complete joins. This proves the disjunction. No positivity of the individual components of the averaging laws is required.

**PROVED · Exact finite certificate.** Homogenize with threshold \(b\) and put \(w=(b,x,y)\ge0\). Let \(P w\ge0,\ E w=0\) collect the two row tests and the branch decisions. Each terminal certificate consists of \(D_*>0,\lambda\ge0,\eta\) integral with
\[
              \lambda^TP+\eta^TE+D_*d^T\le0
\]
coefficientwise, writing \(d^Tw=b-\sum y\). Otherwise the lab reconstructs an integer \(w\) with \(b>0,d^Tw>0\), then splits on a violated disjunction maximizing \(-y_jT_j\). It adds \(y_j=0\) on one branch and \(T_j\ge0\) on the other. The six trees above close by these integer checks. For a fixed singleton one can even omit \(2x_j+y_j/2\) and use \(T_j=G_j-S_j\), which explains the extra strength over merely using \(G\ge0\) at the upper support. No enumeration of fractional rates is involved.

**PROVED · Prime scope.** For example on the collective quotient replace 0 and 1 by equal intervals of order \(3r+1\) with steps \(1,\ldots,r\), \(r\ge1\), and delete a perfect matching in \(0\to1\). Uniform internal laws work. Strong connectivity persists even after deleting the entire join at the quotient level. For primeness close any pair of distinct positions by adjoining positions distinguishing two already present, ignoring the ambiguous incidences between 0 and 1. Every pair closes to all 20, as checked in the lab. Each new position must lie wholly in any module meeting the two initial positions. The initial positions are then forced in full by their mixed incidences away from the ambiguous pair. Within one expanded position any two vertices are distinguished by the other block. This gives strong prime supports of unbounded order. The full independent boxes on them follow from the quotient argument.

**BARRIER.** Zero input coordinates can introduce extra stationarity multipliers. A small deficient support sitting inside a larger graph need not pass the test on the larger quotient. The conclusion excludes positive complementary minima and does not assert hereditary covering validity on arbitrary interiors. **OPEN** whether any oriented fractional support realizes the full barrier.

### 4.4 PROVED · Predecessor prices for half-contact apexes

Here \(q=3,\ C=O_i\) is an induced directed cycle of length \(n=4\) or 5, \(I_*=I_i,\ D=F_i\), and \(b_f=|C\cap I_f|\le2\) for \(f\in D\). The goal is [A45 (A1)](dag_turn45_trackA.md), a nonzero nonnegative pair \(x,z\), of totals \(X,Z\), with
\[
 x_j+x(I_j)+2z(O_j)\le X,\qquad z_j+2x(I_j)+z(O_j)\le Z,\qquad
 B[D]z_D\le z(D)\mathbf1 .                                      \tag{A1}
\]
The first two inequalities exclude a strict game by the pairing in A45 §6. Triangle exclusion gives \(C\nrightarrow I_*\).

**PROVED · No packing hypothesis for a pentagon class.** On a pentagon suppose no two-parent exterior vertex sends to \(I_*\). All other legal contacts, in particular every \(I_*\to D\) arc, are free. Choose a probability \(\alpha\) on \(I_*\) with \(\alpha(O_j)\le1/2\) on \(I_*\). Such a law exists on any nonempty oriented set by minimax, since for any row probability \(\pi\) the minimum entry of \(\pi^TA\) is at most \(\pi^TA\pi\le1/2\). Take \(x_C=\mathbf1,\ x_i=1,\ z_i=2,\ z_{I_*}=2\alpha\), zero elsewhere. If \(I_*\) is empty put all four units at \(i\). The totals are \(6,4\). On \(I_*\) the first load is at most \(2(2+1)=6\), and the second at most the entire price. At \(D\) the first is at most \(\max(2,1+4)\), and the second at most \(\max(4,2+2)\). Cycle loads are \(3,4\), and the apex loads are at most \(1,4\). Here \(z(D)=0\).

**PROVED · An extension including (E3).** Let \(\beta\) be a probability on \(D\), extended by zero, with \(B[D]\beta\le\mathbf1,\ \max_{j\in C}\beta(O_j)\le2/n\). Write
\[
 u=\max_{f\in D}(\beta_f+\beta(O_f)),\quad a_j=\beta(O_j)\quad(j\in I_*),
 \quad b=n(n-2)/4,\quad d=(6-n)/4+bu/2,
\]
\[
 X=n+d,\quad e=4+bu-b,\quad c=(X/2-e)/b .
\]
Instead of imposing \(a_j\le c\), which is (E3), choose \(0\le p\le e\) and nonnegative predecessor prices \(w\) of total \(p\), extended by zero. The following linear inequalities suffice:
\[
 \begin{aligned}
 b(a_j-c)&\le p-w(O_j) &&(j\in I_*),\\
 w(O_f)&\le (X-b_f)/2-b\beta(O_f) &&(f\in D),\\
 w(O_f)&\le 4-2b_f+b[u-\beta_f-\beta(O_f)] &&(f\in D).
 \end{aligned}                                                   \tag{49K}
\]
Thus even two-parent vertices may send to priced predecessors if their own local exterior loads leave room. One can optimize \(\beta,w,p,u\) together, using \(u\) as a variable upper bound instead of the maximum. All constraints remain linear.

**Proof.** Use
\(x_C=\mathbf1,\ x_i=d,\ z_i=e-p,\ z_D=b\beta,\ z_{I_*}=w\),
with all other entries zero. Then \(Z=4+bu\). The apex loads are \(d,e-p\). On \(C\) the loads are at most \(2+d+4b/n=X,\ 2+2d+2b/n=Z\). On \(I_*\) the second load is at most \(Z\), and the first inequality of (49K) bounds the first load. The two exterior rows are precisely the last two inequalities. Exterior packing is unchanged. With \(p=0\) the exterior rows are automatic since \(2+2b/3\le X\), and \(4c+3u=4+(3n-26)/(2b)\).

**PROVED · A structural test without solving (49K).** Suppose \(J_*\subseteq I_*\) is nonempty and receives no arcs from the two-parent sites in \(D\). For any
\[
        0\le p\le\min\{e,2,(X-1)/2-b/3\}
\]
allow \(a_j\le c+p/(2b)\) on \(J_*\), keeping \(a_j\le c\) elsewhere. Indeed take \(w=p\alpha\) for the minimax law on \(J_*\). On \(J_*\), \(p-w(O_j)\ge p/2\). Off it the same difference is nonnegative. Any exterior vertex seeing \(w\) has at most one cycle parent, so \(w(O_f)\le p\) and \(\beta(O_f)\le1/3\) suffice for both rows. For example every predecessor hitting at least \(n-1\) cycle vertices may be included in \(J_*\) by triangle exclusion.

**PROVED · Strict improvement for both lengths, with no choice of law satisfying (E3).** Let \(r\ge1,\ t=20r,\ N=3t+1\). In \(D\) use the interval \(E\) on \(0,\ldots,3t\) with steps \(1,\ldots,t\), and denote its last site by \(f\). Give site \(j<f\) cycle parents \(j,j+1\) modulo \(n\), and \(f\) none. Add any nonempty legal block \(U\) to \(D\), giving its sites any cycle parent sets of size at most two. Add all joins
\[
                \{t,\ldots,3t-1\}\longrightarrow U\longrightarrow f .
\]
Use the seven-site interval of steps 1 and 2 for \(I_*\). Each predecessor sends to \(i\), all of \(C\), and the first \(\ell\) sites of \(E\), where \(\ell=5r\) for a square and \(25r\) for a pentagon. Send \(f\) to all of \(I_*\), and take no other joins besides the apex and cycle arcs. Both \(D\) and the full graph are strong. In \(D\) the exits of \(f\) in \(E\) miss the senders to \(U\), precluding a mixed triangle. A triangle using \(f\to I_*\) would require a cycle parent of \(f\) or a direct hit on \(f\) from the first \(\ell\) sites, impossible since \(\ell-1+t<3t\). The other interblock arcs create no triangle.

Summing the packing on \(E\) gives \(N\beta(E)+6t\beta(U)\le N\), forcing \(\beta(U)=0\). Equality holds at every row of \(E\), whose \(B\) is invertible modulo three. Hence the only possible law is uniform on \(E\), which indeed packs throughout \(D\). Each cycle vertex sees \(2(N-1)/(nN)\) of this law. Here \(u=(t+1)/N,\ a_j=\ell/N\), and for both choices
\[
 c<\ell/N\le c+1/(2b),\qquad
             1\le\min\{e,2,(X-1)/2-b/3\}.
\]
These follow by clearing \(N\) and expanding in \(r-1\), as checked in the lab. Thus (E3) fails for every packing law, while \(p=1,\ J_*=I_*\) works. The examples allow nonuniform internal degrees, cross-signature arcs, both directions of contact between the predecessor and exterior sets, and an exterior consisting of just one strongly connected component.

**OPEN.** The construction need not supply a suitable \(\beta\) or predecessor transfer on a general half-contact graph. It gives no counterexample to unrestricted (A1).
## 5. PROVED / OPEN · Reproduction and scope

Run from this directory with assertions enabled.

~~~bash
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn49_trackA_lab.py
~~~

**PROVED · Verification.** The lab checks (49.8) on every admissible marked pattern using the included integer factors, the algebra of the estimates, the landing and matching obstructions, the shipment rules and selector budgets, the translated dual, the 189-vertex strict point and its batch exclusion, the substitution and rate certificates, and the exterior transfers. It imports read-only graph and linear algebra helpers from the earlier local labs. Where a numerical solver proposes a primal or dual, acceptance requires integer or rational verification of the original relations. A failed reconstruction is an error. The rate trees are exact disjunction proofs for continua of inputs. The finite shipment and exterior examples only check instances of the analytic constructions. The probability estimates in §1 are proofs over arbitrary sample sizes, with no inference from a simulated graphon.

**OPEN · Logical boundaries.** A decay estimate on Branch 1 does not exclude every positive finite excess. Failure of a projection or of a single fiber inequality does not establish a negative radius or global packing result. An originally feasible face can disappear under simultaneous conditioning. Finally the reverse-deletion tests require the stated minimum and the rate boxes concern positive input. No conclusion for all legal supports follows from the three quotient computations alone.

