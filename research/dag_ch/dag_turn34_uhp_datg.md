# Turn 34 · Relay cuts, tight neighborhoods and the two signed games

**OPEN · Whole-plane CH.** Neither first-order branch is eliminated. There is no claimed counterexample to CH, the threshold inequality or relay repayment. The direct-payment refutation in [Turn 32](dag_turn32_uhp_datg.md) stands.

**PROVED · Main results.** A local-sink cut at three passes if one selector cycle has loss at most one quarter of its minimum mass, independently of period. There are separate criteria for arbitrary weak paths and for total terminal mass. A saturated outregular class satisfies CH at three and has interval rigidity at equality under the reverse hypothesis and primeness. This includes the degree-five rigidity question. A deepest outregular threshold failure has a strictly positive quantitative clipping requirement. A zero inverse diagonal in Branch 1 forces strict feasibility of [Track A's game](dag_turn31_trackA.md) in both directions.

**KILLED / BARRIER.** The two earlier deletion tests together do not imply the new two-variable one as algebraic conditions on heavy pairs. The separating example violates path separation. Also, on the ordinary stationary face, the basic price corrections are precisely tests of copositivity at their endpoints. Pairing them alone cannot add a contradiction there.

All numbering below is local. T29 and T32 mean [Turn 29](dag_turn29_uhp_datg.md) and [Turn 32](dag_turn32_uhp_datg.md). The [lab](dag_turn34_uhp_datg_lab.py) uses integer and rational arithmetic. Its search scopes are specified in §6.

## 1. PROVED · Relay through weak vertices

Throughout this section \(A\) is tail-row adjacency of a loopless oriented graph without directed triangles. Rates satisfy \(0\le L\le I/3+A,\ Lp=\mathbf1/3,\ p>0,\ P=\sum p\). Take actual positive off-diagonal support for neighborhoods \(O_i,I_i\) and gaps \(F_i\). For a set \(X\) write \(p_X\) for its zero-extended restriction, \(s=p(X)\), \(T_i=O_i\cap X,\ E_i=O_i\setminus X\). The relay inequality is
\[
 C(X)=\sum_{i\in X}p_i w_i\ge0,\qquad
 w_i=P-1/3-(L^Tp)_i-(Lp_X)_i .
\]
It adds the signed budgets \(p_i(P-2/3-(L^Tp)_i)\) to the capacity leaving \(X\), with arc capacities \(p_i L_{ij}p_j\). Nonnegativity on all cuts is equivalent to routing the debts to the positive budgets by ordinary flow duality. None of the three sufficient conditions below requires \(P\ge1\) or smaller-order CH.

Use \(D=I/3+A-L,\ \delta_i=(Dp)_i,\ \delta_i^X=(Dp_X)_i,\ \epsilon_i=(D^Tp)_i\) with \(A\) restricted to the support. Direct expansion gives
\[
 w_i=p(F_i)-p(T_i)+\delta_i+\delta_i^X+\epsilon_i .
\]
For a local-sink cut every nonempty \(T_i\), \(i\in X\), has a sink \(j=\sigma i\) in its induced graph. A terminal has \(T_i=\varnothing\). For **any** \(j\in T_i\),
\[
\begin{split}
 3w_i &=p_i-p_j+3Q_{ij}-3p(T_i\cap T_j),\\
 Q_{ij}&=p((F_i\cap X)\setminus O_j)+c_{ij}+\delta_j+\delta_i^X+\epsilon_i,\\
 c_{ij}&=p(E_i)+p(F_i\setminus X)-p(E_j)\ge0 .                     \tag{1}
\end{split}
\]
Indeed \(O_j\) misses \(I_i\) and \(i\). Subtract the row equations \(p(O_i)=(1-p_i)/3+\delta_i\) at the two vertices. For a selector the intersection term vanishes. Write \(Q_i=Q_{i,\sigma i}\). Also
\[
 -3w_i\le\min(p_j-p_i,1-2p_j-2p_i)\le1/3                         \tag{2}
\]
on selected rows, using \(\delta_i^X\ge p_j-(1-p_i)/3\). A terminal has \(w_i\ge0\). Throughout a putative negative cut,
\[
 C(X)=s(P-1)+2\!\sum_{X\to X^c}p_i L_{ij}p_j-\!\sum_{X^c\to X}p_i L_{ij}p_j
 \ \ge s(s-1)+(s-1/3)(P-s),
\]
so \(s<1\). Every vertex in it has an exit. Otherwise the diagonal cap forces \(p_i\ge1\). Some row in \(O_i\) spends at most \(p(O_i)/2\) internally, by averaging the internal rates with the vertex masses and counting each pair at most once. Its remaining exits lie in \(F_i\). Consequently
\[
 p(F_i)\ge(1+p_i)/6-\delta_i/2 .                                  \tag{3}
\]

### 1.1. Arbitrary paths and branching at strong heads

**Theorem.** Choose a sink at each unpaid row \(i\) with \(6w_i<p_i\). It suffices that every head receiving at least two such choices has \(w_j\ge1/9\). Thus a negative local-sink cut needs a collision at a weak head for **every** selection. Weak paths of any length, with either sign of their individual margins, and arbitrary cycles are allowed.

**Proof.** Work under \(s<1\), so terminals are paid by (3). For an unpaid fiber \(S=\{i:\sigma i=j\}\), write \(v=p(S)\), \(m_i=p(O_i\cap S)\), \(f_i=p(F_i\cap S)\). As each member points to \(j\),
\[
 f_i+\delta_i^X\le Q_i<p_j/3-p_i/6,\qquad
 m_i\le (1-p_i)/3+\delta_i^X-p_j .
\]
The second inequality uses the rate cap *inside* \(X\). In particular \(p_j<1/2\) by (2) and unpaidness. Put \(d_i=p_i/3+p(I_i\cap S)=v-2p_i/3-m_i-f_i\). Then
\[
 d_i>v-(1-2p_j)/3-p_i/6 .
\]
At a minimum of \(d_i\), if \(I_i\cap S\ne\varnothing\), put \(A_i=I_i\cap S\). By weighted averaging choose \(k\in A_i\) with \(p_k/3+p(I_k\cap A_i)\le p(A_i)/2\). Its other predecessors in \(S\) are gaps of \(i\) by triangle exclusion. Thus
\(d_i\le(d_i-p_i/3)/2+f_i\), whence \(d_i<2p_j/3-2p_i/3\) and \(v<1/3\). If the predecessor set is empty, \(v<1/3-2p_j/3+p_i/2\). Completing the square gives in either case
\[
 v-\frac{\sum_{i\in S}p_i^2}{2p_j}<1/3.                            \tag{4}
\]
For a fiber restricted to **negative** rows the stronger \(v<1/3\) always holds. In the empty-predecessor case use \(p_i<p_j,\ Q_i<(p_j-p_i)/3\), giving \(d_i>v-(1-2p_j)/3\).

Every head with \(w_j\ge1/9\) receiving choices is paid since \(p_j<1/2\). With the stated branching rule the unpaid rows form disjoint cycles or paths ending at paid heads. Cycles pay by (5) below. For a path whose last unpaid row is \(i\to j\), telescope \(2u(u-v)=u^2-v^2+(u-v)^2\) along the earlier steps. Its contribution to \(3C\) is at least \(p_i^2/2-p_i p_j\). One incoming path costs at most \(p_j^2/2\), covered by paidness. Several cost less than \(p_j/3\) together by (4), covered by the strong margin. Each budget is used once. \(\square\)

### 1.2. One total terminal-mass test

**Theorem.** If the terminals have total mass
\[
 p_0\ \ge\ (4\sqrt3-5)/23 ,
\]
the entire cut passes, even with arbitrary weak branching and separate cyclic components.

**Proof.** Abbreviate \(p_0\) by \(b\), put \(t=\max_{r\ {\rm terminal}}p_r,\ u=\sum_r p_r^2/b,\ H=(1+u)/6\). Prioritize a terminal successor whenever possible. Call rows with such a successor children. Let \(G\) be the mass of all remaining nonterminal rows. These are gaps of every terminal. By (3) the terminals contribute at least \(3b\max(G,H)\) to \(3C\). The negative children assigned to \(r\) have mass \(v_r<1/3\) by the negative-fiber argument. Their total charge is at most \(bv\), with \(v=\sum_r p_r v_r/b\le1/3\) at most their actual total mass.

Let \(M=\max(b,\min(1/3,\max_{\rm children}p_i))\), with empty maximum zero. A remaining row choosing another remaining row counts all terminal mass in \(Q_i\), so its debt rate in \(3C\) is at most \(1/3-3b\le b\) by (2) with that additional term retained. A choice of a child costs at most \(M\) per mass. If \(M=b\), this proves \(3C\ge b(2H-1/3)\ge0\). Otherwise a child of mass at least \(M\) contributes at least \(M(M-t)\), and \(G\le1-b-M-v\). Thus
\[
 3C\ge3b\max(G,H)-bv+M(M-t)-MG .
\]
For \(M\le3b\), minimize in \(G\) at \(H\) and complete the square in \(M\). This gives
\[
 b(3H-1/3)-(t+H)^2/4
 \ \ge\ b/6+t^2/2-(t+(1+b)/6)^2/4 .
\]
Here \(t^2/b\le u\le b\). The last minimum over \(0\le t\le b\) is at \(\min(b,(1+b)/6)\). It equals \((23b^2+10b-1)/144\) for \(b\le1/5\) and \(b/6-(1+b)^2/72>0\) for \(1/5\le b<1\). For \(M\ge3b\), use \(G\le1-b-M-v,\ t\le b,\ M\le1/3\le4b\). The lower bound becomes \(5b/3-3b^2-(2/3+3b)M+2M^2\), increasing from \(6b^2-b/3>0\) at \(M=3b\). \(\square\)


### 1.3. A cycle with loss up to one quarter of its smallest mass

**Theorem.** For a selector cycle \(C\) of length \(l\), set \(a=\min_C p_i,\ R=\max_C p_i-a,\ \xi=\sum_C w_i\). Then
\[
 \xi=\sum_C Q_i,\qquad
 \sum_C p_i w_i=\tfrac16\sum_C(p_i-p_{\sigma i})^2+\sum_C p_i Q_i
                 \ge 2R^2/(3l)+a\xi .                            \tag{5}
\]
If **one** such cycle has \(\boxed{\xi\le a/4}\), then \(C(X)\ge0\). This removes the period restriction and includes losses above \(a/21\).

**Proof.** Equation (5) follows from (1) and total variation at least \(2R\). Assume a negative cut. We give the structural reduction explicitly because the permissible losses have changed.

**Cycle structure.** On cycle labels alone, every gap of a row is a successor of its selected row. Missing one would cost at least \(a\) in (1). The converse is automatic. For the cycle adjacency \(A_C\) and selector shift \(S\) this says \(F_C=SA_C\). Symmetry gives \(A_C^T=SA_CS\), hence \(A_C+SA_C+SA_CS=J-I\). In a Fourier basis of \(S\), an off-diagonal entry would need \(1+u+uv=0\) for distinct unit eigenvalues \(u,v\). The three summands must be the cube roots of unity, forcing \(u=v\). Thus \(S\) commutes with \(A_C\), and \((I+S+S^2)A_C=J-I\). Summing a column gives \(l=3d+1\). Down the column of row zero in selector order the ones are at \(3,6,\ldots,3d\) by the recurrence. In ordinary order the arcs have steps \(1,\ldots,d\) and \(S\) advances by \(d\).

At each cycle row mark an off-cycle label by \(+\) if it receives there, \(-\) if it sends there, and a gap otherwise. Split \(\xi=\xi_E+\xi_I+\xi_D\) into the sums in (1) of \(c_{i,\sigma i}\), the first gap term and the three rate errors. The first sum counts exterior gaps with multiplicity. Call exterior labels with any gap bad, and internal off-cycle labels bad when a gap is not followed in selector order by a plus. Their respective masses are at most \(\xi_E,\xi_I\). Write \(B_0\) for the bad internal mass. Internal pluses are nonconsecutive in selector order by the sink rule. A minus cannot precede a plus there by triangle exclusion. Thus a good exterior label has constant sign, and good internal words consist of gap-plus tokens and single minuses.

In ordinary order a minus forbids pluses there and at the next \(d\) positions. The remaining \(2d\) positions split into pairs at distance \(d\). Hence an internal label with a minus has at most \(d\) pluses. For a nonempty plus set \(U\) with a minus, \(U-[0,d]\) consists of pluses and gaps and has at least \(|U|+d\) members. Each offset grows the set by at least one until full, and the minus prevents fullness. A good mixed internal word therefore has exactly \(d\) pluses in a single run, since two runs would grow by at least two immediately. It receives from \([b-d,b-1]\) and sends to \([b,b+d]\) for some \(b\). A good internal word without a minus alternates.

The union of alternating internal and all-plus exterior labels sends only to itself or bad labels. Indeed a target cannot send at a plus site of the source. The \(d\) two-site tokens of a good mixed target cover at most \(d\) of the alternating source's \(l/2\) nonconsecutive pluses. If this union has mass \(z>0\), averaging its rows gives \(1/3\le z/2+\xi\). Yet the average full-cap cycle row is at most \(1/3+\xi/l\) and at least \(p(C)/3+z/2\), impossible since \(p(C)\ge la\) and \(\xi\le a/4\). Similarly an internal label with more than \(d\) pluses must have no minus and can send only to bad labels, insufficient for its row. Every exterior label with pluses has at least \(d\) gaps and at most \(2d\) pluses. With a minus use the same growth estimate. Without a minus, more than \(2d\) pluses allow only bad targets.

Write \(m=p(X\setminus C)\), \(E_i^*=p(E_i)\) on the cycle. Summing the cycle rows now gives
\[
 \sum_C E_i^*\le2\xi_E,\qquad l/3\le(l/3)p(C)+dm+2\xi_E,\qquad m<6\xi_E. \tag{6}
\]
The strict inequality uses \(s<1\) and excludes zero loss.

**Grouping the mixed words.** Let \(G_b\) consist of the good mixed labels described by \(b\) above and \(t_b=p(G_b)\). Set \(k=\sigma b\). For \(z\in G_b\), use the arc \(z\to k\) in (1), whether or not \(k\) is its chosen sink. Any common internal successor is bad. It cannot be on the cycle. A good mixed target receiving from \(k=b+d\) would start its minus segment between \(b+d+1\) and \(b+2d\), and so send to \(b+2d+1=b-d\bmod l\), closing a triangle through \(z\). Good all-minus labels cannot receive there.

Every missed member of \(T_b\) is a gap of \(z\) outside \(T_k\). No member of \(G_b\) is in \(T_b\) or \(T_k\). In \(\delta_z^X\ge p_z/3+p(T_z)-1/3\) count \(b\), the hit members of \(T_b\) and the successors in \(G_b\). Count the missed members and the gaps in \(G_b\) in \(Q_{zk}\). Since \(p(T_b)=(1-p_b)/3+\delta_b-E_b^*\), this gives
\[
 3w_z\ge 2p_z+2p_b-p_k-3E_b^*+3\delta_b-3B_0
                   +3p((O_z\cup F_z)\cap G_b).
\]
Weighting and summing counts every distinct pair in the group at least once. With \(W=E^*-\delta_C\) and \(D_*=(S-I)p_C+3W\), where cycle vectors now have length \(l\), we obtain
\[
 3\sum_{z\in G_b}p_z w_z\ \ge\
 t_b[p_b-(D_*)_b-3B_0+3t_b/2].                                  \tag{7}
\]

**Two bounds for the cyclic inverse.** Write \(V_i=p(O_i\cap\{\text{bad internal labels}\})\), \(B_C=I+3A_C\). Then
\(B_C p_C=\mathbf1-3A_Ct-3V-3W\).
On centered vectors \(B_C=(S-I)(S+2I)/(I+S+S^2)\), by the cycle equation. Put \(J_2=(S+2I)^{-1}\). Subtract the mean before inverting, then restore it to get
\[
 D_*=3J_2t+3(2I-S-3J_2)W+3(I-S-3J_2)V+
       \frac{-\sum t+3\sum(V+W)}{l}\mathbf1 .                    \tag{8}
\]
In the series \(J_2=\sum_{r\ge0}(-1/2)^r S^r/2\), collecting coefficients modulo \(l\) cannot increase their positive sum. For \(2I-S-3J_2\) the positive and negative sums in magnitude are \(3/4\) each, and for \(I-S-3J_2\) the positive sum is \(1/4\). The largest coefficient of \(3J_2-3I/2\) is at most \(2/5\), since the largest positive power after the constant starts at \(3/8\) and \(l\ge4\). Use \(0\le V_i\le B_0,\ \sum V_i\le d B_0,\ 0\le E_i^*\le\xi_E,\ 0\le\delta_i\le\xi_D\). In the mean term \(3\sum W\le6\xi_E\). The \(t\)-term after subtracting \(3t/2\) contributes at most \((2/5-1/l)6\xi_E\), including its mean correction. Thus
\[
 (D_*)_b+3B_0-3t_b/2
 \le (12/5+9/4)\xi_E+(9/4)\xi_D+(15/4+3d/l)\xi_I\le19\xi/4.      \tag{9}
\]

We also need
\[
 R\le (23/15)m+(34/5)\xi .                                      \tag{10}
\]
For a unit impulse the centered inverse of \(B_C\) is, up to a constant, \(I+(S-I)^\dagger-J_2\), where the dagger inverts on the centered space and kills constants. In selector coordinates \(-r,\ 0\le r<l\), the last two terms give \(r/l-z_r\) up to a constant, \(z_r=(-1/2)^r/[2(1-(-1/2)^l)]\). Their range lies in \([-8/15,1]\). For odd \(r\), \(8/(15\cdot2^r)\le1/(r+1)\le1-r/l\). Adding the impulse raises the lower bound to \(-2/15\) and keeps the upper bound. The oscillations of the columns of \(B_C^{-1}-I,\ B_C^{-1}\) are therefore at most \(23/15,17/15\).

Approximate each internal plus column with \(k>0\) pluses and \(g\) gaps by a length-\(d\) interval column, with at most \(2(g-k)\) errors. Here \(g-k\) is exactly the number of uncovered gaps, since each plus is preceded by a gap. For \(g\ge2d\) use \(k\le d\). Otherwise there is a minus. In the complement of the plus set, the run lengths \(r_j\) obey \(\sum_j\min(d,r_j)\le g\) by growth under subtraction of \([0,d]\). One run has length at least \(d+1\) because of the minus. All other runs have total length at most \(g-d\). From the first plus after the long run take \(d\) positions. At most \(g-d\) of the \(k\) pluses can lie beyond them, proving the error bound. Zero columns stay zero. Thus we can rewrite the cycle rows as \(\mathbf1-3A_C t'+3y\), with \(t'\ge0,\ \sum t'\le m,\ \|y\|_1\le2\xi_I+2\xi_E+\xi_D\). Use \(3B_C^{-1}A_C=I-B_C^{-1}\) and the two oscillations to get (10).

**Paying the whole cut.** By (7)–(9), the debt rate of each mixed group in \(3C\) is at most \((19\xi/4-a)_+\le a/4\). A good all-minus row sends to the whole cycle. Its chosen sink sends to no cycle label and is therefore bad, costing at most \(B_0\le a/4\) per mass. A bad internal row costs at most \(\max(m,a+R)\) by (1), bounded by \(a+(23/15)m+(34/5)\xi\). With \(v=\xi_E/\xi\), divide total possible off-cycle debt in \(C\) by \(a\xi\). By (6) and \(B_0\le(1-v)\xi\) the ratio is at most
\[
 \frac v2+\left(\frac9{10}+\frac{23v}{30}\right)(1-v)<1
\]
since \(3-11v+23v^2>0\). This contradicts (5). \(\square\)

**OPEN.** A negative local-sink cut must simultaneously have small total terminal mass, weak branching for every selector, and loss greater than \(a/4\) on every selectable cycle. These are necessary conditions. The proof does not bound all trees when those conditions coexist.


## 2. PROVED · Tightness, exceptional arcs and common neighborhoods

Return to binary adjacency, directed girth \(>q\ge3\). Put
\[
 B=I+qA,\quad K=B-J,\quad F=J-I-A-A^T,\quad U=B^{-1},\quad
 p=U\mathbf1,\quad\lambda=U^T\mathbf1,\quad P=\sum p=\sum\lambda .
\]
The inverse exists by reduction modulo \(q\). A positive right probability means \(p>0,\ P=1\). Balanced means also \(p=\lambda\). Saturation means that every missing arc would make a forbidden cycle. Prime means there is no proper nonsingleton set whose members have identical directed incidence to every outsider.

### 2.1. An outregular CH theorem at three

Call an arc \(i\to j\) exceptional if \(U_{ij}=O_i\cap O_j\) is nonempty and sinkless. Use the hypothesis
\[
 \text{on each exceptional arc,}\qquad U_{ij}=O_i\setminus\{j\}.    \tag{11}
\]
**Theorem.** A saturated outregular graph at three satisfying (11) has \(n\ge3d+1\) for outdegree \(d\). At equality it is regular in both directions. If also prime and (11) holds in reverse, it is the interval \(C_{3d+1}^{1,\ldots,d}\). In particular this decides the prime saturated outregular tight question through \(d=5\). A nonempty sinkless induced set has at least four vertices, so at five the exceptional head must dominate the entire remainder. In its common four-set the directed four-cycle has no possible chord.

**Proof.** The cases \(d=0,1\) follow directly from girth and the directed cycle forced at degree one. Put \(c_i=d_i^--d,\ \gamma=1+3d-n,\ E_{ij}=F_j\setminus I_i\). Counting transitive triples by their two ends gives
\[
 nd\gamma+\sum_i c_i^2=\sum_{i\to j}(|U_{ij}|-|E_{ij}|).
\]
Indeed \(|E_{ij}|=n-1-d-d_j^--d_i^-+|I_i\cap I_j|\). A sink \(k\) in \(U_{ij}\) sends only to \((O_j\setminus U_{ij})\sqcup E_{ij}\), since it cannot hit \(i\) or \(I_i\) or \(I_j\). Thus nonexceptional terms are nonpositive, including the empty case. On an exceptional arc no \(y\in F_i\) hits \(j\). Saturation would force \(i\to k\to y\), giving \(y\to j\to k\to y\). Consequently \(E_{ij}=F_i\setminus O_j\), and the term is \(d-|F_i|=\gamma+c_i\). At most one such dominant leaves each tail. If \(\gamma\ge0\),
\[
 nd\gamma+\sum_i c_i^2\le n\gamma+\sum_{c_i>0}c_i .
\]
Integrality and \(\sum c_i=0\) give \(\gamma=0,\ c=0\). At equality every summand is zero.

Here are details of the rigidity step, including the exceptional case. In either orientation, for \(T=O_i\), remove the exceptional dominant if present, and let \(W\) be what remains. For \(j\in W\) select a sink \(k\) in \(O_j\cap W\), holding at \(j\) if this is empty. The removed vertex is never a successor of a member of \(W\). Equality in the preceding count gives
\[
 F_W=S A_W,\qquad O_j\setminus W\subseteq O_k\setminus W
\]
for the selector matrix \(S\). Indeed in the nonempty case \(O_k=(O_j\setminus T)\sqcup E_{ij}\), and in the empty case \(E_{ij}\) is empty.

We recall the elementary structure of this equation. Vertices selecting the same image have equal gap rows, hence form a transitive tournament. If \(u\to v\) are in one fiber, \(u\) cannot be an image. A preimage pointing to \(u\) must be a gap of \(v\) by the sink rule and triangle exclusion, contradicting the equal gap rows. A held preimage is impossible since \(u\) has an exit. Counting shows the images are exactly the last members of the fibers and are permuted by the selector. Their exit rows are gap rows, thus constant on fibers by symmetry. A join between representatives extends completely by equal gaps and triangle exclusion along the arcs into the representatives. A held representative has neither gaps nor exits in the quotient, and no other representative can hit it since its gap column vanishes and the selector is a permutation. Otherwise the cycle calculation in §1.3 gives one interval orbit. A column from a second orbit would sum to one on every consecutive triple of the first, impossible at length \(1\bmod 3\). Thus \(W\) is transitive or is a cyclic interval of transitive tournament cells.

If there is a cyclic \(W\), choose one of minimum size over both directions. Its representative cycle \(C_0\) has a common set of exterior exits \(E\) containing every exit from \(W\), by the selector inclusions. It is nonempty by strong connectivity, which follows from regularity and saturation. Every outsider has uniform incidence to \(C_0\). In fact, if it hits a representative, it lies outside \(E\). Any blocking two-step return from a missed representative must exit through \(E\) on the first step, and therefore works from the hit representative too. This contradicts girth.

For \(z\in E\), the reverse neighborhood \(I_z\) contains \(C_0\). Its possible removed dominant cannot lie on that cycle. The remaining cyclic set has no member outside \(W\). Indeed in a cyclic interval of transitive cells each vertex off a directed cycle sees both an incoming and an outgoing arc to the cycle. The visited distinct cells wind around the interval with gaps at most its step width, so one can use the nearest distinct visited cells to either side. This contradicts uniform incidence for an outsider. By minimality the reverse cyclic set therefore equals \(W\). Every member of \(W\) hits every \(z\in E\). The same saturation argument now gives identical incoming incidence from outsiders throughout \(W\), making it a forbidden module.

Thus every \(O_i\) has a sink. Selecting it gives \(F=SA\) globally since its \(d\) exits lie in the \(d\) gaps. The fiber classification just proved gives a single interval because equal gap rows of two members of a transitive fiber would give different outdegrees there with identical external joins. \(\square\)

### 2.2. A mass test without regularity

Let \(q=3,\ Bp=\mathbf1,\ p>0,\ P=1\). Write \(o_i=p(O_i),\ b_i=p(I_i),\ h_i=b_i-o_i,\ s_j=\sum p_i^j\). Define
\[
 D_{ij}=p_j-p_i+3(p(U_{ij})-p(E_{ij})),\qquad
 D_{\rm arc}=\sum_{i\to j}p_ip_j D_{ij}=3\sum_i p_i h_i^2 .         \tag{12}
\]
For the identity use \(p(E_{ij})=p(F_j)-b_i+p(I_i\cap I_j)\). The two weighted transitive-triple sums cancel. Substitute \(p(F_j)=2o_j-b_j,\ p_i=1-3o_i\). For a sink \(k\) as above \(D_{ij}\le p_k-p_i\), with \(k=j\) allowed in the empty case. For an exceptional dominant the exact value is \(3h_i\) by the same saturation argument.

**PROVED.** If the underlying graph is \(K_4\)-free, \(\max p_i>1/13\). In the balanced case \(\sum p_i^2>1/13\). Thus an outregular positive tight graph of this kind has order below thirteen. In a two-sided unbalanced example the maximum test applies separately to \(p,\lambda\).

Let \(T\) be total triangle mass, each unordered triangle counted once with product weight, and \(G=\sum_i p_i\sum_{u\to v,\ u,v\in F_i}p_up_v\). The underlying graph in \(O_i\) is triangle-free. Its edge mass is at most \(o_i^2/4\). For example, along each edge the two weighted degrees sum to at most \(o_i\), then sum over edges and use Cauchy. Each triangle is transitive, so \(T\le(1-2s_2+s_3)/36\). Counting common neighbors on edges by inclusion-exclusion yields
\[
 3T=\sum p_i(o_i+b_i)^2-(1-s_2)/3+G .
\]
Indeed the union of the two open neighborhoods misses exactly their common gaps. Hence
\[
 1-14s_2+13s_3+36G+12D_{\rm arc}-48\sum p_i^2 h_i\le0.             \tag{13}
\]
For balance use \(s_3\ge s_2^2\). In general complete the square in \(h_i\) using \(\sum p_i h_i=0\), obtaining
\(1-14s_2+16s_2^2-3s_3+36G\le0\).
If \(\max p_i\le1/13\), then \(s_3\le s_2/13\) gives the lower bound \((1-13s_2)(1-16s_2/13)+36G\). Equality in either argument would give uniform mass on thirteen vertices and \(G=0\). The underlying graph would be complete multipartite since each gap set is independent. In the uniform case equality forces \(h_i=0\), so degree eight gives parts of size five, impossible.

## 3. PROVED · Arc imbalance and the finite curvature test

For the remainder take \(h=q-2,\ k=q-1,\ m=qh,\ \alpha=k/h,\ N=n-1,\ v=A^T\mathbf1\). Use
\[
 V(x;b)=\|(b\mathbf1-qAx)_+\|^2+(q/h)x^TFx,\quad
 L=(q/h)F+q^2 A^TA,\quad L_0=L-q^2 vv^T/N .
\]
Here \(L\) denotes a quadratic matrix, separate from §1. Validity means \(V(x;b)\ge b^2\) for \(x,b\ge0\). The least failing orders for validity and for weighted CH (\(Kx>0,\ x\ge0\)) are \(n_V,n_{\rm CH}\). At a first threshold failure all proper induced graphs pass. Capping weights at \(1/q\) preserves affected zero residuals and cannot raise the gap cost, so a minimum at threshold one exists. Deletion makes it positive. With
\[
 y=(\mathbf1-qAx)_+,\quad s=(qAx-\mathbf1)_+,\quad
 Y=\sum y_i=1-\delta,\quad X=\sum x_i,\quad U_s=\sum s_i
\]
stationarity gives \(Fx=hA^Ty,\ V(x;1)=Y<1\). The latter follows by pairing with \(x\). The graph is strong since a proper sink component would supply the full bound on its own. No vertex has empty gap set, since its nonempty exits could then never reach its predecessors without a triangle.

We record a signed fact used below. For \(t\ge0\), translate a signed direction \(z\) by \(\rho x\) to its first nonnegative boundary with \(\rho=\max_i(-z_i/x_i)_+\) when some entry is nonpositive. At threshold \(t+\rho\) upper bound the clipped residual by ordinary squares with slack \(\rho s\). Cancellation gives
\[
 z^TLz-2tqv^Tz+Nt^2\ge\delta(\rho^2+2\rho t).
\]
Taking \(t=0\) with either sign proves \(L\succ0\). Minimizing in \(t\), with a simultaneous sign flip if needed, proves \(L_0\) is PSD on coordinate hyperplanes and positive on mixed signs. If \(S=N-qv^Ta_0<0,\ a_0=qL^{-1}v\), then \(a_0>0\) by the same test. The inequality \(S+(a_0)_i^2/(L^{-1})_{ii}\ge0\) follows by minimizing with coordinate \(i\) erased. The block inverse formula and Cauchy give
\[
 G_*^{-1}\le0,\qquad G_*=\begin{pmatrix}L&-qv\\-qv^T&N\end{pmatrix},
 \qquad -L_0^{-1}\ge0                                             \tag{14}
\]
entrywise, with the last matrix nonsingular.

At \(P=1,\ p,\lambda>0,\ p\ne\lambda\), \(V(p;1)=1\) and the gradient is \(-2\alpha K^Tp\ne0\), with positive residuals. Hence both orientations fail with \(S<0\). In Branch 2, \(n_V<n_{\rm CH}\), this endpoint is saturated. Any safe addition would give a positive weak witness with a strict row. Pairing with a probability \(\eta\) satisfying \(B^T\eta\le\mathbf1\) on the augmented graph forces equality throughout the latter. Its unique solution is strictly positive by reduction modulo \(q\), contradicting the strict row. Such a packing exists by separation at this order.

**New fused tests.** Set \(g=K^Tp=B^T(p-\lambda)\), \(z_i=p_i g_i,\ E=\sum p_i g_i^2\), and
\[
 D_v=\frac{q^2}{(n-2)^2}\sum_i p_i v_i(1-v_i/N).
\]
Then \(E>0,\ \sum z_i=0\), and
\[
 \boxed{\quad
 \max\{\alpha^2 E^2/D_v,\ 2\alpha E(-\min g_i)\}
 \le z^TL_0 z\le
 \sum_i (1+qv_i)p_i g_i^2-2\alpha z^TBz .\quad}                    \tag{15}
\]
At three \(E=3D_{\rm arc}\). Impose (15) in reverse with its own \(g,z,E\) as well. This tests a specified arc statistic with no inverse of a transverse matrix. For example, for uniform \(p\), \(g=q c/n\) with \(c_i=v_i-d\). Write \(V_c=\sum c_i^2\). The two lower tests become
\[
 c^TL_0c\ \ge\ \max\{\alpha^2 q^2 V_c^2/(n^2 D_v),\ 2\alpha q V_c(-\min c_i)\}.
\]
The upper bound in (15) can be sharpened to equality by subtracting the Jensen variance summed over rows and \((v^Tz)^2q^2/N\).

**Proof.** On the centered space put \(\Pi=I-J/n,\ Z=U-p\lambda^T,\ r=p-\lambda,\ W=Z^TL_0Z\). Then \(ZB\Pi=\Pi,\ Z\mathbf1=0\), hence \(W\succ0\) there. For centered \(d\), expansion using
\[
 w^TL_0w=\|Kw\|^2-(\mathbf1^TKw)^2/N-2\alpha w^TKw
\]
at \(w=Zd-tp\) gives \(d^TWd+2\alpha t r^Td\). Erasing coordinate \(i\) uses \(t=z_i'{}^Td\) with \(z_i'=Z[i,:]^T/p_i\). The resulting rank-two PSD condition is
\[
 \alpha(\|u\|\|b_i\|-u^Tb_i)\le1,\qquad
 u=W^{-1/2}r,\quad b_i=W^{-1/2}z_i'.
\]
This follows by taking the least eigenvalue of the symmetric update. Square after moving the inner product to the right and average with \(p_i\). Since \(\sum p_i b_i=0\), for \(D=\sum p_i b_i b_i^T\) we get
\(\alpha^2(\|u\|^2\operatorname{tr}D-u^TDu)\le1\).
The trace on \(u^\perp\) in the centered space is at least \((n-2)^2/\operatorname{tr}(D^{-1})\) by Cauchy. Inverting with \(ZB\Pi=\Pi\) gives
\(\operatorname{tr}(D^{-1})=\operatorname{tr}((\operatorname{diag}p-pp^T)L_0)=(n-2)^2D_v\).
Indeed the inverse of \(Z^T\operatorname{diag}(1/p_i)Z\) there is \(\Pi B(\operatorname{diag}p-pp^T)B^T\Pi\). This proves T32 (14). Now set \(d=\Pi Bz\). Then \(Zd=z,\ r^Td=E,\ z_i'{}^Td=g_i\). Cauchy and the individual erased-coordinate tests give the two lower bounds. Jensen on the stochastic matrix \(B\operatorname{diag}p\) gives the upper bound. \(\square\)

**OPEN.** These directional tests need not force \(E=0\) by scale alone. Equation (11) excludes outregular imbalance in an unrestricted class, and (13) excludes diffuse right laws on \(K_4\)-free graphs. General unbalanced positive tightness remains unresolved.


## 4. PROVED / BARRIER · Packing, slack and reverse depth in Branch 2

Assume \(n_V<n_{\rm CH}\). The packing polytopes consist of nonnegative probabilities \(w,\eta\) satisfying \(Bw\le\mathbf1,\ B^T\eta\le\mathbf1\), respectively. Both are nonempty by separation and reversal of the graph. For \(f=Kx,\ u=x+hy,\ D_s=\delta+U_s\), stationarity gives
\[
 K^Tu+kf=h(\delta\mathbf1+s),\qquad
 -\eta^Tf=x^T(\mathbf1-B^T\eta),\qquad
 kw^Tf=h(\delta+w^Ts)+u^T(\mathbf1-Bw).                            \tag{16}
\]
These follow by inserting \(Fx=hA^Ty,\ qAx=\mathbf1-y+s\). In particular the packing sets are strictly separated.

For \(P\ne1\), let \(H=K^{-1},\ M=I-J/N-\alpha(H+H^T)\). Then \(K^TMK=L_0\). Use \(c(g)=qv^THg/N=\mathbf1^THg+\mathbf1^Tg/N\). The identities
\[
 Mf=s-H^T(\delta\mathbf1+s)-D_s\mathbf1/N,\quad
 f^TMf=\|s\|^2-\delta-D_s^2/N,\quad c(f)=1+D_s/N                  \tag{17}
\]
follow from stationarity and optimization of the ordinary threshold.

### 4.1. Pairing the two corrections and changing the endpoint

Write \(u_-=f_-,\ u_+=f_+\), both nonnegative. For \(d=u_-\) and \(-u_+\) put \(b_d=1+c(d)+\delta/N,\ \rho_i=b_d-1-q(AHd)_i\). Let \(G_d=0\) if \(b_d<0\), and otherwise
\(G_d=\sum_{i:y_i=0}[\rho_i^2-(\rho_i-s_i)_+^2]\).
Then
\[
 2u_-^TMu_+\ge\delta-\|s\|^2+(\delta^2+U_s^2)/N+G_{u_-}+G_{-u_+}. \tag{18}
\]
Thus for zero slack some opposite-sign pair must have \(H_{ij}+H_{ji}<-1/(\alpha N)\). This uses disjoint supports and \(M_{ij}=-1/N-\alpha(H_{ij}+H_{ji})\) off diagonal.

A more general endpoint inequality is valid for **every one-sign \(g\)**, with no sign restriction on \(g-f\). For every \(b\ge0\),
\[
 \boxed{\quad g^TMg+N(b-c(g))^2\ge
              \sum_{i:y_i=0}(q(AHg)_i-b)_+^2 .\quad}                \tag{19}
\]
One may optimize \(b\) separately for \(g=u_+,-u_-\) or any packing endpoint. Between consecutive breakpoints \(q(AHg)_i\) the left minus right is quadratic. If the upper set is \(J_b\), the unconstrained minimizing threshold there is \((Nc(g)-\sum_{J_b}q(AHg)_i)/(N-|J_b|)\) when the denominator is positive. Use endpoints for affine pieces.

**Proof.** No positive violating weight \(z\) has \(Kz\) of one sign. For \(Kz\ge0\) pair with the reverse packing as in §3, obtaining \(Kz=0\) and hence impossibility when \(P\ne1\). For \(Kz=-d\le0,\ Z_0=\sum z\), expand
\[
 V(z;b)-b^2=\|(z+d+(b-Z_0)\mathbf1)_+\|^2-\|z\|^2+
                2z^Td/h+Z_0^2-b^2\ge0 .
\]
Drop \(d\). If \(b\ge Z_0\) expand directly. Otherwise \(t^2-(t-Z_0+b)_+^2\) is convex on \(t\ge0\), zero at zero, hence superadditive.

Join \((x,1,s)\) to \((Hg,b,\sigma)\) by a segment in weights, threshold and added nonnegative slack. Choose \(\sigma\) zero on \(y>0\) and the optimal slack elsewhere. The ordinary excess along it at fraction \(r\) is exactly
\[
 -\delta(1-r)^2-2\delta b\,r(1-r)+r^2 E_{\rm end}.
\]
The cross term follows from stationarity and \(y^T\sigma=0\). A negative endpoint forces a violation along the segment, impossible at a first zero weight by deletion, at zero threshold by nonnegativity, or at a positive endpoint by the sign fact. Expanding \(E_{\rm end}\ge0\) gives (19).

To recover T32 (18), take \(g=f+d\), fixed endpoint slack \(s\), and \(b=1+t\). The endpoint excess is
\(-\delta-2\delta t+d^TMd+N(t-c(d))^2\).
Even for negative endpoint threshold its negativity is impossible when \(d\) has one sign. Indeed \(M\) is copositive as recalled below, so the quadratic along the segment is convex and cannot cross threshold zero with negative excess. Minimize at \(t=c(d)+\delta/N\). For nonnegative \(b\) optimizing slack improves the inequality by \(G_d\). Sum the two tests using (17) to obtain (18).

For completeness, copositivity follows by writing \(z=Hg,\ g\ge0\). Mixed \(z\) or a boundary zero uses the signed test in §3, and positive \(z\) is excluded by packing. If \(z<0\), set \(l=\min g,\ R=\max g\). Then \(-g^Tz\ge lR\) since \(R\le-\sum z\), while \(\|g\|^2-(\sum g)^2/N\ge-2lR\) by Cauchy off a minimum. This proves the needed weak sign. Strictness for nonzero \(g\) also follows. For \(z\le0\) equality when \(l=0\) would require \(g\) constant positive except at one zero supporting \(z\), making that label a source. For \(z\ge0\) on proper support, smaller-order validity forces \(g=0\) on that support. Indeed a positive probability there with closed scores at least one and some strict gives \(V(z;1)\le(q-2z^TBz)/h<1\) after normalization. On a singleton support \(g\ge0\) forces every other label to hit that label, making it a sink. Otherwise \(g\) has at most \(n-2\) nonzero entries, giving strictness. Strong connectivity excludes these exceptions. \(\square\)

**BARRIER.** For an arbitrary correction \(d\) write \(g=f+d\). The basic excess after threshold optimization is exactly
\[
 d^TMd-2\delta c(d)-\delta-\delta^2/N
 =g^TMg-2g^T(I-H^T-J/N)s+\|s\|^2-U_s^2/N .                         \tag{20}
\]
Thus for \(s=0\) it tests precisely \(g^TMg\), including at the ordinary stationary point \(x=a_0,\ \delta=-S\) with signed residual. The two extremal corrections do not independently strengthen copositivity there. The slack gain (19) uses a clipped stationary point. Regarding packing corrections, \(d=t(\mathbf1-Bw)\) gives \(Hd=-tw\) and \(c(d)=-tqv^Tw/N\). For \(d=-t(\mathbf1-B^T\eta)\) one gets \(Hd=tHK^T\eta\), generally different from \(t\eta\). Use (16) to check both prices and (19) whenever the endpoint has one sign. The elementary simplification to \(t\eta\) applies in the transposed problem.

### 4.2. A universal deficit bound including inactive rows

**Theorem.** With \(t_i=qx_i\le1,\ W_x=qX\), every capped first minimizer in this branch obeys
\[
 \boxed{\ \delta n^2+N Y^2+2Y U_s+U_s^2/(n-2)
                 \le W_x(N+\delta+U_s).\ }                         \tag{21}
\]
A second bound, giving \(\delta=O_q(1/n)\) independently of the number of inactive rows, is
\[
 \boxed{\quad
 \delta n^2+Y^2\le W_x\left[N+\delta-\sum_j(1-(1-s_j)_+^2)\right],
 \qquad W_x<\frac{q[1+(q+1)hY]}{q-1} .\quad}                      \tag{22}
\]

**Proof.** Erase weight and row \(i\), lower threshold one by \(r\), and retain the ordinary slack \(s\) on the remaining rows. The residuals used are \(y_j+t_i A_{ji}-r\). The cross term from erasing the weight cancels by \(Fx=hA^Ty\). Minimize in \(r\) at \((t_i v_i-\delta-y_i)/(n-2)\), admissible since \(v_i\le n-2\). Thus
\[
 \delta+y_i^2+(t_iv_i-\delta-y_i)^2/(n-2)\le t_i^2v_i .
\]
Divide by \(t_i\), sum and apply Cauchy separately to the three terms. Use \(\sum t_i v_i=N+\delta+U_s\) and \(\sum(t_i v_i-\delta-y_i)=(n-2)Y+U_s\). This gives (21).

At unchanged threshold use actual clipping instead. Then \(\delta+y_i^2\le\sum_{j\to i}(t_i-s_j)_+^2\). After division by \(t_i\), an active row contributes \(1-y_j\). For \(0<s_j<1\) the convex function \((t-s_j)_+^2/t\), extended by zero, on \([0,1]\) has its largest sum at fixed total \(1+s_j\) by filling one entry to one and one to \(s_j\). The row contributes at most \((1-s_j)^2\). For \(s_j\ge1\) it contributes zero. This proves the first half of (22).

For each \(i\), \(T_i=I_i\cap\{y>0\}\) is nonempty by the gap fact and \(Fx=hA^Ty\). Reverse weighted CH on \(T_i\) gives \(j\in T_i\) with \(y_j+qy(I_j\cap T_i)\le y(T_i)\). Since \(O_i\subseteq(O_j\setminus\{i\})\cup F_j\),
\(s_i-y_i\le-t_i-y_j+qh\,y(I_j)\).
Use \(y(I_j)\le Y-y(T_i)-y_i+(y(T_i)-y_j)/q\) to obtain
\[
 s_i+t_i+(q-1)(Fx)_i+(qh-1)y_i+(h+1)y_j\le qhY .
\]
Finally choose \(i\) by reverse CH with \(qx(I_i)\le X-x_i\). In \(qX=t_i+1-y_i+s_i+q(Fx)_i+qx(I_i)\) use the last inequality and \((Fx)_i\le hY\). This proves the strict mass bound. \(\square\)

**Signed face.** If \(S<0\), let \(x=a_0,\ r=\mathbf1-qAx,\ \delta_0=-S,\ Y_0=1-\delta_0\). Then \(Y_0=\|r\|^2+(q/h)x^TFx>0\), and \(t_i=qx_i<1\) since \(Fx=hA^Tr>0\) provides a positive-residual predecessor of each label. Erasing \(i\) with actual clipping gives
\[
 \delta_0+r_i^2+\sum_{j\ne i}((r_j)_--t_i A_{ji})_+^2\le t_i^2 v_i .
\]
Divide by \(t_i\), retain the last terms on nonneighbors with \(A_{ji}=0\), and use Cauchy on those indices for each \(j\). Thus
\[
 \delta_0 n^2+Y_0^2+\sum_j(N-d_j^+)^2(r_j)_-^2
 \le q\Big(\sum x_i\Big)(N+\delta_0).                              \tag{23}
\]
At outdegree \(d\) and \(N\ge qd\), \(q\sum x_i=[n+(md-1)Y_0]/(N-d)\le q\) by summing signed stationarity. This gives an explicit bound on the entire negative-residual norm even when the ordinary minimizer clips.

### 4.3. The reverse competitor and a depth exclusion

Write \(u=x+hy,\ Z=\sum u_i,\ b=qX-1>0\), the last sign following from \(1-y_i\le q(X-x_i)\) and \(Y<1\). Direct expansion gives
\[
 b\mathbf1-qA^Tu=qx-y+s,\qquad
 V_{A^T}(u;b)-b^2=\|s\|^2-\delta(1+mY)-\|(y-qx)_+\|^2 .             \tag{24}
\]
Indeed \(u^TFu=x^TFx+h^2(Y^2-\|y\|^2)\) by stationarity, and \(qX^2-2X=q\|x\|^2-2x^Ty+2x^Ts+h(Y-\|y\|^2)\). Optimizing the reverse ordinary threshold at \(b-D_s/N=q(A\mathbf1)^Tu/N>0\) subtracts another \(D_s^2/N\) before clipping there. In particular zero slack always transfers a strict ordinary failure to the reverse.

Choose a deepest failure at the least order, maximizing \(\delta\) over graphs and orientations. This exists by finiteness and capping. Suppose it is outregular of degree \(d\). Put \(c=v-d\mathbf1,\ g=N-2d,\ T=g+md^2,\ \Delta=(N-qd)(N+hd)\). Here \(N\ge qd\) by weighted CH on the full graph. The summed identities are
\[
 q(N-d)X=n+(md-1)Y+U_s,\qquad q(N-d)c^Tx=\Delta+T\delta+gU_s>0 .
\]
**PROVED.** Such a deepest representative satisfies
\[
 \boxed{\quad (N+\delta)\|s\|^2\ \ge\
 U_s^2+\frac{\delta}{N-d}\,[qZ(\Delta+T\delta)+qU_s c^Tx] .\quad}  \tag{25}
\]
In particular it must have a strictly positive slack. This is an extremal conclusion. An individual outregular zero-slack failure would force a deeper, possibly irregular reverse example.

To prove it, let \(L'=(q/h)F+q^2 AA^T\). On the reverse ray of \(u\), the best ordinary deficit at threshold one is \((qdZ)^2/(u^TL'u)-N\), a lower bound on the achievable clipped deficit. The denominator is positive directly from \(u>0\). Use
\[
 qdZ=Nb-D_s,\quad L'u=q[(db-\delta)\mathbf1-(I+A)s],\quad
 q(u+A^Tu)^Ts=bU_s-\|s\|^2 .
\]
They follow from (24) and stationarity. Thus
\[
 (qdZ)^2-(N+\delta)u^TL'u
 =q^2 Z\delta c^Tx-mY\delta U_s+U_s^2-(N+\delta)\|s\|^2 .
\]
Substitute the summed identities and \(qZg-mY(N-d)=q c^Tx\). Nonpositivity gives (25). At \(s=0\) the entire reverse ordinary optimum is \(d u/(db-\delta)\) with deficit \((N-d)\delta/(db-\delta)>\delta\) whenever the reverse is a first failure, as already ensured by (24). Here \(db-\delta>0\) follows by pairing \(L'u\) with \(u\).

For an explicit upper bound at the same clipped minimizer, the proof of (22) gives \(s_i\le qhY\), so
\[
 \|s\|^2\le\max(1,(qhY)^2)\left[N+\delta-
                    \frac{\delta n^2+Y^2}{W_x}\right] .
\]
Indeed \(1-(1-t)_+^2\ge t^2/\max(1,(qhY)^2)\) for \(0\le t\le qhY\). For outregular inputs substitute \(W_x=[n+(md-1)Y+U_s]/(N-d)\). In a deepest representative the upper bound must reach the lower bound (25).

**OPEN.** Equations (21)–(25) constrain all slack sizes. They leave open positive-slack outregular deepest representatives and do not exclude \(S<0\) throughout Branch 2.


## 5. PROVED / KILLED · The simultaneous deletion and Track A's game

A pure weighted minimum has \(H=K^{-1}\ge0\). Indeed a signed kernel direction or an inverse column with a negative entry would move a strict witness to its first zero while keeping all scores positive. The principal support then contradicts minimality. Off-diagonal entries are positive since \(\operatorname{adj} K\equiv(1-n)I+J\bmod q\). Rank-one inversion gives \(e=1-P=(1+\mathbf1^TH\mathbf1)^{-1}>0,\ p=eH\mathbf1,\ \lambda=eH^T\mathbf1\). Thus \(p,\lambda>0\) and \(Kp=K^T\lambda=e\mathbf1\). At \(p,1\) the ordinary and clipped excess is \(-e(1+qP/h)<0\), so \(n_V\le n_{\rm CH}\). In Branch 1 the orders are equal and (14) holds in both orientations. The reverse has a strict witness by \(H^T\ge0\).

Suppose \(H_{jj}=0\). Normalizing \(He_j\) to sum one gives on \(Y=D-j\) a positive probability \(\nu\) with \(B_Y\nu=\mathbf1\). At \(\nu,1\) there is threshold equality. Validity and the gradient give \(B_Y^T\nu=\mathbf1\). Extend \(\nu\) by zero. For new successors \(O\) and predecessors \(I_*\) of \(j\), write
\[
 a=q\nu(I_*)-1,\qquad b=q\nu(O)-1 .
\]
Then \(K\nu=b e_j,\ K^T\nu=a e_j,\ a,b>0\), the second sign by multiplication by \(H^T\). The sets are disjoint, with no path of length \(1,\ldots,h\) from \(O\) to \(I_*\). The game argument below needs neither classification nor the strict expansion theorem.

**Why saturation and primeness are available.** Any safe extra arc on \(Y\) gives a positive probability with closed scores at least one and some strict, contradicting smaller-order validity by the estimate in §4.1. For any balanced tight graph of order at most \(n_V-2\), and disjoint separated sets \(S,T\) with probability law \(\mu\) and \(q\mu(S)\ge1\), we have
\[
 \mu(S)+k\mu(T)\le1 .
\]
Indeed add \(T\to z\to S\) with mass \(\varepsilon\) at \(z\). At threshold one the new residual clips to zero, and the excess has right derivative \(-2[(q\mu(S)-1)+k(q\mu(T)-1)]/h\). Validity at that order gives the claim.

Suppose \(Y\) has a proper nonsingleton directed module of mass \(m_0\). Its internal right score is constant. A score above \(m_0\) contradicts smaller weighted CH internally, and one below \(m_0\) gives a strict weak witness on contraction, with contracted weight \(m_0\). Contraction preserves girth by lifting a cycle through the module. The internal left score is constant too and the same by pairing. Thus both normalized module and quotient are balanced tight of order at most \(n_V-2\). If at most one side of the heavy pair touches the module, give that side the contracted vertex when touched. The preceding inequality is impossible. Otherwise let \(u,v\) be the conditional masses of \(O,I_*\) inside the module and \(x,y\) their respective shortfalls from \(1/q\) outside it divided by \(m_0\). Assign the contracted vertex to the first side and then to the second, applying the preceding inequality in the corresponding direction. Separation persists by lifting paths, using a touched endpoint whenever needed. This gives \(x+ky\ge1,\ kx+y\ge1\). But \(x<u,\ y<v\). If either conditional mass reaches \(1/q\), apply the inequality inside the module in that direction. Otherwise both conditional combinations are below one. This contradiction proves primeness, without applying the one-vertex extension inequality directly to \(Y\).

### 5.1. The common scalar and the full two-variable deletion

Set \(U_Y=B_Y^{-1},\ u=qU_Y\mathbf1_{I_*},\ u'=qU_Y^T\mathbf1_O,\ c=q u(O)=q u'(I_*)\). Define
\[
 L=\max_i u_i/\nu_i,\quad L'=\max_i u_i'/\nu_i,\quad
 \ell=L-1-a,\quad \ell'=L'-1-b,\quad C_*=c-(1+a)(1+b).
\]
Here \(L,L'\) are scalars. Both \(\ell,\ell'>0\) since the respective sums of \(u,u'\) are \(1+a,1+b\) and neither is proportional to \(\nu\). Block solution of the inverse equations gives
\[
\begin{split}
 H_{Y,Y}&=U_Y-u\nu^T/a-\nu(u')^T/b+(c-1)\nu\nu^T/(ab),\\
 H_{Y,j}&=\nu/b,\quad H_{j,Y}=\nu^T/a,\qquad e=ab/(c-1),\\
 p_Y&=\nu-bu/(c-1),\quad \lambda_Y=\nu-au'/(c-1),\\
 p_j&=b/(c-1),\quad\lambda_j=a/(c-1).
\end{split}                                                        \tag{26}
\]
These are checked by multiplying by \(K\) and summing. In particular, every pair of old labels gives
\(c-1\ge b u_i/\nu_i+a u'_k/\nu_k-ab(U_Y)_{ik}/(\nu_i\nu_k)\),
strictly off the diagonal. This couples the two maxima even when attained at different labels.

Use old weights \(z=L\nu-u\), new weight one, and threshold \(L\). Then \(z\ge0\) has a zero, \(\sum z=\ell\), and the scores under \(K\) are \(a\) on all old rows and \(-\zeta\) at \(j\), where \(\zeta=C_*-b\ell\). Since an erased old entry cannot be recovered from nonnegative scores with all other old scores positive via \(H\), \(\zeta>0\). The new residual is \(R=1+a+\zeta=L-qz(O)\), giving \(\zeta\le\ell\). In reverse \(\zeta'=C_*-a\ell'\). Thus
\[
 \max(b\ell,a\ell')<C_*\le\min((1+b)\ell,(1+a)\ell'),\quad
 \frac{a}{1+b}<\frac{\ell}{\ell'}<\frac{1+a}{b}.                 \tag{27}
\]
**Expansion and support bounds.** Let \(R_t\) be the labels reached from \(O\) in at most \(t\) old steps, including \(O\). For \(0\le t\le h\) these sets miss \(I_*\). Every nonsingleton proper old set \(S\) satisfies \(\nu(S)+q\nu(O(S)\setminus S)>1\). Indeed the internal scores on \(S\) are at least \(1-q\nu(O(S)\setminus S)\), so weighted CH gives the weak bound. Equality would force every internal score equal to \(\nu(S)\) by smaller-order validity, hence identical exterior exits. Any outsider hitting one member must then hit all by saturation. A blocking return from a missed member can be started at the hit member by taking the first exterior step directly. That would give a short cycle, so equality would produce a module. Since \(O\) is nonsingleton (each mass is below \(1/q\) by a positive predecessor's row), iteration with \(\theta=k/q\) gives
\[
 1+a<\theta^h(k-b),\qquad 1+b<\theta^h(k-a).
\]
At three these imply \(a+b<2/5\).

On \(Y\setminus I_*\) the scores \(B_Yz\) equal \(L\). Weighted CH applied to the occupied part of each \(R_t\) gives \(z(R_{t+1})\ge\theta z(R_t)+L/q\) for \(t<h\). If the occupied part is empty, use any row of \(R_t\). In particular some mass is outside \(I_*\), since \(h\ge1\). Applying weighted CH on the occupied part of \(Y\setminus I_*\) gives \(L\le\ell+kz(I_*)\). On \(I_*\) the scores are \(L-q\). Consequently, for \(l=|\{i\in I_*:z_i>0\}|\),
\[
 \frac{1+a}{k}\le z(I_*)\le
 \min\{l(L-q),\ \theta^h(L-(\ell-\zeta)/q)-1-a\}.
\]
Thus \(L>q,\ 0<l<|\operatorname{supp}z|\), with the corresponding reverse bounds. These constraints use separation in addition to the scalar sandwich.

Write \(G=\{i:z_i>0\},\ r=|G|,\ l=|G\cap I_*|\), so T32's surviving order is \(r+1\). Put \(D_0=qz(Y\setminus(I_*\cup O))-hqz(I_*)\). The full test for all \(\rho\ge-1,\ t\le L\) is
\[
\begin{split}
0\le\ &E_0+2D_0\rho-2h\zeta t+h(q^2 l\rho^2+2ql\rho t+rt^2)\\
 &-h(t-R)_+^2-h\sum_{i\in G}(t+q\rho[i\in I_*]-z_i)_+^2,\\
 E_0={}&-2ka\ell+2(k+ha)\zeta+h\zeta^2 .                         \tag{28}
\end{split}
\]
Indeed give \(j\) weight \(1+\rho\) and lower the threshold by \(t\) on this same proper support. The surviving old residuals are \(z_i-t-q\rho[i\in I_*]\), the new one \(R-t\), and gap cost times \(h\) is \(qz^TF_Yz+2q(1+\rho)z(Y\setminus(I_*\cup O))\). Expanding gives (28), using \(qF=h(J-I)-K-K^T\). The equality \(D_0=\zeta-k(1+a+aL)+kq u(I_*)\) follows from the definitions. Impose (28) again after transposition and interchange of the sets.

In particular \(t=\zeta/r,\ \rho=0\) recovers T32 (11). Dropping the clipping gains gives a lower bound \(C_*\ge b\ell+\psi(a,\ell,r)\), where \(\psi\) is the positive root of
\[
 h(1-1/r)\psi^2+2(k+ha)\psi=2ka\ell .
\]
Use also \(C_*\ge a\ell'+\psi(b,\ell',r')\) with the reverse support size. Thus the lower endpoint depends on the number of *surviving* old rows. For \(0<l<r\) test
\[
 t_*=(\zeta+D_0/(hq))/(r-l),\qquad
 \rho_*=-(D_0+hqlt_*)/(hq^2l)
\]
whenever feasible. These minimize the ordinary part jointly. At an interior point the reduction from \(E_0\) is \(D_0^2/(hq^2 l)+h(\zeta+D_0/(hq))^2/(r-l)\), before clipping. Boundary points may be used directly in (28).

**KILLED · Implication from the old scalar tests alone.** On the balanced interval \(C_{13}^{1,\ldots,4}\) at three take
\[
 I_*=\{1,2,5,7,10\},\quad O=\{0,3,4,9,11\}.
\]
Both excess masses are \(2/13\), \(c=5091012/461539,\ (L,L')=(1482561,1310103)/35503,\ r=r'=12\). Both pass T32 (11), with margins \(4075769553/5041852036,\ 4754336685/387834772\). For clarity T29 (19) tests, at each old \(i\),
\[
 E_i=(q^2|I_i|-1)\nu_i^2+(q\nu_i[i\in O]-b)_+^2,\quad
 C_i=(b+ka)/h+q\nu_i(q|I_*\cap I_i|-[i\in I_*]+[i\notin I_*\cup O]/h).
\]
The minimum of \(q^2(|I_*|-[i\in I_*])E_i-(C_i)_+^2\) is \(63/13\) in each direction. But \((\rho,t)=(380089/1242605,-23526/248521)\) gives
\[
 -423638521632/220581026575
\]
in (28). This is a strict separation of the tests on a tight old graph. The arc \(0\to1\) violates separation. The proposed extension has a directed triangle and is **not** a CH example. In fact no interval admits a separated heavy pair. The target must avoid \(O+[0,hd]\), which has size at least \(\min(n,|O|+hd)\), whereas both sides need at least \(d+1\) elements.

### 5.2. Two games and a graph-only sufficient test

Write \(C=J-I,\ C^{-1}=J/N-I\) and reserve \(\mathcal G\) for Track A's block matrix
\[
 \mathcal G=\begin{pmatrix}A-C&kA\\kA^T&A^T-C\end{pmatrix}.
\]
The strict game seeks nonnegative \(t,z\) with \(\mathcal G(t,z)^T>0\), using stacked columns. By separation its exact alternative is a nonzero nonnegative pair \(x,y\) with \(\mathcal G^T(x,y)^T=-(u,v)^T\le0\). Both \(x,y\) are nonzero by strong connectivity. For totals \(X,Y\), reverse and swap if necessary to have \(kX>Y\). Then
\[
 a_*=(kx-y)/(kX-Y),\qquad \pi=y/(kX-Y)
\]
give precisely Track A's signed certificate
\[
 \sum a_*=1,\quad \pi\ge0,\ a_*+\pi\ge0,\quad
 D=F\pi-A^Ta_*\ge0,\quad a_*+qh A\pi-D\le\mathbf1 .
\]
This follows by substitution, and conversely \(x=a_*+\pi,\ y=k\pi\) gives the dual. Hence the strict game means failure of that certificate in **both** orientations.

**Elementary triggers.** The pair \(t=p,\ z=\lambda\) gives margins
\(e\mathbf1+kA(\lambda-p),\ e\mathbf1+kA^T(p-\lambda)\).
Thus \(k\|p-\lambda\|_1<2e\) suffices since the difference has zero sum. Another choice is
\(t=(k\lambda-p)/h,\ z=(kp-\lambda)/h\).
If both are nonnegative the margins are \(e\mathbf1\pm\alpha(\lambda-p)\). In particular balance always triggers the game.

**Inverse test.** For any prescribed right sides \(q\mathcal G(t,z)^T=(a,b)^T\), put \(U=t+kz,\ V=z+kt\). Write \(T=-L_0^{-1},\ T'=-(L'_0)^{-1}\) using §3's matrices in the two orientations. Then
\[
 \begin{split}
 U&=T[K^TC^{-1}a+\alpha(a+b)],\\
 V&=T'[KC^{-1}b+\alpha(a+b)],\\
 t&=(kV-U)/(qh),\qquad z=(kU-V)/(qh).                            \tag{29}
 \end{split}
\]
Indeed \(KU=a-\alpha C(U-V),\ K^TV=b+\alpha C(U-V)\). Eliminating \(U,V\) gives \(-MC(U-V)=Ha-H^Tb\), with \(M=I-J/N-\alpha(H+H^T)\) as before. This matrix is nonsingular by congruence with \(L_0\). Substitution proves (29).

For \(a=b=\mathbf1\), the vector acted on by \(T\) is \(qv/N+(2\alpha-1)\mathbf1>0\), and similarly in reverse. Hence \(U,V>0\) by (14). In particular **the transposed game always has a strict positive witness** since
\[
 \mathcal G^T(V,U)^T=((ka+b)/q,(a+kb)/q)^T .
\]
The original game follows if \(U/k\le V\le kU\). More generally existence of \(a,b>0\) passing the two ratio inequalities with nonnegative \(U,V\) is exact. In the dual case, substitution of \(a=(v-ku)/h,\ b=(u-kv)/h\) in (29) forces
\[
 y=(q/h)T[A^TC^{-1}(v-ku)-v],\qquad
 x=(q/h)T'[AC^{-1}(u-kv)-u].                                     \tag{30}
\]
Here \(u,v\) are the dual slacks. Each bracket must have a strictly positive coordinate by nonnegativity of \(T,T'\). Also \(K^Tx+Ky=-u-v\), hence \(x=-H^TKy-H^T(u+v),\ y=-HK^Tx-H(u+v)\). The slacks cannot both vanish by nonsingularity. These are restrictions on any signed certificate in a pure minimum.

For comparison a clipped stationary point from §3 obeys
\[
 \mathcal G\binom{y}{(qx-y)/k}=\binom{\delta\mathbf1+s}{-(\delta\mathbf1+s)/k}.
\]
This follows directly from \(Fx=hA^Ty\). Thus any signed \(z\le qx-y\) with \(Az<\delta\mathbf1+s<(A+F)z\) produces a strict game witness by subtracting \(z/k\) from the second block. For outdegree \(d,\ s=0\), a constant \(z\) suffices when \(\min(qx-y)>\delta/(N-\max_i v_i)\), since \(N-\max v_i>d\). This connects the reverse residual in (24) to the same game.

### 5.3. A zero diagonal forces the strict game

**Theorem.** In Branch 1, if \(H_{jj}=0\) for even one label, the strict game is feasible. Equivalently, a Track A signed certificate in **either** orientation implies \(H>0\) entrywise.

**Proof.** Use the balanced deletion law of §5.1. Then
\(\mathcal G(\nu,\nu)^T=(b e_j,a e_j)^T\).
Against a hypothetical dual \(x,y\), positivity at \(j\) and nonpositivity of the dual force \(x_j=y_j=0\), with both dual blocks zero on \(Y\) because \(\nu_Y>0\). Take
\[
 c=\max_{i\in Y}\max(x_i,y_i)/\nu_i,\qquad X=c\nu_Y-x_Y,\quad Z=c\nu_Y-y_Y.
\]
They are nonnegative with at least one zero. On the old graph they satisfy
\[
 A_Y^TX+kA_Y Z=C_Y X,\qquad A_Y Z+kA_Y^TX=C_Y Z .
\]
At the added label their transposed-game excesses are
\[
 R=X(I_*)+kZ(O)-\sum X>0,\qquad
 S=Z(O)+kX(I_*)-\sum Z>0 .                                       \tag{31}
\]
Indeed the excesses for \((\nu,\nu)\) there are \((a+kb)/q,(b+ka)/q>0\), and we subtracted a dual. Thus the pair is nonzero.

Put \(y_0=(kX-Z)/h,\ y_1=(kZ-X)/h,\ T_i=\sum y_i\) for \(i=0,1\). The old equations give
\[
 qA_Y Z=C_Y y_0,\quad F_Y Z=hA_Y^T y_0,\qquad
 qA_Y^TX=C_Y y_1,\quad F_Y X=hA_Y y_1 .
\]
Summing the first relation shows \(T_0\ge0\), and similarly \(T_1\ge0\). At input \(Z,T_0\) the ordinary residual is \(y_0\). Pairing the second relation with \(Z\) gives ordinary value exactly \(T_0^2\). Thus validity forces \(y_0\ge0\), since any negative residual would strictly improve it upon clipping. The reverse gives \(y_1\ge0\). Hence \(X,Z\) have a **common zero**.

At the new label,
\[
 qZ(O)-T_0=(kR-S)/h,\qquad qX(I_*)-T_1=(kS-R)/h .
\]
At least one is nonnegative. In the first case the added row at zero new mass has clipped residual zero. Increasing that mass from zero, keeping the old coordinates and threshold fixed, gives right derivative
\[
 (2q/h)\left[Z(Y\setminus(I_*\cup O))-h y_0(I_*)\right]
              =-2qS/h<0 .
\]
The reverse case gives \(-2qR/h<0\). A common old zero remains, so deleting it can only decrease the objective. This contradicts smaller-order validity. \(\square\)

**Further restriction.** The real kernel of \(\mathcal G_Y^T\) has dimension at most two. The map on this kernel to the two excesses in (31) is injective. Otherwise add a nonzero zero-excess direction, signed toward a coordinate zero, to the interior pair \((\nu,\nu)\) until it first reaches the boundary. The two excesses remain positive, and the same argument from (31) contradicts validity.

**OPEN.** Game feasibility is a simultaneous obstruction to the two signed certificates. A contradiction to CH does not follow from game feasibility alone. The zero-diagonal theorem reduces its exclusion to supplying even one such certificate, or an independent obstruction to this strict game. The original game for every strictly positive \(H\) remains open here.


## 6. PROVED / BARRIER · Adversarial tests and exact scope

### 6.1. Why nesting can preserve all cuts

**PROVED · Composition formula.** Return to §1. In each cell \(i\) take an internal law \(L^i y^i=\mathbf1/3\), with mass \(P_i=\sum y^i\). Use actual weights \(t_i y^i\), aggregate \(M_i=t_iP_i\), and uniform external links \(\widehat L_{ij}\) across cells. Suppose the full rows are exact. The coarse law has weights \(M\), those external links and diagonal \(1/(3P_i)\). For a cut occupying \(X_i\) in cell \(i\), take an independent random coarse set \(Y\) with inclusion probabilities \(\theta_i=y^i(X_i)/P_i\). Let \({\rm out}_i,{\rm in}_i\) denote the two crossing flows inside this cell with its **unscaled** law. Then
\[
 \boxed{\quad C_{\rm full}(X)=\mathbb E C_{\rm coarse}(Y)+
              \sum_i t_i^2(2\,{\rm out}_i-{\rm in}_i).\quad}         \tag{32}
\]
Indeed the total term \(p(X)(P-1)\) and every external crossing term in the flow expansion of §1 have exactly their coarse expectations. Internal crossings give the remaining sum.

Thus if every internal law has \({\rm in}_i\le2\,{\rm out}_i\) on every cut, coarse relay is equivalent to full relay, with necessity by taking whole cells. In particular any number of balanced tight substitutions preserves the answer, also for partial cuts of the cells. A second sufficient test uses only internal relay. Since \(2\,{\rm out}_i-{\rm in}_i\ge-(P_i-1)y^i(X_i)\), it suffices that all coarse cuts pay \(\sum_{i\in Y} M_i(M_i-t_i)\) in addition to zero. This explains a limitation of substitution as an attack. Arbitrary nonuniform joins are outside (32).

**Shared capacity with unbounded competition.** Use the binary graph below at \(L=I/3+A\). Its only debtor is 0. In units \(p=v/d\), let \(\gamma=(3\sum v-2d)\mathbf1-(I+3A^T)v\). Its debt in units \(1/(3d^2)\) obeys
\[
 0<-v_0\gamma_0<\min(3v_0v_2,3v_2v_{10},v_{10}\gamma_{10}) .
\]
Replace 0 by an arbitrary tight interval, sharing its mass uniformly. Every copy owes its share and can send it to 2. All compete for exactly the same relay \(2\to10\), which has enough total capacity. If 2 is also replaced by a tight interval, the debt can instead be distributed proportionally among its copies and sent to 10. Every debtor then has a sinkless out-neighborhood. The other old exits of 0 all hit cell 2, the internal successors in cell 0 hit it too, and every member of cell 2 has an exit within that cell. Taking the full cut gives a nonlocal example for the selector condition. Formula (32) proves all cuts in either lift. This construction preserves binary rates and works at unbounded order.

### 6.2. Exact box and flow search

For any binary template \(A\), use integers \(p=v/d>0,\ B=I+3A,\ Bv\ge d\mathbf1\). For every fixed cut the **minimum over the whole admissible rate box** is
\[
 3d^2\min_L C(X)=(3\sum v-d)v(X)
       -\sum_i(1+[i\in X])v_i\min(d,(Bv_X)_i).                     \tag{33}
\]
Fill each row into \(X\) first. All objective coefficients for that row inside \(X\) are equal and nonpositive, and the row can be completed since \(Bv\ge d\mathbf1\). This tests adversarial links independently for each cut. If a minimizing fill removes arcs, the selector status can change. Separately the lab fixes a single realization by trimming each row from the highest index down and checks **all** cuts simultaneously by exact augmenting paths.

The ten-label template has row masks
\((30,44,96,100,46,192,384,769,515,7)\)
with bit zero first and mass proportions
\((135,351,414,21,69,348,414,370,392,360)\).
The 25-label template replaces 5 and 6 by directed four-cycles, 9 by ten independent vertices, and limits the respective joins \(3\to6,\ 4\to5,\ 7\to9\) to the first \(1,1,6\) targets. Its integer vector for §6.1 is
\[
 v=(282732,464163,1205007,203505,16026,104928^{[4]},290391^{[4]},
               681477,914280,93129^{[10]}),\qquad d=3\cdot1982945 .
\]
The lab checks the signed budgets, the direct shortfall against \(\{1,2\}\), and the shared downstream capacity.

For every induced nonempty subset of the ten-label template the lab constructs nonzero integer \(z\ge0\) with \(Bz\le(\sum z)\mathbf1\) and another for the transpose. Pairing proves weighted CH for arbitrary weights on that support in both orientations. A four-cycle has the property by averaging on the full cycle and a sink on every proper support, and independent cells do as well. For complete substitution apply the property to occupied cells with aggregate weights and then inside the chosen cell. Deleting joins or lowering rates only helps. Short cycles crossing cells would project to short closed walks. Thus all the relay trials have the required hereditary CH certificates and girth. The lab also checks \(\sum v\ge d\), equivalent to \(W\ge3\) in T32 units.

The nested tests insert the ten- and 25-label mechanisms inside debtor, neutral and downstream cells, include competing independent copies and cyclic heads, and perturb masses with a fixed seed. The new denominator is \(\min Bv\) for each trial. No relay violation occurred in 60 all-cut flow checks, 25 with multiple debtors. There were 62,660 evaluations of (33), including all whole-cell cuts for the ten-label outer template and individual-vertex descent from several starts. Of these evaluations 39,690 were local and 22,970 nonlocal on the fixed realized supports. On the original template supports the counts were 37,696 and 24,964. These counts include repeats. The full-box result covers the evaluated cuts, while the all-cut flow test covers the fixed realizations. Neither provides a universal relay proof.

### 6.3. Orbit lifts, irregular attachments and signed screening

**PROVED within the stated symmetry classes.** For a free four-orbit abelian action of orbit size \(m=4,7\), every regular prime saturated tight graph at three is an interval. The groups checked are cyclic of orders four and seven and the Klein four-group. The search is exhaustive within these assumptions.

Label vertices \((i,g)\), \(0\le i<4\), with \(g\) a group element. A block \(i,j\) is specified by its step subset \(S_{ij}\), giving all arcs from \((i,g)\) to \((j,g+s)\). Its degree matrix has row and column sums \((4m-1)/3\). Internal sets avoid zero, opposite pairs and zero triple sums. For distinct \(i,j\),
\[
 (S_{ij}+S_{ji})\cap-(\{0\}\cup S_{ii}\cup S_{jj})=\varnothing .
\]
For three distinct indices the corresponding cyclic sum must miss zero. These are all short-cycle tests. The lab verifies by subset arithmetic the bounds used for pruning. At seven, two nonempty sets have sumset size at least the minimum of seven and their size sum minus one. At four, a zero-avoiding triple of nonempty sets has total size at most six. Internal sizes satisfy \(3|S_{ii}|<m\).

Sort diagonal sizes, enumerate five free off-diagonal counts, determine the rest by the margins, and identify simultaneous relabelings preserving the diagonal and transpose. For each choice of internal sets, pair the opposite blocks and complete triangles as soon as their blocks are known. Introducing a new orbit permits translation of its origin to put zero in the first nonempty incident step set used for normalization. An empty pair imposes no normalization. These operations retain a representative of every graph under consideration. Test saturation by the union of direct arcs and reverse paths of length at most two, then primeness by closing each pair under distinguishing vertices. The interval check explicitly reconstructs the order by the unique clean successor. Across these groups there were 1,560 normalized legal lifts and 116 prime saturated hits, all intervals. These are search counts, without a claim of distinct isomorphism types.

A separate one-orbit abelian search uses the cyclic groups of orders 19, 22 and 25 and the elementary abelian group of order 25. It grows the step set while excluding inverse pairs and every completing negative pair sum, including repeated summands. All 48 legal step sets at the required degree gave intervals. No general classification at those orders is inferred from the symmetry restriction.

**BARRIER · Irregular search.** At orders \(10,13,16\) the lab also deletes a label from strong saturated seeds and tests all maximal separated reattachments. The seeds include forced four-cycles inside common neighborhoods, deletions from intervals and edits of unequal substitutions. For the old matrix \(B_0\), let \(Z=l B_0^{-1}\) be integral, \(p_0=Z\mathbf1,\ \lambda_0=Z^T\mathbf1\). The exact mass-one filter is
\[
 (l-\sum p_0)(l-9 Z[O,I_*]_{\rm sum})
        =(l-3p_0(O))(l-3\lambda_0(I_*)).
\]
This is block elimination of the new row and column. Positive candidates are checked again by full inversion. Of 22,924 attachment tests, nine positive two-sided strong saturated tight hits included six irregular ones. All were balanced and none was a noninterval prime. The seeds themselves were also tested through order 28. The attachment search is exhaustive over the indicated pairs of each sampled base, not over graphs of a given order.

**BARRIER · Ordinary face.** The same 362 distinct strong saturated labeled seeds included 93 with a forced common cycle. In both orientations together 323 cases had \(F+3A^TA\succ0\) by exact fraction-free pivots. Of these 123 had \(S<0\). Every one had both full-graph packing certificates, and every one already failed \(a_0>0\). Thus none passed the simultaneous test. The lab does not infer failure of copositivity for a graph discarded earlier. A legal \(S<0,\ a_0>0\) by itself would supply a threshold counterexample because clipping only decreases the ordinary value. Sampling gives no global exclusion. Algebraic controls outside the girth class exercise the game inverse and nonzero signed residual identities separately. They are never counted as legal examples.

**Replay.** From this directory run

~~~sh
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn34_uhp_datg_lab.py
~~~

The lab imports earlier local helpers read-only. It requires no network, numerical LP status or output files.

