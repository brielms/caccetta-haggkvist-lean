# Turn 41 · Track A · Radius shipments, price caps and directed transport

**PROVED.** The asymmetric two-cycle graph of [Turn 39](dag_turn39_trackA.md) satisfies the actual radius-\((q-2)\) inequality for every \(q\ge4\). An explicit shipment uses just the first cycle as destinations. Its construction extends to a general projection criterion. At three, a separate theorem proves the unsigned certificate with overlapping sets of terminal vertices inside the fibers of a successor map.

**PROVED / BARRIER.** At an all-tight global covering minimum the price is bounded by \(qmz\), where \(m<1\) is the minimum. A reverse perturbation bounds the correction for every slack support. The exact range of signed input movements has a linear dual. Two rational examples separate the effects of the price cap and the input shift.

**KILLED.** On both the square and pentagon there are strong legal half-contact examples where *every* game dual needs second-vector mass outside the proposed support, even with the first vector completely free. Both examples exclude the full game and satisfy the threshold inequality hereditarily.

**PROVED / OPEN.** Directed girth gives new inequalities for fractional comparison and for transporting groups of endpoints. A distance-only improvement from distance three onward fails under the local dual assumptions. There are strong strict prime conditioning examples at every order from twelve on with an explicit first-round obstruction. The universal unsigned test at three, general comparison and game exclusion, universal one-round termination and unrestricted CH remain open.

## 1. Conventions and logical scope

**PROVED · reductions.** Work on a nonempty finite loopless oriented graph of directed girth greater than \(q\ge3\), with tail-row adjacency \(A\), successor, predecessor and gap sets \(O_i,I_i,F_i\). Write \(x(S)=\sum_{i\in S}x_i\), use \(1\) for the ones vector when unambiguous, and put
\[
 k=q-1,\quad h=q-2,\quad J=11^T,\quad F=J-I-A-A^T,\quad
 B=I+qA,\quad K=B-J,\quad L=I+(q/h)F .
\]
Then \(hL=qJ-B-B^T,\ k^2=1+qh\). The threshold and covering assertions are
\[
 V_A(x;b)=\|(b1-qAx)_+\|^2+(q/h)x^TFx\ge b^2,\qquad
 Q(z)=z^TLz\ge1\quad(Bz\ge1),
\]
with nonnegative inputs and thresholds. At a cover the residual at one is bounded by \(z\), proving the second implication. For \(Z=\sum z\), \(hQ(z)\le qZ^2-2Z\), so \(Z<1\) is impossible under the covering assertion. A minimum outdegree \(d\ge n/q\) would give the cover \(1/(1+qd)\) at each vertex. Likewise a strict weighted witness \(Kx>0,\ x\ge0\) scales to a cover of mass below one.

The game asks for a strict positive output on nonnegative inputs under
\[
 M=\begin{pmatrix}I+A-J&kA\\kA^T&I+A^T-J\end{pmatrix}.
\]
The alternative is a nonzero nonnegative pair \((x,y)\) with \(M^T(x,y)^T\le0\), by finite-dimensional separation. Two-sided threshold validity on the same graph rules out its strict game by [Turn 33 §2](dag_turn33_trackA.md). For inputs \(t,p\) of masses \(T,P\), let \(u=t+kp,v=p+kt\), and let \(f,g\) be the two scores. The two clipped residuals at \((u/q,T),(v/q,P)\) are bounded by \(t,p\) if the scores are positive. The sum of the resulting upper bounds on the two excesses, multiplied by \(qh\), is \(-2(u^Tf+v^Tg)<0\), by expansion. Game existence on a larger legal substitution is a reduction to a separate open exclusion problem.

All section references to T39 below refer to [Turn 39 Track A](dag_turn39_trackA.md). All finite results are replayed by the [Turn 41 lab](dag_turn41_trackA_lab.py), with exact primal or dual checks. Sampled statements concern the specified inputs only.

## 2. PROVED · A projection for radius shipments

Let \(x\) be a probability, \(v\ge0\) and include holds in the directed balls. We prove
\[
 \left(\sum_i x_i\min_{d(i,j)\le h}(Ax+v)_j\right)^2
 \le \|v\|^2+C_x,\qquad C_x=x^TFx/(qh).                         \tag{1}
\]
It suffices to ship the mass of each row within its ball, with destination marginal \(p\) satisfying
\[
              (p^TAx)^2\le C_x(1-\|p\|^2).                    \tag{2}
\]
Indeed apply Cauchy to \((\|p\|,\sqrt{1-\|p\|^2})\) and \((\|v\|,\sqrt{C_x})\). Taking \(v=(b1-qAx)_+/q\) in (1) gives the threshold assertion, scaling \(x,b\) together. Conversely the minimum of \((p^TAx)^2+C_x\|p\|^2\) over the marginal polytope is at most \(C_x\) under (1), by the supporting-price argument of T39 §5.4.

**Projection theorem.** Let \(H\) be a set of destinations with an auxiliary graph \(D\) on it that admits (2) for every input. Take \(H\subseteq R\subseteq V\) and a map \(\phi:R\to H\). The following four tests suffice for (2) on the original graph.
\[
\begin{array}{ll}
 A_{ju}=0\ (j\in H,u\notin R),&
 A_{ju}\le A^D_{j,\phi(u)}\ (j\in H,u\in R),\\
 F_{uv}\ge F^D_{\phi(u),\phi(v)}\ (u,v\in R),&
 B^+_h(u)\supseteq B^{+,D}_h(\phi(u))\ (u\in R),\\
 &B^+_h(u)\supseteq H\ (u\notin R).
\end{array}                                                     \tag{3}
\]
Here the first line is a single outgoing-cost test. For \(a=x(R)>0\) project \(x|_R/a\) to a probability \(b\). Copy the conditional shipment at \(\phi(u)\) for each positive root \(u\in R\). Give *each* remaining root the entire marginal law \(p\) of this shipment. The final marginal is still \(p\), the destination costs are at most \(a A^D b\), and \(C_x\ge a^2 C_b^D\). This proves (2). If \(a=0\) all costs on \(H\) vanish and any common destination there works. This rule never uses the prices. It is also a direct bound on the quadratic program before the move-kernel relaxation.

**Cycle rule.** For a directed cycle of length \(q+1\) write \(g=b^TF^D b,\ \rho=\|b\|^2,\ l=1-\rho\). If \(qg\ge hl\), hold. The cost is \((l-g)/2\), so
\[
 qh(l-g)^2/4\le (h/q)l^2\le gl .
\]
Otherwise send equal fractions to the next \(1,\ldots,h\) positions. The sum of those adjacency rows is the gap row. Thus the cost is \(g/h\), and Jensen gives \(\|p\|^2\le\rho\). Now \(qh(g/h)^2\le gl\). Both rules include all zero-cost boundaries.

**Application to T39 (14).** Use directed cycles \(c_0,\ldots,c_q\) and \(t_0,\ldots,t_q\), with wraparound. Add \(c_0\to t_0\), and
\[
 t_j\to c_1,\ldots,c_{j+2}\quad(0\le j\le q-2),\qquad
 t_{q-1},t_q\to C\setminus\{c_2\}.
\]
A mixed cycle first takes \(c_0\to t_0\), then reaches \(c_u\) in \(j+2\) steps via \(t_j\). For early \(j\), \(u\le j+2\) leaves \(q+1-u\) steps. Late returns already take at least \(q+1\). The outgoing neighborhoods are acyclic as in T39 Theorem 4.

Take \(H=C,\ R=C\cup\{t_0,t_1\}\), project identically on \(C\) and put
\[
                     \phi(t_0)=c_1,\qquad \phi(t_1)=c_2 .
\]
Only \(c_0\) sees an extra input, precisely the mass now added at \(c_1\). The neighbors on \(C\) of \(t_0,t_1\) are respectively \(\{c_0,c_1,c_2\}\) and \(\{c_1,c_2,c_3\}\), and their images are adjacent. Hence no projected gap is lost. Each of these roots directly reaches its image and the next vertex, which covers the required forward window in \(h\) steps. Every \(t_j,\ 2\le j\le q-2\), sees the initial segment through \(c_{j+2}\) in one step and can continue to \(c_0\) in \(q-j\le h\) steps. Each late root reaches the missing \(c_2\) via \(c_1\) in two steps. This includes \(q=4\).

Consequently **(1) holds at every \(q\ge4\)** on the raw-certificate obstruction. The proof tolerates arbitrary changes respecting (3) and legality. Complete substitutions by graphs satisfying (1) also preserve it. For each cell use its mass as the outer input and \(\sqrt{\|v_{\rm cell}\|^2+C_{\rm cell}}\) as outer price, computing \(C_{\rm cell}\) at its actual mass. The internal weighted mean of minima is at most this price after normalization, as is the least internal score, also at zero mass. Exterior exits have constant cost on a cell and every different reachable cell is available in full. Apply the outer inequality and sum the internal and cross gaps. Arbitrary deletions of vertices or arcs need a fresh ball check for (1).

**PROVED · finite checks.** For \(q=4,5,6\) the lab verifies 54 explicit folded flows and independently computes the exact optimal marginal each time. It imports the rational convex-hull routine from T39. At a candidate \(p\) set \(H_x=C_x I+(Ax)(Ax)^T\). Choosing a cheapest head of \(H_xp\) separately per row minimizes that linear form on the entire polytope. Equality with \(p^TH_xp\) certifies global optimality. For \(C_x=0\) the lab checks a zero-cost assignment. No input sampling is used in the proof of (3).

## 3. PROVED / OPEN · The unsigned certificate at three

**Theorem.** Assume all nonempty \(O_i\) are acyclic. Order each by a fixed topological order. In a nontrivial strongly connected induced graph take \(\sigma i\) to be the last surviving exit of \(i\). It suffices that **each** such induced graph passes at least one of the following tests, using its current neighborhoods. Write \(S_j=\{i:\sigma i=j\}\).

1. Two members of one fiber have strictly nested predecessor sets.
2. Some fiber contains three members with pairwise disjoint predecessor sets.
3. In *each* fiber remove its isolated vertices for this test only. Write \(Z\) for the remaining internal sinks and \(U\) for the other remaining vertices. Every \(i\in U\) sends to some \(k\in Z\), the underlying graph on \(U\) is triangle-free, and \(\sigma^{-1}(k)=\varnothing\) for \(k\in Z\).

Then on every nonempty induced graph the unsigned system
\[
             a,b\ge0,\quad \sum a=3,\quad Fb\ge A^Ta,\qquad
                              a/3+Ab\le1                         \tag{4}
\]
is feasible. In particular there is no strict game and \(V_A(x;b_0)\ge b_0^2\) hereditarily. The last test allows edges within a fiber, branches into its nonterminals, overlapping terminal sets and even cycles among nonterminals. The order condition is relevant to deletion.

**Proof of the linear reduction.** On any induced graph select the last exits as above, holding at a true sink. Let \(P_{i,\sigma i}=1\), zero elsewhere. Then \(PA\le F\). An exit of the selected head can neither be an exit of its root nor point back through a triangle. For a probability \(p\) with \(3Ap+P^Tp\le1\), take \(a=3P^Tp,\ b=3p\). These pass (4). If there is no such \(p\), separation gives
\[
             D y>0,\qquad D=3A^T+P-J,\qquad y\ge0 .
\]
Choose the smallest induced graph with this strict alternative for the prescribed rule. A source strongly connected component inherits strictness by restriction. All incoming terms stay, and losing the selected label costs at most the total discarded mass. A singleton with a hold cannot be strict. Thus this graph is strong. A zero entry of \(y\) could be deleted since every surviving selected head stays selected, and replacing a deleted head costs nothing. This also proves full support for *every* strict witness.

Now \(D\) is invertible with \(D^{-1}\ge0\). A kernel line or addition of a nonnegative multiple of a column of the inverse having a negative entry would hit a first zero with the strict signs intact. In particular \(D^{-1}1>0\) has equal outputs. This rules out test 1. Test 2 already contradicts strictness, by summing \(3y(I_i)+y_j>\sum y\) on the three members, since \(j\) belongs to none of their predecessor sets. Most importantly, \(D^{-T}1\), normalized to a probability \(p\), now gives
\[
                  c=3Ap+w-1>0,\qquad w=P^Tp .                    \tag{5}
\]
This transpose step uses minimality. Separation on an arbitrary fixed graph would only give the preceding inequality for \(y\).

**Proof of test 3.** For \(i\in S_j\) let \(m_i=p(O_i\cap S_j)\), \(e_i=p(F_i\setminus(S_j\cup O_j))\). Set
\[
 I_0=\sum p_i m_i,\quad G_0=\sum_j\sum_{i\in S_j}p_i p(F_i\cap S_j),
 \qquad E'=\sum p_i e_i .
\]
No member of \(S_j\) lies in \(O_j\). Thus \(p^T(F-PA)p=G_0+E'\) and \(\|w\|^2=\|p\|^2+2I_0+G_0\). Expansion gives
\[
       (2p+w)^Tc=4I_0-G_0-3E'-\|p-w\|^2.                        \tag{6}
\]
For \(i\in U\) choose its terminal successor \(k\in Z\). The set \(O_k\) misses \(S_j\) by terminality and \(O_j\) by selection. Its part outside \(O_i\) consists of gaps of \(i\) by triangle exclusion. Hence
\[
              3e_i+c_i\ge 3m_i+w_i+c_k ,
\]
using \(w_k=0\). Also \(e_k\ge\sum_{i\in U:i\to k}w_i\). Indeed if \(\sigma l=i\) then \(l\to i\to k\) precludes \(k\to l\), and \(l\to k\) would violate the sink choice at \(l\). Further \(l\notin S_j\) and \(j\to l\) would close \(l\to i\to j\to l\).

In one fiber put \(a_0=p(U), b_0=p(Z), b_i=p(O_i\cap Z)\), \(D_0=\sum_{i\in U}p_i(b_0-b_i)\). Write \(I_*\) for this fiber's contribution to \(I_0\). Charge \(3E'+p^Tc\) using the last two inequalities. After cancelling \(3I_0\), the quantity
\[
      3E'+p^Tc+G_0+\|p-w\|^2-4I_0
\]
is bounded below by the sum over fibers of
\[
 (a_0+b_0)^2-3I_*+\sum_{i\in U}\big[w_i^2-(p_i-3b_i)w_i\big].    \tag{7}
\]
Here isolated labels can be dropped since their remaining squares and gap terms are nonnegative. For the other labels use the ordered gap sum \((a_0+b_0)^2-\sum p_i^2-2I_*\).

Triangle-freeness gives \(I_*\le a_0^2/4+a_0 b_0-D_0\). For the internal edge sum move the combined weight of any nonadjacent positive pair to the one with larger weighted neighbor sum. Iterating leaves a clique of size at most two. Thus the first two terms of (7) give at least \((a_0/2-b_0)^2+3D_0\). The possible loss in the brackets is at most
\[
 \tfrac14\sum_{i\in U}(p_i-3b_i)_+^2
 \le \tfrac14\big[(a_0-3b_0)_+^2+6D_0\big].
\]
Indeed increasing \(b_i\) to \(b_0\) decreases the square by at most \(6p_i(b_0-b_i)\), and the sum of the remaining positive parts is at most \((a_0-3b_0)_+\). This loss is covered, since for \(a_0\ge3b_0\) one has \(a_0-2b_0\ge a_0-3b_0\). This contradicts (6), whose rearrangement makes the same quantity \(-(p+w)^Tc<0\).

**Consequences.** At a first induced threshold failure minimize at threshold one, capping each input at \(1/3\) for compactness. All inputs must be positive by deletion, so differentiation in the original orthant gives
\[
 y=(1-3Ax)_+,\qquad Fx=A^Ty,\qquad V_A(x;1)=\sum y<1 .
\]
The last equality follows by pairing with \(x\). In fact (4) excludes even \(3Ax+y\ge1,\ Fx\le A^Ty,\ \sum y<1\), by pairing the first inequality with \(a/3\) and using \(A^Ta\le Fb\). For a strict game use \(x=(t+2p)/(3T),\ y=t/T\). Both totals are positive, and \(F(t+2p)+f+2g=3A^Tt\) gives the required gap sign, with the covering sign strict and \(\sum y=1\). This proves both conclusions.

**PROVED · unbounded examples.** In a cyclic sequence of blocks take \(a\to b\to c\to d\), then \(d\) sends to a bypass vertex and the first member of a transitive clique of size two or three. The bypass and every clique member send to the next \(a\). Order the bypass last at \(d\). A mixed strong induced graph retains the whole chain in every block and at least one route to the next block. Only the first clique member can receive a selection from outside its fiber. Thus whenever at least two clique members survive, the last has no preimage. Test 3 applies. The same proof works with different clique sizes across arbitrarily many blocks.

For a cyclic fiber use a chain \(0\to1\to2\to3\to u_0\), a directed \(m\)-cycle of \(u_j\), \(m\ge4\), independent vertices \(z_j\), exits \(u_j\to z_j,z_{j-1}\) modulo \(m\), and all \(u,z\to0\). All nonempty successor sets are acyclic, with 0 selected whenever available among the last two types. Any strong support omitting 0 is just the \(u\)-cycle if nontrivial. With 0 present it contains the chain and a prefix or all of the \(u\)-cycle. Three retained \(u\)'s have disjoint predecessor sets. With just one, test 3 holds. With two, \(u_0,u_1\), a common terminal target gives \(I_{u_1}\subsetneq I_z\). A target of \(u_1\) alone gives three disjoint predecessor sets for \(u_0,u_1,z\). Otherwise all terminal targets come from \(u_0\), and test 3 applies with \(u_1\) also terminal. Both constructions are legal by inspection of the return paths. The lab checks the coefficient identity and the nontrivial charges, as well as exact certificates on representative instances.

**PROVED · sample only.** The search repaired local cycles by deleting either a cycle edge or its root incidence. It used asymmetric ramps at three different sizes, both orientations of Relax14 after repair, multicycle substitutions, the collision constructions and interval powers. All tests used \(q=3\). Arc changes, legal saturation, repair, strong connectivity and a cooling rule based on the exact minimum of \(\sum y\) produced 537 distinct labeled inputs, 129 prime. The unsigned LP attained one 26 times, never less. A separate LP for the first-index local sink in each row attained one 27 times and never less. It minimizes the mass of \(y\) with \((3A^T+P)y\ge1\). The matching packing gives (4) after normalization. In 535 graphs the selector had adjacent members in a fiber, in 239 there was such an arc \(i\to j\) with \(I_i\nsubseteq I_j\). **OPEN.** The proof does not force the three tests on all acyclic-out-neighborhood graphs. No inference of universality follows from the sample.

## 4. PROVED / BARRIER · Price and slack at a global covering minimum

Assume the least order of a covering failure, then minimize cost over all legal graphs of that order and all covers. This conditional setting is stronger than complementarity alone. By T39 `2–3 the minimum is attained, and
\[
 z>0,\quad Bz=1+s,\quad s\ge0,\quad S=\operatorname{supp}s,\quad W=\bar S,
 \quad B^T\mu=Lz,\quad \mu\ge0,\quad \mu_S=0,\quad
 \sum\mu=Q(z)=m=1-\delta<1 .
\]
Write \(U=B^{-1}\), which exists modulo \(q\) and over the rationals. The graph is strong and saturated by terminal restriction and strict cost improvement on adding a legal arc. With \(d_0=q/\gcd(q,h)>1\), the principal equations \((U^TLU(1+s))_S=0\) have coefficients reducing to the identity on \(S\) modulo \(d_0\). Thus \(s_S\equiv-1,\ z_S\equiv0,\ z_W\equiv\mu_W\equiv1\) with denominators invertible there. In particular every tight price is positive and \(\mu_j=qz_j\) is impossible.

### 4.1 PROVED · Reverse perturbations and the full excess vector

Put \(Z=\sum z,\ \gamma=qZ-1,\ v=z+h\mu\). From \(hL=qJ-B-B^T\),
\[
 B^Tv=\gamma1-s,\quad Lv=qm1-B\mu,\quad
 \gamma^2=1+qh m+2qz^Ts,\quad Q(v)=m(\gamma^2-2qz^Ts).
\]
In particular \(\gamma>0\). For **every** repair \(d\) with \(a=v+d>0,\ B^Td\ge s\), put
\[
 \Delta=2d^TLv+Q(d)-2qm z^Ts,\quad
 E=U(Ld-qm s),\qquad T'=ULU^T .
\]
The choice \(d=s\) always works. For any \(r\) such that \(a+U^Tr\ge0,\ r\ge s-B^Td\), one has
\[
 \boxed{\quad 2r^T(\mu-qm z-E)\le \Delta+r^TT'r .\quad}        \tag{8}
\]
Indeed the reversed input \((a+U^Tr)/\gamma\) covers and has cost at least \(m\). Expand using \(ULv=qm(z-Us)-\mu\). In particular \(\Delta\ge0\). This is a simultaneous estimate, including signed changes when the repair overcovers.

If \(S=\varnothing\), take \(d=0,\ r=\epsilon e_j\), and let \(\epsilon\downarrow0\). Then
\[
                         \mu\le qm z<qz .                        \tag{9}
\]
Equivalently \(v/\gamma\) is also a global minimum, with price \((qm z-\mu)/\gamma\). This quantifies the two-orientation observation of [Turn 33 §2](dag_turn33_trackA.md). In fact \(y=\mu/m\) already fits \(qz\), has total one and improves every reverse row by \((1/m-1)Lz\).

For general slack, define \(\tau_j=\min_{(U^Te_j)_l<0}a_l/(-(U^Te_j)_l)\), with empty minimum infinite. Then
\[
 \mu_j-qz_j\le E_j-q\delta z_j+
     \inf_{0<t\le\tau_j}\left(\frac{\Delta}{2t}+\frac{T'_{jj}t}{2}\right).
                                                                    \tag{10}
\]
For positive curvature and positive \(\Delta\) use the smaller of \(\tau_j\) and \(\sqrt{\Delta/T'_{jj}}\). Otherwise take the appropriate one-sided endpoint. A nonpositive right side suffices by residue rigidity. The repair can differ by label. This gives a test purely from the reverse perturbation costs. For example choosing \(d=s\) and any feasible \(t_j>0\) suffices whenever
\[
 2t_j[U(Ls-qm s)]_j+2s^TLv+Q(s)-2qm z^Ts+t_j^2 T'_{jj}
                            \le2t_j q\delta z_j \quad(j\in W).
\]
There is no restriction on the number of slacks. At a single slack \(s=t e_i\) one can alternatively take \(d=t\rho/q\) for a probability on \(I_i\). Then
\(\Delta=2t[m(1-qz_i)-\rho^TB\mu/q]+t^2 Q(\rho)/q^2\). T39 (9) gives strict positivity. Formula (10) uses the remaining budget for an additional perturbation at the candidate overpriced vertex.

**Incidence restrictions.** An overpriced \(j\) satisfies, at *every* exit \(j\to l\),
\[
 qk^2 z_j+v_l+qv(I_l\setminus\{j\})+s_l<\gamma .                  \tag{11}
\]
This is \(v_j>k^2z_j\) in the reverse equation. Furthermore \(I_j\setminus I_l\subseteq F_l\) is nonempty. Indeed a tight tail cannot have \(I_j\subseteq I_l\) by T39 (7)–(8), and a return arc to a private predecessor gives a triangle. Every such predecessor finishes a length-\(q\) return from \(l\) through that predecessor to \(j\), by saturation. At a singleton slack the exits of \(i\) starting such shortest returns to \(j\in I_i\) form a set \(P_j\). If \(qz(P_j)\le t\), T39 (10) also requires
\[
 qz_i[z(P_j)-z(I_j\setminus I_i)]
 \ge z_j[kz_i+z_j+t-qz(P_j)] .
\]
These restrictions are simultaneous with (8). None requires assuming the game impossible.

**PROVED · recovery after overpricing.** Write \(r=(\mu-qz)_+\), and \(c=(qz-\mu)_+\) on \(W\), zero elsewhere. Put \(d_j=(s_j-kz_j)_+/h\) on \(S\), zero elsewhere. There is a repair of exactly the kind in T39 (5) if and only if for **every** probability \(u\),
\[
 \min_{\tau\ge0}\left[(\delta+\sum r)\tau+
          \sum c_j((Bu)_j-\tau)_+\right]
                    > u^T d+r^TBu .                              \tag{12}
\]
For \(\eta\in[0,c]\) with mass at most \(\delta+\sum r\), maximize the least component of \(B^T(\eta-r)-d\). Separate against probabilities and fill the largest coefficients of \(Bu\) first. The scalar dual price of the mass limit is \(\tau\). Compactness gives the strict boundary in (12). This test lets the same added price pay all of its outgoing contacts. One can substitute any upper bounds from (10) for \(r\) and lower bounds for \(c\) in the *primal* repair if the mass budget is adjusted consistently. In particular, if \(\bar r\ge r,\ \underline c\le c\), a sufficient conservative test uses \(\bar r\) on the right, \(\underline c\) on the left and the budget \(\delta\) alone. The exact test uses the true saved mass.

### 4.2 PROVED · Sharp optimization over a protected interval or a polytope

For \(X\ge0,\ BX\ge1,\ 0\le y\le qX,\ \sum y\le1\), put
\[
 \sigma=BX-1,\quad w=B^Ty-LX,\qquad
 g=hw-\sigma+k(X-y)_S,\quad f_S=(hw-(k/q)y)_S .
\]
Strict positivity of \(g\) and of \(f\) on \(S\) gives the T39 joint lift. A slight increase of \(X\) makes \(\sigma\) strict and the filling lemma supplies total one. On algebraic matrices below we test these displayed linear signs directly, without invoking the graph filling or realization lemmas.

Let \(\mathcal X\) be any nonempty compact polytope of the allowed inputs. Write \(H_{\mathcal X}(a)=\max_{X\in\mathcal X}a^TX\). Normalize \(b,c\ge0,\ \operatorname{supp}c\subseteq S,\ \sum(b+c)=1\). With \(\tau\ge0\) define
\[
 E=hB(b+c)-kb_S-(k/q)c,\qquad
 a=q(E-\tau1)_+-hL(b+c)-B^Tb+kb_S .
\]
The **exact largest common margin** over \(\mathcal X\) is
\[
       \boxed{\quad \min_{b,c,\tau}\{\sum b+\tau+H_{\mathcal X}(a)\}.\quad}    \tag{13}
\]
Pair \(g,f\) with \(b,c\). The price coefficient is \(E\). For fixed \(X\) the maximum price contribution is \(\min_{\tau\ge0}[\tau+qX^T(E-\tau1)_+]\). First use minimax between the joint input-price polytope and the normalized row multipliers. For fixed multipliers interchange \(X\) and \(\tau\) by LP duality, or minimax for an affine function of \(X\) convex in \(\tau\). One may truncate \(\tau\) at \(\max(0,\max E)\). This proves (13). Positive parts can be replaced by upper epigraph variables since \(X\ge0\). All terms are linear after dualizing the support function.

For a single slack \(t\) at \(i\), take \(u=Ue_i\). **The full feasible shortening interval before price tests** is
\[
 X=z-r u,\quad 0\le r\le R=\min\{t,\min_{u_j>0}z_j/u_j\}.
\]
Every tight row stays tight. In (13) the support function becomes \(z^Ta+R(-u^Ta)_+\). A dual obstruction for the whole interval must therefore block both endpoints with the *same* multipliers. If \(C=u^TLu>0\), then \(Q(X)=m+Cr^2\). A first zero before \(\min(t,\sqrt{\delta/C})\) would violate proper validity. Thus the full shortening interval contains that protected segment. Positivity of \(C\) follows at a global minimum from two-sided local variation and the nonzero residue of its diagonal. The local excess changes as
\[
                 \sigma_i-kX_i=t-kz_i-(1-ku_i)r.               \tag{14}
\]
It need not decrease merely because \(t\) decreases. The reverse signs also change, which is why the full objective in (13) matters.

**PROVED · a scalar cutoff after shifting.** A useful intermediate test permits any shortening \(0\le r\le s\), with \(X=z-Ur\ge0\), but keeps the prices on the ray \(y=\theta\mu\). Put
\[
 \Theta(r)=\min\left\{\frac1m,\ \min_{j\in W}\frac{qX_j}{\mu_j}\right\},
 \qquad
 H_j(r)=\frac{(s_j-r_j-kX_j)_+/h-(LUr)_j}{(Lz)_j}.
\]
Here \(LUr\) denotes \(L(Ur)\). At a global minimum the denominators are positive. This ray works exactly when \(\Theta(r)>1+\max_j H_j(r)\). Indeed \(w=(\theta-1)Lz+LUr\), and with zero marked prices the requirements are \(hw>(s-r-kX)_+\). At \(\theta=0\) these are impossible since \(LX\ge0\), so no lower endpoint was lost. On one line the test is a minimum of affine functions against a maximum of affine functions, giving an explicit interval by pairwise comparison. The excess term there is the positive part of (14). For simultaneous shortenings it is a polyhedral test in \(r,\theta\).

More generally, if \(y_S=0\) but the prices on \(W\) can change arbitrarily, a necessary budget is
\[
       X^T(s-r-kX)_+ < h\big(\delta-r^TU^TLUr\big).
\]
Pair the strict reverse requirements with \(X\). Then \(X^TB^Ty=\sum y\le1\) and \(Q(X)=m+r^TU^TLUr\) since \(\mu^Tr=0\). This explains the competing effects of shortening. It can remove the local excess while consuming some of the original deficit. Formula (13) also permits prices on \(S\).

For arbitrary \(S\) use \(X=z-U r,\ 0\le r\le s,\ Ur\le z\). The added support term is the maximum of \(-(U^Ta)^Tr\) under these constraints. If \(U_+s\le z\) it simplifies to \(\sum_{i\in S}s_i(-(U^Ta)_i)_+\). For general signed shifts take \(X=z+d\ge0,\ Bd\ge-s\), intersecting with any large box for (13). Equivalently dualize the unbounded input domain directly. Its support is infinite if some \(a_j>0\), since \(B\ge0\), and otherwise equals \(\min\{-1^T\alpha:\alpha\ge0,\ B^T\alpha\le-a\}\). The same LP dual formula holds if the margin is bounded above, and dual infeasibility means the primal margin is unbounded. The primal always allows sufficiently negative margins. This describes the optimal shift, including all new slack supports of the input while keeping the *marked set* \(S\) fixed.

### 4.3 KILLED / PROVED · Two singleton controls with exact certificates

Both use \(q=3,\ L=3J-B-B^T\), unit diagonal in \(B\), nonnegative \(L\), and zero-based indices. **BARRIER.** Their off-diagonal entries have opposing positive directions and are nonintegral. Neither is claimed to be a legal graph or a global minimum over graphs.

**KILLED · sufficiency of complementary data even with positive slack curvature.** Take
\[
 10B=\begin{pmatrix}10&10&3\\14&10&17\\7&10&10\end{pmatrix},\quad
 1769z=(280,1453,120)^T,\quad1769\mu=(773,0,884)^T .
\]
Then \(1769s=280e_1,\ m=1657/1769,\ (U^TLU)_{11}=1769/700>0\), and the all-tight cost is one. The slack is below its cap but \(\mu_2>3z_2\). For any \(X,y\), the following row vector annihilates the indicated stack identically.
\[
 (196,0,665,\ 2994,\ 3916,0,448,\ 490,0,880,\ 812)
 \begin{pmatrix}3X-y\\1-\sum y\\\sigma\\g\\3w_1-2y_1\end{pmatrix}=0 .
\]
Thus even the joint test with arbitrary shifts fails. In particular merely paying the excess as in (12) cannot work here. This refutes a deduction from the complementary equations alone.

**PROVED · strict improvement with the protected line.** Now use
\[
 10B=\begin{pmatrix}10&22&23\\6&10&9\\7&8&10\end{pmatrix},
 \qquad 1139z=(562,467,372)^T,\quad1139\mu=(0,999,80)^T .
\]
Then \(1139s=1306e_0,\ m=1079/1139,\ Ue_0=(-7/4,-3/16,11/8)^T\), and \(C=1139/256\). Prices are strictly capped but \(t>2z_0+3\delta\) and \(z_0(t-2z_0)>\delta\). Even allowing a price on the marked row, no fixed-input solution exists. The **exact interval of successful shortenings**, with the two strict blocks and weak covering rows, is
\[
         \frac{9280}{304113}<r<\frac{38480}{713014}.
\]
The optimal common margin is \(1/90\) at \(r=3640/102510,\ y=(0,1/2,1/2)^T\). The successful interval lies within the protected segment. In particular movement helps before (14) reaches zero.

For reproducibility use variables \((1,y_0,y_1,y_2,r,\epsilon)\ge0\) and rows
\[
 R=(3X-y,\ 1-\sum y,\ \sigma_0,\ g_0-\epsilon,\ w_1-\epsilon,\ w_2-\epsilon,\ w_0-2y_0/3-\epsilon).
\]
The weak endpoints in the indicated variable order have integer numerators \((304113,0,144653,159460,9280,0)\) and \((713014,10251,162877,539886,38480,0)\), divided by the first coordinate. For minimizing \(r,-r,-\epsilon\) respectively, the nonnegative row multipliers on \(R\) are
\[
 \frac{(0,0,0,88,0,80,40,0,0)}{267},\quad
 \frac{(0,0,10,148,0,0,40,0,180)}{313},\quad
 \frac{(0,0,0,132,0,31,60,0,89)}{180}.
\]
Each weighted sum is at most the corresponding objective minus its attained minimum. Both endpoint certificates charge a strict row. Convex interpolation with the positive optimum fills the entire open interval.

**OPEN.** The controls separate implications of linear algebra. The reverse perturbation and neighborhood constraints have not forced (12) or a positive margin in (13) at every genuine slack minimum.

## 5. PROVED / OPEN · Fractional comparison with directed girth

Let now \(0\le A_{ij}\le1\) with loopless oriented support of girth greater than \(q\). Suppose \(H=K^{-1}>0\), and put
\[
 e=(1+1^TH1)^{-1},\quad p=eH1,\quad \lambda=eH^T1 .
\]
Then \(Bp=B^T\lambda=1,\ \sum p=\sum\lambda=1-e\). For comparison take probabilities \(x,z\) with
\[
 U=K^Tx,\quad V=Kz,\qquad U+kV\le0,\qquad kU+V\le0.             \tag{15}
\]
Assume proper threshold validity in both directions as in the question. In particular all proper induced sets have the weighted CH bound. The support is strong since restricting the strict witness \(H1\) to a terminal component would contradict this bound.

### 5.1 PROVED · An entrywise opposite-orientation inequality

For \(1\le l\le h\) write \(R_l(i)\) for vertices at positive directed distance at most \(l\) from \(i\). Choose row \(i\) of \(\Theta_l\) to be a probability on \(R_l(i)\) with internal \(B[R_l(i)]^T\theta\le1\). This exists by separation, since otherwise a probability on this proper set gives strictly positive internal \(K\)-scores. Define
\[
 a=k/q,\qquad t=a^h,\qquad T=tI+\sum_{l=1}^h a^{h-l}\Theta_l .
\]
Use \(T'\) for the corresponding matrix on reversal. Then
\[
 \boxed{\quad B^T+(k-t)I+TB\le qJ,\qquad
                   B+(k-t)I+T'B^T\le qJ .\quad}                 \tag{16}
\]
Indeed for any nonnegative vector \(v\) of mass \(m\) and \(c=Kv\), \(qv(R_1(i))\ge m-v_i+c_i\). Averaging on \(R_l\) and paying at most \(q\) times the mass of the next layer outside gives
\[
 qv(R_{l+1}(i))\ge k v(R_l(i))+m+(\Theta_l c)_i .
\]
Every \(R_{q-1}(i)\) avoids \(i\) and \(I_i\) by girth. Iteration and \((B^Tv)_i\le v_i+q(m-v_i-v(R_{q-1}(i)))\) give
\[
 B^Tv+(k-t)v+Tc\le kt m1 .
\]
Since \(T1=(t+q(1-t))1\), testing unit vectors proves (16). The argument works for signed scores \(c\) because the input is nonnegative. It uses neither an integral arc cost nor any ordinary inverse-Hessian assumption.

In particular \(B^Tp+(k-t)p\le(kt-qe)1\). Pair with \(p\) to obtain
\[
       (k-t)\|p\|^2\le (kt-1-qe)(1-e).
\]
The same holds for \(\lambda\). At three this says \(4\|p\|^2,4\|\lambda\|^2\le(1-9e)(1-e)\).

### 5.2 PROVED · A family of refinements of T39 (21)

For \(c,d>0,\ \eta,\xi\ge0\), require \(r=cp-(T')^T\xi,\ l=d\lambda-T^T\eta\) nonnegative. Put \(P=(r-kl)_+,\ Q_*=(l-kr)_+\). Then
\[
\begin{split}
 k[(c+d)e-kt\sum(\eta+\xi)]
 &+ z^T[B^TP+k(B+(k-t)I)\eta]\\
 &+ x^T[BQ_*+k(B^T+(k-t)I)\xi]\le\sum(P+Q_*).                  \tag{17}
\end{split}
\]
In fact \(k(r_iU_i+l_i V_i)\le-P_i V_i-(Q_*)_i U_i\). In the extreme ratios this is one of (15) times a nonnegative coefficient, and between them it is a nonnegative combination. Sum, using \(p^TU=\lambda^TV=e\), then bound \(T'U,TV\) above using (16) on \(x,z\). Zero multipliers recover T39 (21). For fixed proposed \(x,z\) one may retain the linear cone of coefficients instead of positive parts, requiring \(kr+Q_*,kl+P\) to be nonnegative and within factor \(k\) of one another, with \(P,Q_*\ge0\).

**PROVED · strict separation of the earlier model by the new inequalities.** As a calibration apply only the new cuts to T39 §6.3. At vertex 2 of that matrix the necessary inequality
\[
       3(B^Tz)_2+4z_2+2V_2+3\min_{j\in O_2}V_j\le4
\]
fails by \(981131223995744/53009985771177875\) on its stated comparison probability. Even the normalized right equalizer fails this test by \(440466755359071752/18308975543157548875\). With \(c=d=1,\ \xi=0,\ \eta=e_2/10000\) and row 2 of \(\Theta_1\) at vertex 4 (a sink of the two-label set), the left side of (17) exceeds its right side by \(122641402999468/99393723320958515625\). These are evaluations of the new necessary conditions only. The old model lacks girth.

### 5.3 PROVED · Continuous boxes over sampled supports

A positive fractional inverse already gives \(K(A)H1=1\). If \(G\) is the unit adjacency of its support or any legal completion, \(K(G)H1\ge1\). This would itself give a weighted CH failure on a legal graph. To see the ordinary implication, take a large multiple of the positive witness and round each coordinate to a positive integer \(N_i\equiv1\bmod q\) with bounded error. Use complete joins on arcs and internal steps \(1,\ldots,(N_i-1)/q\) around the \(N_i\)-cycle. The strict margin dominates rounding. Each closed score \(1+q d^+\) exceeds the total order and short cycles cannot wrap or cross cells. This explains the difficulty of a positive example even before imposing (15).

For any fixed support the **exact** maximum over all fractional weights of the max-min closed score on probabilities occurs at the all-unit corner, by entrywise monotonicity. Its value is
\[
 \max_{x\in\mathcal P}\min_i(B_Gx)_i
       =\min_{y\in\mathcal P}\max_i(B_G^Ty)_i ,
\]
where \(\mathcal P\) is the probability simplex. This optimizes over the entire continuous box. If the value is at most one, no rate choice in the box needs a subsequent inverse or deletion test.

At three, orders 7 through 16, the lab makes eight starts per order with eight trials each, preserving a Hamilton cycle, thinning other arcs and saturating legally. Incumbents maximize the exact value, then primeness, minimum outdegree, minimum indegree and arc count lexicographically. Matching integer witnesses certify each value. Of 495 distinct labeled strong saturated supports, 217 were prime. There were 297 values one, 102 on primes, and the largest value below one was \(1089/1094\). All boxes are excluded. The lab also certifies 230 individual local packings and rows of (16). **OPEN.** The supports are sampled. Neither monotonicity nor (17) excludes every putative legal fractional support.

## 6. PROVED / KILLED · Directed transport with correction and deletion

Here return to integral graphs. When using inverse images assume the positive-inverse equal-order branch, with both threshold assertions on proper deletions. For the local inequalities it suffices that the graph being tested has neither sources nor sinks. A source or sink itself precludes a strict game by the corresponding score.

Normalize a game obstruction by \(x,y\ge0,\ X=\sum x,\ Y=\sum y,\ X+Y=1\). Put
\[
 a_i=x_i+x(I_i),\quad b_i=y_i+y(O_i),\quad R^*_i=a_i-b_i .
\]
The dual says \(a_i+ky(O_i)\le X,\ b_i+kx(I_i)\le Y\). Thus
\(x_i,x(I_i)\le Y/k,\ y_i,y(O_i)\le X/k\), using an outgoing or incoming arc for the individual bounds. We charge \(k(R^*_i-R^*_j)\). The T39 costs are \(0,1,2-1/q,2\) at distance \(0,1,2,\ge3\) respectively. For an arc cancel \(x_i,y_j\) against the opposite sums. At a two-step intermediary the two rows imply \(x_i+y_j\le1/q\). At greater distance the singleton and neighborhood caps give 2.

### 6.1 KILLED · A smaller long-distance constant from girth and the game rows alone

For any \(d\ge3\) take the directed cycle of length \(N=d+2k+2\), with \(i=0,\ j=d\). Put mass \(1/(2k)\) at each of \(-k+1,\ldots,0\) in \(x\) and at each of \(d,\ldots,d+k-1\) in \(y\), modulo \(N\). There are at least two blank sites between the two intervals in each direction. When a predecessor contributes \(x\), neither the site nor its successor contributes \(y\), and the reversed assertion holds. Two same-color contributions total at most \(1/k\le1/2\), so both dual inequalities hold. Yet
\[
                   k(R^*_0-R^*_d)=2 .
\]
This works at *each* distance \(3,\ldots,q\). Even \(M\) is nonsingular. The constant modes have eigenvalues \(2-N\pm k\), and at any nonconstant Fourier mode the block determinant is \(2+2\cos\theta-k^2<0\). The cycle lacks positive \(H\), since \(K1=(q+1-N)1<0\). Thus this barrier concerns local costs and leaves room for global or incidence information.

### 6.2 PROVED · Long pairs with an incidence discount

Let
\[
 D=2-k(R^*_i-R^*_j)
  =k(\alpha+\alpha'+\beta+\beta'+A_0),
\]
where \(\alpha=Y/k-x_i,\ \alpha'=Y/k-x(I_i),\ \beta=X/k-y_j,\ \beta'=X/k-y(O_j),\ A_0=a_j+b_i\).
These terms are nonnegative. Cover \(I_i\setminus(\{j\}\cup I_j)\) fractionally by sets \(I_v\) for \(v\in O_i\) with total weight \(C\), and \(I_v\) for \(v\in I_j\) with total weight \(E\). The required coverage is at least one at each remaining label. For the first type the relevant mass is at most \(\alpha\) because \(i\in I_v\) and \(i\notin I_i\). For the second type \(x(I_v)\le X-ky_j=k\beta\). Thus
\[
 Y/k\le\alpha'+A_0+C\alpha+kE\beta,\qquad
 Y\le mD,\quad m=\max(1,C,kE).
\]
Also \(Y\ge y_j+y(O_j)=2X/k-\beta-\beta'\), so \(D\ge 2/[1+(k+2)m]\). Minimize \(m\) by LP. A reverse cover on the transpose at \(j,i\) gives \(X\le m'D\), and when both exist use \(D\ge1/(m+m')\) as well. Subtract the largest available discount from 2 and intersect with the old costs.

For example on a saturated support at three, distance at least three forces \(j\to i\). A predecessor \(u\ne j\) not hit by \(j\) either hits \(j\) or reaches it in two steps by saturation. Only middle vertices in \(O_j\cap I_i\) with no common exit with \(i\) can escape the forward cover. In \(C_7^{1,2}\), \(i=0,j=6\), both covers cost no weight, so \(m=m'=1\) and the cost drops to at most \(3/2\). This improvement uses incidences the bare distance cannot encode.

### 6.3 PROVED · Grouping endpoints uses every forbidden short cycle

For a set \(S\) of \(s\) distinct labels with an internal source \(i\),
\[
 k\sum_{l\in S} a_l\le kX+(s-1)Y.
\]
Indeed \(a_i\le X-\sum_{l\in S\setminus\{i\}}x_l\), while \(a_l\le x_l+Y/k\) for the other members. For a set with a sink, \(k\sum b_l\le kY+(s-1)X\). **Every set of size at most \(q\)** has both by girth. Consequently a unit of mass on each of \(s\) distinct positive endpoints and \(s\) distinct negative endpoints costs at most \(k+s-1\), a saving \(s+1-k\) over \(2s\). The two sets need not be disjoint. At \(s=k,q\) the discounts are one and two.

For a linear representation assign nonnegative vectors \(u_s,v_s\) with entries at most \(L_s\) and both totals \(sL_s\). Their joint charge is at most \((k+s-1)L_s\). Indeed after division by \(L_s>0\) each vector is a convex combination of indicators of \(s\)-sets. A fractional extreme point would have two fractional entries permitting opposite perturbation. Thus the grouped bound works without listing subsets. Larger actual sets with a source and a sink can be used separately.

At three even unequal pairing on the two sides helps. For a further pool with endpoint marginals \(\alpha,\beta\) of common mass \(m_0\), put
\[
 l=\min(m_0/2,m_0-\max\alpha_i),\qquad
 r=\min(m_0/2,m_0-\max\beta_i).
\]
The charge is at most \(2m_0-(l+r)/2\). Indeed \(l,r\) are the largest amounts of distinct pairs on each side. Pair the largest atom with all others if it exceeds half, otherwise use the preceding indicator decomposition. When \(X\ge Y\), each \(a_i,b_i\le Y\) by the singleton and row bounds. Using the two-point inequalities gives the upper bound
\[
        4Ym_0+(2X-3Y)l+(X-2Y)r .
\]
Its slope in \(X\) is \(-4m_0+5l+3r\le0\), so evaluate at \(1/2\). The opposite case follows by reversal. Lower choices of \(l,r\) are valid, so only upper linear constraints are needed.

### 6.4 PROVED · One LP with both corrected inputs

Use signed vectors \(a,b\) with \(r=Ha,\ l=H^Tb\), or impose \(Kr=a,\ K^Tl=b\) directly. For a signed correction \(d\) set
\[
 t=l-d\ge0,\quad z=r+d\ge0,\quad R=r-l-hd,\quad
 \sigma=\sum(r-l+d),\quad U=a+\sigma1-kd,\quad V=b-\sigma1+kd .
\]
By [Track C Turn 38 (31)](dag_turn38_uhp_datg.md), or expansion, the scores are \(U-(I+A)R,\ V+(I+A^T)R\). Require \(U,V\ge1\). Decompose
\[
 R=\pi1-\pi^T1+\sum_{s=k,q}(u_s-v_s)+\alpha-\beta
\]
with \(\pi\ge0\) and the preceding constraints, omitting the last pool except at three. Let
\[
 \mathcal T=\langle\pi,\mathcal C\rangle+
          \sum_{s=k,q}(k+s-1)L_s+
          [q=3]\big(2m_0-(l_{\rm pair}+r_{\rm pair})/2\big).      \tag{18}
\]
Here \(\mathcal C\) uses the best available pair bounds. If \(\mathcal T<k\), the graph admits a strict game. If \(M\) is nonsingular and \(t,z>0\), the endpoint \(\mathcal T=k\) suffices too. In fact a dual obstruction would imply
\[
 1\le x^TU+y^TV\le (R^*)^TR\le\mathcal T/k.
\]
The middle inequality is strict under the endpoint assumptions since a nonzero dual has a nonzero slack. Nonsingularity in the equal-order branch is T39 §6.2. The scores of the particular constructed inputs need not themselves be positive. The conclusion follows by excluding every dual. To implement strict tests maximize a common positive margin, or rescale homogeneous strict signs.

With \(d=0,\ a,b\ge1,\ \sum r=\sum l\), no group terms and the old costs, this contains T39 (22). For \(a=b=e1\) use scale \(e\) in place of one. At three, writing \(D=\|p-\lambda\|_1/2\), the discrepancy marginals \((p-\lambda)_+,(\lambda-p)_+\) give the sufficient condition \(2D-(l_{\rm pair}+r_{\rm pair})/2\le2e\). For any \(q\), uniform discrepancy over \(q\) endpoints on each side costs at most \((2-2/q)D\), regardless of distances.

**PROVED · common-zero scope.** For deletion \(j\), impose \(r_j=l_j=d_j=0\), enforce the lower bounds on \(U,V\) only off \(j\), and compute costs and transport on the deletion. Leave \(a_j,b_j\) free. This is exactly the displayed construction with the omitted inputs zero, including \(R_j=0\). Equivalently run the construction using the principal matrices without needing their inverses. Use the strict cost test unless endpoint assumptions are verified there. A successful test would force a strict game on the deletion. In Branch 1 that is impossible by the two proper threshold assertions and §1. Thus the LP is an exclusion test for a proposed Branch 1 configuration. A full-graph game alone supplies no such contradiction.

**PROVED · exact checks.** All 55 one-label deletions of the two old strict primes and the two half-contact graphs of §7 have nonnegative game duals. As a positive control outside legality, masks \((6,12,56,49,3,3)\) have \(\det K=127\). With \(r=l=(1,1,1,1,1,0)^T,\ d=0\), both output floors are positive, \(R=0\), and the last input pair vanishes. This control contains a directed triangle. **OPEN.** No universal Branch 1 contradiction follows from (18).

## 7. KILLED / PROVED · Half-contact apexes with unrestricted first-vector support

Let \(q=3,\ O_i=C\) be an induced cycle of length \(n=4\) or 5. Put \(I_*=I_i,\ D=F_i\), and write \(b_f=|I_f\cap C|,\ a_f=|O_f\cap C|\) for \(f\in D\). A half contact means \(b_f\le2\). No \(C\to I_*\) is possible. We distinguish exclusion by a restricted support from exclusion of the game itself.

### 7.1 PROVED · Exact contact tests and a threshold certificate

Here are sharp row tests for the proposed ansatz, allowing arbitrary weights on the predecessors. Use game-dual masses
\[
 x|_C=c_1 1/n,\quad x_i=d,\quad x|_{I_*}=\alpha,\qquad
 z|_C=c_2 1/n,\quad z_i=e,\quad z|_{I_*}=\beta,
\]
zero elsewhere. All are nonnegative, not all zero. Write their totals as \(X,Z\), and extend the Greek vectors by zero. Set \(u_j=x(I_j),\ v_j=z(O_j)\). The exact internal conditions on \(C,i,I_*\) are \(x_j+u_j+2v_j\le X,\ z_j+v_j+2u_j\le Z\), where
\[
\begin{array}{c|cc}
 &u_j&v_j\\ \hline
 i&\sum\alpha&c_2\\
 C&c_1/n+d+\alpha(I_j)&c_2/n\\
 I_*&\alpha(I_j)&e+(c_2/n)|O_j\cap C|+\beta(O_j).
\end{array}
\]
At \(f\in D\) the **exact contact envelope** is
\[
 \boxed{\quad (c_2/n)a_f+\beta(O_f)\le
 \min\{(X-u_f)/2,\ Z-2u_f\},\qquad u_f=(c_1/n)b_f+\alpha(I_f).\quad}    \tag{19}
\]
It follows by direct substitution in both game-dual columns. Optimizing these inequalities with \(X+Z=1\) is an LP. If nonuniform cycle masses are allowed, replace the corresponding counts by sums of the actual masses and use the actual single predecessor and successor on the cycle. No bound via a predecessor packing can give a stronger exact test on this support.

A useful entirely explicit case is \(c_1=1,\ c_2=1/2,\ \alpha=\beta=0\). Write \(A_*=\max_{u\in I_*}|O_u\cap C|\), zero on an empty predecessor set. Then it suffices and is necessary for this two-parameter family that some \(d\ge0\) satisfy
\[
 \begin{split}
 d&\ge \max_{f\in D}((a_f+b_f)/n-1),\\
 \max\left(0,\ 3/n+2d-1/2,\ 
              \max_{f\in D}[(a_f+4b_f)/(2n)-1/2]\right)
   &\le (1+d-A_*/n)/2 .                                         \tag{20}
 \end{split}
\]
Take \(e\) in the second interval, ignoring empty maxima. Orientation makes the first line automatic. For a pentagon, \(b_f\le2\) implies \(a_f+4b_f\le10\) since a nonempty proper parent set excludes its own vertices and at least one further predecessor from \(O_f\). Thus \(A_*\le1\) suffices with \(d=1/5,e=1/2\), with arbitrary predecessor cycles and \(D\to I_*\). For a square \(A_*=0,\ a_f+4b_f\le8\) suffices at \(d=0,e=1/2\). In particular that square test permits reverse arcs when they do not overload a two-parent vertex.

**PROVED · separate threshold envelope.** The following uses the stronger unsigned certificate, so it also handles a first threshold failure. Take a probability \(\nu\) on \(I_*\), \(B[I_*]\nu\le1\), supplied by proper weighted CH on the reversed predecessor graph if needed. Use \(a=(3/n)1_C,\ b=r1_C+t e_i+u\nu\) in (4), with \(r,t,u\ge0\). Let \(R_j=\nu(I_j)\) on \(C\). The following tests are exact for these weights.
\[
\begin{array}{rl}
 nr\le1,\qquad r+1/n\le1,\qquad
 (n-3)r+u(1-R_j)\ge3/n & (j\in C),\\
 t+r|O_j\cap C|+u\nu(O_j)\le1 &(j\in I_*),\\
 ra_f+u\nu(O_f)\le1,\qquad
 t+(n-a_f-b_f)r+u\nu(F_f)\ge3b_f/n &(f\in D).
\end{array}                                                       \tag{21}
\]
Indeed the only nonzero right sides in \(Fb\ge A^Ta\) are on \(C,D\), and \(F_j\cap I_*\) on \(C\) is the complement of the predecessor contacts there. These inequalities use the actual direction of the reverse contacts. One can optimize without fixing \(\nu\) by writing \(u\nu\) as a nonnegative vector of mass \(u\) satisfying the scaled packing constraints. With \(u=0\) no packing is needed.

For example with no predecessor exits to \(C\), take
\[
                 r=1/n,\qquad u=(6-n)/n,\qquad t=1-u/3.
\]
The sole exterior tests become
\[
 u\nu(O_f)\le1-a_f/n,\qquad
 u\nu(F_f)\ge (a_f+4b_f)/n-1-t .                               \tag{22}
\]
On a square a two-parent vertex requires gap fraction \(1/3\) if \(a_f=0\) and \(5/6\) if \(a_f=1\). On a pentagon this lower bound is zero for \(a_f\le1\), and \(1/3\) for \(a_f=2\). The outgoing bound must also hold. No condition on adjacency within \(D\) is needed. As usual one must apply a first-failure certificate on the actual first support, or assume all proper induced graphs valid. Sharpness in (19)–(22) means equivalence to the indicated certificate rows. **OPEN** whether any scalar contact cutoff is necessary for the graph assertions themselves.

### 7.2 KILLED · Even an unrestricted first vector cannot rescue the second support

Here are two explicit strong examples, one at each cycle length. In order, the blocks are
\[
                       C,\ P,\ H,\ i,\ u,\ D',\ r,\ s .
\]
Use a directed \(n\)-cycle on \(C=(c_j)\), a directed square on \(P\), a singleton \(H\) for \(n=5\) and the empty block for \(n=4\), and a directed \(n\)-cycle \(D'=(f_j)\). Other named blocks are singletons. The following are all remaining arcs, with joins complete and subscripts modulo \(n\).

* \(P\to H\cup\{i\}\), \(H\to\{i\}\cup C\), \(i\to C\), and \(u\to C\cup P\cup H\).
* \(c_j,c_{j+1}\to f_j\), and \(f_j\) sends to all of \(P\) and \(c_{j+2},\ldots,c_{j+n-2}\).
* \(f_0\to r,\ r\to P\cup\{f_2,s\},\ s\to C\cup P\cup H\cup\{u\}\).

The exact adjacency tests in the lab give zero diagonal, no opposite pairs, zero diagonal of the cube and complete reachability. The apex has predecessor set \(P\cup H\), and every vertex of its gap set receives either two or zero cycle arcs. Both predecessor graphs even admit the stipulated forward packing, by placing the uniform law on \(P\).

The table gives **per-vertex** inputs to \(M\) in block order.

| \(n\) | \(t\) | \(p\) | Minimum required score |
|---|---|---|---:|
| 4 | \(0,172,0,282,0,0,0,180\) | \(109,0,0,264,0,234,0,0\) | 4 |
| 5 | \(0,510,840,0,558,26,0,282\) | \(387,0,1005,0,0,761,0,0\) | 20 |

In both cases **every** first score and every second score on \(C\cup\{i\}\cup I_*\) is at least the last entry. Pairing with a nonzero game dual whose second vector is confined to that set is impossible. This kills even arbitrary first-vector support and nonuniform second-vector masses. The other second scores are negative. The lab provides separate, full nonnegative duals using exterior mass, proving no direct game on either graph. The construction does not refute game exclusion.

**PROVED · hereditary threshold validity of both examples.** The block \(P\) is a module. Contract it to one vertex. For threshold validity under substitution, apply the internal assertion in each cell at the clipped threshold after subtracting three times its external exit mass. Add the cross-gap terms to obtain the outer assertion. The square and all its nonempty induced graphs pass by the cycle rule or a sink. It remains to check every possible first induced failure on the contracted graph.

Such a failure is strong by terminal restriction. A pair with identical exterior predecessors is impossible. Keep the member of largest exterior exit mass, transfer both masses to it and erase the other. Exterior residuals are unchanged. The common incoming set makes the cross-gap cost nonincreasing. The original internal rows and gaps pay the squared clipped residual at the larger exterior exit mass by the pair threshold assertion at that shifted threshold. A pair has a sink. This would give a smaller failure. When all outgoing neighborhoods are acyclic the hereditary radius-one theorem of [Turn 33 §3](dag_turn33_trackA.md) supplies the assertion independently of (4). For completeness its fiber bound is recalled below.

The lab enumerates every support of the two contracted graphs. There are respectively 701 and 7,100 nontrivial strong supports, 420 and 3,548 after the identical-predecessor exclusion. Exactly 54 and 252 still require (4), and all have exact certificates. This is exhaustive for these examples. It also proves validity for arbitrary finite complete substitutions of them by hereditarily valid graphs.

**PROVED · fiber bound used in this enumeration.** In an acyclic-out-neighborhood graph select local sinks and hold at actual sinks. For a probability input let \(p_j=x(S_j)\) be the masses of the fibers, \(m=\|p\|\), \(K_0=(1-m^2)/2\). Let \(T_0,\Delta\) be the unordered gap products within and across fibers. One fiber gives a common sink. Otherwise induct on each fiber for radius one. With \(D_0^2=\|v\|^2+2T_0/3\), the internal bound plus external exit costs gives \(W_1\le mD_0+M_0\), where \(W_1\) is the mean in (1) at radius one. Here \(M_0\) sums \(x_i\) times the mass of the union of external exits of \(i\) and of its same-fiber successors. Testing the selected heads instead gives \(W_1\le mD_0+R_0\), \(R_0=\sum x_i x(O_{\sigma i})\). The exits of \(\sigma i\) are external gaps of \(i\) disjoint from the first union, by the sink choices also at the same-fiber successors. Charges follow walks of length at most two, so adjacent pairs cannot be charged both ways. Hence \(R_0\le2\Delta,\ M_0+R_0\le K_0+\Delta\). Split at \(\Delta=K_0/3\), using \(\Delta\le K_0\), to get
\(\min(M_0,R_0)^2\le4K_0\Delta/3\). Cauchy now gives \(W_1^2\le D_0^2+2\Delta/3\), as required.

## 8. PROVED / OPEN · Prime graphs and the first parallel round

At three the weak system is
\[
 0\le t\le1,\quad y\ge0,\quad Y=\sum y\le1,\quad
                     s=Bt-1\ge0,\quad Lt=B^Ty.                  \tag{23}
\]
Strict means \(Y<1\). In the original round test the two weak faces \(s_i=0,\ y_i=0\) separately for every \(i\). Each empty face forces the opposite equation. Impose the entire batch on (23) and retest strictness. Prime means that there is no proper nonsingleton set with uniform exterior incidences in both directions.

A forward testing probability on a block \(J_0\) means \(B_{J_0}^T\alpha\le1\). A reverse testing probability satisfies \(B_{J_0}\beta\le1,\ L_{J_0}\beta\ge1\), with a stated scalar replacing the latter lower bound when indicated. Averaging a covering row with the first probability bounds its internal contribution above by the input total. Testing \(Lt\le B^Ty\) with the second bounds the internal left side below by the input total and the internal right side above by the price total. Missing exterior joins can only improve these necessary inequalities relative to the largest allowed graph.

### 8.1 PROVED · The two previous strict primes have one structure

The two T39 examples have row masks
\[
 (6,92,24,368,96,449,384,773,513,23),\qquad
 (66,452,264,785,33,71,132,284,528,113).
\]
They are isomorphic. In the first write \(A_i=2i,\ B_i=2i+1\) modulo five pairs. In the second replace \(i\) by \(3i\bmod5\). The arcs are
\[
 A_i\to A_{i+1},B_i,\qquad
 B_i\to B_{i+1},A_{i+1},A_{i+2},A_{i+3}.
\]
Both have per-label \((t_A,t_B,y_A,y_B)=(51,1,0,40)/207\), giving \(s_A=0,\ s_B=256/207,\ 1-Y=7/207\). Each of the ten individual zero faces on the \(A\)'s is feasible, and both faces at every \(B\) are empty, checked exactly.

**Block extension.** Replace each vertex by a nonempty legal block, with arbitrary subsets of the above joins. Require only forward testing probabilities on the \(A\)'s and reverse testing probabilities on the \(B\)'s. Each individual vertex of \(B_i\) must send to *all* of two distinct allowed \(A\) blocks, which may vary with that vertex. Then the first round excludes the entire weak system, even without input caps and using \(Lt\le B^Ty\).

Write \(a_i,b_i\) for the two kinds of block input totals, \(S,T\) for their sums, and \(X,Y\) for the corresponding price totals, so \(X+Y\le1\) in this paragraph. Define \(e_i=a_i+3a_{i+1}+3b_i-1\ge0,\ E=\sum e_i=4S+3T-5\). Summing the five reverse tests on the \(B\)'s gives
\[
 3S+7T\le3X+4Y\le3+Y,\qquad 3+3E+19T\le4Y\le4 .
\]
For example each \(A\) block is a gap to one \(B\) in the complete quotient, and each \(B\) has two other gap blocks of type \(B\). With \(\sigma a_i=a_{i+1}\),
\[
 (I+3\sigma)^{-1}=(I-3\sigma+9\sigma^2-27\sigma^3+81\sigma^4)/244 .
\]
The sum of any two distinct rows of its numerator lies entrywise between \(-30\) and \(90\). Hence for \(i\ne j\)
\[
 a_i+a_j\ge\tfrac12-(30E+270T)/244
           \ge\tfrac12-270/(19\cdot244)>1/3 .
\]
Every \(B\)-vertex therefore has positive slack. The parallel batch forces all their prices to zero, contradicting \(4Y\ge3\). This argument does not require individual price faces to be empty in the extension.

### 8.2 PROVED · A five-layer result with a whole block of forced prices

In T39 §8.2 replace the singleton by a block \(D\). Use nonempty blocks \(D,H,R,U,C\), arbitrary legal interiors, complete \(D\to H,R\), and otherwise arbitrary subsets of
\[
              H\to R,\quad R\to U,\quad U\to C,\quad C\to H,D .
\]
Require reverse testing on \(D\), forward testing on \(H\) with upper bound \(\theta\), both tests on \(R,U,C\), and lower bound \(\kappa\) in the reverse test on \(C\). Either \((\theta,\kappa)=(1,1)\) or \((1/2,3/4)\) suffices. Use \(D,T,R,U,X\) for input totals and \(Z,W,P,Q_0,V\) for prices, of sum \(Y\). All the following quantities are nonnegative by the block tests.
\[
\begin{array}{lll}
 A_1=\theta T+3R-1,& A_2=R+3U-1,& A_3=U+3X-1,\\
 A_4=X+3(T+D)-1,& A_5=V+3Q_0-\kappa X-3R,& C_D=Z+3V-3U-D,\\
 C_R=P+3(W+Z)-R-3X,& C_U=Q_0+3P-U-3(T+D).&
\end{array}
\]
If a single \(D\) slack vanishes, \(3T+3R\le1\) and \(A_1\ge0\) force \(T=0,\ R=1/3\). Reduce \(\kappa\) to \(3/4\) in \(A_5\) and expand at \(T=0\). Then
\[
 432Y=115A_2+87A_3+144A_4+108(C_R+C_U+C_D+A_5)
                       +317R+346+108W>432 .
\]
Consequently all \(D\) prices vanish in the first batch. Now \(Z=0\), and putting \(\mathcal A=(A_1,A_2,A_3,A_4,A_5,C_D)\) with the original parameters, coefficient comparison gives respectively
\[
\begin{split}
 324(Y-1)&=(99,63,123,39,84,80)\cdot\mathcal A+108C_R+72C_U+179D,\\
 324Y-328&=(96,68,108,56,84,80)\cdot\mathcal A+108C_R+72C_U+4R+7X+128D .
\end{split}
\]
This excludes strictness. Neither caps nor exact stationarity are required, and the block \(D\) needs no forward testing probability.

### 8.3 PROVED · Strong strict primes of every order at least twelve

Take the ten-label graph with row masks
\[
                  (64,65,779,273,35,7,128,828,19,283).
\]
Add a set \(E\) of extra vertices. Every extra vertex sends to \(0,1,4,8\) and receives from \(7,9\). Type \(+\) receives additionally from 2, type \(-\) does not. There are no other exterior contacts. Use both types, with 10 of type \(+\), 11 of type \(-\). Allow any legal interior on \(E\) in which all other extras send to 10. The graph is strong. Legality follows from the base with each single type and the disjoint entrance and exit sets, which preclude any triangle through two extras.

Give \(t,y\), in units of \(1/270060\), on \(0,\ldots,10\) by
\[
\begin{split}
 &(101400,0,0,528,46527,2904,56220,71280,14365,1584,352),\\
 &(0,49908,0,0,0,43095,105276,59652,11725,0,352).
\end{split}
\]
Other coordinates are zero. Substitution gives deficit \(52/270060\) and slack \(217872/270060\) at each extra after 10. Only the incidence with 10 and the type can affect those rows. Thus these are strict examples.

In fact both original faces at 1 are empty. Put \(g=B^Ty-Lt,\ d=1-\sum y\). For each row below,
\[
             P^Ts+Z^Tg+v d-w f\le -c
\]
coefficientwise on the orthant, including the homogenized threshold. The multiplier vectors use \(0,\ldots,11\), then zeros.

* For \(f=s_1\), use \((v,w,c)=(24324,31308,12837)\),
  \(P=(37620,0,0,6693,6858,11094,6204,0,0,0,0,0)\),
  \(Z=(0,4245,2286,224,0,0,6693,5877,0,0,0,3639)\).
* For \(f=y_1\), use \((v,w,c)=(136701,62874,975)\),
  \(P=(35370,0,9060,0,16380,5640,33288,37938,0,0,0,0)\),
  \(Z=(28107,6660,7200,0,0,10800,36198,33501,0,8400,0,8000)\).

The coefficients at an additional vertex depend only on its type and one of the three possible incidences to 11, since both multipliers at 10 vanish. The lab verifies all six possibilities and the fixed coefficients. These inequalities require only \(g\ge0\). Either proposed zero face is impossible.

To obtain primes, order the extras by label, send larger to smaller, and make exactly the even labels type \(+\). The ten-label base is prime by the pair-closure check. A module meeting it twice must contain the base, then every extra by mixed exterior incidences. A module meeting it once and containing an extra would require an old label matching that extra on the other nine old labels, excluded for both types by direct inspection in the lab. An extra-only module has a single type by vertex 2 and is an interval of the transitive order. Alternation excludes nonsingleton intervals of one type. This proves the asserted infinite prime family.

### 8.4 PROVED · Prime-only annealing sample

At each order 10 through 22 start from the preceding alternating construction, truncated at 10 and 11 when necessary. Before an LP, test legality, strong connectivity, positive in- and outdegrees and primeness. Primeness is decided by closing each pair under all labels distinguishing current members by either incidence direction. A proper closure is a module, and a proper nonsingleton module contains the closure of any pair in it.

For a strict state compute all \(2n\) minima of \(s_i\) and \(y_i\) on the original weak polytope. A minimum of zero certifies the corresponding face, and a positive minimum is certified from both sides. Minimize lexicographically the largest minimum and the count of empty faces. At each of six steps per order try single-arc toggles in a seeded permutation, up to 90 positions, keeping the first strict admissible proposal for the acceptance test. Improvements and ties are accepted. For worse scores the rational threshold is \(T/(T+\Delta+1/100)\) where \(T=(6-\text{step})/30\) and \(\Delta\) is the increase in the first coordinate. The comparison uses a uniform integer divided by a million. Only strict states enter the annealing chain.

Of 305 distinct labeled LP inputs, 91 were strict and 43 proposals improved the current score. The least worst face minimum was \(1/2\). Of the 91 strict cases, 85 had a pair with both faces empty. **All 91** failed after imposing the original simultaneous implications. The two earlier primes were checked separately. In each of the other six, the forced equation \(y_1=0\) was the unique individually sufficient member of the batch. There was no survivor to test in a second round or full split. **OPEN.** The sample is concentrated around a structural family. No conclusion for every prime or every legal graph follows.

### 8.5 PROVED · All cutoffs, an arbitrary set of exterior groups and missing joins

There is a second mechanism at a directed \((q+1)\)-cycle. Write \(m=q+1\) here. Use a core \(c_j\to c_{j+1}\) modulo \(m\) and **possibly empty** groups \(E_j\). The contacts of every vertex of \(E_j\) with the core are precisely
\[
                c_j\to E_j,\qquad E_j\to c_{j+1},c_{j+2}.
\]
Between groups allow arbitrary subsets of \(E_j\to E_{j+1}\), and require a reverse testing probability on each nonempty legal interior. Independent groups of any sizes qualify. The graph is legal. Along a mixed cycle assign each step its forward change of index, using zero for an internal step. Each step of size two returning to the core is paired with an entrance step of size zero. The sum is a positive multiple of \(m\) at most the cycle length.

**Conclusion.** With (23) interpreted at this \(q\), every individual exterior slack is positive throughout the weak system. The first batch excludes strictness. If all groups are present, even the original system excludes strictness. There is always a weak solution, uniform \(t=y\) on the core with zero exterior weights. Thus when strictness occurs there is no double-empty pair. The argument does not require input caps.

Write \(a_i,u_i\) for core input and price, \(b_i,v_i\) for group totals, using zero for empty groups. Their respective sums are \(S,U,T,V\). Put \(X=S+T,\ D_i=a_i+b_{i-1}\). Core slacks and the exact core equations give
\[
 \begin{split}
 e_i&=a_i+qD_{i+1}-1\ge0,\qquad E=\sum e_i=mX-T-m,\\
 H_i&=h a_i+q(X-D_{i-1}-D_i-D_{i+1})
          -h(u_i+q u_{i-1}+qv_{i-1}+qv_{i-2})=0,\\
 mS+qT&=mU+2qV,\qquad E\le kV .
 \end{split}                                                     \tag{24}
\]
The last line uses \(U+V\le1\). For a present \(E_j\), its tested gap term outside the group contains the very same mass \(X-D_j-D_{j+1}-D_{j+2}\) as at \(c_{j+1}\), possibly more. The tested right side is at most \(v_j+qu_j+qv_{j-1}\). Subtract from the core equation to get
\[
               a_{j+1}\ge b_j+k v_j+u_{j+1}.
\]
The weaker \(a_{j+1}\ge b_j+k v_j\) holds even at empty groups. In particular \(T+kV\le S\) and \(X\le1+(T+kV)/m\le1+X/m\), so \(X\le m/q\). When all groups are present, summing the exterior tests gives \(qS+mT\le qU+mV\). Eliminate \(S-U\) by (24) to get
\((m^2-q^2)T+(2q^2-m^2)V\le0\). Both coefficients are positive, so \(T=V=0\) and \(U=S\ge1\).

For the general case rotate to a present \(E_0\). It suffices to prove \(q(a_1+a_2)>1\). First let \(q\ge6\) and suppose the opposite. Then \(a_1+2qa_2\ge1\) by \(e_1\ge0,\ b_1\le a_2\). Hence
\[
 a_1\le1/(2q-1),\qquad a_2\ge k/[q(2q-1)] .
\]
Since \(b_0\ge(1-a_0)/q-a_1\), the stronger inequality at \(E_0\) gives
\[
 q(u_1+v_0+v_1)\le 2qa_1-1+a_0+qa_2/k
                         \le a_0+2/(2q-1).
\]
The core equation at 3 gives \(u_2\le X/h\). Use \(D_1+D_2\le2/q,\ qD_3\le1+e_2\) in the core equation at 2. This yields
\[
 (q-1)X\le 3+e_2+h a_0+2h/(2q-1)-h a_2 .
\]
But \(qa_0\le1+e_{m-1}\), the two used slacks are distinct, and \(X\ge1+E/m,\ E\le S\le m/q\). Subtraction gives
\[
 0\ge q-1-2/q-3-h/q-2h/(2q-1)+hk/[q(2q-1)]
    =q-5-\frac{h(q+1)}{q(2q-1)}>0 .
\]
This contradiction proves the claim.

For the other cutoffs there are direct coefficient identities on the same group sums, independent of their sizes or internal incidence. Stack the rows
\[
 R=(e_0,\ldots,e_{m-1},1-U-V,
             (a_{j+1}-b_j-kv_j-[j=0]u_1)_{j=0}^{m-1}).
\]
In each line below \(\alpha R+\beta H+c(1-q(a_1+a_2))+1\le0\) coefficientwise on nonnegative variables, including the homogenized constant, with \(\alpha\ge0\). The lab checks by integer multiplication.

~~~text
q=3  alpha  74 141 0 74 105 216 324 0 33
     beta  -33 -24 -99 -2                         c=183
q=4  alpha  25 35 0 14 6 24 92 121 0 6 4
     beta  -2 -2 -14 1 -3                         c=54
q=5  alpha  54 70 0 19 17 9 44 260 321 0 8 6 6
     beta  -2 -2 -19 1 -3 -2                      c=117
~~~

Thus every present group forces all its individual prices to zero in the parallel batch. With \(V=0\), (24) gives \(m\le mS+qT=mU\), as required.

**PROVED · separate sample.** An additional seeded search attached vertices of the four types to the square, allowing legal random interior and consecutive-group arcs. It retained 244 strong prime trials, 214 with all types present. All admitted the weak square point and none admitted strictness, by direct exact LP certificates. The search did not require the reverse testing hypothesis and is separate from the strict annealing chain. The theorem above uses that hypothesis.

## 9. PROVED · Verification protocol and remaining scope

Run from this directory with

~~~bash
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn41_trackA_lab.py
~~~

The script imports read-only primitives from `dag_turn39_trackA_lab.py` and uses no network or data files. In a row mask, bit \(j\) indicates exit \(j\). Integer incidence, Boolean reachability, exact rational linear algebra and polynomial expansion check the displayed witnesses and identities. For LP searches HiGHS proposes a basis or a candidate. Reconstructed nonnegative integer columns at positive homogeneous scale certify feasibility. For a negative assertion on \(w\ge0,\ Lw\ge0,\ Ew=0\) the lab checks \(\alpha^TL+\beta^TE\le-d^T\) with \(\alpha\ge0\), proving \(d^Tw\le0\). For weak faces the target is the scale, for strict columns it is scale minus total price. Objective optima have matching feasible witnesses and supporting inequalities. The quadratic checks use exact linear minimization at the candidate gradient. Assertions stop the replay on reconstruction failure.

**OPEN · whole-plane status.** The two-cycle radius theorem and the support counterexamples settle the specified family questions. The selector theorem still permits a minimal obstruction with a more complicated fiber. The reverse estimates leave genuine slack minima outside the proved regimes. The fractional cuts and grouped transport are necessary or sufficient tests in the stated directions. They do not rule out every positive-inverse configuration. The half-contact examples require exterior dual mass, and the conditioning families do not classify all strict primes. Unrestricted CH at three and at general \(q\) remains unresolved.
