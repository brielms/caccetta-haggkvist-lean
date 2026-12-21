# Turn 44 · Whole-plane UHP in DATG

**OPEN · Unrestricted CH.** The results below impose necessary conditions on the first failures and give sufficient conditions on entire families. No step presupposes that a first failure exists. All failure orders may be infinite. The two branches concern the comparison of the last two orders, independently of whether the first inequality is strict.

**PROVED · Setup and inputs.** A legal graph is finite, loopless and oriented, of directed girth greater than the integer \(q\ge3\). Rows are tails. Use \(O_i,I_i,F_i\) for exits, predecessors and distinct nonneighbors, \(v(U)=\sum_{i\in U}v_i\) and \(G[v]=v^TGv\). Put
\[
 k=q-1,\quad h=q-2,\quad m=qh=k^2-1,\quad N=n-1,\quad J=\mathbf1\mathbf1^T,\quad
 F=J-I-A-A^T,\quad B=I+qA,\quad K=B-J.
\]
For fractional entries use the same formulas with legal positive support. We use [T32](dag_turn32_uhp_datg.md), [A33](dag_turn33_trackA.md), [T35](dag_turn35_uhp_datg.md), [T38](dag_turn38_uhp_datg.md), [T40](dag_turn40_uhp_datg.md), [A41](dag_turn41_trackA.md) and [T42](dag_turn42_uhp_datg.md). Labels in different sections are local. The [standalone lab](dag_turn44_uhp_datg_lab.py) implements the finite certificates and algebra checks. The arbitrary-order arguments are given here.

Write \(W=\sum w_i,\ r=b\mathbf1-Aw,\ 0<c<1,\ \delta=1-c,\ M=mc,\ \gamma=1+M,\ D=F+\delta I\). With nonnegative weights, the three orders from T40 §5 are
\[
 n_\Phi\le n_V\le n_{\rm CH}.
\]
They refer respectively to a nonzero zero of
\[
 \Phi_c=\|r_+\|^2-\|(r-cw)_+\|^2+D[w]/m-cb^2,\quad 0\le b\le W,
\]
strict failure of \(\|r_+\|^2+F[w]/m\ge b^2\) for \(b\ge0\), and \(Kx>0,\ x\ge0\). Here \(w=qx\) in the clipped test. For the first order one may use binary supports, since increasing arc rates decreases the gap cost and cannot increase the clipped difference. At fixed nonzero input \(\Phi_c/c\) strictly decreases in \(c\) by the maximization formula below, so validity at one is equivalent to strict positivity before one.

## 1. PROVED · Two caps

Use the minimum order, then least parameter, maximizing contacts and then weak contacts as in T38 §4. The input is positive with interior threshold. Write
\[
 s=(-r)_+,\quad t=(r-cw)_+,\quad l=(r+s-t)/c,\quad
 d=w-l,\quad z=\gamma l+d,\quad b'=W-b.
\]
Let \(S,T\) be the positive supports of \(s,t\) and \(E\) their common complement. T42 (23) gives
\[
\begin{aligned}
 \mathbf1^Tl=b,\quad b\mathbf1-Aw&=cl-s+t,&Dw&=M(A^Tl-t),\\
 \mathbf1^Td=b',\quad b'\mathbf1-A^Tz&=cd+s-\gamma t,&Dz&=M(Ad-s).
\end{aligned}                                                     \tag{1.1}
\]
The reverse uses weights \(z\), threshold \(b'\), upper set \(S\), lower set \(T\). Both orientations have the same contact set. These inputs and the positive semidefinite test below also apply at the first parameter on an induced-minimal binary counterexample to validity at one. They use only smaller-support validity, compactness and the local variations. In this local version there cannot be an earlier reverse zero or a reverse zero at this parameter on a proper subset. Otherwise take the earliest reverse parameter on that support and a minimum positive support there. The stationary reversal (1.1) produces a forward zero at the same parameter on that support, impossible. Hence the reversed zero is also a minimum, as needed for (1.5). Saturation among all graphs is unnecessary for §§1.1–1.4. Assumptions comparing the global failure orders below are invoked only at the global minimum order.

### 1.1. PROVED · Every directed cut has to pay, and \(mc>1\)

For any nontrivial partition \(U,V\), let \(G(U,V)\) be its unordered crossing gap mass and \(R(V,U)\) its arc mass from \(V\) to \(U\), weighting pairs by \(w_iw_j\). At onset,
\[
                   M R(V,U)>G(U,V).                            \tag{1.2}
\]
The same holds interchanging the sets, and on reversal with its own weights. Indeed complete a comparison graph with all arcs \(U\to V\). At \(b\le w(V)\) its value is \(\Phi_{c,V}(w_V;b)+D_U[w_U]/m\). At \(b\ge w(V)\) it is \(\Phi_{c,U}(w_U;b-w(V))+\gamma D_V[w_V]/m\), by expanding the upper clips. Both are positive. Restoring the original graph adds \(2G/m\) to the gap cost, can only increase the clipped difference on \(U\), and decreases it by at most \(2c R\) on \(V\), since its slope is at most \(2cw_i\). This proves (1.2).

Take \(V=O_i\) and average with weights \(w_i\). The only reverse arcs go from \(O_i\) to \(F_i\). Their averaged mass equals the averaged gap mass between \(I_i,O_i\), by counting the **same** directed two-step paths with nonadjacent ends, first by initial and then by middle label. All other crossing gaps are nonnegative. Every row has exits by (1.1), hence the strict inequalities imply \(M>1\). More precisely with that path mass \(P_2\) and the weighted triple mass \(H_1\) of unordered triples inducing just one arc, we have
\[
                      (M-1)P_2>H_1.                            \tag{1.3}
\]
The extra crossing gaps are precisely between \(O_i,F_i\). One can add \(\sum_i w_i^2 w(F_i)\) to the right by using \(V=O_i\cup\{i\}\), with the same reverse mass. These cuts are proper by (1.1). Independently, recursive use of the averaged cut yields a linear order with total backward mass at most the unordered gap mass on any legal weighted graph. In a subproblem with sinks place a sink last, otherwise choose a cut with reverse mass at most its gap mass, order \(U\) before \(V\), and recurse. Each pair is charged at most once.

### 1.2. PROVED · Theorem 1, at least \(q+1\) contacts

We prove
\[
                            \boxed{|E|\ge q+1.}                 \tag{1.4}
\]
Use the T38 §4 positive semidefinite form
\[
 Q(v,g)=D[v]+m\|(g\mathbf1-Av)_E\|^2
      +2M v_T^T(g\mathbf1-Av)_T-Mc\|v_T\|^2-Mg^2.             \tag{1.5}
\]
It follows by freeing the optimizer on \(E\) in
\[
 \Phi_c/c=\max_{0\le f\le w}\{D[w]/M-b^2+2f^Tr-c\|f\|^2\}.
\]
The resulting homogeneous quadratic, after multiplication by \(M\), dominates the true value locally, with equality at zero. Its threshold coefficient forces \(E\ne\varnothing\). Two distinct labels with identical sets of incoming contacts must be adjacent, by putting \(v=e_i-e_j,g=0\) on a gap. The same holds for outgoing contacts by reversal.

Suppose \(|E|\le q\). Its directed acyclic graph has a unique source \(a_0\) and a unique sink \(b_0\), by the equal-signature rule. There is a predecessor \(y\) of \(a_0\) in \(T\), since \(Dw>0\) forces a positive \(l\)-predecessor. This \(y\) must itself receive from a contact. Otherwise on the coordinates \(a_0,y\) with \(g=0\), (1.5) has matrix
\(\left(\begin{smallmatrix}\delta&-M\\-M&\delta-Mc\end{smallmatrix}\right)\), impossible since \(M>1\). Every contact is reachable from \(a_0\), so any contact sending to \(y\) is at distance at least \(q-1\) within \(E\). Thus \(|E|=q\), with contacts inducing precisely a directed path \(e_1=a_0,\ldots,e_q=b_0\). There can be no shortcut. The cycle through \(y\) has length \(q+1\) and is chordless. Reversal forces a distinct \(x\in S\) also satisfying \(e_q\to x\to e_1\). Both have just these contact incidences, and they are adjacent.

Here is the quadratic obstruction to both orders of the two intervening labels. We give the small polynomial certificates in detail so that their signs are reproducible for **all real \(q\ge3\)** in the algebraic part. Put
\[
 v_E=(a,b,r,\ldots,r),\quad v_y=t,\quad v_x=p-t,
\]
where the trial scalars are local to this calculation. Take all other entries zero initially. If \(y\to x\), (1.5) becomes
\[
\begin{aligned}
 L={}&(a+b+(q-2)r+p)^2-2[ab+br+(q-3)r^2+rp+pa+t(p-t)]\\
 &-c[a^2+b^2+(q-2)r^2+t^2+(p-t)^2]\\
 &+m[(g-b)^2+(q-2)(g-r)^2+(g-p)^2]
 +2Mt(g-a-p+t)-Mct^2-Mg^2 .
\end{aligned}                                                   \tag{1.6}
\]
Write \(L_0=L|_{b=p=g=r}\), and \(M_0=1+(q-3)/(4(q-2))\).

* If \(x\to y\), the restriction \(L_0+2Mt(r-t)\) fails positive semidefiniteness for \(M\ge1\).
* If \(y\to x\), the restriction \(L|_{g=r}\) fails for \(M\ge M_0\). Thus only \(1<M<M_0\) needs checking.

Write \(b_{\rm original}\) for the onset threshold. In the latter order \(w(O_x)>b_{\rm original}>w(O_y)\) since \(x\in S,y\in T\). Some \(j\in O_x\setminus O_y\) must exist. It is outside \(E\cup\{x,y\}\), and \(j\to y\) would make a triangle. Its only possible outgoing contacts are \(e_1,e_2\), since \(x\to j\to e_i\leadsto e_q\to x\) has length \(q-i+3\). Put \(v_j=u\). The following exhaust the cases.

1. **No incoming contact.** By the empty signature of \(e_1\), \(j\to e_1\), and the same two-coordinate minor forces \(j\in S\). It also hits \(e_2\), since otherwise it has the outgoing signature of its nonneighbor \(y\). Use \(L_0+\delta u^2+2u(t+(q-2)r)\).
2. **No outgoing contact.** Reverse, naming the reversed upper bridge \(y\) (old \(x\)) and the reversed lower bridge \(x\) (old \(y\)), and reverse the path order. Now \(j\in S\) in these coordinates by the same minor, and \(j\to e_1\). It sends to the new \(y\) and misses the new \(x\). With \(D_0\) the number of contacts other than \(e_1\) nonadjacent to \(j\), use \(L_0+\delta u^2+2u((1+D_0)r-t)\).
3. **Both signatures nonempty.** A predecessor of \(j\) followed by \(j\to e_1\) could only be \(e_q\). In that case \(j\) has the incoming signature of \(y\), impossible, since any other predecessor shortens the cycle. With only \(j\to e_2\) the sole possible predecessor is \(e_1\), by girth. For \(i=[j\in T]\) use
\[
 L+\delta u^2+2u((q-2)r+t)+m(2u(b-g)+u^2)
                +iM(2u(g-b)-cu^2).
\]
These restrictions all fail positive semidefiniteness in the indicated range.

**PROVED · Polynomial sign certificate.** Here and in the lab's \(\mathsf{cap\_path}\) put \(c=M/m\) and take the matrix of each displayed form multiplied by \(m\), i.e. half its Hessian. The following is a coefficient test with no root estimates. For the first two restrictions and the two in case 3, use the variable lists
\[
 (a,t,r),\quad (a,b,t,p,r),\quad (a,b,t,u,g,p,r)
\]
respectively. At \(M=0\) all leading principal minors have positive constant and nonnegative coefficients in \(X=q-3\). At the indicated endpoint \(1,M_0,1,1\), respectively, the determinant is negative. In reduced form the denominator has positive constant and nonnegative coefficients in \(X\). The numerator has negative constant and nonpositive coefficients, with the following change of variables only for the last numerator \(f(X)\), of degree \(d_f\). Both \(f(2+U)\) and \((1+U)^{d_f}f(2/(1+U))\) have this negative sign pattern. This covers the half-line. For each fixed vector the form is concave in \(M\), since its quadratic term comes only from \(-Mc\|v_T\|^2\). Thus positive semidefiniteness at or beyond an excluded endpoint is impossible by interpolation from zero.

For cases 1 and 2 use \((a,t,r,u)\). In the determinant of degree \(d_f\) in \(M\), put
\[
 M=1+\frac{(q-3)U}{4(q-2)(1+U)},\qquad U\ge0 .
\]
Multiply by \([4(q-2)(1+U)]^{d_f}\) and put \(q=3+X\). The resulting polynomials in \(X,U,D_0\) have respectively 96 and 270 nonzero coefficients, all negative, including the constant. This proves the remaining signs. All coefficient assertions are verified by exact polynomial determinants in the lab. This completes the contradiction and proves (1.4).

### 1.3. PROVED · The two packings and the exact degree window

Set \(u=\sqrt\gamma,\ \alpha=1+u,\ B_\alpha=I+\alpha A,\ L=ul+d,\ R=ub+b'\), and let \(d_i^+,d_i^-\) be the outdegree and indegree. Here \(1<u<k,\ \alpha<q\). Both errors have positive coefficients in the following identity.
\[
 u B_\alpha w+B_\alpha^Tz-\alpha R\mathbf1
       =\alpha\{\delta L+(u-1)(s+ut)\}.                         \tag{1.7}
\]
Indeed \(B_\alpha w-\alpha b\mathbf1=d-(\alpha c-1)l+\alpha(s-t)\), with reverse expression \(\gamma l-(\alpha c-1)d+\alpha(\gamma t-s)\). Also \(u w+z=\alpha L\). In particular even a **common** probability packing at cutoff \(\alpha\) is impossible, by pairing with (1.7). A packing at \(q\) would suffice.

If \(n_\Phi<n_{\rm CH}\), minimax gives separate probabilities \(B^T\eta\le\mathbf1,\ B\xi\le\mathbf1\), using weighted CH in both orientations. Put \(f=\mathbf1-B_\alpha^T\eta,\ g=\mathbf1-B_\alpha\xi,\ \nu=\alpha c-1\). Necessarily
\[
\begin{aligned}
0={}&u f^Tw+g^Tz+(u^2\xi-u\nu\eta)^Tl+(u\eta-\nu\xi)^Td\\
   &+\alpha(u\eta-\xi)^Ts+\alpha u(u\xi-\eta)^Tt .               \tag{1.8}
\end{aligned}
\]
This follows by pairing the two expressions separately and using \(uW+\sum z_i=\alpha R\). Both slacks are nonnegative, and their weighted sum is strictly positive since \(\alpha<q\) and the graph is strong. Hence there are no such packings with \(\eta\le K_0\xi,\ \xi\le K_0\eta\), where
\[
                   K_0=\frac{u}{\max(1,\nu)}>1 .
\]
More locally the ratios need only control the negative coefficients on the actual supports in (1.8). In particular the two probabilities need not have the same support in that test.

Sum (1.7), without using either packing. This gives
\[
 u\sum d_i^- w_i+\sum d_i^+z_i=(n-c)R+(u-1)(\|s\|_1+u\|t\|_1).
                                                                    \tag{1.9}
\]
For an outregular graph of degree \(d_0\) with \(n_\Phi<n_{\rm CH}\) put \(\sigma=N-qd_0\ge0,\ H_0=\sigma+\delta+(k-u)d_0\). The uniform probability is a choice for \(\xi\). For \(r_0=b/W,\ L_0=R/W=1+(u-1)r_0\),
\[
 \boxed{\quad
 u(\Delta_- -d_0)= H_0L_0+
 \frac{u-1}{W}(\|s\|_1+u\|t\|_1)
       +\frac uW\sum_i(\Delta_- -d_i^-)w_i .\quad}                \tag{1.10}
\]
The last term is strictly positive, since otherwise (1.10) is impossible. For \(n_\Phi<n_V\) the middle term exceeds
\((u-1)\sqrt{\delta}\,L_0\).
In fact put
\[
 P_+=\delta(b^2+\|w\|^2/m)+
 \max_j\frac{((A^Tt)_j+ct_j+\delta w_j/m)^2}{|I_j\cap(E\cup T)|},
\]
and define \(P_-\) using \(A^T,z,b',s,E\cup S\) in place of \(A,w,b,t,E\cup T\). T42 (25)–(26) give the sharper lower bound \((u-1)(\sqrt{P_-}+u\sqrt{P_+})/W\). This follows by testing a single positive coordinate addition in clipped validity, using (1.1) for the linear term and optimizing the ray. The denominators are positive by (1.1).

For an upper bound on \(\Delta_-\), put \(J_q=\sum_{j=0}^{q-2}(k/q)^j\). Then
\[
 N-J_qd_0\ \ge\ \Delta_-\
 >d_0+\frac{1+(u-1)/(2+3M)}u
       \left[H_0+\mathbf1_{n_\Phi<n_V}(u-1)\sqrt{\delta}\right]. \tag{1.11}
\]
Indeed \(b/W\ge1/(2+3M)\) by reversing the margin in §1.5. For the upper bound the punctured out-ball of radius \(i\) has size \(a_i\), where \(a_1=d_0\) and \(a_{i+1}\ge d_0+(k/q)a_i\) up to radius \(q-1\). Use weighted CH on that ball with unit weights, finding an internal outdegree at most \((a_i-1)/q\), and girth to forbid a return to the center. At radius \(q-1\) all predecessors are excluded. At three a sink in every outgoing neighborhood allows \(J_3=2\), since the chosen successor's exits are disjoint. In the strict clipped-order gap \(\sigma=0\) is excluded independently. Indeed at \(\sigma=0\) the uniform law is tight and clipped validity forces balance by the zero derivative, contradicting (1.7).

**BARRIER / OPEN.** Equations (1.8)–(1.11) are joint restrictions. As \(c\uparrow1\), the guaranteed ratio tends to one, and the error lower bounds alone can vanish. They do not exclude all outregular first zeros. No assertion of realizability of the remaining degree window is made.

### 1.4. PROVED · Hereditary extensions and an exact endpoint search

**A packing class at every cutoff.** Suppose every nonsingleton strong induced subgraph contains an induced directed cycle of length \(a\) such that each outside label hits and receives from at most \(\lfloor a/q\rfloor\) sites of the cycle in each direction. The uniform probability on it packs both orientations at \(q\), since \(a\ge q+1\). Thus \(\Phi_1\ge0\) throughout. Indeed any induced-minimal failure is strong by T40 §5.1 (complete the joins between components first) and has a first parameter, contradicting (1.7). This includes every legal graph formed by replacing **every arc** of any loopless digraph by a path of length at least two with private internal vertices. A directed cycle necessarily traverses whole paths. An original vertex outside the cycle cannot be adjacent to an internal site on it, and an internal vertex has at most one neighbor in each direction. The argument works on induced restrictions, which can omit vertices of unused paths. This gives arbitrary branching and unrestricted underlying treewidth. By T42 §5.3 the class, the round class, and all other valid graphs can be mixed by complete substitutions, followed by arbitrary rate thinning or vertex deletion.

**Endpoint principle.** On an induced-minimal failure at \(c=1\), also with legal fractional rates, normalize **\(b=1\)** and minimize over \(w\ge0,\ W\ge1\). There is a negative minimum with positive weights and \(W>1\). To see attainment, consider negative inputs. Every label has a gap of positive coefficient, since a gap-free label partitions the others into predecessors and exits with no arc from exits to predecessors, incompatible with strength. Strength follows as above by comparing to a complete one-way join of two smaller valid graphs. Also \(\Phi_1\ge0\) at \(W=1\) by the endpoint formula. If a coordinate \(w_i\) diverges, \(F[w]<m\) forces a gap neighbor \(j\) to have \(w_j\to0\). Erase \(j\), keeping \(W\ge1\). The increase of all other clipped differences is at most \(2n w_j\) by their slopes at residuals at most one. The gap saving is at least \(2F_{ij}w_iw_j/m\), eventually larger, contradicting smaller-support validity. This bounds the entire negative set. A vanishing input coordinate cancels its own row, giving positivity of the minimizing input coordinates.

Maximize \(|E|\) among the minima. With \(P_T\) the diagonal indicator, put
\[
 H=F+m A_E^TA_E-m(P_T A+A^TP_T+P_T),\qquad
 h_0=m(A_E^T\mathbf1-\mathbf1_T).
\]
Here \(A_E\) keeps the indicated rows. Then
\[
 H\succ0,\qquad Hw=h_0,\qquad
             m\Phi_1=m(|E|-1)-h_0^Tw .                         \tag{1.12}
\]
Indeed the relaxed quadratic is \(H[w]-2h_0^Tw+m(|E|-1)\), a local upper bound touching at the minimum, as in (1.5). A null direction stays at its minimum while the strict rows retain their signs and the input stays interior. The true value cannot go lower. Thus it must agree, and all old contacts stay in their intervals by strict concavity of the optimizer. Following the line reaches a new contact or a forbidden boundary since the negative set is bounded. This proves definiteness. In particular
\[
    \sum_{i\in E} A_{ij}^2>[j\in T]\qquad\text{for every }j .    \tag{1.13}
\]
Thus \(E\) itself contains a cycle, and every upper error has at least two incoming contacts. This is a separate endpoint theorem. It does not identify the minimizer with the earlier first-parameter zero.

**Private successors.** Suppose clipped validity is hereditary, and in each nonsingleton strong induced subgraph every vertex of indegree at least two has some successor of indegree one, with both degrees taken there. Then \(\Phi_1\ge0\). For a minimal failure every such vertex must belong to \(E\) by applying (1.13) at its private successor. Consequently \(T\) is empty, contradicting clipped validity. In particular this applies at three and four on acyclic-out-neighborhood graphs satisfying the private-successor condition, using A33's local reduction. A different sufficient test is that every nonsingleton strong induced subgraph has either the cycle packing above or this private-successor property with clipped validity there. **OPEN** for arbitrary acyclic out-neighborhoods and arbitrary four-clique-free graphs.

**PROVED for the sampled matrices only.** The lab starts with the legal ramp from T42 §5.3 and eleven seeded greedy saturations of Hamilton cycles. It tests the twelve binary instances and two independently thinned matrices per instance. For each matrix it enumerates every possible \(E\), discards violations of (1.13), and tries every remaining off-support, \(S\) or \(T\) choice. A zero exit on the chosen support is impossible at a minimal failure. Leading positive pivots and fraction-free elimination verify (1.12), then exact fractions check positivity, threshold, all clips and the original value. Rejecting an indefinite or singular block loses no minimal failure, even at clip ties, by the preceding proof. The search found 1,298 retained contact blocks, 23,781 systems, 1,249 positive definite systems and 482 feasible stationary columns, none negative. No feasible column here had a strict error. Two additional batches on the same supports use strongly skewed rates and mostly unit rates. They retain 178 and 5,389 systems with 4 and 126 feasible columns respectively, again without strict errors or negative values. Across the full experiment this gives 29,348 systems, 1,540 positive definite solves and 612 feasible stationary columns. These are global sign checks over **all weights and thresholds on the selected matrices**, with multiplicities across instances. In fact binary validity already covers the entire corresponding thinning boxes. **BARRIER** for extrapolating from these supports.

### 1.5. PROVED · Both maximum degrees are linear at the first zero

There is an unconditional one-sided density bound in **each** orientation, even if the opposite maximum degree is nearly the order. With \(C_1=2+m\),
\[
          n<(278+64m) C_1\min(\Delta_+,\Delta_-).
\]
This is a different restriction from T42 (27), whose constant on the larger degree remains much stronger.

**Proof.** First, the complementary threshold has a universal margin
\[
          b'\ge\frac{\gamma W}{2+4M}>\frac W4 .
\]
Indeed \(Dz=M(Ad-s)>0\) entrywise by \(1-c>0\) and \(z>0\). Each \(i\) has an exit \(j\) with \(d_j>0\), so \(t_j=0\) and \(z(I_j)\le b'\) by the reverse row equation. Also \(z(F_i)\le Mb'\) everywhere. The lack of directed triangles gives \(\{i\}\cup I_i\subseteq I_j\cup F_j\), so \(z_i+z(I_i)\le\gamma b'\). Choose \(i\) with \(z(O_i)\le z(I_i)\) by averaging with weights \(z_i\). Hence \(\gamma W-Mb'=\sum z_i\le(2\gamma+M)b'\), as claimed.

Normalize \(W=1\), and put \(D_+=\Delta_+\). From \(Dw=M(A^Tl-t)\),
\[
        \mathbf1-Aw=cw+A^Tz-Mt,\qquad
        \sum_i(1-w(O_i))\le c+D_+\sum z_i\le C_1D_+ .
\]
We use the pair rearrangement of §4.1 with the following constants and cost checks. Suppose \(n\ge(278+64m)C_1D_+\). Take \(H\) to be rows missing at most \(1/256\) in \(w\)-mass, \(P=\{i:s_i<1/8\}\), \(h_0=|P|+3\), and \(a=64m C_1D_+\). Then \(|P|\le8C_1D_+\), \(h_0\le11C_1D_+\), \(|H|\ge a+2h_0\) and \(H\cap P=\varnothing\). By counting directed pairs, some row of \(H\) hits at most half its mass internally, so \(w(H)\le1/128\). This uses no CH assumption.

Choose the \(a\) heaviest labels of \(H\) with minimum mass \(\lambda\), and reweight \(h_0\) disjoint pairs of other labels of \(H\) exactly as in §4.1. For each exterior row in \(P\) its own weight is fixed. The expected rise of the first clipped square is at most \(h_0\lambda^2\), and the subtracted clipped square has nonpositive expected contribution to the change by convexity before subtraction. All surviving rows outside \(P\) stay clipped to zero. The only extra cost in \(D[w]/m\) over the gap term is the diagonal. The expected increase of the sum of squares in a pair of masses \(x,y\) is \(2xy\). Fix a realization costing at most
\[
       (|P|+2(1-c)/m)h_0\lambda^2\le99(C_1D_+)^2\lambda^2 .
\]

Split off the \(a\) equal pieces pointing to their respective remainders as in §4.1. Their total mass is \(U=a\lambda\). Splitting can only decrease the diagonal cost, and both copies keep external exits above threshold. Each piece initially misses at most \(1/256+w(H)\le3/256\) in exterior mass. Remove all arcs among pieces and use (4.3a), freezing at missed mass above \(1/16\). Every piece has exit mass at least \(1-U-1/8>b\). At most \(3a/16\) freeze and at most \(D_+\) others retain predecessors. Discard the empty available pieces and reduce support as in §4.1 to \(|P|+2\) or fewer. This preserves the necessary exterior residuals, since rows outside \(P\) can lose at most \(w(H)+U<1/8\). The total remaining weight is at least \(1-U>b\), so the threshold is still admissible.

On the pieces alone the final \(D\)-form is at most \(U^2/16\), including the diagonal, since \(D\le J\) entrywise. Before removing their internal arcs even the gap form alone was at least \(U^2-(1+2D_+)\lambda U\). Consequently we save more than \(U^2/(2m)\), exceeding the reweighting cost. The new order is at most \(n-h_0+|P|+2<n\), and \(\Phi_c<0\) there, impossible by continuity from parameter zero and the definition of \(n_\Phi\). Apply the same argument to the reversed zero \((A^T,z,b')\) to obtain the other degree bound. \(\square\)


## 2. PROVED / KILLED · Relay at three

Use the actual positive off-diagonal support of \(0\le L\le B/3\), with \(p>0,\ Lp=\mathbf1/3,\ P=\sum p_i\). For \(x=p_X\) extended by zero, put
\[
 b_i=3P-1-3(L^Tp)_i-3(Lx)_i,\qquad 3C(X)=\sum_i x_i b_i.
\]
Mark \(i\in X\) if \(b_i<p_i/2\). A negative cut has \(p(X)<1\) by T40 §1, hence every row there has exits. Write \(D=B/3-L,\ \delta=Dp,\ \delta^X=Dx,\ \epsilon=D^Tp\). Direct expansion gives
\[
 b_i=p_i-1+3[p(F_i)+p(O_i\setminus X)+\delta_i^X+\epsilon_i],
 \qquad p(O_i\setminus X)+\delta_i^X\ge\delta_i.
 \tag{R1}
\]
In particular \(b_i\ge 2p_i-2+3p(O_i\cup F_i)\). All-cut results here apply to \(C(V)=P(P-1)\). When valid independently of \(p,L\) on a support, they imply weighted CH there by the positive perturbation and row scaling in T42 §1.

### 2.1. PROVED · Two replacements for the circulation test

**Local packing.** A row admitting a probability \(\mu\) on \(O_i\) with \(B^T\mu\le(3/2)\mathbf1\) has \(b_i\ge2p_i\) for every cut containing it. Indeed \(B^T\mu\) is supported in \(O_i\cup F_i\) by girth, and \(1\le\mu^TBp\le3p(O_i\cup F_i)/2\). This includes two nonadjacent exits with disjoint exit sets, by using equal prices. It also includes a terminal induced cycle of length \(d\ge4\) when no exterior vertex receives from more than half its sites. Uniform prices have internal score \(4/d\). Thus **all cuts pass if each sinkless row admits the local packing**, by T40 (2) on the remaining marked rows. Arbitrary overlap among cycles is allowed. For a nonsingleton positive tight probability the same hypothesis forces the interval by the equality case of T40 (2).

**Triangle-free targets need no cycle cover.** Recall T42 (1). A block has tails \(S\) with a common terminal component \(H\) in their out-neighborhoods. Use \(Z=\bigcup_{a\in H}(O_a\setminus H)\), \(\theta=1-3p(Z),\ e=p(H\setminus X),\ z=(\theta-e)_+,\ v=x(S)\). For \(i\in S\cap X\), let \(m_i=p(O_i\cap S),\ f_i=p(F_i\cap S)\), with superscript \(x\) for restriction to \(X\). Then
\[
 3Q_i=b_i-p_i+\theta,\quad c_i=3Q_i-e-m_i^x-f_i^x/2,\qquad
 \sum_S x_i(b_i-p_i/2)=\tfrac12(v-z)^2-\tfrac12z^2+v(e-\theta)_++\sum_S x_i c_i .
\]
Here \(c_i\ge0\) by T42 §1.1. If \(i\to a\) in \(S\) has no common successor in \(S\), then \(3Q_i\ge p_i+3m_i-p_a\ge p_i+2m_i\) by T42 (2). Average with \(3Q_i\ge3(e+f_i)\) to get
\[
                       c_i\ge (p_i+e)/2+f_i^x .                 \tag{R2}
\]
The eligible exit can be outside \(X\). For an underlying triangle-free \(H'\subseteq S\) with such an exit for each member, set \(M'=\sum_{i\to j\text{ in }H'}x_i x_j\). Then
\[
 \sum_{H'} x_i c_i+\tfrac12\sum_{H'}x_i^2
 \ge x(H')^2-2M'\ge\tfrac12 x(H')^2.                          \tag{R3}
\]
For the last inequality move the combined mass at any nonadjacent pair to the site of greater weighted neighbor mass. This cannot decrease the arc sum and reduces the positive support to a clique after finitely many moves. A clique has at most two vertices here.

Consequently one may use disjoint chosen targets with unit block weights covering the marks, with disjoint tail groups, if each nonsingleton target is triangle-free and lies in some downstream tail group with an eligible exit there at each of its sites. Indeed \(z\le x(H)\) by internal weighted CH (T40 for triangle-free graphs) and T42 §1.2. Pay each negative square from (R3) in the downstream block and its portion of \(\|x\|^2/2\). Singletons only need their diagonal. Uncovered unmarked rows contribute nonnegatively. Fractions of the new payment are allowed if the total fractions drawn from each diagonal are at most one and the amounts drawn from each \((S,i)\) do not exceed its block weight, by multiplying (R3) by the allocated fractions. In a four-clique-free graph each downstream group is triangle-free and eligibility is automatic on a contained nonsingleton target. At full positive tight equality on a prime saturated four-clique-free support any such nonsingleton would force \(z=p(H)\), excluded by T42 §2.1. Thus the new certificate there still forces balance and the interval.

### 2.2. KILLED · Availability of T42 (4), even allowing all prices and flows

In T42 (4) each eligible circulation must conserve flow at every label across all blocks. Its outflow at a site of a block is at most the block weight. A positive second share demands that each pair of target sites appear together in tail blocks. For an arc between them the tail must send at least that share in eligible flow from such blocks. First shares pay the matrices \(h h^T\), with \(h=B[H]^T\pi\) for a target probability \(\pi\), and second shares pay the target diagonal. Their weighted sum must be bounded above by the identity in positive semidefinite order. A row with sole terminal component \(H\) of size \(1<d<16\) forces total block weight one on that target if it must be covered. If two of its members have no common terminal choice, no positive second share on \(H\) is possible by the pair constraints, for either a gap or an arc. Each first price satisfies \(\sum h_i\ge4\), since all internal outdegrees are positive. Testing (4) on \(\mathbf1_H\) now requires \(16\le d\), impossible. This excludes the entire mixed test, including duplicated blocks.

**PROVED · The two controls.** The lab uses the zero-based masks of [A30](dag_turn30_trackA.md) and checks primeness by closing pairs under distinguishing outsiders. On Mirror14 the all-row test fails at row 0 by the preceding argument. At the actual full-rate law, in units of \(1/4477292\), its unique positive equalizer has total numerator \(4630537\) and precisely marks 9 and 13. Row 9 forces
\[
 H=\{3,4,7,8,11,12\},\qquad 7\to\{3,8,11\}\to12\to4\to7
\]
with complete indicated joins. These six rows are exactly those admitting terminal singleton 13, their unique choice. Write \(\rho\) for the total second share on \(H\). Testing on \(\mathbf1_H\) gives \(16(1-\rho)+6\rho\le6\). But each of the tripled sites must send at least \(\rho\) flow to cover its arc to 12. It can only send to 12 in any available tail block. Conservation at 12 and its unit row capacity force \(3\rho\le1\), a contradiction.

Use instead blocks \((\{9\},H),(H,\{13\}),(\{13\},\{0\})\). The first target is triangle-free, so (R3) suffices, proving **every cut for this law** since deleting labels from the cut can only increase \(b_i\). The argument works for every law whose marks are covered by the same blocks. Independently, Mirror14 has a strict weighted CH certificate for **all inputs**. The vector \(v=B^{-T}\mathbf1\) is positive with sum \(4630537/4477292\), so \(v/\sum v_i\) gives the common column ceiling \(4477292/4630537<1\). The right equalizer gives the matching lower bound after the same normalization. This also covers its thinnings for CH, without assuming an all-cut conclusion for every law.

**BARRIER · Relaxing the row laws can lose the marks.** At the full cut, \(b_i-p_i/2\ge(3\mathbf1-B_{:,i}-\mathbf e_i/2)^Tp-2\) by \(L\le B/3\). Minimizing the linear term over \(p\ge0,\ Bp\ge\mathbf1\) gives \(635/378,76/41,635/378\) for rows \(0,1,9\), respectively, each below two. The lab verifies matching primal and dual rational vectors. This simple lower bound cannot certify those rows unmarked for arbitrary laws. It gives no negative cut.

**PROVED · Relax14** has **no positive full-rate equalizer**, since the unique solution of \(Bp=\mathbf1\) has total \(-484757/363443\). Its all-row test fails at 0. Nevertheless the local packing proves every cut for every admissible law on this support. Use exits \(9,11\) at rows \(0,3,4\) and exits \(0,13\) at rows \(5,6,7\). All remaining rows have full sinks.

**PROVED · Unbounded prime family.** On \(\mathbb Z/(2^d-1)\), take steps \(2^j,\ 0\le j<d\), \(d\ge4\). No sum of at most three steps vanishes. The only possible positive multiple in range is \(2^d-1\), of binary digit sum \(d\). Each out-neighborhood induces the cycle of successive doublings, by binary expansion including the wrap. Any exterior site receives from at most two members, since an unordered sum of two distinct powers has a unique expansion and is less than the modulus. Therefore the packing applies, also after **arbitrary arc deletions** since any remaining nonempty sinkless neighborhood must retain its entire cycle. This proves all cuts and hereditary weighted CH.

Nonzero ordered step differences are distinct modulo the modulus. Their absolute values are smaller than half the modulus, and their powers of two dividing them determine the smaller step. Thus pairs have at most one common exit and at most one common predecessor. The first two vertices of a transitive four-clique would contradict the exit bound. The original graph is strong by step one. A proper nonsingleton module has an exterior exit and therefore at most \(d\) members by the indegree there. Each member would need at least \(d-1\) internal exits and \(d-1\) internal predecessors, impossible. This proves primeness.

No two rows of the original graph have the same terminal target. Thus second shares are impossible. All first shares together would require \(16n\le n\) on the ones vector, ruling out the all-row test even for large \(d\). The full-rate equalizer is uniform \(1/(1+3d)\) with no marks, so this obstruction concerns weight-independent coverage. **PROVED · Sample only.** The lab keeps step one and a prescribed sinkless neighborhood under seeded deletions. Of 68 distinct labeled supports, 67 were prime. Every prime retained a forced all-row obstruction and every support passed the new test. No inference from the sample to other graphs is used.

### 2.3. PROVED · Exterior rates up to \(23/33\) for all local-sink cuts

Suppose every nonempty \(T_i=O_i\cap X\) for \(i\in X\) has a sink \(j=\sigma i\) there. **Then \(C(X)\ge0\) whenever every rate from \(X\) to the exterior is at most \(23/33\)**. Under proper weighted CH, \(8/11\) suffices. Neither bound requires bipartiteness. We work directly with the exterior demand of the cloning problem, retaining the expense of unused exterior mass.

For \(i\to j\) selected, set
\[
 z_i=\sum_{r\notin X}p_r L_{ir},\quad M_i=p((O_i\cup F_i)\setminus X),\quad
 u_i=p((F_i\cap X)\setminus O_j),\quad U_i=u_i+\delta_i^X .
\]
Here \(z\) is local to this proof. By legality \(T_j\subset F_i\). Subtracting the row equations as in T38 (3) gives
\[
 b_i=p_i-p_j+3Q_i,\qquad Q_i=U_i+M_i-z_j+\delta_j^X+\epsilon_i .  \tag{R4}
\]
Indeed \(\delta_j=\delta_j^X+p(O_j\setminus X)-z_j\). Every exterior exit of any successor of \(i\) is counted in \(M_i\). At rate ceiling \(\lambda\) this gives \(z_k,z_j\le\lambda M_i\) for every \(k\in T_i\).

In any subset \(S\) of the fiber of \(j\) write \(m_i=p(O_i\cap S),\ f_i=p(F_i\cap S)\). Then \(u_i\ge f_i\). For \(k\in O_i\cap S\),
\[
 p_i+3m_i-p_k-3p(O_k\cap O_i\cap S)\le3(U_i+z_k-z_i).            \tag{R5}
\]
Indeed \(T_k\setminus T_i\subseteq(F_i\cap X)\setminus O_j\), and \(p(T_i)=1/3-p_i/3+\delta_i^X-z_i\). If \(m_i>0\), apply T38's averaging lemma on \(O_i\cap S\), giving a choice with closed score at most \(6m_i/5\), or \(m_i\) under proper CH. Thus with \(\alpha=5/3\), respectively \(3/2\),
\[
                m_i\le\alpha(U_i+z_k-z_i-p_i/3).                 \tag{R6}
\]

If the cut is negative all marked rows can select by T42 §1.3. For some fiber \(S\) of marked rows, with \(v=p(S)\), counting unordered pairs as in T40 (2) gives
\[
 \tfrac12(v^2-\sum_S p_i^2)=\sum_S p_i(m_i+f_i/2)>3\sum_S p_iQ_i. \tag{R7}
\]
Otherwise the half-square budget covers every fiber. Write \(\beta=\alpha+1/2,\ \gamma=3-\beta,\ \kappa=\beta/\gamma\). Use the claimed ceiling \(\lambda\) and \(a=3(1-\lambda)/\lambda=\alpha/(1+\gamma/3)\). If \(z_j=0\), (R6) gives \(m_i+f_i/2\le\beta U_i+\alpha M_i\), already impossible. Otherwise divide all linear masses and costs by \(z_j\), so \(z_j=1\), and put \(c_i=M_i-1/\lambda\ge0\). Equations (R4) and (R7) give \(v>2a\).

Let \(s_i=\min(\alpha,\alpha z_i)\) for \(m_i>0\), and \(s_i=\alpha\) otherwise. Define
\[
 l_i=\alpha+3(U_i+c_i)-m_i-f_i/2,\qquad
 E=v^{-1}\sum_S p_i(l_i-s_i).
\]
By (R6) with \(z_k\le1+\lambda c_i\), we have \(l_i-s_i\ge\gamma U_i+\alpha p_i/3\) when \(m_i>0\), and nonnegativity otherwise. By (R7),
\[
 E+v^{-1}\sum_S p_i s_i<\alpha-a .                              \tag{R8}
\]
For \(0\le t<\alpha\) let \(R=\{i\in S:s_i\le t\}\), \(r(t)=p(R)/v\). Apply (R6) inside this subset, with \(\alpha z_k\le t\). Even for no successor in the subset,
\[
 m_i^R+f_i^R/2+p_i/2\le t-s_i+\beta U_i+p_i/2
                       \le t-s_i+\kappa(l_i-s_i).
\]
The last step uses \(\kappa\alpha/3\ge1/2\). Weighted summation counts exactly half the squared subset mass. Consequently
\[
 a r(t)^2\le\int_0^t r(u)\,du+\kappa E,\qquad
 r(t)\le\sqrt{\kappa E/a}+t/(2a).
\]
For the second bound differentiate the square root of the first right side plus a positive regularizer, then let the regularizer decrease to zero. Integrate \(1-r\) up to \(T=2a/(1+\kappa)<\alpha\). The left side of (R8) is at least
\[
 E+T(1-\sqrt{\kappa E/a})-T^2/(4a)
 \ge T-(1+\kappa)T^2/(4a)=a\gamma/3=\alpha-a,
\]
a contradiction.

**PROVED · At the same crossing as T38.** Use its transferred prices with \(\eta=4/3\), usable mass \(e_i\) and reverse usable mass \(X_i\). For any negative local-sink cut, in the very fiber of T38 (5)–(6) with the crossing four-cycle and greater-than-half internal returns, some \(i\) has
\[
 m_i+f_i/2>3Q_i-\tfrac43 X_i+\tfrac43 e_i .
\]
This follows by the same pair count, since transferred deficit exceeds \(p_j^2/2\). Here \(u_i\ge f_i+X_i\) as in T38, so \(m_i>0\). For the choice \(k\) in (R6), substitution yields
\[
 z_k+\tfrac95z_j>\tfrac95 M_i+z_i+p_i/3+f_i/2+
 \tfrac45(e_i+U_i-f_i-X_i)+\tfrac95(\delta_j^X+\epsilon_i).       \tag{R9}
\]
Thus at least one of the two rows has an exterior rate above \(9/14\) in that same collision. In fact the sum of the two rates must exceed one at some common exterior exit, since \(z_k+z_j>M_i\). Whenever \(z_k+z_j\) exceeds the total mass of exterior sites allowed at either endpoint by T42 (5), this edge alone obstructs cloning if selected in that test. The transferred marks can differ from the original marks. The stronger ceiling from the layer argument need not occur in this same fiber.

### 2.4. KILLED · Automatic cloning even with complete internal returns

In order \(i,k,j,r,a,b,y,l,s\), take the outgoing sets
\[
 \{k,j,a,b\},\ \{j,r,a,b\},\ \{r,y\},\ \{a,y\},\ \{b,y\},\
 \{j,y\},\ \{l,s\},\ \{i,k,s\},\ \{i,k\}.
\]
Use \(300p=(12,12,30,12,24,30,78,3,228)=v\). Set \(M_{uv}=3L_{uv}v_v=B_{uv}v_v\), except
\(M_{ry}=216,\ M_{ay}=186,\ M_{by}=180,\ M_{ys}=213,\ M_{ls}=225\).
All rows sum to 300 and girth is four. Omit \(r,s\) from the cut. It has mass \(189/300\), unique selector and precisely marked rows \(i,k\), both selecting \(j\). In numerator units \(300(b_i,b_k,b_j)=(-18,-18,531)\). The cloning dual with unit prices on \(k,j\) gives demand 24 versus capacity 12 in units of \(1/300\). Both have rate one to \(r\), and \(s\) is barred at both. Every unit of \(T_j\) returns via \(y\to l\to i,k\), and \(y\to l\to k\to r\to y\) crosses. The transferred prices at the children are unchanged. Their joint deficit in squared numerator units is \(576>450=v_j^2/2\). Yet \(3\cdot300^2 C(X)=90873>0\). This kills the proposed automatic feasibility, with a genuine sinkless full neighborhood at \(k\). **OPEN** for arbitrary rates beyond the proved tests and arbitrary sinkless supports.

## 3. PROVED · Branch 1 and the tight boundary

### 3.1. PROVED · A deletion with redistribution

In Branch 1 use the binary minimum of weighted failure. By T32 §4,
\(H=K^{-1}\ge0,\ e=(1+\mathbf1^TH\mathbf1)^{-1},\ p=eH\mathbf1,\lambda=eH^T\mathbf1\),
\(Bp=B^T\lambda=\mathbf1,\ P=\sum p_i=\sum\lambda_i=1-e\).
Every proper induced graph has clipped validity in both directions. The argument also allows a zero diagonal of \(H\). Write
\[
 g=B^Tp-\mathbf1,\quad \delta_p=e(1+qP/h),\quad V=A^T\mathbf1 .
\]
Use original units with excess
\(\mathcal V(x,b)=\|(b\mathbf1-qAx)_+\|^2+(q/h)F[x]-b^2\).

For clarity, with \(t=(k/q)^h\) and the matrix \(T\) of A41 §5.1, right multiplication of A41 (16) by \(H\) gives
\[
 (B^T+(k-t)I)H+T\le(kt/e)\mathbf1\lambda^T.
\]
Indeed \(BH=I+JH,\ T\mathbf1=(q-kt)\mathbf1\). The diagonal \(T_{ii}=t\) and the reverse inequality imply
\[
 p_i,\lambda_i\ge e/k,\qquad
 eH_{ij}\le\frac{kt}{q-t}\min(p_i,\lambda_j).
 \tag{I1}
\]
The factor at three is \(4/7\). In particular \(e\le k/(n+k)\), and for the T42 reciprocal variance \(C_p=P\sum 1/p_i\,/n^2-1\),
\(1+C_p\le kP/(ne)\). The same applies to \(\lambda\).

Take **any** partition into cells. Use all labels in any chosen collection of nonsingleton cells. In each such cell \(U\) form a probability \(w\) proportional to \(1/p_i\), extended by zero. For \(i\in U\) put
\[
 z_i=\mathbf e_i-w,\quad a_i=p_i/(1-w_i),\qquad
 \tau_i=q V^T z_i/N,\quad x^{(i)}=p-a_i z_i,\qquad b^{(i)}=1-a_i\tau_i .
\]
The input erases \(i\) and redistributes its mass among the other members. The threshold is nonnegative since \(\tau_i\le q(1-w_i)\) and every vertex has a predecessor, giving \(qp_i\le1\). Set \(r^{(i)}=b^{(i)}\mathbf1-qAx^{(i)}\) and
\(J_i^*=(r_i^{(i)})^2+\sum_{j\ne i}((r_j^{(i)})_-)^2\).
Then, summing over the chosen cells,
\[
 \boxed{\quad
 \delta_p\sum_i\frac{(1-w_i)^2}{p_i^2}
 +\sum_i\frac{J_i^*}{a_i^2}
 +\frac{q^2}N\sum_i(V^Tz_i)^2
 \ \le\ q^2\sum_i\|Az_i\|^2+\frac qh\sum_i F[z_i]+\mathcal E.
 \quad} \tag{I2}
\]
Here the **exact** correction is
\[
 \mathcal E=-2\sum_i\frac{w_i}{p_i}\big((k/h)g^Tz_i+e\tau_i\big).
 \tag{I3}
\]
For arbitrary partitions its absolute value is at most \(C(q)\sum_U\max_{i\in U}1/p_i\), which is \(O(n)\) for boundedly many cells on sequences with \(ne\) bounded away from zero by (I1). One can remove (I3) **exactly** by multiplying every summand of (I2) on both sides by \(1/(1-w_i)\) and taking zero error. We use that version below.

**Proof.** The ordinary excess at \((p,1)\) is \(-\delta_p\), with half derivatives \(-(qe\mathbf1+kg)/h,-e\). Subtract \(J_i^*\) to erase the row and clip. Divide by \(a_i^2\). Since \(\sum z_{ij}=0\) (sum over coordinates), the linear terms are
\(2((k/h)g^Tz_i+e\tau_i)/a_i\).
The quadratic terms are \(q^2\|Az_i\|^2+(q/h)F[z_i]-q^2(V^Tz_i)^2/N\).
Within a cell \(\sum_i z_i/p_i=0\), so also \(\sum_i\tau_i/p_i=0\). This gives both versions. The error estimate uses \(\|z_i\|_1\le2,\ |g_j|\le q,\ |\tau_i|\le q\). Thus the degree variance and all clipping terms survive the summation. This changes the deletion direction in T42 (21) and cancels the defect before bounding it. It needs no strict game.

### 3.2. PROVED · An absolute variance bound from directed triangles

For fixed \(q\), along any sequence of Branch 1 instances with \(n\to\infty\),
\[
 \boxed{\quad\limsup ne\max\left\{\frac1{n^3}\sum_i p_i^{-2},
                     \frac1{n^3}\sum_i\lambda_i^{-2}\right\}
 \le \frac{h q^2}{16k}\quad} \tag{I4}
\]
when \(\liminf ne>0\). In particular, *without* a lower bound on \(ne\),
\[
 \boxed{\qquad \limsup ne\le \frac{h q^2}{16k},\qquad
                     \limsup ne\le 9/32\quad(q=3).\qquad} \tag{I5}
\]
Use Cauchy to replace either reciprocal second moment by \((1+C_p)^2/P^2\) or its reverse. In particular, for \(q=3\), if \(ne\) tends to \(9/32\), both scaled reciprocal laws converge to one in mean square under uniform counting. For other cutoffs retain the minimum with previous bounds.

**Proof of the graph estimate.** For every \(\epsilon>0\) there is a partition with at most \(L(\epsilon)\) cells such that its matrix \(D\) of block means satisfies
\[
 n^{-2}\|A-D\|_F^2\le1/8+\epsilon .
 \tag{I6}
\]
Here the matrix norm with subscript \(F\) is the Frobenius norm. This assertion allows any prescribed initial partition with boundedly many cells, with the bound depending also on that number.

To see this, refine until every rectangle sum of \(A-D\) has absolute value at most \(\eta n^2\). If a rectangle fails, split all cells by its two defining sets. The normalized squared norm of the projection onto block constants grows by at least \(\eta^2\), by Cauchy against the rectangle indicator and orthogonality. This takes at most \(\lceil1/\eta^2\rceil\) refinements, each multiplying the cell count by at most four. For factors in \([0,1]\) the same discrepancy bound holds against their outer product by averaging threshold indicators. Telescope the three factors of the normalized directed triangle count, fixing the third vertex at each replacement. Since \(A\) has no triangles, \(\operatorname{tr}(D^3)/n^3\le3\eta\).

Here is a direct density argument avoiding any removal theorem. In a loopless directed graph on \(s\) vertices, allowing both orientations, with no directed triangle, the number of ordered arcs is at most \(s^2/2\). If no pair has both arcs this is immediate. Otherwise delete a double pair. Each third vertex contributes at most two incidences with it, since three would give a triangle. Induction adds at most \(2+2(s-2)\) to \((s-2)^2/2\). Now draw \(s\) independent uniform labels with replacement, and put an arc between distinct **positions** if their ordered \(D\) entry exceeds \(u>0\). The probability of any directed triangle is at most \(3s^3\eta/u^3\) by the trace bound. Hence the fraction of ordered entries with \(D_{ij}>u\) is at most
\(s/(2(s-1))+3s^3\eta/u^3\).
Since \(n^{-2}\|A-D\|_F^2\) is the mean of \(D_{ij}(1-D_{ij})\), it is at most \(u+ s/(8(s-1))+3s^3\eta/(4u^3)\). Choose \(u\) small, then \(s\) large, then \(\eta\) small. This proves (I6) for all orders.

**Proof of (I4).** Work on \(ne\ge c>0\). Fix \(R>1\), \(0<\epsilon<1\). Initially group labels with \(np_i\le R\) in geometric bins of ratio \(1+\epsilon\) starting at \(c/k\) by (I1), and separate the remaining labels. Apply (I6). Use the cells inside the bins of size at least \(\sqrt n\) in the exact zero-error version of (I2). The omitted small cells lose \(o(n^3)\) in the reciprocal sum by (I1), and the high bin loses at most \(n^3/R^2\). Uniformly in the retained cells \(w_i\le(1+\epsilon)/\sqrt n\). Also \(|F[z_i]|\le4\).

In each cell the weighted column mean differs from its ordinary mean by at most \(\epsilon\) per entry since \(|w_j-1/|U||\le\epsilon/|U|\). Least squares around the ordinary column mean therefore gives
\[
 \sum_i\|Az_i\|^2\le\|A-D\|_F^2+\epsilon^2 n^2.
\]
Indeed the ordinary mean is optimal separately for each row on that column cell, whereas \(D\) additionally ties together rows. Drop just the nonnegative corrections in (I2), divide by \(n^2\), and use \(n\delta_p=ne(2k/h+o(1))\). Let \(n\to\infty\), then \(R\to\infty,\epsilon\downarrow0\). Reverse independently. This proves (I4). For (I5) take a subsequence realizing any positive upper limit and use Jensen. A zero upper limit needs no estimate.

**PROVED · A second weighting beats \(h/2\) at every higher cutoff.** For \(q\ge4\),
\[
 \boxed{\qquad \limsup ne\ \le\
   \frac{h(h+\sqrt{h^2+4})}{4k}<\frac h2 .\qquad}                 \tag{I5a}
\]
Take the minimum with (I5). Use the same deletion expansion but choose \(w\) uniform on each cell and multiply each inequality after division by \(a_i^2\) by \(p_i/(1-w_i)\). The linear sum now vanishes by \(\sum_{i\in U}z_i=0\). The left side includes \(\delta_p\sum_i(1-w_i)/p_i\). Retain the geometric bins and size cutoff from the previous proof. The omitted small cells cost \(o(n^2)\) in this reciprocal sum, the high bin at most \(n^2/R\). Pass to a subsequence with \(ne\) bounded below and \(C_p\to x^2\), possible by (I1) when testing a positive upper limit.

Let \(\mu\) be uniform counting probability, \(\nu=p/P\). Then \(\|\nu-\mu\|_1\le\sqrt{C_p}\) by Cauchy with weights \(\nu\). Use (I6)'s construction making the fraction of entries \(D_{ji}>\epsilon\) at most \(1/2+\epsilon\). On retained columns, give entries mass \(\mu_jp_i\). The area with \(D_{ji}>\epsilon\) is at most \((1+\sqrt{C_p})/2+\epsilon\) by total variation. Moreover,
\[
 \frac1n\sum_i p_i\|Az_i\|^2
 \le (1+\epsilon)\sum_{j,i}\mu_j p_i D_{ji}(1-D_{ji}),\qquad
 \sum_{j,i}\mu_jp_iD_{ji}\le (1+\epsilon)/q.
\]
For the first bound, replace \(p_i\) within a column cell by its maximum, apply least squares and use the unweighted block variance identity. Return to the minimum weight, losing at most the bin ratio. For the second replace by the maximum, sum the unweighted blocks back to \(A\), and use \(Ap\le\mathbf1/q\) with the same ratio. If the integral of \(D\) over the area above the cutoff is \(d\), Cauchy bounds the full variance integral by \(\epsilon+d-d^2/((1+\sqrt{C_p})/2+\epsilon)\).

Divide the weighted deletion bound by \(n\), dropping its nonnegative corrections. As before take limits in \(n,R,\epsilon\). The limiting parabola is increasing up to \(1/q\) since \(q\ge4\). For any resulting limit \(E\) of \(ne\),
\[
 (2k/h)E(1+x^2)\le q-2/(1+x)\le h+2x.
\]
The maximum of \((h+2x)/(1+x^2)\) is \((h+\sqrt{h^2+4})/2<k\) by completing a square. This proves (I5a), with the preceding nonlinear bound also valid independently for the reverse limit.

**PROVED · Finite outregular exclusion at three.** For outdegree \(d\), write \(L=1+3d\). Then \(p=\mathbf1/L\), \(L\ge n+1\). Use the single cell with uniform \(w\), so (I3) vanishes. The left side of (I2) is at least \((n-1)^2(L-n)(L+3n)/n\). The right side is \(9d(n-d)-3(N-2d)\le9n^2/4\), by summing the centered columns and \(F\) on their input directions. For \(n\ge4\), \((1-1/n)^2(4+1/n)>9/4\), a contradiction. Strong connectivity imposes \(n\ge4\). The same holds for regularity in the other orientation.

**OPEN.** Redistribution still allows \(ne\) to be small. Neither inverse positivity nor the retained corrections here yield a contradiction on all irregular graphs.

### 3.3. PROVED · A common test for the two rigidity questions

Here a cycle component means that its induced graph is exactly a directed cycle. Use a positive tight probability \(Bp=\mathbf1\) on an underlying \(K_4\)-free graph, at three or four. In this subsection \(e=0\) is allowed and inverse positivity is not assumed. Take \(R=O_i\) and a set \(Z\) disjoint from \(R\) containing all exits from \(R\) to its exterior. Write \(d=1-qp(Z)\) and \(\kappa(Z)=p(Z)-\alpha_p(Z)\), where \(\alpha_p\) is the maximum independent weight. For each of any distinct terminal components \(H\) of \(R\), choose a probability \(\pi_H\) on it, define
\[
 \beta_H=\max_{a\in H}(B[H]^T\pi_H)_a,\qquad
 \tau_H=\min\{\pi_H^Tu:u\ge0,\ u_a+u_b\ge1\ (a\to b\text{ in } H)\}.
\]
Then
\[
 \boxed{\quad p(R)\ge\sum_H\frac{d+q\kappa(Z)\tau_H}{\beta_H}.\quad} \tag{I7}
\]
Indeed every internal score is \(d+q p(Z\setminus O_a)\). For adjacent tails their common exits in \(Z\) are independent, since two adjacent common exits complete a four-clique. Thus the two missed masses sum to at least \(\kappa(Z)\). Average by \(\pi_H\), bounding the internal average above by \(\beta_Hp(H)\), and sum on disjoint components. With uniform prices on directed cycle components of total length \(L\), the right side is \(L(d+q\kappa(Z)/2)/(q+1)\), since summing the cover inequalities gives \(\tau_H=1/2\). In a saturated prime, for these cycle prices, equality with \(\kappa(Z)=0\) is impossible. Every such cycle would hit all of \(Z\) and have no other external exits, a forbidden module by T42 §2. This test keeps the actual price norm \(\beta_H\) even when strictly below one.

**PROVED · At four.** Assume balance. At a maximum of mass \(M\), put \(D=(1-M)/4\). In either orientation use \(Z=O(R)\setminus R\), \(a=p(Z)\). The two second spheres have total mass at most \(2D\). If either has mass below \(D\), that side is sinkless, since a sink would have all its exits in the sphere and exit mass at least \(D\). If both masses are \(D\), either both choices exist or there is a sinkless side of mass \(D\). Consequently any nonsingleton noninterval by T42 §2.2 has a maximum and an orientation with
\[
 a\le D,\quad R\text{ sinkless},\qquad
 \sum_H\frac{M+4(D-a)+4\kappa(Z)\tau_H}{\beta_H}\le D
 \quad\text{for every choice in (I7)}.                         \tag{I8}
\]
Only these nonexpanding sides need testing. On a side where a sink arc \(b\to c\) from a maximum has a common predecessor \(z\), T42 (7) gives \(13p_z\le1-8M\). More precisely the reverse second sphere at \(z\) has mass at most \((1-3p_z-3M+p_c)/4\), by excluding \(b,O_b,O_c\) and \(I_z,\{z\}\). So \(I_z\) is sourceless, and (I7) in reverse there has \(d\ge 3p_z+3M-p_c\ge 3p_z+2M\). This adds the cover cost at every exceptional common predecessor. At \(M\ge1/9\), such a predecessor has mass at most \(1/117\).

A concrete classification down to \(M=1/9\) follows. Assume a nonsingleton saturated prime with \(M\ge1/9\). Suppose in both orientations at maxima with \(a\le D\), whenever \(R\) is sinkless it has a terminal directed cycle component and either
* the available cycle components have total length at least ten, or
* every independent subset of the second sphere has weight strictly less than \(3a/4\).

Then the graph is \(C_5\) or \(C_9^{1,2}\). Indeed \(D\le2M\), so ten units of cycle length in (I8) would require equality with zero cover cost, impossible. In the other case even one cycle has length at least five and forces
\(D\ge M+4(D-a)+2\kappa(Z)>M+4(D-a)+a/2\ge D\).
T42 §2.2 and four-clique exclusion finish. This criterion is optional, since the full linear tests in (I8) work on noncyclic components as well. **OPEN** when the tests survive.

**PROVED · At three.** Assume saturation and primeness, with no balance assumption. Use \(Z=F_i\), so \(d=p_i+g_i\), \(g=B^Tp-\mathbf1\). An unbalanced example has a sinkless marked row \(i\), hence \(d>p_i/2\), by T40 (2). At every such row, for any collection of terminal directed cycle components of total length \(L>0\), (I7) forces
\[
 d\le U_i=\frac{4(1-p_i)}{3L}-\frac32\kappa(F_i),\qquad
 \frac32\alpha_p(F_i)\ge\frac{1+d}{2}-\frac{4(1-p_i)}{3L}.
 \tag{I9}
\]
In particular \(\alpha_p(F_i)>(1-8/(3L))p(F_i)\). Indeed the opposite would give \(d\le4(d-p_i)/(3L)\). Thus if every sinkless row has such a collection with \(\alpha_p(F_i)\le(1-8/(3L))p(F_i)\), balance and the prime interval classification follow. The test permits arbitrarily overlapping targets between different rows. It applies to one terminal square at a row with gap independence at most a third of the gap mass.

There is also an overlapping version that can use rows failing (I9)'s sufficient condition. In T42 (1) at the full cut, for a cycle target \(H\) of length \(l\), use its actual exterior union \(Z_H=O(H)\setminus H\). Applying the internal score argument directly to \(H\) gives
\[
 z_H=(1-3p(Z_H))_+\le
 (4p(H)/l-3\kappa(Z_H)/2)_+=c_Hp(H).
\]
Consequently T42 Theorem 1 for balance can use \(h_H=c_H\mathbf1_H\) on the first share, and replace each second-share pair and diagonal cost \(\rho_H\) by \(c_H^2\rho_H\). For singleton targets use \(c_H=1\). This is for the specified law at the full cut only. The proof is identical by substituting this bound for the negative square in T42 (1). If the resulting matrix inequality is strict on the column \(p\), equality at the full cut is impossible. The same holds if any positively used block has a strict upper bound on its square. For example, first shares alone suffice to contradict equality if the load \(\sum_{H\ni j}\beta^{\rm block}_H l c_H^2\le1\) everywhere, with strict inequality somewhere, by Cauchy.

**PROVED · The remaining signed obstruction.** Take any assignment of the marked full-sink rows to their sinks, with fibers \(S_j\), masses \(v_j=p(S_j)\), and set \(B_0\) of marked sinkless rows. For rows in \(B_0\) use the best available upper bound \(U_i\) in (I9), using \(d_i=p_i+g_i\) itself if no cycle is available. Put \(b_i=-g_i\). Then
\[
 \sum_{B_0}p_i(U_i-p_i/2)
 \ \ge\ \tfrac12\sum_{j:S_j=\varnothing}p_j^2
   +\sum_{j:v_j>0}\frac1{2v_j}\sum_{i\in S_j} p_i(b_i)_+^2
   +\sum_{i\text{ unmarked}}p_i(b_i-p_i/2).                    \tag{I10}
\]
In fact T40 (2) is exact with \(d_i\) on the left and each fiber contributing \((v_j-p_j)^2/2+\sum_{S_j}p_i(3Q_i-m_i-f_i/2)\) in place of the middle term. For \(m_i>0\), T40's mixture gives the parenthesized surplus at least \(2p_i/3\), enough since \((b_i)_+<p_i/2\). For \(m_i=0\) it is at least \(5(3Q_i)/6\), since \(Q_i\ge f_i\). Write \(u=|v_j-p_j|,\ B_i=(b_i)_+\). Then \(3Q_i\ge (B_i-u)_+\) by T40 (1) and \(v_j\ge p_i\). Distribute the square in proportion to \(p_i/v_j\) and use \(u^2+(5/3)v_j(B_i-u)_+\ge B_i^2\) since \(2B_i\le v_j\).

This couples the local cover test to T40 (5). In either strict maximum test there, write its positive right side as \(r\) and the negative-defect sum as \(\sum a_i b_i=r\), with coefficients \(1,1\) in the source case and \(1,2/|C_0|\) on the maximum and cycle in the other case (the cycle coefficient applies per site). Thus \(\sum_{i\in\cup S_j} a_i(b_i)_+\ge (r-\sum_{i\notin\cup S_j}a_i(b_i)_+)_+\). The middle term of (I10) is at least the square of this last lower bound divided by \(2\sum_j\sum_{i\in S_j} v_j a_i^2/p_i\), by Cauchy, with a zero denominator giving no test. Therefore those defects must either occur outside the paid fibers or charge the same sinkless budget. **OPEN** for unbalanced primes passing these simultaneous restrictions.

## 4. PROVED · Branch 2 has linear order

Write \(t=qx,\ y=(\mathbf1-At)_+,\ s=(At-\mathbf1)_+,\ W=\sum t_i=1+b,\ Y=\sum y_i=1-\delta\) at a first clipped minimum, threshold one, \(n=n_V<n_{\rm CH}\). Put \(D=\max d_i^+,\ d_0=\min d_i^+\). Use T35 §3 and T42 (9), in particular
\[
 V=\|y\|^2+F[t]/m=Y<1,\qquad Ft=mA^Ty,\qquad
 t_i+t(I_i)+m y(I_i)=b+y_i-s_i.
\]
Here \(t>0,\ b>1/2,\ W=O_q(1),\ \delta=O_q(1/n)\). Counting the last identity gives
\[
 \sum_i t(V(G)\setminus O_i)=\sum_i(b+y_i-s_i)
 \le (D+1)W+mDY=O_q(D).                                      \tag{4.1}
\]
Below we exploit the freedom to change **the graph** at smaller order. Proper induced validity alone would be insufficient for this argument.

### 4.1. PROVED · An explicit linear bound by sorting pairs

**Theorem 4A.** Put \(C_0=\lceil 2q(1+(q+1)h)/k+m\rceil\). Every first clipped failure in Branch 2 satisfies
\[
                        \boxed{n<(142+64m)C_0D.}                 \tag{4.2}
\]
There is no regularity, deepest-failure, ordinary-face or clique hypothesis.

**Proof.** By T35 (17), (4.1) is at most \(C_0D\). Suppose (4.2) fails. Set
\[
 H=\{i:t(V(G)\setminus O_i)\le1/128\},\quad
 P=\{i:s_i<1/4\},\quad h_0=|P|+3,\quad a=64m C_0D .
\]
Then \(|P|\le4C_0D\), \(h_0\le7C_0D\), and \(|H|\ge n-128C_0D\ge a+2h_0\). Also
\(t(H)\le q/(128k)\le3/256\), by choosing via weighted CH a row of \(H\) hitting at most \(t(H)/q\) there. We have \(P\cap H=\varnothing\) since \(b>1/2\).

Take the heaviest \(a\) members of \(H\), denoted \(S\), and let \(\lambda>0\) be their minimum weight. Choose \(2h_0\) other members of \(H\) in disjoint pairs. Independently on each pair with masses \(x,z\le\lambda\), move its total to one endpoint, choosing the first with probability \(x/(x+z)\), the second otherwise. Erase the empty endpoint, retaining only the chosen endpoint's original incidences. The expected increase in value is at most
\[
                            |P|h_0\lambda^2 .                   \tag{4.3}
\]
Indeed all masses are unbiased, and products have unchanged expectation except within pairs, where they decrease, so the expected gap cost cannot rise. Rows outside \(P\) that remain are still clipped to zero, since the change in exit mass is at most \(t(H)\). For each row of \(P\), the centered change in exit mass has variance at most \(h_0\lambda^2\), since a pair contributes either zero variance or \(xz\). Use \((r+u)_+^2\le r_+^2+2r_+u+u^2\) and average. This proves (4.3), so fix one realization costing at most this amount.

Select a piece of mass \(\lambda\) at each member of \(S\), total \(M=a\lambda\). Split a partially selected vertex into a selected copy pointing to its remaining copy, duplicating all external incidences. A cycle cannot lie within one split vertex, and a crossing cycle projects to a closed walk no longer than itself. Both copies retain the old external exits of mass at least \(W-1/128-t(H)>1\). Only the selected copy gains an extra exit. The two copies have no gap between them, and every old external gap contributes the same product summed over copies, so splitting changes no cost. Call all unselected labels and remaining copies the exterior. Every exterior label points to at most \(D\) selected pieces, including in the split case by the direction of the internal arc. Each selected piece misses at most \(1/128+t(H)\le5/256\) in exterior exit mass, meaning the mass of exterior labels to which it does not point. In particular it can lose all exits to other pieces and remain clipped to zero. Remove all arcs among the pieces. We account below for the internal gap cost of this step.

For each piece record its exterior predecessor and successor sets \((I,O)\). Initially all pieces are available. While two available pieces have incomparable predecessor sets, replace their records by
\[
       (I_1\cap I_2,\ O_1\cup O_2),\qquad
       (I_1\cup I_2,\ O_1\cap O_2).                             \tag{4.3a}
\]
Freeze any output missing more than \(1/8\) in exterior exit mass. All outputs miss at most \(1/4\), by the union bound on the two input missed sets. Hence every piece keeps exit mass at least \(W-M-1/4>1\). The sum of missed masses over all pieces is invariant. At most \(5a/32\) ever freeze.

Each operation preserves legality. Every predecessor-successor pair through a new piece already occurred through one old piece, by (4.3a), so opposite arcs cannot appear. Any forbidden directed cycle could be lifted by replacing each such two-step path independently to give a forbidden closed walk of equal length, since no two pieces are adjacent. For each exterior label the numbers of incoming and outgoing incidences with the pieces are unchanged. Thus exterior residuals and total exterior-to-piece gap cost stay unchanged as well.

The integer potential \(\sum |I|^2\) strictly increases by \(2|I_1\setminus I_2||I_2\setminus I_1|\) per operation and is bounded. At termination all available predecessor sets are nested. At most \(D\) of these are nonempty, since one member of the smallest nonempty set hits all of them. Discard every available piece with empty predecessor set. These pieces had zero residual, their removal changes no other residual, and their external gap cost is saved. At most \(5a/32+D\le a/4\) pieces remain, of total mass at most \(M/4\).

Reduce the remaining pieces to at most \(|P|+2\) by preserving their total mass, their incidence totals from each exterior row in \(P\), and their total gap cost against the exterior. These are at most \(|P|+2\) linear constraints on piece masses. While more columns remain, move along a dependence to the first mass zero, possible since total mass is fixed. Piece exits remain unchanged, and exterior rows outside \(P\) stay clipped to zero even on losing \(t(H)+M<1/4\) relative to their original exit mass.

The final internal ordered gap mass is at most \(M^2/16\). Before removing the arcs among the selected pieces it was at least \(M^2-(1+2D)\lambda M\), by counting the diagonal and the at most \(aD\) selected-to-selected arcs. Indeed these arcs correspond exactly to the old arcs inside \(S\), since each new intra-vertex arc has its head in the exterior. Thus the saving in value is at least
\[
       \frac{M^2}{m}\left(\frac{15}{16}-\frac{1+2D}{a}\right)
          >\frac{M^2}{2m}> |P|h_0\lambda^2 .
\]
The last inequality uses \(a=64m C_0D\) and \(|P|h_0\le28(C_0D)^2\). This more than repays (4.3). The new graph has order at most \(n-h_0+|P|+2<n\) and value below one, contradicting the definition of \(n_V\). This proves the theorem. \(\square\)

**BARRIER.** For comparison, if \(R'\) consists of labels with \(t_r\le\varepsilon\) and \(y_r/t_r\ge L/C\), where \(L=n/D\) and \(\varepsilon<b/2\), T35 (15) gives
\[
 |R'|L^2/C^2\le\sum_{r\in R'}(y_r/t_r)^2
 \le\sum_{i:s_i<\varepsilon}|O_i\cap R'|=O_q(D^2).
\]
T42's \(\Omega(L)\) at three would by itself give only \(L^3=O(D^2)\). In (4.3) the shared low-slack rows instead bound the simultaneous cost of freeing labels for the rearrangement. **OPEN** whether failures in the remaining linear regime exist.


### 4.2. PROVED · The two leaders charge a second predecessor set

For outregular sequences of degree \(d\to\infty\) at three we obtain
\[
 \boxed{\begin{array}{ll}
 \limsup N/d\le113/33 & (\sum s_i=o(d)),\\
 \limsup N/d<17/4 & (S_0<0),\\
 \limsup N/d<39/10 & (S_0<0,\ F[t-t_0]\ge-o(1)).
 \end{array}}                                                   \tag{4.4}
\]
Here \(t_0\) is the positive ordinary minimizer on that face, \(r=\mathbf1-At_0\) signed and \(R=\sum(r_i)_-\). All three bounds concern whole sequences. The latter two have no slack assumption.

Use a normalized price \(p\), either \(y/Y\) with \(H=1\), or \(r_+/Z\) with \(Z=\sum(r_i)_+=1-\delta_0+R,\ H=1/Z\). Write \(a,v,c\) for its top three entries, \(u=1-a\), and set
\[
 l=(H-a)/3,\qquad f=(2H-1)/8 .
\]
We work where \(l,f>0\). For every positive-price \(i\), with \(P_i=p(I_i)\),
\[
 P_i\ge l\quad(O_i\text{ has a sink}),\qquad
 P_i\ge f+p_i/4\quad(O_i\text{ sinkless}).                       \tag{4.5}
\]
For clipped prices these are T42 (10). For signed prices use \(t_0(F_i)=3r(I_i)\le3ZP_i\). A sink \(j\) in \(O_i\) sends only to gaps of \(i\), giving \(1-Zp_j\le3ZP_i\). Otherwise a CH probability \(B[O_i]^T\eta\le\mathbf1\) has each coordinate at most \(1/3\). Average \(1-Zp_j\le3ZP_i+t_0(O_j\cap O_i)\) and multiply by three, giving \(3\le9ZP_i+1-Zp_i+Z(1-P_i-p_i)\). These estimates also hold upon decreasing \(H\). There must be at least four positive prices by taking a source on any smaller support. Taking a source on the top three gives
\[
            c\le\min\{v,\max(u-v-l,\ 4(u-v-f)/5)\}.             \tag{4.6}
\]

Suppose further that \(3a\le B_*\) and a common exit of the two leaders implies \(3(a+v)\le B_*+1-a-v\). These scalar caps will follow from stationarity. Then
\[
 v\le\min\{a,\ u-\min((3-B_*)/4,\ (2H+a)/9,\ 2l/3+f,\ 5l/3)\}.
                                                                    \tag{4.7}
\]
The first option covers a common exit. If the leaders are nonadjacent, use weighted CH in the largest leader's exits as in T40 (11). A row \(j\in O_i\) has internal exit mass at most \((1-Zp_i-t_{0j})/3\) in signed notation. Thus \(3ZP_i+Zp_j\ge(2+Zp_i)/3\), and neither leader occurs in \(I_i\cup\{j\}\). The same works for \(y,Y,t\), using \(1/Y\ge1\). This gives the second option.

For the new options, let \(i\to j\) be the arc between leaders with disjoint exits. Then \(j\) is a sink in \(O_i\), so \(P_i\ge l\). In the positive-price part of \(I_i\) choose \(z\) by reverse CH with internal incoming price at most \(P_i/3\). Neither leader can hit \(z\), by orientation and girth. Consequently
\[
              \min(l,f)\le P_z\le 1-a-v-2P_i/3 .
\]
This proves (4.7). All arguments pass to subsequential limits of the ordered prices, including a vanishing third entry.

**Exact sign test.** Define
\[
       U=4(a^2+v^2+c(u-v))-(4a-B_*)_+^2 .
\]
The lab bounds \(U-T_*\) under (4.6)–(4.7) and \(0\le a\le B_*/3\) by the following strictly negative numbers.
 
| \(H\) | \(B_*\) | \(T_*\) | upper bound |
|---|---|---|---|
| \(1\) | \(33/20\) | \(4-(33/20)^2\) | \(-1901/76320\) |
| \(1/Z_*\) | \((16/13+3(Z_*-1))/Z_*\) | \((4-(16/13)^2)/Z_*^2\) | \(-41941033/3450603520\) |
| \(1\) | \(241/100\) | \(4-(40/29)^2\) | \(-1740079/16820000\) |

Here \(Z_*=161/125\). For each of the two alternatives in (4.6), the bound is increasing in \(v\) before the crossing with \(c=v\), and convex afterwards. Test zero, the upper endpoint, and the admissible crossing, respectively \((u-l)/2\) or \(4(u-f)/9\). Split \(a\) at all intersections of these affine functions and the lines in (4.7), and at \(B_*/4\). Maximize the resulting quadratics at endpoints and interior concave vertices. This verifies a continuum of prices by rational arithmetic.

For clipped prices, suppose \(b/Y+1/d_0\le33/20\). The arc cap \(t_i+3y_i\le b+Y/d_0\) and its common-exit version from (4.1)'s row identity give the two scalar caps. T42 (9) gives
\[
 4-(33/20)^2 <4\|p\|^2-(4a-33/20)_+^2\le U ,
\]
contradicting the first sign. Thus \(b>Y(33/20-1/d_0)\) even without regularity. Use \((N-d)b=(1+3Y)d+\delta+\sum s_i\) for the first assertion of (4.4).

For the ordinary face take any limiting \(L=N/d\), finite by T35 (21). From T42 (12),
\[
 b_0\to b_L=4/(L-1),\qquad
 \limsup R\le b_LL/[2(L-1)(1+\sqrt{L-1})].
\]
At \(L\ge17/4\) these bounds are at most \(16/13\) and strictly below \(36/125\) respectively. On an exit \(j\) the signed stationarity bound is \(t_{0i}+3r_i\le b_0+3R+r_j\) for positive \(r_i\), and the sum for two positive tails obeys the same bound at a common exit. Average over the \(d\) exits of a single tail. After division by \(Z\), the second row's caps hold in the limit since \((b_L+3R)/(1+R)\) increases with \(R\). Also \(H\) is at least the tabulated value in the limit. The signed energy identity gives
\[
 1+3(1-\delta_0)-b_0^2=4\|r\|^2-\|t_0-r\|^2 .
\]
Since \(\|r_-\|^2=O_q(1/n)\), divide by \(Z^2\) and retain the leader's squared loss to obtain \(T_*\le U\) in the limit, impossible.

### 4.3. PROVED / OPEN · What the near-null direction must cancel

Set \(w=t-t_0,\ E=\{s=0\},\ J_s=E^c,\ G_E=F/3+A_{E,:}^TA_{E,:}\). In the convention here \(A_Ew=r_E-y_E\). By T40 (16) we have exactly
\[
        \|r-y\|^2+F[w]/3=\delta-\delta_0=O(1/n).                \tag{4.8}
\]
Indeed \(y_{J_s}=0\), and the omitted squared norm on \(J_s\) is precisely the one in that identity. Thus \(F[w]\ge-o(1)\) implies \(\|r-y\|=o(1)\). For \(L\ge39/10\), \(b_L\le40/29\) and \(\limsup(b_0+3R)<241/100\). Use the **clipped** leader constraints (4.5)–(4.7) with \(H=1\) and the **ordinary** arc caps on the same leaders up to \(o(1)\), since \(\|r-y\|_\infty=o(1)\). The signed common-exit bound remains valid with signed tails too, by bounding the negative predecessors other than the chosen pair by \(R\). In the signed energy replace \(\|r\|^2\) by \(\|y\|^2+o(1)\), and retain the ordinary squared loss at the clipped leader. This yields \(T_*\le U\) in row three, the final contradiction in (4.4).

In particular along any sequence with limiting ratio at least \(39/10\) on that face, \(F[w]\le-\Omega(1)\), \(\|A_Ew\|^2=\Omega(1)\), and both signs of \(w\) carry order-one mass, since \(F[w]\ge-2\|w_+\|_1\|w_-\|_1\). Small \(G_E[w]\) there **requires cancellation**. The near-null premise alone does not give small \(F[w]\). For comparison, if \(F[w]=O(1/n)\) then with \(\sigma=\mathbf1^Tw\),
\[
              \sigma^2=\|w\|^2+2w^Ts+O_q(n^{-1/2}),
\]
by \(Aw=s+r-y\) and the bounded masses. Thus a nonvanishing sum in this regime requires weight concentration or a positive pairing with slack. **OPEN** whether the remaining alternatives are compatible with all first-failure constraints, and whether linear slack is possible.

## 5. PROVED for the stated checks · Reproduction and limits

Run from the workspace directory with

    OPENBLAS_NUM_THREADS=1 python3 -B dag_turn44_uhp_datg_lab.py

The lab requires Python and SymPy. It uses integer masks, arbitrary-precision integers, fractions and exact symbolic algebra. It creates no data files and reads no previous labs. All optimization witnesses are checked by exact equations, signs or matching bounds. The functions divide the work as follows.

* **Two caps.** The path determinants and coefficient signs are universal polynomial checks. The lab also builds the actual arc forms independently for each restriction, tests the weighted cut and triple identities, and enumerates the endpoint systems described in §1.4. The stationary sample is finite. The proof of the contact floor uses no graph enumeration.
* **Relay.** The infeasibility arguments use necessary inequalities on arbitrary first and second shares and arbitrary eligible circulations. No failure to find a numerical optimizer is interpreted as infeasibility. The lab verifies terminal sets, distinguishing outsiders for primeness, the two equalizers on Mirror14, the relaxed LP certificates, the obstruction to cloning, all sibling subsets of that witness and the layer bound. The 68 support trials are separate from the proof for all exponents of the prime family.
* **Branch 1.** The lab expands the actual erased and clipped values for two orientations and multiple partitions, checks the weighted cancellation, block variance and triangle trace identities, and verifies the constants and rigidity calculations. The fractional matrices used to check algebra need not have legal girth. The partition and limiting arguments are proofs in §3, independent of those controls.
* **Branch 2.** The lab checks the rounding costs on all 16 outcomes of four pairs, the exact incidence and potential updates on 695 comparisons with 68 frozen records, and the two-cap cost estimate on 512 rational hinge trials. Another 24 legal examples exercise splitting, sorting incidences on intervals and reducing the number of positive pieces. They include seven eliminations along dependencies. These are controls on the operations. The coefficient inequalities and the three quadratic envelope bounds are checked on their full stated parameter domains.

**OPEN · Remaining scope.** The linear order theorem rules out all superlinear sequences in Branch 2. It does not rule out the linear regime. The reciprocal bounds in Branch 1 leave arbitrarily small positive \(e\) possible at the level of these inequalities. No unconditional statement of automatic balance, all-rate local-sink repayment, or universal two-cap validity follows. In particular neither unrestricted CH at three nor unrestricted CH at all cutoffs is concluded.
