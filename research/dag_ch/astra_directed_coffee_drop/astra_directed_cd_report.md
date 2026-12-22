# Directed, saturated, OAI-coupled Coffee Drop

**OPEN — unrestricted CH(3).** The new reduction is (5). Its right side is a directed routing problem with an explicit positive allowance fixed by the orientation lock. All 24 tested prime rising instances satisfy the proposed bound. A saturated nonprime instance violates it even after optimizing both auxiliary laws along the entire primal–dual line.

**PROVED** below means a mathematical argument or an exact finite certificate. No Lean verification is claimed. I use the supplied [least-order interpolation reduction](../astra_oai_closure/astra_oai_report.md), [four-axis weighting](../neon_minimal_datg/neon_minimal_datg_round13_report.md) and [OAI pruning](../../../checkpoints/shen_extension/vendor/seymour/OAI/Combinatorics/SecondNeighborhood/PruningDefinitions.lean). For fixed first three laws, the bound is always at least as tight as R13 after optimization of its fourth law. Section 4 gives strict separation. I make no claim of strict separation after optimizing the second law too.

## 1. PROVED — all incoming subsets simultaneously

Write \(O_i,I_i,G_i\) for out-neighbors, in-neighbors and gaps. Let
\[
 M_{ik}=O_i\cap I_k,\qquad X_i(S)=G_i\cap N^+(S),\qquad
 Y_s(T)=G_s\cap N^-(T).
\]
For nonnegative probability laws \(x,y\), use variables \(P,Q\in[0,1]^E\) and \(U_*,V_*\in[0,1]^G\). The stars distinguish coverage variables from the skew matrix \(U=A-A^T\). Require
\[
 P_{ij}\le U_{*ik},\quad Q_{ij}\le V_{*ik}\quad(j\in M_{ik},\ k\in G_i),
 \qquad U_{*ik}+V_{*ki}\le1 .
\]
For each column impose
\[
 \boxed{\sum_{i\in T}y_i(1-Q_{is})\le x(Y_s(T))
             \quad(T\subseteq I_s).} \tag{1}
\]
These are ordinary fractional matching cuts. Equivalently, route the discarded masses \(y_i(1-Q_{is})\) to \(h\in G_s\cap I_i\) with capacities \(x_h\) shared within column \(s\). This gives a polynomial-size formulation.

Define \(R_A(x,y\,;z)\) for a row law \(z\) as the maximum of
\[
 \sum_k z_k\left[\sum_{j\in O_k}x_jP_{kj}
             -\sum_{i\in G_k}y_i(U_{*ki}+V_{*ik})\right].
\]
Then
\[
 \boxed{z^T(Ax-Gy)\le R_A(x,y\,;z).} \tag{2}
\]
R13's optimized fourth law gives the same maximum with just the quota
\(\sum_{i\in I_s}y_i Q_{is}\ge b_s(I_s)\), where
\(b_s(T)=\max_{D\subseteq T}[y(D)-x(Y_s(D))]\).
In fact (1) imposes the quota \(b_s(T)\) on **each** \(T\). See §4 for a strict sign change.

**Proof.** Give each pair \((s,T)\) an arbitrary nonnegative multiplier \(h_{sT}\). Use separate copies of the four OAI axes, of masses \(x_j,z_k,y_i,h_{sT}\). The first relation copies the arcs \(j\to i\). The second has \((s,T)\to k\) exactly when \(s\to k\). Seed the left rectangle with \((j,k)\) for every \(k\to j\), the right with \((i,(s,T))\) for \(i\in T\). This is the four-axis clone argument with different seeds on different copies of a column. For positive rational masses one can multiply all axes by the same denominator, prune, then sample one representative per label independently. Expected deleted mass is the scaled deletion count. Every uncovered sampled clone corner stays uncovered after projection, so the expected uncovered allowance can only grow. A weighted choice exists. Continuity of the finite maximum in the pre-dual inequality gives arbitrary nonnegative real weights, including zero coordinates.

A conflict is \(k\to j\to i\to s\to k\). Triangle exclusion makes both diagonals gaps. The OAI \(H\) corner \((j,(s,T))\) costs at most \(\sum h_{sT}x(Y_s(T))\) in total. Project retained left arcs to \(P\) and take the union of retained right arcs over copies to form \(Q\). Their opposite gap images are disjoint. The covered gap mass plus the uncovered \(Z\) charge is at most \(z^TGy\). Retained right mass is at most \(\sum h_{sT}\sum_{i\in T} y_i Q_{is}\). The deletion bound therefore gives
\[
 \max_{P,Q,U_*,V_*}\left\{\text{score}+
 \sum_{s,T} h_{sT}\left[x(Y_s(T))-\sum_{i\in T}y_i(1-Q_{is})\right]\right\}
 \ge z^T(Ax-Gy),
\]
where the maximum so far imposes only coverage and conflict constraints. Minimize over all \(h\ge0\). Linear programming duality imposes (1) simultaneously. Feasibility follows also from \(Q=V_*=1, P=U_*=0\). This proves (2). By minimax over \(z\), a single feasible point can even dominate \(Ax-Gy\) row by row.

## 2. PROVED — exact multiplicity formula for the maximum

In this section take strictly positive laws \(x,y\). On a saturated graph every ordered gap has \(M_{ki}\ne\varnothing\) and \(M_{ik}\ne\varnothing\). For each such gap split one unit by \(\alpha_{kij}\) over \(j\in M_{ki}\). Put
\[
 \ell_{kj}=\sum_{i\in G_k\cap O_j}y_i\alpha_{kij},\qquad
 E_{kj}=(x_j-\ell_{kj})_+.
\]
Allow two types of charges to land on reverse arcs \(i\to s\).

* For each ordered gap \((k,i)\), distribute \(z_k y_i\) over \(s\in M_{ik}\).
* For each arc \(k\to j\), distribute \(z_kE_{kj}\) over all \((i,s)\) with \(k\to j\to i\to s\to k\). Omit this charge if there is no such square.

Call these distributions \(\beta\) and divide the total received by \(i\to s\) by \(y_i\) to get \(c_{is}\). Then
\[
 \boxed{R_A(x,y\,;z)=\min_{\alpha,\beta}\left[
 \sum_{k\to j} z_k E_{kj}
 -\sum_s\int_0^\infty b_s(\{i\in I_s:c_{is}\ge u\})\,du\right].} \tag{3}
\]
Empty path sets on unsaturated graphs can simply be skipped. In particular, saturation does **not** imply every arc lies on a square. Arc \(3\to4\) of `PrimeSat10v_NSC` is an example.

**Proof.** Fix \(Q\), take minimal coverages and write \(v_{ik}=\max_{s\in M_{ik}}Q_{is}\) with empty maximum zero. Then \(P_{kj}\) has cap \(1-\max_{i\in G_k\cap O_j}v_{ik}\). Replace each forward maximum in the cost by a worst-case split \(\alpha\). Bilinear minimax against the capped box for \(P\) gives
\[
 \min_\alpha\sum_k z_k\left[\sum_{j\in O_k} E_{kj}
 (1-\max_{i\in G_k\cap O_j}v_{ik})-\sum_{i\in G_k}y_i v_{ik}\right].
\]
This is convex in \(\alpha\), concave in \(Q\), on compact convex domains. Interchange the minimum and maximum. Both subtracted maxima now admit exactly the charge distributions above. Another bilinear minimax leaves a minimum of \(\sum y_i c_{is}Q_{is}\) under (1) in each column. Sort by decreasing price. The increments of \(b_s\) on successive prefixes are feasible retained masses and attain the integral. Indeed \(y(D)-x(Y_s(D))\) is supermodular by coverage submodularity. Maximizing over subsets preserves supermodularity by taking unions and intersections of maximizers. Thus the increments dominate every subset quota, and are between zero and the new atom's mass. Summation by parts proves optimality.

**Explicit multiplicity bound.** The lab's `price` uses
\(\alpha_{kij}=x_j/(A\operatorname{diag}(x)A)_{ki}\).
For the second charge it chooses \(i\) in proportion to \(y_i\alpha_{kij}\), then for both charges chooses \(s\) with probability \(w_s/(A\operatorname{diag}(w)A)_{ik}\), taking \(w=p\) forward and \(w=x\) in reverse. This gives an upper bound in (3). It uses both paths of a directed square and keeps their actual middle-vertex masses. Replacing the integral by the cost of buying only the whole-column quota at the cheapest prices gives the scalar-quota version.

## 3. PROVED — coupling to the lock and the mixed cubic

For positive equalizers \(C_t x=C_t^T p=\lambda\mathbf1\), set \(m=(x+p)/2\), \(d=p-x\), \(K=1+2t\), \(H=I+3G\), \(\delta=\lambda-1\), \(s=\lambda'=p^TUx\). For any \(y,z\), (2) gives
\[
 \delta\le R_A(x,y\,;z)+z^T[tUx+G(y-x)]. \tag{4}
\]
In particular \(y=x,z=x-\theta d\ge0\) gives \(\delta+\theta t s\le R_A(x,x\,;z)\). More importantly take \(y=z=p\) and average with the reversed instance. The exact left side before applying (2) is
\[
 p^TAx-\tfrac12(p^TGp+x^TGx)
 =\delta-ts-\tfrac12 d^TGd=\delta+B,\qquad
 B=\frac{(1-t)s}{3}+\frac{\|d\|^2}{6}.
\]
The last step uses \(d^THd=-2Ks\). Consequently
\[
 \boxed{\delta\le \mathcal R-B,\qquad
 \mathcal R=\tfrac12[R_A(x,p\,;p)+R_{A^T}(p,x\,;x)].} \tag{5}
\]
The positive allowance survives at \(t=1\). At an interior rising failure (5) bounds the derivative by \(3(\mathcal R-\delta-\|d\|^2/6)/(1-t)\).

For the directed cubic use the weighted path matrix \(M^{\rm wt}=A\operatorname{diag}(m)A\),
\(L=p^T(M^{\rm wt}\circ G)x\), \(T=p^T(M^{\rm wt}\circ A)x\). Every two-step path is a gap path or a transitive triangle. Hence \(L+T=p^TM^{\rm wt}x\). Set
\[
 c=m+\tfrac{1-t}{2}Ud,\quad f=\tfrac d2-\tfrac{1-t}{2K}Hd,
 \quad \mu=m^Tc=\|m\|^2-\tfrac{1-t}{2}s .
\]
The equalizers and \(KUm=-Hd/2\) give \(3Ax=\lambda\mathbf1-c+f\) and \(3A^Tp=\lambda\mathbf1-c-f\). Therefore
\[
 9(L+T)+\|f\|_m^2-\operatorname{Var}_m(c)=(\lambda-\mu)^2.
\]
Here \(\|f\|_m^2=\sum m_i f_i^2\). Subtracting \((1-\mu)^2\) gives exactly \(\delta(\lambda+1-2\mu)\). On the rising branch \(\lambda-\mu>0\) by averaging the two degree vectors and \(\mu<1\). Thus the cubic excess is bounded above by \((\mathcal R-B)(\lambda+1-2\mu)\). This identifies the sign needed from the bilateral Hall problem without discarding the transitive term.

**CONJECTURED-PROMISING / OPEN.** Prove \(\mathcal R\le B\) for prime saturated binary graphs with positive rising equalizers, or just at the least-order configurations supplied by the interpolation reduction. This would prove unrestricted CH(3). A failure requires **every** pair of routings in (3) to leave average residual strictly greater than \(B\). The missing inequality is an upper bound on this optimized residual. Equation (5) alone only bounds it from below.

## 4. PROVED and BARRIER — exact separation and failure of the affine shortcut

Use the saturated graph `Sat14` with successive blocks
\(C_4[K_1,C_4,K_1,C_8^{1,3}]\), numbered 0 to 3. Laws here are uniform within blocks. Internal forward and reverse Hall deficits vanish for identical internal weights. Match step 1 to gap step 2 in the four-cycle, and steps 1 and 3 to gaps 2 and 6 in the eight-cycle, reversing signs for incoming arcs.

**PROVED.** At \(t=1/2\), block numerators of \(x,p\) are \((167,156,159,160)\) and \((159,156,167,160)\) over 642. In units \(1/642^2\), the exact maxima are

| Laws | Whole-column quota | All incoming subsets |
|---|---:|---:|
| \(R_A(x,x\,;x)\) | \(+11\) | \(-10\) |
| \(R_A(x,p\,;p)\) | — | \(+22\) |

For the first row take \(P=1\) on block join \(3\to0\), zero elsewhere. Give \(Q\) values \(1/160\) on \(3\to0\) and \(3/159\) on \(2\to3\). The scalar quota permits paying the remaining 7 per column of block 1 on **internal** arcs with \(Q=7/39\). Cut (1) with \(T=\{0\}\) in each such column forces the external payment \(Q_{0s}\ge7/167\). Moving it there changes the cost from \(4\cdot39\cdot7\) to \(159\cdot7\). For the mixed row add \(2\to3\) to \(P\), and use just the joins \(3\to0,2\to3\) for \(Q\) at \(1/160,11/167\). The lab checks all constraints and equal upper bounds using (3), with the cheapest whole quota for the scalar comparison. Reversing swaps the two singleton blocks. Here \(s=64/642^2\), \(\|d\|^2=128/642^2\) and \(B=32/642^2\), so dropping the allowance fails even though (5) certifies \(-10/642^2\).

**BARRIER.** On the same graph at \(t=1/4\), take \(x=(433,400,409,416)/1658\), with \(p\) swapping 433 and 409. Then \(\lambda=1645/1658\), \(s=768/1658^2\). For **every** pair of probability laws \(y,z\) on the affine line through \(x,p\), independently chosen, the right side of (4) is exactly
\[
 \boxed{78/1658^2>0.}
\]
Indeed \(y,z\) preserve blocks 1 and 3. For block masses indexed modulo four, put \(a_l=x_{l+1}-y_{l+2}\). Per unit of row mass in block \(l\), external \(P\) earns at most \((a_l)_+\) since any external arc covers the entire opposite block. External \(V_*\) costs at least \((-a_l)_+\) by (1) on the whole incoming block \(l+2\) at a column of \(l+3\). These are simultaneous equalities by setting \(P=1\) on \(l\to l+1\) precisely for \(a_l>0\), and \(Q=(-a_l)_+/y_{l+2}\) on \(l+2\to l+3\) with \(0/0=0\). These opposite choices never conflict. Internal and external shadows are disjoint, so internal matching proves all remaining cuts with zero internal variables. Hence \(R_A=\sum z_l a_l\). This exceeds \(z^T(Ax-Gy)\) only by the internal eight-cycle deficit \(416\cdot52/1658^2\). Adding \(\delta=-13/1658\) gives the displayed result, also in reverse. This excludes the affine shortcut without primeness. It leaves open auxiliary laws off this line.

## 5. PROVED and BARRIER — two independent square tests

Let \(r_i=d_i/(2m_i)\), \(D_{ij}=r_i-r_j\), \(W_{ik}=M_{ik}^{\rm wt}M_{ki}^{\rm wt}\) with \(M^{\rm wt}=A\operatorname{diag}(m)A\), and \(J_{ij}^*=A_{ij}(M^{\rm wt}\operatorname{diag}(m)A)_{ji}\). Triangle exclusion supports \(W\) on gaps, and saturation makes it positive on every gap. A cyclic sum over ordered directed squares gives
\[
 2\sum_{ij}m_i m_j J^*_{ij}D_{ij}^2-
 \sum_{ik}m_i m_k W_{ik}D_{ik}^2
 =\tfrac12\sum_{i\to j\to k\to l\to i}
 m_i m_j m_k m_l(r_i-r_j+r_k-r_l)^2.
\]
For one square, the sum of four squared edge differences minus both squared diagonal differences is the alternating square. Counting four rotations gives the stated coefficient.

**BARRIER.** Under ordered gap weights proportional to \(m_i m_k G_{ik}\), the ratio \(\mathbb E[WD^2]/(\mathbb E[W]\mathbb E[D^2])\) lies in \((0.924,0.925)\) on `PrimeSat8v` and \((1.314,1.315)\) on `Cov12`. Both are prime, saturated, rising, and every arc lies on a square. Replacing multiplicity by its mean has no fixed inequality direction.

**PROVED.** On arcs set \(F_{ij}=(1+t)p_i x_j+t x_i p_j\). The divergence of \(\operatorname{diag}(p)(C_t-\mathbf1\mathbf1^T)\operatorname{diag}(x)\) equals \(\delta d\), giving for every cut \(S\)
\[
 \delta d(S)= F_{\rm out}-F_{\rm in}
  -\sum_{i\in S,k\notin S}G_{ik}(p_i x_k-p_k x_i).
\]
For proper nonempty upper ratio cuts, \(d(S)>0\) and the displayed gap capacities are nonnegative.

**BARRIER.** On `PrimeSat8v` at \(t=1/10\), sort by decreasing \(p_i/x_i\) to get \((0,2,3,5,4,6,7,1)\). Allow an outgoing arc to use any incoming arc or crossing diagonal in **any** directed square containing it, with each capacity used once. All seven prefixes violate this Hall test. For the first prefix the demands \(01,02\) see only arc \(50\) and gap \(04\), short by \(10379765990364/104361740213745125\). The lab lists and checks a violating subset per prefix. This says nothing against arbitrary cuts or longer routes.

## 6. PROVED and BARRIER — verification scope

* The [lab](astra_directed_cd_lab.py) contains every graph as outgoing row masks or explicit substitutions. For the larger examples, extend a saturated base by a vertex with out-set \(S\) and in-set \(T=V\setminus(S\cup N^+(S))\). Keep the extension if every vertex of \(N^+(S)\setminus S\) hits \(T\). This supplies both paths on each new gap. The lab rechecks primeness by closing pairs under distinguishing vertices, strong connectivity, saturation, equalizers, the locks, traces, square identities and pruning certificates. The requested 17-vertex control is **unsaturated** inside its five-cycle.
* **PROVED.** All 24 prime tests through order 16 give \(\mathcal R-B<0\). The proportional route alone gives a positive upper bound in nine, including \((0.00825,0.00827)\) on `PrimeSat8v`. The numerical LP proposes prices only. For \(Lv\le b,\ 0\le v\le1\) and any nonnegative prices \(h\), the lab checks \(c^Tv\le h^Tb+\sum(c-L^Th)_+\) in rational arithmetic. Printed decimal values are for readability.
* **BARRIER.** `End9` rises on the **entire** interval. With \(u=t(t+1)\), \(D=160u+91\), its positive equalizers give \(\lambda=(140u+79)/D<1\), \(s=100(2t+1)/D^2>0\). After clearing denominators, the lab checks the resulting identities of degree at most four at five points. A positive derivative does not imply a crossing.
* **BARRIER.** For a fractional test use support \(A_0=C_7^{1,2}\) and \(A=A_0-\epsilon e_0e_2^T\), \(0<\epsilon\le1/5\), \(t=1/2\). Support is prime and saturated. The soft gap at \((2,0)\) has no two-step path. In fact entrywise soft saturation forces binary arcs. If \(0<A_{ij}<1\), then \(G_{ji}>0\) while triangle exclusion forces \((A^2)_{ji}=0\). With \(E=A_0-A\), applying (5) to the support scores requires subtracting \(L_E=p^TEx+p^TEp+x^TEx\) on the right. Indeed \(G_A=G_{A_0}+E+E^T\). Set \(D=26803-29512\epsilon-3260\epsilon^2\). Direct substitution gives
\[
 s=128\epsilon^2(79436+171037\epsilon-9550\epsilon^2)/D^2>0,\quad
 \delta+L_E=6\epsilon^2(4368889-448636\epsilon-81500\epsilon^2)/D^2>0 .
\]
Thus the support-only target \(\mathcal R_{A_0}\le B\) fails arbitrarily near a binary extremizer. The lab gives the positive equalizer numerators, checks identities of degree at most five at six rational points, and certifies the corrected bound there. All numerators stay positive even on replacing negative terms by their worst endpoint values.

**OPEN.** Neither the failed shortcuts nor the finite tests decide (5)'s proposed upper bound on prime saturated binary rising configurations. No example here has \(\lambda>1\).
