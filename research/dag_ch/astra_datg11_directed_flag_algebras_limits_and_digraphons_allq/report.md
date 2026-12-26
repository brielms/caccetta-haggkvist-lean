# Directed graph limits and the exact Caccetta–Häggkvist threshold

**DATG · Pillar 11 · All integer cutoffs \(q\ge2\)**

## Abstract

Let \(\alpha_q\) be the largest essential minimum outdegree of a nonnegative unit-bounded kernel with zero cycle densities through length \(q\), including the reciprocal-pair test. We prove that the maximum exists, that a binary outregular maximizer can be chosen with atomless row and column profile laws, and that
\[
 \boxed{\quad\alpha_q
 =\sup_{D:\,g(D)>q}\frac{\delta^+(D)}{|D|}
 =\frac1q\sup_{D:\,g(D)>q}v(I+qA_D).\quad}                         \tag{1}
\]
Here \(v(M)=\max_{p\in\Delta}\min_i(Mp)_i\). The conjecture `LiteralAllQCH q` is exactly \(\alpha_q=1/q\). The diagonal credit in the finite game recovers the equality case lost in a naive limit.

The scalar cut metric can lose the reciprocal-pair test. We identify the precise compact closure and give an explicit lift back to binary kernels preserving both degree functions. The lift also treats the repository's soft weighted predicate.

We prove the bound for quasinilpotent kernels, compact Abelian convolution kernels, kernels with conditionally positive semidefinite symmetric gap, and quantitative spectral and rank classes. Rank \(r\) admits an exact reduction to at most \(r\) vertices. We compute spectra and cut estimates for the circle and genuine infinite substitutions, including sharp orders of finite-rank approximation in cut distance.

**Status.** These are mathematical proofs with a [finite exact verifier](verify_astra_datg11.py). Unrestricted step kernels and unrestricted finite rank each encode the full conjecture. Neither general CH nor the case of arbitrary normal operators is settled here. No Lean certification or literature priority is claimed.

## 1. Kernels, cycles and probability spaces

Use a standard atomless probability space \((X,\mu)\), identified modulo null sets with the unit interval. Products and disjoint unions with prescribed masses will be convenient. A measurable kernel \(0\le W\le1\) is oriented in the marginal sense if \(W+W^\top\le1\) almost everywhere. Write
\[
 T f(x)=\int W(x,y)f(y)\,d\mu(y),\qquad d=T1,\qquad
 \delta(W)=\operatorname{ess\,inf}d,\qquad e(W)=\int d .
\]
Adjoints on complex \(L^2\) use the transposed real kernel. The constant-one kernel is \(J\). We write \(W^{[j]}\) for the kernel obtained by integrating a path of \(j\) arcs, with \(W^{[1]}=W\).

**Convention on loops.** Choose a Borel version and set \(W(x,x)=0\). The diagonal has product measure zero. The integral of an arbitrary version on that diagonal is not an invariant, and a Hilbert–Schmidt operator need not have a trace. Thus \(t_1=0\) is a convention on this space. For \(k\ge2\) we have the invariant identities
\[
 t_k(W)=\int_{X^k}\prod_{i=1}^k W(x_i,x_{i+1})\,d\mu^k
       =\int W^{[k-1]}(x,y)W(y,x)\,d\mu^2
       =\operatorname{tr}(T^k),\qquad x_{k+1}=x_1.               \tag{2}
\]
Indeed \(T\) is Hilbert–Schmidt with squared norm \(\int W^2\). Split the power into two Hilbert–Schmidt factors and use the trace pairing of their kernels, first on finite sums of rectangles and then by \(L^2\) approximation. Fubini gives the path formula. For these \(k\), vanishing is equivalent to almost everywhere vanishing of the *rooted integral* with \(x_1\) fixed and the other coordinates integrated. One cannot read this information from arbitrary diagonal values of an \(L^2(X^2)\) representative of \(T^k\).

Define
\[
 \mathcal Q_q=\{W:\ W+W^\top\le1,\ t_k=0\ (2\le k\le q)\},
 \qquad
 \mathcal R_q=\{W:\ W+W^\top\le1,\ t_k=0\ (3\le k\le q)\}.
\]
All kernels here are unit-bounded and nonnegative. On a finite partition of cell masses \(p_i>0\) the step kernel of \(C\) acts on cell values by \(C D_p\), \(D_p=\operatorname{diag}p\). A positive diagonal cell is a square of positive measure. It cannot be erased by changing pointwise loops. In \(\mathcal Q_q\) all such cells vanish by \(t_2=0\).

**Lemma 1 (support).** For \(S=[W>0]\) and \(k\ge2\), \(t_k(S)=0\) iff \(t_k(W)=0\). If \(W\in\mathcal Q_q\) then \(S\in\mathcal Q_q\) and \(d_S\ge d_W\) almost everywhere.

*Proof.* The two products in (2) are positive on exactly the same set. A nonnegative function of integral zero vanishes almost everywhere. In particular \(W(x,y)W(y,x)=0\) almost everywhere, so \(S+S^\top\le1\). Fubini gives degree domination. \(\square\)

**Lemma 2 (phase lift).** Every \(W\in\mathcal R_q\) has a binary lift \(L(W)\in\mathcal Q_q\) on \(X\times\mathbb T\), with \(\mathbb T=\mathbb R/\mathbb Z\) carrying uniform measure. Put
\[
 L(W)((x,u),(y,v))=[\,0<(v-u)\bmod 1<W(x,y)\,].                 \tag{3}
\]
Both the in- and outdegree functions are the original functions pulled back from \(X\).

*Proof.* The opposite intervals on the phase circle are disjoint since their lengths sum to at most one. Integration in either phase gives \(W(x,y)\). A positive lifted product of length \(k\ge3\) projects into the positivity set of the original product, a null set. This proof also works over finite outer labels with their prescribed law, including repeated labels in a projected tuple. The lift need not have cut distance zero from \(W\). \(\square\)

There is a probabilistic distinction. Sample **one** state on each unordered pair with probabilities \(W(x,y),W(y,x),1-W(x,y)-W(y,x)\) for the two directions and absence. The mutual state has probability zero even if \(W(x,y)W(y,x)>0\). For a simple oriented cycle of length at least three the unordered pairs are distinct and the product in (2) is the correct conditional probability. See [Diaconis–Janson, §9](https://arxiv.org/abs/0712.2749) for the joint-state representation of directed limits.

## 2. Exact transfer at a fixed cutoff

Finite graphs are nonempty, oriented and loopless. A shortest positive closed subwalk is a directed cycle. Write \(g(D)=\infty\) for acyclic graphs. For the moment define \(\alpha_q=\sup_{\mathcal Q_q}\delta\).

**Theorem 3.** At the same \(q\), each of the following universal statements implies every other one.

| Form | Assertion |
|---|---|
| [`LiteralAllQCH q`](../../../LeanCH/DATG/Core.lean#L318) | \(g(D)>q\) implies \(q\delta^+(D)\le n-1\) on \(n\) vertices. |
| Weighted oriented game | \(g(D)>q\) implies \(v(I+qA_D)\le1\). |
| Weighted degrees | On every such \(D\) and positive probability vector \(p\), \(\min_i(A_Dp)_i<1/q\). The non-strict version is equivalent as a universal assertion. |
| [`WeightedAllQCH q`](../../../LeanCH/DATG/Core.lean#L401) | For soft \(C\ge0,\ C+C^\top\le J,\ C_{ii}=0\) and \(p\in\Delta\), if all \((Cp)_i\ge b>1/q\), then \(\operatorname{tr}((CD_p)^j)>0\) for some \(3\le j\le q\). |
| Continuum | \(\delta(W)\le1/q\) on any one of binary \(\mathcal Q_q\), fractional \(\mathcal Q_q\), or \(\mathcal R_q\). |

The game credits the vertex's own mass. A strict failure persists under perturbation to positive \(p\). Rescale by the minimum score to obtain precisely [`WeightedAllQCHCE`](../../../LeanCH/DATG/AllQTower.lean#L2289), with total mass below one. Conversely normalize that witness. The soft predicate omits the reciprocal-pair trace.

*Proof.* We give the numerical identities behind the equivalence.

**Sampling.** For \(W\in\mathcal R_q\) take \(n\) independent labels and conditionally independent unordered-pair states as above. For each injection of a forbidden cycle of length at least three the expected indicator is zero. There are finitely many injections. The graph is therefore \(q\)-free almost surely. Conditional only on label \(x_i\), its outgoing count has law \(\operatorname{Bin}(n-1,d(x_i))\). For any \(\eta>0\) the chance that some outgoing count is below \((n-1)(\delta(W)-\eta)\) is at most \(n\exp(-2(n-1)\eta^2)\) by Hoeffding's inequality and a union bound. This proves the upper bound by the first supremum in (1). The converse uses the equal-cell step kernel of \(D\). Its short traces vanish because a nonzero term would give a closed walk. Together with the two lemmas this proves equality of all three continuum suprema and the finite degree supremum. A soft failure gives an \(\mathcal R_q\) step failure by discarding zero masses. A forbidden-degree binary step example from a finite graph is already a soft failure.

**Substitution and the missing unit.** On the circle put
\[
       a=1/q,\qquad W_q(x,y)=[\,0<(y-x)\bmod1<a\,].
\]
Its degree is \(a\). No sum of at most \(q\) permitted increments is a positive integer. Partition the interval into blocks of masses \(p_i>0\), put complete joins on arcs of \(D\), and put a rescaled copy of \(W_q\) inside each block. A cycle traversing blocks compresses, by suppressing constant runs cyclically, to a positive closed walk on the base of no greater length. Internal cycles have density zero. The degree in block \(i\) is
\[
                      (A_Dp)_i+a p_i .                           \tag{4}
\]
This proves \(\alpha_q\ge v(I+qA_D)/q\) by continuity in \(p\). Uniform \(p\) gives the reverse inequality in (1) after taking suprema, since the score divided by \(q\) is \((\delta^+(D)+1/q)/n\) at its minimum. Thus even a literal failure at \(q\delta^+=n\) gives a **strict** continuum failure of size at least \(1/(qn)\). Conversely a strict continuum failure samples to a literal failure. Equation (4) makes every finite positive weighted degree floor strictly below \(\alpha_q\). Hence the weaker weighted statement suffices by sampling, and the stronger follows from the continuum statement. Finally \(\alpha_q\ge a\) by the circle. \(\square\)

One can also substitute a directed \((q+1)\)-cycle inside every vertex of a literal failure. With order \((q+1)n\) the minimum degree is \((q+1)\delta^+(D)+1\). For general rational weighted failures see [Pillar 15, §1](../astra_datg15_operadic_substitution_and_grand_allq_unification/report.md).

**The quantifier on sequences matters.** If a literal witness exists, replace each vertex by \(q\) independent copies and each arc by all joins in its direction. Every degree is at least \(n\) at order \(qn\), so trim each row to exactly \(n\). This remains a witness. Equal independent blowups of the trimmed graph have the same step kernel up to relabeling and limit floor exactly \(1/q\), even though \(\alpha_q>1/q\) under the hypothesis. A fixed amplified witness supplies a strict surplus. A maximizing sequence is needed to force the optimum by compactness alone.

### 2.1. Removal and quantitative separation

The proof needs no removal lemma at zero densities. For approximate constraints use the [directed removal lemma, Fox](https://annals.math.princeton.edu/wp-content/uploads/annals-v174-n1-p17-p.pdf#page=16). On oriented graphs with \(o(n^k)\) copies for each \(3\le k\le q\), delete \(o(n^2)\) arcs in total, taking the union of deletion sets for the finitely many patterns. If the cost is \(\varepsilon n^2\), remove also the at most \(\sqrt\varepsilon n\) vertices losing more than \(\sqrt\varepsilon n\) outgoing arcs. Every remaining vertex loses at most \(2\sqrt\varepsilon n\) outgoing arcs from the two operations combined. This proves the asymptotic minimum-degree bound \((\alpha_q+o(1))n\). The vertex deletion is essential for this argument.

For \(b>\alpha_q\) choose \(n\) with \((n-1)(b-\eta)>n\alpha_q\) and \(n e^{-2(n-1)\eta^2}<1\), where \(0<\eta<b-\alpha_q\). If \(W+W^\top\le1\) and \(\delta(W)\ge b\), the same sample, now allowing cycles, gives
\[
       \sum_{k=3}^q (n)_k\,t_k(W)/k
            \ \ge\ 1-n e^{-2(n-1)\eta^2}.                       \tag{5}
\]
Here \((n)_k\) counts injections. The left side is the expected number of simple directed cycles in the range, and every successful degree sample must contain one. This uses the unknown sharp threshold \(\alpha_q\). Replacing it by \(1/q\) without an additional argument would assume the goal.

## 3. The exact compactification

Use
\[
 \|U\|_\square=\sup_{A,B}\left|\int_{A\times B}U\right|,\qquad
 \delta_\square(U,V)=\inf_\phi\|U-V^\phi\|_\square
\]
with measurable sets and a **common** measure-preserving bijection modulo null sets on the two coordinates. Identify points at zero distance. Separate row and column permutations would destroy the cycle problem.

**Theorem 4.** In this metric
\[
       \overline{\mathcal Q_q^{\,\mathrm{binary}}}
       =\overline{\mathcal Q_q}=\mathcal R_q .
\]
The space on the right is compact. The original \(\mathcal Q_q\) is compact exactly when the tested lengths include four. The degree floor is upper semicontinuous. In particular the supremum defining \(\alpha_q\) is attained in binary \(\mathcal Q_q\) for every cutoff.

*Proof.* Here are details of the directed compactness argument, following the partition principle in [Lovász, *Large Networks and Graph Limits*, Chapters 7–9](https://lovasz.web.elte.hu/bookxx/hombook-almost.final.pdf#page=127).

1. **Precompactness.** Conditional expectation onto \(\mathcal P\times\mathcal P\) is an orthogonal projection. If the residual has cut norm above \(\epsilon\), refine \(\mathcal P\) by the two witnessing sets. There are at most four times as many parts. Testing the increment against the rectangle of \(L^2\) norm at most one shows that squared projection norm rises by at least \(\epsilon^2\). Total energy is at most one. Starting with one part gives a uniform bound on partition size. Relabel parts as intervals. With boundedly many parts, converging endpoints and entries imply \(L^1\) convergence, so these approximants admit finite nets.
2. **Completeness.** Extract a subsequence of a cut Cauchy sequence with summably small successive distances and align successively. A weak-* convergent subsequence in the unit ball of \(L^\infty\) exists by separability of \(L^1\). The pointwise linear bounds including \(W+W^\top\le1\) pass by testing against nonnegative functions. The uniform Cauchy bound against rectangles passes to the limit one rectangle at a time, giving cut convergence. The original Cauchy sequence follows. At distance zero there is also no ambiguity about \(t_2\). Aligned cut convergence implies weak \(L^2\) convergence by density of rectangle sums. Applying lower semicontinuity of the norm in both directions gives equal norms at distance zero, hence strong \(L^2\) convergence along the alignments. This preserves \(t_2\).
3. **Counting.** For \(k\ge3\), telescope one edge at a time in (2). After fixing the other vertices, the remaining factors separate into two functions in \([0,1]\) at the free endpoints and a bounded scalar. Layer cakes bound each difference by the cut norm. Thus \(|t_k(U)-t_k(V)|\le k\delta_\square(U,V)\), proving compactness of \(\mathcal R_q\). The proof fails when the reverse edge uses the same pair.
4. **Density.** The samples of §2 converge in cut distance to \(W\in\mathcal R_q\) in probability. To see this, first compare the adjacency matrix with its conditional mean. Each cut sum is a sum of independent contributions over unordered pairs with bounded range. Hoeffding and the union bound over at most \(4^n\) cuts give \(o(1)\) normalized discrepancy in probability. Step cuts optimize at whole cells by separate linearity. The diagonal cost is at most \(1/n\). Approximate \(W\) in \(L^1\) by a fixed step kernel \(U\). Off the diagonal the expected normalized absolute error of the sampled matrices is at most \(\|W-U\|_1\). For \(U\), grouping labels by part gives convergence by the law of large numbers for the part masses. Markov's inequality and arbitrarily fine approximation finish the proof. These samples are binary and \(q\)-free.
5. **Reciprocity.** Put \(H=\min(W,W^\top)\). If \(t_2(W)>0\), then \(H\) is a nonzero symmetric kernel, so
   \[
              t_4(W)\ge t_4(H)=\|T_H^2\|_{\rm HS}^2>0 .
   \]
   Thus the presence of the fourth test forces \(\mathcal R_q=\mathcal Q_q\). For the converse split into two equal parts, put \(1/2\) in both directions across parts, and zero inside. All odd cycles vanish and \(t_2=1/8\). By step 4 it is a cut limit of binary oriented bipartite graphs with every shorter required test zero whenever the fourth test is absent. This also disproves cut continuity of \(t_2\) on the ambient space.
6. **Objective.** For aligned kernels \(\|d_U-d_V\|_1\le2\|U-V\|_\square\), by testing the positive and negative sets against the whole space. Hence a common lower bound passes to the limit, and \(\delta(W)\ge\limsup\delta(W_n)\) under cut convergence. Deleting all outgoing arcs on a shrinking positive set shows why continuity fails. Maximize on \(\mathcal R_q\), then use Lemma 2 to attain the same value in binary \(\mathcal Q_q\). \(\square\)

For \(W\in\mathcal Q_q\) a quantitative obstruction to quasirandomness follows from counting. If \(e=e(W)>0\) and \(3\le k\le q\), then \(\|W-eJ\|_\square\ge e^k/k\). When both degrees are constant the proper mixed centered terms in the cycle expansion vanish. Indeed each nonempty proper set of centered arcs has a path endpoint to integrate out. In that case \(\operatorname{tr}((T-eT_J)^k)=-e^k\) for every tested \(k\ge2\).

## 4. Extremizers and their variations

Write \(\alpha=\alpha_q\). In particular \(0<a\le\alpha\le1/2\), the upper bound following by averaging orientation. We separate consequences for all maximizers from properties obtained by an additional choice.

### 4.1. Reweighting, games and the dual equation

Use the continuum game
\[
 v_q(W)=q\,\sup_{\rho\ge0,\ \int\rho=1}
             \operatorname{ess\,inf}_{\mu} T_W\rho .               \tag{6}
\]
Densities are in \(L^1\), and the essential infimum tests the original rows. The integral here makes sense by boundedness. On an atomless space the mass of a singleton is zero. Inserting an identity operator on densities would assign an artificial pointwise credit. Instead, (4) recovers the finite game with its diagonal credit. Filling each block by \(W_q\) gives exactly \(v(I+qA)\) in (6). At prescribed block masses, uniform conditional densities attain the internal floor \(a\) and column regularity bounds it above by averaging.

**Invariance and minimax.** Pullback along a measure-preserving map leaves (6) unchanged. An input density upstairs pushes down to a density downstairs with the same output after pullback, and all downstairs densities lift. At distance zero the kernels have a common pullback. Indeed, on the interval take the joint laws of a point and its image under successive alignments. Pass to a weak limit of couplings on the compact square. The integral of \(|U(x,x')-V(y,y')|\) against two independent copies of the coupling tends to zero by the strong convergence in Theorem 4. It is continuous along this sequence of couplings by continuous \(L^1\) approximation of the two kernels, since all marginals are fixed. The limiting coupling thus gives the asserted pullback.

Let \(K\) be the support of the row law in the weak unit ball of real \(L^2\), and \(C\) its weakly closed convex hull. There is an exact compact dual
\[
       v_q(W)/q=\min_{b\in C}\operatorname{ess\,sup} b .
\]
Indeed densities in \(L^2\) suffice by truncation, since \(T\) contracts \(L^1\) to \(L^\infty\). For such a density the original row infimum equals the minimum of its pairing on \(C\). If every \(b\in C\) has essential supremum above \(c\), each pairs above \(c\) with some normalized indicator. By weak compactness finitely many such tests suffice. Their vector of pairings maps \(C\) to a compact convex set disjoint from the orthant with every coordinate at most \(c\). Strict separation gives nonnegative separating weights, normalizable to sum one. The corresponding mixture of indicators has floor above \(c\). This proves the difficult inequality. The reverse follows by pairing, and the minimum exists by weak lower semicontinuity of the supremum of these tests.

**Theorem 5 (global game and complementary slackness).** The maximum of (6) on \(\mathcal Q_q\) is \(q\alpha\), attained at any degree maximizer \(U\) by \(\rho=1\). For every such \(U\), with \(T=T_U\),
\[
 \operatorname{ess\,inf}Th\ \le\ \alpha\int h
                  \le\ \operatorname{ess\,sup}Th\qquad(h\in L^\infty_{\mathbb R}).
                                                                    \tag{7}
\]
There exist probability densities \(p_n\) with
\[
       T^*p_n\longrightarrow\alpha1\quad\text{in }L^2,\qquad
       \int p_n(d_U-\alpha)\longrightarrow0 .                      \tag{8}
\]
On the weak \(L^2\) support \(K\) of the law of the rows \(r_x=U(x,\cdot)\), there is an exact probability multiplier \(\pi\) satisfying
\[
             \int_K r\,d\pi(r)=\alpha1,\qquad
             \langle r,1\rangle=\alpha\quad\pi\text{-a.s.}         \tag{9}
\]

*Proof.* Replace \(\mu\) by \(\rho\mu\). Absolute continuity of the product laws preserves all zero integrals. This is again an atomless probability space, and dropping rows where \(\rho=0\) can only improve the floor. Thus (6) is bounded by \(q\alpha\). At a maximizer use \(\rho=(1\pm t h)/(1\pm t\int h)\) with small positive \(t\). Since \(T1\ge\alpha\), any strict reversal in (7) would give a uniform improvement. The exact right derivative of the floor along a bounded mean-zero \(h\) is
\[
 \left.\partial_{t+}\operatorname{ess\,inf}(d_U+tTh)\right|_{0}
       =\lim_{\epsilon\downarrow0}
           \operatorname{ess\,inf}_{d_U<\alpha+\epsilon}Th
       \le0 .
\]
For the upper estimate restrict to \(d_U<\alpha+t^2\). For the lower estimate first fix \(\epsilon\), since bounded \(Th\) excludes rows outside that set for sufficiently small \(t\). This gives the active-row form of the variation without presuming an active set of positive measure.

The \(L^1\)-closed convex hull of the functions \(T^*p\) for probability densities \(p\) contains \(\alpha1\). Otherwise separation by a bounded \(h\) contradicts (7), since averaging \(Th\) over densities approaches either essential endpoint. Convex combinations are already realized by densities. Uniform boundedness by one upgrades \(L^1\) convergence to \(L^2\). Integrating gives the slack assertion. The weak unit ball of separable \(L^2\) is compact metrizable. Push \(p_n\mu\) to the row support and pass to a weak limit of probabilities. Testing against continuous linear functionals gives the barycenter in (9). Every support row has mean at least \(\alpha\), forcing equality on the multiplier. \(\square\)

A uniformly integrable subsequence in (8) gives a weak \(L^1\) limit \(p\) with \(T^*p=\alpha1\). If such \(p\) is positive almost everywhere, all rows bind almost everywhere. The compact profile multiplier alone need not supply a positive density on the original space.

**Two limitations of (6).** Take \(m=q+1\) equal cyclic cells with arcs only to the successor, and value \(h(y)\in[0,1]\) on these arcs, with identical laws of \(h\) in each target. Then \(v_q/q=\operatorname{ess\,sup} h/m\), since the minimum incoming allocation is bounded by its average and one can concentrate equally in high-value portions. If \(h<1\) almost everywhere with essential supremum one, the supremum is unattained. With \(h\) the indicator of a shrinking positive fraction the kernels converge in \(L^1\) to zero while the game stays positive. Conversely zeroing a shrinking positive fraction of the source rows of the complete joins gives value zero while the limit has positive value. Thus neither semicontinuity direction justifies game attainment. The proof used the global degree problem.

### 4.2. Irreducibility, saturation and twin profiles

**Theorem 6.** Every maximizer \(U\) is irreducible in the measurable sense. There exists a binary maximizer \(B\) of greatest total edge mass among all maximizers. It is maximal for addition of arcs modulo null sets, has no positive-mass class of equal rows or of equal columns, and satisfies
\[
 \left.
 \begin{array}{c}
 A\cap C=\varnothing,\\
 B^{[j]}=0\text{ a.e. on }C\times A,\quad 1\le j<q
 \end{array}
 \right\}\quad\Longrightarrow\quad
 B=1\text{ a.e. on }A\times C .                                   \tag{10}
\]
There also exists a binary maximizer \(U_0\) with degree identically \(\alpha\) almost everywhere and both profile laws atomless.

*Proof.* A proper positive-measure absorbing set \(A\) would have normalized restriction of degree floor at least \(\alpha/\mu(A)>\alpha\). More generally, for any positive set \(A\),
\[
 \operatorname{ess\,inf}_{x\in A}
    \left(d_U(x)-\int_{A^c}U(x,y)\,d\mu(y)\right)\le\alpha\mu(A).
                                                                    \tag{11}
\]
The degree maximizers in \(\mathcal R_q\) form a compact set and \(e\) is continuous there. Maximize it, then lift by (3). This proves existence of \(B\). Any positive addition preserving the tests would improve its mass. In (10), between two successive new arcs on a cycle, including cyclic return to a single new arc, there must be an old path from \(C\) to \(A\) of length at most \(q-1\). Its integrated contribution vanishes, so filling the rectangle is safe.

If the rows agree almost everywhere on a class \(A\) of positive mass, they vanish on \(A\) as targets by \(t_2=0\). For \(2\le j\le q\),
\[
       \int_{A^2} B^{[j]}(x,y)\,d\mu^2
             =\mu(A)\int_A t_j(B;y)\,d\mu(y)=0 ,
\]
where \(t_j(B;y)\) is the rooted integral. In the first edge of the path replace the row of \(x\) by the common row of \(y\), which Fubini permits with the independent intermediate vertex. Filling \(A^2\) by the circle is now safe. A mixed cycle would contain a positive old path from \(A\) back to \(A\), and a wholly new one is excluded internally. This contradicts edge maximality. Transposition gives the same filling argument for equal columns, since the inserted circle can be transposed back and only increases degrees. Hence neither profile law has an atom.

Finally put \(s(x)=\alpha/d_B(x)>0\) almost everywhere and take \(U_0=L(sB)\). This is regular and binary. Equality of two lifted rows implies equality of their phase averages \(s(x)B(x,\cdot)\), hence of their original binary supports. Equality of lifted columns similarly implies equality of \(s(\cdot)B(\cdot,y)\) and thus of the original columns. Positive-measure twin classes cannot arise. \(\square\)

**Full addition test.** For \(E\subseteq\{B=0\}\) of positive measure and \(H=1_E\), at least one polynomial \(t_k(B+tH)\), \(2\le k\le q\), has a positive nonconstant coefficient. Indeed at \(t=1\) the reciprocal test already detects any orientation failure. All coefficients are sums of nonnegative mixed cyclic integrals. The linear coefficient is
\[
                  k\int H(x,y)B^{[k-1]}(y,x)\,d\mu^2 .             \tag{12}
\]
This gives an exact variational test at **all orders**. Formula (10) is a consequence where one controls every old return between the new arcs. A general measurable set need not contain a positive rectangle, and vanishing of the first variation alone does not evaluate the higher mixed terms.

**The smallest exact factor.** The binary choices have zero integral of the Shannon entropy of the three unordered-pair states, the minimum possible. That fact alone does not single out a presentation. Pulling back along an extra atomless coordinate creates many copies of a point. There is a separate minimality statement for the information needed to recover the kernel.

For either \(U=B\) or \(U=U_0\), send \(x\) to the joint profile
\[
          Z(x)=(U(x,\cdot),U(\cdot,x))\in L^2(X)\times L^2(X).
\]
Give the target the law of \(Z\). This is a standard atomless probability space by separability and Theorem 6. Let \(P\) be conditional expectation onto \(\sigma(Z)\). Both \(T_U f\) and \(T_U^*f\) are measurable there, by pairing profiles with \(f\). Consequently \(T_U=PT_UP\). Testing on rectangle indicators shows that the kernel equals its conditional expectation on \(\sigma(Z)\otimes\sigma(Z)\). Hence \(U(x,y)=U^\#(Z(x),Z(y))\) almost everywhere for a measurable kernel \(U^\#\). For almost every \(z\), the pair of profiles of \(U^\#\) at \(z\), pulled back along \(Z\), is exactly \(z\) as a pair of \(L^2\) classes, by Fubini. Distinct points in this conull set cannot be twins. Moreover any factor through which \(U\) is recovered makes its row and column profiles measurable, so it contains \(\sigma(Z)\) modulo null sets. The factor is minimal in this precise sense. Its cycle densities, degree law and binary property are unchanged. For background on the profile approach see [Lovász–Szegedy, *Regularity partitions and the topology of graphons*](https://arxiv.org/abs/1002.4377).

We have not proved that every maximizer is binary or regular, or that the edge-maximal and outregular choices must coincide.

## 5. Operator classes

### 5.1. Volterra kernels, vanishing moments and the Perron obstruction

**Theorem 7.** For every nonnegative unit-bounded kernel, \(\delta(W)\le r(T)\). Quasinilpotence is equivalent to \(t_k(W)=0\) for every \(k\ge2\), and forces \(\delta(W)=0\).

*Proof.* Positivity gives \(T^n1\ge\delta(W)^n1\). Apply the spectral radius formula. By the trace theorem for trace-class operators (Lidskii) and spectral mapping,
\[
               t_k(W)=\sum_j\lambda_j^k,\qquad k\ge2,
\]
where the nonzero eigenvalues are listed with algebraic multiplicity and \(\sum|\lambda_j|^2\le\|T\|_{\rm HS}^2\) by Schur's inequality. Thus quasinilpotence suffices. Conversely, if all traces vanish, the meromorphic function \(\sum_j\lambda_j^2/(1-z\lambda_j)\) vanishes near zero. The sum is normally convergent on compact sets away from its isolated poles. A nonzero eigenvalue gives a pole whose residue is minus that eigenvalue times its multiplicity, impossible by continuation. \(\square\)

For example, a kernel supported on a strict measurable order \(h(x)<h(y)\) has all these traces zero. For the usual Volterra support \(x<y\), \(W^{[n]}(x,y)\le\mathbf1_{\{y>x\}}(y-x)^{n-1}/(n-1)!\). More generally in a finite upper block triangular decomposition, short returns are confined to diagonal blocks. An absorbing terminal block of mass \(p\) and internal floor \(b\) gives \(\delta(W)\le pb\). A terminal quasinilpotent block forces zero. The irreducibility in Theorem 6 precludes a proper terminal block at the maximum.

**Why a universal spectral-radius bound would be too strong.** In \(m=q+1\) equal successor blocks insert the Volterra kernel \(x<y\) within each block. This is \(q\)-free with floor \(1/m\). The same function \(f(x)=2^{-x}\) in every block satisfies
\[
       Tf(x)=\frac1m\left(\int_0^1f+\int_x^1f\right)
             =\frac{f(x)}{m\log2}.
\]
This is the radius. Indeed \(f\) is bounded above and below by positive constants, \(T\) maps \(L^2\) into \(L^\infty\) with norm at most one, and iteration bounds \(\|T^n\|\) by a constant times this eigenvalue to the power \(n-1\). Hence \(r(T)>1/q\) whenever \(q/(q+1)>\log2\), an infinite range. The comparison loses row information even within a cyclic substitution.

### 5.2. Finite rank and the exact finite obstruction

Let \(\beta_r\) be the maximum of \(\min_i(A_Dp)_i\) over \(q\)-free graphs of order at most \(r\) and \(p\in\Delta\). Zero coordinates may be discarded, as this only deletes tests. Finitely many LPs on compact simplices suffice.

**Theorem 8 (compression and separation).** For each \(r\ge1\),
\[
 \max_{\substack{W\in\mathcal Q_q\\\operatorname{rank}T_W\le r}}\delta(W)
 =\beta_r,\qquad
 \alpha_q-\beta_r\ \ge
 \frac{1}{\sum_{j=1}^r\alpha_q^{-j}}
 \ \ge\ \frac{1}{\sum_{j=1}^r q^j}.                              \tag{13}
\]
In particular the floor vanishes for rank at most \(q\). At rank at most \(q+1\) the best floor is \(1/(q+1)\).

*Proof.* Step realizations give the lower bound on the maximum. For the reverse let the actual rank be \(s>0\) and the floor \(\delta>0\). A real singular decomposition gives \(W(x,y)=u(x)\cdot v(y)\) almost everywhere in \(\mathbb R^s\). Both vectors are essentially bounded since nonzero singular functions are images of unit vectors under \(T\) or \(T^*\) divided by their singular values. The joint law of \((u,v)\) has compact support \(K\). On \(K^2\) the kernel \(c(z,z')=u_z\cdot v_{z'}\) satisfies the value and orientation inequalities everywhere. On \(K^k\) all tested cycle products vanish everywhere. These assertions follow by continuity and full support of the product laws, **including repeated points**. The repeated two-cycle gives \(c(z,z)=0\). Also \(u_z\cdot b\ge\delta\) for every \(z\in K\), where \(b=\int v\ne0\).

Take the largest \(t\ge1\) with \(tb\in\operatorname{conv}v(K)\). If this convex body has dimension \(s\), the point lies on a supporting face of dimension at most \(s-1\). Otherwise use its affine hull. Carathéodory's theorem in that subspace represents \(tb\) by at most \(s\) vectors \(v_{z_i}\) with positive weights \(p_i\). In the face case every term of a convex representation must lie on the supporting plane. The selected matrix has weighted scores \(u_{z_i}\cdot tb\ge t\delta\). Taking its binary support gives a \(q\)-free graph with at most \(s\) vertices and at least these scores.

For the separation, order the masses of an optimizing graph \(0<p_1\le\cdots\le p_m\), \(m\le r\). Set \(s_k=\sum_{i\le k}p_i\), \(s_0=0\), and \(\epsilon=\alpha_q-\beta_r\). Delete the first \(k-1\) vertices, normalize, and fill each remaining block with a maximizer of floor \(\alpha_q\). The resulting kernel has floor at least
\[
              \frac{\beta_r-s_{k-1}+\alpha_q p_k}{1-s_{k-1}} .
\]
It follows that \(\alpha_q s_k\le s_{k-1}+\epsilon\). Iterate to \(s_m=1\) to get (13). Finally a positive floor forces a cycle. At order at most \(q+1\) this must be a Hamilton cycle of length \(q+1\). Any extra arc creates a shorter cycle, so the optimal weights are uniform. \(\square\)

A binary kernel of finite rank is in fact step. In an \(s\)-dimensional row space there are at most \(2^s\) distinct binary rows modulo null sets. To see this, take any finite family of such rows, select a basis from it, and choose evaluation points giving an invertible evaluation matrix for that basis outside the finitely many exceptional null sets. The points exist since the evaluation vectors span essentially, by linear independence. The binary values at these points determine each row. The same argument applies to columns, and refining the two partitions gives a common step partition. The compression in Theorem 8 also works for fractional kernels, where finite rank need not imply step structure.

For arbitrary \(r\), proving \(\beta_r\le1/q\) simultaneously is exactly the whole problem by Theorem 3. In particular no fixed-rank kernel attains \(\alpha_q\), yet rank-unbounded step kernels approach it. This separates a rank restriction from a proof by merely taking finite-rank approximations.

### 5.3. Normality and a quantitative spectral criterion

**Theorem 9.** Suppose \(W\in\mathcal Q_q\), \(T\) is normal, and \(\rho=\|T\|>0\). Remove one Perron eigenvalue \(\rho\) from the eigenvalue list and let \(R\) be the supremum of the remaining moduli divided by \(\rho\), taking zero for an empty list. Then
\[
       \delta(W)\le\rho\le\frac{R^{q-2}}{1+R^{q-2}} .
                                                                    \tag{14}
\]
In particular \((q-1)R^{q-2}\le1\) suffices for CH, with zeroth powers interpreted as one. More generally if \(P(z)=\sum_{j=2}^q c_j z^j\) has \(\Re P(z)\ge-|z|^2\) on the remaining normalized eigenvalues and \(\Re P(1)\ge q-1\), then \(\delta(W)\le1/q\).

*Proof.* Positivity and compactness give a positive real eigenvalue at the nonzero radius by the compact positive operator theorem. Normality gives \(r(T)=\rho\). Now
\[
 \sum|\lambda|^2=\int W^2\le\int W=\langle1,T1\rangle\le\rho,\qquad
 \rho^q\le\sum_{\lambda\ {\rm remaining}}|\lambda|^q
       \le(R\rho)^{q-2}(\rho-\rho^2).
\]
The middle inequality uses \(t_q=0\). For the polynomial test sum over the normalized spectrum. The result is zero, so \(\Re P(1)\le(\rho-\rho^2)/\rho^2\). Both arguments work if \(\|T\|=r(T)\) alone, using Schur's inequality in place of equality. \(\square\)

Normality also implies \(\int W(x,y)^2\,d\mu(y)=\int W(y,x)^2\,d\mu(y)\) almost everywhere. Take traces of \(TT^*=T^*T\) localized by multiplication by an arbitrary indicator on both sides. For binary kernels this balances in- and outdegrees at each point. It does not force constant degrees across components. Arbitrary normality supplies neither the numerical hypothesis in (14) nor a transitive action. In fact the normal continuum problem contains the literal finite problem for **normal regular** adjacency matrices. Given such a graph, fill equal cells with \(W_q\). The constants on the cells carry \((A+aI)/n\), and cellwise mean-zero spaces carry \(T_{W_q}/n\) restricted to mean zero. This is an orthogonal normal splitting by double regularity of the circle. A finite equality violation would survive as a strict normal violation. See also the distinct commutant hypothesis in [Pillar 2, §2](../astra_datg2_nonnormal_operator_resolvent_lovasz_allq/report.md).

**Corollary 9.1 (regular extremizer).** At the regular choice \(U_0\), even without normality, \(r(T)=\alpha\) and (14) holds with \(\rho=\alpha\). If CH fails, a remaining eigenvalue has relative modulus \(R\) with \((q-1)R^{q-2}>1\). Any peripheral eigenvalue different from \(\alpha\) forces a measurable cyclic partition into \(h\) classes of masses at least \(\alpha\), with \(2\le h<q\). All arcs advance one class.

*Proof.* More generally a kernel of constant outdegree \(b>0\) has eigenvalue \(b\). Every eigenfunction for a nonzero eigenvalue is bounded since \(T\) maps \(L^2\) to \(L^\infty\), and \(\|T\|_{\infty\to\infty}=b\). Thus the radius is \(b\), and \(\sum|\lambda|^2\le\int W^2\le b\) gives (14) directly. This also gives a sufficient spectral test for any kernel of positive floor \(b\) by first multiplying its rows by \(b/d_W(x)\) and testing the resulting spectrum.

Now let \(P=T_{U_0}/\alpha\) and \(Pf=\omega f\) with \(|\omega|=1,\ \omega\ne1\). The compact positive operator theorem gives \(P^*p=p\) with \(p\ge0\) nonzero. The positive set of \(p\) is absorbing by this equation, so irreducibility gives \(p>0\) almost everywhere. Jensen gives \(P|f|^2\ge|f|^2\) and integration against \(p\) forces equality. Thus \(f(y)=\omega f(x)\) on almost every arc by zero conditional variance. For almost every \(x\), the fiber at \(\omega f(x)\) has mass at least \(\alpha\). There are only finitely many such fibers, hence the law of \(f\) has finite support. Multiplication by \(\omega\) permutes this support, and every orbit is absorbing. There is just one orbit, necessarily nonzero, of length \(h\) with \(h\alpha\le1\). Since \(\alpha\ge1/q\), equality \(h=q\) would require complete joins to the next equal class, contradicting \(t_q=0\). \(\square\)

### 5.4. A symmetric gap criterion

Let \(S=W+W^\top\) and \(G=J-S\). Merely being symmetric is automatic for \(G\). The useful condition is positivity on contrasts.

**Theorem 10.** If \(\langle h,Gh\rangle\ge0\) for every real mean-zero \(h\in L^2\), then every \(W\in\mathcal Q_q\) with this property satisfies \(\delta(W)\le1/q\).

*Proof.* Let \(u,v,w\) be the indicators of the dyadic cells containing \(x,y,z\) at a common mesh, each divided by its cell measure. Write \(S_{uv}=\langle u,Sv\rangle\). Cauchy–Schwarz for \(-S\) on contrasts gives
\[
 |S_{uw}-S_{vw}-S_{uv}+S_{vv}|^2\le4S_{uv}S_{wv},
 \qquad S_{uu}+S_{vv}\le2S_{uv}.
\]
Use nonnegativity of all entries and dyadic differentiation on the three distinct pairs. If \(S(x,y)=0\), then \(S_{vv}\to0\), whence \(S(x,z)=S(y,z)\) for almost every such triple. Thus any finite independent sample of the **support** almost surely has nonadjacency as an equivalence relation, after including equality. It is a complete multipartite tournament and is \(q\)-free.

Here is the finite girth argument. In a sink strongly connected component \(H\) there are no outgoing losses to other components. A singleton gives floor zero. If \(H\) contains a directed triangle, averaging all its arcs gives a floor strictly below \(|H|/(g(H)-1)\). Otherwise every directed cycle in \(H\) uses only two parts. Indeed, take a shortest one using at least three. Some three consecutive vertices are in distinct parts, or the parts alternate. The chord must go forward since a triangle is excluded. Skipping the middle vertex gives a shorter cycle, hence one using just two parts. The skipped vertex is outside both. It must see that cycle uniformly, since a change of direction around it would give a triangle. This contradicts the skipped two-edge path.

Two cycles through a common vertex in part \(A\) cannot use different pairs \(A,B\) and \(A,C\). Every \(C\)-vertex on the second sees the first uniformly. Replacing the common vertex on the second by a \(B\)-vertex of the first would therefore give a cycle using all three parts, since the second has another \(A\)-vertex. Every arc in a nontrivial strong component lies on a cycle, so the pair of parts is constant throughout \(H\). A shortest directed cycle is chordless, hence has length four in this bipartite tournament. For part sizes \(b,c\), the floor is at most \(bc/(b+c)\le |H|/4\). In all cases with a cycle the floor is at most \(|H|/(g(H)-1)\le n/q\). Apply the sampling bound of §2 to the support, then Lemma 1. \(\square\)

## 6. Haar convolution and the compact Abelian theorem

**Theorem 11.** Let \(K\) be a compact Abelian group with Haar probability \(m\), and \(W(x,y)=f(y-x)\) with \(0\le f\le1\) Haar measurable. If \(t_k(W)=0\) for \(2\le k\le q\), then
\[
                \delta(W)=\int f\,dm\le m\{f>0\}\le 1/q.          \tag{15}
\]
Here the same product integrals apply on groups with atoms. A finite Haar group can equivalently be blown up into equal atomless cells. On compact metrizable groups the atomless models fit directly into §1.

*Proof.* Characters diagonalize \(T\), with eigenvalues \(\int f(t)\chi(t)\,dm(t)\). Changing variables to the first \(k-1\) increments gives \(t_k=f^{*k}(0)\), using the continuous convolution representative for \(k\ge2\). Thus for \(A=\{f>0\}\), a Haar tuple of \(k-1\) increments completed by their negative sum has probability zero of lying entirely in \(A\). All products here use Haar probability on the product group. One may take Baire representatives throughout by approximating in \(L^1\) by continuous functions and taking almost everywhere convergent subsequences. Changes on null sets have no effect since each increment is marginally Haar. The following proof of the measure bound includes disconnected groups.

**Finite sumsets.** In a finite Abelian group suppose \(0\in X,Y\) and \(X\cap(-Y)=\{0\}\). Then \(|X+Y|\ge|X|+|Y|-1\). Induct on \(|Y|\), the singleton case being immediate. Choose \(e\in X\) with \(e+Y\not\subseteq X\). Otherwise \(X\) is invariant under each translation by \(y\in Y\) and contains \(-y\). Put \(X'=X\cup(e+Y)\), \(Y'=Y\cap(X-e)\). Their sizes sum to the original total, \(0\in Y'\), \(|Y'|<|Y|\), and \(X'+Y'\subseteq X+Y\). A new zero representation \(e+y+y'=0\) with \(y\in Y,\ y'\in Y'\) forces \(y=0\) since \(e+y'\in X\), so the representation was old. This proves the induction. If \(D\) has no zero sum of lengths \(2,\ldots,q\) with repetitions allowed, \(0\notin D\) by doubling. Iterate with \(Y=\{0\}\cup D\), \(X=(j-1)Y\) for \(1\le j\le q\), starting at \(\{0\}\). Uniqueness of the zero representation follows by discarding zero terms. Hence \(1+q|D|\le|K|\) in the finite setting. This is the finite Cayley argument associated with [Hamidoune's growth theorem](https://arxiv.org/abs/math/0603504), also described by [Nathanson](https://arxiv.org/abs/math/0603469).

**Finite character quotients.** Choose an increasing sequence of finitely generated subgroups of the character group whose characters approximate \(1_A\) in \(L^1\) by finite linear combinations. Such a sequence exists by Fourier density, also if the full dual is uncountable. By Pontryagin duality the corresponding quotient maps have targets \(L=\mathbb T^b\times F\) for finite Abelian \(F\). Let \(g\) be the conditional mean of \(1_A\) over the fibers, with normalized kernel-subgroup Haar measure. The pullbacks of these means converge in \(L^1\) to \(1_A\), by contraction and the approximants.

For each quotient set \(B=\{g>1-1/(2q)\}\). It still has zero completed-tuple probabilities. Indeed, over the first \(k-1\) independent Haar quotient increments take independent Haar lifts in their fibers. The negative sum is uniform in the last fiber by translation invariance. When every projected increment belongs to \(B\), a union bound gives conditional probability at least \(1-k/(2q)>0\) that all lifts belong to \(A\). Formally this follows by integrating over the first \(k-1\) coordinates with the Haar quotient formula, since the last marginal is also Haar. This step avoids any dimension-dependent rate of convergence of the character approximations.

**Grid descent in fixed dimension.** Partition \(L\) into centered half-open boxes at the finite subgroup \((\frac1N\mathbb Z/\mathbb Z)^b\times F\), of side \(1/N\) in each continuous coordinate. Mark centers whose boxes have relative \(B\)-measure greater than \(1-\epsilon\), with \(0<\epsilon<1/(q\,q^b)\). If \(k\) marked centers sum to zero, take independent uniform increments in boxes concentric with the first \(k-1\) and shrunk by \(1/q\) in each continuous dimension. The completing increment lies in the last full box. Each marginal has density at most \(q^b\) relative to uniform measure on its full box, the last by the \(L^\infty\) contraction of convolution with probabilities. With probability at least \(1-kq^b\epsilon>0\) all increments lie in \(B\). The first \(k-1\) are absolutely continuous with respect to product Haar, a contradiction.

The finite sumset inequality now bounds the marked proportion by \(1/q\). Box averages of \(1_B\) converge in \(L^1\) to \(1_B\) by continuous approximation, so the marked proportion tends to \(m_L(B)\). Finally the high-mean sets pulled back from successively finer quotients converge in measure to \(A\), proving (15). \(\square\)

Thus at equality \(f\) must be binary almost everywhere. The infinite examples below attain the bound **within this class**. Their global extremality is equivalent to CH. No classification of all equality cases is needed.

## 7. Products, substitutions and the circle

For the actual tensor kernel \(U\otimes V\) on a product probability space the operator is the Hilbert tensor product, and
\[
  t_k(U\otimes V)=t_k(U)t_k(V),\qquad
  \delta(U\otimes V)=\delta(U)\delta(V),\qquad
  v_q(U\otimes V)=v_q(U)v_q(V)/q.                                 \tag{16}
\]
The first two claims are Fubini and independence. For the game, product densities give the lower bound. For any joint input density with marginal \(p\) in the first space, fix an output \(x\). The remaining input measure in the second coordinate has total mass \(T_Up(x)\). Its floor after \(V\) is at most this mass times \(v_q(V)/q\), also for zero mass. Take the essential infimum over \(x\). The section formula for the essential infimum follows by Fubini on rational sublevels. Either \(q\)-free factor suffices for freeness, and either oriented factor suffices for orientation. In particular \(W_q^{\otimes L}\) tends to zero in cut norm, exactly \(a^L\).

For a finite \(q\)-free base \(A\), block masses \(p_i>0\), and children \(V_i\in\mathcal Q_q\), substitution \(A[V_i]\) instead satisfies
\[
 \begin{aligned}
 \delta(A[V_i])&=\min_i\big((Ap)_i+p_i\delta(V_i)\big),\\
 v_q(A[V_i])&=v\big(qA+\operatorname{diag}(v_q(V_i))\big).
 \end{aligned}                                                    \tag{17}
\]
The game uses arbitrary allocated masses, independently optimizing the conditional densities to within any tolerance. This proves the formula even without attainment by the children. Freeness follows as in (4). If each child has equal constant in- and outdegree \(a_i\), the operator splits orthogonally. On normalized cell indicators its matrix is \(D_p^{1/2}A D_p^{1/2}+\operatorname{diag}(p_i a_i)\). On each internal mean-zero space it is \(p_i T_{V_i}\) restricted there.

For an **atomless** outer label the probability of two equal outer labels is zero. The first-difference lexicographic power of \(W_q\) over independent continuous coordinates is therefore just a pullback of \(W_q\), even at infinite depth. Its nonzero spectrum is unchanged. The extra-coordinate mean-zero complement lies in the kernel. A genuine fractal requires ties of positive probability, supplied by finite digits in §8.

### 7.1. Exact convergence of tight circulants

Let \(m=qd+1\), \(d\ge1\), and \(A_{ij}=[(j-i)\bmod m\in\{1,\ldots,d\}]\). Write \(C_{m,d}\) for its equal-interval step kernel. A short return would have positive step sum at most \(qd=m-1\) divisible by \(m\). Its degree is \(d/m=a(1-1/m)\). In the natural alignment,
\[
 \|C_{m,d}-W_q\|_1=\frac{1-a+a^2}{m},\qquad
 \frac{a}{m}\le\delta_\square(C_{m,d},W_q)
          \le\|C_{m,d}-W_q\|_\square\le\frac{1+a^2}{2m}.           \tag{18}
\]
Indeed for \(x=(i+u)/m,\ y=(j+v)/m\), the upper arc endpoint in cell units is \(d+a\). Only offsets \(0,d,d+1\) contribute. Their disagreement areas in local unit squares are \(1/2,(1-a)^2/2,a^2/2\), respectively. The first and last favor \(W_q\), giving the larger total one-sided discrepancy and the upper cut bound. The integral difference gives the lower bound for every alignment.

The circle operator has Fourier eigenvalues
\[
       \lambda_0=a,\qquad
       \lambda_j=e^{\pi i j a}\frac{\sin(\pi j a)}{\pi j}
                  \quad(j\in\mathbb Z\setminus\{0\}).             \tag{19}
\]
In particular the nonzero multiples of \(q\) give null modes. The operator is normal, belongs to Schatten \(S_p\) exactly for \(p>1\) among finite positive exponents, and has a strict gap below its constant eigenvalue by the strict triangle inequality on each nonconstant mode and decay at infinity.

**Proposition 12 (circle discrepancy).**
\[
                \delta_\square(W_q,aJ)=\|W_q-aJ\|_\square
                           =a(1-a)/4.                              \tag{20}
\]
*Proof.* For a source set \(S\) put \(f(y)=\int_{y-a}^y1_S(x)\,dx\). Its derivative lies in \([-1,1]\) almost everywhere and it is absolutely continuous. Its range length \(r\le a\). For \(r>0\) set \(h=(f-\min f)/r,\ p=\int h\). The law of \(h\) dominates \(2r\) times Lebesgue measure on \([0,1]\). Each of the two arcs from a minimum to a maximum maps onto the interval with Lipschitz constant \(1/r\), so each preimage has at least \(r\) times the target measure. Since \((1-p)t-(t-p)_+\ge0\) on \([0,1]\),
\[
   \int(h-p)_+\le p(1-p)-2r\int_0^1((1-p)t-(t-p)_+)\,dt
                 =(1-r)p(1-p).
\]
Optimizing the target set gives discrepancy at most \(r(1-r)/4\le a(1-a)/4\). Constant \(f\) gives zero. A semicircle \(S\) has \(r=a,\ p=1/2\), two linear ramps and endpoint plateaus. Taking the target where \(h>1/2\) gives equality. \(\square\)

## 8. The first-difference limit

Fix \(m=qd+1,\ d\ge1\). Give \(K=(\mathbb Z_m)^{\mathbb N}\) product Haar probability. For distinct \(x,y\) let \(r\) be their first different digit. Define
\[
       F(x,y)=A_{x_r y_r},\qquad
       F_L(x,y)=F(x,y)[r\le L],
\]
setting both kernels zero on the diagonal. This is an infinite substitution of the **finite** tight circulant. Write \(F_0=0\). At the first nonconstant digit of a proposed cycle, compressing equal runs yields a forbidden closed walk. Equivalently apply finite substitution and monotone convergence. Each row and column has mass \(\sum_{r\ge1}d m^{-r}=a\). In particular \(F\) is a Haar convolution equality example by Theorem 11. Its depth-\(L\) graph has \(m^L\) vertices and outdegree \((m^L-1)/q\).

**Theorem 13 (exact spectrum and tail).** The constant eigenvalue is \(a\). For \(r\ge1\) and \(1\le j<m\) the eigenvalues contributed by last nonzero character digit \(r\) of frequency \(j\) are
\[
       \lambda_{r,j}=m^{-r}\left(a+\sum_{s=1}^d\zeta^{js}\right),
       \qquad \zeta=e^{2\pi i/m},\qquad
       \text{multiplicity }m^{r-1}.                               \tag{21}
\]
Coincident contributions add. Zero is in the spectrum and is not an eigenvalue. There is a strict gap on the orthogonal complement of the constants. Furthermore,
\[
\begin{aligned}
 \delta_\square(F,F_L)=\|F-F_L\|_\square
 &=\|F-F_L\|_1=\|T_F-T_{F_L}\|_{\rm HS}^2
   =\|T_F-T_{F_L}\|_{\rm op}=a m^{-L},\\
 \|F-\mathbb E[F\mid x_{\le L},y_{\le L}]\|_\square
 &=m^{-L}\|F-aJ\|_\square .
\end{aligned}                                                     \tag{22}
\]

*Proof.* The complete orthonormal character basis uses finitely many digits per character. An earlier first difference leaves the last nonconstant character coordinate free, giving zero. A difference at \(r\) gives the sum in (21), and agreement through \(r\) gives the tail \(a m^{-r}\). Earlier frequencies are arbitrary. An integral sum of roots of unity cannot be the nonintegral rational \(-a\), by algebraic integrality. The triangle inequality is strict for \(j\ne0\) because of the positive constant and the term \(\zeta^j\). Thus the largest nonconstant modulus is \(m^{-1}\max_{j\ne0}|a+\sum_s\zeta^{js}|<a\). The spectrum is the closure of the displayed list. Its \(p\)-power modulus sum is finite precisely for \(p>1\).

The omitted tail is binary, nonnegative and doubly regular of degree \(a m^{-L}\), giving the norm identities by the whole-square test, invariance of the integral, and the row and column Schur bound. The conditional mean instead fills each depth-\(L\) diagonal block by \(a\). The signed error consists of \(m^L\) independent copies of \(F-aJ\) on squares of side \(m^{-L}\), and the cut sets can be chosen independently with the same sign in every block. \(\square\)

The two limits are distinct even in cut distance. We establish this using a single centered cut invariant.

### 8.1. Exact centered cut of the fractal

**Theorem 14.** Set \(k=\lfloor m/2\rfloor\). For \(0\le j\le k\), let \(b=j\bmod q\) and define
\[
 g(j)=\frac{(q-1)j(m-j)}{q}+e_b,\qquad
 e_0=0,\qquad e_b=\frac{(b-1)(q-b)}q\quad(1\le b<q).
\]
Then
\[
                  \|F-aJ\|_\square=\frac{g(k)}{qm^2}.             \tag{23}
\]
The maximizing sets can be taken to depend on the first digit alone. Formula (23) is also the centered norm of the conditional mean on **any** positive number of digits. It differs from (20). For odd \(m\), equality would require the integer \(4q e_b\) to equal \(q-1\), whereas \(b=0\) for even \(d\) and \(b=q/2\) otherwise, giving either zero or \(q(q-2)\). For even \(m\) both \(q,d\) are odd and \(b=(q+1)/2\) gives \(e_b>0\).

*Proof.* We give details because the test sets are allowed to enter every level of the substitution. Put \(B=qA+I-J\) on the \(m\) digits. Both row and column sums are zero and \(B_{ii}=0\). The conditional first-digit average minus \(aJ\) is \(aB\).

**Boolean optimization.** For a target set of size \(j\le k\), the greatest possible value of \(s^\top Bt\) over Boolean \(s,t\) of that target size is \(g(j)\). Here is a rearrangement argument. At prescribed sizes of the two sets the interval counts for
\[
                 qA+I=(q-1)1_{[1,d]}+1_{[0,d]}
\]
are simultaneously maximized by two consecutive sets, with their centers appropriately displaced. To verify the interval assertion for one interval, translate the source grid by its midpoint so the test becomes a nonincreasing function of circular distance on two grids, each integral or half-integral. Reflect both grids by \(x\mapsto c-x\) with integral \(c\) modulo \(m\). For each reflected pair put the larger indicator on the semicircle containing a fixed generic pole. This cannot decrease the count. For points in the same semicircle the distance to one another is at most the distance to the reflection of the other, so the two-by-two contribution is maximized by sorting in the same direction. Fixed points cause no change. Whenever a swap occurs the sum of distances of selected points to the pole strictly decreases. Finitely many configurations imply termination, and any two points of a given grid are exchangeable by such a reflection. Thus each set consists of the closest points of its grid to the pole. Their centers are nearest admissible centers to that pole, with minimum possible mutual distance. In the original grids the two desired displacements \(d/2,(d+1)/2\) differ by half a unit. The admissible displacements for the prescribed sizes form an integer lattice or its half-translate, so one displacement is nearest to both. This proves simultaneous attainment.

Consequently take the target \(\{1,\ldots,j\}\) and sum the positive row scores. The rows entering the interval from the left and the rows in it give respectively
\[
 \sum_{\ell=1}^d(q\min(j,\ell)-j)_+
 +\sum_{\ell=0}^{j-1}(q\min(d,\ell)+1-j)_+=g(j).
\]
For the identity, put \(h=\lfloor j/q\rfloor\). In the first sum retain \(\ell>h\), in the second retain \(\ell\ge\lceil j/q\rceil\) (a zero term may be included at a boundary). Summing the arithmetic progressions up to the two caps gives the displayed expression for \(g\). Complementing both sets handles \(j>k\), and reversing the digit order transposes \(B\). The function \(g\) increases strictly through \(k\), since the gain in the quadratic term is at least \((q-1)/q\) and the possible decrease of \(e_b\) is at most \((q-2)/q\). Thus Boolean optima have both sizes in \(\{k,m-k\}\). Write \(M=g(k)\).

**Excluding adjacent optima.** Two Boolean optima cannot differ only by changing a common zero to a common one at a single index \(i\). Indeed \(B_{ii}=0\) forces both individual changes also to be optimal. The sizes before changing must both be \(k\) with \(m=2k+1\). The zero forward and backward scores at the outside index imply \(q\mid k\), so \(d=2h,\ k=qh\) for an integer \(h\ge1\). By simultaneous attainment each interval count separately has to be maximal. In particular
\[
       P=\sum_{i\in S} f_i=kd-h^2,\qquad
       f_i=|[i+1,i+d]\cap T|,
\]
as seen by taking \(S\) consecutive and \(T=S+h\), summing the losses \(|j-h|\) for \(1\le j\le 2h\).

We justify the needed rigidity of this last equality. The cyclic integer sequence \(f\) has steps at most one in modulus. Put \(L=\min f,\ H=\max f,\ r=H-L\). We have \(\sum_{i\in S}(d-f_i)=\sum_{i\notin S}f_i=h^2\). Subtract the baseline \(d-H\) on \(S\) and \(L\) outside it. Each intermediate level \(L+j\) occurs at least twice and costs at least \(\min(j,r-j)\) above baseline, so
\[
             2h^2\ge k(d-r)+L+2\lfloor r^2/4\rfloor .
\]
Since \(k\ge d\) and the successive increments of \(2\lfloor r^2/4\rfloor\) up to the even endpoint \(d\) are at most \(d\), with only the last equal to \(d\), this forces \(r=d\) except possibly \(k=d,\ r=d-1,\ L=0\). In the exception equality requires every level \(j\ge h\) to be in \(S\). Its deficit is then at least \(2h+2\sum_{j=1}^{h-1}j>h^2\), a contradiction. With \(r=d\) all intermediate levels occur exactly twice, on two monotone ramps. The set \(S\) contains all \(f_i>h\), excludes all \(f_i<h\), and takes exactly one of the two ties by its deficit \(h^2\). Hence \(S\) is consecutive. Reversing and transposing gives the same for \(T\).

Move the proposed outside index to zero. The forward and backward ties now force \(T=[h+1,k+h]\) and \(S=[k+1-h,2k-h]\), since both intervals avoid zero. They give \(P=d(d-1)/2<kd-h^2\), the required contradiction.

**Allowing arbitrary measurable cuts.** Let \(s_i,t_i\) denote the conditional source and target fractions in each first digit. Since \(F\) has both degrees \(a\), the internal discrepancy in digit \(i\) is bounded above by \(a(\min(s_i,t_i)-s_it_i)\). Thus the signed discrepancy times \(m^2/a\) is bounded above by
\[
       H(s,t)=s^\top Bt+\sum_i(\min(s_i,t_i)-s_it_i).             \tag{24}
\]
One sign suffices by complementing the source. Choose a maximizer of (24) with the fewest fractional entries. Piecewise linearity in each coordinate implies that every fractional coordinate occurs as a common pair \(s_i=t_i=u_i\in(0,1)\). Let \(K\) denote these indices. Two indices of \(K\) cannot be nonadjacent in the base. Their two diagonal quadratic terms and cross coefficient \(-2\) make the variation \((u_i+t,u_j-t)\) affine, permitting a move to the boundary. Thus each pair has cross coefficient \(q-2\). Varying all \(u_i\) together gives \((q-2)(|K|-1)<2\) when \(K\ne\varnothing\), since nonnegative curvature again permits a boundary maximum.

When \(|K|\le2\), round each common pair together to an independent Bernoulli variable of mean \(u_i\). The expected Boolean value is \(s^\top Bt\). For one variable at least one corner is suboptimal and the expected integer loss is at least \(\min(u_i,1-u_i)\ge u_i(1-u_i)\). For two variables the optimal corners cannot be adjacent by the preceding argument, so the loss is at least the lesser parity probability
\[
 \frac{1-|(1-2u_1)(1-2u_2)|}{2}
       \ \ge\ u_1(1-u_1)+u_2(1-u_2).
\]
Hence \(H\le M\), also immediate with no fractions. If \(|K|=l\ge3\), the curvature bound forces \(q=2\), when \(B\) is skew. The variable part is a sum of \(c_i u_i+u_i(1-u_i)\) with integral \(c_i\). Interior optimality forces all \(c_i=0,\ u_i=1/2\). Every common rounding has the same Boolean value. The all-zero and all-one roundings have source sizes differing by \(l\), so one size differs from \(m/2\) by at least \(l/2\). The formula \(g(j)=j(m-j)/2\) gives loss at least \((l^2-1)/8\ge l/4\), paying the entire fractional gain. This proves the upper bound in (23). Boolean first-digit optima give equality, also for any deeper conditional mean by averaging the cut indicators within its cells. \(\square\)

### 8.2. What finite rank costs in cut distance

**Theorem 15.** For either \(U=W_q\) or \(U=F\), with its parameters fixed, the best error at rank at most \(R\) has orders
\[
 \inf_V\delta_\square(U,V)\asymp R^{-1},\qquad
 \inf_V\|T_U-T_V\|_{\rm op}\asymp R^{-1},\qquad
 \inf_V\|T_U-T_V\|_{\rm HS}\asymp R^{-1/2}.                       \tag{25}
\]
The lower bounds allow arbitrary real square-integrable kernels of that rank. The upper bounds use binary \(q\)-free step kernels.

*Proof.* For the upper bounds choose the largest admissible \(m\le R\) in (18), or the largest \(m^L\le R\) in (22). For the circle the absolute discrepancy in each row and column has integral \(O(1/m)\), since only three offsets can err. Apply the Schur bound and use binarity for the Hilbert–Schmidt estimate.

For the lower bounds choose \(N=2R\) orthonormal character modes \(e_j\) of modulus one with \(|\lambda_j|\ge c/R\), for a fixed \(c>0\). For the circle use positive frequencies through \(4R\) excluding multiples of \(q\). For the fractal take the first depth with \(m^L-1\ge2R\) and use the positive minimum of the finitely many moduli of the parentheses in (21). Compress \(T_V\) to these modes with matrix \(D\). If \(P\) projects onto \(\ker D\), then \(\operatorname{rank}P\ge R\) and \((\Lambda-D)P=\Lambda P\), where \(\Lambda=\operatorname{diag}\lambda_j\). This proves the operator and Hilbert–Schmidt lower bounds. With \(H\) the diagonal matrix of inverse phases,
\[
       \operatorname{tr}\big(H(\Lambda-D)P\big)
              =\sum_j|\lambda_j|P_{jj}\ge c .
\]
By cycling the trace, its real part is an integral of \(U-V\) against the real part of an inner product of two character vectors with a contraction \(PH\) applied on one side. Each vector has norm at most \(\sqrt N\). Realification and the next estimate bound the integral by \(CN\|U-V\|_\square\), uniformly under all relabelings.

For completeness let \(M(Z)\) be the supremum of the absolute integral against inner products of real finite-dimensional vector fields of norm at most one. Pad the two fields in separate orthogonal coordinates to unit length. For a common standard Gaussian vector the expected product of the two projection signs is \(2\arcsin(t)/\pi\) at inner product \(t\), by uniform planar angle. A product of scalar signs tests at most \(4\|Z\|_\square\). The series of \(\arcsin t-t\) has nonnegative coefficients of sum \(\pi/2-1\), and powers of inner products are tensor inner products. Consequently
\[
           M(Z)\le2\pi\|Z\|_\square+(\pi/2-1)M(Z).
\]
This gives the claimed absolute constant and proves (25). \(\square\)

Thus the strict spectral gap of the fractal coexists with nonzero structure at every depth. The finite approximants already obey the conjectured floor, with a deficit tending to zero. Neither a positive gap of unspecified size nor a strict inequality at every finite rank rules out these equality limits. The obstruction is compatible with the earlier finite tower calculations in [Pillar 15](../astra_datg15_operadic_substitution_and_grand_allq_unification/report.md).

## 9. What remains

The unresolved scalar assertion is \(\alpha_q\le1/q\). A proof may start with the regular binary \(U_0\) of Theorem 6, impose the exact profile multiplier (9), and use the support restrictions (2). Alternatively it may use the saturated \(B\) and the full mixed-word condition (12). Combining the two choices would require another argument. There is no deduction here that an extremal kernel is normal, convolutional, or of conditionally positive gap. A solution for arbitrary normal kernels would extend Theorem 9, while a solution for all finite ranks would already settle unrestricted CH. These distinctions persist at each cutoff individually.

The operator calculations use standard Hilbert-space spectral, trace and compact positive operator theorems. The scalar directed compactification, lift, finite transfer, variation formulas, compression, group argument, and the explicit model calculations have been given with proofs to specify precisely how those tools enter. For the broader compact decorated limit framework see [Lovász and Szegedy](https://arxiv.org/abs/1010.5155).

## Appendix. Reproducing the finite checks

Run from the repository root.

```bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg11_directed_flag_algebras_limits_and_digraphons_allq/verify_astra_datg11.py
```

The recorded run passed **8,019 checks in 37 families** with exit status 0 and no warnings. A separate GNU time measurement of the same command gave peak resident memory **13,904 KiB**. The verifier uses only Python integers and `fractions.Fraction` for its mathematical calculations. It writes no files.

| Object | Exact finite test |
|---|---|
| Weighted cycles | Compare powers of \(CD_p\) with direct tuple sums on small instances, check support and the first nonzero return, and verify nonuniform primal and dual certificates, signed variations and mixed cycle coefficients. |
| Cut topology | Exhaust source subsets in Gray order and optimize the target by column signs. Re-evaluate witnesses and compare with double enumeration on small weighted instances. Test two-block Hadamard orientations and finite phase lifts. |
| Circle | Integrate the triangular law of a difference of two unit uniforms over each offset. Check 84 area formulas, projected cut bounds, and seven aligned grids attaining (20). |
| Fractal | Check 31 exhaustive Boolean digit optima through order 17, 14 half-grid source optimizations with exact target responses, and 21 conditional tower cuts. Compare matrix moments in 80 cases against sums from the cyclic group ring, including both empty and averaged final cells. |
| Other operator tests | Check tensor traces and saddle strategies, triangular substitutions, symmetric gap Gram factorizations, the suffix mass inequality on explicit towers of blocks, and finite sumset growth on all nonempty nonzero step sets of cyclic groups of orders 2 through 12. |

For the Hadamard test the cross blocks of the signed error are \(H/2,-H^\top/2\) on two equal parts. For \(HH^\top=nI\), each unnormalized rectangle sum of \(H\) has modulus at most \(n^{3/2}\) by Cauchy–Schwarz. Thus the normalized error is at most \(1/(4\sqrt n)\), while \(t_2\) jumps from zero to \(1/8\). For the spectral test the depth-\(L\) character formula replaces \(a\) in the parentheses of (21) by the remaining conditional degree \(a+(c-a)m^{-(L-r)}\), where the last diagonal value is \(c\). In \(\mathbb Q[z]/(z^m-1)\) the sum over all \(m\)-th roots is \(m\) times the constant coefficient. Removing the value at one gives exactly the nontrivial character sum. No numerical eigenvalue comparison enters the checks.

The cut algorithm computes a labeled step cut norm. The optimized cut distance between arbitrary step kernels would also require optimizing over couplings. Equalities for distances in (20) and (22) follow from invariance and matching lower bounds in the proofs. The finite runs do not establish compactness, the infinite-dimensional variations, the all-parameter formulas, or CH.
