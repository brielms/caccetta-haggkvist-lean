# Directed zeta functions, voltage covers and the entropy of short returns

**DATG · Pillar 8**  
*The Caccetta–Häggkvist problem at arbitrary cutoff*

## Abstract

There are two different ways a directed walk can return too early. In a cover it can close downstairs with trivial monodromy. In a vertex shift it can visit the same neighborhood several times before an individual vertex is allowed to recur. The first event is counted by a character sum. The second controls the loss in a pressure bound for directed girth.

We compute the zeta functions of interval circulants and cycle substitutions, give a polynomial substitution law for unequal, irregular cells, and relate the Artin factors of a voltage lift to its first-return functions. We prove **weighted Caccetta–Häggkvist for every \(q\)-free regular voltage cover of a simple base with noncyclic deck group**. More generally one can combine bounds from different subgroups. Parallel base arcs change the problem. With unrestricted multiplicities, even excluding twins on tight covers with a prescribed group of order coprime to \(q\) is equivalent to the full order conjecture at that cutoff.

For vertex shifts we prove an entropy characterization of weighted CH and a stronger pressure inequality under a short-path hypothesis. The pressure proof keeps the exact losses from neighborhood returns. It gives both weighted CH and \(n\ge1+q\rho(A)\) when no arc has an alternative walk of length \(2,\ldots,\lceil q/2\rceil\). For \(q>2\) the spectral assertion fails in general, even on primitive binary shifts with uniform Parry measure on vertices and identical first-return laws at all vertices. We also construct a binary matrix and a genuinely fractional one with different supports and **identical powers from time two onward**. A derivative of pressure detects the difference.

**Status.** These are paper proofs and exact counterexamples. The [standalone verifier](verify_astra_datg8.py) checks finite instances. Neither unrestricted CH nor unrestricted weighted CH is resolved here. There is no Lean certification or claim of literature-wide priority.

## 1. Which closed walks are counted?

Use a finite nonempty vertex set, tail rows \(A_{ij}=1_{i\to j}\), open successor and predecessor sets \(O(i),I(i)\), and \(d=\delta^+\). In CH statements the graph is simple. In a base multigraph we count arcs with multiplicity and may allow loops. For \(q\ge2\), `QFree(q)` means no positive closed walk of length at most \(q\), equivalently directed girth greater than \(q\), since a shortest positive closed subwalk is a cycle. Set
\[
 W=\sum_i w_i,\qquad t_q(A,w)=\min_i\{w_i+q(Aw)_i\},\qquad
 v_q(A)=\max_{w\ge0,\ W=1}t_q(A,w).
\]
Weighted CH is \(v_q(A)\le1\). Unit weights give \(n\ge1+qd\), the graph assertion in [Core.lean](../../../LeanCH/DATG/Core.lean#L313). Finite minimax identifies \(v_q\) with \(\min_{p\in\Delta}\max_j((I+qA)^Tp)_j\). In particular a probability \(p\) with \(p_j+q p(I(j))\le1\) proves the inequality simultaneously for every \(w\).

Give each arc \(e\) a scalar weight \(b_e\), sum parallel weights into \(B\), and multiply weights along walks. Put \(D_B(u)=\det(I-uB)\). We use the **all-walk** zeta of [Bowen and Lanford](https://people.math.harvard.edu/~knill/history/lanford/papers/BowenLanford.pdf), with the finite transfer-operator interpretation of [Ruelle](https://www.ihes.fr/~ruelle/PUBLICATIONS/137zeta.pdf). The familiar nonbacktracking Ihara convention needs an edge transition operator if reversals are to be excluded. There are no immediate reversals in a \(q\)-free graph, but this distinction matters on a bouquet.

**Proposition 1 (prime orbits and the initial coefficients).** A prime is a positive closed arc word modulo cyclic rotation which is not a proper power. It can revisit vertices. Over characteristic zero,
\[
 \zeta_B(u)=D_B(u)^{-1}
 =\prod_{[C]}(1-b(C)u^{|C|})^{-1},\qquad
 \log\zeta_B(u)=\sum_{m\ge1}\frac{u^m}{m}\operatorname{tr}B^m.       \tag{1}
\]
For nonnegative weights, the following are equivalent on the positive support.
\[
 \mathrm{QFree}(q)
 \iff D_B\equiv1\bmod u^{q+1}
 \iff \log\zeta_B\in u^{q+1}\mathbb R[[u]] .
\]
In fact the order of the logarithm is the girth, including infinity for an acyclic support.

*Proof.* Factor the determinant over the eigenvalues with algebraic multiplicity and take formal logarithms. The \(r\)-fold traversal of a prime of length \(l\) contributes \(l\) rooted arc words with weight \(b(C)^r\) to the trace at \(rl\). Dividing by \(rl\) gives its Euler factor. Positivity detects each allowed return, and formal log and exp preserve the first nonconstant degree. For \(b_e=e^{\beta\phi_e}\) every allowed edge stays positive. For complex weights put \(B^{\rm abs}_{ij}=\sum_{e:i\to j}|b_e|\). Absolute convergence holds when \(|u|\rho(B^{\rm abs})<1\), by applying the trace expansion to \(B^{\rm abs}\). \(\square\)

For an unweighted graph write \(N_l\) for the number of primes of length exactly \(l\). Möbius inversion gives
\[
 N_l=\frac1l\sum_{r\mid l}\mu(r)\operatorname{tr} A^{l/r}.        \tag{2}
\]
For irreducible \(A\) with period \(p\) and \(\rho>1\), let \(\theta\) be the largest modulus strictly below \(\rho\), or zero. There are no primes off \(p\mathbb N\), and along \(p\mid l\),
\[
 N_l=\frac{p\rho^l}{l}
       +O_A\!\left(\frac{\theta^l+\rho^{l/2}}{l}\right),\quad
 \sum_{j\le L}N_j\sim \frac{p\rho^{L_*}}{L_*(1-\rho^{-p})},
 \quad L_*=p\lfloor L/p\rfloor.                                 \tag{3}
\]
Indeed the peripheral eigenvalues are the \(p\) equally spaced simple Perron roots. In (2) all proper divisors are bounded using \(\sum_{j\le l/2} n\rho^j\). The cumulative estimate follows by summing backward in steps of \(p\), splitting at \(L_*/2\) and using geometric domination on the upper half. An irreducible integral graph of radius one is a cycle. Two choices at one vertex would give two different first-return words and, by repetition to a common length, exponential growth. A cycle has just one prime. A singleton without a loop has zeta one and no bi-infinite shift. For reducible graphs add the prime counts of the strongly connected components. These conventions cover the exceptional cases in all formulas below.

## 2. Voltage and the Artin factors

Let \(\Gamma\) be a finite group of order \(k\). For a voltage assignment \(\alpha_e\in\Gamma\), lift \(e:i\to j\) to \((i,g)\to(j,g\alpha_e)\). Left translations act on the sheets. An ordinary finite cover is locally bijective on both incoming and outgoing arcs. Choosing sheet coordinates produces permutations, and for a regular cover with a free transitive deck action on each fiber one obtains this group model. Distinct labels within each ordered pair of base vertices make the lifted adjacency binary. The order is multiplied by \(k\), and every local in- and outdegree is preserved with arc multiplicity.

Let \(B_g\) contain the sums of weights at voltage \(g\). For each irreducible complex representation \(\sigma\), of degree \(d_\sigma\), set
\[
 B_\sigma=\sum_{g\in\Gamma}B_g\otimes\sigma(g),\qquad
 L(u,\sigma)=\det(I-uB_\sigma)^{-1}.
\]
This uses vertex transitions in the covering formalism in [Mizuno–Sato](https://doi.org/10.1016/S0024-3795(02)00341-5) and [Choe–Kwak–Park–Sato](https://doi.org/10.1016/j.aim.2007.01.013).

**Theorem 2 (Artin identity and the exact girth test).** With lifted weights constant on the fibers of arcs,
\[
 \begin{split}
 L(u,\sigma)&=\prod_{[C]}\det(I-b(C)u^{|C|}\sigma(\alpha(C)))^{-1},\\
 \zeta_{\widetilde B}(u)&=\prod_\sigma L(u,\sigma)^{d_\sigma}
   =\prod_{[C]}(1-b(C)^{o_C}u^{o_C|C|})^{-k/o_C},\\
 \operatorname{tr}\widetilde B^m
  &=\sum_\sigma d_\sigma\operatorname{tr} B_\sigma^m
    = k\!\sum_{\substack{P\ {\rm rooted\ closed}\\ |P|=m,\ \alpha(P)=1}} b(P),
 \qquad o_C=\operatorname{ord}(\alpha(C)).
 \end{split}                                                       \tag{4}
\]
Thus with positive weights the lifted girth is \(\min_C |C|o_C\). A cover never lowers girth. It can leave it unchanged. The base and lift have the same spectral radius for nonnegative weights, by lifting row sums of powers and using the infinity norm.

*Proof.* The matrices \(R(g)_{x,y}=1_{y=xg}\) form a regular representation. Decomposing it gives \(d_\sigma\) copies of each block. Taking powers also gives the character identity \(\sum d_\sigma\chi_\sigma(g)=k1_{g=1}\). The trace proof of (1) applied to each twisted block gives the first product, since cyclic changes conjugate the voltage. Right multiplication by \(\alpha(C)\) has \(k/o_C\) orbits of size \(o_C\), proving the last Euler product. Directly, a lifted primitive orbit above \(C\) closes after exactly \(o_C\) turns. \(\square\)

Changing fiber coordinates by vertex elements changes voltages by \(h_i^{-1}\alpha_e h_j\) in suitable coordinates, a block similarity. For abelian groups these gauge classes are the graph \(H^1\) classes, using inverse voltage for formal reverse traversal. For general groups one has a set of gauge classes. Tree normalization leaves the fundamental group representation up to conjugacy. A formal reverse traversal need not be an allowed directed step.

**Cancellation matters.** Lifted freeness means that the weighted sum of traces in (4) vanishes for \(1\le m\le q\). Requiring \(\det(I-uB_\sigma)\equiv1\bmod u^{q+1}\) for *each* representation separately is equivalent to freeness downstairs. Necessity uses the trivial representation and positivity, and sufficiency follows by absence of closed words. A single loop labeled by a generator of \(C_{q+1}\) has lift determinant \(1-u^{q+1}\) and individual determinants \(1-\chi(g)u\). For a general permutation cover the character in the trace is the number of fixed sheets, and the exponent of each factor is its multiplicity in the permutation representation.

## 3. Rational formulas and substitution

### 3.1 The interval

Put \(I(n,d)=C_n^{1,\ldots,d}\), \(n=qd+1\), \(d\ge1\), and \(f_d(X)=X+\cdots+X^d\). This is the cyclic cover of a \(d\)-loop bouquet with labels \(1,\ldots,d\). Writing \(\xi=e^{2\pi i/n}\), we get
\[
 D_I(u)=\prod_{r=0}^{n-1}(1-u f_d(\xi^r))
       =\operatorname{Res}_X(X^n-1,1-u f_d(X)),\qquad
 \operatorname{tr}A^l=n\sum_{b\ge1}[X^{bn}] f_d(X)^l .            \tag{5}
\]
The reciprocal linear factors are the individual Artin functions. Step weights are included by replacing the coefficients of \(f_d\). The marked pressure is \(\log\sum_j e^{\beta\phi_j}\) by constant row sum. Equations (2) and (5) give every prime count without diagonalization.

Through time \(q\) there is no wrap. At \(q+1\) steps the deficits below \(d\) sum to \(d-1\), with no active upper bound, giving \(b_q(d)=\binom{q+d-1}{q}\) returns per root. For \(d\ge2\) the only character attaining modulus \(d\) is trivial by equality in the triangle inequality on steps 1 and 2. Thus (3) holds with \(p=1,\rho=d,\theta=\max_{r\ne0}|f_d(\xi^r)|\). For \(d=1\) use the single cycle exception.

### 3.2 Arbitrary cells

For a loopless outer matrix \(G\) on \(m\) vertices, replace vertex \(i\) by a nonempty cell with matrix \(H_i\). Between cells \(i,j\) use the complete rectangle of value \(G_{ij}\). Define
\[
 d_i(u)=D_{H_i}(u),\qquad c_i(u)=\mathbf1^T\operatorname{adj}(I-uH_i)\mathbf1,
 \qquad r_i=c_i/d_i .
\]
**Theorem 3 (substitution).** For \(X=G[H_1,\ldots,H_m]\),
\[
 \boxed{\quad D_X=\det(\operatorname{diag}(d_i)-u\operatorname{diag}(c_i)G),
 \qquad \zeta_X=\Big(\prod_i\zeta_{H_i}\Big)
       \det(I-u\operatorname{diag}(r_i)G)^{-1}.\quad}               \tag{6}
\]
In particular \(r_i\) counts every possible internal segment, including the choice of a vertex for a segment of length zero. The formula requires neither normality nor regularity. The graph characteristic-polynomial analogue is related to the [generalized join](https://www.sciencedirect.com/science/article/pii/S0096300318310543).

*Proof.* If \(U\) is the matrix of cell indicators, then \(A_X=\bigoplus H_i+UGU^T\). Factor the block diagonal pencil, then use \(\det(I-RS)=\det(I-SR)\). The compressed inverse is \(\operatorname{diag}(r_i)\). Clearing one denominator per row gives the polynomial formula even at zeros of cell determinants. More generally external blocks \(a_i G_{ij}b_j^T\) replace \(c_i\) by \(b_i^T\operatorname{adj}(I-uH_i)a_i\), by the same calculation. This includes target vertex weights. For a common cell \(H\), \(\zeta_X=\zeta_H^m\zeta_G(u r_H)\). \(\square\)

**Twisted substitution.** Suppose each outer arc carries a voltage constant across its rectangle, and allow arbitrary voltages inside the cells. For a representation of degree \(d_\sigma\) put \(E_i=\mathbf1_{|H_i|}\otimes I_{d_\sigma}\), \(T_i=I-u(H_i)_\sigma\) and \(R_i=E_i^T T_i^{-1}E_i\). Then the corresponding Artin denominator is
\[
 \det(I-uX_\sigma)=
       \left(\prod_i\det T_i\right)
       \det\!\left(I-u\,\operatorname{diag}(R_i)G_\sigma\right).
\]
Indeed the twisted external operator is \(E G_\sigma E^T\) for block diagonal \(E=\bigoplus E_i\). Apply the same determinant identity to this ordinary complex matrix. The \(R_i\) are matrices, and no interchange of their factors is required. Identity internal voltages give \(R_i=r_iI_{d_\sigma}\).

For ordinary substitution the girth is the minimum over the base and all cells. Erasing the internal steps of any mixed return gives a nonempty base return, and each base cycle lifts by arbitrary choices. There is also an exact game law. For cell totals \(a_i\) the external contribution is constant on a cell, so optimizing the normalized weights there independently gives
\[
 v_q(X)=\max_{a\in\Delta_m}\min_i\{a_i v_q(H_i)+q(Ga)_i\}.         \tag{7}
\]
Thus weighted CH passes through substitution when it holds for the base and all cells. This argument works also for vanishing cell masses.

### 3.3 The tight cycle modules

Let \(s=q+1,\ m=qt+1,\ X=I(m,t)[C_s]\), \(t\ge1\). Then \(N=ms=qD+1,\ D=1+st\). View \(X\) as a bouquet lift over \(C_m\times C_s\) with labels \((0,1)\) and \((j,b)\), \(1\le j\le t,\ b\in C_s\). For \(\eta=e^{2\pi i/m},\ \omega=e^{2\pi i/s}\) the character \((r,l)\) has scalar
\(\lambda_{rl}=\omega^l+1_{l=0}s f_t(\eta^r)\). Hence
\[
 \begin{split}
 D_X(u)&=(1+u+\cdots+u^{s-1})^m
        \prod_{r=0}^{m-1}(1-u(1+s f_t(\eta^r)))\\
       &=(1-u^s)^m D_{I(m,t)}(su/(1-u)),\\
 \operatorname{tr}A_X^j&=m(s1_{s\mid j}-1)
                    +\sum_r(1+s f_t(\eta^r))^j .                 \tag{8}
 \end{split}
\]
The same result follows from \(r_{C_s}=s/(1-u)\). The leading prime asymptotic is \(D^j/j\) with error (3) for \(\theta=\max(1,\max_{r\ne0}|1+s f_t(\eta^r)|)\), since equality in modulus \(D\) forces \(r=0\). Both tight families are regular in both directions, so the uniform dual proves weighted CH with value one.

The first return count at length \(s\) per root is \(1+s^q b_q(t)\). One may stay internal, or all \(s\) steps must be external, with \(q\) free choices of sheet. This is strictly larger than \(b_q(st+1)\) for \(q>2\), and equal for \(q=2\). To see this compare \(\prod_{j=0}^{q-1}(x+sj)\) with \(\prod_{j=1}^q(x+j)-q!\) at \(x=st\). For \(1\le l<q\), writing \(e_l=e_l(1,\ldots,q-1)\), we have \(l e_l\ge(q-l)e_{l-1}\) by adjoining a new factor. Thus \(e_l+qe_{l-1}\le(1+ql/(q-l))e_l\le s^l e_l\), strictly for \(q>2\). The constant terms are zero.

Even when the first counts agree, the zetas differ. A primitive \(s\)-th root is an eigenvalue of \(X\) of multiplicity at least \(m\). In the interval spectrum, \(|f_D(z)|=1\) at a nontrivial \(N\)-th root implies \(|1-z^D|=|1-z|\), hence \(z^D=z\) or \(z^{-1}\). The eigenvalue is then \(z\) or \(-1\), respectively. A primitive \(s\)-th root occurs at most once. This separates a pair that shares all path dimensions in [Pillar 1](../astra_datg1_glmy_path_homology_and_directed_hodge_allq/report.md).

## 4. From Artin cancellation to weighted CH

### 4.1 A game identity and a local product bound

**Theorem 4 (fiber averaging).** For any \(k\)-sheeted cover with multiplicity-counting matrices,
\[
                    v_q(\widetilde A)=v_q(A)/k.                  \tag{9}
\]
Indeed for lifted weights with totals \(w_i\) the sum of the \(k\) scores in fiber \(i\) is \(w_i+q(Aw)_i\), because each base edge lifts to a matching. Conversely, dividing every \(w_i\) equally among its sheets attains these averages on every row. Thus the voltage constrains *which bases can occur* with given lifted girth. Once the base is fixed, the value is already determined. Collapsing parallel arcs upstairs would invalidate this calculation for multiplicity scores.

Let \(T_{i,r}\) be the set of voltages realized by positive base returns at \(i\) of length at most \(r\le q\). If the lift passes (4), no product of \(1,\ldots,\lfloor q/r\rfloor\) elements of \(T_{i,r}\) is the identity. Consequently
\[
             1+\lfloor q/r\rfloor\, |T_{i,r}|\le k.              \tag{10}
\]
For the proof use the nonabelian Scherk–Kemperman inequality, \(|XY|\ge|X|+|Y|-1\) when one element has a unique representation, as in [Hamidoune](https://arxiv.org/abs/0909.5664). With \(S=T_{i,r}\cup\{1\}\), the identity in \(S^{j-1}S\) has only the representation \(1\cdot1\) for these \(j\). Iterate. No commutativity is required.

For a bouquet, \(r=1\) proves \(k\ge1+qd\) and weighted CH by uniform averaging. This is the classical [Cayley argument](https://arxiv.org/abs/math/0603469). Likewise if after a gauge change the union of *all* labels is a set \(T\) passing the bouquet test through \(q\), then \(1+q|T|\le k\). Each multiplicity is at most \(|T|\) for a simple lift, and every fiber average is at most \(W\). This test is sufficient even though it also constrains products on noncomposable edges.

### 4.2 The even-return estimate

We give the stationary argument behind the bound, adapted from [U6, §§1 and 10](../astra_u6_sovereign_datg_field_and_full_ch_synthesis/report.md). It will apply to *intermediate quotients* even when they have very short odd returns.

**Lemma 5.** If a finite directed relation \(B\) has no positive even closed walk of length less than \(2h\), \(h\ge1\), then for any nonnegative masses \(x\),
\[
          h\min_i x(O_B(i))\le\sum_i x_i.                         \tag{11}
\]
For any multigraph \(A\) with this support, write \(c_j=\max_i A_{ij}\). If the support has no sinks, then
\[
          h\,t_q(A,w)\le\sum_j(1+qc_j)w_j .                      \tag{12}
\]

*Proof.* First use unit masses and prune to constant outdegree \(d>0\), the zero case being immediate. Let \(\mu\) be any stationary law of the uniform successor walk, \(R_j(x)\) the endpoints of odd walks of lengths \(1,3,\ldots,2j-1\), and \(F_j=\sum_x\mu_x\mu(R_j(x))\). Fix \(x,z\), let \(U=\{y:z\in R_j(y)\}\), and take \(j<h\). Then \(O(z)\cap U=\varnothing\) by the even-return assumption. We have
\[
 |O(z)\cap R_{j+1}(x)|\ \ge\ |O(x)\cap U|+|O(x)\cap O(z)|.
\]
If the first term is positive the entire row of \(z\) is reached, and the two disjoint terms fit in the row of \(x\). Otherwise \(O(x)\subset R_{j+1}(x)\) suffices. Average with weights \(\mu_x\mu_z/d\), using \(\sum_{x\to y}\mu_x=d\mu_y\). The result is \(F_{j+1}\ge F_j+d\sum_y\mu_y^2\) with \(F_1=d\sum_y\mu_y^2\). Thus \(1\ge hd/|V|\). For integral masses replace each vertex by that many independent copies with full joins along edges, omitting zero cells. Every walk projects, and the minimum over retained rows can only increase. Scaling and continuity give (11).

For (12) replace every \(i\) by \(i^0,i^1\) of masses \(qc_iw_i,w_i\). Join \(i^a\) to \(j^b\) when there is a walk of length \(1+a-b\) from \(i\) to \(j\) in \(B\), interpreting zero as equality. These lengths telescope around closed walks. A primary row sees its own secondary copy and the primary copies of its successors, hence mass at least the original score. Each secondary row contains an entire primary row of a successor. Now apply (11). \(\square\)

### 4.3 Subgroups and noncyclic deck groups

**Theorem 6 (subgroup criterion).** Suppose the lifted graph is simple, sinkless and \(q\)-free. For any \(H\le\Gamma\), quotient the lift by the left \(H\)-action. Write \(A_H\) for the multiplicity matrix on the vertices \((i,Hg)\), \(2h_H\) for the shortest positive even closed walk in its support, and
\[
 c_H(y)=\max_x(A_H)_{xy},\quad M_H=\max_y c_H(y),\qquad
 e(H)=\max_{\gamma\in H}\operatorname{ord}(\gamma).
\]
These quantities do not require a normal subgroup. Then
\[
 \begin{split}
 2h_H e(H)&\ge q+1,\\
 v_q(\widetilde A)&\le \frac{1+q M_H}{|H|h_H},\qquad
 |\widetilde V|\ \ge\ |H|h_H\big\lceil\delta^+/M_H\big\rceil .   \tag{13}
 \end{split}
\]
In particular \(2e(H)M_H\le |H|\) suffices for weighted CH. For \(H=\Gamma\) and a simple base **every noncyclic group works**, since a cyclic subgroup is then proper and has order at most \(k/2\). This includes all noncyclic abelian groups. There is no layer, period or transitivity assumption on the base.

*Proof.* The original graph is a regular \(|H|\)-cover of this quotient. Following a shortest even return from a sheet moves it by an element of \(H\). Repeating the word its order times returns to that sheet, by equivariance. This proves the first bound, also directly visible from the Euler factors of (4) for the \(H\)-cover. Use (9) and (12) for the second, and (11) on the support with unit masses for the third. The sufficient condition gives \(|H|h_H\ge(q+1)M_H\). If the lift has a sink, weighted CH is automatic by testing that row. \(\square\)

**Tightness.** Under \(|H|h_H\ge(q+1)M_H\) we have \(|\widetilde V|\ge(q+1)\delta^+\). Thus at order \(qD+1\) and positive constant outdegree \(D\), necessarily \(D=1\). A strong such graph is a directed cycle, whose automorphism group is cyclic. In particular **there is no strong tight lift with simple base and noncyclic deck group**. For a cyclic group (13) still applies whenever the actual even girth is large enough. The order of the shortest return's monodromy can replace \(e(H)\) in the first line.

**Averaging several quotients.** If \(\bar c_H(j)\) is the mean of \(c_H\) over cosets above \(j\), then for any probabilities \(\lambda_H\),
\[
 v_q(\widetilde A)\le
 \max_j\sum_H\lambda_H\,\frac{1+q\bar c_H(j)}{|H|h_H}.           \tag{14}
\]
Indeed before maximizing, (12) charges \(w_x\) the coefficient for its \(H\)-orbit divided by \(|H|h_H\), by summing scores as in (9). Translate the entire weight vector by a uniform deck element. The minimum score stays fixed and each vertex visits every coset equally often. Average again over \(H\).

For an example let \(\Gamma=D_8=\langle r,s:r^4=s^2=1,\ srs=r^{-1}\rangle\) of order eight. Choose \(a\ge1\) and \(4a\le q\le\lfloor(16a-2)/3\rfloor\). Take two directed circuits meeting only at a root, of lengths \(2a,2q+1\). Label one short-circuit arc \(r\). On two consecutive long-circuit arcs use parallel pairs \(\{1,s\},\{1,rs\}\). All remaining labels are identity. The lift is strong because the return voltages generate the group, and the first possible return has length \(8a>q\).

For \(H_0=\langle r^2,s\rangle,\ H_1=\langle r^2,rs\rangle\) the even length is \(4a\), since \(r\) has order two modulo either subgroup. At the two exceptional heads the incoming maxima are respectively \((2,1),(1,2)\), and elsewhere one. Equal mixing in (14) gives \((2+3q)/(16a)\le1\). Every individual **maximum** test \(1+qM_H\le |H|h_H\) fails. For the whole group and either order-four group containing reflections, \(|H|h_H=8a,\ M_H=2\). For rotation subgroups including the identity, \(|H|h_H=4a\). For a reflection subgroup the short voltage needs four rounds and some coset merges one pair, since its reflection is conjugate to \(s\) or \(rs\), so \(|H|h_H=8a,\ M_H=2\). No shorter even return can involve the long circuit. This example addresses the extra scope of (14) over the maximum tests.

### 4.4 Tight twins and the multiplicity boundary

Use `TightTwinFree q` in the sense of [Wave 2 #5, §5.2](../astra_w2_5_grand_strategy_synthesis_and_datg_monograph_roadmap/report.md). On strong \(q\)-free outregular graphs of order \(qD+1\), \(D>0\), it asks that the ordered pair of open neighborhoods be injective. If \(S_{ij}\) is the set of voltages on \(i\to j\), the out-twin test for \((i,g),(j,h)\) is
\[
           g S_{il}=h S_{jl}\quad\text{for all }l.               \tag{15}
\]
For in-twins replace the two sets by \(S_{li}^{-1},S_{lj}^{-1}\). Within one fiber the common left stabilizer of the row acts freely on every label set, so its order divides both \(D\) and \(k\). As \(k\mid qD+1\), it is trivial. Thus even out-twins project injectively to equal multiplicity rows. In particular a base with distinct rows suffices for twin exclusion. This settles the bouquet case as well.

**Theorem 7 (prescribed deck group).** Fix \(q\ge2\) and a finite group \(\Gamma\) of order \(k>1\) coprime to \(q\). The literal order conjecture at \(q\) is equivalent to twin exclusion on strong tight simple \(\Gamma\)-lifts of **loopless multigraphs**. If \(\gcd(k,q)>1\), tight order is impossible.

*Proof, forward.* The following reduction from [Wave 2 #5, §1](../astra_w2_5_grand_strategy_synthesis_and_datg_monograph_roadmap/report.md) explains the quantifiers. A strict weighted failure can be made positive integral by perturbation and scaling, with masses \(a_i\). Substitute \(I(qLa_i+1,La_i)\) at each vertex. The resulting free graph has minimum degree at least \(L t_q(A,a)\) and order \(qL\sum a_i+n\), contradicting literal CH for large \(L\). Under literal CH a tight \(A\) therefore has a dual probability \(p\) with \((I+qA)^Tp\le\mathbf1\). Summing forces equality. Its unique solution is strictly positive, because the determinant and every coordinate of \(\operatorname{adj}((I+qA)^T)\mathbf1\) are \(1\bmod q\). Adding an arc between out-twins preserves freeness, since any new cycle can bypass the new arc using the identical outgoing row. The added graph cannot admit a dual, as it would have to use this same \(p\) and would overload the new head. This contradiction proves the forward direction.

*Proof, reverse.* Suppose literal CH fails. Prune to constant outdegree \(d_0>0\) and take a terminal strong component of order \(m_0\le qd_0\). Choose \(1\le r<k\) with \(qr\equiv1\bmod k\), and put \(b=(qr-1)/k\). We first obtain a strong free \(d\)-outregular graph \(Y\) with
\[
                       |Y|=qd-b-1,\qquad d\ge3 .
\]
Substitute \(I(qL+1,L)\) everywhere. This gives degree \(d=(qL+1)d_0+L\) and slack \(qd-(qL+1)m_0\ge qL\). Choose \(L\) large enough. Increase order one at a time by splitting a vertex of indegree at least two into two copies with the same successors, partitioning its incoming arcs into two nonempty parts. Such a vertex exists by average indegree. Projection preserves freeness. Old paths lift from any copy, and any specified copy can be reached by first reaching a predecessor assigned to it. Thus strong connectivity and outdegree persist.

Duplicate one base vertex \(v\) into \(v,v'\) with both incidences duplicated. Start with all \(k\) voltages on every bundle. For a row not pointing to \(v\) in \(Y\), delete \(r\) labels from one bundle, making identical choices in rows \(v,v'\). For a predecessor of \(v\), retain the same \(\lfloor k/2\rfloor\) labels into each of \(v,v'\), and delete \(r-(k\bmod 2)\) labels from one other bundle. Every bundle survives and each row has a full bundle left. Every degree is \(D=kd-r\), and the order is
\[
                  k(qd-b)=q(kd-r)+1 .
\]
The projection collapsing the duplicates maps every arc to an arc of \(Y\), so the lift is free. The duplicated support is strong. To reach an arbitrary sheet, traverse a full bundle and choose its target coordinate to compensate for the voltages of a fixed remaining path. Thus the lift is strong. For each \(g\), \((v,g),(v',g)\) have identical incoming and outgoing neighborhoods by construction. This contradicts the proposed exclusion. Finally \(k\mid qD+1\) forces coprimality. \(\square\)

Theorem 7 is a conditional construction from a hypothetical CH failure. It supplies no actual counterexample. The use of many labels per ordered pair explains exactly why Theorem 6 does not decide the unrestricted problem.

## 5. What a first return measures

### 5.1 Pressure and the Parry chain

For this section let the support be strongly connected with at least one arc, and simple. The shift consists of all bi-infinite admissible vertex sequences, with the left shift. Write \(B_\beta(i,j)=A_{ij}e^{\beta\phi_{ij}}\), \(\lambda=\rho(B_\beta)\), and choose positive left and right Perron vectors \(l,v\), \(l^Tv=1\). Then
\[
 \mathcal P(\beta\phi)=\log\lambda,\qquad
 P_{ij}=\frac{B_\beta(i,j)v_j}{\lambda v_i},\qquad
 \pi_i=l_i v_i,\qquad
 \mathcal P'(\beta)=\sum_{ij}\pi_iP_{ij}\phi_{ij}.                 \tag{16}
\]
Here the derivative is with respect to \(\beta\). The eigenvector equations give stochasticity and stationarity. Simplicity of the positive eigenvalue gives the derivative by differentiating the eigenvector equation, also for periodic chains.

For a stationary path law with pair law \(\mu_i K_{ij}\), its entropy rate \(h\) is at most the one-step conditional entropy \(h_\mu(K)\), with equality precisely for the one-step Markov law on the states of positive mass. This follows by conditioning on increasing finite pasts. Substitution of (16) and cancellation of the two stationary \(\log v\) terms give
\[
 \log\lambda-h-\beta\mathbb E\phi
 =\sum_i\mu_i\,{\rm KL}(K_i\Vert P_i)+h_\mu(K)-h\ \ge0 .        \tag{17}
\]
Equality determines the Markov chain \(P\) and its unique stationary law. This proves the variational assertion including uniqueness. At zero potential this is the [Parry measure](https://doi.org/10.1090/S0002-9947-1964-0161372-1). Counting finite words by \(\mathbf1^TA^{m-1}\mathbf1\) and comparing \(\mathbf1\) to \(v\) gives \(h_{\rm top}=\log\rho(A)\ge\log d\). The equilibrium entropy for general \(\beta\) is \(\mathcal P-\beta\mathcal P'\). Also \(D_P(z)=D_{B_\beta}(z/\lambda)\) by diagonal similarity. Positive target weights are obtained with \(\phi_{ij}=\log w_j\).

### 5.2 Renewal, curvature and the first-return complex

Put \(\tau_i=\inf\{t\ge1:X_t=i\}\) from \(X_0=i\), \(F_i(z)=\mathbb E_i z^{\tau_i}\), \(R_i(z)=\sum_{m\ge0}P^m_{ii}z^m\), and let \(P_{\hat i}\) denote the principal deletion. Then
\[
 \begin{split}
 R_i&=\frac{D_{P_{\hat i}}}{D_P},\qquad
 F_i=1-\frac{D_P}{D_{P_{\hat i}}}
     =zP_{ii}+z^2P_{i,\hat i}(I-zP_{\hat i})^{-1}P_{\hat i,i},\\
 \mathbb E_i\tau_i&=1/\pi_i,\qquad
 \operatorname{Var}_i\tau_i=F_i''(1)+1/\pi_i-1/\pi_i^2.          \tag{18}
 \end{split}
\]
The first return splits every nonempty loop uniquely, so \(R_i=1+F_iR_i\). Cramer's rule and the killed transition matrix give both formulas. A finite irreducible chain has a uniform positive chance to hit \(i\) within a bounded number of steps, hence geometrically decaying survival. The pole of \(R_i\) at one has principal part \(\pi_i/(1-z)\) from the Perron projection. This proves [Kac's formula](https://doi.org/10.1090/S0002-9904-1947-08927-8) here and justifies the derivatives. Periodicity does not affect the argument.

With \(P\) positive on every allowed arc, freeness is equivalent to \(F_i\in z^{q+1}\mathbb R[[z]]\) for every \(i\). In particular \(\pi_i\le1/(q+1)\). For every allowed fixed word cylinder its return also forces a return of its initial symbol, even for overlapping occurrences. The block chain on allowed words is irreducible, so its mean return is the reciprocal of the cylinder mass. This assertion does not extend to an arbitrary union of cylinders.

In a \(q\)-free graph, every return at the first permitted length \(s=q+1\) is simple and a first return. Its intermediate word is exactly a maximal return word of that length in the rooted construction of [Pillar 1, §9](../astra_datg1_glmy_path_homology_and_directed_hodge_allq/report.md). The coefficient sums word weights, forgetting all incidences between faces. For the Parry chain every based return of length \(j\) has probability \(\rho^{-j}\) by telescoping. Thus the coefficients at \(s\) in §§3.1 and 3.3 are respectively \(b_q(d)/d^s\) and \((1+s^q b_q(t))/D^s\). More generally for either transitive family on \(N\) vertices of degree \(D\), the full rational answer is
\[
 R_i(z)=1-\frac{z}{N}\frac{d}{dz}\log D_A(z/D),\qquad F_i=1-1/R_i .
\]
The trace of the resolvent proves this identity. Expanding its regular part at one gives
\[
       \operatorname{Var}\tau_i=N-N^2+
            2N\sum_{\lambda_j\ne D}(1-\lambda_j/D)^{-1},
\]
with algebraic multiplicities, also valid on a directed cycle.

**A marked pressure identity.** For any irreducible \(P\) put
\(p_i(t)=\log\rho(P\operatorname{diag}(e^{t1_{j=i}}))\).
Every first return acquires exactly one factor \(e^t\). Near \(t=0\), the Schur complement for the tilted eigenvalue gives
\[
 e^t F_i(e^{-p_i(t)})=1,\qquad
 p_i'(0)=\pi_i,\qquad p_i''(0)=\pi_i^3\operatorname{Var}_i\tau_i. \tag{19}
\]
Indeed the deleted matrix is unchanged and has spectral radius below one. Differentiate \(t+\log\mathbb E e^{-p_i(t)\tau_i}=0\) twice. Thus concentration is a curvature question, and the support floor alone controls only part of it.

### 5.3 A rooted Artin formula

Give every base arc positive transition probability, with outgoing probabilities summing to one. Lift the walk by following the voltage of the chosen arc. At base root \(i\), form the matrix series
\[
 K_{\sigma,i}(z)=
 \sum_{C:\ i\ {\rm first\ return}} z^{|C|}\Pr_i(C)\,\sigma(\alpha(C)).
\]
Successive first returns concatenate with matrix products in order. Applying the regular character to the resulting geometric series gives
\[
 \boxed{\quad F_{(i,g)}(z)=
 1-\left[\frac1k\sum_\sigma d_\sigma
       \operatorname{tr}(I-K_{\sigma,i}(z))^{-1}\right]^{-1}.\quad} \tag{20}
\]
The inner inverse must precede averaging. A return to the sheet can consist of several base first returns. In a strong lift the stationary law is \(\pi_i/k\), by the matching property, so the mean is multiplied by \(k\). If \(R_{(i,g)}=1/(m(1-z))+c+O(1-z)\), then the variance is \(2m^2c+m-m^2\), with \(m=k/\pi_i\). This identifies the contribution of the nontrivial representations to the second moment, since their blocks have no pole at one by simplicity of the lifted Perron eigenvalue.

For example take two directed circuits of lengths \(h,h+1\), \(h\ge2\), meeting only at \(i\), with voltages a reflection and a rotation generating \(S_3\). Write \(x=u^h,\ y=u^{h+1}\) for counting, or \(x=pz^h,\ y=(1-p)z^{h+1}\) for branch probabilities \(p,1-p\). The three determinants are
\[
 d_0=1-x-y,\quad d_1=1+x-y,\quad d_2=1+y+y^2-x^2 .
\]
Indeed after deleting \(i\) the base is acyclic, and in the standard representation the two generators can be taken as
\(\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)\) and
\(\left(\begin{smallmatrix}0&-1\\1&-1\end{smallmatrix}\right)\).
The lift determinant is \(d_0 d_1 d_2^2\), while the rooted Green function is
\((1/d_0+1/d_1+2(2+y)/d_2)/6\). The lifted girth is \(2h\). Choosing \(h=\lfloor q/2\rfloor+1\) gives freeness upstairs despite the shorter return downstairs.

## 6. Neighborhood returns and a pressure bound with the CH constant

Throughout this section assume \(\mathrm{QFree}(q)\). The vertex floor in (18) gives \(n\ge q+1\). To recover a degree, count visits to a *set* of vertices and charge repeated visits exactly. For a stationary chain let \(T_B^+=\inf\{t\ge1:X_t\in B\}\). For \(m\ge1\) set
\[
 L_m(B)=\Pr(X_0\in B)\ \mathbb E[(m-T_B^+)_+\mid X_0\in B],
\]
with zero for a null set. A last-visit decomposition gives
\[
 \Pr(\exists\,0\le t<m:X_t\in B)=m\pi(B)-L_m(B).               \tag{21}
\]
Indeed a last visit at \(t\) requires no later hit in the remaining \(m-1-t\) steps. Summing these probabilities gives \(\pi(B)\mathbb E[\min(m,T_B^+)\mid X_0\in B]\). The law needed here is finite. For \(j\ge2\) the unconditioned mass of a first return at \(j\) from \(B\) is \(\pi_B^TP_{B,C}P_{C,C}^{j-2}P_{C,B}\mathbf1\), \(C=B^c\), using the unnormalized restriction of \(\pi\). At one use \(\pi_B^TP_{B,B}\mathbf1\).

**A hitting-time certificate for all weights.** Put \(B_j=I(j)\) and \(T_{B_j}=\inf\{t\ge0:X_t\in B_j\}\), with \(+\infty\) for no hit. The event \(X_0=j\) forces \(T_{B_j}\ge q\), since an earlier hit followed by the arc to \(j\) would close too soon. By (21),
\[
  1-\pi_j-q\pi(B_j)
    =\Pr(X_0\ne j,\ T_{B_j}\ge q)-L_q(B_j).
\]
Thus if for every \(j\) the displayed avoidance probability covers the short-return deficit, \(\pi\) is a dual certificate for all weights. One may use any stationary trajectory law, even one supported on a single periodic orbit. This test compares returns to a set against the mass of trajectories that miss the set altogether in the tested window.

**Theorem 8 (two windows).** Split \(q=a+b\) into positive integers. Every admissible trajectory gives three pairwise disjoint sets \(U^-,\{X_0\},U^+\), defined by
\[
 U^-=\bigcup_{t=1-a}^0 I(X_t),\qquad \{X_0\},\qquad
 U^+=\bigcup_{t=0}^{b-1}O(X_t).
\]
For weights \(w>0\) put \(i_x=w(I(x)),\ o_x=w(O(x))\) and define
\[
 S=\sum_{t=1-a}^0 i_{X_t}+\sum_{t=0}^{b-1}o_{X_t},\quad
 K=S-w(U^-\cup U^+),\quad H=W-w_{X_0}-w(U^-\cup U^+).
\]
Then \(K,H\ge0,\ S=W-w_{X_0}+K-H\), and
\[
 \mathbb E K=\sum_z w_z\big[L_a(O(z))+L_b(I(z))\big].           \tag{22}
\]
A cross-intersection closes the trajectory segment by two edges, making a walk of length at most \((a-1)+(b-1)+2=q\). An occurrence of the center in either union also closes a forbidden walk. For fixed \(z\) the number of occurrences in the left sets counts visits to \(O(z)\), and on the right to \(I(z)\). Subtract each indicator of at least one occurrence and apply (21). This proves the theorem.

For unit weights, let \(\bar d^\pm=\mathbb E_\pi d^\pm(X_0)\). On the equilibrium chain of (16), forward and reversed conditional entropies agree and are at most the mean logarithms of the respective degrees. Thus \(\bar d^\pm\ge e^h\), with \(h=\mathcal P-\beta\mathcal P'\), and
\[
 n-1-q e^h=a(\bar d^--e^h)+b(\bar d^+-e^h)-\mathbb E K+\mathbb E H. \tag{23}
\]
This yields a spectral criterion at \(\beta=0\) directly in terms of short neighborhood returns. It suffices that (22) be covered by the first two terms on the right. A sufficient test using only ordinary correlations replaces \(L_m(B)\) by the upper bound \(\sum_{j=1}^{m-1}(m-j)\Pr(X_0\in B,X_j\in B)\), since a first hit is a hit. Early clustering, rather than the existence of mixing at long times, is what this bound measures.

**Theorem 9 (weighted pressure).** For \(n>1,\ w>0\) define
\[
 B(w)=A\operatorname{diag}\!\left(\frac{q w_j}{W-w_j}\right).
\]
On an irreducible support take its equilibrium chain \(P\) as in (16), and its stationary reversal \(P^*_{xy}=\pi_yP_{yx}/\pi_x\). Denote by \(D_+,D_-\) the \(\pi\)-averaged relative entropies of the rows of \(P,P^*\) against the normalized restrictions of \(w\) to \(O(x),I(x)\), respectively. Let \(J\) be the logarithm of the arithmetic mean of the \(q\) terms in \(S\) minus the mean of their logarithms. Then
\[
 \boxed{\quad
 \log\rho(B(w))
  =\mathbb E\log\!\left(1+\frac{K-H}{W-w_{X_0}}\right)
       -\mathbb E J-\frac{aD_-+bD_+}{q}.\quad}                  \tag{24}
\]
In particular, with \(w_*=\max w_i\),
\[
 \frac{\sum_z w_z(L_a(O(z))+L_b(I(z)))}{W-w_*}
       \le \mathbb E J+\frac{aD_-+bD_+}{q}                     \tag{25}
\]
suffices for \(\rho(B(w))\le1\) and hence for the desired weighted row at \(w\).

*Proof.* Expanding the two divergences gives
\(\mathbb E\log o_X=h+\mathbb E\log w_X+D_+\) and
\(\mathbb E\log i_X=h+\mathbb E\log w_X+D_-\).
Subtract these averages with multiplicities \(b,a\) from \(q\mathbb E\log(S/q)\) to get \(q\mathbb E J\). In (17) the equilibrium value is \(h+\mathbb E\log(qw_X/(W-w_X))\). Substitution yields (24). Use \(\log(1+x)\le x\) and (22) for (25). Finally \(B(w)\) is similar to \(\operatorname{diag}(q/(W-w_i)) A\operatorname{diag}(w_i)\). A strict weighted violation makes all its row sums strictly greater than one, forcing radius greater than one. \(\square\)

**Corollary 10 (a structural class and rigidity).** If no arc has an alternative walk of length \(2,\ldots,\lceil q/2\rceil\), then for every positive \(w\) and every \(q\)-free graph of order at least two,
\[
                 \rho(B(w))\le1,\qquad
 n\ge1+q\rho(A),\qquad t_q(A,w)\le W.                           \tag{26}
\]
The final assertion holds for zero weights as well. For \(q\ge3\) on a strong graph with at least one edge, equality in the spectral order bound, or in weighted CH at any positive weight, forces the directed \((q+1)\)-cycle. Weighted equality then requires uniform mass.

*Proof.* Take \(a=\lfloor q/2\rfloor,\ b=\lceil q/2\rceil\). A repeated predecessor on the left shortcuts a segment by using its arc to the later vertex. The competing walk has length between two and \(a\). A repeated successor on the right gives the reversed arrangement of length at most \(b\). Thus \(K=0\). Equation (24) gives the pressure bound, with unit weights giving the spectral assertion. For reducible graphs apply the pressure argument to each cyclic component with its own total weight. Using the full \(W\) decreases entries, and acyclic diagonal blocks have radius zero. Approximation handles zeros. For a singleton without arcs weighted CH holds directly.

For either equality case \(\rho(B(w))=1\), using unit weights in the spectral case. All losses in (24) vanish. Every allowed window has positive probability, so it exhausts the vertex set together with the center, and its \(q\) masses coincide. Since \(b\ge2\), consecutive outgoing masses coincide on every edge. Strong connectivity makes them constant. Exhaustion gives \(W-w_x=q o_x\) at each center, hence \(w\) is constant and both degrees are the same integer \(d\). Fix a window through its penultimate vertex \(v\) and vary its last vertex \(x\in O(v)\). All preceding sets and the center are fixed, so the remaining set \(O(x)\) is fixed. Each class of equal outgoing rows contains at least \(d\) vertices, by taking a predecessor of a member. It contains at most \(d\) by the indegree of a common successor. Thus \(d\mid n=qd+1\), forcing \(d=1\). \(\square\)

The short alternative condition is related to the shortcut hypotheses in [DATG extension 4, §4B](../datg_ext4_complementary_gbar/report.md). The conclusion here controls a whole family of transfer matrices and gives an explicit correction for overlapped neighborhoods. At \(q=2\) the alternative condition is empty. Rigidity would be false there, for instance on regular tournaments.

## 7. The precise entropy gap for weighted CH

The distinction between changing the input distribution and keeping it fixed explains why the pressure estimate in §6 can be too strong. Let \(C=\mathbf1\mathbf1^T-I\), the matrix allowing every different endpoint. For a channel \(P\) on the arcs of \(A\) and an input probability \(\mu\) use
\(h_\mu(P)=\sum_i\mu_i H(P_i)\). Here channels may assign zero probability to allowed arcs. We assume no sinks, since a sink itself solves weighted CH. Write \(Q\prec C\) for a stochastic matrix supported on \(C\).

**Theorem 11 (free input).** On a fixed simple loopless graph, weighted CH holds if and only if the following channel condition holds.
\[
 \boxed{\ \forall P\prec A\quad\exists\,\mu,\ Q\prec C\quad
  \quad \mu Q=\mu P,\qquad h_\mu(Q)-h_\mu(P)\ge\log q.\ }          \tag{27}
\]
It suffices to test the channels \(P^w_{ij}=A_{ij}w_j/w(O(i))\), \(w>0\). The input is the same for the two channels, but need not be the output.

*Proof.* For fixed \(P\) consider all joint probability tables \(L\) off the diagonal, with row and column marginals \(\mu,\nu\). The set
\[
 \{(\nu-\mu P,s):s\le H_L(Y\mid X)-h_\mu(P)\}
\]
is closed by compactness and continuity, convex by concavity of conditional entropy, and downward closed. Conditional entropy is a sum of perspectives of row entropy, including zero rows by continuity. If \((0,\log q)\) is absent, strictly separate the point. The coefficient on \(s\) must be nonnegative, and cannot be zero since \(L=\operatorname{diag}(\mu)P\) gives residual zero. Normalize it to one and call the other coefficient \(z\). Maximizing first over conditional rows by the Gibbs formula, then over \(\mu\), gives
\[
 \max_i\left\{\log\sum_{j\ne i}e^{z_j}-P_i\cdot z-H(P_i)\right\}<\log q.
\]
With \(w_j=e^{z_j}\), the expression inside braces equals
\(\log((W-w_i)/w(O(i)))+{\rm KL}(P_i\Vert P_i^w)\).
Weighted CH gives a row for which the logarithm alone is at least \(\log q\), a contradiction. Conversely use (27) for \(P^w\) and set \(z=\log w\). The same row maximization bounds the entropy gain above by \(\max_i\log((W-w_i)/w(O(i)))\), since the marginal terms cancel. This proves the weighted inequality on positive weights, then on all weights by continuity. \(\square\)

**Constructing a channel from a random time.** Let \(X\sim\mu\), take \(T\) uniform on \(1,\ldots,q\) independently, and, given \(T=t\), follow \(t-1\) admissible steps whose endpoint \(Z\) still has law \(\mu\). Finish with \(P\) from \(Z\) to \(Y\), independently of the past given \(Z\). The law \(Q\) from \(X\) to \(Y\) is off diagonal by freeness and \(\mu Q=\mu P\). The chain rule gives exactly
\[
 h_\mu(Q)-h_\mu(P)=
 \log q+I(Z;Y\mid X,T)-H(T\mid X,Y).                            \tag{28}
\]
The gain from spreading the penultimate state must cover uncertainty about the elapsed time. If such prefixes with nonnegative difference exist for every \(P^w\), this proves weighted CH. A single periodic admissible trajectory suffices if in every \(q\) consecutive positions its \(q\) successor sets are disjoint. Use a uniform phase as the initial state, following the trajectory for the prefix. The time is then determined given phase and endpoint. If vertices repeat in different phases, one can keep the phase as an extra conditioning variable in the entropy lower bound \(H(Y\mid X)\ge H(Y\mid\text{phase})\). For \(I(qd+1,d)\) step by \(d\) for the prefix. The possible increments at time \(t\) are \((t-1)d+1,\ldots,td\), an exact partition of the nonzero residues.

For the stationary Markov prefix with initial law \(\pi\) and transition \(P\), the information term in (28) is \(q^{-1}\sum_{t=1}^q (H(X_t\mid X_0)-h_\pi(P))\). If the difference in (28) after \(\log q\) is nonnegative for the Parry chain, the output bound \(H(Y\mid X)\le\log(n-1)\) gives the spectral conclusion. This one chain does not by itself furnish all quantifiers in (27).

**Proposition 12 (stationary input).** On a strongly connected graph, these three conditions are equivalent.
1. \(\rho(B(w))\le1\) for every \(w>0\).
2. \(q\rho(A\operatorname{diag} z)\le\rho(C\operatorname{diag} z)\) for every \(z>0\).
3. For every stationary arc law \(\mu P=\mu\) on \(A\), some \(Q\prec C\) has \(\mu Q=\mu\) and \(h_\mu(Q)\ge h_\mu(P)+\log q\).

*Proof.* The radius of \(C\operatorname{diag}(w_j/(W-w_j))\) is one, with right vector \(W\mathbf1-w\). Conversely for \(\lambda=\rho(C\operatorname{diag}z)\), the eigenvector equation gives \(\sum_j z_j/(\lambda+z_j)=1\). Use \(w_j=z_j/(\lambda+z_j)\) and scale. This gives \(1\iff2\). By (17) the pressure at \(z\) is the maximum of \(h_\mu(P)+\mu\cdot\log z\) over stationary pair laws. Thus 3 implies 2. If 3 fails for a pair law, separate \((\mu,h_\mu(P)+\log q)\) from the closed convex hypograph of achievable stationary entropies on \(C\), in coordinates (marginal, entropy). The coefficient of entropy must be positive since the same marginal is feasible via \(P\). Normalizing it to one gives a potential \(\log z\) contradicting 2. \(\square\)

### A test from mean return profiles

Assume \(\mathrm{QFree}(q)\) for this test. For a stationary chain irreducible on its support, mean first returns determine the marginal. In general use the stationary marginal itself, restricting to its positive coordinates. Kac's bound \(\mu_i\le1/(q+1)\) also follows simply by disjointness of the events \(X_t=i\), \(0\le t\le q\). The worst weight in the stationary pressure test for this law is determined by the following scalar equation.
\[
 \sup_{w>0,\ \sum w=1} \sum_i\mu_i\log\frac{w_i}{1-w_i}
   =\sum_{\mu_i>0}\mu_i\log\frac{x_i}{1-x_i},\qquad
 x_i=\frac{1-\sqrt{1-4c\mu_i}}2,\quad \sum_{\mu_i>0}x_i=1 .       \tag{29}
\]
Indeed all weight outside the support can be removed in the supremum by monotonicity. On that face the maximum is interior. Approaching a nonvertex boundary point gives a negative divergent term, and near a vertex \(i\) the objective is at most \((1-2\mu_i)\log(1-w_i)+O(1)\). The multiplier equation is \(x_i(1-x_i)=c\mu_i\). If \(x_i\ge1/2\), then \(\sum_{j\ne i}x_j(1-x_j)<1-x_i\) gives \(\mu_i>x_i/(1+x_i)\ge1/3\), impossible. The smaller roots are strictly increasing with \(c\), proving uniqueness. By (17) and exchanging two suprema, condition 1 of Proposition 12 is precisely that \(h_\mu(P)+\log q\) plus (29) be nonpositive for **every** stationary pair law. This specifies the entropy information needed in addition to mean returns.

## 8. Exact obstructions and the one-step information

### 8.1 Even identical local return laws do not give the spectral bound

For nonnegative matrices without an entry cap, \(c\) times the cyclic permutation of order \(q+1\) has determinant \(1-(cu)^{q+1}\). Its Parry walk is deterministic with return \(q+1\) for every \(c>0\), while its radius is \(c\). Thus the initial coefficients and normalized returns do not control the scale.

A stronger obstruction uses **binary** matrices. Specialize the transitive-cell family of [Pillar 2, Proposition 2](../astra_datg2_nonnormal_operator_resolvent_lovasz_allq/report.md) to \(Y=C_s[T_m]\), \(s=q+1\), where \(T_m\) is the strict upper triangular tournament. The new issue here is the entire rooted return law. From (6), counting increasing internal words gives
\[
 r_{T_m}(u)=\frac{(1+u)^m-1}{u},\qquad
 D_Y(u)=1-((1+u)^m-1)^s,\qquad
 \rho=(2^{1/m}-1)^{-1}.                                        \tag{30}
\]
The graph is strong and free, and primitive for \(m\ge2\) since one internal step can be inserted in an \(s\)-cycle. All vertices have the **same diagonal resolvent**. To prove this Fourier transform the layer coordinate. Every block is \(T_m+\xi J_m\), \(\xi^s=1\), with \(J_m\) all ones. Deleting any single row and corresponding column gives the same ordered matrix \(T_{m-1}+\xi J_{m-1}\). Cramer's rule and averaging the diagonal entries of the block inverses prove the assertion. In particular, with \(N=ms\), all Parry masses are \(1/N\) by the residue at one and all return functions equal
\[
 1-\left(1-\frac{z}{N}\frac{d}{dz}\log D_Y(z/\rho)\right)^{-1}.
\]
They agree at every order, including their variances. The support need not be vertex transitive, as its outdegrees vary.

For \(m=2\), \(\rho=1+\sqrt2>2+1/q=(N-1)/q\) for **every \(q\ge3\)**, since \(2>(4/3)^2\). Even the bounded fractional matrix \((35/36)A_Y\) violates the same bound, since \((35/36)(1+\sqrt2)>7/3\) by squaring. For all \(m\) the uniform law on the last vertices of the cells is a dual certificate, and the same law as primal has minimum score one. Thus \(v_q(Y)=1\). This separates Theorem 11 from Proposition 12 even on free graphs. For \(q=2\), by contrast, \(A+A^T\le C\) and the Perron quadratic form gives \(2\rho\le n-1\).

### 8.2 A binary and a fractional transfer with the same long powers

Take \(G=I(2q+1,2)\) and \(m\ge2\). On the \(m^2\) ordered pairs let \(U_{(a,b),(c,d)}=1_{b=c}\), and put \(V=J_{m^2}/m\). Consider
\[
                    A=G\otimes U,\qquad M=G\otimes V .
\]
Here \(G\) also denotes its adjacency. Every two-step path in the pair shift has a uniquely specified middle state given its endpoints, hence \(U^2=J\). Also \(V^2=J\) and multiplication by either matrix on either side of \(J\) gives \(mJ\). Thus \(A^l=M^l\) for all \(l\ge2\). Both are primitive since sufficiently high powers of \(G\) are positive. At time one they have zero diagonal and **different supports**. Both are \(q\)-free, with equal Perron data (constant row and column sums \(2m\)), equal determinants, equal normalized transition powers from time two, and equal \(F_i\) at each corresponding vertex by (18). All entries are in \([0,1]\).

For the potential equal to the log of each positive entry, however, the pressures are
\[
        \mathcal P_A(\beta)=\log(2m),\qquad
        \mathcal P_M(\beta)=\log(2m^2)-\beta\log m .
\]
They meet at one with different derivatives. Entropies are \(\log(2m)\) and \(\log(2m^2)\), respectively. This example establishes nonidentifiability from vertex returns without any unbounded entries or periodicity.

### 8.3 What precisely detects a vertex shift?

For an irreducible nonnegative \(M\) of positive radius put \(A=1_{M>0}\), \(\lambda=\rho(M)\) and let \(P\) be its Perron stochastic normalization. These tests distinguish two levels of information.

* With the scale and transition law given, \(P\) is the Parry transition of its binary support at radius \(\lambda\) exactly when every allowed closed word of length \(l\) has \(P\)-product \(\lambda^{-l}\). Necessity telescopes. For sufficiency, integrate \(\log(\lambda P_{ij})\) along paths from a fixed root. Appending a common return proves path independence. Thus \(\lambda P_{ij}=v_j/v_i\) on arcs and stochasticity gives \(Av=\lambda v\). Equivalently \(M\) is positively diagonally similar to \(A\). A diagonal change of coordinates can preserve all these tests while altering entries.
* If \(0\le M\le1\), every positive edge belongs to a closed word, so unit product of the \(M\)-weights on every closed word forces all positive entries to be one. Equivalently, by (16),
\[
       \left.\frac{d}{d\beta}\log\rho\big((M_{ij}^{\,\beta})_{ij}\big)
             \right|_{\beta=1}
           =\sum_{M_{ij}>0}\pi_iP_{ij}\log M_{ij}\le0
\]
with equality precisely for binary \(M\). Zeros stay absent. Without the cap, cancellation of log weights is possible. Given the actual right Perron vector of \(M\), the direct test is \(\lambda P_{ij}v_i/v_j=1\) on each edge.

The property is unit transfer weight on every allowed one-step symbol transition, or equivalently the indicated closed-word test under the cap. A first-return *distribution* sums over words and can forget that information. The binary condition still does not imply the proposed spectral strengthening, by (30).

Finally, the [D13 and D16 records](../LEADS_LEDGER.md#L511) concern Pauli or fractional and half-diagonal Fredholm relaxations. Their trace and resolvent hypotheses differ from a nonnegative adjacency with zero short traces. For an entrywise nonnegative matrix, zero short traces already force the genuine support exclusion. With the unit cap one even has \(M\le A\), so every weighted upper bound on the binary support transfers to \(M\), as does every radius upper bound by Perron monotonicity. Those earlier records cannot serve as counterexamples to this statement.

## 9. What remains open and what was checked

The order conjecture at fixed \(q\) and weighted CH on **all** \(q\)-free graphs at that \(q\) are equivalent by the substitution argument in Theorem 7. The new channel formulation (27) preserves this target. A remaining problem is to construct its common-output pair for every \(P^w\) on every \(q\)-free support. For the random-time construction (28), a proof would have to pay for ambiguity of the elapsed time. The pressure approach that insists on preserving every stationary input is already refuted by §8.1. On the covering side (13) and (14) give sufficient tests. Theorem 7 prevents treating unrestricted parallel bundles as a solved extension of the simple-base case.

The [verifier](verify_astra_datg8.py) uses only Python integers and `fractions.Fraction`. It accepts no data files and uses no random choices. From the repository root run

~~~bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg8_directed_zeta_functions_and_dynamical_entropy_allq/verify_astra_datg8.py
~~~

| Finite check | Independent comparison |
|---|---|
| 15 tight intervals and 6 cycle substitutions | Newton determinants versus cyclic group-ring products averaged over primitive roots, or the closed polynomial in (8). Short primitive words are also counted directly up to rotation on a subset. |
| 3 unequal substitutions | Fraction-free Bareiss determinants on both sides of the cleared formula at \(N+1\) integer points for degree at most \(N\). The cell numerator is obtained by adding the all-ones matrix to the pencil and taking a determinant difference. |
| 4 nonabelian two-circuit covers | Full \(S_3\) lift determinant, three Artin blocks, rooted cofactor identity (20), first lifted length and sums of scores over fibers. |
| 158 nonempty identity-free subsets of \(S_3,D_8\) | First identity product versus first nonconstant determinant coefficient and the size bound up to that length. |
| 3 mixed \(D_8\) certificates and 3 gauge changes | All ten subgroups tested for each mixed example. In separate non-tight lifts, (15) and its incoming form are checked against actual rows and columns. |
| 5 cutoffs for the return tests | Every state of an irregular two-circuit chain and a root of each interval. Rational first-return functions versus killed propagation, Kac means, curvature, weighted windows versus set hits, and positive Cramer witnesses for strict pressure bounds on the irregular examples. |
| 5 entropy certificates | Off-diagonal support and equal output marginals. Clearing the probability denominators and exponentiating verifies the entropy gain \(\log q\) by rational products. |
| 4 transitive-cell examples and 3 binary–fractional pairs | Determinant signs at the proposed radius threshold, equal deleted polynomials, dual scores, and direct comparison of the second and third powers and determinant data. |

The requested command exited **0** with no warnings. A separately timed run of the same verifier recorded **15,940 KiB** peak resident memory and **2.54 s** wall time on this machine. No bytecode cache was created. The finite computations test formulas and examples. The quantified arguments, the asymptotics and the conditional construction in Theorem 7 rest on the proofs above.
