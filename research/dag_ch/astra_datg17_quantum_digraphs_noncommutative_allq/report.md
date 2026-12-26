# Quantum relations, directed girth and the Caccetta–Häggkvist game

**Directed Algebraic and Topological Graph Theory · Pillar 17 · All integers $q\ge2$**

## Abstract

A short word in a Kraus space can have zero trace while transporting positive mass. We use the trace of the superoperator to detect returns. With adjacency normalized by the orthogonal Choi projection, the density version of weighted Caccetta–Häggkvist (CH) fails at every cutoff. We classify all short-return-free extensions of a tight interval and show that every proper extension fails. A subspace form of the Moser boundary argument proves a sharp dimension bound. Under irreducible conjugation symmetry the largest game value at $n=qd+1$ is $1+(n-1)/n^2$.

For classical vertices quantum transitivity has the opposite consequence. Slicing a magic unitary gives positive root transport and proves both CH inequalities. Three strongly connected families distinguish ordinary transitivity, quantum transitivity, homogeneous coherent closure and root transport. We determine the quantum permutation algebra of intervals and their uniform substitutions, including tight twin-free graphs with noncommutative symmetry.

A directed conic program uses the Choi matrix of a composition and a Duan–Severini–Winter (DSW) budget on the Hilbert–Schmidt matrix of the input map. Its upper bound is the product of the game value and stabilized theta, attained under irreducible covariance. We give algebraic interval formulas, substitution laws and zero-error bounds, specifying when these determine capacity. Unrestricted classical CH remains open here.

## 1. What constitutes a return?

### The classical section

Graphs are finite and nonempty with tail rows $A_{ij}=[i\to j]$, out-neighbors $O(i)$ and in-neighbors $I(i)$. A positive closed walk of length at most $q$ contains a cycle of length at most $q$ by cutting at repetitions. Exclusion of these walks is $\mathrm{QFree}(q)$, in particular excluding loops and digons. With $M=I+qA$ and probability simplex $\Delta_n$ put
$$
 v_q(D)=\max_{w\in\Delta_n}\min_i(Mw)_i
       =\min_{p\in\Delta_n}\max_j(M^\top p)_j .
$$
The equality is finite minimax. The targets are
$$
 \min_i\left(w_i+q\sum_{j\in O(i)}w_j\right)\le\sum_j w_j\quad(w\ge0),
 \qquad n\ge1+q\min_i|O(i)|.
 \tag{1}
$$
The first means $v_q\le1$ by homogeneity and implies the second by uniform weights.

We use the negation of `hasDirectedCycleLe` and the contrapositive of `LiteralAllQCH` in [Core.lean](../../../LeanCH/DATG/Core.lean), equivalently the walk convention of [ProjectedSpectrumAndZeroDiag.lean](../../../LeanCH/DATG/ProjectedSpectrumAndZeroDiag.lean). The first assertion is `WeightedBinaryCH` in [OperadAndTightTwinEquiv.lean](../../../LeanCH/DATG/OperadAndTightTwinEquiv.lean). Core's `WeightedAllQCH` is a distinct strict soft-kernel predicate with zero diagonal and return lengths starting at three.

Throughout, $d$ in an interval $I(qd+1,d)$ is a positive integer. At fixed $q$ the **universal** assertions in (1) are equivalent. Perturb and clear a strict weighted violation to a positive integral vector $a$ with $Ma\ge(1+\sum_i a_i)\mathbf1$. For a positive integer $N$, substitute a cyclic interval $I(qNa_i+1,Na_i)$ at $i$, with steps $1,\ldots,Na_i$, using complete joins along arcs. Internal walks cannot wrap through time $q$. A mixed closed walk would project to a forbidden positive closed walk after deleting stays. The new order is $qN\sum_i a_i+n$ and all degrees are at least $N(1+\sum_i a_i)$. Take $qN>n$. This is the reduction of [Pillar 3, §1](../astra_datg3_quiver_path_algebra_nullstellensatz_modq_allq/report.md). We use its mod-$q$ invertibility again below.

### Relations and normalized adjacency

Use the ordinary trace $\operatorname{tr}$, Hilbert–Schmidt (HS) pairing $\operatorname{tr}(X^*Y)$ and vectorization $|X\rangle=\sum X_{ij}e_i\otimes\bar e_j$, output first. Write $|\Omega\rangle=|I\rangle$. In [Weaver's convention](https://arxiv.org/abs/1005.0354) a relation on a concretely represented algebra $\mathcal B$ is a bimodule over $\mathcal B'$. Closure is automatic here. We retain direction by imposing no adjoint closure. For $M_n$ on $\mathbb C^n$ this is any linear subspace $\mathcal V\subseteq M_n$. For $\mathcal B=\bigoplus_a M_{n_a}$ acting on $\bigoplus_a\mathbb C^{n_a}$ the commutant is spanned by block identities $P_a$, so the relation splits into rectangular spaces $\mathcal V_{ab}$. For the diagonal algebra this gives precisely $\mathcal V_D=\operatorname{span}\{E_{ij}:i\to j\}$. The same space can also be considered on a factor. The choice of vertex algebra matters for the reflexive completion.

A completely positive map has Kraus and Choi descriptions
$$
 \Phi(R)=\sum_s K_s R K_s^*,\qquad
 C_\Phi=\sum_{ij}\Phi(E_{ij})\otimes\bar E_{ij}
       =\sum_s |K_s\rangle\langle K_s|.
$$
Indeed $C_\Phi=(\Phi\otimes\mathrm{id})(|\Omega\rangle\langle\Omega|)$ is positive for CP maps. Factoring a positive Choi matrix and comparing blocks gives the converse. Its range, unvectorized, is the Kraus span. On a direct sum use separate Kraus operators in each rectangle, extended by zero. This pinches the input onto the block algebra. Every block CP map has this extension by treating its input-output blocks separately.

The **canonical** adjacency $\Phi_{\mathcal V}$ uses an HS-orthonormal basis of $\mathcal V$, equivalently $C_\Phi=P_{\mathcal V}$, the orthogonal projection in vectorized coordinates. Arbitrary positive Choi weights on this support are extra data. The classical lift sends $R$ to $\operatorname{diag}(A\,\operatorname{diag}R)$, where the inner diagonal is a vector. This adjacency need not preserve trace. No KMS weighting is used.

### The return dictionary

**Theorem 1.** Let $\mathcal V^k$ span products of $k$ letters of $\mathcal V$ for $k>0$. For any CP realization with that Kraus span,
$$
 \begin{aligned}
 I\perp\mathcal V^k
 &\ \Longleftrightarrow\ \operatorname{tr}(X_1\cdots X_k)=0\quad\text{for all } X_i\in\mathcal V\\
 &\ \Longleftrightarrow\ \operatorname{Tr}_{\rm sup}(\Phi^k)=0
 \ \Longleftrightarrow\ \langle\Omega|C_{\Phi^k}|\Omega\rangle=0
 \ \Longleftrightarrow\ C_{\Phi^k}|\Omega\rangle=0 .
 \end{aligned}                                                   \tag{2}
$$
Call this looplessness at $k=1$, and **NC-QFree$(q)$** through time $q$. On a bimodule one can replace $I$ by the entire commutant in the orthogonality test. On classical relations this is precisely $\mathrm{QFree}(q)$.

**Proof.** Composition concatenates Kraus operators. The matrix of $R\mapsto K R K^*$ on vectorized matrices is $K\otimes\bar K$, of trace $|\operatorname{tr}K|^2$. Both scalar tests sum the squared absolute traces of the Kraus words. Vanishing extends to all words by multilinearity. Positivity gives the kernel statement. Products remain bimodules so one may insert a commutant factor at the left. Products of classical units are zero unless endpoints match, in which case the endpoint unit remains. This identifies the exact-length walk relation and proves the claim. $\square$

**Strict distinctions.** The proposed $\langle I,\Phi^k(I)\rangle_{\rm HS}$ equals $\sum\|K_{s_1}\cdots K_{s_k}\|_{\rm HS}^2$. It vanishes precisely for $\mathcal V^k=0$. At time one it excludes even a single classical arc. The classical Schur test is $I\circ A^k=0$ for the nonnegative adjacency. More generally $\sum_i\langle E_{ii},\Phi^k(E_{ii})\rangle$ tests vanishing of every diagonal entry of every word in the chosen basis by the same squares argument. This implies (2), with equivalence on matrix-unit spaces. On a factor the clock $Z=\operatorname{diag}(1,\zeta,\ldots,\zeta^{n-1})$ for a primitive $n$th root and $n>q$ passes (2) on the line $\mathbb C Z$, yet all diagonal entries of its powers are nonzero. Fourier conjugation turns it into a shift, changing the diagonal test. Mere exclusion $I\notin\mathcal V^k$ is weaker still, as shown by the line through $\operatorname{diag}(1,2)$ for all $k$. Trace words and HS orthogonality to $I$ never separate.

## 2. A density game and its normalization

**Theorem 2.** Set $T=\mathrm{id}+q\Phi$ and let $\mathcal D_n=\{\rho\succeq0:\operatorname{tr}\rho=1\}$. Define
$$
 \begin{aligned}
 v_{\rm nc}(\Phi)
 &=\max_{\rho\in\mathcal D_n}\lambda_{\min}T(\rho)
 =\max\{t:\rho\in\mathcal D_n,\ T(\rho)\succeq tI\}\\
 &=\min_{\sigma\in\mathcal D_n}\lambda_{\max}T^*(\sigma)
 =\min\{s:\sigma\in\mathcal D_n,\ T^*(\sigma)\preceq sI\}.
 \end{aligned}                                                    \tag{3}
$$
Write $v_{\rm nc}(\mathcal V)$ for canonical adjacency. **NC-CH$(q)$** means $v_{\rm nc}\le1$. In particular the degree inequality is $1+q\lambda_{\min}\Phi(I)\le n$. For the classical lift (3) equals $v_q(D)$, including with coherent inputs.

**Proof.** The payoff is $\operatorname{tr}(\sigma T(\rho))=\operatorname{tr}[C_T(\sigma\otimes\bar\rho)]$, with $C_T=|\Omega\rangle\langle\Omega|+q C_\Phi$. Its minimum over $\sigma$ is the bottom eigenvalue, attained by a rank-one test. Bilinear minimax on compact convex sets gives the dual. Use $I/n$ for the degree implication. The smallest eigenvalue is at most the smallest diagonal entry, and diagonal inputs attain that bound for classical adjacency. For block relations pinching onto the block algebra preserves the adjacency output and cannot decrease the bottom eigenvalue by unitality and positivity. Thus the block and ambient games agree. $\square$

Here $T^*$ is the HS adjoint. Choi domination implies game domination by positivity of the difference map. For $\Phi(I)=\Phi^*(I)=rI$, both uniform strategies give $v_{\rm nc}=(1+qr)/n$. For a canonical projection in this case, $r=\dim\mathcal V/n$ by tracing. Here the spectral radius equals $r$, since $\|\Phi\|_{\infty\to\infty}=\|\Phi(I)\|$ by writing the map as a row of Kraus operators times a block diagonal input times the adjoint row. The same proof at all matrix levels gives its completely bounded norm. In general $\lambda_{\min}\Phi(I)$ lies below or at the spectral radius by iterating the order inequality on $I$, and the radius is at most the norm. Scalar spectra lose information. The two orientations of an $s$-leaf star have nilpotent adjacency and identical Choi projection spectra, with values $1/s$ outward and $1$ inward. Use uniform leaves in both roles outward and the center inward.

For a clock of order $n=q+1$ the maps $c\,Z(\cdot) Z^*$ have value $(1+qc)/n$. Thus arbitrary scaling can cross the threshold on a single support. The counterexamples below retain the projection normalization. On the positive side, if $\mathcal V$ is simultaneously strictly upper triangular in an orthonormal basis then $T^*(E_{nn})=E_{nn}$ for all Kraus weights. All dominated maps $0\preceq C_\Phi\preceq P_{\mathcal V}$ inherit NC-CH from a canonical space satisfying it. This includes arbitrary subspaces supported on the classical graphs of §4, with or without a matrix-unit basis.

## 3. A sharp dimension theorem and the failure of the vertex bound

The canonical Choi projection fixes the scale of the game. Even at this scale, a quantum relation can contain more directions than a tight classical relation. We first control this increase by a dimension argument. Its ambient dimension is that of the **algebra**. This distinction will account for the exact gap in the game.

### 3.1. Matrix subspaces and a nilpotent obstruction

Work in any unital complex matrix subalgebra $\mathcal A\subseteq M_n$ of dimension $N$. For subspaces, juxtaposition denotes the span of products. In this subsection write
$$
 L^\circ=\{a\in\mathcal A:\operatorname{tr}(ax)=0\ \text{for all }x\in L\}
$$
for the annihilator under the **bilinear** trace pairing. We will not require this pairing to be nondegenerate. Fix an NC-$q$-free $\mathcal V\subseteq\mathcal A$ of dimension $m$, and put
$$
 S=\mathbb C I+\mathcal V,\qquad
 b(L)=\dim SL-\dim L,\qquad
 \kappa=\min_{I\in L\subseteq\mathcal V^\circ} b(L).
$$
These are linear versions of the boundary and rooted minimum in Pillar 2. For background on product spaces in algebras see [Beck and Lecouvey, *Additive combinatorics methods in associative algebras*](https://doi.org/10.5802/cml.34). The argument below includes the case of singular right multipliers.

**Theorem 3.1 (growth or a nilpotent subalgebra).** There is a unique least minimizing space $K$ under inclusion. The subspace
$$
 R=\mathcal V\cap K\cap(\mathcal V K)^\circ
$$
satisfies
$$
 \dim R\ge m-\kappa,\qquad
 K R\subseteq K,\qquad
 \dim S^j-\dim S^{j-1}\ge\kappa\quad(1\le j\le q).
$$
The nonunital algebra generated by $R$ is nilpotent. In particular $1+q(m-\dim R)\le N$. If $\mathcal V$ contains no nonzero nilpotent matrix, or if some group of unitaries normalizing $\mathcal A$ and $\mathcal V$ by conjugation acts irreducibly on $\mathbb C^n$, then
$$
                 \dim S^j\ge 1+jm\quad(0\le j\le q),\qquad qm\le N-1.
$$

**Proof.** Submodularity of $b$ follows from $S(L+H)=SL+SH$ and $S(L\cap H)\subseteq SL\cap SH$. The admissible spaces are closed under sums and intersections. The space $\mathbb C I$ is admissible, so $\kappa\le m$. Intersecting any two minimizers gives a minimizer, which proves the assertion about $K$ by choosing a minimizer of least dimension. Every $S^{j-1}$ for $1\le j\le q$ is admissible, since multiplying on the left by a letter of $\mathcal V$ gives sums of words of lengths $1$ through $j$. This proves the growth estimate with $\kappa$, with $S^0=\mathbb C I$.

Pair $SK$ with $\mathcal V$ by trace. The left kernel contains $K+\mathcal V$ by admissibility and the length-two condition. The right kernel is $\mathcal V\cap(\mathcal V K)^\circ$, because $SK=K+\mathcal V K$. Writing $t=\dim(K\cap\mathcal V)$, the rank is at most $\kappa-m+t$. Restriction of the right argument to $K\cap\mathcal V$ thus gives $\dim R\ge t-(\kappa-m+t)$.

Fix $a\in R$. Cyclicity gives $Ka\subseteq\mathcal V^\circ$. Put
$$
 L=K\cap Ka,\quad H=\{x\in K:xa\in L\},\quad F=\{x\in\mathcal A:xa=0\}.
$$
Both $K+Ka$ and $H$ are admissible, the latter because $a\in K$. We have $L=Ha$, $H\cap F=K\cap F$ and $SH\subseteq SK$. Rank-nullity gives
$$
 \begin{aligned}
 b(L)&=b(H)-\dim(SH\cap F)+\dim(H\cap F)\\
     &\ge\kappa-\dim(SK\cap F)+\dim(K\cap F)=b(Ka).
 \end{aligned}
$$
Submodularity gives $b(L)+b(K+Ka)\le\kappa+b(Ka)$, forcing equality throughout. In particular $b(H)=\kappa$, so $H=K$ and $Ka\subseteq K$.

Every positive word in $R$ now lies in $K$ and has trace zero, by splitting off its first letter and using $I\in K$. Thus each element of the algebra $\mathcal N$ spanned by positive words has all positive power traces zero. Newton identities and Cayley–Hamilton make each such element nilpotent. Here is the simultaneous argument. Choose $u\ne0$ minimizing $\dim\mathcal N u$. If $0\ne v\in\mathcal N u$, then $\mathcal N v\subseteq\mathcal N u$ forces equality by minimality. This would give $v=Bv$ for some nilpotent $B\in\mathcal N$. Thus there is a nonzero common kernel. Applying the same argument on successive quotients gives a flag on which the algebra acts strictly triangularly, hence $\mathcal N^n=0$.

Uniqueness of $K$ makes $K,R,\mathcal N$ invariant under the stated conjugations. Their effect on $\mathcal N$ leaves its common kernel invariant, so irreducibility forces $\mathcal N=0$. The hypothesis excluding nonzero nilpotents in $\mathcal V$ also gives $R=0$ directly. In either case $\kappa=m$. $\square$

The obstruction can be large. For $\mathcal V$ the full strictly upper triangular space, all positive words are traceless, $K=S$ since $S$ is an algebra and every zero-boundary admissible space contains $S$, and $R=\mathcal V$. In this example the canonical game has value $1$ by the last-coordinate strategy for both players. Dimension alone does not evaluate an irregular game.

**Corollary 3.2 (irreducible conjugation symmetry).** In $M_n$ with the irreducibility hypothesis of Theorem 3.1, the canonical map satisfies
$$
 \Phi(I)=\Phi^*(I)=\frac mn I,\qquad
 v_{\rm nc}=\frac1n+\frac{qm}{n^2}\le 1+\frac{n-1}{n^2}.
$$
Thus NC-CH holds exactly for $qm\le n(n-1)$. Replacing the coefficient of the identity map in the score by $1/n$ gives an unconditional bound of $1$ in this symmetry class.

**Proof.** Conjugation carries any orthonormal Kraus basis to another such basis. Both displayed images of $I$ commute with the group. Their eigenspaces are invariant, so each is scalar, and each trace is $m$. The density $I/n$ equalizes both sides of the game. Apply $qm\le n^2-1$. $\square$

### 3.2. Weyl relations and exact saturation

Write $\omega=\exp(2\pi i/n)$, $Xe_j=e_{j-1}$ and $Ze_j=\omega^j e_j$ on $\mathbb Z_n$. For $W_{ab}=X^a Z^b$ one has
$$
 W_{ab} W_{ce}=\omega^{-bc} W_{a+c,b+e},\qquad
 \operatorname{tr}W_{ab}=n[ (a,b)=(0,0)].
$$
The trace formula uses the vanishing diagonal of a nontrivial shift and the geometric sum for a clock. Thus $W_{ab}/\sqrt n$ form an orthonormal basis. For $E\subseteq\mathbb Z_n^2$ let $\mathcal V_E$ be the span of the corresponding Weyl operators. Every word is a nonzero phase times the operator at its label sum. Consequently
$$
 \mathrm{NC\text{-}QFree}(q)\iff 0\notin kE\quad(1\le k\le q),
$$
where $kE$ allows repetitions. This is also classical $q$-freeness of the translation graph on the $n^2$ labels. The subgroup generated by $X,Z$ preserves every such space under conjugation and acts irreducibly, since a $Z$-invariant subspace is spanned by coordinate vectors and $X$ cycles them. Corollary 3.2 applies with $m=|E|$. More explicitly,
$$
 \Phi(W_{ce})=\frac1n\sum_{(a,b)\in E}\omega^{ae-bc}W_{ce}.
$$
In particular the map is normal in Hilbert–Schmidt space and has spectral radius $m/n$. Phase factors never cancel a forbidden **word** in this basis.

**Counterexample 3.3 (sharp for every cutoff).** Let $n=qd+1$, $d\ge1$, and choose
$$
 E=(\{1,\ldots,d\}\times\mathbb Z_n)
       \ \cup\ (\{0\}\times\{1,\ldots,d\}).
$$
A sum of at most $q$ labels with a positive first coordinate has first-coordinate sum in $[1,qd]$. If all first coordinates vanish, the second-coordinate sum lies in this range. Hence the relation is NC-$q$-free. In fact $S^j$ has the labels $\{1,\ldots,jd\}\times\mathbb Z_n$ and $\{0\}\times\{0,\ldots,jd\}$ through time $q$, since any integer from $1$ to $jd$ is a sum of at most $j$ steps of size $1$ to $d$. Every dimension increment is $d(n+1)$. Therefore
$$
 m=d(n+1)=\frac{n^2-1}{q},\qquad
 v_{\rm nc}=1+\frac{n-1}{n^2}>1.
$$
Both $X$ and $Z$ belong to the relation and do not commute. The relation cannot even be unitarily conjugate to a classical matrix-unit relation, since its scalar $\Phi(I)$ has nonintegral eigenvalue $d+d/n$, whereas classical outdegrees are integers. The bound in Corollary 3.2 and its reduced diagonal coefficient are sharp on these orders. In contrast, the same Weyl construction with only the positive first-coordinate strip has $v_{\rm nc}=1$. The extra diagonal directions are decisive.

### 3.3. All extensions of a tight interval

A classical $q$-free digraph is **arc-maximal** if no missing arc can be inserted while retaining $q$-freeness. Denote its matrix-unit space by $\mathcal V_D$.

**Theorem 3.4 (extension classification).** For an arc-maximal $D$, all NC-$q$-free subspaces of $M_n$ containing $\mathcal V_D$ are precisely the orthogonal sums
$$
 \mathcal V_D\oplus\operatorname{diag} W,\qquad
 W\le\mathbb C^n,\qquad
 \sum_i w_i^k=0\quad(w\in W,\ 1\le k\le q).
$$
They satisfy $q\dim W\le n-1$. For $D=I(qd+1,d)$ the maximum dimension of the whole extension is $(n^2-1)/q$.

**Proof.** For any missing pair $i\ne j$, inserting $i\to j$ would close a path from $j$ to $i$ of length at most $q-1$. Its matrix-unit product is $E_{ji}$. Thus $\operatorname{tr}(Y E_{ji})=Y_{ij}=0$ for every $Y$ in the extension. Subtracting its arc entries leaves a diagonal in the extension. On diagonals the stated power sums imply all mixed trace identities by taking the coefficient of $t_1\cdots t_k$ after substitution $w=\sum t_j w^{(j)}$ and dividing by $k!$. A word with at least one arc has zero trace because deleting diagonal factors from any nonzero closed term would give a positive short closed walk in $D$. This proves both directions. Apply Theorem 3.1 inside the diagonal algebra, of dimension $n$ and without nonzero nilpotents.

For the interval, every missing nonzero step $s>d$ has reverse distance at most $q-1$ because $1\le n-s\le(q-1)d$. Thus the bound gives at most $nd+d$ directions. For each fixed positive step $a\le d$, the operators $X^a Z^b$ for all $b$ span all matrix units on that step by Fourier inversion. Counterexample 3.3 is exactly an extension by $Z,\ldots,Z^d$ and attains the bound. $\square$

The corresponding game has an elementary description. Put $h_i=\|P_W e_i\|^2$ for the orthogonal projection onto $W$. The diagonal of $T(\rho)$ is $(M+q\operatorname{diag}h)\operatorname{diag}(\rho)$, where $M=I+qA$ and here $\operatorname{diag}(\rho)$ extracts the diagonal vector. This follows by summing the squared moduli of the entries of an orthonormal basis of $W$. The least eigenvalue is at most the least diagonal entry, and diagonal states give equality in that comparison. Thus the value is exactly the classical matrix game for this modified matrix.

**Lemma 3.5 (strict increase at a faithful equalizer).** Suppose $T$ is invertible and $T(x)=T^*(y)=I$ for positive definite densities $x,y$. For every nonzero CP map $\Psi$, the score $T+\Psi$ has value strictly above $1$.

**Proof.** Set $F=\Psi(x)\ne0$, $a=1/\operatorname{tr}(yF)>0$ and $H=T^{-1}(I-aF)$. The inverse preserves Hermiticity and $\operatorname{tr}H=\operatorname{tr}(yT(H))=0$. Choose $\epsilon>0$ small enough that $x+\epsilon H\succeq x/2$ and $\epsilon a\le1/2$. Then
$$
 (T+\Psi)(x+\epsilon H)
   \succeq (1+\epsilon)I+(1/2-\epsilon a)F.
$$
This proves the assertion with a density witness. $\square$

**Corollary 3.6 (exact threshold).** For every $I(qd+1,d)$, the only NC-$q$-free extension satisfying canonical NC-CH is the original matrix-unit space. More generally the strict increase holds for every proper extension of any classical base with positive probability equalizers $Mx=M^\top y=\mathbf1$.

**Proof.** The classical score acts by $M$ on diagonals and by the identity on off-diagonal matrices. The integer determinant of $M$ is $1\pmod q$, so the score is invertible, as in Pillar 3. The equalizers give faithful diagonal densities, uniform for the interval. Extending the orthonormal Kraus basis adds a nonzero CP map to the score, so Lemma 3.5 applies. $\square$

For a localized example, take any $q+1$ coordinates, place the $q+1$ distinct $(q+1)$st roots of unity on them once each, and put zero elsewhere. Their span as a single vector $w$ gives $W=\mathbb Cw$ in Theorem 3.4. Here $h$ equals $1/(q+1)$ on the selected coordinates and zero elsewhere. For $d>1$, $\Phi(I)$ is nonscalar, so this relation is outside the unitary conjugates of Weyl supports. Its nonintegral diagonal degrees exclude conjugacy to a classical digraph as well. On this localized example with $d>1$ the smallest eigenvalue of $\Phi(I)$ is still $d$. Thus the degree inequality holds with equality while the density game fails. The distinction already occurs for a single new Kraus direction.

### 3.4 A spectral test fails in both directions of attachment

**Counterexample 3.7.** For every $q\ge2$ and $n=qd+1$, two canonical NC-$q$-free relations on $M_{n+1}$ have the same Choi spectrum and the same superoperator characteristic polynomial, but values $1+(n-1)/n^2$ and $1$. In both cases even the inequality
$$
             1+q\,r(\Phi)<n+1
$$
holds, with $r$ the spectral radius. Thus a spectral-radius upper bound of the literal form does not suffice for the density inequality.

**Proof.** Embed the Weyl relation of 3.3 as the first block. Add either all $E_{n+1,i}$ (a source) or all $E_{i,n+1}$ (a sink), $1\le i\le n$. No closed word can use a cross letter, by block triangularity. Each Choi matrix is a projection of rank $d(n+1)+n$. On diagonal blocks the adjacency is respectively
$$
 (R,t)\longmapsto(\Phi_E(R),\operatorname{tr}R),
 \qquad (R,t)\longmapsto(\Phi_E(R)+tI_n,0).
$$
Both kill the off-diagonal blocks. Thus the same old characteristic polynomial gains the factor $z^{2n+1}$. In particular $qr(\Phi)=(n^2-1)/n<n$. Write $b=1+(n-1)/n^2$. For the source use the old uniform density, extended by zero, for both players. The primal gives block scores $bI_n,q$, and the dual $bI_n,0$. Since $q>b$ the value is $b$. For the sink the point density on the new vertex gives primal scores $qI_n,1$ and dual scores $0,1$. This proves both claims. $\square$

## 4. Quantum symmetries of classical vertices

We use the [adjacency-commutation convention of Banica, compared with Bichon's by Schmidt and Weber](https://arxiv.org/abs/1706.08833). The universal unital $C^*$-algebra $C(\operatorname{QAut}(D))$ is generated by projections $u_{ij}$ orthogonal and summing to one along every row and column (a **magic unitary** $U$), with $AU=UA$. Taking adjoints and using unitarity gives $A^*U=UA^*$. Bichon's additional edge commutations give a quotient. Positive transfer works for either convention. Our exact algebra computations and quantum witnesses use the former. Classical permutations act by scalar solutions. Say the quantum action is transitive if every $u_{ij}\ne0$.

**Theorem 4 (CP root transport).** The following two conditions are equivalent for a classical adjacency $A$.

* For every $x,y$ there is a doubly stochastic $L$ with $L_{yx}=1$ commuting with $A,A^\top$.
* For each such pair there is a unital trace-preserving CP map $\Lambda$ on $M_n$ carrying $E_{xx}$ to $E_{yy}$ and commuting with $\Phi_D,\Phi_D^*$.

Either condition follows from homogeneous coherent closure, in particular from quantum transitivity. On a $q$-free graph either gives a common in- and outdegree $d$, and at every root $x$
$$
 |B_j(x)\setminus B_{j-1}(x)|\ge d \quad(1\le j\le q),\qquad
 v_{\rm nc}(\mathcal V_D)=v_q(D)=\frac{1+qd}{n}\le1,              \tag{4}
$$
where $B_j(x)$ consists of vertices reachable within $j$ steps.

**Proof of the reductions.** Compress $\Lambda$ to diagonals, $L_{ij}=\operatorname{tr}(E_{ii}\Lambda(E_{jj}))$. The three conditions on $L$ follow by positivity, the two normalizations and the fact that $\Phi_D$ factors through the diagonal. Conversely the Kraus operators $\sqrt{L_{ij}}E_{ij}$ realize the requisite channel, killing off-diagonal inputs. The linear commutant of the two superoperators is a unital $*$-algebra. Its bistochastic CP part is closed under composition and convex combinations. The root condition concerns this convex part.

For $u_{yx}\ne0$, take a state $\varphi$ with $\varphi(u_{yx})=1$, for example a unit vector in the range of that projection in a faithful representation. Then $L=(\varphi(u_{ij}))$ works. Even a family of different magic solutions covering the ordered pairs suffices. Mere existence of one unrooted CP intertwiner has no force since the identity works on every graph. A strictly positive commuting stochastic matrix is also weaker than the rooted hypothesis. $J/n$ works on every doubly regular graph, including the disjoint union of directed cycles of lengths $q+1,q+2$. There a root cannot move across components by such a pinned matrix, since the distinct cycle lengths are detected by the return at $q+1$ (commute with $A^{q+1}$ and inspect entry $(y,x)$).

For clarity, a coherent algebra is spanned by indicator matrices partitioning ordered pairs, closed under matrix products and transpose, with the diagonal a union of classes. Homogeneity means that the diagonal is one class. The smallest such algebra containing $A$ is its coherent closure. The scalar commutant of $U$ is such an algebra. Indeed
$$
 BU=UB\quad\Longleftrightarrow\quad
 (B_{ij}-B_{ab})u_{ia}u_{jb}=0\quad\text{for all }i,j,a,b .
$$
Multiply the $(i,b)$ entry on both sides by the two projections on the left and right respectively, or sum back over $a,j$. Thus the entries of commuting matrices are precisely functions on ordered pairs constant on the equivalence classes generated by $(i,j)\sim(a,b)$ when $u_{ia}u_{jb}\ne0$. Products of matrices stay in the commutant, $I,J$ belong, and taking complex conjugates of scalar entries and adjoints gives transpose closure. Under transitivity the diagonal is a single class. This is the orbital mechanism of [Lupini, Mančinska and Roberson](https://arxiv.org/abs/1712.01820).

If $A$ belongs to any homogeneous coherent algebra with basis $R_i$, use root cells $R_i(x)=\{u:(R_i)_{xu}=1\}$. Their sizes are the diagonal entries of $R_iR_i^\top$. Counts from $u\in R_i(x)$ into $R_j(x)$ are $(R_j A^\top)_{xu}$, and reverse counts are $(R_j A)_{xu}$. They are independent of the root and the vertex within that cell. Corresponding cells therefore have equal sizes and identical quotient counts in each direction. Sending each row uniformly to its matching cell commutes with both adjacencies by counting edges in each block, and matches singleton roots.

**Proof of the boundary estimate.** We detail the argument from [Pillar 2, Theorem 3](../astra_datg2_nonnormal_operator_resolvent_lovasz_allq/report.md), since averaging without the root constraint would invalidate this step. First a pinned $L$ always yields matching partitions as above. In two copies distinguish the respective roots and refine labels simultaneously by old label and the in- and out-counts of every old label until stable. Positive entries of $L$ connect equal labels initially. If they do so now, corresponding indicator vectors $a,b$ satisfy $Lb=a,L^\top a=b$. Both commutations give $LAb=Aa,L^\top Aa=Ab$. Both $L,L^\top$ contract the Euclidean norm by rowwise Jensen and the column sums. Thus equality holds and all entries of $Ab$ on a positive row support agree with the corresponding entry of $Aa$. Repeat for $A^\top$. This proves the refinement assertion, and double stochasticity matches all cell sizes. Root counts in particular give regularity in each direction, with the degrees equal by edge count.

Replace $L$ by matching-cell averages. For every arc $i\to j$, the row laws $L_{i,*},L_{j,*}$ have a coupling supported on arcs, namely the uniform edge law in the corresponding nonempty biregular block. Write $\Gamma S=S\cup O(S)$, $\partial S=\Gamma S\setminus S$. Minimize $|\partial S|$ over sets containing $x$ and avoiding $I(x)$, obtaining $\kappa_x$ and least minimizer $K_x$. Existence of the latter follows from submodularity, since $\Gamma$ preserves unions and sends intersections into intersections. With $L_{yx}=1$, put $f=L\mathbf1_{K_x}$ and $g=L\mathbf1_{\Gamma K_x}$. Then $f\le g$, $f_y=1$, $f=0$ on $I(y)$, and $f_i\le g_j$ on arcs by coupling. Consequently $S_t=\{f\ge t\}$ for $0<t\le1$ is admissible at $y$ with $\Gamma S_t\subseteq\{g\ge t\}$. Integrating,
$$
 \kappa_y\le\int_0^1|\partial S_t|\,dt\le\sum_i(g_i-f_i)=\kappa_x.
$$
Reverse the roots. Almost every level therefore minimizes and $|K_y|\le\int_0^1|S_t|\,dt=|K_x|$. All kernels have equal size.

If $x\to y$ and $y\in K_x$, then $x\notin K_y$. If $K_y$ avoided $I(x)$, its union with $K_x$ would be admissible at $x$ and the intersection at $y$. Submodularity would force both to minimize, yielding $K_y\subsetneq K_x$, impossible. Thus $x\in\partial K_y$. At $y$ such charged tails are disjoint from $O(y)\setminus K_y$ by orientation. Summing gives $\sum_y\kappa_y\ge\sum_y |O(y)|$ since the charges count all internal outgoing arcs at their original roots. Singletons give the reverse pointwise inequalities. Finally $B_{j-1}(x)$ avoids $I(x)$ for $j\le q$, proving the shell estimate. Sum the shells and use both uniform strategies. $\square$

## 5. Three strict separations on strongly connected digraphs

**Theorem 5.1.** For every $q\ge2$, even among strongly connected `QFree q` digraphs, both implications
$$
\text{classically vertex-transitive}\ \Longrightarrow\ \text{quantum vertex-transitive}\ \Longrightarrow\ \text{homogeneous coherent closure}
$$
are strict. The orders of the respective witnesses are $48(3q+1)$ and $32(3q+1)$. Quantum transitivity here uses the magic unitary commuting with adjacency. All the positive quantum witnesses below admit finite-dimensional representations.

### A directed construction retaining the original adjacency

Let $X$ be a symmetric loopless $r$-regular adjacency matrix of order $N$ with $r>1$. Write $S$ for the forward cyclic adjacency on $L=3q+1$ layers and set
$$
D_q(X)= S\otimes I_N + S^2\otimes X + S^3\otimes J_N.
$$
The layer displacement of any walk of length $1$ through $q$ lies between $1$ and $3q$. The full joins of step three alone give strong connectivity since $\gcd(3,L)=1$. The in- and outdegrees are $N+r+1$.

The numbers of common targets of the two endpoints of an arc of types one, two and three are respectively $r,1,0$. Indeed, for an arc from $(i,x)$ to $(i+1,x)$, the overlap in layer $i+2$ is empty by looplessness and the overlap in layer $i+3$ has size $r$. At displacement two only a singleton overlaps, and at displacement three the target layers are disjoint. The indicated layers do not alias, since $L\ge7$.

Consequently any magic unitary $U$ commuting with $D=D_q(X)$ commutes separately with all three summands. To see this, $U$ commutes with $DD^*$ and its entrywise level indicators, and one intersects the latter with $D$. Here is the elementary rule behind this operation. For any scalar matrix $M$, $MU=UM$ implies
$$
(M_{ij}-M_{ab})u_{ia}u_{jb}=0
$$
by multiplying the $(i,b)$ equation on the left by $u_{ia}$ and on the right by $u_{jb}$. Summing over $a,j$ gives the converse, so joint level sets are preserved. Multiplying the second summand by the inverse square of the first recovers $I_L\otimes X$. This works for permutation matrices as well. Conversely, every magic symmetry of $X$ lifts by using the same matrix in all layers, and ordinary layer rotations act transitively on layers. Homogeneous coherent algebras lift by tensoring with the span of the powers of $S$, since the product partition has a single diagonal class.

### Quantum transitivity without classical transitivity

We give the underlying magic-square argument in full. The undirected construction comes from the [binary constraint game reduction of Atserias et al.](https://arxiv.org/abs/1611.09837) and the [quantum orbit construction of Lupini, Mančinska and Roberson](https://arxiv.org/abs/1712.01820).

Think of the nine cells of a square as the edges of $K_{3,3}$, with the six rows and columns as its vertices, called contexts. For context signs $b_v\in\{\pm1\}$ form a graph $X_b$ with vertices $(v,a)$, where $a$ assigns signs to the three incident cells and $\prod_{e\ni v}a_e=b_v$. Join two assignments if they disagree on a shared cell. The four vertices in one context form a clique. Each vertex has two neighbors in each of the three opposite contexts, so $N_b=24$ and $r=9$. The cliques and the edges between incident contexts give connectivity.

Take $X_+$ with every sign positive, and $X_-$ with the last column sign negative and all others positive. An independent six-set must choose one vertex per context and is equivalent to a global satisfying assignment. One exists for $X_+$, whereas multiplying all six signs precludes one for $X_-$. Thus the two connected components of $X=X_+\sqcup X_-$ are nonisomorphic.

Each component is classically vertex-transitive. Choose a symmetry of $K_{3,3}$ sending a specified context to another. To correct the permuted signs $b'$ back to $b$, multiply assignments by edge signs with incident products $b_v b'_v$. Such signs exist since the prescribed products multiply to $+1$. Set off-tree signs to $+1$ and solve from the leaves toward the root of a spanning tree, where the last equation is automatic. To adjust a resulting assignment at the target context one needs to flip zero or two edges there. Any two incident edges extend to a four-cycle. Changing the signs around that cycle preserves all context products. These operations preserve disagreement and prove transitivity even for $X_-$.

Let $F=\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)$ and $Z=\operatorname{diag}(1,-1)$. Put the following real symmetric involutions $O_e$ in the cells, writing juxtaposed factors separated by $\otimes$ for tensor products.
$$
\begin{pmatrix}
F\otimes I & I\otimes F & F\otimes F\\
I\otimes Z & Z\otimes I & Z\otimes Z\\
F\otimes Z & Z\otimes F & -FZ\otimes FZ
\end{pmatrix}.
$$
Since $FZ=-ZF$, each context consists of commuting matrices whose product is its prescribed sign in $X_-$ times $I_4$. Index rows by $X_+$ and columns by $X_-$. Put
$$
P_{(v,a),(w,c)}=\begin{cases}
\displaystyle\prod_{e\ni v}\frac{I_4+a_e c_e O_e}{2}, &v=w,\\
0,&v\ne w.
\end{cases}
$$
For either fixed assignment, the joint spectral projections run through every possible sign pattern with the required product. The other patterns vanish by the product identity. Hence the entries are projections, orthogonal and summing to $I_4$ in every row and column. A discrepancy in adjacency between a pair of row labels and the corresponding column labels forces opposite eigenvalues on a shared observable. The two projections then multiply to zero, even when the other observables in their contexts fail to commute. By the level-set rule, in its rectangular indexing, $X_+P=PX_-$. Therefore
$\left(\begin{smallmatrix}0&P\\P^\top&0\end{smallmatrix}\right)$
is a magic symmetry of $X$. Its nonzero entries between components, composed on both sides with the ordinary component symmetries, connect any specified pair of vertices from different components. The lift is quantum vertex-transitive. An ordinary automorphism would preserve $I_L\otimes X$ and hence the two isomorphism types of its connected components. This rules out classical transitivity.

### Homogeneous coherent closure without quantum transitivity

Use $X=R\sqcup T$ with both graphs on $\mathbb Z_4^2$. In $R$ two different cells are adjacent in a common row or column. In $T$ the steps are
$\{\pm(1,0),\pm(0,1),\pm(1,1)\}$. Write $K=I_2\otimes J_{16}$. Then
$$
X^2=4I+2K,\qquad XK=KX=6K,\qquad K^2=16K.
$$
For $R$, any two different cells have two common neighbors. For $T$, the ordered differences of distinct steps hit each nonzero element twice. Indeed, with $a=(1,0), b=(0,1), c=a+b$, the opposite pairs give $2a,2b,2c$ twice each. The other pairs give the six sign pairs $\pm(a-b),\pm c,\pm b,\pm(a+c),\pm a,\pm(b+c)$ twice each. Thus $I,X,K-I-X,J-K$ give the disjoint relation basis of a homogeneous coherent algebra. Regularity supplies the products with $J$.

For completeness, a rooted four-clique count detects the quantum obstruction directly. This is the planar $K_4$ instance of [Mančinska and Roberson's planar homomorphism criterion](https://arxiv.org/abs/1910.06958). Let $B$ be any symmetric loopless adjacency commuting with a magic unitary $U$. Define $\eta(1)=\sum_i e_i$, $\Delta e_i=e_i\otimes e_i$, $m=\Delta^*$ and $\Delta_3=(\Delta\otimes I)\Delta$. These maps intertwine the corresponding ordered tensor powers of $U$. Indeed the fixed-vector identity is the row sum and the copy and merge identities are column and row orthogonality respectively. The tensor power has coefficients $u_{i_1j_1}\cdots u_{i_kj_k}$ in the displayed order. Composition and juxtaposition of scalar intertwiners preserve this property by matrix multiplication. The operator
$$
H=(I\otimes m)(I\otimes B\otimes I)(\Delta\otimes I)
$$
multiplies $e_b\otimes e_c$ by $B_{cb}$. Thus the vector
$$
\Delta_3^* B^{\otimes3}(I\otimes H)(I\otimes B\otimes B)\Delta_3\eta(1)
$$
is fixed by $U$. Its $i$-th entry is
$\sum_{a,b,c} B_{ia}B_{ib}B_{ic}B_{ab}B_{ac}B_{bc}$, the number of ordered triangles in the neighborhood of $i$. A fixed scalar vector $f$ satisfies $(f_i-f_j)u_{ij}=0$ by row orthogonality.

Apply this to $B=I_L\otimes X$, recovered above. Each rook neighborhood is two disjoint triangles, giving $12$. In $T$ the neighborhood of zero is the induced six-cycle in order $a,c,b,-a,-c,-b$ and translation gives count zero throughout. Consequently the lift has no quantum orbit crossing between the two types. This finishes both separations. $\square$

### Root transport without homogeneous coherent closure

**Theorem 5.2.** For every $q\ge2$ there is a strongly connected `QFree q` digraph on $192(3q+1)$ vertices with Pillar 2 root transport and inhomogeneous coherent closure.

*Proof.* We first construct a symmetric $40$-regular matrix $X$ of order $192$. Take two separate systems of six sites each. In the first color the edges of a six-cycle blue, in the second color the edges of two disjoint triangles blue. Within each system color the remaining pairs red. At each site number its incident blue edges by $1,2$ and its red edges by $3,4,5$, in arbitrary local orders.

Replace each site by $M=16$ labels $(a,b)\in\mathbb F_2^2\times\mathbb F_2^2$. The five local coordinates are
$$
a,\quad b,\quad (a+b)_1,\quad (a+b)_2,\quad (a+b)_1+(a+b)_2.
$$
They are uniform and pairwise independent under the uniform label law. Indeed $a,b,a+b$ are pairwise independent and the three nonzero linear forms on $\mathbb F_2^2$ are pairwise independent. For a pair of sites, read at either end the coordinate numbered by that edge. Across a red edge join labels with equal bits. Across a blue edge identify the two-bit words with $0,1,2,3$ by binary expansion and join symbols $s,t$ if $s+t\bmod4\in\{0,1\}$. No other pairs are joined. Each test accepts half the labels at the opposite site, giving degree $5M/2$.

Fix any root. Partition its own site into singletons. Partition each of the five other sites of its system by the coordinate facing the root site, and put the entire other system in one cell. This partition is equitable. Counts between the singletons and the five sites are given by the displayed coordinate tests. Between different sites away from the root in its system, the number of neighbors in each target cell is half that cell's size by pairwise independence. There are no edges within a site, and the other system is regular.

These rooted partitions have the same sizes and quotient counts with corresponding roots matched. Match the five sites by their edge numbers at the root site. Send its singleton labels to the new ones by bitwise translation taking one root to the other. Each red coordinate changes by a constant bit, which is also applied to the opposite cells. On each blue coordinate the translation is $s\mapsto\epsilon s+c$ modulo four, $\epsilon=\pm1$, as seen from the four possible bitwise translations. Relabel the opposite cells by $t\mapsto\epsilon t-c+(1-\epsilon)/2$. This preserves the blue test, since the sum stays fixed or changes to one minus itself. Thus averaging uniformly on matching cells gives a doubly stochastic intertwiner sending any specified root to any other. Tensoring this intertwiner with a layer rotation works for $D_q(X)$ and its transpose, since it also commutes with $J$.

To distinguish the sites by coherent closure, consider $X^3$. Within either system write $X=C+E$ where $C=(J_6-I_6)\otimes J_M/2$. Each off-diagonal block of $E$ is the test matrix minus $J_M/2$, so $CE=EC=0$. Also $E_{ij}E_{jk}=0$ for three distinct sites by pairwise independence at $j$. Only alternating paths $i,j,i,j$ contribute to an off-diagonal block of $E^3$. For a symbol alphabet of size $h$ put $T$ equal to the centered $h\times h$ test. For red, $T^3=T$, and for blue, $T^3=2T$. The latter follows because the first two rows of $2T$ are $(1,1,-1,-1)$ and $(1,-1,-1,1)$ and the next two are their negatives. Hence lifting the test to the $M$ labels multiplies these cubic coefficients by $(M/h)^2$, from the two intermediate sums. On edges of $X$ the resulting values are
$$
(X^3)_{uv}=\frac{21M^2}{8}+
\begin{cases}M^2/8&\text{red},\\ M^2/16&\text{blue}\end{cases}.
$$
Here $(J_6-I_6)^3=21J_6-I_6$. In particular the blue adjacency $B$ belongs to the coherent closure by entrywise filtering. The diagonal of $B^3$ vanishes in the six-cycle system and equals $2M^2/8=64$ in the triangle system. Each ordered site triangle contributes $M^2/8$ given a fixed initial label, by independence of the two tested coordinates at each intermediate site.

Finally the recovery of $I_L\otimes X$ from $D_q(X)$ above uses only products, transpose and entrywise filters, all available in a coherent algebra. The same computation therefore recovers $I_L\otimes B^3$, with nonconstant diagonal. This excludes every homogeneous coherent algebra containing the directed adjacency. $\square$

## 6. Operator systems, channel coding and stabilization

The directed relation and its zero-error graph answer different questions. We specify the conversion before using theta. For $\mathcal V$ put
$$
 \mathcal S(\mathcal V)=\mathcal B'+\mathcal V+\mathcal V^* .
$$
This **shadow** is an operator system (complex linear, adjoint closed and containing $I$). For classical vertices it is the diagonal plus both directions of each undirected edge. For a factor the reflexive part is only $\mathbb C I$. A channel with Kraus operators $F_i$ instead has confusability system $\mathcal S_F=\operatorname{span}\{F_i^*F_j\}$. The identity belongs by trace preservation. Every operator system can occur. Choose a spanning Hermitian list $I,H_1,\ldots,H_r$ with $\|H_i\|\le1$. For $r>0$ the effects $(I\pm H_i)/(2r)$ sum to $I$ and span the system. Use their square roots followed by isometries into mutually orthogonal output summands as Kraus operators. For $r=0$ use the identity channel. Thus both choices have operational meanings. For the channel obtained by scalar normalization of regular adjacency the system is $\mathcal V^*\mathcal V$, which can differ from the shadow.

### 6.1 DSW in the chosen conventions

**Proposition 6 (stabilization and duality).** We recall the stabilized theta of [Duan, Severini and Winter, Lemma 7 and Theorems 8–9](https://arxiv.org/pdf/1002.2514), writing $P=|\Omega\rangle\langle\Omega|$, $\mathcal S\subseteq M_n$, and $\operatorname{tr}_1$ for partial trace over the first copy. Tensor factors are reordered canonically when necessary.
$$
 \begin{aligned}
 \widetilde\vartheta(\mathcal S)
 &=\sup_{r\ge1}\{\|I+K\|: I+K\succeq0,\ K\in\mathcal S^\perp\otimes M_r\}\\
 &=\max\{\langle\Omega|Z|\Omega\rangle: Z=I\otimes\rho+K\succeq0,
    \rho\in\mathcal D_n,\ K\in\mathcal S^\perp\otimes M_n\}\\
 &=\min\{\|\operatorname{tr}_1Y\|:Y\in\mathcal S\otimes M_n,\ Y\succeq P\}.
 \end{aligned}                                                     \tag{5}
$$

**Proof.** Write a maximizing unit vector for the first norm as $(I\otimes B)|\Omega\rangle$. Compress with $I\otimes B$ and take $\rho=B^*B$. Conversely $\operatorname{tr}_1 Z=n\rho$, so positivity forces $Z$ onto the second-factor support of $\rho$. Congruence there by $I\otimes\rho^{-1/2}$ gives a norm candidate with test vector $(I\otimes\sqrt\rho)|\Omega\rangle$. Thus ancilla dimension $n$ suffices. The multiplier for $Z-I\otimes\rho\in\mathcal S^\perp\otimes M_n$ ranges over $\mathcal S\otimes M_n$. The Lagrangian is $t+\langle P-Y,Z\rangle+\langle\operatorname{tr}_1Y-tI,\rho\rangle$. Finiteness over the two positive cones gives exactly the dual constraints. Strict feasibility follows from $Z=I\otimes I/n,\rho=I/n$ and from a sufficiently large scalar $Y$ and then $t$. Finite-dimensional SDP duality proves equality and attainment. Tensoring primal and dual witnesses gives multiplicativity for $\mathcal S_1\otimes\mathcal S_2$. In the primal expansion every residual term is orthogonal to that product on the first factors. In the dual, tensoring preserves the positive lower bounds. $\square$

**Coding bound.** Write $\alpha_*(\mathcal S)$ for the maximum number of one-shot zero-error classical messages assisted by shared entanglement and $\Theta_*(\mathcal S)=\sup_{k\ge1}\alpha_*(\mathcal S^{\otimes k})^{1/k}$ for capacity in message-base units. Bits per use are $\log_2\Theta_*$. Then
$$
 \alpha_*(\mathcal S)\le\Theta_*(\mathcal S)\le\widetilde\vartheta(\mathcal S).
 \tag{6}
$$
To see this, purify the shared state, retaining any purifying register, and let its sender marginal be $D$. An encoder is an isometry $V_i$ from the sender space to input times a common environment which is discarded (stack Kraus operators and pad). For different messages $i,j$ the output supports must be orthogonal. Taking inner products of the output vectors for all channel Kraus indices and all discarded environment indices gives
$V_i D V_j^*\in\mathcal S^\perp\otimes M_r$.
Explicitly, if $V_i$ has components $V_{ia}$, those inner products are $\operatorname{tr}(D V_{jb}^*F_s^*F_t V_{ia})$. This condition also suffices by orthogonality of the spans. Scale $D$ to $D_0=D/\|D\|$. Stack the $l$ isometries to make a column $V$. The block matrix with diagonal $I$ and off-diagonal blocks $V_iD_0V_j^*$ dominates $V D_0 V^*$, since $V_iD_0V_i^*\preceq I$. Its norm is at least $l$ because $V^*V=l I$. The first line of (5) bounds this norm. Apply multiplicativity to any number of uses.

### 6.2 Two ways to represent an ordinary graph

Let $G$ be an undirected simple graph with edge space $E(G)$ spanned by the two matrix units of each edge. Let $\Delta$ denote the diagonal algebra. With $J$ the all-ones matrix,
$$
 \vartheta(G)=\max\{\langle J,C\rangle:C\succeq0,\ \operatorname{tr} C=1,\ C_{ij}=0\ (i\sim j)\}
             =\min\{t:D\succeq J,\ D_{ii}=t,\ D_{ij}=0\ (i\ne j,\ i\not\sim j)\}.
$$
Dualize the trace and edge constraints, using $I/n$ for strict primal feasibility and $tI$ for large $t$ on the dual side. Real matrices suffice by averaging with conjugates. Then
$$
 \widetilde\vartheta(\Delta+E(G))=\vartheta(G),\qquad
 \widetilde\vartheta(\mathbb C I+E(G))=n\vartheta(G).                 \tag{7}
$$
Indeed set $\rho=\operatorname{diag}(C_{ii})$ and $L(C)=\sum C_{ij}|ii\rangle\langle jj|$. In the first case take $Z=L(C)+\sum_{i\ne j}C_{jj}|ij\rangle\langle ij|$, $Y=L(D)$. In the second take $Z=nL(C)$, $Y=L(D)+t\sum_{i\ne j}|ij\rangle\langle ij|$. These are positive, the dual dominates $P$, and partial traces of the dual are $tI$ and $ntI$. On the primal side the first choice has all diagonal blocks $\rho$, the second has partial trace $n\rho$, and both vanish on edge blocks. This verifies (5) with matching objectives.

The uniform tests also give the completely bounded estimate
$$
 \frac{1+q\lambda_{\min}\Phi(I)}n\le v_{\rm nc}
 \le\frac{1+q\|\Phi^*\|_{\rm cb}}n .
$$
In general theta alone cannot recover $v_{\rm nc}$. Reversing the stars of §2 keeps the shadow unchanged. Even the inequality $v_{\rm nc}\le\widetilde\vartheta(\mathcal S(\mathcal V))$ fails for some canonical spaces. In Counterexample 3.3 take $q$ such that $n=2d+1$ (the complete-shadow endpoint). The clock powers and their adjoints span the traceless diagonal, and the shifts fill every off-diagonal position, so the shadow is $M_n$ and (5) gives one. The next bound keeps the score in the program.

## 7. A directed Choi sandwich

We introduce a relaxation of the [Pillar 2, §6](../astra_datg2_nonnormal_operator_resolvent_lovasz_allq/report.md) programs. Keep the score $T$ and an operator system $\mathcal S$ on the same space as two inputs. For a Hermiticity-preserving complex linear map $\mathcal X$ write $L$ for its HS matrix, $L|R\rangle=|\mathcal X(R)\rangle$. In particular $L$ and $C_{\mathcal X}$ are different rearrangements of entries. Use the budget
$$
 g_{\mathcal S}(L)=\max\{\operatorname{tr}(YL):Y\succeq0,\ Y\in\mathcal S\otimes M_n,\ \operatorname{tr}_1Y\preceq I\}.
$$
Equivalently minimize $\operatorname{tr}R$ subject to $R\succeq0$, $I\otimes R+K\succeq L$, $K\in\mathcal S^\perp\otimes M_n$. The multiplier for the partial trace inequality gives $R$ and the orthogonality constraint gives $K$. Strict feasibility holds with $Y=I/(2n)$ and separately $R$ sufficiently large, $K=0$.

Use these nested cones for $L$.

1. $\mathcal K_0$ consists of sums $\sum_a |W_a\rangle\langle W_a|$ with $W_a\succeq0$.
2. $\mathcal K_1$ requires $L\succeq0$ and $C_{\mathcal X}\succeq0$.
3. $\mathcal K_2$ requires $L\succeq0$ alone, still for Hermiticity-preserving maps.

The first inclusion follows from $C_{\mathcal X}=\sum_a W_a\otimes\bar W_a$. One may insert the partial-transpose constraint $C_{\mathcal X}^{\Gamma}\succeq0$ between the first two levels. Define
$$
 \Xi_i(T,\mathcal S)=\max\{\operatorname{tr}H:H=H^*,\ L\in\mathcal K_i,
    g_{\mathcal S}(L)\le1,\ C_{T\circ\mathcal X}\succeq I\otimes\bar H\}.       \tag{8}
$$
The final two levels are SDPs using the dual budget. $Y=I/n$ bounds $\operatorname{tr}L$ by $n$. The first cone is closed by compactness of the convex hull of its trace-one generators. The last constraint bounds the top eigenvalue of $H$ on the bounded $L$ set, so restricting to nonnegative objective also bounds its negative eigenvalues.

**Theorem 7.** For (3) and any $\mathcal S$,
$$
 v_{\rm nc}\le\Xi_0\le\Xi_1\le\Xi_2\le v_{\rm nc}\,\widetilde\vartheta(\mathcal S).
 \tag{9}
$$
All three $\Xi_i$ equal the upper endpoint if a common unitary group acts irreducibly on $\mathbb C^n$, preserves $\mathcal S$ by conjugation and makes $T$ conjugation covariant.

**Proof.** Take a maximizing density $w$ from (3) and $L=|w\rangle\langle w|$. In an eigenbasis write $|w\rangle=\sum_i w_i|i\bar i\rangle$. Each unit product vector has quadratic form at most one on feasible $Y$ by partial trace. PSD Cauchy–Schwarz bounds the mixed terms in absolute value by one. Hence $g_{\mathcal S}(L)\le(\operatorname{tr}w)^2=1$. Since $C_{T\circ\mathcal X}=T(w)\otimes\bar w$, take $H=v_{\rm nc}w$.

For the reverse bound let $\sigma$ be dual optimal, $b=T^*(\sigma)$, $v=v_{\rm nc}>0$. Pair the last constraint of (8) with $\sigma\otimes I$ to get
$$
 \operatorname{tr}H\le\langle b|L|I\rangle,\qquad 0\preceq b\preceq vI .
$$
For a dual optimum $Y$ of (5), $Y/\widetilde\vartheta$ is budget-feasible, as is its congruence by $I\otimes\bar b/v$. They dominate $|I\rangle\langle I|/\widetilde\vartheta$ and $|b\rangle\langle b|/(v^2\widetilde\vartheta)$ respectively. Pair with $L$ and use PSD Cauchy–Schwarz. This proves (9), including the signed level.

Under the symmetry in the theorem $T(I)$ and $T^*(I)$ are equal scalars times $I$, so $T(I/n)=vI$. Average a primal optimum $Z$ of (5) by $U\otimes\bar U$ over the compact group closure. Its fixed vector space consists of scalar matrices under vectorization, by irreducibility. Thus $|\Omega\rangle$ is an eigenvector of the averaged $Z$ and
$Z\succeq(\widetilde\vartheta/n^2)P$. Every budget-feasible $Y$ has $\operatorname{tr}(YZ)\le1$ by the primal affine constraint. Consequently $g_{\mathcal S}(|I/n\rangle\langle I/n|)\le1/\widetilde\vartheta$. Scale the lower witness by $\widetilde\vartheta$ to finish. $\square$

**Classical restriction and comparison.** For classical $T$ and $\mathcal S=\Delta+E(G)$ the three programs reduce exactly to the classical nonnegative Gram (CP), doubly nonnegative (DNN) and PSD cones on a real symmetric matrix $X$, with
$$
 F_M(X)=\sum_i\min_j(XM^\top)_{ij},\qquad
 g^+_G(X)=\max\{\langle C,X\rangle:C\succeq0,\ C_{ii}\le1,\ C_{ij}=0\ \text{off the diagonal and edges}\}.
$$
Indeed compress $L$ to the span of $|ii\rangle$, giving $X_{ij}=(\mathcal X(E_{jj}))_{ii}$. This preserves the asserted cone, using diagonal entries of the Choi matrix at the middle level. Taking diagonal entries in the last constraint bounds $\operatorname{tr}H$ by $F_M(X)$. Each $C$ lifts to $L(C)$ as in §6.2 and so $g^+_G(X)\le g_{\mathcal S}(L)$. Conversely embedding $X$ by that same formula and taking $H$ diagonal with the indicated minima attains $F_M$. Compression of arbitrary budget witnesses to $|ii\rangle$ gives feasible $C$ (take its real part). This proves the reduction.

In particular $g^+_G(X)\le\sum_{ij}\Omega_{ij}|X_{ij}|$ whenever the symmetric nonnegative mask is one on the diagonal and edges of $G$. Thus for each cone separately the original masked optimum is at most its corresponding $\Xi_i$. Requiring the box budget instead recovers the original classical programs exactly. For a maximizing probability $w$, $ww^\top$ proves their lower bound $v_q$ if $\Omega\le J$. For $\Omega=J$ they all equal $v_q$, since $F_M(X)\le\mathbf1^\top X M^\top p\le v_q\sum|X_{ij}|$ for an optimal row law $p$. In contrast the PSD-restricted budget in (8) permits a larger optimum. At $M=J$ the objective is $\langle J,X\rangle$, and for transitive $G$ all three new optima are $\vartheta(G)$ by (9), using the classical score map $R\mapsto\operatorname{tr}(R)I$ in place of $T$ (the proof applies unchanged). Diagonal unitaries and a transitive permutation group act irreducibly. The CP cone of real nonnegative Gram factors and complete positivity of a quantum channel play separate roles.

## 8. An exact algebraic value on every interval shadow

Let $W(n,e)$ join distinct residues of cyclic distance less than $e$, so the
shadow of $I(qd+1,d)$ has $n=qd+1$ and $e=d+1$. Put
$T(n,e)=\vartheta(W(n,e))$. We use the trace-one, edge-zero convention,
and $\vartheta'$ adds entrywise nonnegativity. The value below is the
cycle-power formula of [Bachoc, Pêcher and Thiéry, Theorem 1.2 and
§3](https://arxiv.org/pdf/1103.0444). We give the proof in a form where one
polynomial provides both witnesses, including nonnegative entries, and the
common-divisor case has an explicit lift.

**Theorem 8 (interval shadow).** For every $q\ge2$, $d\ge1$, write
$g=\gcd(n,e)$, $N=n/g$ and $D=e/g$. If $n=2e-1$, then $T(n,e)=1$.
Otherwise $N\ge2D$. Choose $1\le u<N$ with $Du\equiv-1\pmod N$ and set
$$
 X=\exp(2\pi i u/N),\qquad
 P(Y)=\prod_{s=1}^{D-1}(Y-X^s)(Y-X^{-s}).
$$
Then
$$
 \boxed{\displaystyle T(n,e)=N\,\frac{[Y^{D-1}]P(Y)}{P(1)}}.
$$
The product is $1$ when $D=1$. In all cases
$$
 \vartheta'(W)=T(n,e),\qquad
 \vartheta'(\overline W)=\vartheta(\overline W)=n/T(n,e),\qquad
 \alpha(W)=\lfloor n/e\rfloor .
$$
For $n\ge2e$ one has $\alpha(W)<T(n,e)<n/e$ if $e\nmid n$, and all three
quantities coincide if $e\mid n$.

**Proof.** A set of at least two independent vertices has every cyclic gap at
least $e$. Multiples $0,e,\ldots,(\lfloor n/e\rfloor-1)e$ attain the bound.
The complete case $n=2e-1$ follows from the diagonal trace constraint and,
on the empty complement, the witness $J/n$ and $J\preceq nI$.

For the other cases, average a real feasible matrix over translations.
With $\omega=\exp(2\pi i/n)$ it has entries
$$
 M_{xy}=\frac1n\widehat p(x-y),\qquad
 \widehat p(t)=\sum_{j\bmod n} p_j\omega^{jt}.
$$
Its eigenvalues $p_j=p_{-j}$ form a probability distribution by positivity
and trace. The edge constraints are $\widehat p(t)=0$ for $1\le t<e$.
The objective is $np_0$. A dual witness is any real even function $h_j$ on
the same grid with $h_j\ge\mathbf1_{j=0}$ and Fourier support in
$\{0,\pm1,\ldots,\pm(e-1)\}$. Indeed
$$
 np_0\le n\sum_j p_jh_j=\sum_j h_j.
$$
These statements also apply to any symmetric difference set of edges, using
that set in place of the indicated nonzero frequencies.

We first work on the reduced grid of size $N$. Write
$$
 H(z)=z^{1-D}P(z)/P(1)=\sum_{|a|<D}c_a z^a.
$$
The coefficients are real and symmetric, $H(1)=1$, and $P(1)>0$ since $X$
has order $N$. We need two distinct positivity statements.

*Grid values.* The roots of $H$ have indices $\pm us$ modulo $N$,
$1\le s<D$. Since $uD=Nv-1$ with $\gcd(v,D)=1$, the positive choices
$us$ modulo $N$ give precisely $\lfloor rN/D\rfloor$ for $1\le r<D$.
Indeed write $vs=bD+r$ and use $us=bN+(rN-s)/D$. The negatives give
the ceilings. Each floor and its ceiling are consecutive, all these indices
are distinct since $N\ge2D$ and $\gcd(N,D)=1$, and none is zero.
On the unit circle $H$ is real, with simple roots in these consecutive
pairs. Starting at $1$, its sign can therefore be negative only between
the members of a pair. It follows that $H(\exp(2\pi i j/N))\ge0$ at
every grid point.

*Coefficients.* Take $D>1$ since $D=1$ is immediate. Put
$R(Y)=(Y-1)P(Y)=\sum_j b_jY^j$. Its roots run from $X^{1-D}$ to
$X^{D-1}$ in geometric progression. Cancelling the common factors gives
$$
 (Y-X^{D-1})R(XY)=(X^{2D-1}Y-X^{D-1})R(Y).
$$
Comparing coefficients, for $1\le j<D$,
$$
 b_j=b_{j-1}\frac{X^{j-D}-X^D}{X^j-1}
     =b_{j-1}\frac{\sin(\pi(j-2D)u/N)}{\sin(\pi j u/N)}.
$$
The ratio is positive. The fractional part of $jv/D$ lies in
$[1/D,1-1/D]$. The denominator argument divided by $\pi$ is
$jv/D-j/(ND)$, the numerator's is $jv/D-2v+(2D-j)/(ND)$.
Both perturbations have magnitude less than $1/D$, so their floors differ by
the even integer $2v$. As $b_0=-1$, all $b_0,\ldots,b_{D-1}$ are negative.
Thus the coefficients of $P$ strictly increase from $1$ to the center by
taking differences in $(Y-1)P$. Symmetry proves $c_a>0$ throughout.

Define $p^{(0)}_{ua}=c_a$ for $|a|<D$ and zero elsewhere on the reduced grid.
These indices are distinct. Its Fourier transform at $t$ is $H(X^t)$,
nonnegative everywhere and zero for $1\le t<D$. The dual grid values are
$h^{(0)}_j=H(\exp(2\pi i j/N))$. Thus the two objectives equal $Nc_0$.
The primal is even entrywise nonnegative in the vertex basis.

To lift to $n$, set $p_j=p^{(0)}_{j\bmod N}/g$. Summing over lifts gives
$\widehat p(t)=0$ unless $g\mid t$, and
$\widehat p(gs)=\widehat p^{(0)}(s)$. This is feasible with nonnegative
transform and $np_0=Nc_0$. For the dual use
$$
 h_j=H(\omega^{gj})\left|\frac1g\sum_{b=0}^{g-1}\omega^{bj}\right|^2 .
$$
It has nonnegative Fourier coefficients, degree at most $g(D-1)+g-1=e-1$,
value one at zero and constant coefficient $c_0/g$. This proves matching
objectives also after lifting. For the complement, use the probability
$h_j/T(n,e)$, whose transform is nonnegative and vanishes on complementary
edges. The dual grid values $p_j/p_0$ have the required Fourier support.
Both objectives are $n/T(n,e)$.

Finally assume $D>1$. The independent set above, normalized to a trace-one
outer product and averaged over shifts, has positive Fourier mass at $j=1$
by the geometric sum, since $e\lfloor n/e\rfloor<n$. Here $h_1>0$ since
the first root index is at least two and the lifting factor is nonzero.
The dual inequality is therefore strict for this independent set.
Conversely the dual grid values
$|e^{-1}\sum_{b=0}^{e-1}\omega^{bj}|^2$ give the upper bound $n/e$ and
are positive at $j=u$, where the optimal lifted probability has positive
mass and $eu\not\equiv0\pmod n$. This proves the other strict inequality.
For $D=1$ the formula gives $N=n/e$. $\square$

## 9. Lexicographic substitution

### 9.1 A heterogeneous operator product

Let the outer blocks have spaces $H_a$ of dimensions $n_a$ and let the inner relation $\mathcal W_a$ act on $K_a$ of dimension $m_a$, with its own block vertex algebra $\mathcal C_a$. Assume all factors loopless. On $\bigoplus_a H_a\otimes K_a$ take the algebra $\bigoplus_a M_{n_a}\otimes\mathcal C_a$ and relation
$$
 \mathcal L=
 \bigoplus_{a,b}\mathcal V_{ab}\otimes\operatorname{Hom}(K_b,K_a)
 \ \oplus\ \bigoplus_a I_{H_a}\otimes\mathcal W_a .                  \tag{10}
$$
It is a bimodule over $\bigoplus_a I_{H_a}\otimes\mathcal C_a'$ and the indicated sum is HS orthogonal by tracelessness of $\mathcal V_{aa}$. For scalar outer blocks it is the usual complete-join substitution. For a factor it is $\mathcal V\otimes M_m+\mathbb C I_n\otimes\mathcal W$.

**Theorem 9.** NC-QFree$(q)$ holds in (10) if and only if it holds in every factor. With canonical adjacency, write $\Phi=\Phi_{\mathcal V}$ and
$$
 c_a=\max_\omega\lambda_{\min}(\omega+(q/n_a)\Phi_{\mathcal W_a}(\omega))
$$
over densities on $K_a$. Write $\mathcal D$ for trace-one positive block matrices on the outer space. Then
$$
 v_{\rm nc}(\mathcal L)
   =\max_{\rho=\oplus_a\rho_a\in\mathcal D}
         \min_a\lambda_{\min}\big(c_a\rho_a+q\Phi(\rho)_a\big).
 \tag{11}
$$
In particular NC-CH is closed under this substitution. The coefficient $q/n_a$ is a normalization inside the fixed-$q$ score.

**Proof.** Expand a word into compatible block paths of pure tensors. In a diagonal term with an external letter the trace factors. The first trace is that of the outer word after deleting all internal identities and vanishes at lengths through $q$. With only internal letters use the inner trace. Conversely inner words lift by tensoring with block identity. Any outer trace violation contains a closed block sequence with nonzero trace because the individual blocks lie in the bimodule. Tensor each letter with a matrix unit linking chosen unit coordinates around that sequence to preserve the trace.

A basis of an external rectangle uses all inner matrix units. Thus its adjacency contribution on a block input $R$ is $\Phi(\rho)_a\otimes I_{K_a}$, where $\rho_b=\operatorname{tr}_{K_b} R_{bb}$. An internal basis uses $I_{H_a}/\sqrt{n_a}$, giving $(\mathrm{id}\otimes\Phi_{\mathcal W_a})(R_{aa})/n_a$. The adjoints have the corresponding formulas with all adjacency maps adjointed. For the lower bound use $R=\bigoplus_a\rho_a\otimes\omega_a$ with maximizing inner states. Each internal score dominates $c_a\rho_a\otimes I$. For the upper bound take a minimizing density $\sigma$ for the adjoint of the right-hand score in (11), which exists by the same minimax proof as (3) on a direct sum. Tensor each $\sigma_a$ with a dual optimal inner density. The internal adjoint score is bounded above by $c_a\sigma_a\otimes I$, and the external term has exactly the required partial traces. These inequalities prove equality even for entangled competitors. If the inner games at $q$ are at most one, then $c_a\le1$ by positivity. The outer NC-CH certificate now applies. $\square$

In particular a classical outer graph gives the ordinary matrix game of $qA+\operatorname{diag}(v_{\rm nc}(\mathcal W_a))$. For equal fibers of value $c$ on $I(n,d)$ the result is $(qd+c)/n$, with the two outer uniform strategies. With a full-factor outer interval space instead, use the inner coefficient $q/n$. An inner adjacency regular in both directions of degree $s$ on $m$ dimensions gives $c=(1+qs/n)/m$. These translations explain why using $I_n$ as an unnormalized internal Kraus letter changes the game.

### 9.2 An exact product for stabilized theta

For equal inner factors write $D_0=\mathcal B'$, $E=\mathcal V+\mathcal V^*$ and $\mathcal T=\mathcal S(\mathcal W)$. Then the shadow in (10) is
$$
 \mathcal S_{\rm lex}=E\otimes M_m+D_0\otimes\mathcal T,\qquad
 \boxed{\widetilde\vartheta(\mathcal S_{\rm lex})
       =\widetilde\vartheta(D_0+E)\widetilde\vartheta(\mathcal T)} .      \tag{12}
$$
Indeed $(D_0+E)\otimes\mathcal T$ is contained in the shadow, so the tensor dual works. Tensor the two primal witnesses $I\otimes\rho+K$ from (5). A residual term containing the outer $K$ annihilates the indicated first-factor constraints. The term with the outer identity and inner residual annihilates $D_0\otimes\mathcal T$ by inner orthogonality and $E\otimes M_m$ by $E\perp I$. This proves the opposite bound. In particular ordinary graph theta multiplies on the lexicographic product by (7). Ordinary independent sets multiply as well, since occupied outer vertices must be independent and each occupied cell supports at most the inner independence number.

For a **classical outer graph with unequal quantum fibers**, put $t_i=\widetilde\vartheta(\mathcal T_i)$ and $s_i=\sqrt{t_i}$. The exact answer is the weighted theta
$$
 \max\{s^\top C s:C\succeq0,\ \operatorname{tr}C=1,\ C_{ij}=0\ (i\sim j)\}.
 \tag{13}
$$
Here adjacency is in the outer shadow. To prove this, use the dual form $D\succeq ss^\top$, constant diagonal $t$, support on the diagonal and edges, minimizing $t$. It follows as in §6.2. Embed each matched block $K_i\otimes\bar K_i$ into the whole doubled space and put $u_i=|\Omega_i\rangle/s_i$ there. Start the DSW dual with $\sum D_{ij}u_i u_j^*$, dominating the global $P$. Replace each diagonal block $t u_i u_i^*$ by $tY_i/t_i$ for an optimal inner dual $Y_i$. This adds a positive operator, respects the shadow and bounds the partial trace by $tI$.

For the reverse inequality take optimal inner primals $Z_i=I_i\otimes\rho_i+K_i'$ and $z_i=Z_i|\Omega_i\rangle/s_i$. Then $z_i z_i^*\preceq Z_i$ by PSD Cauchy–Schwarz. Start with $\sum C_{ij} z_i z_j^*$, replace each diagonal block by $C_{ii} Z_i$ and on unmatched sectors $K_i\otimes\bar K_j$ add $I_i\otimes C_{jj}\rho_j$. This is positive. Subtracting the baseline $I\otimes(\bigoplus C_{jj}\rho_j)$ leaves only allowed inner residuals and off-diagonal blocks on nonedges. The objective is $s^\top C s$ since $\langle\Omega_i|z_i\rangle=s_i$. This proves (13).

## 10. Interval evaluations and zero-error bounds

**Theorem 10.** Write $n=qd+1$, $e=d+1$, $a=\lfloor n/e\rfloor$ and $\theta=T(n,e)$ from Theorem 8. Here $\Delta$ denotes classical vertices and $\mathbb C I$ the commutant for the full-factor version. The three middle columns give exact values. The last column gives a code size and a capacity upper bound in message-base units.

| Directed input and shadow convention | $v_{\rm nc}$ | $\widetilde\vartheta$ | Each $\Xi_i$ | $\alpha_*$ lower to $\Theta_*$ upper |
|---|---:|---:|---:|---:|
| Interval, $\Delta$ | $1$ | $\theta$ | $\theta$ | $a$ to $\theta$ |
| Interval space, $\mathbb C I$ | $1$ | $n\theta$ | $n\theta$ | $na$ to $n\theta$ |
| Weyl extension 3.3, $\mathbb C I$ | $b=1+(n-1)/n^2$ | $\theta^2$ | $b\theta^2$ | $a^2$ to $\theta^2$ |

**Proof.** The first two rows use (7). The group generated by shifts and diagonal unitaries preserves the interval relation and either shadow, and is irreducible. Thus (9) is sharp. For the last row use the following calculation.

**Weyl reduction.** Suppose an operator system is spanned by Weyl letters on $F=-F\subseteq\mathbb Z_n^2$ with $0\in F$. Its DSW theta equals ordinary theta of the Cayley graph with nonzero differences in $F$. To see this, average the primal of (5) by $W_h\otimes\overline W_h$. The basis $|W_s\rangle/\sqrt n$ has distinct characters by the nondegenerate alternating pairing $[h,s]=h_1s_2-h_2s_1$ modulo $n$ (test the two standard generators). The averaged $\rho$ is $I/n$ and $Z=\sum_s p_s|W_s\rangle\langle W_s|$ with $p$ a probability since $\operatorname{tr}Z=n$. Partial contraction on the first factor with $W_f^*$ gives
$$
 \sum_s p_s(W_s^* W_f^* W_s)^\top
   =\left(\sum_s p_s\omega^{-[f,s]}\right)(W_f^*)^\top .
$$
Thus exactly the nonzero frequencies in $F$ must vanish and the objective is $n^2 p_0$. Conversely these constraints give a feasible primal. Translation averaging of ordinary theta on the label group gives the same Fourier program, as in §8, using the alternating pairing to identify the dual group. Evenness can be imposed by averaging $p$ with its reflection. In 3.3 the differences defining the shadow are $F=\{0\}\cup E\cup(-E)$, giving $W(n,e)[W(n,e)]$. Apply (12) and Weyl covariance in (9).

For such a Weyl system, share $|\Omega\rangle/\sqrt n$ and encode by the Weyl unitaries on an independent set of labels. Distinct labels $s,t$ have $W_s W_t^*$ orthogonal to the system, exactly the zero-error test of §6. This gives the last row. For the scalar-identity interval shadow the label graph is $W(n,e)[\overline K_n]$, giving $na$ messages. For the classical shadow use the independent basis letters. The upper bounds follow from (6). $\square$

**What is determined exactly.** On the classical interval shadow the one-shot assisted number is $a$, since $\lfloor\theta\rfloor=a$. Whenever $\theta=a$ the entire last column collapses, giving capacity as well. This includes $e\mid n$ (equivalently $d+1\mid q-1$) and the complete-shadow endpoint. No rounding of the asymptotic bound is justified. For all uniform iterated products of the three rows, multiply the theta entries and the code sizes. The tensor encoders work because a differing outer message kills the outer shadow, and for equal outer messages the inner code kills $\mathcal T$ while the outer maximally mixed marginal kills the traceless external letters. For the classical independent basis code each basis state likewise annihilates the external letters. The same property holds inductively for the product encoders. Multiply the new theta by the value (11) to get every $\Xi_i$. The local groups preserve the respective commutants and hence (10), making its canonical adjacency covariant. The tensor products of these actions are irreducible (commuting first with one factor and then the other leaves only scalars). In particular ordinary iterated tight interval products have $v_q=1$ and $\widetilde\vartheta=\Xi_i=\prod_j T(n_j,d_j+1)$. For unequal classical interval fibers (13) is the weighted formula and (11) still gives one. For uniform independent $m$-twins the classical values are $(qd+1/m)/n$ and $m\theta$, respectively.

For the **original** Pillar 2 twin mask, the Boolean union already covers every ordered pair in the interval. Forward steps through $\lceil q/2\rceil d$ and reversed steps through $\lfloor q/2\rfloor d$ cover exactly the $qd$ nonzero offsets. In any substitution the external paths lift and vertices in a common cell share an external target. The mask is therefore $J$ and all three original quantities equal the classical game by §7. Thus the two budgets give $1$ and $\theta$ respectively on tight intervals, different whenever $\theta>1$.

**The actual adjacency channel.** Dividing the interval adjacency CP map by $d$ gives a trace-preserving channel. Products $E_{ij}^* E_{kl}$ require $i=k$, so the system joins inputs with a common predecessor. It is $\Delta+E(W(n,d))$. Hence its theta is $T(n,d)$ by the same proof of §8 with $e=d$, including $d=1$ where it is $n$. The one-shot number is $\lfloor n/d\rfloor$ by the same integer squeeze, with capacity between this and $T(n,d)$. For the normalized Weyl example 3.3, $E-E$ consists of all second coordinates on first offsets $-d,\ldots,d$. Indeed differences inside the positive strip give $-(d-1),\ldots,d-1$ and subtracting the vertical part supplies both extremes. This gives the classical interval shadow system, hence theta $\theta$ and one-shot number $a$.

For a classical interval with equal regular inner digraphs of positive indegree and outdegree the normalized product adjacency channel has system $W(n,d+1)[K_m]$ in graph notation. Every fiber has an external predecessor. Between fibers a common external predecessor gives offsets through $d-1$ in either direction, and the internal predecessors supply the remaining offsets through $d$. With edgeless fibers the system is $W(n,d)[K_m]$. Thus the respective channel thetas are $\theta$ and $T(n,d)$, with the same corresponding one-shot numbers as above. In these channel statements regularity includes equal in- and outdegrees. Conflating the directed support, its chosen shadow and the channel system would give incompatible answers even on a single directed cycle.

## 11. Interval spectra, quantum permutations and tight twins

### 11.1 Scalar and quantum spectra

Let $A=S+\cdots+S^d$ for the forward cyclic adjacency $S$ of order $n=qd+1$. In Fourier order the eigenvalues and all singular values are
$$
 \lambda_0=d,\qquad
 \lambda_j=\sum_{a=1}^d z_j^a=\frac{z_j(1-z_j^d)}{1-z_j},\quad
 z_j=e^{2\pi i j/n}\ (j\ne0),\qquad s_j=|\lambda_j|.
$$
The score has eigenvalues $1+q\lambda_j$ and corresponding absolute singular values by unitary diagonalization. The canonical superoperator adds $n^2-n$ zero eigenvalues to the adjacency spectrum and its score adds that many ones. The Choi projection has rank $nd$. The Weyl-channel spectrum was given in §3.2.

No $\lambda_j$ vanishes since $\gcd(n,d)=1$. The only repeated eigenvalue possible is $-1$, of multiplicity $\gcd(n,d+1)-1$ (zero denotes absence). Indeed $\lambda_j/\bar\lambda_j=z_j^{d+1}$. For distinct arguments with the same eigenvalue this common power must be one, since $(1-z_j)(1+\lambda_j)=1-z_j^{d+1}$. The constant mode $z=1$ has value $d$ and cannot coincide with $-1$. This proves the count. An argument assuming simple spectrum would miss genuine degeneracies.

For a doubly regular inner graph $H$ on $m$ vertices of degree $s$ and adjacency $B$, the lexicographic adjacency is $A\otimes J_m+I_n\otimes B$. Constants on each fiber and their orthogonal complements reduce it, giving
$$
 (m A+sI_n)\ \oplus\ (I_n\otimes B|_{\mathbf1^\perp}).
$$
This is a full operator splitting including multiplicities and Jordan structure. For twins the centered summand is zero. For interval fibers it is a Fourier diagonalization. For a score apply $z\mapsto1+qz$ to the blocks. For unequal sizes with doubly regular fibers use normalized cell indicators. The first block becomes $\operatorname{diag}(\sqrt{m_i})A\operatorname{diag}(\sqrt{m_i})+\operatorname{diag}(s_i)$ and the others are the separate centered restrictions, as in [Pillar 2, Theorem 12](../astra_datg2_nonnormal_operator_resolvent_lovasz_allq/report.md).

### 11.2 The universal algebra

**Theorem 11.** In the adjacency-commutation convention,
$$
 C(\operatorname{QAut}(I(n,d)))=C(\mathbb Z_n).
$$
For a uniform substitution by any doubly regular loopless $H$ of order $m$,
$$
 C(\operatorname{QAut}(I(n,d)[H]))
 \ \cong\ C(\mathbb Z_n)\otimes
       \left(*_{i=0}^{n-1} C(\operatorname{QAut}(H))\right) .          \tag{14}
$$
Here $*$ denotes the full unital free product. This is a statement about the universal algebra with the fundamental matrix specified below. The group law permutes the fiber copies.

**Proof.** On an arc of step $a$ the entry of $AA^\top$ is $d-a$ by intersection of two cyclic intervals, since $n\ge2d+1$. Intersect the level $d-1$ with $A$ to recover $S$, including $d=1$. The level-set rule of §4 forces commutation with $S$. Thus $u_{ij}=z_{j-i}$ for one partition of unity by orthogonal projections. Every partition works and every rotation is a character. This is exactly $C(\mathbb Z_n)$ with coproduct $\Delta z_r=\sum_t z_t\otimes z_{r-t}$, obtained by composing magic matrices.

In the product, rows in a common fiber share at least $md$ targets. Distinct base rows share at most $d-1$ full target cells and at most one contribution of size $s$ from internal targets, since the base has no digons. Thus the relation $I_n\otimes J_m$ of being in the same cell is recovered by the threshold $md$. A commuting magic matrix $U$ has block row and column sums
$$
 \sum_b u_{ia,jb}=w_{ij}=\sum_c u_{ic,jb}
$$
independent of the free internal indices, by commuting with this relation. They form a magic matrix $w$ by summing orthogonal projections within each row and column. On cell constants the adjacency is $mA+sI$, whence $w$ commutes with $A$ and $w_{ij}=z_{j-i}$. Each entry of $U$ lies under its corresponding $z_{j-i}$, so all $z_t$ are central. The internal adjacency $I_n\otimes B$ is preserved by intersecting adjacency with the same-cell relation. Put $p^i_{ab}=\sum_j u_{ia,jb}$. These are projections, with row sums one and column sums $\sum_j w_{ij}=1$, and they commute as matrices with $B$. Thus they are magic copies for $H$, and
$$
                    u_{ia,jb}=z_{j-i}p^i_{ab}.
$$
Conversely arbitrary such copies with the central partition give a magic matrix by this formula. Block sums and the internal commutation verify the external and internal adjacency equations. The two recipes are inverse on generators, proving (14). In using row and column sums here, a finite family of projections summing to one is automatically orthogonal. Compress the sum by any member and each remaining positive compression must vanish. The coproduct is determined by $\Delta u_{xy}=\sum_z u_{xz}\otimes u_{zy}$, with no tensor-product assumption about the quantum group structure. $\square$

For $H=\overline K_m$ the inner algebra is Wang's $C(S_m^+)$ by definition. For $m=1$ the symmetry is classical. **For every $m\ge2$ the whole algebra is noncommutative**, already by choosing a two-point swap controlled by a projection in each of two different fibers. Use projections onto $(1,0)$ and $(1,1)$ in $\mathbb C^2$, which do not commute. A controlled swap has block $\left(\begin{smallmatrix}p&1-p\\1-p&p\end{smallmatrix}\right)$ and fixes other points. For $m\ge4$ the two swaps can occur on disjoint pairs in a single fiber. With the extra Bichon relations in the twin case one instead imposes commutation between the two copies for each adjacent pair of base vertices. Indeed evaluating in each central rotation summand reduces the edge relations exactly to these cross commutations. The interval itself stays classical in both conventions.

Uniform twins have $nm-qmd=m$, exceeding the tight difference one for $m>1$. Conversely choose $H=I(qs+1,s)$ with $s\ge1$. The substitution is strongly connected, $q$-free and regular of degree $md+s$, with $nm=1+q(md+s)$. No out-twins exist by the overlap threshold and distinct internal rows. There is nevertheless a noncommutative representation of (14). In each of two free copies use the identity and a nontrivial rotation, selected by the two noncommuting projections above. Noncommutativity of the whole algebra is therefore compatible with exact tightness and twin-freeness.

### 11.3 An equivalent local symmetry obstruction

For any fixed $h\ge 2$ call a set of $h$ vertices **freely permutable** if the full universal magic matrix of $S_h^+$ on that set, extended by fixed points, preserves adjacency. This holds exactly when the vertices are pairwise two-sided open twins. Indeed specializing to all ordinary transpositions forces identical external rows and columns and no internal arcs by orientation. Conversely constant external blocks and a zero internal block commute with all those magic matrices.

**Corollary 11.1.** For every fixed $q\ge2$ and $h\ge2$, `LiteralAllQCH q` is equivalent to exclusion of such a set in every strong $q$-free $d$-outregular graph of order $qd+1$ with $d>0$. In particular one can take $h=4$ and ask for a genuinely noncommutative local symmetry.

**Proof.** We include the amplification behind [the repository's `literalAllQCH_iff_tightTwinFree`](../../../LeanCH/DATG/OperadAndTightTwinEquiv.lean). If there are two twins $u,v$, insert $u\to v$. A new short cycle would require an old path from $v$ to $u$ of length at most $q-1$. Replacing its first tail by $u$ gives a forbidden closed walk by equality of out-sets. The uniform score in the enlarged graph is at least one everywhere and strictly higher at $u$. If universal CH held, §1 would give a probability dual $p$ with $M^\top p\le\mathbf1$ for the enlarged score. Pairing with the uniform law forces equality in every column and $p_u=0$. But $M^\top\equiv I\bmod q$, so Cramer's rule gives numerator $1\bmod q$ at every coordinate, impossible.

Conversely trim a literal failure to positive constant outdegree $d$ and pass to a terminal strong component. First make an independent uniform $h$-blowup. It remains strong by lifting positive walks (including positive returns), and $q$-free by projection. Rename its order and degree $n,d$, so $a=qd-n\ge0$. Set $l=a+1$, $b=l+1$. Choose an arc $u\to v$ and make $b$ ordinary copies of every vertex with slots $0,\ldots,l$, plus $l^2$ extra copies $v_{ij}$ of $v$ for $1\le i,j\le l$. Each copy points to all ordinary slots of each old successor, except that the copy $u_i$ with $i>0$ redirects the arc to slot $j>0$ of $v$ to $v_{ij}$. Every degree is $bd$, all arcs project, and $bn+l^2=qbd+1$. Slot-zero copies form a strong core reachable from everywhere, reaching every ordinary copy through an ordinary slot-zero predecessor, and then every extra copy through the indicated $u_i$. Select the $h$ old clones of a vertex of the pre-blowup component distinct from the origins of $u,v$. Such a vertex exists since a strong oriented graph of positive degree has at least three vertices. Their slot-zero copies still have identical rows and columns. This proves the converse. $\square$

This converts the tight obstruction into a specific quantum permutation action. It does not exclude the independent fiber rotations of §11.2 or decide the universal obstruction.


## 12. What remains open

1. **Classical CH.** Equation (4) settles the binary weighted and literal inequalities on the rooted transport class. A general $q$-free graph need not even be regular. Nothing here produces the required dual density for every classical graph or excludes the freely permutable set of §11.3 on every tight strong outregular graph. The equivalence there identifies the remaining universal obligation.
2. **Quantum normalization.** The canonical assertion (3) under (2) is false. The examples use coherent diagonal directions that a classical diagonal bimodule cannot contain without containing loops. Theorem 3.1 gives a nilpotent obstruction to the algebra-dimension growth argument and Corollary 3.2 proves an exact threshold under irreducible conjugation. We do not characterize all irregular spaces satisfying (3), or claim that an arbitrary change of the diagonal coefficient would preserve the classical target. The spectral pair 3.7 excludes a decision from the two spectra alone.
3. **Conic and operational bounds.** The upper endpoint in (9) can exceed one even for classical equality examples. Hence it cannot serve by itself as a universal threshold-one certificate. Theorem 10 computes both theta and the directed relaxations, and determines one-shot classical-shadow coding. When the code size and theta differ, the bounds here generally leave the asymptotic entanglement-assisted capacity undetermined. Even for steps of size one the shadows include odd cycles. An exact formula for the capacity of every such shadow or arbitrary product is not obtained. General unequal quantum substitutions beyond the outer classical case of (13) also have no weighted theta reduction proved here.

## 13. Exact finite verification

The [standalone verifier](verify_astra_datg17.py) uses standard-library Python, integers, fractions and integral polynomials. From the repository root run

~~~bash
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 /usr/bin/time -v /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg17_quantum_digraphs_noncommutative_allq/verify_astra_datg17.py
~~~

The measured run of the final script passed **14 groups**, with exit status **0**, no warnings, elapsed **5.03 seconds**, maximum RSS **20,196 KiB** and no Python cache in the deliverable directory. The script requires assertions, checks the cache and enforces the 600,000,000-byte Linux RSS ceiling.

| Sections | Exact finite tests |
|---|---|
| 1–3 | 33 powers of rationally conjugated maps by independent Choi and HS calculations, six triangular algebras, 68,506 Weyl multiplication pairs, 176 sumset shells on 32 spaces, 32 localized strict density witnesses from rational solves, and 27 source/sink spectral pairs |
| 4–5 | Five pinned channels and 60 levels, 3,274 admissible rooted sets, 48 ordinary magic-square permutations, 576 quantum intertwining blocks, 1,024 coherent intersection tests, 192 rooted equitable quotients, 7,680 cubic edge counts and 12 directed lifts |
| 6–8 | 14 explicit pairs of stabilized primal and dual matrices with Choi and budget checks, 63 interval shadow and complement certificates across 1,575 modes, 43 strict independence gaps and 28 adjacency-channel theta calculations |
| 9–10 | 36 regular products, 12 unequal products, eight factor substitutions tested on all matrix units, three unequal quantum theta lifts, 64 Weyl code sets and seven two-dimensional theta certificates across 456 modes |
| 11 | 45 interval adjacencies and 855 spectral modes, 24 noncommuting magic actions with state slices, and 18 slot constructions tested for reachability, degrees, projection and twins |

For Fourier identities the verifier clears denominators and reduces polynomials at a primitive $n$th root modulo the cyclotomic polynomial $\Phi_n$. It detects exact zeros before testing signs. For real nonzero expressions it brackets $2\cos(2\pi/n)$ by dyadic bisection. The path determinants $p_0=1,p_1=x,p_{j+1}=xp_j-p_{j-1}$ satisfy $p_{n-1}(2\cos u)=\sin(nu)/\sin u$, so the desired number is the second-largest root. Symmetric elimination on the path pencil counts roots strictly above a trial point by variations of signs of the successive leading determinants. At a zero inside the sequence the neighboring determinants have opposite signs, giving one variation by continuity, and a final zero is omitted for strict counting. Integer interval recurrence then encloses all the other cosines. Ambiguity in a sign fails the test. PSD tests use rational symmetric elimination, including the zero-row requirement at a zero pivot.

The code checks explicit witnesses, reductions and obstruction families. It does not enumerate all matrix subspaces, certify a universal $C^*$-algebra by finitely many representations, or deduce a capacity limit from finite block lengths. The proofs of universal statements are in the text. The slot construction is tested on actual free inputs with arbitrary slot counts, and its conditional tight-order identity is checked separately. No classical CH counterexample is assumed or generated. These are paper proofs with finite regression tests, without a claim of Lean formalization or literature priority.

