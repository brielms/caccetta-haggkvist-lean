# Astra OAI closure report

**OPEN — Unrestricted CH(3) remains unproved.**

**BARRIER — The proposed minimax inequality is false.** I obtained exact counterexamples in three of the four requested matrix classes, including a seven-vertex triangle-free fractional example and a twelve-vertex binary oriented example.

**PROVED — Direct application of OAI pruning.** I obtained a weighted inequality comparing forward and reverse Hall deficits, together with an exact obstruction to the proposed asymmetric seeded pruning construction.

**PROVED — Verification completed with exit code 0.**

- [Standalone verification script](astra_oai_lab.py)
- [Mathematical report](astra_oai_report.md)

The universal arguments below are mathematical proofs. I inspected the vendored Lean sources without introducing new Lean declarations or rebuilding the vendor library.

## 1. BARRIER — Exact refutation of the minimax conjecture

Write
\[
 B=2A+A^T,\qquad
 P(M)=\max_{\varnothing\ne U\subseteq V}v(M[U]).
\]

The proposed inequality is \(P(B)\ge3v(A)\).

Here are the exact results.

| Matrix class | Order | \(v(A)\) | \(P(B)\) | Verdict |
|---|---:|---:|---:|---|
| General nonnegative | 4 | \(10079/1680\) | \(863/48\) | **BARRIER** |
| Triangle-free fractional oriented | 7 | \(37/7\) | \(11655946117/735081771\) | **BARRIER** |
| Binary oriented | 12 | \(29/72\) | \(843/698\) | **BARRIER** |
| Binary oriented | 17 | \(67925/168248\) | \(29985897/24782768\) | **BARRIER** |
| Binary triangle-free oriented | All | — | — | **OPEN** |

Every displayed numerical example satisfies \(P(B)<3v(A)\).

### 1.1. BARRIER — Triangle-free fractional counterexample

Use vertices \(\mathbb Z_7\), and put
\[
 t=(16,16,15,15,15,15,16).
\]

Define
\[
 \boxed{
 A_{i,i+1}=t_i,\qquad
 A_{i,i+2}=37-t_i
 }
\]
with all other entries zero and subscripts modulo seven.

Divide the entire matrix by 22 to obtain entries in \([0,1]\).

Its support is triangle-free because three positive steps of size at most two cannot wrap around seven.

Moreover, its support is prime and arc-maximal triangle-free. The missing displacements 3 and 4 both have two-step returns.

The row sums are exactly 37, so uniform weights give
\[
 v(A)\ge\frac{37}{7}.
\]
The exact transpose equalizer certifies equality.

The principal-submatrix calculation gives
\[
 P(2A+A^T)=\frac{11655946117}{735081771}.
\]

Consequently
\[
 \boxed{
 3v(A)-P(2A+A^T)
 =\frac{2453762}{5145572397}>0.
 }
\]

The best proper principal value of \(2A+A^T\) is only \(1760/111\).

The binary support itself satisfies
\[
 P(2A+A^T)=3v(A)=\frac67
\]
when \(A\) is replaced throughout by its binary support.

**Conclusion.** Triangle exclusion, primeness, support saturation and constant weighted outdegree together do not establish the minimax inequality for fractional matrices. A successful proof for actual digraphs must exploit additional information from the binary arc values.

### 1.2. BARRIER — Binary oriented counterexample

On \(\mathbb Z_{12}\), take all cyclic steps
\[
 \{1,2,4,5,9\}
\]
and delete the two arcs
\[
 0\to4,\qquad 2\to6.
\]

This is a prime binary oriented graph. It contains 38 directed triangles.

Two integer equalizer certificates are
\[
\begin{aligned}
x&=(6,22,21,20,27,22,9,20,12,22,15,20),\\
z&=(27,214,225,194,297,214,108,194,111,214,102,194).
\end{aligned}
\]

They satisfy
\[
 Ax=87\mathbf1,\qquad Bz=2529\mathbf1.
\]

Reflection \(i\mapsto6-i\pmod{12}\) supplies the transpose certificates.

After normalization,
\[
 v(A)=\frac{29}{72},\qquad
 v(B)=\frac{843}{698}.
\]

The exhaustive principal-submatrix calculation proves
\[
 \max_{U\subsetneq V}v(A[U])=\frac25,
 \qquad
 \max_{U\subsetneq V}v(B[U])=\frac65.
\]

Thus both principal maxima require the entire graph, and
\[
 \boxed{
 3v(A)-P(B)=\frac5{8376}>0.
 }
\]

Primeness and strict superiority over every proper principal support therefore do not repair the all-oriented conjecture.

### 1.3. BARRIER — Additional exact counterexamples

The general four-vertex matrix is
\[
 A=
 \begin{pmatrix}
 0&9&8&6\\
 15&0&6&4\\
 2&6&0&15\\
 6&10&9&0
 \end{pmatrix}.
\]

Its violation is exactly \(2/105\).

The seventeen-vertex binary example takes steps
\[
 \{1,2,3,5,6,7,13\}
\]
modulo 17 and deletes \(2\to5\) and \(15\to1\).

It contains 96 directed triangles. Its best proper \(B\)-value is
\[
 \frac{54762}{45343}
 <
 \frac{29985897}{24782768}
 <
 3\frac{67925}{168248}.
\]

Independent duplication of vertices preserves both game values by aggregating probability masses over the duplicate classes. Every occupied induced support projects to an occupied base support.

Hence each counterexample extends to every larger order in its respective class.

### 1.4. PROVED — Completeness of the exact enumeration

For any nonnegative matrix \(M\) with \(P(M)=c>0\), choose a least-cardinality maximizing support \(U\).

Every optimal strategy on that support is strictly positive. Otherwise, restriction to its positive coordinates preserves the lower bound on every remaining row.

Choose an extreme optimal point of the ordinary game LP. Since none of the nonnegativity constraints are active, the simplex equality and all row inequalities must be active to define a vertex.

Therefore
\[
 M[U]x=c\mathbf1.
\]

The matrix \(M[U]\) is invertible. Indeed, suppose \(M[U]h=0\) with \(h\ne0\).

- If \(\mathbf1^Th\ne0\), perturb \(x\) in the direction reducing its total mass. Renormalization then improves the score.
- If \(\mathbf1^Th=0\), move to a boundary coordinate at unchanged score, contradicting minimality.

It follows that
\[
 \boxed{
 P(M)=
 \max_{\substack{U\ne\varnothing\\
 M[U]\text{ invertible}\\
 M[U]^{-1}\mathbf1>0}}
 \frac1{\mathbf1^TM[U]^{-1}\mathbf1},
 }
\]
with zero included as a possible value.

Every candidate in this formula is itself feasible, proving both directions.

The script uses fraction-free elimination with Python integers and checks exact divisibility.

For the twelve-vertex \(B\), the positive candidate counts, in increasing support order, are
\[
 (0,58,144,171,162,119,36,36,18,5,0,1).
\]

All 131,071 nonempty supports of the seventeen-vertex \(B\) were tested.

### 1.5. PROVED — Additional adversarial screen

At every order \(4,\ldots,20\), the standalone lab tests three further inputs in each of four classes.

| Additional screen | Certified successful comparisons |
|---|---:|
| Binary triangle-free intervals with deletions | 51/51 |
| Denser binary orientations with deletions | 51/51 |
| Fractional triangle-free intervals | 51/51 |
| General nonnegative matrices | 51/51 |

Floating-point LP solutions propose strategies. Rational arithmetic checks the resulting one-sided bounds.

All 204 additional inputs passed despite the exact counterexamples above. This explains why a large preliminary sweep can miss the obstruction.

## 2. PROVED — A finite substitution comparison equivalent to CH

Weighted OAI gives the stronger diagonal statement
\[
 \boxed{P(I+2A+A^T)=1}
\]
on every binary triangle-free oriented graph.

For rational weights, replace vertices by independent twins. At a Seymour vertex the first, second and incoming neighborhoods are disjoint, and the entire twin class of the root is outside those sets. Consequently some occupied row satisfies
\[
 x_i+2(Ax)_i+(A^Tx)_i\le1.
\]

Restricting to positive supports and taking limits proves the real-weight version. Singletons establish equality. The same argument gives \(P(2A+A^T)<1\).

Define
\[
 F_A(t)=P(3A+tI).
\]

The assertion \(F_A(1)=1\) for every triangle-free binary \(A\) is equivalent to CH(3).

A literal failure gives a strict closed-score witness at uniform weights. Conversely, given a strict closed-score witness, restrict to its positive support and round sufficiently large multiples of its masses to integers \(m_i\equiv1\pmod3\). Replace vertex \(i\) with a circular interval digraph of order \(m_i\) and internal degree \((m_i-1)/3\). Keep complete external joins.

The strict margins absorb the rounding and the one-unit internal degree loss. Internal triangles cannot wrap around an interval, and mixed triangles would project to forbidden closed walks.

A literal weak failure also becomes a strict ordinary outdegree failure by substituting directed four-cycles.

### Exact finite comparison

For a given base graph of order \(n\), set
\[
 H=n!3^n,\qquad k=4nH,\qquad N=3k+1.
\]

Let \(R\) be the circular interval on \(N\) labels with steps \(1,\dots,k\).

Then
\[
\boxed{
 F_A(1)=1
 \iff
 3v(D)\le P(2D+D^T)
 \quad\text{for every }D=A[U][R],\quad U\ne\varnothing.
}
\]

Here \(A[U][R]\) replaces every vertex of the induced base by \(R\).

**Proof.** Conditional strategies within the occupied blocks give
\[
 3v(D)=v\left(3A[U]+(1-1/N)I\right),
\]
using \(v(R)=k/N\) by regularity.

Every matrix
\[
 C=I+3A[U]
\]
has determinant congruent to 1 modulo three. Every coordinate of \(\operatorname{adj}(C)\mathbf1\) is likewise congruent to 1 modulo three.

The absolute determinant and the maximum absolute row sum of the adjugate are bounded by \(H\), by determinant expansion.

If \(F_A(1)>1\), the equalizer formula gives a margin of at least \(1/(nH)\). Decreasing the diagonal by \(1/N\) leaves a score above one on some induced base. Weighted OAI then contradicts the comparison.

Conversely suppose \(F_A(1)=1\). Write
\[
 u=1/N,\qquad F_A(1-u)=1-\epsilon,
 \qquad 0\le\epsilon\le u.
\]

On a least maximizing support,
\[
 Cx=(1-\epsilon)\mathbf1+ux.
\]

Multiplication by the adjugate gives
\[
 |\det C|x_i\ge1-2Hu\ge\frac12.
\]

Thus
\[
 \epsilon\ge u\min_i x_i\ge\frac{u}{2H},
\]
because \(Cx\) cannot exceed one in every coordinate.

Each substituted graph contains a transitive tournament of order \(k+1\). Descending powers of two give
\[
 P(2D+D^T)\ge1-\frac1{2^{k+1}-1}.
\]

Since \(2^{k+1}-1>2HN\), the comparison follows. \(\square\)

**OPEN.** This identifies an exact restricted family of the original minimax tests sufficient for CH. The universal comparison on that family remains unresolved.

## 3. BARRIER — Exact obstruction to the asymmetric seeded pruning engine

I inspected the [vendored OAI pruning definitions](../../../checkpoints/shen_extension/vendor/seymour/OAI/Combinatorics/SecondNeighborhood/PruningDefinitions.lean), matrix maps, generic-rank argument, [extremal compatibility](../../../checkpoints/shen_extension/vendor/seymour/OAI/Combinatorics/SecondNeighborhood/ExtremalCompatibility.lean), [extremal contradiction](../../../checkpoints/shen_extension/vendor/seymour/OAI/Combinatorics/SecondNeighborhood/ExtremalContradiction.lean), reduction, transitive blow-up and [Seymour adapter](../../../checkpoints/shen_extension/SeymourTransition.lean).

The indexed corpus already contains the asymmetric seed proposal and an obstruction to naive three-coordinate pruning in `three_family_obstruction_and_asymmetric_pair_gain_2026-11-02.md`.

The following calculation resolves the seeded objective explicitly on the transitive blow-up of a hypothetical minimal weighted CH failure.

### 3.1. PROVED — Geometry of the saturated base

Use \(E\) for the arc relation and Boolean products for relational composition.

A least-order strict weighted failure can be saturated by adding legal arcs. Every gap then admits a two-step path in each direction.

Every arc \(u\to v\) lies on a directed four-cycle.

Otherwise each predecessor \(w\) of \(u\) must hit \(v\). The reverse arc \(v\to w\) is forbidden by triangle exclusion, and a nonedge supplies a two-step path from \(v\) to \(w\), completing the assumed absent four-cycle.

Moving all mass of \(u\) to \(v\) and discarding \(u\) therefore preserves or improves every remaining closed score. This contradicts least order.

### 3.2. PROVED — The maximizing seeded pair

Take any base satisfying the preceding saturation and four-cycle properties.

Replace each vertex by a transitive tournament of arbitrary order \(m_i\ge2\).

Write

- \(G\) for the resulting relation.
- \(W\) for its internal ascending arcs.
- \(T=G\setminus G^2\) for arcs without a two-step shortcut.
- \(t\) for the number of base vertices with no incoming arc in \(E\setminus E^2\).

The set \(T\) consists exactly of internal consecutive links and last-to-first links over base arcs without two-step shortcuts.

In OAI notation, the two images are
\[
 LP=G^TP,\qquad RQ=QG.
\]

Require compatibility and the seeded inclusions
\[
 P\supseteq P_0=\Delta\cup G^T,\qquad
 Q\supseteq Q_0=\Delta.
\]

Maximize the OAI objective
\[
 |P|+|Q|+u,\qquad
 u=|\overline{LP\cup RQ}|.
\]

An explicit maximizer is
\[
 \boxed{
 P_*=P_0\cup T,\qquad Q_*=\Delta\cup W.
 }
\]

Its exact complement gain is
\[
 \boxed{
 |\overline{R^2Q_*}|+
 |\overline{L^2P_*}|-
 |P_*|-|Q_*|-2u_*=-t.
 }
\]

**Proof.** The seed covers precisely the off-diagonal.

Compatibility with the seed gives
\[
 P\subseteq\overline{G^2},\qquad
 Q\subseteq\overline{(G^2\cup G^3)^T}.
\]

Saturation and the four-cycle property imply
\[
 P=P_0\cup L_0,\qquad
 Q=\Delta\cup W'\cup M_0^T
\]
for \(L_0,M_0\subseteq T\) and \(W'\subseteq W\).

The tails of \(L_0\) and \(M_0\) must be disjoint, since two links with a common tail would conflict.

The newly covered diagonal consists exactly of their heads. Therefore the objective increase is bounded by
\[
 |W|+|T|-|\operatorname{heads}(T)|,
\]
using monotonicity of the number of links minus the number of their distinct heads.

The displayed pair attains this bound. Indeed \(RQ_*=G\), and an intersection with an image from \(T\) would give a forbidden two-step shortcut.

Exactly \(t\) first clones have no incoming link in \(T\). Hence \(u_*=t\).

For the complement candidates,
\[
 \overline{R^2Q_*}=\overline{G^2}=P_*.
\]

The right candidate contains \(Q_*\). For an internal ascending pair \((i,s)\), a new exclusion would require \((p,s)\in T\) and \(p\to\cdot\to i\). But \(p\) must be the immediate predecessor of \(s\) in its block, with \(i\le p\), which is impossible. A new diagonal exclusion would shortcut a link in \(T\).

An extra right candidate \((i,p)\) requires \(p\to i\in T\) and no incoming link at \(p\), since any \(q\to p\in T\) would exclude it via \(q\to p\to i\).

Each such \(p\) is first in its block and has exactly one outgoing link in \(T\), namely its link to the second clone. Its reverse survives since the link has no two- or three-step shortcut.

There are precisely \(t\) extras. The complement gain is therefore \(t-2t=-t\). \(\square\)

**BARRIER.** The direct strict complement-gain argument cannot succeed at this maximizer. The calculation accommodates heterogeneous clone counts and thus arbitrary rational base weights. Swapping coordinates and families gives the corresponding obstruction for the other proposed seed.

## 4. PROVED — A different weighted application of OAI pruning

This is the strongest positive result of the investigation.

Let \(F\) denote the ordered distinct nonedges, and for a probability vector \(x\) define
\[
 m(S)=\sum_{(i,j)\in S}x_ix_j.
\]

For marked arcs \(S\subseteq E\), define
\[
 X(S)=F\cap SE,\qquad Y(S)=F\cap ES.
\]

These record two-step gap paths according to whether the first or second arc is marked.

Put
\[
\begin{aligned}
 f(S)&=m(S)-m(X(S)),\\
 \alpha&=\max_{S\subseteq E}f(S),\\
 \beta&=\max_{S\subseteq E}\big[m(S)-m(Y(S))\big].
\end{aligned}
\]

These are forward and reverse weighted Hall deficits.

Define the coupled maximum
\[
 M=
 \max_{\substack{P,Q\subseteq E\\
 X(P)^T\cap X(Q)=\varnothing}}
 \big[f(P)+f(Q)\big].
\]

### Theorem

For every triangle-free oriented graph and every probability law,
\[
 \boxed{
 x^T(I+3A-J)x+\beta
 \ \le\ M\ \le\ 2\alpha.
 }\tag{1}
\]

### 4.1. PROVED — The two-relation and weighted pruning extension

The two-relation generalization follows directly from the existing OAI theorem by placing the two relations on disjoint copies of their vertex sets and taking pair families in the cross rectangle.

The two composite matrix entries are both
\[
 a_{pi}b_{sj}
\]
between \((p,j)\) and \((i,s)\). The factorizations through \(Z\) and \(H\) work with distinct relations.

The [composite rank bound](../../../checkpoints/shen_extension/vendor/seymour/OAI/Combinatorics/SecondNeighborhood/CompositeRankBound.lean) and [kernel conflict](../../../checkpoints/shen_extension/vendor/seymour/OAI/Combinatorics/SecondNeighborhood/KernelConflict.lean) supply the augmented matching argument underlying [OAI pruning](../../../checkpoints/shen_extension/vendor/seymour/OAI/Combinatorics/SecondNeighborhood/Pruning.lean).

For rational product weights, independently blow up the two coordinate copies. Apply pruning to the clone rectangle. Select one representative uniformly for each base coordinate in each copy.

Compatibility and protected members survive. Expected weighted deletions equal normalized clone deletions. An uncovered clone corner remains uncovered when only selected witnesses are available, so the expected uncovered charge can only increase.

Some selection therefore satisfies the weighted deletion bound. Real weights follow from continuity and the finiteness of possible retained families.

Taking \((A,A^T)\) with both diagonals is problematic because each original arc already produces a conflict.

### 4.2. PROVED — Proof of (1)

Choose \(S\) attaining \(\beta\).

Apply weighted pruning to
\[
 (R,C)=(E^T,S)
\]
and write the resulting families as \((P^T,Q)\).

A conflict is precisely a directed four-cycle
\[
 j\to p\to i\to s\to j
\]
with \(i\to s\in S\).

Its two corners \((p,s)\) and \((i,j)\) are gaps by triangle exclusion. Moreover, the former lies in \(Y(S)\).

The retained gap images \(X(P)^T\) and \(X(Q)\) are disjoint.

Let \(u\) be the weighted mass of uncovered conflict corners. The OAI deletion bound yields
\[
 m(P)+m(Q)\ge m(E)+\beta-u.
\]

The disjoint retained images satisfy
\[
 m(X(P))+m(X(Q))\le m(F)-u.
\]

Subtracting cancels the uncovered charge exactly:
\[
 f(P)+f(Q)\ge m(E)-m(F)+\beta.
\]

Finally,
\[
 m(E)-m(F)=x^T(I+3A-J)x.
\]

The upper bound \(M\le2\alpha\) is immediate from the definition. \(\square\)

This uses the actual OAI pruning deletion bound, beyond the good-vertex theorem.

### 4.3. PROVED — Exact polynomial-size LP for the coupled maximum

The value \(M\) is the optimum of
\[
 \max\quad
 2\left(
 \sum_{ij\in E}x_ix_j s_{ij}
 -
 \sum_{ik\in F}x_ix_k z_{ik}
 \right)
\]
subject to
\[
\begin{aligned}
 0&\le s_{ij},z_{ik}\le1,\\
 s_{ij}&\le z_{ik}
 &&\text{if }i\to j\to k,\ (i,k)\in F,\\
 z_{ik}+z_{ki}&\le1.
\end{aligned}
\]

A compatible pair supplies the average of its two indicator systems.

Conversely, choose a uniform random \(0<r<1\), and retain arcs whose variables exceed \(r\) and \(1-r\), respectively. Opposite gap images cannot both occur.

The expected sum of the retained scores is at least the LP objective. This proves exactness and half-integral attainment.

### 4.4. PROVED — Higher-cutoff extension

At cutoff \(q\ge3\), take
\[
 h=\left\lfloor\frac{q-1}{2}\right\rfloor
\]
and let \(D\) be positive reachability through length \(h\).

Let \(F\) now consist of distinct ordered pairs admitting no path of length at most \(q-h-1\) in either direction.

Use
\[
 X(S)=F\cap SD,\qquad Y(S)=F\cap DS.
\]

Each conflict corner has paths of length at most \(h+1\) in both directions. A shorter return would violate the cutoff hypothesis.

The same proof gives
\[
 m(E)-m(F)+\beta\le M\le2\alpha.
\]

**OPEN.** General CH requires additional control of the reachability layers connecting \(m(E)-m(F)\) to the degree threshold.

## 5. PROVED — A simultaneous obstruction for minimal unrestricted CH failures

Introduce the interpolation
\[
 C_t=I+(2+t)A+(1-t)A^T,
 \qquad 0\le t\le1.
\]

OAI controls \(t=0\), and the desired closed CH inequality is at \(t=1\).

Suppose CH fails. Choose the smallest order over all triangle-free graphs and all interpolation parameters admitting
\[
 v(C_t)>1.
\]

Saturate such a graph by adding legal arcs, which cannot decrease the game value.

There exists an interior parameter with
\[
 \lambda=v(C_t)>1,\qquad \lambda'>0.
\]

To see this, on a strict interval put \(K=C_t-J\). If \(Kv\ge0\) and \(v\) has a negative coordinate, move from a positive strict witness along \(v\) until its first zero. Restricting to the surviving support contradicts minimality.

Applying this argument to both signs of nullvectors and then to inverse columns proves
\[
 K^{-1}\ge0.
\]

Normalizing \(K^{-1}\mathbf1\) and \(K^{-T}\mathbf1\) produces positive primal and dual laws \(x,p\) satisfying
\[
 C_tx=C_t^Tp=\lambda\mathbf1.
\]

The game value is rational in \(t\) on each strict interval. Continuity, the OAI endpoint bound and the mean value theorem give the desired rising interior point.

The graph is prime. Otherwise a proper nontrivial module admits an internal row scoring at most its total mass by minimality. Contract the module to that representative, preserving exterior scores and maintaining or improving the representative's score.

The graph is strongly connected as well. Restricting to a proper terminal component would retain strictness, because each outside unit contributes at most \(1-t\) to a row of that component.

### 5.1. PROVED — The exact derivative obstruction

Write \(d=p-x\) and let \(F\) also denote the binary gap matrix.

Differentiation gives
\[
 \lambda'=p^T(A-A^T)x.
\]

Expanding the two equalizer identities gives
\[
 d^TC_td=(1+2t)\lambda'.
\]

Since \(d^T\mathbf1=0\), this yields
\[
 \boxed{
 \lambda'=
 -\frac{d^T(I+3F)d}{2(1+2t)}>0.
 }\tag{2}
\]

Thus any least interpolation failure necessarily has a negative gap quadratic form in its actual primal-dual difference direction.

For comparison, the uncompleted family \((2+t)A+(1-t)A^T\) on the twelve-vertex counterexample has exact endpoint derivatives
\[
 \frac{2565}{487204},\qquad -\frac5{5184}.
\]

Its positive full-support equalizers persist locally at both endpoints. Consequently a general monotonicity argument cannot establish the proposed minimax inequality.

### 5.2. PROVED — The additional Hall-deficit requirement

Apply (1) to both \((A,x)\) and \((A^T,p)\).

In both orientations,
\[
 \boxed{M-\beta\ge\lambda-1>0.}\tag{3}
\]

There is a more precise description of the obstruction.

Set
\[
 o=Ax,\qquad i=A^Tx,\qquad g=Fx,\qquad
 \delta=\lambda-1.
\]

Define the excess Hall deficits
\[
\begin{aligned}
 h_+&=\alpha-\sum_jx_j(o_j-g_j)_+,\\
 h_-&=\beta-\sum_jx_j(i_j-g_j)_+.
\end{aligned}
\]

Both are nonnegative, since one can choose a whole or empty star independently at each vertex.

Put \(v_j=o_j-i_j\). The equalizer equations give
\[
 o_j-g_j=\delta-tv_j,\qquad
 i_j-g_j=\delta-(1+t)v_j.
\]

Using \(\sum_jx_jv_j=0\) in (1) now gives
\[
\boxed{
\begin{aligned}
 2h_+-h_--(2\alpha-M)
 &\ge
 \sum_j x_j\big[
 ((1+t)v_j-\delta)_+\\
 &\hspace{48pt}-2(tv_j-\delta)_+
 \big]\\
 &>0.
\end{aligned}
}\tag{4}
\]

Every summand in brackets is nonnegative for \(0<t<1\).

Weighted OAI supplies an occupied row with \(o_j\le g_j\), hence \(tv_j\ge\delta\). Its summand is
\[
 (1-t)v_j+\delta>0.
\]

This proves strictness.

A hypothetical counterexample must therefore have enough proper-subset Hall deficiency to overcome both its reverse deficiency and the loss imposed by incompatible opposite gap images. This is required simultaneously in the two orientations.

## 6. BARRIER — Saturation and positive derivative alone are insufficient

Consider the heterogeneous substitution
\[
 C_4[C_8^{\{1,3\}},1,1,1].
\]

It has eleven vertices and is saturated and triangle-free.

Label the eight-vertex block first, followed by the three successive singleton blocks.

At \(t=1\), use integer masses
\[
 w=(\underbrace{20,\ldots,20}_{8},167,158,161),
\]
and let the reverse law exchange 167 and 161.

Both have total mass 646, and both closed-score vectors are constantly 641.

The derivative numerator is positive:
\[
 p^T(A-A^T)w=24
\]
with the unnormalized reverse masses \(p\).

The script certifies the following exact quantities in units of \(1/646^2\).

| Quantity | Integer numerator |
|---|---:|
| \(m(E)-m(F)\) | \(-3230\) |
| \(\alpha\) | \(1598\) |
| \(\beta\) | \(1586\) |
| \(M\) | \(2880\) |

In particular,
\[
 M>\beta.
\]

This holds in both orientations. The script checks the paired LP optimum using matching integer primal and dual certificates.

By continuity, the strict signs persist just inside the interpolation interval.

The graph has a nontrivial module. Hence this example blocks an attempted global proof based solely on saturation, positive equalizers and positive derivative. The prime restriction remains available.

## 7. OPEN — The remaining one-shot mathematical obligation

The strongest surviving global route from this investigation is to establish
\[
 \boxed{
 M(A,x)\le\beta(A,x)
 \quad\text{or}\quad
 M(A^T,p)\le\beta(A^T,p)
 }
\]
at the prime, saturated rising configurations of Section 5.

Either inequality would contradict (3) immediately.

Equivalently, a proof that the strict Hall-deficit requirement (4) cannot coexist with the negative gap direction (2) in both orientations would suffice.

I have not established either assertion.

The exact counterexamples rule out the wider minimax claims. The explicit negative seeded gain rules out the direct complement-growth maneuver at that maximizer. The unseeded rank inequality supplies an additional global constraint, but its missing reverse comparison remains unresolved.

## 8. PROVED — Verification record

Run from the requested directory.

```bash
OPENBLAS_NUM_THREADS=1 \
python3 -B astra_oai_lab.py
```

| Verification | Result |
|---|---|
| Four-vertex general counterexample | PASS |
| Seven-vertex triangle-free fractional counterexample | PASS |
| Twelve-vertex binary counterexample | PASS |
| Seventeen-vertex binary counterexample | PASS |
| Exhaustive principal-support certificates | PASS |
| Independent-clone extensions through order 20 | PASS |
| Circular and transitive substitution identities | PASS |
| Seeded transitive blow-up calculations | PASS |
| Weighted Hall comparisons | PASS |
| Paired LP primal-dual certificates | PASS |
| Skew derivative identities | PASS |
| Additional 204-input comparison screen | PASS |
| **Process exit code** | **0** |

The run took approximately nine seconds. The script is self-contained and uses no external data files.

The least-support and substitution arguments build on [Turn 60](../dag_turn60_global_datg.md) and the [previous Astra closure report](../astra_closure/astra_closure_report.md). The pruning argument uses the vendored [OAI theorem](../../../checkpoints/shen_extension/vendor/seymour/OAI/Combinatorics/SecondNeighborhood/Pruning.lean) directly. I make no priority claim.

---

**Final verdict — OPEN.** Unrestricted CH(3) and general CH remain unresolved by this work. The principal concrete advances are the exact refutation of the broad minimax conjecture, the explicit seeded-pruning obstruction, and the weighted coupled Hall inequality (1).