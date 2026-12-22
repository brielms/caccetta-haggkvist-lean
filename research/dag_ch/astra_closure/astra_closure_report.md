# Astra Closure Report — Global cubic and semidefinite reductions

**OPEN — Unrestricted CH(3) remains unproved.** I obtained an exact global reduction that applies at every cutoff \(q\ge3\), together with a separate reduction of Target C that respects arbitrary heterogeneous substitutions. Neither argument establishes the final universal inequality.

**PROVED — Verification completed with `EXIT=0`.**

- [Standalone Python verification script](astra_closure_lab.py)
- [Mathematical report](astra_closure_report.md)

The mathematical proofs below have not been formalized in Lean. All verification uses exact rational arithmetic. No files outside the requested workspace were modified.

## 1. PROVED — A cubic equivalent to CH at every cutoff

Fix \(q\ge3\). Call a loopless oriented graph \(A\) legal if it contains no directed cycle of length at most \(q\).

Define
\[
K=I+qA-J,\qquad \gamma=\frac1{4(q-1)}.
\]

For a probability vector \(x\) and \(0\le h\le q-1\), put
\[
p=(h\mathbf1-Kx)_+.
\]

Consider the single global functional
\[
\boxed{
f_q(A,x,h)=\sum_i x_i p_i^2-\gamma h^3.
}\tag{1}
\]

**Theorem.** CH at cutoff \(q\) is equivalent to \(f_q\ge0\) on every legal graph. Moreover, a failure admits a prime saturated legal graph with all \(x_i,p_i>0\), at a stationary point of the ordinary cubic obtained by removing the positive parts.

### Proof

A literal counterexample gives \(Kx>0\) at uniform weights.

Conversely, suppose \(Kx>0\). Restrict to positive support and round sufficiently large multiples of the weights to integers \(m_i\equiv1\pmod q\). Strictness persists. Replace each vertex by a cyclic interval of order \(m_i\) and internal degree \((m_i-1)/q\), retaining complete external joins.

Every new outdegree multiplied by \(q\) is at least the total order. No internal walk of at most \(q\) positive steps can wrap around its interval. A mixed short cycle would project to a nonempty closed walk of length at most \(q\) in the original graph. This gives the weighted equivalence used in [Turn 60, §1](../dag_turn60_global_datg.md).

A strict witness immediately makes (1) negative for sufficiently small \(h>0\).

For the converse, minimize a negative instance over the compact simplex and threshold interval. Remove zero coordinates.

At \(h=0\) the objective is nonnegative. At \(h=q-1\), orientation gives
\[
x^TKx\le q/2-1,
\]
so Jensen yields
\[
\sum x_i p_i^2\ge q^2/4>\gamma(q-1)^3.
\]

Consequently the minimizing threshold is interior. Define
\[
v_i=x_i p_i,\qquad \ell=\sum_i v_i.
\]

Threshold stationarity gives
\[
2\ell=3\gamma h^2>0.
\]

Weight stationarity makes \(p^{\circ2}-2K^Tv\) constant. Pairing with \(x\) identifies this constant as \(3f_q\). Therefore

\[
\boxed{
K^T(v/\ell)=
\frac{p^{\circ2}-3f_q\mathbf1}{2\ell}>0.
}\tag{2}
\]

This is an explicit strict weighted counterexample on the reversed graph. Reversal preserves legality.

The differentiation is valid even at clipping points because \(t_+^2\) is continuously differentiable. \(\square\)

### Minimality

Choose the least order admitting a strict weighted witness. Saturate by adding legal arcs.

Every proper nonsingleton module \(S\) has some \(i\in S\) satisfying
\[
x_i+q\,x(O_i\cap S)\le x(S),
\]
since otherwise the restriction to \(S\) gives a smaller witness.

Merge \(S\) into that representative with mass \(x(S)\). Exterior scores remain unchanged, and the merged score is at least the previous score at \(i\). This contradicts minimality.

Thus the support is prime.

Minimizing (1) on this support cannot produce a zero \(x_i\) or \(p_i\), since (2) would yield a smaller strict witness after restriction.

This removes the clipping entirely at a least failure.

## 2. PROVED — An exact semidefinite formulation

Write
\[
z=(x,h),\qquad a=(\mathbf1,0),\qquad a^Tz=1.
\]

Let \(T\) denote the symmetric trilinear tensor obtained by polarization of
\[
T[z,z,z]
=\sum_i x_i\big(h-(Kx)_i\big)^2-\gamma h^3.
\tag{3}
\]

Use the contractions
\[
T[z]_{ij}=\sum_kT_{ijk}z_k,\qquad
T[Z]_i=\sum_{jk}T_{ijk}Z_{jk}.
\]

### Positive definite tangent Hessian

At a least failure, the Hessian \(6T[z]\) is positive semidefinite on \(a^\perp\).

Suppose a nonzero tangent direction has zero quadratic coefficient. Its linear coefficient vanishes by stationarity. Its cubic coefficient must also vanish, since otherwise one of the two locally feasible directions decreases the objective.

The polynomial is therefore constant along that line.

Continue until the first boundary of the simplex, the threshold interval, or the region \(p>0\). Compactness guarantees an endpoint. Each possibility contradicts §1.

Hence
\[
\boxed{T[z]|_{a^\perp}\succ0.}
\]

There is at most one stationary point with this property for a fixed polynomial. Between two such points the affine Hessian remains positive definite on the tangent space, so the directional derivative along their segment cannot vanish at both endpoints.

### The affine matrix system

For each prime saturated legal graph, consider the following system in \(Z=Z^T,z,\lambda\).

\[
\boxed{
\begin{aligned}
Z&\succeq0,\\
Za&=z,\qquad a^Tz=1,\\
T[Z]&=\lambda a,\\
P&:=T[z]-\lambda aa^T\succeq0,\\
x&>0,\qquad 0<h<q-1,\\
h\mathbf1-Kx&>0,\qquad\lambda<0.
\end{aligned}
}\tag{4}
\]

One may additionally impose strict tangent positivity.

Every constraint is affine or a linear matrix inequality.

**Theorem.** CH at cutoff \(q\) fails exactly when some prime saturated legal graph admits a solution of (4).

### Proof of exactness

A least negative minimum supplies
\[
Z=zz^T,\qquad\lambda=f_q.
\]
Stationarity and homogeneity give \(T[z]z=\lambda a\). Decomposing vectors into a tangent component and a multiple of \(z\) proves \(P\succeq0\).

Conversely, any feasible point satisfies
\[
\begin{aligned}
\operatorname{tr}(PZ)
&=z^TT[Z]-\lambda a^TZa\\
&=0.
\end{aligned}
\]

Since both matrices are positive semidefinite, their product vanishes. This follows from the squared Frobenius norm of the product of their square roots.

Consequently
\[
Pz=PZa=0,
\]
and hence
\[
T[z,z,z]=\lambda<0.
\]

Under strict tangent positivity, \(\ker P=\mathbb Rz\), forcing \(Z=zz^T\).

Thus the lifted semidefinite system has **no rank relaxation gap**. Equation (2) then recovers an actual weighted counterexample. \(\square\)

## 3. OPEN — The single missing certificate

The remaining universal lemma for this route is the following.

For every prime saturated legal graph admitting a normalized stationary point of (3) in the strict region of (4), with positive definite tangent Hessian, establish the existence of a real vector \(w\) satisfying

\[
\boxed{
a^Tw=1,\qquad T[w]\succeq0.
}\tag{5}
\]

Here the stationary-point hypotheses do not impose a sign on \(\lambda\). No coordinate positivity is required of \(w\).

**PROVED — Exact equivalence of the certificate and the required sign.**

For such a stationary point,
\[
z^TT[w]z=w^TT[z]z=\lambda.
\]

Thus (5) implies \(\lambda\ge0\).

Conversely, if \(\lambda\ge0\), choosing \(w=z\) works because
\[
T[z]=P+\lambda aa^T\succeq0.
\]

The unresolved mathematical task is constructing (5) from the forbidden-cycle hypothesis. The tangent Hessian alone leaves the normal direction uncontrolled.

This formulation applies directly to every cutoff. It supplies no unconditional closure at any cutoff.

## 4. PROVED — Exact substitution reduction for Target C

For an arbitrary hard oriented graph \(A\) with zero diagonal, allow nonnegative masses \(y\) of total \(m\). Write \(o=Ay\).

Define
\[
J_0(w,b)=w\left((b-w)_+^2+
                  \frac13(b-3w)_+^2\right)
\]
and
\[
\boxed{
\mathcal D_A(y,b)
=8T_3(A,y)+
\sum_iJ_0(y_i,b-3o_i)-J_0(m,b).
}\tag{6}
\]

**Theorem.** Target C is equivalent to universal nonnegativity of (6).

### Exact composition law

Substitute arbitrary oriented graphs \(B_i\) of respective total masses \(y_i\) into \(A\), retaining complete external joins. Then
\[
\boxed{
\mathcal D_{A[B_i]}((y^{(i)})_i,b)
=
\mathcal D_A(y,b)+
\sum_i\mathcal D_{B_i}(y^{(i)},b-3o_i).
}\tag{7}
\]

Indeed, every directed triangle is internal or visits three distinct blocks. The external scores shift each internal parameter by \(3o_i\). The intermediate \(J_0\) terms cancel exactly.

This handles heterogeneous masses and arbitrary internal structures.

For \(b\le m\) the sign is immediate. For \(b\ge3m\), the slope is
\[
4(m^2-\sum_i y_i^2-2y^TAy)\ge0.
\]
Homogeneity therefore reduces the problem to \(m=1\) and \(1\le b\le3\).

### From Target C to (6)

For a probability kernel \(C\), define
\[
L_b=8T_3(C,x)+\frac43\sum_i x_i(b-3s_i)^2.
\]

Direct expansion gives
\[
\boxed{
L_b-(b-1)^2
=4\Phi+\frac13(b-12\bar s+3)^2.
}\tag{8}
\]

For \(\bar s<1/3\), Jensen gives \(L_b\ge(b-1)^2\). Otherwise Target C gives the same conclusion.

For each outer vertex of mass \(w\), put \(t=b-3o_i\). If \(t<0\), trim its external row proportionally to score \(b/3\). This preserves or decreases the external triangle term.

The optimal internal cost is exactly
\[
\min_{0\le u\le w/2}
4w\left[(3u-w)_+^2+\frac{(t_+-3u)^2}{3}\right]
=J_0(w,t).
\]

Differentiating the two pieces gives the minimizer
\[
u=\min\left\{\frac{t_+}{3},
\frac{3w+t_+}{12},\frac w2\right\}.
\]

Finite half-diagonal circular intervals approach this cost. On \(N\) equal positions with \(k\) forward steps, their normalized score is \((k+1/2)/N\) and twice their triangle trace is
\[
\frac{1/4+(3k-N+1)_+(3k-N+2)_+}{N^2}.
\]
The formula follows by counting three positive cyclic increments summing to \(N\), together with diagonal returns.

Taking odd \(N\to\infty\) and \(k=\lfloor Nu/w\rfloor\) gives the required internal cost. Two-class mixed triangles are impossible.

Applying (8) to these finite fillings and passing to the limit proves (6).

### From (6) to Target C

For fixed \(W=C+C^T\), the given identity
\[
\Phi=3S_{\mathrm{out}}+3\operatorname{Var}(Gx)-Z
\]
is affine in each pair's orientation split, since \(G_{ii}=0\). Choose a cheaper endpoint for each pair.

Split each target class at its incoming rates on a unit interval. Each outside source hits precisely the corresponding initial fraction. Keep internal rates half.

All scores and the triangle trace are preserved. Three distinct classes use independent target coordinates, and two-class triangles are impossible. Orient the within-class pairs by the same affine argument.

This reduces Target C to hard off-diagonal orientations with half diagonal. Smaller diagonals can first be handled by replication and passage to the limit.

For \(C=A+I/2\), choosing \(u=w/2\) in the scalar comparison gives
\[
\mathcal D_A(x,b)\le L_b-(b-1)^2.
\]

At \(\bar s\ge1/3\), take \(b=12\bar s-3\in[1,3]\) in (8). This proves the converse. \(\square\)

### Consequence for minimal failures

Equation (7) forces a smallest negative instance of (6) to be prime.

On each region determined by the signs of the positive-part arguments, (6) is cubic after homogenization. At a minimizing boundary point, retain the squares whose arguments vanish. This gives a touching polynomial upper bound.

Choose a minimizer maximizing the number of vanishing arguments. A null tangent direction would force the selected cubic to be constant. Every zero argument must remain zero along that direction, since otherwise the true objective decreases strictly on one side. Continuing reaches another vanishing argument or a forbidden boundary.

Thus the positive definite tangent reduction of §2 applies to this piecewise-cubic problem as well.

**OPEN.** The universal sign of (6) remains unresolved.

## 5. PROVED — Verification record

The standalone script executed successfully with the requested interpreter.

```bash
OPENBLAS_NUM_THREADS=1 \
python3 -B \
astra_closure_lab.py -o astra_closure_report.md
```

| Exact arithmetic check | Result |
|---|---|
| Scalar internal-cost optimization | PASS |
| Circular interval trace formula | PASS |
| Finite purification of soft kernels | PASS |
| Unequal circular fillings and external trimming | PASS |
| Heterogeneous substitution identity | PASS |
| Cubic expansion and gradient identities | PASS |
| Semidefinite trace orthogonality | PASS |
| Stationary Target C values \(0\) and \(8/27\) | PASS |
| All-cutoff cubic identities for \(q=3,\ldots,7\) | PASS |
| Deliberately ineligible negative control containing triangles | PASS |
| **Process exit code** | **0** |

These checks verify the algebra and finite examples. They do not certify universal positivity.

---

**Final verdict — OPEN.** The exact missing step is the semidefinite certificate (5) on legal supports. I did not establish that certificate, so unrestricted CH(3) and all-\(q\) CH remain open.