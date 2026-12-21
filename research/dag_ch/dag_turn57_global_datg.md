# Turn 57 · The Fredholm trace floor and the failure of balanced link cuts

**OPEN · Global status.** I have no proof or counterexample for the unrestricted Fredholm–binomial inequality. Unrestricted CH(3) and all-cutoff Caccetta–Häggkvist remain open here.

**PROVED · What survives the audit.** The circular calculation has a positive expansion over *all* windings. The coefficient of the cubic trace is best possible at every cutoff, even allowing arbitrary fixed higher coefficients. The inequality holds on all rank-one inputs, full tournament kernels, ordinary weighted tournaments and a spectral class including row-regular soft tournaments. A single series with a tree substitution gives all supercritical coefficients. An auxiliary inequality with a separate trace parameter is closed under unequal tight cyclic substitution. There is a uniform paid cut criterion for the original conjecture and a second-order interaction test.

**KILLED · A separate conclusion.** The row-constrained neighborhood MaxCut inequality of [Turn 56 §6](dag_turn56_global_datg.md) fails. A 12-cell example costs \(11+10\) against a requirement of \(22\). It lifts to an infinite family of ordinary outregular examples strictly above \(1/3\). The degrees into the vertices are unequal. The doubly regular restriction remains open.

**PROVED · Conventions.** Each label covers its statement and proof until the next label. “BARRIER” identifies a limitation. The [standalone lab](dag_turn57_global_datg_lab.py) checks finite witnesses, polynomial identities and search results using integers, rationals and symbolic arithmetic. General parameter claims are proved below.

## 1. PROVED · The exact test and its implications

Take \(q\ge3\), \(x_i>0,\ \sum x_i=1,\ X=\operatorname{diag}(x)\), and \(0\le C,\ C+C^T\le J\). Allow any diagonal in \([0,1/2]\). This includes both requested conventions and permits downward row scaling. Write
\[
 M=CX,\quad a=\min_i(Cx)_i,\quad b=qa-1,\quad h=b_+,\quad T_j=\operatorname{tr}(M^j).
\]
Use both normalizations
\[
 L_q(t)=\sum_{j=3}^q\binom qj(j-1)!\,t^{q-j}T_j,\qquad
 G_q(t)=\frac{L_q(t)-t^{q-1}}{q!},\qquad D=G_q(h).                 \tag{1}
\]
Constant powers include \(0^0=1\). Only \(b>0\) is in question. A decrease in rates at fixed score cannot increase the return part. In particular one may scale rows to the minimum. We also use nonatomic probability kernels with the traces defined by cyclic integrals.

If all returns through length \(q\) vanish on a loopless oriented graph, (1) forces \(a\le1/q\). The boundary needs care. In the literal finite case \(n=qd\), substitute a directed cycle of length \(q+1\) inside each vertex, with complete external joins. There is still no short cycle, and the minimum degree becomes at least \((q+1)d+1\). This gives the strict contradiction. The same substitution adds \(x_i/(q+1)>0\) at every old atom of a positive finite law. Thus (1) would imply the strict finite weighted and literal versions. For general digraphs, loops and two-cycles have already settled the conclusion.

### 1.1. PROVED · Exact adverse audit

The following are counts of tests with \(qa>1\), counting repeated controls. The first sweep uses \(3\le n\le15\), including every choice of a direction or a gap at each pair of opposite cyclic steps. Involutions are unused. Both diagonal settings are tested. The weighted and nonsymmetric controls include unequal scores. The back-arc family orients the linear order forward except for the edge joining its endpoints.

| Family | Tests | Family | Tests |
|---|---:|---|---:|
| Finite intervals | 964 | All cyclic step choices | 52,008 |
| Unequal interval weights | 1,437 | Paley | 50 |
| Bipartite | 210 | Tripartite | 341 |
| Back arc | 855 | Other soft pairs | 497 |
| Cycle towers | 96 | Unequal towers | 88 |
| Alternating four cells | 78 | Single-row perturbations | 1,120 |

For the row perturbations use \(q=4,\ldots,8\), \(n=q+3,2q+1,3q-1\), \(d=\lfloor n/q\rfloor+1\). Starting with the interval, move half or all of one arc to any gap in its row. Translation reduces the edited row to zero. The lab separately tests all one-step cycles \(3\le r\le q\le16\) with both diagonals and three mass patterns. The grids and seeds are in the code. Every tested defect is nonnegative. No floating result from the GPU search enters a proof.

**BARRIER.** This audit does not optimize over the space of kernels. Even among circulants the step enumeration covers only the stated orders and choices.

## 2. PROVED · All windings, exact equality and sharpness

### 2.1. PROVED · The circular interval at every density

Take successor distances in \((0,a)\) on the unit circle, \(0<a\le1/2\). The inclusion-exclusion formula in the question is the contribution at winding **one**. The full formula is
\[
 (j-1)!\,T_j=\sum_{m\ge1}\sum_{r=0}^j(-1)^r\binom jr
                       ((j-r)a-m)_+^{j-1}.                      \tag{2}
\]
Indeed the \(j\)-fold convolution of the interval indicator is evaluated at all positive integers. The slice at \(m\) can be reflected to the deficit \(ja-m\). Integrate the simplex with all \(j\) coordinates at most \(a\) by inclusion-exclusion, then differentiate its volume in the slice parameter. Only finitely many windings contribute. Already \(j=5,a=1/2\) has a second winding.

For \(h=qa-1>0\) the result after summing is
\[
 \boxed{\displaystyle L_q(h)=
 \sum_{\substack{m\ge1,\ 3\le k\le q\\ka>m}}
 \binom qk(ka-m)^{k-1}\big((q-k)a+m-1\big)^{q-k}.}             \tag{3}
\]
Set \(k=j-r\) in (2). For each positive \(ka-m\), necessarily \(k\ge3\), and the remaining binomial sum is \((h-(ka-m))^{q-k}\). Every term is nonnegative. The term \(m=1,k=q\) equals \(h^{q-1}\). For \(qa>1\), equality holds exactly when \((q-1)a\le1\). Above that window \(m=1,k=q-1\) contributes strictly, and inside it no other term can occur. Below or at \(1/q\) there is no return of length \(q\) of positive measure.

### 2.2. PROVED · The cubic coefficient is forced for each \(q\ge4\)

Consider fixed real coefficients \(d_j\) in the factorial normalization, with \(d_q=1\). The latter is the smallest possible by the equality window in (3), where all earlier returns vanish. Then necessarily
\[
                              d_3\ge\binom q3 .                  \tag{4}
\]
This also holds for a universal inequality restricted to finite half-diagonal kernels. Use \(n=qd-D_0\), integer \(0<D_0<d\), steps \(1,\ldots,d\) and diagonal \(1/2\). Write \(t=nh=D_0+q/2\). No shorter return can change cells. A \(q\)-return either stays put or has step deficits summing to \(D_0\). Hence
\[
 n^{j-1}T_j=2^{-j}\quad(3\le j<q),\qquad
 (q-1)!\,n^{q-1}T_q=
          \prod_{\ell=1}^{q-1}(t+\ell-q/2)+(q-1)!2^{-q}.
\]
The centered offsets sum to zero. Their squared sum is \(q(q-1)(q-2)/12\), so the coefficient at \(t^{q-3}\) in the product is \(-\binom q3/4\). Multiplying the proposed defect by \(n^{q-1}\), the only compensator at this degree is \(d_3/4\). Take \(D_0\to\infty,\ d=2D_0\). This proves (4) whatever the fixed coefficients between 3 and \(q\). The same necessity holds for zero-diagonal soft inputs by equally replicating each cell and clearing only the individual diagonal, which changes every fixed trace and the minimum score by \(o(1)\).

**KILLED · Shifted binomials.** The choice \(\binom{q-1}{j-1}\) fails for every \(q\ge4\). At four, the four-cycle with half diagonal has factorial defects \(-1/512\) for the shifted test and \(3/512\) for (1). Equation (4) makes no uniqueness claim about the intermediate coefficients.

## 3. PROVED · All-cutoff comparison classes

### 3.1. PROVED · A cubic sufficient condition and rank one

The condition \(T_3\ge a^3\) alone suffices at every cutoff. In fact
\[
                    2\binom q3 a^3\ge(qa-1)^2 .                 \tag{5}
\]
On \(qa>1\) the derivative of \(a^3/(qa-1)^2\) has the sign of \(qa-3\). For \(q=3,4,5\) check \(a=1/2\). For \(q\ge6\) check \(a=3/q\), giving \(9(q-1)(q-2)\ge4q^2\). Multiplying (5) by \(h^{q-3}\) proves the assertion. In particular \(C=aJ\) works on the entire range. For any rank-one nonnegative \(M\) the Perron value is at least the minimum row sum, and is the only possible nonzero eigenvalue. More generally the same proof works if the remaining eigenvalue cubes have nonnegative real sum, for instance for nonnegative real spectrum.

**PROVED · One return can certify all cutoffs.** Suppose for some integer \(3\le r\le B=1/a\) one has \(T_r\ge a^r\). Then (1) holds simultaneously for every \(q\). For \(r=3\) use (5). Otherwise it suffices, at \(q>B\), to prove
\[
                (q)_r\ge rB(q-B)^{r-1},
       \qquad (q)_r=q(q-1)\cdots(q-r+1).
\]
For \(q\ge r^2\) the right side is maximized in \(B\) at \(q/r\), and all \(r-1\) factors after the first on the left are at least \(q-q/r\). For \(q<r^2\) the maximum over \(B\ge r\) is at \(r\). Now
\[
 \log\frac{(q)_r}{q(q-r)^{r-1}}
   =\sum_{i=1}^{r-1}\log(1+i/(q-r))
   \ge\frac{r(r-1)}{2q}.
\]
Here \(\log(1+u)\ge u/(1+u)\). With \(y=r(r-1)/(2q)\), the required comparison follows from
\((r^2/q)e^{-y}\le 2r/((r-1)e)<1\), using \(r\ge4\) and \(e>8/3\).

This covers **all unequally weighted directed cycles**. More generally a directed simple cycle of length \(r\ge3\) with geometric mean of the entries \(M_{ij}\) along it at least \(a\) gives \(T_r\ge r a^r\) and \(ra\le1\) by the distinct head masses. In a one-step directed cycle every step weight is at least the minimum row score. No assumption of constant weights, normality or a bounded order is needed.

### 3.2. PROVED · Tournaments with full pair sums, and ordinary weighted tournaments

Let the pair sum equal one almost everywhere, including the half diagonal at atoms. Write \(d\) for the score function. Each set of mass \(u\) has integrated score at least \(u^2/2\), and also at least \(au\). Splitting atoms into identical copies permits all mass fractions. The increasing rearrangement of \(d\) therefore has lower partial integrals at least \(\max(au,u^2/2)\), with equality at total mass one. The comparison function is \(a\) on \([0,2a]\) and \(s\) at \(s>2a\). Its lower partial integrals are exactly that maximum.

It follows that
\[
 \int d^2\le 2a^3+\int_{2a}^1 s^2\,ds=\tfrac13-\tfrac23a^3.
\]
For an elementary justification, the integral of \((d-t)_+\) is the supremum of upper partial integrals minus \(t\) times their masses. Compare those upper integrals using the common total, then integrate in \(t\) with factor two. On a random triple, choose each pair direction independently with the kernel probabilities conditional on its labels. The chance of a unique first vertex is \(3\int d^2\), while the chance of a cycle is \(2T_3\). Thus \(T_3\ge a^3\).

For a zero-diagonal ordinary tournament with arbitrary positive masses, replace each vertex by a transitive interval of its mass. This increases no triangle trace, since a triangle crossing just two cells needs opposite external directions. Minimum score does not decrease. This proves all cutoffs there as well. The same completion works whenever reciprocal external products vanish.

**BARRIER.** An arbitrary zero-diagonal *soft* tournament can have positive reciprocal products. The completion would add mixed triangles. A two-site fair reciprocal pair has \(a=1/4\) and \(T_3=0\). The next theorem covers the row-regular case. The general unequal-score, zero-diagonal soft tournament remains open here at higher cutoffs.


### 3.3. PROVED · A half-plane criterion for the full series

Equalize rows to \(a>0\). Suppose the spectrum of \(M/a\), after deleting one Perron value 1, has **nonpositive real parts**. Then (1) holds for all \(q\). No normality or diagonalizability is needed.

Write these eigenvalues as \(-s_i+\mathrm i y_i\). We have \(0\le s_i\le1\), \(\sum s_i\le1\) by the nonnegative trace, and, with \(B=1/a\),
\[
 \sum s_i^2\le\frac{1-2a}{4a^2}=\frac{B(B-2)}4.                  \tag{6}
\]
Indeed \(X^{1/2}CX^{1/2}\) has unit Perron vector \(\sqrt{x}\). Compress to its orthogonal complement. The Hermitian part of this compression is the compression of \(-X^{1/2}(J-C-C^T)X^{1/2}/2\). In a complex Schur basis the real parts are the diagonal of that Hermitian part. Their squares sum to at most its squared Frobenius norm, bounded by \((1-2a)/4\) before normalization since the gaps lie in \([0,1]\). The compression gives the remaining eigenvalues by block triangularity. In particular positive semidefinite gap matrices suffice. This includes row-regular soft tournaments with zero diagonal, for which the gap matrix is \(I\).

Set \(S_j=T_j/a^j\). At \(q=3,\ 2\le B<3\),
\[
 S_3\ge1-\sum s_i^3\ge1-B(B-2)/4\ge B(3-B)^2/2 .
\]
The last difference is \(-(B-2)(2B^2-7B+2)/4\). For \(q\ge4\) the first two terms suffice. After division by the cubic prefactor it is enough by (5) to show
\[
 S_3+\lambda S_4\ge1,\qquad \lambda=\frac{3(q-3)}{4(q-B)} .
\]
At \(\lambda=1/2\) each nonprincipal contribution is
\[
 -s^3+s^4/2+3s(1-s)y^2+y^4/2\ \ge\ -s/2
\]
since \(s/2-s^3+s^4/2=s(1-s)(1+s-s^2)/2\). Sum and use \(S_4\ge0\) for larger \(\lambda\). For smaller \(\lambda\), necessarily \(q=4,\ 2\le B<5/2,\ \lambda\ge3/8\). Now the \(y^2\) coefficient \(3s-6\lambda s^2\) remains nonnegative. Thus the sum is at least \(1+\lambda-\sum s_i^3\ge1+3/8-5/16>1\). This proves the criterion.

**OPEN.** The condition excludes some normal matrices. No inference here treats the location of the spectrum in an upper or lower half-plane literally for a nonreal conjugate pair. Nor does this establish all circulants, or imply a theorem covering the entire range of degree versus girth in the earlier upper-half-plane work.

### 3.4. PROVED · All cycle lengths with regular tournament interiors

Give each of the \(r\ge3\) cells of a one-step directed cycle mass \(1/r\). Inside each use any probability kernel of minimum score \(1/2\). This forces full pair sums and score \(1/2\) almost everywhere, so the previous tournament calculation gives internal \(T_3=1/8\). This includes \(C_r[0.5J]\). The interiors need not be identical. The resulting kernel satisfies (1) at **every** cutoff.

Indeed \(a=3/(2r)\) and \(T_3\ge1/(8r^2)\) from wholly internal triangles. This alone suffices when
\[
              q(q-1)(q-2)\ge6(3q-2r)^2,\qquad 3q>2r .
\]
If \(q<r\) use \(3q-2r\le q-2\) and \((q-3)(q-4)\ge0\). If \(q\ge57\) use \((q-1)(q-2)\ge54q\). For \(q\ge r\ge15\), the maximum of \((3q-2r)^2/q^3\) on \(q\ge r\) occurs at \(q=2r\) and is \(2/r\). Now \((1-1/q)(1-2/q)\ge(14\cdot13)/225\ge12/r\).

The remaining finite arithmetic is certified by the following explicit lower bound. Walks moving forward exactly \(r\) times contribute \(\binom jr 2^{r-j}/r^{j-1}\) to \(T_j\). For each placement of the moves the internal runs have total transition weight \(2^{r-j}\), since every internal row score is \(1/2\) and the complete joins separate successive runs. These walks are disjoint from the wholly internal triples. Put \(u=3q-2r\). After multiplying (1) in factorial units by \((2r)^{q-1}\), the required integer check is
\[
 \sum_{j=r}^q \binom qj(j-1)!\binom jr\,2^{r-1}u^{q-j}
             +\binom q3 u^{q-3}\ \ge\ u^{q-1}.
\]
The lab loops over \(3\le r\le14,\ r\le q\le56\), checking this formula by integer arithmetic. This completes the unrestricted parameter proof for the family.

## 4. PROVED · A single composition for the varying threshold

Let
\[
 \mathcal L(u)=-\log\det(I-uM)-uT_1-u^2T_2/2
              =-\log\det{}_3(I-uM)
              =\sum_{j\ge3}T_j u^j/j .
\]
In finite dimensions the regularized determinant here is \(\det(I-uM)\exp(uT_1+u^2T_2/2)\). The expansion follows by differentiating the determinant and using the geometric resolvent. Formal series suffice, since only the local expansion is used. The logarithm need not be entire.

With \(R=ze^{aR}\) the unique formal series of order one, put
\[
             \boxed{\ \Psi(z)=e^{-R}\left(1+
                         \frac{\mathcal L(R)}{1-aR}\right).\ }    \tag{7}
\]
Then for every \(q\ge3\) with \(qa>1\), \([z^q]\Psi=G_q(qa-1)\). Indeed, substituting \(z=u e^{-au}\) in the formal coefficient residue gives
\[
 [z^q]\frac{H(R)}{1-aR}=[u^q]e^{qau}H(u).
\]
Take \(H=e^{-u}\mathcal L(u)\). The other summand gives
\([u^q](1-au)e^{(qa-1)u}=-(qa-1)^{q-1}/q!\).
For \(qa\le1\) one uses \(T_q/q\) separately because of clipping. Thus positivity of the supercritical tail **coefficient by coefficient** in (7) is exactly the conjecture. A positive value at a positive argument alone would not imply those signs.

For fixed \(M\), ordinary differentiation gives
\[
 \partial_t G_q=G_{q-1}+t^{q-2}/q!,\qquad
 tG'_q=(q-1)G_q-\sum_{j=3}^q
           \frac{(j-1)t^{q-j}}{j(q-j)!}T_j .                   \tag{8}
\]
The empty-sum convention is \(G_2(t)=-t/2\). In particular \(G_q(0)=T_q/q\). At \(G_q(t)\le0,\ t>0\), the derivative is at most \(-2t^{q-2}/q!\) by bounding the derivative of the return polynomial by \(q-3\) times its value divided by \(t\). This is the sign needed in §6. The recurrence by itself samples \(G_{q-1}\) at a different argument from its prescribed threshold.

### 4.1. BARRIER · A precise spectral relaxation fails already at three

After equalization the Perron value determines \(a\), and the spectrum determines every \(T_j\). Cospectrality alone therefore cannot refute a spectral proof. The following explicit *list*, without a claim of matrix realization, defeats a collection of necessary tests. Work in units of \(M/a\), with \(1/a=14/5\). Take
\[
 1,\quad c\pm\mathrm i y,\quad -\beta\ \text{(32 times)},\qquad
 \beta=(1+2c)/32,\quad y^2=c^2+(1+32\beta^2)/2 ,
\]
where \(c\) is the unique root in \((281/1000,282/1000)\) of
\(1-4c^3-3c(1+32\beta^2)-32\beta^3=0\).
The endpoint signs and strict decrease give existence and uniqueness. The first three power sums vanish, all subsequent sums are positive, every nonprincipal modulus is below one, and the squared moduli sum to less than \(14/5\). For the last two claims use \(2(c^2+y^2)^2+32\beta^4<1\) and \(1+2(c^2+y^2)+32\beta^2<14/5\) at the upper endpoint. Even \(2|\Re\lambda|\le 14/5-2\) off the Perron value, as required by the gap norm in the doubly regular case. The squared-modulus budget follows for actual inputs by Schur and \(\sum x_i x_j C_{ij}^2\le a\).

**KILLED.** Conjugacy, these modulus and real-part bounds, the first two zero moments and nonnegative power sums at every length together do not imply the cubic. This statement leaves open other spectral realizability restrictions.

## 5. PROVED · A two-parameter floor closed under tight substitutions

The difficulty with unequal substitutions is that the trace parameter in a cell of mass \(x_i\) is \(h/x_i\), whereas its adjusted score can be larger. Here is a floor that transfers even with that discrepancy. Use factorial units and the *unclipped* excess \(b=qa-1\). For \(t\ge0\) put
\[
 \begin{split}
 P_q(t,b)&=t^{q-2}\left[b+\frac{q-2}{2}
                        \big((1+b-t)_+^2-1\big)\right],\\
 \mathcal A_q(C,x)&=\inf_{t\ge0}\{L_q(t)-P_q(t,b)\}.
 \end{split}                                                     \tag{9}
\]
In the range \(0\le t\le b\) the bracket is \(b+(q-2)(b-t)+(q-2)(b-t)^2/2\). The stronger proposed assertion is \(\mathcal A_q\ge0\). Its truth on all kernels is **OPEN**. We prove exact closure of this assertion and exclusion from its negative infimum.

### 5.1. PROVED · Reduction of the parameter

One has \(P_q(t,b)\le b_+^{q-1}\) for all \(b\le(q-2)/2\). If \(t\ge1+b\) the bracket is nonpositive. In the active region differentiation gives
\[
         \partial_t P_q=(q-2)t^{q-3}(b-t)
               \big(q-1+(q-2)(b-t)/2-t\big).
                                                                    \tag{10}
\]
For clarity, differentiating the bracket as \(b+(q-2)(b-t)+(q-2)(b-t)^2/2\) gives the factor in parentheses. On \(t<1+b\) it is nonnegative since at \(t=1+b\) it equals \((q-2)/2-b\). Thus \(P_q\) attains its maximum at \(b_+\). Since \(L_q\) is nondecreasing, the infimum in (9) is attained on \([0,b_+]\). In particular
\[
                 \mathcal A_q\le q!G_q(h).
\]
There is equality at three, and whenever \(T_3,\ldots,T_{q-1}\) all vanish. If \(b>0\) and any shorter trace is positive, the derivative of \(L_q-P_q\) at \(t=b\) is strictly positive, so the auxiliary defect is strictly smaller. This explains why the two infima must be distinguished.

### 5.2. PROVED · The unequal-mass identity

Take a tight outer interval of order \(m=qk+1\), steps \(1,\dots,k,\ k\ge1\), with positive masses \(x_i\) of total one. Use arbitrary inner probability kernels, with scores \(a_i\), excesses \(b_i=qa_i-1\), and return polynomials \(L_{q,i}\). Let
\[
 o_i=\sum_{j=1}^k x_{i+j},\qquad s_i=x_i+qo_i-1,\qquad
 b=\min_i(s_i+x_i b_i).
\]
Then
\[
 \boxed{\quad \mathcal A_q(\text{product})\ \ge\
                  \sum_i x_i^q\,\mathcal A_q(\text{inner }i).\quad}       \tag{11}
\]
If \(b\le0\) the minimizing time is zero, and the assertion follows by evaluation at zero. Otherwise fix \(0\le t\le b\), put \(z=b-t\). The trace identity is
\(L_q(t)=\sum_i x_i^q L_{q,i}(t/x_i)\), since any walk changing cells would project to a short outer return. For the floor, use monotonicity in \(b_i\) and \(x_i b_i\ge b-s_i\). Direct expansion gives
\[
 \begin{split}
 &\sum_i x_i^q P_q(t/x_i,(b-s_i)/x_i)-P_q(t,b)
                =\frac{q-2}{2}t^{q-2} E(z),\\
 E(z)&=\sum_i\left[(x_i-s_i+z)_+^2-x_i^2
                   -\frac{2x_i s_i}{q-2}\right]-2z-z^2.
 \end{split}                                                     \tag{12}
\]
In fact \(E(z)\ge E(0)+(m-1)z^2\) because \(\sum s_i=0\) and \(\sum_i(x_i-s_i+z)_+\ge1+mz\).

For completeness let \(v_i=1/q-o_i\) and \(S\) denote cyclic translation by \(k\). Put \(M_0=\sum_{j=0}^{q-1}S^j,\ N=\sum_{j=1}^{q-2}S^j\). Consecutive windows cover all but one site, so \(x=M_0v\). The middle windows cover the gap sites and give gap mass \((q-2)/q-(Nv)_i\). Substituting this in the sum, or using \(\sum x_i o_i\) equal to the total weighted directed edge mass, gives
\[
 E(0)=q^2\|v_+\|^2-\frac q{q-2}\langle x,Nv\rangle\ge0.
\]
Indeed \(\langle x,Nv\rangle\le\langle M_0v_+,Nv_+\rangle\le q(q-2)\|v_+\|^2\). This is the window comparison from Turn 56 with a common additive shift in (12). Subtract the floor from the trace identity and take the infimum to prove (11).

**PROVED · Consequences.** If the global auxiliary infimum \(A_*<0\), a product approaching it must have \(\max x_i\to1\), because \(\sum x_i^q\le(\max x_i)^{q-1}\). For the original defect the same conclusion holds for **equal** outer masses without strengthening the test. There \(s_i=0,\ b=\min b_i/m\), and one first trims every inner score down to the common minimum. The return part only decreases, so in factorial units the product defect is at least \(m^{1-q}\) times the ordinary global infimum. For arbitrary masses (11) gives the bound using the auxiliary infimum. It also proves the ordinary sign when all inner kernels pass (9), including equality-window circular intervals whose shorter traces vanish. No preceding-cutoff CH hypothesis is used.

### 5.3. BARRIER · A real loss in using only the local signs

At \(q=4,k=1\) take masses \((201,199,200,200,200)/1000\), \(h=1/10,\ b_i=(h-s_i)/x_i\). All \(0<b_i<1\). Give each cell a *formal* nonnegative moment vector with \(L_{4,i}(b_i)=b_i^3\). Use only a cubic term when \(x_i b_i>h\), only a quartic otherwise. Then
\[
 \frac{\sum_i x_i^4 L_{4,i}(h/x_i)}{h^3}
  =\sum_i x_i\min\big((1-s_i/h)^2,(1-s_i/h)^3\big)
  =\frac{248297}{250000}<1 .
\]
Thus the scalar excess caps and the separate one-time signs alone are insufficient for this transfer. These moment vectors are not claimed realizable. **OPEN.** I have no proof of unequal-mass closure or negative-infimum exclusion for the original single-time test without more information about the inner kernels.


## 6. PROVED · The Fredholm cut game and interacting insertions

Here \(D=G_q(h)\) in the normalization of (1), with \(D_*\le0\) its infimum on all finite probability kernels. Define
\[
 w_j=\frac{h^{q-j}}{(q-j)!},\quad
 K=\sum_{j=3}^q w_j T_j,\qquad H=-q\,G'_q(h).
\]
All derivatives here hold the old traces fixed. At a negative input \(H\ge 2q h^{q-2}/q!>0\) by (8). In particular the correct price accounts for **all the lower returns**. At three the objective is one sixth of the sharp defect and the game price is exactly the previous sharp price, \(H=h\).

### 6.1. PROVED · Ordinary approximation and the uniform test

The infimum is unchanged on ordinary outregular orientations. To see this, sample \(N\) independent old labels, then independently orient each unordered pair of distinct positions by its two conditional rates, leaving the pair empty with the remaining probability. Conditional on a position's label its outgoing indicators are independent with the required mean. Fourth moments of centered sums are at most \(3N^2\), so all degrees are at least \(N(a-\epsilon)\) with probability tending to one. The expected trace at each fixed length differs from the original by \(O_q(1/N)\), since all tuples with repeated positions have that total mass. At the fixed original \(h\) choose a good realization at most the conditional mean of the nonnegative weighted return sum. Trim to the common degree \(\lfloor N(a-\epsilon)\rfloor\). The trace terms can only decrease at fixed \(h\), and passage to the new parameter costs \(o(1)+O_q(\epsilon)\) by continuity. A zero score is irrelevant to a negative infimum. This also justifies testing arbitrary diagonal entries even when the original convention is narrower.

Let \(A\) now have order \(n\), degree \(d\), score \(a=d/n\), and \(D<0\). Put
\[
 W=\sum_{j=3}^q w_j A^{j-2}/n^{j-3},\qquad
 \boxed{\ \Gamma=\min_{\pi\in{\rm Prob}(V)}
 \max_{\substack{|R|=d\\R\cap S=\varnothing}}
     \left(H\pi(S)-\frac{\mathbf1_R^TW\mathbf1_S}{n^2}\right)
              -(aH-K).\ }                                      \tag{13}
\]
The primal mixes cuts and replaces \(\pi(S)\) by the minimum entrance probability \(\sigma\), by finite minimax. Uniform copies \(R=O_i,S=I_i\) have coverage \(a\) and mean cost \(K\). Thus \(\Gamma\ge0\). Optimizing \(S\) at fixed \(R\) takes precisely the positive brackets \(H\pi_i-\sum_{r\in R}W_{ri}/n^2\) outside \(R\).

For example the following constant suffices uniformly in the order:
\[
           C_q=100q^{q+6},\qquad
           \boxed{\quad \Gamma^2/(4C_q)\le D-D_* .\quad}          \tag{14}
\]
Use the optimal mixture as a block of mass \(v\), giving each type the exit and entrance profiles \((1-2v)\mathbf1_R+2v\mathbf1\) and \((1-2v)\mathbf1_S\). Any internal orientation, including zero, is permitted. For \(v\le1/4\) the old rows attain at least
\(l=a+v(\sigma-a)-2v^2\sigma\). New rows attain at least \((1-v)(a+2v(1-a))\ge l\). We may trim all rows to \(l\) for evaluating the infimum. This point matters because the parameter occurs in the return terms too.

Let \(c_j\) be the mean one-type return cost at length \(j\) before boosting, that is the mean cut cost using \(A^{j-2}/n^{j-3}\) alone. Conditional on just one new position the cost is at most \(c_j+2v\). At least two new positions have probability at most \(\binom j2v^2\). Expanding the zero-position term from above gives
\[
                    T'_j\le T_j+jv(c_j-T_j)+j(j+1)v^2 .
\]
For \(0\le v\le\min(1/4,h/(4q))\), \(t=ql-1\) is positive, \(|t-h|\le2qv\), and both parameters belong to \([0,q]\). Insert this trace bound at \(t\). The old polynomial changes by \(qG'_q(h)v(\sigma-a)\) up to a quadratic error. The whole expression is at most \(D-v\Gamma+C_qv^2\). Explicitly, \(w_j\) and its first two derivatives on this interval are bounded by \(q^q\), as are the floor divided by \(q!\) and its first two derivatives. Thus each of the first two derivatives of the old polynomial is bounded by \((q+1)q^q\). The quadratic losses are bounded in units of \(v^2\) by
\[
 (2q+2q^2)(q+1)q^q+2q^2 q^q+q(q+1)q^q<C_q .
\]
The three terms cover the score Taylor error, the weight shift in the linear return term, and the trace remainder. Since \(\Gamma\le H+K\le q(q-1)h^{q-2}/q!+q h^{q-1}/q!\), \(v=\Gamma/(2C_q)\) is allowed. This proves (14).

**PROVED · Logical consequence.** Universal Fredholm nonnegativity at this cutoff is equivalent to \(\Gamma>D^2\) on every negative ordinary outregular input. One direction is vacuous. In the other, approach \(D_*<0\) by the approximation above and apply (14). The same argument gives arbitrarily small error budgets bounded away from zero on compact negative defect intervals. The pointwise price bound of Turn 56 applies with \(M=\max W_{ij}\) since the proof uses just an entry bound and complementary slackness.

**BARRIER.** This criterion targets the sharp Fredholm assertion. CH alone has not been shown to imply that assertion. The price and path matrix differ from the weak CH-equivalent game at higher cutoffs. There is no established dominance between the two games and the uniform estimate supplies no positive lower bound at a putative negative minimum.

### 6.2. PROVED · The cancellation at all orders

Let \(X,Y\) denote the old and new mass diagonals. A new type \(u\) sends to old labels with profile \(r_u\), receives with profile \(s_u\), and has internal rates \(B_{uw}\). Assume pair feasibility. Define
\[
 P_0=B,\quad (P_\ell)_{uw}=r_u^T X(CX)^{\ell-1}s_w\quad(\ell\ge1),
 \qquad Z_\ell=P_\ell Y,\quad U_j=\operatorname{tr}Z_{j-1}.
\]
For new mass \(v\), denote the actual clipped parameter by \(t(v)\). Its score before clipping is the least among
\((1-v)(Cx)_i+v\sum y_us_u(i)\) and \((1-v)r_u^Tx+v(By)_u\), on positive-mass labels. Evaluate at \(t=t(v)\) the polynomial
\[
 \begin{split}
 D_v(t)={}&-\frac{t^{q-1}}{q!}
 +\sum_{j=3}^q\frac{t^{q-j}}{(q-j)!}
 \left[\frac{(1-v)^jT_j}{j}
  +\sum_{k=1}^j\frac{v^k(1-v)^{j-k}}{k}
      \sum_{\ell_1+\cdots+\ell_k=j-k}
          \operatorname{tr}(Z_{\ell_1}\cdots Z_{\ell_k})\right].
 \end{split}                                                     \tag{15}
\]
The run lengths are nonnegative. Mark a new position among the \(k\) such positions in a cyclic word. There are \(j\) choices for its index. Following it around the cycle records precisely the \(k\) old runs. Divide by the \(k\) markings. The original \(1/j\) cancels completely. Repeated labels cause no exception. The **finite** test is \(D-D_*\ge D-D_v(t(v))\) for every block and mass. Unlike a local derivative, this test includes all internal cycles.

At fixed \(h\) the first two coefficients in \(v\) are
\[
 \begin{split}
 B_1(h)&=\sum_{j=3}^q w_j(U_j-T_j),\\
 B_2(h)&=\frac12\sum_{j=3}^q w_j
  \left[(j-1)(T_j-2U_j)+
        \sum_{\ell=0}^{j-2}\operatorname{tr}(Z_\ell Z_{j-2-\ell})\right].
 \end{split}                                                     \tag{16}
\]
On an affine branch \(t(v)=h+cv\) replace these by
\(B_1+cG'_q\) and \(B_2+cB'_1+c^2G''_q/2\). For a quadratic shift add its quadratic coefficient times \(G'_q\) to the latter. These rules assume fixed profiles. For the boosted game the profiles also depend on \(v\), which is why §6.1 bounds their additional cost.

### 6.3. PROVED · The interaction obstruction

Take old score identically \(a\), \(r_u^Tx=a,\ \sum y_us_u(i)=a,\ By\ge a\mathbf1\). The score is fixed for \(v<1\). The internal part of \(B_2\) equals the linear cost
\[
 \sum_{u,w}y_u y_w B_{uw}\kappa_{uw},\qquad
 \kappa_{uw}=\sum_{j=3}^q w_j(P_{j-2})_{wu}.
\]
The two possible positions of the zero run cancel the \(1/2\) in (16). For zero internal diagonal the exact minimizing LP has dual
\[
 \max_{\lambda\ge0}\left\{a\sum_u y_u\lambda_u-
 \sum_{u<w}y_u y_w\max(0,\lambda_u-\kappa_{uw},
                              \lambda_w-\kappa_{wu})\right\}.    \tag{17}
\]
Use multipliers \(y_u\lambda_u\) on the row constraints and minimize each pair over its unit simplex. Strong duality applies for feasible row demands. If diagonal rates up to \(1/2\) are allowed, subtract also \(\frac12\sum y_u^2(\lambda_u-\kappa_{uu})_+\).

Along any minimizing sequence of old kernels and any varying balanced blocks, every limiting first coefficient is nonnegative. When \(B_1\to0\), \(\liminf\min_B B_2\ge0\). Indeed (15) bounds all higher coefficients uniformly for fixed \(q\), since products of run kernels have traces in \([0,1]\). A negative coefficient bounded away from zero would give fixed improvement at a sufficiently small fixed \(v\). There is no bound on the number of new types.

In odds \(p=v/(1-v)\), the full limiting condition is nonnegativity of the coefficientwise subsequential limit of
\((1+p)^q(D_v(h)-D)\) on \(p\ge0\). It has zero constant term. Equivalently the homogenized form divided by its new-mass factor is copositive in two variables. At \(q=3\), writing \(X_1=U_3-T_3,\ X_2=\operatorname{tr}(Z_0Z_1)-T_3,\ X_3=\operatorname{tr}(Z_0^3)-T_3\), it reduces to
\[
  X_1+p X_2+p^2 X_3/3\ge0,\qquad
  X_1,X_3\ge0,\quad X_2\ge-2\sqrt{X_1X_3/3}.
\]
This recovers the sharp mixed-cost condition of Turn 56. At higher cutoffs (17) optimizes only the second-order coefficient. Terms with three or more new positions still matter to the full test.


## 7. KILLED · The balanced neighborhood MaxCut inequality

Let \(F\) be the off-diagonal gap graph of an ordinary \(d\)-outregular orientation. Put \(N_v=I_v\cup O_v\), and let \(\ell_v^{\rm bal}\) minimize the number of same-color gap edges in \(F[N_v]\) when one color has size \(d\). With \(Z_0\) the number of unordered gap triangles, the proposed lower bound has sign
\[
      \mathcal B=\sum_v\ell_v^{\rm bal}
           +\frac12\sum_v(d_v^- -d)^2-2Z_0 .                    \tag{18}
\]
In the weighted half-diagonal convention, let \(U=C+C^T,\ F=J-U\), and at root \(v\) split \(m_i=x_i U_{vi}\) into colors of masses \(p_i,m_i-p_i\) with \(\sum p_i=a\). The local cost is the minimum of
\(\sum_{ij}F_{ij}(p_ip_j+(m_i-p_i)(m_j-p_j))\).
This is exactly the constrained box problem of Turn 56. The score test is three times its integrated cost plus three times the gap-degree variance minus twice the gap triangle trace. Actual directions give feasible splits. A negative minimum can arise from incompatible choices at different roots.

### 7.1. PROVED · The critical 12-cell certificate

Give twelve cells equal mass. The rows below encode \(2C\) in order \(0,\ldots,11\). The right columns give a minimizing first color (indices separated by spaces) and its cost in unordered gap edges. Include the root block in the link at this stage.
 
| Root | Row of \(2C\) | First color | Cost |
|---:|:---|:---|---:|
|0|111000012200|0 1 2 7|0|
|1|112121000000|0 2 3 4|3|
|2|101200011200|0 1 2 7|0|
|3|010120022000|1 2 3 7|0|
|4|200010011120|0 1 4 7|0|
|5|010001020220|1 5 7 11|0|
|6|020000110220|1 6 7 11|0|
|7|121010110001|1 5 6 11|3|
|8|001010021210|0 2 7 8|0|
|9|000210000122|5 6 10 11|3|
|10|002200001012|2 3 4 8|2|
|11|020002210001|1 5 7 11|0|

Each row sums to eight in these units. The diagonal is one. The gap adjacency \(F\) is binary and loopless, with degrees
\[
                  (5,3,4,4,4,6,6,2,4,2,3,5).
\]
The numbers of gaps inside the twelve gap neighborhoods are
\((4,0,4,4,4,7,7,0,1,0,0,2)\). Thus there are \(33/3=11\) triangles. For the balanced minima enumerate the four-subsets of each complementary neighborhood. This also solves the fractional problem. In cell units the objective is concave along a mass transfer between two fractional coordinates, since there are no diagonal gaps and the cross coefficient is nonnegative. Push to an endpoint without increasing cost. The last coordinate is integral by the total constraint. For refuting the sign, just the displayed feasible colorings already suffice.

The costs total 11. The gap-degree squared deviations from four sum to 20. In units \(6/12^3\) the weighted lower bound is
\[
                             11+10-22=-1 .                       \tag{19}
\]
Meanwhile \(T_3=7/192>0\). This example distinguishes the sign of the relaxation from the trace inequality.

### 7.2. PROVED · An ordinary family in the open interval

Take even \(r\ge 650\), \(n=12r\). Each cell now has \(r\) vertices indexed modulo \(r\). On a pair with table entry 2 use the complete indicated join. For a pair of reciprocal entries 1, in increasing cell order give the forward direction differences \(0,\ldots,r/2-1\), and orient the remaining pairs backwards. Within every cell use the interval of steps \(1,\ldots,r/2-1\), leaving an antipodal matching empty. All these choices are disjoint. Each outdegree is \(4r-1\). At cell \(i\) of base gap degree \(f_i\), the indegree is \((8-f_i)r-1\).

Use the following perfect matching of base gaps:
\[
                  (7,9),(1,8),(10,0),(3,5),(11,2),(4,6).
\]
In each matched pair add differences 1 and 2 **in each direction**, using destination minus source. Since \(r>4\), the opposite directions are disjoint. This adds two incoming and two outgoing arcs at every vertex. Now
\[
       d=4r+1,\qquad d_v^-=(8-f_i)r+1,\qquad
                         1/3<d/n<3/8 .
\]
The variance payment is exactly \(10r^3\).

Compare to the full blowup of the base gap graph before antipodal gaps and matching edits. At every root start with its table coloring, including all clones of the root cell. Remove the root and its antipode, which have the same color. Add the four newly adjacent vertices. Give one or three of them the first color as needed to achieve \(4r+1\) exactly. The original costs total \(11r^3\). Each new neighbor has at most \(6r\) incident gaps in the final graph, and the antipodal matching adds at most \(6r\) gaps in the whole graph. Thus the additional cost at one root is at most \(4\cdot6r+6r=30r\). Only the removed cross gaps can destroy original triangles. There are \(24r\) such edges, each destroying at most \(6r\) original triangles. Consequently
\[
 \boxed{\qquad \mathcal B\le -r^3+12r\cdot30r+2\cdot24r\cdot6r
                          =-r^3+648r^2<0.\qquad}                 \tag{20}
\]
For example \(r=2048\) gives the certified upper bound \(-5\,872\,025\,600\). All parameters and edges are explicit. Adding half a diagonal at each actual vertex gives the weighted version strictly above \(1/3\) as well. Split the root mass equally between colors. It has no gap to any member of its link, so the same cost applies. The weighted sign is at most \(6\mathcal B/n^3\).

**PROVED · The actual cubic is positive on this family.** Each root belongs to a cell with internal interval degree \(r/2-1\). There are \(\binom{r/2-1}{2}\) three-step returns per root entirely within the cell, by the deficit count for \(3(r/2-1)-r=r/2-3\). This already gives \(2T_3>(3d/n-1)^2=9/n^2\). The obstruction concerns the local choices of independent balanced cuts.

### 7.3. PROVED · Search scope

The discovery search starts with 24 undirected gaps on 12 labels and replaces one edge at a time, retaining the total count. It minimizes six times the integer expression (18) on the critical quotient, with the root included. Binary branching on the colors prunes at the already incurred monochromatic cost and enforces both cardinalities. The deterministic seed \(57+12\) reaches the listed support at proposal index 9240. The certificate is independent of the search path. Feasibility of the row scores is established separately by the displayed matrix.

Degree-preserving switches at orders 12 and 18, variants allowing diagonal gap blocks at orders 9, 12, 15 and 18, cyclic and dihedral searches through order 33, modified six-cycle blowups, and eight-cycle controls are additional exact tests. The regular tests did not produce a negative sign. The search is not exhaustive. In particular, the cyclic step-set enumeration of §1 certifies trace signs and does not enumerate all link optima at those same orders.

**OPEN.** The counterexample has unequal indegrees. It settles the proposed general balanced test and its soft version. I have no doubly regular counterexample or theorem for that narrower question. Enforcing compatibility of the orientations chosen at opposite ends of each edge would change the relaxation.


## 8. PROVED · Reproduction

~~~sh
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn57_global_datg_lab.py
~~~

The executable needs no previous lab, GPU, floating-point optimizer or stored search results. It reconstructs the tables, checks the determinant and tree coefficients, verifies the spectral and shifted-time algebra, and evaluates enlarged matrices directly through cutoff eight. It also checks the time-dependent inequality on 13,024 interval parameter choices. These checks supplement the parameter proofs. They do not certify universal positivity by sampling.

**OPEN · Remaining implications.** The strongest substitution statement here is (11). A negative original defect would force a negative auxiliary infimum, and that infimum cannot be approached by noncollapsed tight products. One would still need to exclude a negative minimum away from those products. The limiting paid-cut and mixed-cost inequalities in §6 apply directly to the original infimum. I do not derive a contradiction from them. The counterexample (20) rules out paying the entire cubic deficit by separate balanced neighborhood optimizations on general outregular graphs.

