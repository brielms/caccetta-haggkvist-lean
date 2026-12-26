# Weighted triangle counts, regular matching and averaged circulations

Write \(n=|V|\), \(m=\binom n2\), and \(r=(n-1)/2\) for a regular tournament. Let \(\mu\) be the minimum number of cyclic triangles containing an arc. The results below are sufficient conditions.

| Conclusion | Hypothesis | Orders |
|---|---|---|
| Averaged LP with a quadratic margin | \(c_e\ge237n/2000=.1185n\) outside at most \(\epsilon n^2\) exceptional pairs, arbitrary scores | sufficiently large |
| Averaged LP | no count condition | every \(1\le n\le9\) |
| Fractional perfect matching of \(G_T\) | regular, \(\mu\ge67r/250=.268r\) | sufficiently large |
| Shadow coverage, its dual and matching | regular, \(\mu>8r/27\) | every \(r\ge1\) |
| Same three conclusions | regular, \(\mu\ge .293r\) | every \(r\ge1500\), earlier cutoffs in §3 |
| Averaged LP | any single reversal of an odd rotation, or the separated changes in §4.1 | every order of that form |
| Averaged LP | a feedback arc set of size at most \(F_q+C_q/n\) in §4.2 | every \(n\ge3\), asymptotic cutoff \(331n^2/10125+O(n)\) |

Section 1.6 computes the exact full and leading-plane correlation maxima on odd rotations. Section 5 gives weighted Eulerian consequences. I found no averaged LP counterexample. The unrestricted LPs, the normalized single-plane maximum over arbitrary tournaments, an all-order theorem at \(n/8\), matching or shadow coverage below \(r/4\), and the unrestricted weighted Eulerian inequality remain open here. The asymptotic shadow threshold \(.288r\) from [W2](../astra_w2_3_frontier3_global_fpm_and_lpcob/report.md) is stronger than the eventual shadow threshold in §3. The matching proof in §2 does not construct shadow coverage.

## Definitions

Write \(ij\) for the arc \(i\to j\), \(O(i),I(i)\) for the out- and in-neighborhoods, \(C_{ij}=O(j)\cap I(i)\) in set notation, and \(c_{ij}=|C_{ij}|\). Triangles are directed cycles unless qualified. Let \(B\) be the arc-by-triangle incidence matrix, \(D=BB^\top\), \(c=B\mathbf1\). For both LPs maximize \(2\sum_e x_e\) over \(0\le x_e\le1\) with equal incoming and outgoing mass at each vertex. The averaged constraint is \(Dx\le c\). Equivalently,
\[
  \sum_{k\in O(j)\cap I(i)}(x_{jk}+x_{ki})\le c_{ij}(1-x_{ij}).
\]
The pointwise constraint \(B^\top x\le\mathbf1\) implies this. They agree on binary assignments because a unit arc forces all other arcs in its triangles to have zero mass. The budget in each case is \(m\). A matching concerns all independent sets of arcs, with no flow balance requirement. All decimal constants in proofs are exact.

## 1. A triangle penalty in the spectral bound

**Theorem 1.** There are absolute constants \(\epsilon,\gamma>0\) and \(n_0\) such that in any tournament with \(n\ge n_0\), if at most \(\epsilon n^2\) pairs have \(c_e<237n/2000\), every feasible averaged flow satisfies \(2\sum x_e\le m-\gamma n^2\). No score hypothesis is required.

The proof uses the skew decomposition and plane majorant of [W2, §5](../astra_w2_3_frontier3_global_fpm_and_lpcob/report.md). The extra inequality counts pairs of arcs meeting at a vertex. We weight the whole tournament, including pairs from different angular sectors.

### 1.1. Weighted pairs of arcs

Set \(K_{ij}=1\) on arcs, \(-1\) on reversed arcs, \(K_{ii}=0\). Averages \(\mathbb E\) sample vertices independently and uniformly. Use symmetric matrices \(X_{ij}=x_e,\ Y_{ij}=2x_e-1,\ C_{ij}=4c_e/n\) on the pair of an arc \(e\), with zero diagonals. Write \(\sigma_i=\mathbb E_j K_{ij}\), \(G_{ij}=\mathbb E_k K_{ik}K_{jk}\), and \(\langle U,V\rangle=\mathbb E_{ij} U_{ij}V_{ij}\). On an arc \(i\to j\), counting the four patterns at a third vertex gives
\(C_{ij}=1-G_{ij}-(\sigma_i-\sigma_j)\).
Summing the averaged constraints gives \(3\sum c_ex_e\le\sum c_e\). Thus \(\langle Y,C\rangle\le-\mathbb E C/3\). Balance gives \(\mathbb E Y_{ij}K_{ij}(\sigma_i-\sigma_j)=-2\mathbb E\sigma_i^2\), and \(\mathbb E C=1-1/n^2-3\mathbb E\sigma_i^2\). Substitution gives
\[
 \langle Y,G\rangle\ \ge\ (1-1/n^2)/3+\mathbb E\sigma_i^2+\mathbb E Y.
 \tag{1.1}
\]
Here \(\mathbb E Y=2(2\sum x_e-m)/n^2\).

For any symmetric \(0\le W\le1\), write \(\chi_{ijk}\) for the cyclic triangle indicator, zero on repetitions. Then
\[
  \mathbb E W(1-X)C \ \ge\ \tfrac83\mathbb E_{ijk} W_{ij}W_{ik}\chi_{ijk}. \tag{1.2}
\]
Indeed multiply the off-diagonal constraints by \(W_e\). Replace \(x_f\) on the left by the smaller \(W_f-W_f(1-x_f)\). Moving the negative terms to the right costs at most \(2\sum c_f W_f(1-x_f)\). The resulting left side counts the weight product for each unordered pair of arcs in a triangle twice. The right side is at most \(3\sum c_eW_e(1-x_e)\), giving (1.2).

For a skew array \(H\) in \([-1,1]\), put
\[
 \chi(H)_{ijk}=(1-H_{ij}H_{ik}+H_{ij}H_{jk}-H_{ik}H_{jk})/4.
\]
On distinct indices \(\chi(K)=\chi\). Put \(\tau=2/3,\ \rho=1.94\). If \(W\) vanishes for \(H_{ij}^2>\tau\), then
\[
 4\mathbb E W_{ij}W_{ik}\chi(H)_{ijk}
       \ge \rho\,\big(\mathbb E W_{ij}(\tau-H_{ij}^2)\big)^2. \tag{1.3}
\]
To see this, fix \(i\), let \(b=\mathbb E_j W_{ij}\), and sample \(j,k\) independently with densities \(W_{ij}/b,W_{ik}/b\), skipping \(b=0\). For \(U=H_{ij}\), let \(a=\mathbb EU,\ v=\operatorname{Var}(U),\ y=a^2+v\) under this law. The conditional mean of \(4\chi(H)\) is at least
\(1-a^2-\mathbb E|U-U'|\ge1-a^2-2\sqrt{v/3}\).
Indeed, for the increasing quantile step function \(Q(t)\) of \(U\), integrating the difference on the ordered half of the unit square gives \(2\int_0^1(2t-1)(Q(t)-a)\,dt\), and Cauchy applies. Minimizing over \(0\le v\le y\) gives \(1-2\sqrt{y/3}\) for \(y\le1/3\), and \(2/3-y\) otherwise. Both are at least \(\rho(\tau-y)^2\) for \(0\le y\le\tau\). The checker verifies the first part on 4096 intervals in \(t=\sqrt{3y}\), bounding the decreasing functions on opposite endpoints. Multiply by \(b^2\), average and use Jensen.

### 1.2. Compressing the skew matrix

Suppose the theorem fails. By taking successively smaller exceptions and objective margins and increasing orders, we have \(n\to\infty,\ \mathbb E Y\ge-o(1)\) and only \(o(n^2)\) exceptional pairs. Set \(A=.526=1-4(237/2000)\). We use a skew array \(H\) constant on products of partition classes with the following properties, writing \(G^H_{ij}=\mathbb E_k H_{ik}H_{jk}\).
\[
 \begin{split}
 & |H_{ij}|\le1,\qquad G^H_{ii}\le A,\qquad
            \mathbb E|G-G^H|=o(1),\\
 & \mathbb E W_{ij}W_{ik}(\chi_{ijk}-\chi(H)_{ijk})=o(1)
      \quad\text{uniformly for block weights }0\le W\le1 .
 \end{split} \tag{1.4}
\]
Block weights are constant on each product of two classes. We can also take the class averages \(s_i\) of \(\sigma_i\) with \(\mathbb E|\sigma_i-s_i|=o(1)\).

For a proof fix a tolerance \(\eta>0\) and first partition by score intervals of width \(\eta\). Put \(H\) equal to the block averages of \(K\). If for some sets \(U,V\) and block weight \(W\) one has
\[
 \left|\mathbb E_{ij}(K-H)_{ij}W_{ij}\mathbf1_U(i)\mathbf1_V(j)\right|>\eta ,
\]
refine the partition by the two sets. The increase in \(\mathbb E H^2\) exceeds \(\eta^2\) by orthogonal projection and Cauchy. Thus the number of classes stays bounded in terms of \(\eta\) alone. At termination one may replace the indicators by arbitrary functions bounded in modulus by one with error bound \(4\eta\), by splitting signs and integrating level sets. Replacing one skew entry at a time in the triangle expression with the third vertex fixed gives the last line of (1.4) with error \(O(\eta+1/n)\). A weight on the replaced pair is allowed by the test. All other factors split between the endpoints. Also for \(D'=K-H\),
\(\mathbb E_{ij}|\mathbb E_k D'_{ik}K_{jk}|\le4\eta\)
by fixing \(j\) and taking the sign of the inner average as the test on \(i\). The other term with \(H,D'\) gives the Gram estimate.

Within a class of size \(b\), distinct original rows have normalized inner product at most \(A+\eta\) except on exceptional pairs. The squared norm of the class-average row is at most \(A+\eta+1/b+2e_b/b^2\), where \(e_b\) counts exceptional ordered pairs in the class. Averaging the columns within classes can only reduce that norm. For fixed \(\eta\) the classes with \(1/b+2e_b/b^2>\eta\) have total size \(o(n)\), since their number is bounded and no such class has size comparable to \(n\). Zero those rows and columns and scale the remaining array by \(\sqrt{A/(A+2\eta)}\). This changes the displayed estimates by \(O(\eta)+o(1)\) in mean. Take \(\eta=1/j\) successively, starting each stage only when the discarded fraction and \(1/n\) stay below \(1/j\). This proves (1.4).

### 1.3. The leading plane

Use matrices as operators with normalized multiplication (sum over the middle index divided by \(n\)). Decompose \(H\) into orthogonal real skew planes by pairing unit eigenvectors of \(-H^2\) of positive eigenvalue with their normalized images, taking orthogonal complements at each step. Let \(G_i\) be the Gram contributions and \(T_i=\mathbb E_j(G_i)_{jj}\) in decreasing order. Then \(\sum T_i\le A,\ \|G_i\|_2^2=T_i^2/2\) in the mean-square convention. Set \(T=T_1,\ S=A-T\). In scalar deductions below we pass to limits of bounded scalars along a subsequence. In particular (1.1) and Cauchy give \(1/9\le AT/2\), hence \(T>.42\) in the limit.

The first Gram plane can be written
\[
  (G_1)_{ij}=A l_i l_j\cos(\theta_i-\theta_j),\qquad
  |(H_1)_{ij}|= A\sqrt{2/T}\,l_i l_j|\sin(\theta_i-\theta_j)| ,
 \tag{1.5}
\]
where \(0\le l_i\le1,\ \mathbb E l_i^2=T/A,\ \mathbb E l_i^2 e^{2\mathrm i\theta_i}=0\). These follow from the two equal Gram eigenvalues \(T/2\) and the diagonal cap. The nonzero plane vectors are constant on classes since they belong to the image of \(H\). Give zero vectors an arbitrary common angle. Abbreviate \(g=l_i l_j,\ u=\cos(\theta_i-\theta_j)\), and let
\[
 p(u)=(2+11u^2-4u^4-9|u|)/9\ge0 .
\]
Indeed its numerator is \((1-|u|)(2|u|-1)^2(|u|+2)\). For \(a=\langle Y,G_1\rangle/T\), the plane gap satisfies
\[
  \delta=(2/3-a)T\ \ge\ A\mathbb E g p(u)
                    +2A\mathbb E g u_+(1-X)-O(1/n).            \tag{1.6}
\]
To check it, \(|u|+p(u)=2/3+(7/18)\cos(2\theta_i-2\theta_j)-(1/18)\cos(4\theta_i-4\theta_j)\). After weighting by \(g\), the last term has nonpositive mean, and
\((\mathbb E l)^2+|\mathbb E l e^{2\mathrm i\theta}|^2\le\mathbb E l^2\)
by Bessel on the orthogonal vectors \(l,l e^{2\mathrm i\theta}\). The positive-pair loss is as displayed off the diagonal. The error covers \(X=Y=0\) on the diagonal.

Projecting \(Y\) off \(G_1\) gives the upper bound \(bS\) for the remaining correlation, where \(b=\sqrt{1/2-a^2}\). In the limit
\[
  1/3+\mathbb E\sigma^2\le aT+bS .
\]
Here \(a>1/2\) since otherwise the right side is at most \(A/2+.21(A-.42)<1/3\). Thus \(b\le a,\ a\ge a_0=1/(3A),\ b<.315\). Substitution back gives \(a\ge a_0+.60 S\). The tangent to \(\sqrt{1/2-a^2}\) at \(a_0\) has slope below \(-2\). Consequently
\[
 b\le .315-1.2S,\quad T>.48,\qquad
 \delta+\mathbb E\sigma^2\le \tfrac23 A-\tfrac13
                         -(\tfrac23-.315+1.2S)S .             \tag{1.7}
\]
For the middle bound insert \(S\ge A-.48\) into the last inequality to obtain a negative right side. We can use \(T\ge .48\) before passage to the limit for all sufficiently large indices.

### 1.4. Paying for the loss on positive pairs

Use \(q=.55,\ d=.05,\ \lambda=.29,\ B_0=4A\rho/(3q)\). For each pair put
\[
 k=|H_{ij}|,\quad h=|s_i-s_j|,\quad
 C^*=1+A-A(1+u)g+h,\quad
 W_{ij}=\mathbf1_{k^2\le\tau}\min(1,qg u_+/C^*) .
\]
The denominator is at least \(1-A\). The Gram remainder has entries bounded in modulus by \(A\sqrt{(1-l_i^2)(1-l_j^2)}\le A(1-g)\). Hence \(\mathbb E(C-C^*)_+=o(1)\) by (1.4). The weight is chosen so that \(WC^*\le qgu_+\), putting the cost of the tests entirely on positive pairs of the first plane. Here it matters that the weight can depend on the compressed skew entries themselves. In fact \(q\mathbb E g u_+(1-X)\ge\mathbb E W(1-X)C-o(1)\). Equations (1.2)–(1.4) imply
\[
 2A\mathbb E g u_+(1-X)
 \ge B_0\big(\mathbb E W(\tau-k^2)\big)^2-o(1).
\]
Taking the tangent to the square at \(d\), then using (1.6), \(\mathbb E h^2/2\le\mathbb E\sigma^2\), and \(\mathbb E(k-|(H_1)_{ij}|)^2\le S\), gives
\[
 \delta+\mathbb E\sigma^2+\lambda S+B_0 d^2
 \ge \mathbb E\left[A g p(u)+2B_0d W(\tau-k^2)
         +h^2/2+\lambda(k-|(H_1)_{ij}|)^2\right]-o(1).       \tag{1.8}
\]

We give the scalar certificate for a lower bound on this last expectation. Let \(T_j(u)=\cos(j\arccos u)\) in the next formulas only. Put \(P(u)=10^{-7}\sum_{j=0}^{12} v_j T_j(u)\), with
\[
 (v_j)=(241000,264005,145590,221429,264096,152170,0,
        81594,96228,31149,0,6609,4451).
\]
The integrand in (1.8) is at least \(g^2P(u)\). Here are the details. For \(u\le0\) it suffices that \(A p(u)\ge P(u)\). For \(u\ge0\), set
\[
 c(u)=A\sqrt{2(1-u^2)/.48},\qquad
 f(u)=\max\left(0,\ \max_{y\in\mathcal Y}\left[
 2B_0d\min\left(1,qu\left(\frac2y-\frac{1-Au}{y^2}\right)\right)
 -\frac{(2B_0dqu)^2\tau}{2y^4}\right]\right),
\quad \mathcal Y=\{.77,.82,.90,1,1.1,1.2,1.3\}.
\]
Indeed \(1/C^*\ge2/y-C^*/y^2\), and \(2y\ge1+A\). Multiplying by \(qgu\), and using \(g\ge g^2\) on the nonnegative constant \(2/y-(1+A)/y^2\), gives
\[
 \min(1,qgu/C^*)\ge
 g^2\min(1,qu(2/y-(1-Au)/y^2))-gquh/y^2 .
\]
Thus \(2B_0d W(\tau-k^2)+h^2/2\ge g^2 f(u)(\tau-k^2)_+\) by completing the square in \(h\) and using \((\tau-k^2)_+^2\le\tau(\tau-k^2)_+\). Also \(|(H_1)_{ij}|\le gc(u)\le c(u)\). It remains to check
\[
 A p(u)+ \min_{k\ge0}
   \left[\lambda(k-c(u))_+^2+f(u)(\tau-k^2)_+\right]\ge P(u). \tag{1.9}
\]

### 1.5. Exact scalar check and contradiction

For \(c\ge\sqrt\tau\) or \(f=0\) the minimum is zero. Otherwise restrict to \([c,\sqrt\tau]\) and use the stationary point \(\lambda c/(\lambda-f)\) when \(f<\lambda\) and that point is in the interval. In every other case use \(\sqrt\tau\). The checker bisects \([-1,0]\) and \([0,1]\). For \(\ell\le |u|\le H'\) use the lower numerator \(2+11\ell^2-4H'^4-9H'\) in \(p\). On the positive side use the left endpoint in the first term of each candidate for \(f\), the right endpoint in the subtracted term and an upper bound for \(c\) from the left endpoint. The minimum decreases with \(c\) and increases with \(f\). Square roots are bounded outwards by integer square roots at scale \(10^{10}\). Bound \(P\) at the midpoint plus the half-width times \(10^{-7}\sum j^2 v_j\), since \(|\sin(jt)|\le j|\sin t|\). The check accepts 4651 intervals at maximum depth 13, using a failure cutoff of 19.

Since all coefficients are nonnegative and \(\mathbb E g^2T_j(u)=|\mathbb E_i l_i^2 e^{\mathrm i j\theta_i}|^2\), the mean is at least \(p_0(T/A)^2\), where \(p_0=.0241\). We obtain the triangle-constrained bound
\[
 \langle Y,G_1\rangle\le 2T/3-p_0(T/A)^2+B_0d^2+\lambda S
                             +\mathbb E\sigma^2+o(1).          \tag{1.10}
\]
The argument for (1.10) needs \(T\ge .48\) and (1.4), independently of the assumed objective. Adding the residual estimate \(bS\) bounds the full correlation up to \(o(1)\). In particular (1.7) and \((T/A)^2\ge1-2S/A\) require
\[
 0\ge p_0-B_0d^2-(2A/3-1/3)
       -(\lambda+2p_0/A+.315-2/3)S+1.2S^2 .
\]
The minimum over real \(S\) is \(64929256241/164345544000000>.0003\). This contradiction proves Theorem 1. The partition step still gives a very large implicit order cutoff. \(\square\)

### 1.6. Finite tests and exact rotation maxima

At any order, let \(F\) be symmetric with zero diagonal. For any real numbers \(\alpha_i\), put \(Z_{ij}=F_{ij}-K_{ij}(\alpha_i-\alpha_j)/2\). For \(t\ge0\) and symmetric weights \(0\le W\le1\) satisfying \(tWC\le Z_+\) entrywise, one has
\[
 \langle Y,F\rangle\le\mathbb E|Z|-\mathbb E_i\alpha_i\sigma_i
       -\tfrac{16t}{3}\mathbb E_{ijk} W_{ij}W_{ik}\chi_{ijk}.
 \tag{1.11}
\]
Indeed balance gives the score term, \( |Z|-YZ\ge2Z_+(1-X)\) off the diagonal, and (1.2) applies. For fixed \(t>0\) use the largest allowed entries, including one at \(C=0\). This is a finite triangle correction for any plane or their sum, after zeroing the diagonal. With \(F=G\) off diagonal, a right side at most \((1-1/n^2)/3+\mathbb E\sigma^2\) certifies the averaged bound by (1.1).

There is also a sharp score-dependent bound
\[
 \langle Y,G\rangle\le\frac{(n-1)^2}{2n^2}
               -\tfrac12\mathbb E\sigma^2-\frac4{n^3}\sum_i e_i.  \tag{1.12}
\]
To define \(e_i\), switch rows and corresponding columns of \(K\) by the diagonal signs \(1\) at \(i\) and \(K_{ij}\) at \(j\ne i\). In the switched tournament \(i\) beats everyone. The signed score at \(j\) after deleting \(i\) is \(w_j=nK_{ij}G_{ij}\). Take the \(p_i\) largest scores in this deletion, where \(p_i\) is the original indegree of \(i\), and let \(e_i\) count arcs into that set from its complement. Indeed \(z_j=K_{ij}Y_{ij}\) has \(\sum_{j\ne i}(1+z_j)/2=p_i\) by balance. Maximizing \(\sum z_j w_j\) under this row condition and the box bounds gives twice the sum of the top \(p_i\) scores, namely \(2p_i(n-1-p_i)-4e_i\), by counting the cut. Summation gives (1.12). In particular the averaged theorem holds at every order if
\[
                   9\mathbb E\sigma^2+\frac{24}{n^3}\sum_i e_i
                     \ \ge\ (n-1)(n-5)/n^2 .
\]
Even without balance, choosing all positive switched scores gives \(\langle Y,G\rangle\le\lfloor(n-1)^2/2\rfloor/n^2\).

For the odd rotation with \(n=2r+1\ge3\) the **exact** maxima under either triangle condition and balance are
\[
 \max\langle Y,G\rangle=\frac{(n-1)^2}{2n^2},\qquad
 \max\frac{\langle Y,G_1\rangle}{T_1}=
                \frac{\csc(\pi/(2n))-1}{n},\qquad
 T_1=\frac{2}{n^2}\cot^2(\pi/(2n)).
 \tag{1.13}
\]
Here \(G_1\) is the leading plane of the actual skew matrix. The Fourier vector of frequency \(a\) has skew eigenvalue \(2\mathrm i\sum_{j=1}^r\sin(2\pi a j/n)\) before normalization, up to sign. Summing the geometric progression gives magnitude \(\cot(\pi a/(2n))\) for odd \(a\) and \(\tan(\pi a/(2n))\) for even \(1\le a<n\). Thus frequencies \(1,n-1\) give the leading plane with entries \(T_1\cos(2\pi j/n)\) at distance \(j\). The full Gram entry is \(1-4j/n\) for \(1\le j\le r\), by counting returns. Both signs agree. Mark precisely \(j<n/4\). Degrees balance, and two marked lengths and any third have sum below \(n\), so this attains both box maxima even pointwise. Now \(2\sum_{j=1}^r|n-4j|=2r^2\), by splitting at \(\lfloor n/4\rfloor\). The sum of absolute cosines including distance zero is \(\sum_{j=-r}^r\cos(\pi j/n)=\csc(\pi/(2n))\) by reducing doubled indices modulo \(n\). This proves (1.13). In particular the limiting plane ratio is \(2/\pi\), and the limiting full correlation is \(1/2\).

For completeness the even circular order \(n=2r\), with all forward lengths \(1,\ldots,r-1\) and arbitrary antipodes, has exact full maximum
\[
             \frac{2\sum_{j=1}^{r-1}|n-4j|+n-2}{n^2}.
\]
Indeed, put \(\eta_i=K_{i,i+r}\). Direct row comparison gives \(nG_{i,i+j}=n-4j+\eta_i-\eta_{i+j}\) for \(j<r,\ j>0\), and \(2-n\) at antipodes. The differences sum to zero over non-antipodal forward arcs. Weighted by \(X\) their sum is minus twice the total antipodal mass by balance. The correction in the \(Y\)-sum is thus nonpositive, and marking just \(j<n/4\) as above attains the formula. For \(4\mid n\) this is \(2/n^2\) below the unconstrained all-host upper bound. These formulas settle the rotation optimization, leaving the supremum of a normalized single plane over arbitrary hosts undetermined.

### 1.7. Finite orders through nine

**Proposition.** The averaged bound holds for every tournament of order at most nine, allowing zero return counts.

Here is the exhaustive proof implemented in `check_orders`. A tournament is a tuple of out-neighborhood bit sets. Append a vertex of minimum outdegree \(d\), breaking ties by the smallest sum of the final outdegrees of its out-neighbors. With \(m'\) old vertices we need \(d\le\lfloor m'/2\rfloor\) and \(d\le1+\min d_i^{\rm old}\) when the old set is nonempty. Try each \(d\)-subset of vertices with old outdegree at least \(d\) as the new out-neighborhood, and check the tie condition. This covers all tournaments inductively by deleting such a vertex. Between rounds the script relabels by refining colors initialized by outdegree with the counts of out-neighbors of each color, for up to three rounds. It only merges identical relabeled matrices. No completeness of the coloring invariant is needed.

For orders 1 through 9 respectively this tests \(1,1,2,6,14,81,573,8070,212907\) extensions. The switched cut test following (1.12) uses \(nG_{ij}=n-2|O(i)\triangle O(j)|\) for \(i\ne j\), including the single disagreement at the endpoints. After relabeling, 2, 2 and 21 remaining matrices at orders 7, 8 and 9 require another bound. For each, form \(R x\le v\) from \(Dx\le c,\ x\le1\) and both signs of the balance rows except the redundant last vertex. Integer tableau pivots from the slack basis find \(z\ge0,\ D_0>0\) with
\[
                    R^\top z\ge2D_0\mathbf1,\qquad v^\top z\le mD_0 .
\]
These inequalities are checked again directly on the input rows. Multiplication proves the required bound irrespective of the pivot strategy. The coloring and integer pivots are included in the verifier. The pivot method follows the [W2 checker](../astra_w2_3_frontier3_global_fpm_and_lpcob/verify_astra_w2_3.py).

## 2. Fractional perfect matching at \(67r/250\)

**Theorem.** For all sufficiently large \(r\), every regular tournament on \(2r+1\) vertices with \(\mu=\min_e c_e\ge 67r/250\) has a fractional perfect matching of \(G_T\).

Here \(G_T\) has the arcs as its vertices. Two arcs are adjacent when they lie on a common cyclic triangle. A fractional perfect matching gives every vertex incident weight one using nonnegative weights. The argument extends [Wave 2, §§2–3](../astra_w2_3_frontier3_global_fpm_and_lpcob/report.md). Keeping the overlap of the second sample with the marked heads lets us charge its full size against the pivot's projection bound. The overlap also reduces the error in counting wins into that sample.

It suffices to rule out an independent set \(\mathcal A\) with \(|\mathcal A|>|N(\mathcal A)|\), where \(N\) is open neighborhood. Indeed, for any set \(S\) in the graph, \(S\setminus N(S)\) is independent and has neighbors in \(N(S)\setminus S\). Thus the independent-set inequalities give Hall's condition on the bipartite double cover. Average a perfect matching bijection with its transpose.

Suppose such obstructions exist along a sequence \(r\to\infty\). Call the arcs of \(\mathcal A\) marked and all arcs outside \(N(\mathcal A)\) free. Every marked arc is free. Normalize set sizes and degrees by \(r\), and pair counts by \(r^2\). Write \(d,a\) for outgoing and incoming marked degrees, \(p,q\) for outgoing and incoming free degrees, and
\[
 h=d+q-1,\qquad h'=a+p-1 .
\]
The sums of \(h,h'\) over vertices coincide and are positive. At a pivot \(v\) the free predecessors \(X\) beat all the marked successors \(Y\), since a reverse arc would witness adjacency between a free arc and a marked arc. The same fact holds with the tournament reversed. If \(X,Y\) are nonempty then \(d,q\le1-\mu/r\), since one arc on either side excludes at least \(\mu\) vertices on the other side.

Use the constants
\[
 \kappa=67/250,\quad R=2-4\kappa,\quad
 A=9/100,\quad B=16/25,\quad M=17/25-\kappa,\quad
 L=(B-M)/(B-A),\quad K=(B-A)/M .
\]

### 2.1. Two variance estimates

For any two distinct vertices \(i,j\), the out-neighborhood indicators differ in \(2c_{ij}\) coordinates, writing the count on the pair regardless of orientation. Indeed for \(i\to j\) the difference \(O(j)\setminus O(i)\) has size \(c_{ij}\) and the two rows have weight \(r\). Incoming rows give the same distances. Thus the sum of squared distances to the mean of any \(k\) outgoing rows, or any \(k\) incoming rows, is at least \((k-1)\kappa r\) by the pairwise distance identity.

For disjoint sets \(D,E\) of limiting normalized sizes \(b_0,s_0>0\), suppose \(D\to E\) except for \(o(r^2)\) pairs. The outgoing rows on \(D\) have a reference vector equal to \(1/2\) on \(D\), one on \(E\), and \(1/5\) elsewhere. The mean squared distance to this vector, divided by \(r\), is
\[
 b_0/4+(2-b_0-s_0)/25+(3/5)(1-s_0-b_0/2)+o(1)
 =17/25-A b_0-B s_0+o(1).
\]
This counts wins outside the rectangle by subtracting the internal wins and those on \(E\). For the incoming rows on \(E\), use the reference \(g_E\) with \(D,E\) interchanged. Subtracting within-group variance gives
\[
 A b_0+B s_0\le M,\qquad A s_0+B b_0\le M .
 \tag{2.1}
\]
If \(J\subseteq E\) has limiting normalized size \(t>0\), its mean incoming row \(p_J\) satisfies
\[
 t\|p_J-g_E\|_2^2/r\le s_0(M-A s_0-B b_0)+o(1).
 \tag{2.2}
\]
Indeed split \(E\) into \(J\) and the rest, subtracting each group's within-group variance before retaining the first group's squared mean error. This loses at most two rows in the variance estimate. For an exact rectangle, the first bound of (2.1) holds up to \(o(1)\) whenever \(|D|\to\infty\), even if either normalized size vanishes. The only additional errors are \(O(1/|D|+1/r)\) from subtracting variance and counting internal wins.

### 2.2. Keeping the full second sample

Consider all pivots with both sides nonempty and \(h\ge-1/100\), so both \(d,q\ge\kappa-1/100\). Apart from \(o(r)\) pivots, we can take \(D,E\) as above, containing \(X,Y\) respectively up to \(o(r)\) losses, and a set \(W\subseteq O(v)\) satisfying both of the following conditions.

* Apart from \(o(r^2)\) incidences, all free arcs from \(Y\) end in \(W\).
* Orthogonally projecting the signed row \(k_v=\mathbf 1_{O(v)}-\mathbf 1_{I(v)}\) onto the indicators of the four cells \(W,D\setminus W,E\setminus W,\text{rest}\) gives squared norm at most \((R+o(1))r\).

To see this, sample \(k\) vertices of \(Y\) independently with replacement. Take \(D\) to be their common in-neighbors, so \(X\subseteq D\). A vertex missing fraction \(p_*\) of \(Y\) contributes \(p_*(1-p_*)^k|Y|\le |Y|/(k+1)\) expected missed pairs. With probability at least \(3/4\) there are at most \(4n|Y|/(k+1)\) such pairs. Let \(E\) consist of vertices outside \(D\) missed by at most \(n/\sqrt k\) rows of \(D\). Only \(O(n/\sqrt k+1)\) vertices of \(Y\) are lost, since even inside \(D\) at most \(2n/\sqrt k+1\) vertices can pass the test by counting pairs among them. An independent second sample of \(k\) heads in \(Y\) gives \(W\) by uniting their full free out-neighborhoods. Every such neighborhood lies in \(O(v)\) by the marking condition. The same expectation bound, now for each possible end vertex with \(p_*\) the fraction of heads sending it a free arc, proves the incidence assertion with error \(4n|Y|/(k+1)\) with probability at least \(3/4\).

For fixed tuples these cells are fixed independently of \(v\). Distinct signed rows divided by \(\sqrt r\) have inner product at most \(R+O(1/r)\), by the row distances above and the bounded change at diagonal coordinates. Their norms are \(\sqrt2\). In the projected ball of dimension at most four, group the rows into boundedly many cells of arbitrarily small fixed diameter. The squared norm of the original mean of a group of \(l\) rows is at most \(R+O(1/r)+2/l\). Each projection differs from the projection of this mean by at most the cell diameter. Consequently for any fixed tolerance \(\zeta>0\), only \(O_\zeta(1)\) rows per tuple can exceed \(R+\zeta\) in projected squared norm. Each eligible pivot has at least a positive fraction depending only on \(k\) of all \(n^{2k}\) tuples meeting the two incidence tests. Double counting shows only \(O_{k,\zeta}(1)\) pivots lack a good pair of tuples. Let \(k\) grow and \(\zeta\) decrease sufficiently slowly, taking \(k=i,\zeta=1/i\) only after these exceptions number at most \(r/i\). This proves both assertions with uniform vanishing errors.

Pass to any subsequence of these typical pivots with \(\liminf h\ge0\), taking further subsequences so all bounded scalars converge. Use the symbols for their limits. Put
\[
 w=|W|/r,\quad j=|W\cap Y|/r,\quad y=d-j,\quad z=w-j .
\]
In \(D\setminus W\) the limiting loss fraction of \(v\), say \(\ell\), accounts for at least \(q\) normalized losses. Retain mass \(b=q/\ell\) of this cell at its original mean. In \(E\setminus W\) retain mass \(s-j=y/\ell'\) at its original win fraction \(\ell'\), taking mass zero if \(y=0\). These masses fit since \(X\) lies outside \(W\) and \(Y\setminus W\) accounts for \(y\) wins. We have \(b\le b_0,\ s\le s_0\). Merge the two leftover masses with the rest at the weighted average of their means. This decreases or preserves the squared projection bound by convexity. The signed row has sum zero, so
\[
 \mathcal P=w+\frac{(2q-b)^2}{b}
 +\frac{(2d-s-j)^2}{s-j}
 +\frac{(z+b-2q+2d-s)^2}{2-z-b-s}\le R ,
 \tag{2.3}
\]
where an empty cell contributes zero. In particular \(q\le b,\ d\le s,\ d+q\ge1\), and (2.1) implies \((s,b)\) lies in the triangle with vertices
\[
 (L,1-L),\quad(1-L,L),\quad(M/(A+B),M/(A+B)).
 \tag{2.4}
\]
Also \(0\le y\le d,\ 0\le z\le1-d\), the latter since \(W\subseteq O(v)\).

### 2.3. Reverse charges

Charge a marked arc \(vi\) the amount \(\delta_i/a_i\), where \(\delta_i=(-h'_i)_+\). Let \(Q_v\) be the sum sent by \(v\), divided by \(r\). Then \(\sum_v Q_v\le\sum_i\delta_i\). We show that on the subsequences above,
\[
 \liminf (Q_v-h_v)\ge 1/2500 .
 \tag{2.5}
\]
Call heads \(i\in Y\) with \(p_i\le r^{-1/3}\) sinks, and let \(u\) be their limiting normalized number. Their internal arcs are all but \(o(r^2)\) unmarked since \(d_i\le p_i\). Thus the sum of their \(a_i\) divided by \(r\) is at most \(u-u^2/2+o(1)\). For \(u>0\), summing \(\delta_i/a_i\ge(1-r^{-1/3})/a_i-1\) and applying Cauchy gives a limiting lower bound \(u^2/(2-u)\) for their contribution. The zero case follows by nonnegativity.

For other heads their free successors have size greater than \(r^{2/3}\) and are beaten by all their marked predecessors. The one-sided version of (2.1) in reverse gives \(A p_i+B a_i\le M+o(1)\). Therefore \(p_i\ge L+B h'_i/(B-A)-o(1)\) and \(a_i\le M/B+o(1)\). It follows that \(\delta_i/a_i\ge K(L-p_i)-o(1)\), uniformly, using the positive part of the numerator bound before dividing.

Let \(J\) be these other heads lying in \(E\), of limiting normalized size \(t=d-u\). If \(t>0\), (2.2) bounds the squared error of their mean incoming row divided by \(r\) by \((1-L)\epsilon/t+o(1)\), with \(\epsilon=M-A s-B b\), since \(s_0\le1-L\) by (2.1) and \(s_0+b_0\ge1\). The error sums to \(o(r)\) on \(J\), by the exact count of internal arcs. Thus when counting wins into \(W\) one can test this error against \(\mathbf 1_W-\mathbf 1_J\). Its squared test norm divided by \(r\) is at most \(y+z+u+o(1)\). The reference win sum on \(W\) divided by \(r\) is at most \(4w/5-3j/10=d/2-y/2+4z/5\), since at least \(j\) normalized vertices are in \(E\cap W\). All but negligible free incidences end in \(W\). Hence
\[
 \limsup\frac1r\sum_{i\in J}p_i
 \le t(d/2-y/2+4z/5)+\sqrt{(1-L)\epsilon t(y+z+u)} .
\]
The formula holds trivially if \(t=0\). This gives the following lower bound for the left side of (2.5)
\[
 \frac{u^2}{2-u}+1-d-q+
 K\left[t(L-d/2+y/2-4z/5)-\sqrt{(1-L)\epsilon t(y+z+u)}\right].
 \tag{2.6}
\]

### 2.4. Exact tangent certificate and summation

Here is the full numerical certificate for (2.6). Divide the first two entries of each row by 100 to obtain the endpoints. Divide the six parameters by 100000.

~~~text
lo hi     V     F     C     H     P     N
 0 20 88854 46677  5802 81570 30102 34701
20 30 83128 47708 12280 79816 35287 26609
30 35 79774 43079 15546 79074 38924 21784
35 40 79227 39652 15997 77851 39538 19171
40 45 77441 38000 18131 78364 42152 16718
45 50 75677 38000 19915 77451 44834 11580
50 60 73197 38000 22403 77174 49218  6090
~~~

Choose the interval containing \(t\) and let \(m_0\) be its midpoint. These intervals suffice since \(0\le t\le d\le1-L<3/5\). Replace \(u^2/(2-u)\) by its lower tangent \((4/(2-N)^2-1)u-2N^2/(2-N)^2\). By Young's inequality and \(t^2\ge2m_0t-m_0^2\), replace the square root by the upper bound
\[
 H\epsilon+\frac{1-L}{4H}\big[t(y+z+d-2m_0)+m_0^2\big] .
\]
Finally add \(P(\mathcal P_{\rm lin}-R)\le0\), where \(\mathcal P_{\rm lin}\) uses \(2\lambda a-\lambda^2 b_*\) for each quotient \(a^2/b_*\) of (2.3), with \(\lambda=V,F,C\) in order. This stays valid at zero mass.

After substituting \(u=d-t,j=d-y,w=j+z\), the result is affine in \(t\) for fixed other variables and jointly affine in the rest at fixed \(t\). Test both interval endpoints, then both endpoints of the ranges for \(y,z\), then \(q\in[1-d,b]\), then \(d\in[1-b,s]\), and finally the three vertices (2.4). Each endpoint substitution preserves affinity in the remaining variables. We may relax \(u\ge0\) for this last affine check. All \(7\cdot2^5\cdot3=672\) values exceed \(1/2500\), as checked by **check_matching** with rational arithmetic. This proves (2.5).

By the subsequence argument there exists a fixed \(0<\xi<1/10000\) such that eventually every typical pivot with both sides nonempty and \(h\ge-\xi\) satisfies \(Q_v\ge h+1/5000\). Otherwise take increasingly late failures with \(h\ge-1/i\). Write \(P_+,P_-\) for the sums of the positive and negative parts of \(h\), and use primes for the reverse sums. All positive \(h\) require both sides nonempty. If \(k\) counts the typical pivots in the stated range, summing the charges gives
\[
 P'_-\ge P_+ + k/10000-o(r).
\]
The reversed tournament gives \(P_-\ge P'_+ + k'/10000-o(r)\). Since \(P_+>P_-\) and \(P'_+>P'_-\), we have \(k,k'=o(r)\), then \(P_+,P_-=o(r)\).

Some vertex has positive \(h'\), hence more marked predecessors than outgoing arcs in \(N(\mathcal A)\). Even one marked predecessor forces at least \(\mu\) such outgoing neighbors through its returns. Consequently at least \(\mu\) distinct tails have \(d>0\). For any fixed \(0<\eta<\min(\xi,\kappa/4)\), all but \(o(r)\) of these tails have \(h\ge-\eta\), and all but \(o(r)\) must then have \(q=0\) and \(d\ge1-\eta\). They receive no marked arcs. Among \(l\) such tails all \(\binom l2\) internal arcs are omitted, so \(l\le1+2\eta r\), contradicting \(l\ge\mu-o(r)\). This finishes the proof.

## 3. Finite shadow coverage by weighting the closing arc

**Theorem.** In a regular tournament on \(2r+1\) vertices, \(r\ge1\), each of the following hypotheses on the minimum cyclic triangle count \(\mu\) suffices for shadow coverage, \((*_{\rm DUAL})\) and a fractional perfect matching of \(G_T\).

| Minimum degree parameter \(r\) | Count hypothesis |
|---:|---:|
| 1 | \(\mu>8r/27\) |
| 160 | \(\mu\ge .296r\) |
| 300 | \(\mu\ge .295r\) |
| 500 | \(\mu\ge .294r\) |
| 1500 | \(\mu\ge .293r\) |

The first line is an all-order improvement on [W2, §4.2](../astra_w2_3_frontier3_global_fpm_and_lpcob/report.md). The last lines give explicit cutoffs. W2's \(.288r\) for sufficiently large \(r\) remains stronger asymptotically. The bounds below use two finite arithmetic checks, given in the companion script.

### 3.1. The baseline and its residual cuts

Here \(c_{ij}\) counts cyclic triangles on the arc \(i\to j\). For a regular tournament this equals one plus the number of paths \(i\to k\to j\), by comparing the out-neighborhoods of \(i,j\). Their symmetric difference has size \(2c_{ij}\).

At \(v\), use a matrix with rows \(i\in I(v)\), columns \(y\in O(v)\), supported on \(y\to i\), with nonnegative entries and all row and column sums at most one. An entry for \(i\to v\to y\to i\) covers the row arc \(iv\) and the closing arc \(yi\). Shadow coverage requires total coverage at least one on each arc. Multiplication of
\(\alpha_{iv}+\beta_{vy}\ge\pi_{iv}+\pi_{yi}\)
by these entries and summation give \(\sum(\alpha+\beta)\ge\sum\pi\) for nonnegative data, the indicated dual.

In the graph \(G_T\) of arcs joined by common cyclic triangles, an independent set can use at most one of the two covered arcs at each entry. Route that entry's weight from the selected arc to \(vy\). Each selected arc sends at least one and every recipient gets at most one by the column bounds. This gives \(|N(A)|\ge |A|\) for every independent \(A\). In the bipartite double cover, for an arbitrary left set \(S\) the vertices of \(S\setminus N(S)\) are independent with neighbors in \(N(S)\setminus S\), so Hall holds. Average a perfect matching of the cover with its transpose for the fractional perfect matching.

Fix \(a=51/20,\ g=2r/5\). Place at each allowed corner the baseline
\[
       P^{(v)}_{iy}=\frac{a}{r^2}(2g-c_{yi})_+ .
\]
In any row, among \(d\) active closing arcs \(yi\), the sum of their counts is at least \(d+\binom d2\). Every pair of the \(y\)'s contributes a transitive path. The same argument applies to a column. Hence each baseline load is at most \(a(2g)^2/(2r^2)=102/125<1\).

Use the positive part of one minus total baseline coverage as the residual direct demand on each row. This fits its residual row capacity. To fill these demands it suffices that each set of positive-demand rows has total demand at most the remaining capacity of its neighboring columns, by the max-flow min-cut theorem applied to rows and columns with unbounded capacities on allowed links. For a full neighborhood this follows by comparing total residual capacities.

Take a nonempty set \(X\) of such rows with neighborhood \(Y\), nonempty complement \(Z=O(v)\setminus Y\), and \(W=I(v)\setminus X\). Use \(x,z,b,w\) for the sizes of \(X,Z,Y,W\) respectively. Thus \(X\to Z,\ b=r-z,\ w=r-x,\ h=x+z-r\). For any real lower bound \(0<M\le\mu\) we have \(b,w\ge M\) by the minimum row and column degrees. Set \(c_i=c_{iv}\) for \(i\in X\), \(C=\sum_{i\in X}c_i\). After canceling the baseline on \(X\times Y\), the condition becomes
\[
 a F\ge h r^2,\qquad
 F=\sum_{i\in X} c_i(2g-c_i)_+
     -\sum_{\substack{y\in Y,u\in W\\y\to u}}(2g-c_{yu})_+ . \tag{3.1}
\]
The first term is the shadow on \(X\) in units of \(a/r^2\). In particular it is nonnegative.

### 3.2. Counting the witnesses for the second term

Call the pairs giving positive summands in the second term active, with degrees \(d_u,d_y\) on \(W,Y\). Every two active arcs at the same endpoint give one transitive path with intermediate vertex in \(W\) or \(Y\). Including the one in each \(c_{yu}\), these account for at least \((\sum d_u^2+\sum d_y^2)/2\). Thus if there are \(D\) active pairs, the second sum is at most
\(2gD-(1/w+1/b)D^2/2\le 2g^2bw/(b+w)\).
Also \(M\le c_i\le b\), hence
\[
       F\ge Mbx+(2g-M-b)C-\frac{2g^2bw}{b+w}.                 \tag{3.2}
\]
This uses \(c_i(2g-c_i)=Mb+(2g-M-b)c_i+(c_i-M)(b-c_i)\).

For the sharper calculation, a side means either the original data \(X,Z,Y,W\) (side 1) or the same data after reversal and exchange of \(X,Z\) and \(Y,W\) (side 2). Thus \(c_i\) on side 2 counts the original arc \(vi\) for \(i\in Z\). Each formula for one side uses its own \(x,z,b,w,C\). Write
\[
 p_u=|\{i\in X:i\to u\}|,\quad t_i=c_i-M,\quad
 u_i=d_X^+(i)-(x-1)/2,\quad A=C-Mx.
\]
For \(i\to u\), at least \(d_u+c_i-b\) active predecessors of \(u\) beat \(i\), since all \(c_i\) returns lie in \(Y\). This gives additional transitive paths through \(X\). Each \(i\) beats \(c_i-1-d_X^+(i)\) members of \(W\), by regularity. Consequently the additional count on this side is at least
\[
 \sum_{u\in W} p_u(d_u+M-b)
        +\sum_{i\in X}t_i(c_i-1-d_X^+(i)).
\]
The two sides use disjoint intermediate sets. In subtracting the second sum of (3.1), split the cost \(2g\) equally between the two endpoints. Completing a square at each \(u\) gives
\[
 \tfrac12d_u^2-gd_u+p_u(d_u+M-b)
 \ge -\tfrac12g^2+(g+M-b)p_u-\tfrac12p_u^2
             +\tfrac12\operatorname{dist}(g,\mathbb Z)^2,      \tag{3.3}
\]
as \(d_u+p_u\) is integral.

Here are the needed column estimates. Put \(P=x(x-2h-1)/2\), the total wins of \(X\) over \(Y\cup W\), obtained by subtracting wins on \(X,Z,\{v\}\). There are \(xb-C\) wins on \(Y\) and \(C-x(x+1)/2\) on \(W\). If \(\ell_j\) is the column sum of the outgoing rows on \(X\), the lower bound on row distances gives
\(\sum_j\ell_j(x-\ell_j)\ge Mx(x-1)\).
Internal columns contribute \(x(x^2-1)/4-\sum_i u_i^2\), since \(\ell_i=(x-1)/2-u_i\) and \(\sum u_i=0\). Therefore
\[
 \sum_{u\in W}p_u^2+\sum_{i\in X}u_i^2
 \le x(x^2-1)/4+xP-Mx(x-1)-\sum_{y\in Y}\ell_y^2 .          \tag{3.4}
\]
Let \(S_b(L)=\min\{\sum_{j=1}^b l_j^2:l_j\in\mathbb Z,\ \sum l_j=L\}\).
Moving one unit between two entries differing by at least two shows that for \(L=qb+s,\ 0\le s<b\), this is \(bq^2+s(2q+1)\), in particular at least \(L^2/b\).

In twice the bound for \(F\), the internal deviations from (3.4) satisfy
\[
 \sum_i(u_i^2-2t_i u_i)\ge A^2/x-\sum_i t_i^2
\]
by Cauchy. On side 1, combine the last term of the additional path count with the supply remainder \(t_i(b-c_i)\) from (3.2), before doubling. This leaves \(t_i(b-1-d_X^+(i))\). Using \(\sum t_i^2\le(b-M)A\), the combined contribution after doubling, including the deviations, is at least
\((b+M-x-1)A+A^2/x\).
On side 2 there is no supply remainder. The corresponding bound is
\((2M-x-1)A+2A^2/x\), by \(\sum t_i^2\ge A^2/x\).

For convenient reproduction, put
\[
 (\alpha,H,j)=
 \begin{cases}
 (6g-3b+M-x,\ Mx(b-M+x),\ 1)&\text{side 1},\\
 (2g-2b+4M-x,\ Mx(x-2M),\ 2)&\text{side 2}.
 \end{cases}
\]
Substituting the last two bounds and (3.4) into (3.3), including \(2[Mbx+(2g-M-b)C]\) on side 1 only, gives \(2F\ge L_1+L_2\), where the expression for each side is
\[
\begin{split}
 L_j={}&\alpha C+H+x^2(x/4-g)-wg^2+S_b(xb-C)\\
       &+x(b-M-g)+x^2/2-C+x/4+jA^2/x
                      +w\operatorname{dist}(g,\mathbb Z)^2 . \tag{3.5}
\end{split}
\]
All sign changes here concern the closing arcs in the second sum of (3.1). No information on optimal shadow matrices is required.

### 3.3. Reproducible finite and uniform checks

**Orders \(r<160\).** Take \(M=\lfloor 8r/27\rfloor+1\). For either side put
\[
 U=x\lfloor x^2/4\rfloor+xP-Mx(x-1),\quad s=b+w,\quad V=sU-P^2.
\]
Bounding each internal column contribution by \(\lfloor x^2/4\rfloor\) in the distance count proves
\[
 S_b(xb-C)+S_w(C-x(x+1)/2)\le U,\qquad
 [s(xb-C)-bP]^2\le bw V.                                    \tag{3.6}
\]
The second inequality uses Cauchy on both groups. Require \(P,V\ge0,\ Mx\le C\le xb,\ C\ge x(x+1)/2\) and intersect these restrictions with the integer interval from the second inequality, using an integer square root.

First test rectangles with \(h=1\). If both sides cannot simultaneously pass these interval tests, ordinary Hall holds at every pivot, since a failed cut could be shrunk to \(h=1\). Use local perfect matchings alone at such orders. For all remaining orders the checker ranges over \(1\le x,z\le r-M\). It first uses the nonnegative supply or (3.2) at the worse endpoint. Next it drops the last two nonnegative terms in (3.5) and replaces \(S_b(L)\) by \(L^2/b\). The resulting convex quadratics are minimized separately over the integer intervals by testing integers at the clamped stationary points. For surviving cuts enumerate \(C\) on each side separately, using all of (3.6) and (3.5), also discarding side 1 values already proved by (3.2). The test is always \(a(L_1+L_2)\ge2hr^2\) when using (3.5), with lower bounds rounded down. There are 39 orders handled by local Hall, 4,895 size pairs reaching the quadratic test and 15 reaching the refined test.

**Uniform checks.** For each remaining table row let \(R\) denote its cutoff and \(k\) its count ratio. Take \(M=kr\). In the rest of this paragraph normalize all sizes and \(g\) by \(r\), \(C\) by \(r^2\) and (3.5) by \(r^3\). Thus \(g=2/5\) and replace \(M\) by \(k\) in normalized expressions. Put \(t=1/r\le1/R\), \(s=b+w\). The relaxed bound from (3.5) is
\[
 \alpha C+H+x^2(x/4-g)-wg^2+\frac{(xb-C)^2}{b}
       +t[x(b-k-g)+x^2/2-C].                                  \tag{3.7}
\]
Here the additional \(xt^2/4\) has also been dropped. In (3.6) relax the floor, and write \(p=(x/2-h-t/2)/s\). Completing the square gives
\[
 \left|C-\frac{xb(2-x+t)}{2s}\right|
 \le x\sqrt{\frac{bw}{s}\Delta},\qquad
 0\le\Delta=x/4+s p(1-p)-k(1-t/x)
 \le\frac{10-x-9z}{16}-k+\frac{k/x-1/4}{R}.
\]
The last step uses \(p(1-p)\le1/16+p/2\) and \(x\le1-k<4k\).

The script bisects both size coordinates, starting on the unit square. It intersects with \(x,z\le1-k\) and uses the largest \(h\) of the box. To bound \(C/x\), the rightmost upper bound for \(\Delta\) decreases in both sizes, \(bw/(b+w)\) increases in both factors, and \(b/(b+w)\) increases in \(b\) and decreases in \(w\). The interval is also intersected with \(kx,x^2/2\le C\le xb\), using just these trivial bounds if the lower endpoint of \(x\) is zero. A negative upper bound on \(\Delta\) rules out the box.

For clarity, use subscripts \(-,+\) for box endpoints. In (3.7), minimize
\(\alpha_- C+(x_-b_--C)_+^2/b_+\)
over \(C\ge C_-\) when \(\alpha_-\ge0\), at \(\max(C_-,x_-b_--\alpha_- b_+/2)\). Otherwise use \(\alpha_- C_+\) alone. The first \(H\) increases in \(x,b\) on this domain, and the second is \(k((x-k)^2-k^2)\). Also \(x^2(x/4-g)\) decreases for \(0\le x\le1\). Bound the last term below by
\(\min(0,x_- b_- - x_+(k+g)+x_-^2/2-C_+)/R\).
These give lower bounds on both sides. The simple check (3.2) uses the same interval conventions and the upper bound on \(bw/(b+w)\). Each accepted box proves (3.1) throughout it or contains no possible cut. All endpoints round outwards on integer scales with size unit \(1/(1000\cdot2^{17})\). An unresolved box at depth 17 fails the check. For the four cutoffs the numbers of boxes visited are \(5761,4485,6545,13745\), with maximum depths \(12,11,12,15\) respectively. This completes the finite proof. \(\square\)

## 4. Finite averaged bounds from a vertex order

Throughout this section \(m=\binom n2\), \(0\le x_e\le1\), and the outgoing and incoming masses at each \(v\) have common value \(f_v\). Write \(O(v),I(v)\) for the two neighborhoods. For an arc \(u\to v\) put \(C_{uv}=O(v)\cap I(u)\) and \(c_{uv}=|C_{uv}|\). We use precisely the averaged inequalities
\[
 c_{uv}x_{uv}+\sum_{z\in C_{uv}}(x_{vz}+x_{zu})\le c_{uv}.
 \tag{4.1}
\]
Both results therefore apply also to the pointwise and balanced binary problems. They allow minimum return count zero.

### 4.1. Arbitrary single reversals and separated simultaneous reversals

**Theorem.** Start with the rotation on \(\mathbb Z/(2r+1)\), \(r\ge1\), with forward lengths \(1,\ldots,r\). Reverse any **one** arc, of any length. Then \(2\sum x_e\le m\), with an improvement to \(m-1\) for length \(r\).

More generally, the following rule permits simultaneous reversals, with bound \(m-b\) for \(b\) reversals of length \(r\). Let \(H_i=\{i,i+r\}\). For each reversal translate the numbering so its original arc is \(0\to j\). Reserve the indices of all \(H_i\) incident to \(0\) or \(j\). If \(3j>2r+3\) and \(j<r\), also reserve the indices of the edges of the path
\[
                    0,\ r,\ -1,\ r-1,\ -2,\ \ldots,\ -(r-j),\ j
\]
of \(2(r-j)+1\) steps of length \(r\). Translate back. The only separation requirement is that distinct reversals have disjoint sets of reserved indices. In particular, for \(3j\le2r+3\) or \(j=r\) it suffices that different reversals have disjoint endpoints with no length-\(r\) edge between their endpoint sets.

**Proof.** Let \(h_i\) be the mass on \(H_i\) in its final direction, and put \(\Delta_i=f_i+f_{i+r}-r\). Then
\[
                         \sum_i\Delta_i=2\sum_e x_e-m .
\]
If neither endpoint is affected, \(I(i)=O(i+r)\) has size \(r\), so (4.1) gives \(\Delta_i\le-rh_i\). We bound the sum on each reserved set separately. Translate one reversal to \(0\to j\) as above, and put
\[
 X=x_{j0},\qquad p=x_{j,r+1},\qquad q=x_{r+j,0},
 \qquad Y=p+q,\qquad H=h_j+h_{r+1}.
\]
All endpoints of reserved pairs in this group are untouched by the other reversals. Thus the two neighborhoods determining each constraint used below coincide with those in the single-reversal calculation. Reflection \(i\mapsto j-i\) together with arc reversal preserves that local calculation and takes the reserved set to itself. When reflecting an inequality we transform the assignment as well, so no symmetry of \(x\) is assumed.

At \(H_j\) the \(r-1\) returns exhaust \(I(j)\) and omit only \(0\) from \(O(r+j)\). Applying (4.1) here and at the reflected pair gives
\[
 \Delta_j\le q-1-(r-1)h_j,\qquad
 \Delta_{r+1}\le p-1-(r-1)h_{r+1}.
 \tag{4.2}
\]
For \(j=r\) the only remaining member is the reversed \(H_0\). Its returns \(1,\ldots,r-1\) exhaust \(O(0)=I(r)\), so \(\Delta_0\le-1\), including when \(r=1\). This group contributes at most \(-1\).

Suppose \(j<r\). The \(r\) returns at \(H_0\) exhaust \(O(r)\) and omit only \(j\) from \(I(0)\). Thus
\[
 \Delta_0\le X-rh_0,\qquad
 \Delta_{r+j+1}\le X-rh_{r+j+1}.
 \tag{4.3}
\]
The reversed arc itself gives
\[
 U:=\sum_{k=1}^{j-1}(x_{0k}+x_{kj})\le(j-1)(1-X).
 \tag{4.4}
\]
Assume the group has positive sum of \(\Delta_i\). By (4.2) and (4.3), since extra reserved indices have nonpositive contributions,
\[
             Y>2(1-X)+(r-1)H,\qquad
             \Delta_j+\Delta_{r+1}>-2X .
 \tag{4.5}
\]

For \(3j\le2r+3\), use the arc \(r+j\to0\), whose returns are \(j+1,\ldots,r\). The mass to them from \(0\) is \(f_0-\sum_{k=1}^{j-1}x_{0k}\). Their mass into \(r+j\) is at least \(f_{r+j}-h_j-(j-1)\), since its other predecessors are \(j\) and \(r+1,\ldots,r+j-1\). Add (4.1) here and at the reflected arc \(j\to r+1\). Using (4.4) and (4.5) gives
\[
 (r-j)Y\le U-2+H-\Delta_j-\Delta_{r+1}
                  <(j-3)(1-X)+H .
\]
This contradicts (4.5) because \(2(r-j)\ge j-3\) and \((r-j)(r-1)\ge1\). When \(j=1\) the two arcs used here are themselves \(H\)-pairs and the same inequalities hold.

It remains to handle \(3j>2r+3,\ j<r\). For each \(j\le k\le r\) take the initial \(2(r-k)+1\) edges of the reserved path, ending at \(k\). The alternating sum of their \(\Delta_i\), starting positive, telescopes to \(f_0+f_k-r\). The positive slots start at \(0,-1,\ldots,-(r-k)\), the negative slots at \(r,r-1,\ldots,k+1\). All negative slots have \(\Delta_i\le0\). The only possible positive contributions to the group sum are at \(0,r+j+1\), each at most \(X\). The positive slots contain both these indices for \(k=j\) and just the first for \(k>j\). Positivity of the group sum consequently implies
\[
                  f_0+f_j>r,\qquad f_0+f_k>r-X\quad(k>j).
\]
For \(k>j\) the returns at \(0\to k\) are \(r+1,\ldots,r+k\). They omit \(r-k\) terms from \(O(k)\), and \(r-k\) terms plus the flipped arc from \(I(0)\). Hence
\[
           kx_{0k}\le k-f_0-f_k+2(r-k)+X<r-k+2X .
\]
Reflection gives the same bound on \(k x_{j-k,j}\). With \(s=r-j\) this yields
\[
 U=f_0+f_j-\sum_{k=j+1}^r (x_{0k}+x_{j-k,j})
    > r-\frac{s(s-1+4X)}{j+1}\ge(j-1)(1-X).
\]
Indeed \(j>2s+3\) makes both \(s+1-s(s-1)/(j+1)\) and \(j-1-4s/(j+1)\) positive. This contradicts (4.4), finishing the proof by summing the group bounds. \(\square\)

### 4.2. A feedback arc bound using the cost of wrapping paths

**Theorem.** Suppose some linear order has \(k\) backward arcs. For any integer \(q\ge1\) with \(3q\le n\), put
\[
 F_q=\frac{q(n-1)}4-\frac{q(q-1)}2,\qquad
 C_q=\begin{cases}
 q(q^2-1)/12 & q\ \text{odd},\\
 q(q^2-4)/12 & q\ \text{even}.
 \end{cases}
\]
Then \(k\le F_q+C_q/n\) implies \(2\sum_e x_e\le m\). In particular \(q=\lfloor4n/15\rfloor\) gives a cutoff \((331/10125)n^2+O(n)\). The \(F_q\) term alone requires only balance and the box bounds. In a tournament the minimum \(k\) over orders equals the minimum size of a feedback arc set, since the remaining acyclic graph has a topological order.

**Proof.** Number the vertices \(0,\ldots,n-1\) in order. On each ordered pair let \(z\) equal its arc mass if present and zero otherwise. Put \(d=(v-u)\bmod n\) in \(1,\ldots,n-1\) for its clockwise length. Summing the ordinary differences \(v-u\) against \(z\) gives zero by balance, so \(\sum dz=n\sum_{\rm back}x_e\). A violation implies
\[
 n(k-F_q)>
 L:=n\sum_{\rm back}(1-x_e)+
      \sum_{d<q}(q-d)(1-z)+\sum_{d>q}(d-q)z .
 \tag{4.6}
\]
Here the first sum is over actual backward arcs, the other two over ordered pairs. This follows by expanding and using the \(n\) ordered pairs of each length.

Consider ordered paths of clockwise lengths \(a,b\) wrapping the cut between \(n-1\) and \(0\), regardless of the actual orientations. Use all triples of positive integers
\[
           u=q-a,\quad v=q-b,\quad w=a+b-q,\qquad
           u+v+w=q,\qquad \max(u,v,w)\le q/2.
\]
Give a path weight \(1/2\), reduced to \(1/4\) if any coordinate equals \(q/2\). Holding one coordinate \(u\) fixed, the sum of weights over the other two is at most \(u/2\). Indeed for \(q=2h+1\) there are \(u\) choices. For \(q=2h,\ u<h\) there are \(u+1\) choices with both endpoints discounted, and for \(u=h\) there are \(h-1\) discounted choices. The same bound holds in each coordinate. The total weight on triples is therefore \(h(h+1)/4\) for odd \(q\) and \((h^2-1)/4\) for even \(q\), by the displayed slice counts. There are \(a+b=q+w\) wrapping starts per triple, since \(a+b<n\). By symmetry the total weight of the paths is \(4q/3\) times the triple weight, exactly \(C_q\).

We now allocate these weights to terms of \(L\). Each path has one short backward link \(e\), one short forward link \(f\), and a proposed backward shortcut of length \(a+b\).

* When the shortcut is present its long-length term and its backward deficit together give at least \(w\). For a fixed shortcut, each decomposition of its length gives just one intermediate vertex, and the slice bound gives total demand at most \(w/2\).
* Otherwise charge the fraction \(1-z_f\) of the weight to the short deficit of \(f\). If the backward link is absent, charge the remainder to the short deficit of \(e\). For any fixed short ordered pair of length \(a\), using it in either position costs at most \(2(q-a)/2=q-a\) before applying the fractions, by the slice bounds.
* In the remaining case the backward link is present. A nonzero remainder requires \(f\) present too. The two links then belong to a cyclic triangle, and the remainder is the weight times \(x_f\). For fixed \(e\), each such \(f\) occurs at most once, because the two oriented links determine the ordered path. By (4.1) their total charge is at most \(c_e(1-x_e)\le n(1-x_e)\).

The backward deficits in the first and last cases are on disjoint length ranges. Thus \(L\ge C_q\), contradicting (4.6) under the stated hypothesis. \(\square\)

The companion check enumerates the return sets and reserved paths on finite rotations. It also counts the path weights in quarters and checks the slice and charging bounds. These checks test the formulas used in the proofs.

## 5. Weighted Eulerian consequences

Let \(E\) be an oriented graph with no directed cycle of length at most four. Take nonnegative vertex weights of total one with \(p(O_E(i))=p(I_E(i))\) at every vertex. Restrict to the positive support. Let \(H=E\cup E^2\), where the square means two-step reachability. This is oriented since opposite requirements give a closed walk of length at most four. Let \(Q\) be any tournament extending \(H\), with signed matrix \(K^Q\), and define
\[
 s_i=\sum_j p_j K^Q_{ij},\qquad g_{ij}=\sum_h p_h K^Q_{ih}K^Q_{jh}.
\]
**Corollary.** Each of the following three conditions suffices for
\[
             \sum_i p_i^2+4\sum_{ij\in E}p_ip_j\le1 .
\]

1. Some such completion has \(\sum_i p_i s_i^2\ge1/9\).
2. Some such completion has
\(\sum_{i\ne j}p_i p_j|g_{ij}|+\frac12\sum_i p_i^3\le1/3+\sum_i p_i s_i^2\).
3. In some linear order,
\[
   \sum_{ij\in H\ {\rm backward}}p_i p_j+\frac18\sum_i p_i^2
                         \le331/10125 .
\]

**Proof.** First take rational balanced weights, and integers \(N\to\infty\) with all \(N_i=Np_i\) divisible by four. Replace each vertex by the circular tournament of order \(N_i\) with arbitrary antipodes, marking lengths strictly below \(N_i/4\). Orient cross pairs by \(Q\), marking precisely the copies of \(E\). These marks are balanced, and no triangle has two marks. A triangle using cross pairs must project to three distinct vertices, where two marked arcs force the forward shortcut. Thus the marks give a feasible binary \(X\). This is the diagonal recovery construction of [U3, §1](../astra_u3_frontier3_lpcob_weighted_eulerian_ch4/report.md). In the limit,
\[
 \mathbb E Y\longrightarrow L=\sum_i p_i^2+4\sum_{ij\in E}p_ip_j-1,
 \qquad \mathbb E\sigma^2\longrightarrow\sum_i p_i s_i^2 .
\]
Indeed the internal marked outdegree is \(N_i/4-1\), and internal signed scores have magnitude one. Combining (1.1) and (1.12) gives \(L\le1/6-\tfrac32\sum p_i s_i^2\), proving the first implication. On cross pairs the Gram entries converge uniformly to \(g_{ij}\) since the endpoint blocks have bounded internal signed scores. Within block \(i\) the Gram matrix equals the constant \(1-p_i\) plus \(p_i\) times the internal Gram matrix. The internal mean of \(Y\) tends to zero and its internal Gram correlation tends to \(1/2\) by §1.6. Equation (1.1) now bounds \(L\) by the left side minus the right side of condition 2.

For condition 3 orient unspecified pairs of \(Q\) forward in the given order. Order blocks consecutively, cutting each at its circular origin. The backward count in a block is \(\sum_{1\le j<N_i/2} j+O(N_i)=N_i^2/8+O(N_i)\). For \(q=\lfloor4N/15\rfloor\), (4.6) with its objective excess retained gives
\[
       \frac q2(2\sum x_e-m)\le N(k-F_q)-C_q .
\]
Indeed this is the identity preceding the path charges with the exact objective, and the path bound on the charges did not use an objective violation. Divide by \(N^3\) and take limits to obtain \(L/15\) at most the left side minus the right side of condition 3. Finally balanced rational probabilities are dense on the positive support by Gaussian elimination of the rational equalities and approximation of the free coordinates. The three bounds on \(L\) before imposing any inequalities pass continuously to real weights, including equality cases. \(\square\)

## 6. Verification and scope

Run from the repository root.

~~~sh
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_w3_3_frontier3_spectral_and_lpcob_closure/verify_astra_w3_3.py
~~~

The script uses only the standard library and integer or rational arithmetic. It verifies the interval and tangent certificates, the finite tournament enumeration and dual inequalities, the finite shadow cuts and the rotation and path-count checks. The estimates for unbounded orders, the passage to limits and the coverage of the enumeration are mathematical arguments above. Numerical optimization used to explore scalar constants and small LPs supplies no premise for these proofs. The finite enumeration has no conclusion for arbitrary larger tournaments.

The final run, with a 700000 KiB virtual memory limit, took 8.03 seconds and peaked at 14784 KiB resident memory. It exited with code zero and emitted no warnings. The rotation checks include 101 Gram computations, 528 single changes and 114 sets of multiple changes. The path weights are checked through \(q=64\).
