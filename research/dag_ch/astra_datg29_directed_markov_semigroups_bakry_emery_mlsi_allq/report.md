# Directed curvature, heat and entropy before the first possible return

**Directed Algebraic and Topological Graph Theory · Pillar 29 · Every integer \(q\ge2\)**

## Abstract

The absence of returns determines single-walk diagonal heat coefficients. Two independent walks can meet much sooner. We prove a sharp diagonal heat bound with cycle rigidity and identify the first collision term in ultracontractivity. We calculate the full curvature–dimension function of the tight interval by one rational matrix and a scalar secular equation. In a lexicographic substitution the internal and quotient curvatures couple through a single dimension constraint. Additional directions measure the Poincaré gaps of the receiving fibers. Integration of a reverse Poincaré inequality gives a girth-dependent curvature ceiling.

For entropy we give an exact substitution formula and converging rational bounds for the sharp modified log-Sobolev constant. On a common support, identical curvatures, gaps and centered heat norms at every time can coexist with arbitrarily different entropy decay. Even adding the entropy constant to this list fails to distinguish equality from strict inequality in the weighted game. Another family has linear-time heat relaxation and quadratic-time relaxation after symmetrization. We prove weighted Caccetta–Häggkvist criteria from full and truncated heat flow. The latter tolerates an overloaded column and a periodic factor. Local curvature or a two-step commutator can supply the needed conditional entropy loss.

Unrestricted weighted CH and the optimal curvature ceiling as a function of \(q\) alone remain open here. Exact formulas below include finite algebraic prescriptions and a two-sided limit for a transcendental optimization. We distinguish these from closed-form evaluations.

## 1. Conventions and context

Let \(D\) be a nonempty finite simple digraph, \(A_{xy}=[x\to y]\), \(O(x),I(x)\) the successor and predecessor sets, \(n=|V|\), and \(g=q+1\). The condition \(\mathrm{QFree}(q)\) forbids positive closed walks shorter than \(g\), equivalently cycles of those lengths by taking a shortest closed subwalk. In particular there are no loops or opposite arcs. Forward distance satisfies \(d(x,y)+d(y,x)\ge g\) off the diagonal.

With \(\Delta\) the probability simplex, finite minimax gives the binary score game
\[
 M=I+qA,\qquad v_q=\max_{w\in\Delta}\min_x(Mw)_x
               =\min_{p\in\Delta}\max_j(M^\top p)_j .
\]
The weighted inequality of the question is \(v_q\le1\). Uniform weights then give \(n\ge1+q\delta^+\). The similarly named [Lean predicate](../../../LeanCH/DATG/Core.lean#L401) uses soft kernels. A certificate on a sink component extends by zero. A singleton sink works directly. On a graph regular in both directions of degree \(d\), uniform strategies give \(v_q=(1+qd)/n\).

For analysis use an irreducible stochastic matrix \(P\) on \(n>1\) vertices, with \(P_{xy}>0\) only on arcs and stationary probability \(\pi>0\). Unless specified otherwise the graph is the support and the walk on a displayed graph is uniform on outgoing arcs. Write
\[
 L=P-I,\quad H_t=e^{tL},\quad P^*_{xy}=\pi_yP_{yx}/\pi_x,\quad
 S=(L+L^*)/2,\quad T=(L-L^*)/2,\quad \Pi f=\pi(f)\mathbf1 .
\]
Inner products use \(\pi\). Functions are real except in Fourier calculations. Subscript \(0\) on a norm means restriction to the mean-zero subspace. Jensen and stationarity give contraction. The maximum principle gives only constant fixed functions. The Poisson series makes \(H_t\) strictly positive for \(t>0\), so \(H_t\to\Pi\) by contraction of oscillations at each fixed positive time.

If the ambient graph is strong but a chosen kernel with positive stationary law is reducible, its support splits into closed components. Indeed a sink component has no outgoing stationary flow, hence no incoming flow by stationarity and positivity. Remove it and repeat. The local formulas then apply on each component and the heat kernel is block diagonal. More than one component gives global gap and MLSI constant zero by testing a nonconstant positive function constant on each component.

We use the outgoing Lin–Lu–Yau normalization of [Pillar 7, §§2–4](../astra_datg7_directed_ricci_curvature_and_magnitude_allq/report.md). On an arc its curvature is the infimum of \(1+Pf(x)-Pf(y)\) over functions increasing by at most one on every arc with \(f(y)-f(x)=1\). We cite its interval and binary calculations. [Pillar 2, §3](../astra_datg2_nonnormal_operator_resolvent_lovasz_allq/report.md) measures Schur departure in a score-dependent stationary metric. Our commutator acts on the heat walk. [Pillar 18, §§3, 7](../astra_datg18_directed_expanders_mixing_cutoff_allq/report.md) supplies the short-walk comparisons and the obstruction to a uniform singular-gap proof. The information-theoretic implication in §7 uses [Pillar 21, Theorems 1.1 and 7.1](../astra_datg21_channel_entropy_renyi_information_allq/report.md).

For background on curvature matrices and nonreversible Markov weights see [Cushing et al., curvature as an eigenvalue problem](https://arxiv.org/abs/2102.08687) and [Cushing et al., curvature sharpness and flow](https://arxiv.org/abs/2204.10064). For approximation of the ordinary log-Sobolev constant see [Faust and Fawzi](https://arxiv.org/abs/2101.04988). We give the computations for our conventions.

## 2. Two jumps and the curvature–dimension function

For a generator \(G\) put
\[
 \Gamma_G(f,h)=\tfrac12(G(fh)-fGh-hGf),\qquad
 \Gamma_{2,G}(f)=\tfrac12G\Gamma_G(f)-\Gamma_G(f,Gf).
\]
A repeated argument is suppressed. The forward, symmetric and drift forms use \(G=L,S,T\) respectively. In particular \(\Gamma_L(f,h)(x)=\frac12\sum_yP_{xy}(f_y-f_x)(h_y-h_x)\). All three forms are symmetric in the arguments. The signed part \(\Gamma_T=(\Gamma_L-\Gamma_{L^*})/2\) records reversal of the kernel. The local \(\kappa_N(x)\) is the largest \(K\) such that for every \(f\)
\[
 \Gamma_{2,L}(f)(x)\ge K\Gamma_L(f)(x)+(Lf(x))^2/N                    \tag{1}
\]
where \(0<N\le\infty,\ 1/\infty=0\). Take the minimum over \(x\) for \(\kappa_N\). A superscript \({\rm sym}\) uses \(S\) throughout.

### Theorem 1. Two jumps, drift and sharp local bounds

Pin \(f(x)=0\), sample \(x\to Y\to Z\), and put \(a=f(Y), b=f(Z)\). Then
\[
 2\Gamma_L=\mathbb E a^2,\qquad
 4\Gamma_{2,L}=\mathbb E(b-2a)^2-2\operatorname{Var}(a).             \tag{2}
\]
For \(U=O_P(x)\), set \(p_y=P_{xy}\), \(D_p=\operatorname{diag}(p)\) on \(U\). Define a quadratic form \(C_x\) on \(\mathbb R^U\) by the right side of (2), with \(b_z=a_z\) on \(U\), \(b_x=0\), and
\[
 b_z=2\frac{\sum_y p_yP_{yz}a_y}{(P^2)_{xz}}
 \quad (z\notin U\cup\{x\},\ (P^2)_{xz}>0).
\]
Then
\[
 \kappa_N(x)=\tfrac12\lambda_{\min}
   \left(D_p^{-1/2}(C_x-4pp^\top/N)D_p^{-1/2}\right),\qquad
 -\max(1,2/N)\le\kappa_N(x)\le \tfrac12 P^2_x(U)-2/N.                \tag{3}
\]
The lower endpoint is attained globally at every cutoff. The coefficient and dimension correction in the upper estimate are simultaneously sharp. In particular the uniform walk of constant outdegree \(d\) has curvature at most \((d-1)/(4d)-2/N\).

The exact integrated drift formula is
\[
 \pi\Gamma_{2,L}(f)=\|Sf\|^2-\tfrac14\langle f,[L,L^*]f\rangle,
 \qquad \pi\Gamma_{2,S}(f)=\|Sf\|^2.                                 \tag{4}
\]
The difference takes both signs for every nonnormal walk. With \(\lambda=\lambda_{\min}(-S|_{\mathbf1^\perp})\) one has \(\kappa_\infty\le\lambda\).

**Proof.** Expansion gives \(P^2 f^2-4P(fPf)+2Pf^2+2(Pf)^2\) at \(x\) for \(4\Gamma_{2,L}\). This is (2). Each free endpoint has its own weighted least-squares minimizer as displayed. A zero first layer has nonnegative cost, giving the eigenvalue formula. Dropping the square in (2) and subtracting \(4(\mathbb E a)^2/N\) proves the lower bound. For the upper bound take \(a=1\) and value 2 at new endpoints. There is no two-jump return. In the regular case \(d^2P^2_x(U)\) counts arcs inside \(U\), at most \(\binom d2\). The same matrix prescription with \((P+P^*)/2\) computes the symmetric curvature, keeping \(b_x=0\) even when there are returns.

Stationarity gives \(\pi\Gamma_L(f,h)=-\langle Sf,h\rangle\). Hence the first integral is \(\langle Sf,Lf\rangle\). Use \([L,L^*]=-2[S,T]\) and skew-adjointness of \(T\). A nonzero self-adjoint commutator of trace zero has both signs and vanishes on constants. Test an eigenfunction of \(-S\) at \(\lambda\) to get the last claim. The lower examples in §8 and upper examples below complete sharpness. \(\square\)

For a convolution on a finite abelian group, interchanging independent increments gives
\[
 4\Gamma_{2,L}(f)(x)=
 \sum_{s,t}p_sp_t\big(f(x+s+t)-f(x+s)-f(x+t)+f(x)\big)^2.            \tag{5}
\]
Indeed expansion and interchange give (2). This makes collisions between different descriptions of a sum essential.

### Theorem 2. Tight intervals, binary steps and the two curvatures

On \(I(n,d)\) with \(n=qd+1\) and steps \(1,\ldots,d\), let \(m=\mathbf1/d\) in dimension \(d\), and define \(C\) by
\[
 a^\top C a=\frac1{d^2}\sum_{i,j=1}^d(c_{i+j}-a_i-a_j)^2,\qquad
 c_s=\begin{cases}a_s&s\le d,\\
 \operatorname{mean}_{i+j=s}(a_i+a_j)&s>d .
 \end{cases}                                                        \tag{6}
\]
The means use ordered pairs in the step set. Then
\[
 \kappa_\infty=0,\qquad
 \boxed{\quad \kappa_N\text{ is the unique }K<0\text{ solving }
 \frac4N m^\top(C-2KI/d)^{-1}m=1\quad}                                \tag{7}
\]
for finite \(N\). The answer is independent of the cutoff at fixed \(d\). It lies between \(-2/N\) and \(-3(d+1)/((2d+1)N)\). At \(d=1\) it is \(-2/N\). Pillar 7, Theorem 4.1 gives arc LLY curvature \((d-r)/d\) at step \(r\). Its minimum equals the infinite-dimensional answer, although individual arc values need not vanish.

For the symmetric walk use (6) with steps \(\{\pm1,\ldots,\pm d\}\), modulus \(n\), \(c_0=0\), and replace \(d\) by \(2d\) in the normalization and mean vector. The least eigenvalue in (3) gives the full symmetric function. One has \(\kappa^{\rm sym}_{2d}\ge0\), and \(\kappa^{\rm sym}_\infty>0\) exactly when \(n\le4d\).

On the cyclic group of order \(2^h-1\) with steps \(\{2^i:0\le i<h\}\), \(h\ge g\), one has
\[
 \kappa_N=1/(2h)-2/N,\qquad \kappa_{\rm LLY}=1/h.                    \tag{8}
\]

**Proof.** Since \(2d<n\), (5) gives (6) by eliminating each sum above \(d\). Zero cost forces \(a_i=i a_1\) by successive additions, and these increments work. Thus \(C\) has a simple null direction not orthogonal to \(m\). The rank-one subtraction has just one negative eigenvalue by restriction to \(m^\perp\) and testing the null direction. Its equation is (7) by direct substitution of the eigenvector. The left side increases from zero to infinity. Jensen on the mean and testing the linear increments give the bounds.

For the symmetric steps, opposite pairs force oddness at zero cost. Their contribution alone to (5) is at least \((2/d)(\mathbb E a)^2\) by averaging their sums. This proves the dimension claim. The only possible null increments are again linear in the signed step. On the integer interval \([-2d,2d]\) every integer is represented by a sum, a step or zero. Two distinct integers here have the same residue for some pair exactly when \(n\le4d\). Then a linear assignment must vanish. Otherwise it works.

For the binary graph use the girth and transport calculation of [Pillar 7, Theorem 3.2](../astra_datg7_directed_ricci_curvature_and_magnitude_allq/report.md). Distinct-power sums identify their unordered pair and are outside the step set. Repetitions double cyclically into the step set. Thus the reduced form is \(h^{-2}\sum_i(a_{i+1}-2a_i)^2\), with cyclic indices. The reverse triangle inequality bounds the numerator below by \(\sum_i a_i^2\), with equality for constants. These also maximize the squared mean relative to the second moment. This gives (8) and equality on the right of (3). \(\square\)

### Corollary 2.1. Neither positivity test implies the other

First take \(h=2q+1\) and adjoin step 5 to the binary set, with uniform probabilities on the enlarged set. A return of length at most \(q\) would expand to at most \(2q<h\) powers, impossible by the binary girth result. A zero in (5) forces the increments of the powers to double around the cycle, hence to vanish. The relation \(1+4=5\) then annihilates the remaining increment. Compactness after endpoint elimination gives \(\kappa_\infty>0\). Translation gives nonnegative LLY on every arc. The set of steps and its translate by 5 are disjoint. Indeed \(5+1,5+4,5+5\) are \(6,9,10\), and the remaining sums have three bits, without wrap. Distance from zero in the dual gives LLY zero at step 5.

In the other direction replace each vertex of the binary graph by three independent vertices of colors \(0,+,-\), with complete joins on base arcs. Use \(P=P_{\rm bin}\otimes R\), where each row of \(R\) has a common fraction \(\epsilon=1/32\) of uniform mass. The remaining fraction stays at its sign from \(+\) or \(-\), and chooses a fair sign from 0. On the common fraction lift the binary coupling from Pillar 7 with matching colors. On the rest translate the base step, at cost one regardless of color. Thus LLY is at least \(\epsilon/h\) on every arc, by mixing this coupling with the holding pair.

At a color-zero root set \(a=u(Y_{\rm color})\), \(u=(0,1,-1)\). Use \(b=u(Z_{\rm color})\) on generator endpoints and double it elsewhere. The first case has probability \(1/h\). Every color row has second moment \(1-\epsilon/3\) and mean \((1-\epsilon)u\). Formula (2) gives
\[
 4\Gamma_{2,L}=(1-\epsilon/3)
       \left((1+4\epsilon)/h+8\epsilon(1-1/h)-2\right)<0.
\]
The color chain is reversible for \((\epsilon/3,(1-\epsilon/3)/2,(1-\epsilon/3)/2)\), so even normal walks exhibit this separation.

### Corollary 2.2. Drift can help or hurt the minimum curvature

There are full-support walks at every cutoff with \(\kappa_\infty=0\) and \(\kappa_\infty^{\rm sym}\le-1/8\). Conversely the memory walks in (32) for \(r\ge2\) have \(\kappa_\infty=-1<\kappa_\infty^{\rm sym}\).

**Proof.** Use a directed clock of length \(q+3\). Three successive layers have states
\[
 Z=\{+,-\},\quad Y=\{+, -, *\},\quad X=\{+, -, 0, *\}.
\]
All other layers are singletons. Enter \(Z\) with fair sign. From \(Z\) keep that sign or erase it to \(*\) with equal probabilities. From a sign at \(Y\) go to the same sign, to 0, or to \(*\) with probabilities \(1/4,1/4,1/2\), respectively. From the star at \(Y\) go to the star at \(X\). Exit \(X\) to the next singleton. Every transition advances the clock. The walk is strong and the stationary law is uniform on phases with conditional laws given by the stated propagation.

At any root the first and second layers of its outward walk are disjoint. With \(a,b\) as in (2), elimination gives minimum residual \(4\mathbb E\operatorname{Var}(a\mid Z_2)\), where \(Z_2\) is the second endpoint. Every second transition is either independent of its input or contains a fixed output law with probability at least \(1/2\). In the latter case reveal the independent coin selecting that common part. Conditioning also on the coin can only reduce the average conditional variance, and the common part retains the full variance. Thus the residual is at least \(2\operatorname{Var}a\). Constant first increments attain zero curvature.

At \(0\in X\) now use the symmetric walk. Assign \(+1,-1\) at the signs of \(Y\), \(+2,-2\) at the signs of \(Z,X\), and zero elsewhere. The first jump goes to the next singleton with probability \(1/2\), and backwards to fair signs with the remaining probability. Thus \(\operatorname{Var}a=\mathbb E a^2=1/2\). From a sign of \(Y\) its backward step identifies the original sign at \(Z\) surely. The path going back then forward contributes \(4(1/4)(3/4)=3/4\) to the residual. Going forward then back samples the conditional \(X\) law, whose total sign mass is \(1/8\), contributing \(4(1/4)(1/8)=1/8\). The two other paths cost zero. Formula (2) gives \(4\Gamma_{2,S}=-1/8\) and \(4\Gamma_S=1\).

For the converse, on every finite symmetric support obtained by additive reversibilization, the residual in (2) includes \(4\sum_y p_y P^{\rm sym}_{yx}a_y^2\) from immediate returns, where \(p_y=P^{\rm sym}_{xy}\). This exceeds zero uniformly on the normalized sphere \(\mathbb E a^2=1\). Hence \(\kappa_\infty^{\rm sym}>-1\). Apply (32). \(\square\)

## 3. Heat bounds with and without collisions

### Theorem 3. Sharp returns, a curvature ceiling and the first collision

Put \(p_k(t)=e^{-t}t^k/k!\). At every vertex
\[
 h_t(x,x)=e^{-t}+\sum_{k\ge g}p_k(t)P^k_{xx},\qquad
 e^{-t}<h_t(x,x)\le\sum_{j\ge0}p_{jg}(t)\quad(0<t\le g+1).           \tag{9}
\]
The lower infimum is approached by long cycles. Equality on the right at one such time is equivalent to a deterministic first return time \(g\) at \(x\). Equality for the trace after multiplication by \(n\) characterizes the directed \(g\)-cycle. For every \(\lambda_0>0\), writing \(z=(1+\lambda_0)^{-1}\),
\[
 z<[(\lambda_0 I-L)^{-1}]_{xx}\le z/(1-z^g)                           \tag{10}
\]
with the same rigidity. For every \(t\ge0\) the sharp universal diagonal supremum is also given by the following converging finite optimizations. For \(J\ge g\) maximize
\[
 p_0(t)+\sum_{k=g}^J p_k(t)\,[s^k]\frac{F(s)}{1-F(s)},\qquad
 F(s)=\sum_{\ell=g}^J a_\ell s^\ell,\quad a_\ell\ge0,\quad\sum a_\ell\le1. \tag{11}
\]
The maximum underestimates the supremum by at most \(\sum_{k>J}p_k(t)\).

If \(K=\kappa_\infty>0\), put \(r=\lceil g/2\rceil,\ b=(1-1/g)/2\), and \(p=\Pr\{\operatorname{Pois}(t)\ge r\}\). For every \(t>0\)
\[
 2\big(\arcsin\sqrt b-\arcsin\sqrt p\big)_+
       \le\sqrt{2/K}\,\arcsin(e^{-Kt}).                              \tag{12}
\]
In particular \(K=O(\log g/g)\) uniformly in order, degrees and transition probabilities. Formula (8) gives the lower benchmark \(1/(2g)\) for the universal supremum.

In contrast, with the probability normalization of \(L^2\),
\[
 \begin{split}
 \|H_t\|_{2\to\infty}^2&=\max_x\sum_y h_t(x,y)^2/\pi_y,\\
 e^{2t}\sum_y h_t(x,y)^2/\pi_y
     &=1/\pi_x+t^2\sum_yP_{xy}^2/\pi_y+O(t^3).                       \tag{13}
 \end{split}
\]
On the same \(n=2q+1\) vertices the cycle and \(I(n,2)\) have quadratic coefficients \(n\) and \(n/2\). Their diagonal heat coefficients agree through degree \(q\).

**Proof.** In the embedded chain the \(j\)-th return time is at least \(jg\). Average the sum of Poisson masses at successive visits. The masses decrease from index \(g\) on when \(t\le g+1\). Even if the first two eligible masses tie, a delayed first return strictly loses at the second return. Subsequent inter-return times have the same law by the Markov property. This proves (9), including rigidity. If every vertex returns surely at step \(g\), \(P^g=I\). Each row of \(P\) mixes rows of \(P^{g-1}\) to a point mass. Invertibility forces a single choice per row. Irreducibility and girth give the cycle. Geometrically decreasing weights prove (10). The Poisson and geometric tails on longer cycles tend to zero.

First-return convolution gives (11) by retaining only lengths at most \(J\). Every admissible list is realized to that order by directed cycles sharing just their root, with first-edge probabilities \(a_\ell\) and leftover probability on length \(J+1\). Omit zero branches. This graph is strong and all its cycles have length at least \(g\). This proves both sides of the approximation claim.

For (12), differentiating \(H_s\Gamma_L(H_{t-s}f)\) gives \(2H_s\Gamma_{2,L}(H_{t-s}f)\). Integration of (1) gives a lower bound \(e^{2Ks}\Gamma_L(H_tf)\) for the former expression. Now differentiate \(H_s[(H_{t-s}f)^2]\) and integrate to get
\[
 H_tf^2-(H_tf)^2\ge (e^{2Kt}-1)\Gamma_L(H_tf)/K.
\]
For an indicator and \(u(t)=H_tf(x)\) use \((LH_tf)^2\le2\Gamma_L(H_tf)\). Thus
\[
 \left|\frac{d}{dt}2\arcsin\sqrt{u(t)}\right|
       \le\sqrt{2K/(e^{2Kt}-1)}.
\]
A stationary path of \(g\) vertices has no repetition, so \(\max_x\pi_x\le1/g\), as in Pillar 7. Of two distinct vertices at least one directed distance is at least \(r\). Averaging two independent stationary vertices therefore gives a root \(x\) with \(\pi\{y:d(x,y)\ge r\}\ge b\). For the indicator of that set \(u(t)\le p\). Integrate from \(t\) to infinity by the substitution \(e^{-Ks}\). This proves (12). At \(t=r/8\), Markov's inequality gives \(p\le1/8\) and \(b\ge1/3\). Using \(\arcsin z\le\pi z/2\) gives \(K e^{Kr/4}\le C\) for an absolute constant, as required. The same ceiling applies to positive finite-dimensional curvature by monotonicity.

Finally evaluation of a row on a unit vector has norm as in (13), by Cauchy–Schwarz with equality. Expand the Poisson series. The two pure second-order return terms vanish and the mixed term survives. More generally
\[
 [t^k]h_t(x,y)=\frac1{k!}\sum_{j=0}^k(-1)^{k-j}\binom kj P^j_{xy}.
\]
The trace is \(ne^{-t}+O(t^g)\). The entropy slope also distinguishes the same two graphs. Take \(f=1+\mathbf1_{\{0,1\}}\) on each. Then \(D(f)\) from §6 is \((\log 2)/n\) on the cycle and \(3(\log 2)/(2n)\) on the interval. Indeed the sum of transition probabilities inside the two-point set is 1 and \(1/2\), respectively. Normalizing \(f\) scales both by the same factor. \(\square\)

## 4. Lexicographic substitution

Replace base vertex \(i\) by a nonempty fiber \(V_i\), joining it completely to \(V_j\) for each base arc. Internal arcs are prescribed by \(H_i\). Erasing internal steps from a mixed return proves preservation of the girth condition, as in Pillar 7. Assume a strong nontrivial base. We first give the structural formulas, then the general irregular prescription.

### Theorem 4. Curvature and heat under stationary resampling

Fix a base transition \(B\) positive on its arcs, internal kernels \(R_i\) with stationary probabilities \(\nu_i>0\), and exit rates \(0<\beta_i\le1\). Put \(\alpha_i=1-\beta_i\). A step stays internal with probability \(\alpha_i\), otherwise choosing \(j\) by \(B_i\) and drawing a fresh \(\nu_j\) point. Unused internal kernels may be identities. Set
\[
 Q_{ij}=\alpha_i[i=j]+\beta_i B_{ij},\quad \mu Q=\mu,\quad
 \pi_{iu}=\mu_i\nu_i(u).
\]
This includes the ordinary walk for Eulerian regular fibers of unequal orders and degrees, with \(B_{ij}\) proportional to \(|V_j|\) on successors and \(\beta_i\) the external fraction of the degree.

At \(x\in V_i\) pin \(f_i(x)=0\). Write \(f_j=m_j+h_j\) with \(\nu_j h_j=0\) for \(j\ne i\), and set \(m_i=0,\ u=R_i f_i(x),\ v=Qm(i)\). The pinning convention applies only to the root fiber. Write \(\Gamma_i,\Gamma_{2,i}\) for the internal forms on \(f_i\), and \(\Gamma_Q,\Gamma_{2,Q}\) for those of \(Q-I\) on \(m\), all at the indicated roots. Put \(\mathcal E_j(h)=\langle h,(I-R_j)h\rangle_{\nu_j}\). Then
\[
 \begin{split}
 Lf&=\alpha_i u+v,\\
 \Gamma_L&=\alpha_i\Gamma_i+\Gamma_Q+
          \tfrac12\sum_{j\ne i}\beta_i B_{ij}\|h_j\|^2,\\
 4\Gamma_{2,L}&=4\alpha_i^2\Gamma_{2,i}+4\alpha_i\beta_i\Gamma_i+
   4\Gamma_{2,Q}\\
 &\quad+\sum_{j\ne i}\beta_iB_{ij}
    \big((2+\alpha_i-3\alpha_j)\|h_j\|^2+4\alpha_j\mathcal E_j(h_j)\big)\\
 &\quad+\sum_{j\ne i}\sum_k\beta_i B_{ik}\beta_k B_{kj}\|h_j\|^2 .        \tag{14}
 \end{split}
\]
All fiber norms in (14) use \(\nu_j\). Compute one joint minimum on the internal and base blocks by subtracting \((\alpha_i u+v)^2/N\) from their combined \(\Gamma_2\) and dividing by their combined \(\Gamma\). The exact local curvature is the smallest of this minimum and the individual numbers below, taken over \(B_{ij}>0,\ |V_j|>1\).
\[
 \frac{2+\alpha_i-3\alpha_j}{2}+2\alpha_j\lambda_j+
 \frac{\sum_k B_{ik}\beta_k B_{kj}}{2 B_{ij}},\qquad
 \lambda_j=\min_{h\perp1,\ h\ne0}\mathcal E_j(h)/\|h\|^2 .             \tag{15}
\]
The joint block uses just the two eliminated matrices of (3) and one rank-one subtraction. In using (3) on the lazy base, keep the root value zero and omit it from the variable list. Omit empty blocks in minima.

For common \(\beta\), \(\alpha=1-\beta\), (15) is at least \(\beta\) and the base-only test is at most \(\beta/2\). Consequently
\[
 \kappa_\infty(x)=\min\{\alpha\kappa_{\infty,i}(x)+\beta,\
                                      \beta\kappa_{\infty,B}(i)\}.    \tag{16}
\]
The internal term is omitted when \(\alpha=0\). Independent resampling blow-ups preserve \(\kappa_N\) at **every** dimension. In particular a tight interval base with nonnegatively curved fibers has \(\kappa_\infty=0\) at common exit rate.

For heat and spectrum use the actual means in every fiber. With \(H_t^Q=e^{t(Q-I)}\) and \(H_s^i=e^{s(R_i-I)}\),
\[
 \begin{split}
 h_t(iu,jv)&=(H_t^Q)_{ij}\nu_j(v)
       +[i=j]e^{-\beta_i t}\big((H_{\alpha_i t}^i)_{uv}-\nu_i(v)\big),\\
 \lambda&=\min\{\lambda_Q,\ \min_{i:|V_i|>1}(\beta_i+\alpha_i\lambda_i)\},\\
 \|H_t\|_0&=\max\{\|H_t^Q\|_0,\ \max_{i:|V_i|>1} e^{-\beta_i t}\|H_{\alpha_i t}^i\|_0\}.
                                                                         \tag{17}
 \end{split}
\]
Here \(\lambda_Q\) uses the additive symmetrization in measure \(\mu\).

**Proof.** Stationarity follows by summing incoming masses. For (14), in \(P^2f^2\) the two internal steps contribute \(\alpha_i^2 R_i^2 f_i^2\). One external step to \(j\) has coefficient \(\beta_i B_{ij}(\alpha_i+\alpha_j)\) on \(m_j^2+\|h_j\|^2\). Two external steps give the last sum with the same second moments, with no return to \(i\). In \(-4P(fPf)\) the internal mixed term is \(-4\alpha_i u v\), canceled by \(2(Pf)^2\). On reception the centered term is \(-4\beta_iB_{ij}\alpha_j\langle h_j,R_jh_j\rangle\). Collect the two remaining terms from (2). All scalar means give precisely the pinned base expression, proving (14). The quotient of independent quadratic blocks is minimized on a single block, proving (15). Common-rate base forms scale by \(\beta,\beta^2\), so (3) gives the comparison and (16).

The space of fiber constants and the individual mean-zero fiber spaces reduce both \(P\) and its adjoint. On them \(P\) acts as \(Q\) and \(\alpha_i R_i\), respectively. Exponentiation, symmetrization and orthogonality give (17). \(\square\)

**Arbitrary uniform substitutions.** Put \(A_i=A(H_i)\), \(b_{ij}=A(B)_{ij}\), \(n_i=|V_i|\), \(e_i=\sum_j b_{ij}n_j\) and \(D_i=\operatorname{diag}(A_i\mathbf1+e_i\mathbf1)\). Write
\[
 R=\bigoplus_i D_i^{-1}A_i,\quad U_{iu,j}=[i=j]/D_i(u,u),
 \quad V_{iu,j}=[i=j],\quad P=R+UbV^\top .
\]
Here \(b=(b_{ij})\) denotes the base adjacency, independently of the preceding stochastic notation. For \(G_z=(I-zR)^{-1}\), one has
\[
 (I-zP)^{-1}=G_z+zG_zU(I-zbV^\top G_zU)^{-1}bV^\top G_z .             \tag{18}
\]
Multiplication proves (18) as a formal identity. Thus just the internal inverses and a base inverse give every \(P^k\), and hence the heat kernel by exponential generating series. Stationarity can be obtained by solving \(\pi P=\pi,\ \pi\mathbf1=1\). For curvature in (3) the first layer is the internal row union the successor fibers, with common mass \(1/D_i(u,u)\) per vertex. For the two-step weights use
\(R^2+RUbV^\top+UbV^\top R+Ub(V^\top U)bV^\top\).
This gives exact matrices even with varying internal outdegrees, including edgeless and non-strong fibers. For the symmetric calculation replace each row by half its sum with the reversed row before forming the square. Use (19), (21), (23) and (26) below with these blocks. Equations (24)–(25) require the additional resampling hypotheses. Arbitrary arc probabilities also admit (3) and the full-matrix prescriptions. They need not have the rank structure in (18).

## 5. Sharp quadratic inequalities

### Theorem 5. Gap, interval heat and the Nash profile

The optimal coefficient in \(\lambda\operatorname{Var}_\pi f\le\pi\Gamma_L(f)\) is the smallest positive generalized eigenvalue of
\[
 D_\pi-\tfrac12(D_\pi P+P^\top D_\pi),\quad D_\pi.                     \tag{19}
\]
It gives the best exponential bound with unit prefactor \(\|H_t\|_0\le e^{-\lambda t}\). Universally \(\lambda\le n/(n-1)\) with equality precisely when \(S=-n(I-\Pi)/(n-1)\). A missing undirected pair improves the ceiling to 1. The latter supremum is sharp at each cutoff, and the infimum is zero.

For \(I(n,d)\) let \(\zeta=e^{2\pi i/n}\), \(z_k=d^{-1}\sum_{j=1}^d\zeta^{kj}\). Then
\[
 h_t(x,y)=n^{-1}\sum_{k=0}^{n-1}\zeta^{k(x-y)}e^{t(z_k-1)},\qquad
 \lambda=1-\max_{1\le k<n}\Re z_k,\qquad
 \|H_t\|_{2\to\infty}^2=\sum_{k=0}^{n-1}e^{-2t(1-\Re z_k)}.            \tag{20}
\]
The centered norm is exactly \(e^{-\lambda t}\). For the reset model the row norm squared in (13) is
\[
 \sum_j (H_t^Q)_{ij}^2/\mu_j+
 \frac{e^{-2\beta_i t}}{\mu_i}\left(\sum_v(H_{\alpha_i t}^i)_{uv}^2/\nu_i(v)-1\right).
\]

Use the sharp super-Poincaré form of the Nash inequality, with \(s\ge0\),
\[
 \|f\|_2^2\le s\,\pi\Gamma_L(f)+\mathcal B(s)\|f\|_1^2 .
\]
For each nonempty support \(F\) solve
\[
 (I+sS)_{FF}u=c\mathbf1,\qquad \pi_F^\top u=1,\qquad u>0               \tag{21}
\]
where \(\pi_F\) is the unnormalized restriction. The largest feasible \(c\) is exactly \(\mathcal B(s)\). In particular it is 1 for \(s\ge1/\lambda\). On any oriented graph regular in both directions of degree \(d\), with underlying clique number \(\omega\),
\[
 \mathcal B(s)=n\max\left\{1-s,\frac{1-s}{\omega}
                    +\frac{s(\omega-1)}{2d\omega}\right\}
                 \quad(0\le s\le1).                                 \tag{22}
\]
For the interval \(\omega=n\) when the underlying graph is complete and \(\omega=d+1\) otherwise. For a substitution, \(\omega\) is the largest sum of internal clique numbers over a base clique.

**Proof.** The Dirichlet form is \(-\langle f,Sf\rangle\), giving (19). Differentiate the squared centered norm, integrate, and test at time zero on a minimizing eigenvector to see optimality. The eigenvalues of \(-S\) sum to \(n\), so equality in their average requires all nonzero ones equal. A centered vector supported on two nonadjacent vertices has Rayleigh quotient 1. The normal graphs of [Pillar 18, §2.6](../astra_datg18_directed_expanders_mixing_cutoff_allq/report.md) have degree negligible compared to order and centered singular norm tending to zero, hence \(\lambda\to1\) with missing pairs. Long cycles give the other endpoint. Fourier characters diagonalize the interval, proving (20) by inversion and Parseval. In (17) the centered remainder sums to zero in its row, giving the reset norm.

Replacing \(f\) by \(|f|\) can only decrease its energy. Normalize to \(\pi f=1\). A maximizer of \(\langle f,(I+sS)f\rangle\) on this compact simplex is stationary on its positive face, giving (21), and every solution has objective \(c\). Two solutions on the same face have equal \(c\) by pairing them and using self-adjointness. At singularity one can also move along a homogeneous direction to a smaller face at the same value. Poincaré and constant functions settle \(s\ge1/\lambda\).

For uniform \(\pi\), write \(p=f/n\). The objective divided by \(n\) is
\((1-s)\sum_i p_i^2+(s/d)\sum_{\{i,j\}\in E_{\rm und}}p_i p_j\).
Moving mass between two nonadjacent points is convex for \(s\le1\), so some maximizer is supported on a clique. On that clique only \(\sum p_i^2\) varies, with endpoints \(1/\omega,1\) on a largest clique. This proves (22). In a noncomplete interval a clique through zero takes at most one of \(-i,d+1-i\) for each \(1\le i\le d\), since both circular distances exceed \(d\). Consecutive vertices attain the bound. Projection and filling each selected cell give the substitution rule. \(\square\)

Thus even a sharp functional inequality can depend on local incidence data invisible to diagonal heat. For example the initial Nash slopes for the cycle and \(I(n,2)\) coincide on the point-mass branch, while their values at \(s=1\) from (22) differ for \(n=2q+1\).

## 6. Entropy production and exact constants

For \(f>0\) set
\[
 E(f)=\pi(f\log f)-\pi(f)\log\pi(f),\quad
 D(f)=-\langle Lf,\log f\rangle,\quad
 \rho=\inf_{E(f)>0}D(f)/E(f).
\]
Here and below logs are natural, \(0\log0=0\), and we usually normalize \(\pi f=1\). This convention evolves **functions** by \(H_t\). The density of a law moved by the forward row kernel evolves instead by \(H_t^*\). With \(\phi(a,b)=a\log(a/b)-a+b\), stationarity gives
\[
 D(f)=\sum_{xy}\pi_xP_{xy}\phi(f_y,f_x),\qquad
 \frac{d}{dt}E(H_tf)=-D(H_tf),\qquad
 \frac{\lambda}{2+\log M_0}\le\rho\le 2\lambda,\quad M_0=1/\min\pi_x . \tag{23}
\]
In particular \(E(H_tf)\le e^{-\rho t}E(f)\) with optimal unit-prefactor exponent, by integration and differentiation at zero. For the upper bound expand at \(1+\epsilon h\) with \(h\) centered. The leading terms are \(\epsilon^2\pi\Gamma_L(h)\) and \(\epsilon^2\pi h^2/2\). For the lower bound \(\phi(a,b)\ge(\sqrt a-\sqrt b)^2\) follows from \(z\log z-z+1\ge0\) at \(z=\sqrt{a/b}\). Hence \(D\ge 2\lambda\operatorname{Var}\sqrt f\). The function \(t^2\log t^2-t^2+1\) vanishes to second order at 1 and has second derivative at most \(4+2\log M_0\) on \((0,\sqrt{M_0}]\). Finally \(\pi(\sqrt f-1)^2\le2\operatorname{Var}\sqrt f\). This proves (23). In particular there is no positive \(q\)-only floor.

### Theorem 6. Entropy profiles and a rational formula for the sharp MLSI constant

For the resampling walk of Theorem 4 write \(f_i=m_i g_i\), with \(\nu_i g_i=1,\ \mu m=1\). Write \(E_i,D_i\) for the internal functionals and \(J_i(g)=-\nu_i\log g\). Then
\[
 \begin{split}
 E(f)&=E_Q(m)+\sum_i\mu_i m_i E_i(g_i),\\
 D(f)&=D_Q(m)+\sum_i\mu_i\big[
 \alpha_i m_iD_i(g_i)+\beta_i m_i E_i(g_i)+\beta_i(Bm)_iJ_i(g_i)\big].
                                                                         \tag{24}
 \end{split}
\]
In particular
\[
 \min\{\rho_Q,\min_{|V_i|>1}(\beta_i+\alpha_i\rho_i)\}\le\rho\le\rho_Q,
\]
taking \(\alpha_i\rho_i=0\) for unused kernels. When the base wins this is an equality. More generally for any chain define
\(\Phi(a,u,v)=\inf_{\pi f=1,\ f>0}(aD(f)+uE(f)+vJ(f))\), \(a,v\ge0,\ u\in\mathbb R\).
The exact recursion is
\[
 \Phi(a,u,v)=\inf_{\mu m=1,\ m>0}\left[
 aD_Q(m)+u E_Q(m)+vJ_Q(m)+
 \sum_i\mu_i m_i\Phi_i\left(a\alpha_i,a\beta_i+u,
                    \frac{a\beta_i(Bm)_i+v}{m_i}\right)\right].        \tag{25}
\]
The sharp constant is \(\sup\{r:\Phi(1,-r,0)=0\}\). For independent fibers the nontrivial internal minimizations in this last test reduce to one real variable and a choice of one atom. When all independent uniform fibers grow to infinity at fixed base and \(\beta_i=1\), the limit is \(\min(\rho_Q,1)\).

**Proof.** Split \(\log f_i=\log m_i+\log g_i\) in the two definitions. The internal centered difference integrates to zero. The incoming mean in \(Pf\) is \(\beta_i(Bm)_i\), so the negative log-mean term has precisely that coefficient. This gives (24). Conditional expectations give \(J(f)=J_Q(m)+\sum_i\mu_i J_i(g_i)\), proving (25) by independent minimization. Drop the nonnegative \(J_i\) for the bound, and use functions constant in fibers for its upper side.

For \(\Phi_i(0,u,v)\) with \(v>0\), constants work if \(u\ge0\). Otherwise the objective diverges at the boundary and the interior equation is \(u(\log z+1)-v/z=\mathrm{constant}\). Its derivative \((uz+v)/z^2\) changes sign once. If two values occur, the larger has negative second derivative of the objective integrand, so it cannot occur at two coordinates by a mean-preserving two-coordinate variation. Try one atom of mass \(p\) at height \(1\le z<1/p\), the rest at \((1-pz)/(1-p)\). Singletons cost zero. For the limit take \(m=1\), change one growing cell of size \(l\) to \(g=(1+l\mathbf1_{\{x\}})/2\). Then \(E_i\to\infty,\ J_i\le\log2\), giving the matching upper bound by (24). \(\square\)

### A two-sided formula for intervals and general rational substitutions

The following specifies \(\rho\) by **finite rational numbers at each stage**. It also handles arbitrary irregular fibers in (18). For intervals set \(\pi_i=1/n,\ M_0=n\), and replace every edge average below by \((nd)^{-1}\sum_{i=0}^{n-1}\sum_{j=1}^d\) on \((i,i+j\bmod n)\). There is no assumption about an optimizer having only two levels on the interval.

Use the compact set
\[
 0\le\theta\le1,\quad h\ge0,\quad\pi h=1,\quad\min h=0,\qquad f=1+\theta(h-1).
\]
For \(k\ge1\) define
\[
 B_k(a,b)=\frac1{M_0}\sum_{\ell=0}^{k-1}\int_0^1(1-s)
       \left(1-\frac{(1-s)b+sa}{M_0}\right)^\ell ds .
\]
These are rational polynomials. Put \(V=\pi(h-1)^2,\ W=\sum\pi_xP_{xy}(h_y-h_x)^2\) and
\[
 N_k=\sum\pi_xP_{xy}(h_y-h_x)^2B_k(f_y,f_x),\quad
 E_k=\sum\pi_x(h_x-1)^2B_k(f_x,1),\quad E_k^+=E_k+M_0V/(k+1).
\]
Grid \(\theta\) and the simplex coordinates \(\pi_i h_i\) in multiples of \(k^{-4}\), retaining a zero coordinate. Write \(r_k\) for the grid minimum of \(N_k/E_k^+\), and \(u_k\) for the grid minimum, over \(\theta<1\), of
\[
 \frac{N_k+W(1-(1-\theta)/M_0)^k/(2(1-\theta))}{E_k}.
\]
With \(L_k=4k+k^2+4M_0^2,\ \delta_k=(n+1)M_0/k^4\),
\[
 \boxed{\quad r_k-10M_0^2 L_k\delta_k\ \le\ \rho\ \le\ u_k,\qquad
          \rho=\lim r_k=\lim u_k .\quad}                              \tag{26}
\]

**Proof.** Every positive nonconstant normalized \(f\) occurs with \(0<\theta<1\), by taking \(\theta=1-\min f\). Taylor's integral remainder gives \(\phi(a,b)=(a-b)^2 B_\infty(a,b)\) at positive arguments. Thus after cancellation of \(\theta^2\) the numerator and denominator are \(N_\infty,E_\infty\). At \(\theta=0\) their ratio extends to twice the Rayleigh quotient. At \(\theta=1\) a directed edge goes from a zero to a positive value by irreducibility. Its numerator tends to infinity. The entropy denominator extends continuously since \(B_\infty(a,1)\) does even at \(a=0\). The tail in that kernel is bounded by
\(\int_0^1(1-(1-s)/M_0)^k ds\le M_0/(k+1)\).
For \(\theta<1\) use \(f\ge1-\theta\) in the geometric remainder to get the upper numerator displayed above. Thus the pointwise brackets are valid, including at the tangent limit.

Here are details controlling minimization. Both denominators are at least \(V/(2M_0)\ge1/(2M_0^2)\) since \(h\) vanishes somewhere. Write \(\delta=\|h-h'\|_\infty+M_0|\theta-\theta'|\). The kernel is bounded by \(k/(2M_0)\) and has Lipschitz constant at most \(k^2/(4M_0^2)\) in maximum norm, by differentiation. The squared differences change by at most \(4M_0\delta\) and are bounded by \(M_0^2\). Thus \(N_k,E_k^+\) each change by at most \(L_k\delta\). Rounding simplex masses on the same face and distributing the remainder gives grid distance at most \(\delta_k\). At \(\theta=0\) the truncated ratio is at most 4 by contraction, hence \(r_k\le4\). Extend \(N_k-r_k E_k^+\ge0\) from the grid with error at most \(5L_k\delta_k\) and divide by the denominator. This proves the left inequality.

For convergence take a subsequence of grid minimizers approaching a limit point. The denominators converge uniformly to \(E_\infty\). Bound the numerator below by any fixed \(N_l\) for \(k\ge l\), then let \(l\to\infty\). This excludes \(\theta=1\) and gives \(\liminf r_k\ge\rho\). For \(u_k\), approximate any fixed interior test by grid points. Its tail bound tends to zero. Taking the infimum proves convergence of both brackets. \(\square\)

The grid is an exact limit formula of high computational cost. The verifier tests small grids, rational remainders and log identities. It does not claim to have optimized a large interval numerically.

## 7. Weighted CH from entropy loss

Here \(R\) is an auxiliary stationary arc walk with positive stationary law \(\pi\). It may ignore arcs of \(D\). All predecessor sets in the hypotheses refer to the whole graph. A partition \(\mathcal C\) of the vertices defines the conditional entropy
\[
 E_{\mathcal C}(f)=E(f)-E(\mathbb E_\pi[f\mid\mathcal C]),\qquad
 B_{\mathcal C}=\sum_x\pi_x\log\frac1{\max_{j\in O(x)}
                  \pi(I(j)\mid\mathcal C(x))}.
\]
Use \(B_0\) for the one-cell partition. We write \(\mathcal C(x)\) for the cell containing \(x\).

### Theorem 7. Full heat, truncated heat and conditional dissipation

Each of the following tests implies \(v_q(D)\le1\).

1. Let \(a=\Pr\{\operatorname{Pois}(t)<q\},\ t>0\), and let \(h_2\) be binary entropy. It suffices that
\[
           (a-e^{-\rho(R)t}) B_0\ \ge\ a\log q+h_2(a).               \tag{27}
\]
2. Let \(K=\sum_{k=0}^{q-1}b_kR^k\) with \(b\) a probability vector, for example \(b_k\propto t^k/k!\). Suppose on all densities
\[
 E(Kf)\le E(f)-c_K E_{\mathcal C}(f),\qquad c_K B_{\mathcal C}\ge\log q. \tag{28}
\]
   In particular take a product law and \(R=V\otimes U^{\otimes r}\) with stationary factors, conditioning on the \(V\) coordinate. If \(E(Uf)\le(1-c)E(f)\) on the single factor, one can take
\[
                       c_K=1-\sum_{k<q} b_k(1-c)^k.                 \tag{29}
\]

**Proof.** Take any fresh final channel \(F\prec A\), and a prefix \(K\) as above. Write \(X\sim\pi,\ Z\mid X\sim K_X,\ Y\mid Z\sim F_Z\). Then \(Z\sim\pi\), \(\nu=\pi F=\pi KF\), and \(KF\) has zero diagonal by the cutoff. If \(f_j(z)=F_{zj}/\nu_j\) on active columns, then \(f_j\) and \(Kf_j\) are the posterior densities of \(Z\) and \(X\) given \(Y=j\). Consequently the gain in conditional Shannon entropy is
\[
 h_\pi(KF)-h_\pi(F)=I(Z;Y)-I(X;Y)
       =\sum_j\nu_j\big(E(f_j)-E(Kf_j)\big),                          \tag{30}
\]
where \(h_\pi(F)=\sum_z\pi_z H(F_z)\). A gain of at least \(\log q\) for every \(F\) gives the weighted claim by Pillar 21, §1. Explicitly, its equation (3) applied to \(F_{zj}=A_{zj}w_j/w(O(z))\) for \(w>0\) bounds the gain by
\(\sum_z\pi_z\log((\sum w-w_z)/w(O(z)))\). A strict violation makes every term less than \(\log q\). Positive weights suffice by continuity.

Within any cell the posterior lives on \(I(j)\). Its divergence from the conditional reference law is at least the negative log of the conditional mass of this set, by conditioning the reference law there. Average over \((Z,Y)\) to obtain \(\sum_j\nu_j E_{\mathcal C}(f_j)\ge B_{\mathcal C}\). This proves (28).

For (27) first use the full heat prefix. By (23), \(I_{\rm full}(X;Y)\le e^{-\rho(R)t}I(Z;Y)\). Reveal the bit saying whether the jump count is below \(q\). It is independent of \(X\), and revealing it increases information by at most \(h_2(a)\). The early conditional prefix is the truncated Poisson mixture, so \(a I_{\rm early}(X;Y)\le I_{\rm full}(X;Y)+h_2(a)\). The marginal of \(Z\) in each regime is \(\pi\). Use \(I(Z;Y)\ge B_0\) and the positive coefficient in (27) to get the required early gain. This step accounts for the information lost by hiding the truncation event.

For (29) the one-coordinate contraction on densities is contraction on laws by the reversed channel. It tensorizes against a product reference. Indeed, expand output KL by the chain rule in coordinate order. Given the past outputs, the next input law passes through a fresh reversed channel, costing at most \(1-c\) times its input divergence. That input law is a mixture of the laws given past inputs, since past outputs depend only on past inputs. Convexity and a second use of the chain rule prove the product bound, including correlated inputs. For each fixed value of the first coordinate apply the product bound to the fiber after dividing by its mean. This preserves the entropy of the means and contracts the conditional part. Applying \(V\) afterwards cannot increase total entropy by Jensen. Apply this argument to \(V^k\) and \(U^k\), then average by convexity. This proves (29). \(\square\)

**Sharp gain and score rigidity.** On \(I(qd+1,d)\) let \(R\) be deterministic translation by \(d\) and \(b_k=1/q\). For each head \(j\), the \(q\) translates \(I(j)-kd\), \(0\le k<q\), partition the complement of \(j\). Thus every posterior mixture in (30) consists of \(q\) disjoint translates with equal masses. Its loss is exactly \(\log q\) for every channel, including deterministic ones. This is the sharp disjoint-support case of Pillar 21's posterior principle. It calibrates (30), without asserting equality in the sufficient estimates (27) or (28). Uniform weights attain \(v_q=1\). Any optimal normalized weights have all scores one by uniform averaging, and \(M\) is invertible since \(\det M\equiv1\bmod q\). Hence the uniform equalizer is unique, also for the dual by transposition. This includes \(C_g\).

### 7.1. A curvature and a commutator criterion

For a stationary kernel \(U\) let \(\eta=\min_i\pi^U_i\), \(W=(I+U)/2\), and \(C=UU^*-U^*U\). Use \(W\) as the single factor in (29). The first rate below applies when \(K_0=\kappa_\infty(U)>0\), and the second applies generally.
\[
 c=\eta K_0/4,\qquad
 c=\frac{\eta}{32}(1-\sqrt{1-\gamma})^2,\qquad
 \gamma=\lambda_{\min,0}\big(I-(U^*U)^2+U^*CU\big)
       =1-\|U^2\|_0^2.                                                \tag{31}
\]
Here \(U\) is an auxiliary coordinate kernel. The graph walk is the product, so the holding in \(W\) need not create graph loops.

**Proof.** For any stationary \(W\) and density \(f\), the lower bound \((z\log z)''\ge\eta\) on its range gives
\[
 E(f)-E(Wf)\ge\tfrac{\eta}{2}(\|f\|^2-\|Wf\|^2)
      \ge\tfrac{\eta}{2}(1-\|W\|_0^2)E(f).
\]
Here \(E(f)\le\operatorname{Var}f\) by \(\log z\le z-1\). Now
\[
 I-W^*W=\tfrac12(I-U^*U)+\tfrac14(I-U)^*(I-U)
       \succeq\tfrac12(I-(U+U^*)/2).
\]
The last inequality follows by subtracting the right side, leaving \((I-U^*U)/4\). Use (4) for the first rate. Expansion of the commutator gives \(I-(U^2)^*U^2\) in (31). On centered vectors,
\(2\|(I-U)f\|\ge\|(I-U^2)f\|\ge(1-\sqrt{1-\gamma})\|f\|\).
Use just the squared-difference term to obtain the second rate. \(\square\)

### 7.2. Families with a large incoming column

We exhibit strong graphs certified by these inequalities. Put \(m=4q+1,\ l=2q-1\). A control coordinate \(z\in\mathbb Z/m\) adds 1 or 2 with equal probability. Add to the ordinary product graph all arcs from \(z\ge l\) to the single all-zero vertex, ignoring duplicate arcs. One can in fact take **any subset** of these additional arcs. The prefix \(R\) always uses the original product.

An ordinary short return is impossible since the sum of the control increments is between 1 and \(2q<m\). For a short return using an added arc, start just after such an arc. The first subsequent use would have to leave a point reachable from zero in at most \(q-1\) ordinary steps, with control coordinate at most \(2q-2\). This is impossible. Strength follows in the products below since all control residues are accessible at every sufficiently large length and the other non-clock factors have the same property. A deterministic clock only prescribes a congruence on that length.

**Full heat.** First use \(r\) independent copies of the control walk, the first controlling the extra arcs. Under the uniform law, ordinary heads have predecessor fraction \((2/m)^r\), and rows with \(z<l\) cannot see the exceptional head. Thus \(B_0\ge (l/m)r\log(m/2)\). The single-coordinate entropy contraction rate is at least \(c=1/(4m^3)\). Indeed the Jensen deficit is at least \(\mathbb E_i(f_{i+1}-f_{i+2})^2/(8m)\). Telescoping along the circle and Cauchy–Schwarz bound \(\operatorname{Var} f=\frac12\mathbb E_{ij}(f_i-f_j)^2\) by \(m^2/2\) times the same mean squared increment. Tensorization and the tangent inequality \(D(f)\ge E(f)-E(Rf)\) give \(\rho(R)\ge c\). At \(t=c/2\), \(1-a\le t^2/2\) by the second factorial moment, and \(1-e^{-ct}\ge ct/2\). So \(a-e^{-\rho t}\ge c^2/8\). Since \(\log(m/2)\ge1\), (27) holds for
\[
                       r\ge 8m(q+1)/(l c^2).
\]

**Conditional heat.** Use the control coordinate, an arbitrary clock advancing by one modulo \(L_0\ge g\), and \(r\) copies of \(W\) from (31). Condition on control and clock. If every column of \(W\) has predecessor fraction at most \(p\) under its stationary law, then \(B_{\mathcal C}\ge(l/m)r\log(1/p)\). For the Poisson prefix at \(t=1\) its positive-jump mass is at least \(1/2\), so (29) gives \(c_K\ge c/2\).

* Take \(U\) to shift a fair bit pair \((a,b)\mapsto(b,\xi)\), with \(\xi\) fresh and fair. Then \(U^2=\Pi\) while \(U^*U\) projects onto first-bit functions. Omitting the commutator from the matrix in (31) would give centered minimum zero. With it \(\gamma=1,\ c=1/128\). Each column of \(W\) has at most three predecessors out of four, so \(\log(1/p)\ge1/4\). The choice \(r\ge1024mq/l\) suffices.
* Take the binary \(U\) of (8) with \(h=g,\ N_0=2^h-1\). Then \(c=1/(8hN_0)\) by curvature and \(p=(h+1)/N_0\le2/3\). Thus \(\log(1/p)\ge1/3\) and \(r\ge6mq/(lc)\) suffices.

Both examples give weighted CH for arbitrary nonnegative score weights. At full augmentation \(\pi(I(0))\ge(m-l)/m>1/2\). The auxiliary uniform law itself fails the dual test. Pillar 18's optimized support test at this law fails because the short forward set at zero misses all its predecessors. Pillar 21's per-column reverse-contraction test fails at this law even with complete information loss, by choosing the law conditioned on \(I(0)\) there. Its two-overlap test for \(R\) fails as \(R_x(I(0))=1\) at \(z=l\). The saturated potential \(\lfloor z/2\rfloor\) on a control step \(0\to2\) is admissible even after augmentation and has the same \(R-I\) drift at both ends. Hence the outgoing LLY floor for this kernel and ambient metric is at most zero. With the clock, \(\|R\|_0=1\) and \(\lambda_R\le1-\cos(2\pi/L_0)\) can be arbitrarily small. These comparisons keep the auxiliary law and walk fixed. They do not exclude certificates with different choices or identify \(R\) with the uniform walk of the augmented graph.

The mechanism here uses the terminal incidence sets together with dissipation on particular coordinates. A bound on global mixing alone would encounter the equivalence of Pillar 18, Theorem 7.2.

### 7.3. Full support and zero singular gap even for the ordinary walk

The auxiliary-walk qualification can be removed from the support in the conditional examples. The following version gives \(\|P\|_0=1\) for **every** full-support walk on its graph. It keeps the overloaded-column obstruction for the particular stationary law used to prove weighted CH.

Keep the control, clock and \(r\) label factors of §7.2. Include a separate pair of bits with transition \(V:(a,b)\mapsto(b,\xi)\), where the fresh bit has probability \(\theta=1-1/(2m)\) of zero. The invariant pair law is the product of two such bits. Call the original product including this factor \(R_0\). In addition to its arcs allow every control \(z\ge l\) to go to control 0, with **arbitrary clock and labels**, still respecting the bit-pair shift. Strength follows from the original product. The control proof of girth is unchanged.

For each \(u\ge l\) there is a permutation of the controls using \(u\to0\) and only ordinary steps elsewhere. For \(u=m-1\) use translation by one. Otherwise use step two at \(m-1,0,\ldots,u-1\) and step one at \(u+1,\ldots,m-2\). The images outside \(u\) are \(1,\ldots,u+1\) and \(u+2,\ldots,m-1\). At the marked row \(u\) refresh clock and labels uniformly. At other rows use the ordinary clock and label kernels. Always apply \(V\). Each such walk preserves the product law because its controls permute and every conditional transition preserves the reference product on the other coordinates. Average over \(u\) to obtain \(R_1\). Then
\[
             R'=(1-1/(2q))R_0+R_1/(2q)
\]
has full support and the same law. Condition on everything except the \(r\) label factors. In a \(k\)-jump product the all-\(R_0\) term has weight at least \(1-k/(2q)\ge1/2\) for \(k<q\). Every other word preserves the reference law and cannot increase entropy. By convexity the truncated \(t=1\) kernel for \(R'\) therefore has \(c_K\ge c/4\). Unmarked rows \(z<l\) see no control-zero heads, so \(B_{\mathcal C}\ge(l/m)r\log(1/p)\) as before. Doubling either sufficient label count in §7.2 proves weighted CH.

Every control-zero head with bit pair \((0,0)\) has predecessor mass at least \(\theta(m-l)/m>1/2\). A centered function of the first bit after a jump is exactly the same function of the second bit before it. Stationarity makes their variances equal and nonzero, proving unit centered singular norm for any full-support walk, including the uniform outgoing walk. For \(R'\), the potential \(\lfloor z/2\rfloor\) still has equal drifts on the saturated step \(0\to2\). The permutation for \(u=m-1\) uses step one at both points, and every other permutation uses step two at both since \(u\ge l>2\). For the uniform outgoing walk equality follows from the identical numbers of available label, clock and bit choices for each control step at both rows. Thus neither walk has a positive LLY floor. This is a separation from positive-floor and positive-singular-gap hypotheses on the very support being certified.

## 8. Hypocoercivity and separation

### Theorem 8. Memory, centered heat and the limits of the scalar invariants

**A. A clock with finite memory.** Use vertices in \(\mathbb Z/g\) times words of length \(r\ge1\) over \(d\ge2\) letters. Advance the clock, discard the first letter and append a fresh uniform letter. This strong, \(q\)-free, biregular graph has
\[
 \begin{split}
 v_q&=(1+qd)/(gd^r),\qquad \lambda=\min\{\lambda_g,1-\cos(\pi/(r+1))\},
 \qquad \lambda_g=1-\cos(2\pi/g),\\
 \|H_t\|_0&=\max\{e^{-\lambda_g t},\ e^{-t}\|\exp(tJ_r)\|_2\},\\
 \kappa_N&=\begin{cases}-2/N&r=1,\\-\max(1,2/N)&r\ge2,\end{cases}\\
 \min\kappa_{\rm LLY}&=-(1-1/d)(D_r-1),\qquad
                 D_r=1+g\left\lceil(r-1)/g\right\rceil .              \tag{32}
 \end{split}
\]
Here \(J_r\) is a single nilpotent shift of length \(r\) and \(\|\cdot\|_2\) its Euclidean operator norm. At fixed \(q\), for \(0<\epsilon<1\), the centered norm tends to 1 at \(t=(1-\epsilon)r\) and to zero at \(t=(1+\epsilon)r\) as \(r\to\infty\). The additive symmetrization takes order \(r^2\) to reach any fixed norm strictly between zero and one. The original MLSI constant is at most \(2\lambda\), despite this later acceleration.

**Proof.** Clock compatibility is the only restriction on a prescribed endpoint after at least \(r\) steps. This gives strength and the clock excludes short returns. Use an orthonormal letter basis beginning with the constant. On a nonconstant product basis element the shift moves each nonconstant index one position to the right, killing it if the last position was nonconstant. Phase indicators rotate. These partial permutations split into chains of lengths at most \(r\), with length \(r\) attained. Pure phase functions carry cyclic translation. The symmetric part of \(J_k\) has eigenvectors \(\sin(\pi a j/(k+1))\), \(1\le a,j\le k\), with eigenvalues \(\cos(\pi a/(k+1))\). Shorter exponentials are compressions of the longest. This proves the first two lines and the commutator is nonzero on a chain of length at least two. In particular (4) has opposite signs of the correction on opposite chain ends. The asymptotic exponential rate at fixed \(r\) is \(\min(\lambda_g,1)\), since the nilpotent exponential is polynomial.

The shift contribution is a Poisson average of translations killed at the boundary. Above the stated window its norm is bounded by \(\Pr\{\operatorname{Pois}(t)<r\}\to0\). Below the window use a normalized flat vector on the first \(\lfloor\epsilon r/2\rfloor\) sites and pair its image with its translate by \(\lfloor t\rfloor\), orienting the basis so shifts move right. With probability tending to one the Poisson shift differs from \(t\) by at most \(r^{2/3}\) by Chebyshev. The two translated intervals then remain inside and overlap in a fraction tending to one. Contraction gives the limit. The symmetrized norm is \(e^{-\lambda t}\), proving the time comparison.

For \(r\ge2\) the second endpoint remembers the first appended letter. In (2) choose \(b=2a\) with either constant or centered nonzero first values. These give both branches of the sharp lower bound. For \(r=1\) use the independent blow-up formula (16) and its finite-dimensional version in Theorem 4, or note that \(Z\) is independent of \(Y\), so the least residual square is \(4\operatorname{Var}(a)\).

On an arc \(x\to y\) normalize a saturated potential to \(f(x)=0,\ f(y)=1\). Then \(Pf(y)\le2\). Any other successor of \(x\) reaches every successor of \(y\) in \(D_r\) steps. Its value is at least \(Pf(y)-D_r\). Substitution in the LLY dual gives the lower bound in (32). Choose zero words at \(x,y\) and \(f(z)=2-d(z,O(y))\), using minimum distance to the set. This is admissible by the triangle inequality. Distances at \(x,y\) are 2 and 1 by the clock. Every alternative nonzero last letter at a successor of \(x\) persists at a position other than the last after any positive number of steps below \(r\), so reaching \(O(y)\) takes exactly \(D_r\) steps. This proves equality. \(\square\)

**B. The same graph and all centered heat norms, with different MLSI.** Put \(L_0=3g\), take the cyclic clock of length \(L_0\), and use labels in the additive group of \(s\times s\) binary matrices, \(s\ge2\). Join each phase completely to the next. Advance the phase and add an independent label with one of the following laws.
\[
 \nu_{\rm flat}=\text{uniform},\qquad
 \nu_{\rm thin}=(1-1/s)\mathcal L(UV^\top)+(1/s)\nu_{\rm flat}
\]
where \(U,V\) are independent uniform binary column vectors. Write \(b=2^{s^2}\). Both walks are normal with full support, uniform stationary distribution and
\[
 \kappa_N=-2/N,\qquad \min\kappa_{\rm LLY}=0,\qquad
 v_q=(1+qb)/(L_0 b),\qquad
 \lambda=\lambda_{L_0},\qquad \|H_t\|_0=e^{-\lambda_{L_0}t}.             \tag{33}
\]
The flat constant is exactly the MLSI constant of the phase cycle, positive independently of \(s\). The thin constant tends to zero.

**Proof.** The phase forces girth \(L_0\) and full support gives strength. Translation gives nonnegative LLY, and the forward phase distance from the source saturates with equal drifts on every arc. Formula (5), \((Lf)^2\le2\Gamma_L\) and successive phase values \(0,1,2\) prove the dimension statement. For a nonzero matrix character indexed by \(M\), the bias before uniform sprinkling is \(\mathbb E(-1)^{U^\top M V}=2^{-\operatorname{rank} M}\) by first averaging over \(U\). Thus every mode involving a nonconstant label has modulus at most \(1/2\). Pure phase modes include real part \(\cos(2\pi/L_0)>1/2\). Fourier diagonalization proves (33). The cycle has \(\rho_{\rm phase}\le2\lambda_{L_0}<1\), so (24) gives equality for the flat walk.

For a general irreducible doubly stochastic walk on \(n\) points whose reversed rows have entropy at most \(h\), use the positive density
\[
 f=\tfrac12\sum_{k\ge0}2^{-k}P^k(n\mathbf1_x).
\]
Since \(2f-Pf=n\mathbf1_x\), one has \(D(f)=\log f(x)-E(f)\). The law \(\pi f\) (coordinatewise product here) is the reverse walk stopped at an independent geometric count with mean 1 and entropy \(2\log2\). By recording that count and every jump its entropy is at most \(2\log2+h\). Thus
\[
 \rho\le\frac{2\log2+h}{\log n-2\log2-h}
       \qquad(\log n>2\log2+h),                                      \tag{34}
\]
since \(f(x)\le n\). For the thin walk the mixture bit, two length-\(s\) vectors or a uniformly drawn matrix cost at most \((1+3s)\log2\) in expectation including the bit. Meanwhile \(\log n=\log L_0+s^2\log2\). This proves the claim. \(\square\)

**C. The game can also vary with all four scalar invariants fixed.** Vary the independent uniform fiber size \(b\ge1\) over the same phase length \(L_0\). The flat proof in B keeps all \(\kappa_N\), LLY, \(\rho\), \(\lambda\) and the centered norm curve fixed, whereas \((q+1/b)/L_0\) is strictly decreasing. Conversely \(v_q=1\) is fixed on every tight interval. Give step 1 probability \(1-\epsilon\) plus its share of an \(\epsilon\)-fraction uniform walk. As \(d\to\infty,\ \epsilon\downarrow0\), the first Fourier mode shows \(\lambda\to0\), hence \(\rho\to0\). The linear two-step assignment and translation still give \(\kappa_\infty=0\) and minimum LLY zero, the latter by the radial potential at step \(d\). These are full-support walks. For the opposite gap behavior with \(v_q=1\) and the ordinary outgoing walk see the unconditional construction after [Pillar 18, Theorem 7.2](../astra_datg18_directed_expanders_mixing_cutoff_allq/report.md).

Finally (4) is an integrated comparison. Even the normal directed cycle of length \(q+3\) has both pointwise signs for \(\Gamma_{2,L}-\Gamma_{2,S}\) at zero. Test the indicators of \(2\) and \(-2\) respectively. The first layer vanishes, so (2) just compares two-step hitting probabilities, respectively \(1\) versus \(1/4\) and \(0\) versus \(1/4\). No stochastic ordering of the two local forms follows from normality.

**D. Even equality in the game is invisible to the four invariants.** On \(C_g[C_s]\) take \(s\in\{g,g+1\}\). Advance the outer phase and resample the full next fiber uniformly with probability \(\beta=(g+1)^{-4}\), otherwise take the internal cycle step. Write \(\alpha=1-\beta\). The two supports have
\[
 v_q=1-\frac{s-g}{gs},
\]
by regularity of degree \(s+1\). Both walks are abelian convolutions with zero LLY minimum, by translation and the outer radial potential on a cross arc. Their **entire** directed curvature functions agree. Indeed (14)–(16) reduce the answer to
\[
 \min_{(u,w)\ne(0,0)}
 \frac{\alpha\beta u^2-(2/N)(\alpha u+\beta w)^2}
      {\alpha u^2+\beta w^2}.                                       \tag{35}
\]
Here \(u,w\) are the internal and external first increments. Each cycle's own second difference can be set to zero independently. The receiving-fiber terms are at least \(\beta\), while \(u=0\) in (35) gives a nonpositive test.

Both gaps equal \(\beta\lambda_g\), both centered norm curves equal \(e^{-\beta\lambda_g t}\), and both MLSI constants equal \(\beta\rho(C_g)\). To verify the minima in (17) and (24), use
\[
 \lambda_s=2\sin^2(\pi/s)\ge8/s^2,\qquad
 \rho(C_s)\ge\lambda_s/(2+\log s)\ge 8/(g+1)^3 .
\]
The first inequality uses the chord of sine on \([0,\pi/2]\) and the last uses \(2+\log s\le g+1\). Both internal rates after multiplication by \(\alpha\) exceed \(4\beta\), whereas the outer rates are at most \(4\beta\) by (23). The quotient generator scales by \(\beta\). Normality gives the centered norm formula. These are prescribed full-support walks. Their common exit probability makes the outer cycle determine both global decay rates.

## 9. Reproduction and scope

Run from the project root with the supplied interpreter.

```bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg29_directed_markov_semigroups_bakry_emery_mlsi_allq/verify_astra_datg29.py
```

The standalone verifier uses integers and rational arithmetic. It represents logarithmic identities by vectors of prime exponents with rational coefficients, and clears denominators for sign comparisons. Its checks are finite audits of the proofs.

| Object | Independent checks |
| --- | --- |
| Curvature | Direct bilinear forms and Schur elimination against commuting squares, exact inertia, finite-dimensional rank-one subtraction, signed drift, binary and color witnesses |
| Heat | Generator powers against every Poisson coefficient through \(q+4\), killed first returns, renewal convolution, resolvents, bounded compositions and row collisions |
| Substitutions | Variable exit probabilities, centered blocks, irregular inverse formula and formal entropy profiles |
| Functional inequalities | Polarized Dirichlet and commutator identities, Nash faces, rational entropy kernels and remainder bounds |
| Weighted game | Interval score inverses and disjoint translates, conditional divergences, the hidden jump-count bit, contraction matrices, counting certificates for the large product examples |
| Separation | Character biases, shift chains, optimal transport potentials, common curvature and the distinction between equality and strict inequality |

Large tensor products are checked by their factors and exact counts. A finite prefix plus a second finite block tests the information identity for revealing a bit. The proof of (27) handles the infinite Poisson tail. No test is used to infer a universal theorem by extrapolation.

The sharp local ceiling (3) depends on a two-jump overlap. The girth-only ceiling (12) leaves a logarithmic gap against (8). The entropy formula (26) gives certified approximation to arbitrary accuracy, without a simple closed expression for the interval optimizer. The weighted theorems require a dissipation estimate **and** information on the predecessor sets. Neither the return gap alone nor a list of scalar analytic invariants supplies those hypotheses. No unrestricted CH proof, Lean verification or literature-wide priority claim is made.

