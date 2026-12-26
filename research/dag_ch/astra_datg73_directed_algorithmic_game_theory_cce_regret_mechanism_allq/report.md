# What a deviation reveals

## Directed algorithmic game theory on digraphs without short returns

**Directed Algebraic & Topological Graph Theory · Pillar 73 · All integers $q\ge2$**

### Abstract

A player facing a directed network can learn from losses, from a private recommendation or from the price of another report. We study these information sources for $I+qA$ and for games on the same vertices. On every positive-dimensional interior Hamiltonian leaf we obtain periodic solutions at prescribed sufficiently long periods. Two games with identical order, value, full saddle and determinant can have exponentially different local convergence scales. On tight circular intervals we compute the prices and dimensions of the optimal correlated welfare faces. A directed service mechanism has a sharp home-delivery guarantee $q/(q+r(q-1))$ on products of depth $r$. Girth alone cannot truncate the incentive test to $q$ deviations.

We develop two sufficient conditions for the weighted Caccetta–Häggkvist inequality. One asks how many learning rates suffice after a uniform observation. The other tests a randomized change of action against two independent samples from an unknown law. Its loss splits into nonnegative quadratic forms under substitution. We give exact equality conditions and strong prime separations. The number of necessary rates is unbounded even at a fixed cutoff. Finally a family of strong prime graphs has the same optimal strategies in the girth game, the same entire correlated and coarse correlated equilibrium polytopes in the skew game, and identical learning on a common invariant set. A single specified deviation recovers the different values, with a sharp information bound.

## 1. The two roles of an arc

All graphs $D=(V,E)$ are finite, nonempty, simple, and satisfy $\mathrm{QFree}(q)$ for the fixed integer $q\ge2$. There is no positive directed closed walk of length at most $q$. Equivalently the directed girth $g(D)$ is greater than $q$, allowing infinity, since a shortest positive closed subwalk is simple. In particular there are no opposite pairs. Write $n=|V|$, $A_{xy}=[x\to y]$, $I(y)$ for predecessors, $O(x)$ for successors, and $\Delta$ for the probability simplex on the indicated finite set. We use column vectors and set
\[
 M=I+qA,\qquad K=A-A^\top,\qquad
 v=v_q(D)=\max_{w\in\Delta}\min_x(Mw)_x
         =\min_{p\in\Delta}\max_y(M^\top p)_y .
 \tag{1.1}
\]
Row player $p$ minimizes the payment to column player $w$. When the players instead receive the skew payoffs $K_{xy},K_{yx}$, both prefer an outgoing arc.

For any finite matrix the minimax equality follows by separating the convex hull of its columns from the open orthant strictly above the left value. A separating normal is nonnegative by unboundedness of the orthant. Normalize its sum to one. The other inequality follows by pairing strategies. Compactness gives attainment. For $M$, the uniform column test gives $v\ge(1+q\delta^+)/n>0$. Hence weighted CH, $v\le1$, implies $n\ge1+q\delta^+$, the degree conclusion of [LiteralAllQCH](../../../LeanCH/DATG/Core.lean). Every action of positive equilibrium mass is tight against every optimal opponent. We repeatedly use
\[
 \det M\equiv1\pmod q,\qquad \operatorname{adj}(M)\mathbf1
   \equiv\operatorname{adj}(M)^\top\mathbf1\equiv\mathbf1\pmod q .
 \tag{1.2}
\]
These follow by reducing $M$ to $I$. In particular no coordinate of either inverse applied to $\mathbf1$ vanishes. This holds on every nonempty induced subgraph.

The interval $I(n,d)$ has steps $1,\ldots,d$ modulo $n>qd$. At $n=qd+1$ step sums exclude a short return, and $q$ steps of size $d$ followed by one unit step close a walk. Both uniform laws equalize at one. In a substitution $B[H_i]$ keep internal arcs and use complete directed joins on base arcs. A closed walk using a join projects, after deleting stationary steps, to a positive closed walk in the base. Base cycles lift on representatives and each child embeds, giving the minimum rule for girth. A module is a vertex set to which each outside vertex has constant incidence in each direction separately. Prime means there is no proper module with at least two vertices. Nonnormal means $AA^\top\ne A^\top A$.

We use the scalar game action of [Pillar 15, §1](../astra_datg15_operadic_substitution_and_grand_allq_unification/report.md) as background. With column masses in the children fixed, the internal minima optimize independently and give a reduced matrix with diagonal $v_q(H_i)$ and off-diagonal $qA_B$. This explains why one scalar per child suffices for the value. It does not determine a trajectory, the marginal of a recommendation conditional on an event, or the cost of an incentive guarantee. Sections 2–4 give the corresponding composition rules. Sections 5–7 can also be read directly after this section.

### Context and attribution

The recurrence argument belongs to the line of [Mertikopoulos, Papadimitriou and Piliouras](https://arxiv.org/abs/1709.02738). The variational argument uses the dual action method for [periodic convex Hamiltonian systems](https://www.ceremade.dauphine.fr/~ekeland/Articles/HoferPer.pdf). For optimistic convergence see [Wei, Lee, Zhang and Luo](https://arxiv.org/abs/2006.09517), and for the connection of regret with recommendations see [Anagnostides and collaborators](https://arxiv.org/abs/2111.06008). The payment principles are finite versions of [Rochet's criterion](https://www.sciencedirect.com/science/article/pii/0304406887900073) and [Myerson's auction design](https://doi.org/10.1287/moor.6.1.58). We give the arguments used here, assuming standard finite-dimensional separation, linear algebra, calculus, elementary integration and ordinary differential equations.

The static alternating form is studied in [Pillar 66](../astra_datg66_directed_symplectic_poisson_momentum_polytopes_allq/report.md). Here the two-population Hamiltonian also involves the diagonal and the symmetric part of $M$. The comparisons with [Pillar 55](../astra_datg55_directed_kernels_quasikernels_grundy_games_allq/report.md), [Pillar 52](../astra_datg52_directed_quantum_info_nonlocal_games_npa_allq/report.md) and [Pillar 28](../astra_datg28_directed_optimal_transport_sinkhorn_schrodinger_allq/report.md) concern precisely the sufficient conditions specified in §6. The unrestricted minimax, adversarial score and exact entropy reformulations of the same inequality cannot be separated from it.

## 2. Dynamics of the girth game

A determinant controls a product of oscillation frequencies. An inverse column controls the error in a learned strategy. These statements concern different observables, and even among strong regular graphs their distinction can cost an exponential factor.

### 2.1. Logarithmic coordinates and recurrence

Use a payoff matrix $L$ with row minimizer and column maximizer. For the girth game take $L=M$. For the one-population skew game take $L=-K$, where $K=A-A^\top$, and restrict to $p=w$. Both the flow and all the simultaneous algorithms below preserve that diagonal. Put
\[
 x=(p,w),\quad F(x)=Cx=(Lw,-L^\top p),\quad
 G(x)=\max_j(L^\top p)_j-\min_i(Lw)_i
     =\max_z\langle F(x),x-z\rangle .                              \tag{2.1}
\]
Here $z$ ranges over the product of simplices. On the skew diagonal the per-population gap is $G/2=\max_i(Kp)_i$. Write $D(z\Vert x)=\sum_i z_i\log(z_i/x_i)$, adding the two divergences on a product. Zero numerator terms vanish. Nonnegativity and strictness follow from $-\log t\ge1-t$, including by restriction to the support of the numerator.

**Theorem 2.1 (replicator dichotomy).** Start in the relative interior of the product. In each population $b$, use
\[
 \dot x_i=x_i(\langle x_b,F_b(x)\rangle-F_i(x)),\qquad
 \frac{d}{dt}D(z\Vert x)=-\langle F(x),x-z\rangle
                        =-\langle F(z),x-z\rangle .                  \tag{2.2}
\]
For every saddle $z$ this derivative is nonpositive. If a full saddle exists, almost every trajectory is recurrent and no nonstationary trajectory has a last-iterate limit. Without a full saddle every trajectory loses all actions unused by every saddle, with finite integrated mass on them. In particular there is no interior recurrence in that case. In both cases the time average from uniform play satisfies $G(\bar x_T)\le 2\log n/T$. The same conclusions hold intrinsically on the skew diagonal.

*Proof.* The vector field preserves each simplex and the logarithmic derivatives are bounded, so interior solutions exist for all real time. Differentiation and skew symmetry give (2.2). Integrate for arbitrary $z$, use $\langle F(x),x\rangle=0$, and maximize to prove the gap estimate.

We give the support argument since boundary behavior will matter for discrete play. There is a saddle $z_*$ positive on the union $S$ of all equilibrium supports, with strictly higher cost on every unused action than on the used ones in its population. Indeed, let row $i$ be unused and let $v$ be the value. The nonnegative function $f(p)=\max_j(L^\top p)_j-v$ dominates $c p_i$ for some $c>0$. On each of the finitely many polytopes where a given column attains the maximum, take the least ratio $f/p_i$ at vertices with positive denominator and then use affinity. Every point is a convex combination of vertices, as is seen by successively splitting along lines to the boundary of its smallest face. The game with $c$ subtracted from row $i$ still has value $v$. A maximizing strategy in that game is optimal in the original game and gives row $i$ strict slack. Apply the same proof to $-L^\top$ for unused columns. Averaging finitely many optimal strategies gives the assertion, since optimal strategies on opposite sides pair freely and a used action must bind against every optimal opponent. For $-K$ the two optimal sets coincide and the average may be chosen diagonal. Equation (2.2) for $z_*$ integrates the sum of off-support masses times their strictly positive slacks. Bounded derivatives then imply that these masses vanish, since infinitely many peaks of fixed height would have infinite integral.

Suppose now that $z_*$ is full. The costs $F(z_*)$ are constant within each population. Let $R$ have columns $e_i-e_n$ for $i<n$, and let $P=\operatorname{diag}(R,R)$. Set $u=P^\top\log x$. The inverse normalizes $(e^{u_1},\ldots,e^{u_{n-1}},1)$ in each population. With $H(u)=D(z_*\Vert x(u))$, one has
\[
 \dot u=-J\nabla H(u),\qquad J=P^\top C P,\qquad
 P\nabla H(u)=x(u)-z_* .                                             \tag{2.3}
\]
Indeed $H$ is a sum of log normalizers minus linear functions plus a constant. Its Hessian is positive definite, since each block is the variance form on observables whose last coordinate is zero under a full probability. Its gradient is bounded and it grows at least linearly up to an additive constant. In each block, the log normalizer dominates the maximum score, and the maximum minus the $z_*$-mean dominates the score range times the least weight. For a single skew population use $P=R,C=-K$ in (2.3) and one divergence.

The flow lies on $u(0)+\operatorname{im}J$, where the restriction of $J$ is invertible by skew symmetry. The energy is constant along each trajectory. On each such affine space the unique stationary point minimizes the restricted energy, since the restricted gradient vanishes precisely at stationarity. The minimum exists by the growth bound. A convergent trajectory would limit to a stationary point by continuity of each time map, forcing it to start at the minimum. The flow preserves volume both in the whole chart and on each affine space. Indeed the divergence is the trace of a skew matrix times a symmetric matrix, hence zero, and differentiation of the flow Jacobian determinant gives divergence times that determinant. Each integer sublevel $H\le k$ has finite volume and is invariant. In any open ball intersected with this sublevel the points never returning under positive integer times have disjoint forward images and therefore measure zero. Points returning only finitely often belong to a countable union of inverse images of this null set. Use a countable basis of balls and let $k$ increase to obtain recurrence almost everywhere. The smooth coordinate changes preserve null sets. $\square$

**Theorem 2.2 (periodic play on each active leaf).** Restrict (2.3) to any of the affine spaces above of positive dimension. At its stationary point let $B$ be the restricted Hessian and let $\sigma$ be the largest singular value of $B^{1/2}JB^{1/2}$ on this space. For every $T>2\pi/\sigma$ there is a nonconstant interior solution with period $T$, possibly a multiple of its least period.

*Proof.* Use orthonormal coordinates on the space, move the minimum to zero and subtract the minimum from $H$. Write $H^*(v)=\sup_a(\langle v,a\rangle-H(a))$, allowing $+\infty$. Its finite domain is bounded by the gradient bound. Near zero it is smooth with quadratic term $v^\top B^{-1}v/2$, by local inversion of the gradient and strict convexity. On square-integrable mean-zero functions on the time circle, let $U$ be taking a primitive of mean zero, and set $W=UJ$. Integration by parts gives $U^*=-U$, so $W$ is self-adjoint. Minimize
\[
 \mathcal A(v)=\int_0^T H^*(v(t))\,dt+
                   \tfrac12\int_0^T\langle v(t),Wv(t)\rangle\,dt .   \tag{2.4}
\]
Here are the compactness details. Zero is admissible and finite competitors are uniformly bounded in $L^2$, so the infimum is finite. A minimizing sequence has a weakly convergent subsequence by diagonal extraction of coordinates in a countable orthonormal basis, with the squared coefficient sums bounded and convergence against general tests following by approximation. The weak limit has mean zero. Its primitives are the uniform limits of the subsequence's primitives, by weak convergence against interval indicators and the common square-root modulus of continuity from Cauchy–Schwarz. This proves continuity of the quadratic term along the subsequence. The integral of $H^*$ is weakly lower semicontinuous. It is the supremum of continuous affine integrals obtained by taking finite-valued rational vector functions $a(t)$ in its definition. To see equality enumerate the rational vectors starting with zero, choose a measurable pointwise maximizer among the first $k$, and apply monotone convergence. This proves attainment.

Put $S_0=B^{1/2}JB^{1/2}$. In a plane with $S_0^2=-\sigma^2 I$ take a unit circular motion $h$ satisfying $h'=-(2\pi/(T\sigma))S_0h$. Such a plane is spanned by a unit maximal eigenvector of $-S_0^2$ and its image under $S_0/\sigma$. Then $US_0h=-(T\sigma/(2\pi))h$. The coefficient of $\epsilon^2$ in (2.4) at $v=\epsilon B^{1/2}h$ is $T(1-T\sigma/(2\pi))/2<0$. A minimizer is therefore nonzero.

At a minimizer $v$, convexity on segments implies that $v$ also minimizes $\int(H^*(s)+\langle s,Wv\rangle)$ over mean-zero $s$. Otherwise a short segment toward a better point would improve (2.4) to first order. Choose a constant $c$ minimizing $\int H(c-Wv)$, possible by linear growth. Differentiation gives $\int\nabla H(c-Wv)=0$. The inequality $H^*(s)+H(a)\ge\langle s,a\rangle$ has equality precisely for $s=\nabla H(a)$, by the supporting-plane inequality and differentiation. With $a=c-Wv$ it follows that the linearized minimizer must be $v=\nabla H(c-Wv)$ almost everywhere. Thus $u=c-Wv$ solves (2.3), first by integration and then classically by continuity. A constant solution would have $v=0$. $\square$

### 2.2. Substitution of nonlinear trajectories and linear frequencies

**Theorem 2.3 (two local clocks).** In $B[H_1,\ldots,H_m]$, let $a_i,b_i$ be the masses of $p,w$ and let $r_i,s_i$ be their conditionals. Denote the internal matrix by $L_i$, and the off-diagonal matrix on indices by $E$, equal to $qA_B$ or $-K_B$ as appropriate. The flow of the masses is the replicator flow with instantaneous matrix
\[
 E+\operatorname{diag}(r_i^\top L_i s_i).
 \quad\text{The local row and column speeds are }b_i\text{ and }a_i.
                                                                        \tag{2.5}
\]
A full saddle exists exactly when each child has one and so does $L_0=E+\operatorname{diag}(v(L_i))$. At any such saddle the list of positive linearized angular frequencies, counted with multiplicity, is
\[
 \Omega(L_0)\ \sqcup\ \bigsqcup_i \sqrt{a_i b_i}\,\Omega(L_i).         \tag{2.6}
\]
For the single skew population take equal masses, one copy of the dynamics and zero child values. These rules hold at prime bases of arbitrary arity and iterate through a substitution tree.

*Proof.* The costs in block $i$ are $(Eb)_i\mathbf1+b_i L_i s_i$ and $-(E^\top a)_i\mathbf1-a_i L_i^\top r_i$. Taking conditional means gives (2.5). Subtracting each such mean in the logarithmic equations gives exactly the two claimed time factors. At a full saddle costs must be constant, first within the blocks and then between blocks. These two conditions are also sufficient. Holding full local equilibria fixed therefore embeds the reduced trajectories, including periodic ones. Conversely local deviations are real dynamical variables. The internal payoff has zero first variation in both conditional tangent spaces at a full saddle. In the conditional equations derivatives with respect to masses vanish there because they multiply stationary vector fields. The linearization splits. Each child has off-diagonal linear maps scaled by $b_i,a_i$, conjugate by scaling the row and column variables by $\sqrt{b_i},\sqrt{a_i}$ to the common factor $\sqrt{a_i b_i}$. On the skew diagonal the single speed is $a_i$. This proves (2.6). $\square$

**Theorem 2.4 (determinant and intervals).** Suppose the girth game has a full saddle $(p_*,w_*)$, of value $v$. It is unique and has $n-1$ positive frequencies, with
\[
 \prod_{j=1}^{n-1}\sigma_j=
       \frac{|\det M|}{v}\sqrt{\prod_i p_{*i}w_{*i}} .                \tag{2.7}
\]
On $I(n,d)$, $n=qd+1,\ d\ge1$, the full saddle is uniform and $v=1$. As $z$ ranges over nontrivial $n$-th roots of unity the girth frequencies are
\[
 \frac{1}{n}\left|1+q\sum_{h=1}^d z^h\right| .                      \tag{2.8}
\]
The one-population skew linearization has eigenvalues $\sum_{h=1}^d(z^h-z^{-h})/n$ on the same modes. Its equilibria are precisely the probability vectors periodic in the vertex index with period dividing $g=\gcd(q-1,d+1)$. All these intervals support recurrent and periodic interior play for both games.

*Proof.* Invertibility follows from $\det M\equiv1\pmod q$. Every optimal strategy against a full optimal opponent equalizes all coordinates. Thus $w_*=v M^{-1}\mathbf1$ and $p_*=v M^{-\top}\mathbf1$, with $v>0$ by the uniform test. In log coordinates the linearization is similar to $-B^{1/2}JB^{1/2}$, now with $B$ the whole Hessian at the saddle. The frequencies are the singular values of $B_p^{1/2}R^\top M R B_w^{1/2}$, since squaring the skew block matrix gives the two negative Gram matrices. Each Hessian block for a probability $r$ equals $\operatorname{diag}(r_{<n})-r_{<n}r_{<n}^\top$, of determinant $\prod_i r_i$ by factoring the diagonal and taking the determinant of a rank-one update. In the basis $[R,e_n]$ of determinant one the bottom-right entry of the inverse of the congruently transformed $M$ is $\mathbf1^\top M^{-1}\mathbf1=1/v$. Its cofactor gives $\det(R^\top M R)=\det M/v$, proving (2.7).

The interval has all row and column sums of $M$ equal to $n$. In probability tangent coordinates a uniform equilibrium linearizes to $-C/n$ on zero-sum modes, since each cost variation has mean zero. Substituting the modes $(z^j)_j$ gives (2.8) and the skew formula. For $z\ne1$, the skew sum equals $(1-z^d)(z-z^{-d})/(1-z)$. Now $\gcd(n,d)=1$, and $\gcd(n,d+1)=g$. Including the constant, precisely the modes $z^g=1$ span the kernel. Against the uniform equilibrium every skew equilibrium must equalize, so this gives the claimed simplex section. Both games have nonzero modes, in the skew case because $g<n$. Apply Theorems 2.1 and 2.2. $\square$

### 2.3. Simultaneous and optimistic learning

Normalize the following operation separately in each population,
\[
 \mathcal P_x(f)_i=\frac{x_i e^{-f_i}}{\sum_{j\in b}x_j e^{-f_j}}
 \quad(i\in b).
                                                                        \tag{2.9}
\]
It minimizes $\langle f,s\rangle+D(s\Vert x)$ by subtracting the objective at its displayed optimizer, leaving a divergence. Write $x_0$ for a full initialization.

**Theorem 2.5 (entropy production and regret).** Simultaneous exponential MWU with constant step $\eta>0$ obeys
\[
 x_{t+1}=\mathcal P_{x_t}(\eta F(x_t))
        =\mathcal P_{x_0}\left(\eta\sum_{j=0}^t F(x_j)\right),\qquad
 D(z\Vert x_{t+1})-D(z\Vert x_t)
 =-\eta\langle F(x_t),x_t-z\rangle+D(x_t\Vert x_{t+1}).               \tag{2.10}
\]
This is follow-the-regularized-leader (FTRL) with the negative entropy regularizer and reference $x_0$. With a full saddle the divergence to it increases strictly at each nonstationary step, tends to infinity on every nonstationary orbit, and the last iterates do not converge even in the closed simplex. Nevertheless, against arbitrary play the external regret of either population from uniform initialization is bounded by
\[
 R_T\le\frac{\log n}{\eta}+\frac{T\eta q^2}{8},\qquad
 G(\bar x_T)\le\frac{2\log n}{T\eta}+\frac{\eta q^2}{4}              \tag{2.11}
\]
where the second bound is for simultaneous self-play and $\bar x_T=T^{-1}\sum_{t<T}x_t$. In the skew game one may replace $q$ by 2.

*Proof.* Multiplication and taking logarithms prove (2.10), also for arbitrary cost vectors. If $z$ is a full saddle the inner product vanishes. In log coordinates the update lies in the same affine space as (2.3). A bounded divergence would keep the iterates in a compact interior set, with successive divergences tending to zero. A cluster point must then be fixed, hence the unique minimum on that space. This contradicts strict increase from a nonminimum.

For clarity, any limit $s$ in the closed product would be a saddle. Costs must be equal among surviving actions by the log-ratio update. A vanishing action with lower limiting cost would eventually grow geometrically relative to a surviving one. This proves the saddle inequalities. Against a full saddle every saddle equalizes all actions, so for $h=s-z$, $Ch$ is constant by population. The sum of these constants is zero by pairing with $z$ and using skew symmetry. Thus $h^\top\log x_t$ is constant. For a boundary limit it would tend to positive infinity because the missing coordinates have $h_i=-z_i<0$. An interior limit was already excluded.

For a cost vector $f$ of range at most $q$, the divergence $D(x\Vert\mathcal P_x(\eta f))$ on a single simplex is the log moment generating function of the centered negative cost. Its value and derivative vanish at zero. The second derivative is a variance under exponential reweighting, bounded by $q^2/4$ by taking squared distances to the midpoint of the range. Integrate twice and telescope (2.10) against a best fixed action, with regret defined as cumulative incurred cost minus that action's cumulative cost. Adding the two regrets gives exactly $T G(\bar x_T)$, proving (2.11). $\square$

**Theorem 2.6 (one-call optimism and two-call mirror-prox).** For tangent differences write $\|h\|^2=\|h_p\|_1^2+\|h_w\|_1^2$. The best bilinear bound $|\langle Ch,k\rangle|\le\ell\|h\|\|k\|$ is
\[
 \ell=\tfrac14\max_{i,i',j,j'}|L_{ij}-L_{ij'}-L_{i'j}+L_{i'j'}|
       \le q/2 .                                                       \tag{2.12}
\]
Set $y_{-1}=x_0$, and for $t\ge0$ take
\[
 y_t=\mathcal P_{x_t}(\eta F(d_t)),\qquad
 x_{t+1}=\mathcal P_{x_t}(\eta F(y_t)),\qquad
 d_t=\begin{cases}x_t&\text{mirror-prox},\\y_{t-1}&\text{optimistic mirror descent (OMD)}.\end{cases}              \tag{2.13}
\]
For $0<\eta$ with $\eta\ell<1$ for mirror-prox or $\eta\ell<1/3$ for OMD, both sequences converge to the same saddle, including when no full saddle exists. From uniform initialization,
\[
 G\left(T^{-1}\sum_{t<T}y_t\right)\le\frac{2\log n}{\eta T}.          \tag{2.14}
\]
In the full case the limit is the same minimum on the starting affine space for both algorithms. In particular this determines the skew limit even when the kernel has dimension greater than one.

*Proof.* Every zero-sum vector of unit $\ell^1$ norm is a convex combination of $(e_i-e_j)/2$, by coupling its normalized positive and negative parts. Apply this twice and then Cauchy–Schwarz between blocks. Single-block differences realize the maximum. The entry range gives the upper bound, attained for $M$ on the cycle of length $q+2$ using rows $0,2$ and columns $1,3$.

The entropy Hessian along a tangent vector $h$ has quadratic form $\sum h_i^2/x_i\ge\|h\|^2$ by Cauchy–Schwarz in each block. Integration on segments gives $D(a\Vert b)\ge\|a-b\|^2/2$, extended by continuity at the first endpoint. For $r=\mathcal P_x(f)$, taking logarithms gives $\langle f,r-z\rangle=D(z\Vert x)-D(z\Vert r)-D(r\Vert x)$. Apply this first to the corrector with comparator $z$, then to the predictor with comparator $x_{t+1}$. Writing $a_t=\|y_t-x_t\|$, $b_t=\|y_t-x_{t+1}\|$, $b_{-1}=0$, $\alpha=\eta\ell$, we obtain
\[
 \eta\langle F(y_t),y_t-z\rangle
 \le D(z\Vert x_t)-D(z\Vert x_{t+1})-\tfrac12(a_t^2+b_t^2)
             +\alpha\|y_t-d_t\| b_t.                                 \tag{2.15}
\]
For mirror-prox the last two terms are at most $-(1-\alpha)(a_t^2+b_t^2)/2$. For OMD use $\|y_t-d_t\|\le a_t+b_{t-1}$ and $2uv\le u^2+v^2$. With $E_t(z)=D(z\Vert x_t)+\alpha b_{t-1}^2/2$ the right side is bounded above by
\[
 E_t(z)-E_{t+1}(z)-\tfrac12(1-\alpha)a_t^2
                         -\tfrac12(1-3\alpha)b_t^2 .                  \tag{2.16}
\]
Summing for arbitrary $z$ proves (2.14).

Take the saddle $z_*$ constructed in Theorem 2.1. The left side in (2.15) is the sum of the off-support masses of $y_t$ times their slacks and $\eta$. Thus those masses are summable, $a_t,b_t\to0$, and the coordinates of $x_t$ on $S$ stay bounded below by positivity of $z_*$ there and bounded divergence. Every cluster point $s$ of $x_t$ has support exactly $S$. Along that subsequence $y_t,d_t\to s$, so the predictor formula forces $F(s)$ to be constant on each population's active set.

If $s,r$ are two cluster points let $h=s-r$. Then $Ch$ is constant on the active sets, with the constants summing to zero by pairing against $z_*$. The corrector changes $h^\top\log x_t$ by $\eta\langle Ch,y_t\rangle$, absolutely summable after subtracting those block constants. Its two subsequential limits must agree, so $\sum_{i\in S}(s_i-r_i)(\log s_i-\log r_i)=0$, forcing $s=r$. Compactness gives convergence. A cheaper inactive action would again grow relative to an active one by the corrector formula, proving optimality. In the full case all logarithmic updates stay on the initial affine space and the only stationary point there is its energy minimum. $\square$

### 2.4. Sharp rates and what the determinant omits

**Theorem 2.7 (worst-case orders).** Even with $\det M=1$, the column player’s worst-case minimax external regret over graphs and opponent sequences has order $q\min\{T,\sqrt{T\log n}\}$ against arbitrary play. For either optimistic scheme with $\eta=1/(2q)$, the worst uniform-start gap of the average in (2.14) has order $q\min\{1,(\log n)/T\}$. These orders use absolute multiplicative constants for $n\ge4$, $T\ge1$. The same graph family witnessing the latter lower bound gives order $\min\{q,(\log n)/T\}$ for continuous-time uniform-start averaging.

*Proof.* Optimize (2.11) in $\eta$ and cap the bounds by the entry range per round. For the regret lower bound let $h$ be maximal with $2h+2^h\le n$, so $h$ is of order $\log n$. Take test vertices $(i,b)$, $1\le i\le h$, $b\in\{0,1\}$, and one vertex for each binary string of length $h$. Put arcs only from tests to strings with bit $i$ equal to $b$, padding by isolated vertices. This is acyclic with unit determinant. The row player cycles through the indices and chooses the tested bit independently and fairly each round. The column player's expected reward before seeing that bit is at most $q/2$, even for a test vertex. The best fixed string earns $qT/2+(q/2)\sum_i|S_i|$, with $S_i$ the sum of independent fair signs for index $i$. For $k$ signs, $\mathbb E S^2=k$ and $\mathbb E S^4=3k^2-2k$ by expansion. Hölder's inequality applied to $|S|^{2/3}|S|^{4/3}$ gives $\mathbb E|S|\ge\sqrt{k/3}$. If $T<h$ there are $T$ single tests, otherwise each count is at least $T/(2h)$. Averaging proves the lower bound against some fixed sequence, in expectation for randomized learners.

For the gap use $n-1$ sources all pointing to a single sink $s$, again acyclic. Direct maximization and minimization give
\[
 G(p,w)=(q-1)(1-p_s)+(1-w_s).                                         \tag{2.17}
\]
Each step from a base to the next base or to the predictor increases the log odds of the sink against any source by at most $\eta q=1/2$. Through the first $\lfloor2\log(n-1)\rfloor$ predictors the mass off the sink is at least half in each population. The gap is affine, giving the asserted lower bound. In continuous time the corresponding log odds have derivative at most $q$, giving the same argument up to time $\log(n-1)/q$. Upper bounds follow from (2.14), Theorem 2.1 and the range bound. $\square$

**Theorem 2.8 (exact local factors and sharp global error conversion).** At a full saddle, each positive frequency $\sigma$ of the flow contributes the following linearized multipliers, along with their conjugates, with $a=\eta\sigma$,
\[
 \begin{array}{c|c}
 \text{MWU}&1-ia\\
 \text{mirror-prox}&1-ia-a^2\\
 \text{OMD predictors}&(1-2ia\pm\sqrt{1-4a^2})/2 .
 \end{array}                                                         \tag{2.18}
\]
For the full girth game the best constants for $\|w-w_*\|_2\le C_w G(p,w)$ and $\|p-p_*\|_2\le C_p G(p,w)$ are
\[
 C_w=\max_i\left\|\frac{M^{-1}e_i}{p_{*i}}-\frac{w_*}{v}\right\|_2,
 \qquad
 C_p=\max_j\left\|\frac{M^{-\top}e_j}{w_{*j}}-\frac{p_*}{v}\right\|_2 .
                                                                        \tag{2.19}
\]
These are exact determinant-and-cofactor formulas via $M^{-1}=\operatorname{adj}(M)/\det M$. They apply directly to the averages in (2.11) and (2.14).

*Proof.* In the log chart an update based on $u$ with costs evaluated at $r$ adds $-\eta J\nabla H(r)$. Differentiate at the minimum. For OMD, eliminating the bases gives the predictor recurrence $u_{t+1}=u_t-2\eta J\nabla H(u_t)+\eta J\nabla H(u_{t-1})$. Substitution of an eigenvector of the linearized cost map of eigenvalue $i\sigma$ gives (2.18) by the quadratic formula. The other two maps give the first and second degree polynomials directly.

Set $g=v-\min Mw$. If $g=0$ then $w=w_*$. Otherwise $(Mw-v\mathbf1)/g$ has minimum $-1$ and mean zero under $p_*$. Thus it is a convex combination of $e_i/p_{*i}-\mathbf1$, with coefficients $p_{*i}(1+((Mw)_i-v)/g)$. Apply $M^{-1}$ and use $g\le G$. Every displayed direction after inversion sums to zero, since $\mathbf1^\top M^{-1}=p_*^\top/v$. A sufficiently small positive multiple added to $w_*$, against $p_*$, attains its ratio when $n>1$. For rows use $v\mathbf1-M^\top p$ with the opposite sign on inversion. In order one both constants are zero. $\square$

**Theorem 2.9 (equal determinants and exponentially different learning scales).** For each $q$ and even $m>q$, there are two strong regular graphs on $n=4m$ vertices with the same value $(1+2q)/n$, the same determinant $1-(-2q)^m$ and the same full saddle. Yet the ratio of their smallest positive frequencies is at least $(2q)^{m-1}/(1+2q)$, and the ratio of their $C_w$'s in the reverse order is at least $(2q)^{m-1}/((1+2q)\sqrt n)$.

*Proof.* Arrange $m$ layers of two-bit strings in a directed circle. Between a layer and its successor allow all pairs agreeing in the first bit (letter R) or all pairs agreeing in the second bit (letter S). Use words $\mathrm R^{m-1}\mathrm S$ and $(\mathrm R\mathrm S)^{m/2}$. Every lap contains a change of letter, where the product of the two transition matrices is the all-ones matrix. Thus full laps reach every string, proving strong connectivity, and every closed walk has length a multiple of $m$. Both degrees are two. Uniformity gives the saddle and the value.

In each layer use the orthonormal basis of the constant, the two individual sign characters and their product, all divided by two. The two arc matrices in this basis are $2\operatorname{diag}(1,1,0,0)$ and $2\operatorname{diag}(1,0,1,0)$. Put $c=2q$. On the constant characters $M$ is identity plus $c$ times the cyclic shift, giving determinant $1-(-c)^m$ by the two contributing permutations. On the product character it is identity. Each individual character gives a sum of blocks $I+cN_k$ with $N_k$ the upper shift of size $k$, one block of size $r+1$ per run of $r$ corresponding letters and isolated identities elsewhere. This proves the determinant assertion.

On the zero-sum subspace let $U$ denote the restriction of $M^{-1}$. For the first word the run of length $m-1$ gives $\|U\|_2\ge c^{m-1}$ by the corner entry of the inverse geometric series. For the alternating word each run has length one and $\|U\|_2\le1+c$, since the constant-character block has least singular value at least $c-1$. The smallest frequency is $1/(n\|U\|_2)$ by the uniform tangent linearization. By (2.19), $C_w$ is $n$ times the largest column norm of $U$ extended by zero on constants. This lies between $\sqrt n\|U\|_2$ and $n\|U\|_2$, by Cauchy–Schwarz and the definition of the operator norm. This proves both ratios.

For example at $\eta=1/(2q)$ all $a$ in (2.18) are less than $1/2$, since $\sigma\le(1+c)/n$ by the same block decomposition. The largest squared moduli for mirror-prox and OMD are respectively $1-a^2+a^4$ and $(1+\sqrt{1-4a^2})/2$ at the smallest frequency, both strictly decreasing there. Each deficit from one is between $a^2/2$ and $2a^2$. Hence even the local contraction deficits separate exponentially at fixed determinant data. These are linearized rates. Global last-iterate convergence follows separately from Theorem 2.6. $\square$

## 3. Recommendations, substitution and welfare

A mediator can reveal an action to each player. How much of this information a player may use changes the answer even on a tight interval. The arithmetic controlling the best correlated welfare there is the common divisor of the order and the length of a **closed** forward interval.

### 3.1. Deviation polytopes

Use players $s=1,\ldots,k$ with actions in $V$, utilities $u_s$ to maximize and a joint law $\mu$ of $X$. For a set $S\subseteq V$ and $a\in V$ put
\[
 R_s(S,a)=\mathbb E_\mu\!\left[
  [X_s\in S]\big(u_s(a,X_{-s})-u_s(X)\big)\right].
 \tag{3.1}
\]
The coarse correlated equilibrium (CCE) inequalities are $R_s(V,a)\le0$. The correlated equilibrium (CE) inequalities are $R_s(\{x\},a)\le0$. For any specified family $\Phi_s$ of maps $V\to V$, the $\Phi$ inequalities are
\[
 \sum_{a\in V}R_s(\phi^{-1}(a),a)\le0\qquad(\phi\in\Phi_s).
 \tag{3.2}
\]
These formulas also apply to empirical laws. Maximum swap regret per round is exactly $\sum_x\max_a R_s(\{x\},a)$, since a map selects its images independently. The identity option makes every summand nonnegative. Thus all maps give CE and constant maps give CCE. The product distributions in either polytope are precisely the mixed Nash equilibria. Indeed each player's own random action is then independent of the opponents, so optimality against constants forces every supported action to be a best response.

For clarity, nonemptiness of CE follows already by finite separation. If the convex hull of pure-profile vectors of singleton regrets missed the nonpositive orthant, a nonnegative linear combination would be strictly positive on every profile. Regard its coefficients for player $s$ as rates from $x$ to $a\ne x$. Multiply the rates by a common small positive number, filling the diagonal to obtain stochastic matrices. Each has a stationary probability, by taking a convergent subsequence of Cesàro averages of iterates and telescoping. Under the product of these probabilities the expected linear combination is zero, since the randomized switches preserve each marginal independently of the opponents. This contradicts strict positivity.

For nonnegative total welfare $W=\sum_s u_s$ with positive maximum $W^*$, write $W^-_{\mathcal E}, W^+_{\mathcal E}$ for the least and greatest expected welfare on an equilibrium polytope $\mathcal E$. We use
\[
 \operatorname{PoA}_{\mathcal E}=W^*/W^-_{\mathcal E},
 \qquad
 \operatorname{PoS}_{\mathcal E}=W^*/W^+_{\mathcal E},
 \tag{3.3}
\]
with positive numerator over zero interpreted as infinity. A signed individual payoff is permitted. The welfare normalization is part of the game.

**Proposition 3.1 (the girth game).** Give the row player $-M_{xy}$ and the column player $M_{xy}$. CCE consists of all couplings of optimal marginals $p,w$ satisfying $\mathbb E_\mu M_{XY}=v_q(D)$. If a completely mixed saddle exists and $n=|V|\ge2$, the CCE dimension is $(n-1)^2-1$, while the only CE is the independent saddle.

*Proof.* The CCE inequalities give
\[
 \max_y(M^\top p)_y\le\mathbb E_\mu M_{XY}\le\min_x(Mw)_x.
 \tag{3.4}
\]
The outer terms straddle the value in the opposite order, proving the first assertion. Against a positive optimal opponent every optimal strategy equalizes every action, since a strict inequality would survive averaging. The matrix $M$ is invertible by $\det M\equiv1\bmod q$, so both marginals are unique. At CE every constant deviation is tight and is a sum of nonpositive singleton regrets. All singleton regrets therefore vanish. Each conditional opponent law equalizes every action and must coincide with the unique unconditional law. Indeed $Mz=c\mathbf1$ implies $z$ is proportional to $w$ and normalization fixes the factor, with the same argument for $M^\top$.

The positive product is an interior point relative to the affine space of couplings, whose upper left $(n-1)$-square can be chosen freely near it. If the payoff hyperplane did not cut the dimension by one, all four-entry rectangle differences of $M$ would vanish by variations preserving the margins. Then $M_{xy}=a_x+b_y$ by fixing a reference row and column. Equalization on both sides would make $M$ constant, contradicting invertibility. $\square$

### 3.2. An exact rule for composing deviation data

Consider directed polymatrix interactions and external effects independent of the affected player's own action. Write
\[
 \begin{split}
 L_{st}^D(x,y)&=\alpha_{st} A_{xy}+\beta_{st} A_{yx}
                           +\gamma_{st}[x=y],\\
 f_s(X)&=\sum_{t\ne s}L_{st}^D(X_s,X_t),\qquad
 u_s(X)=f_s(X)+e_s(X_{-s}).
 \end{split}
 \tag{3.5}
\]
Here $e_s$ is a constant plus a sum of terms of the same pairwise form on other players. These effects enter welfare and cancel out of every deviation. The class includes the girth game, the symmetric game below and the cyclic interaction in §3.4.

Let $D=B[H_1,\ldots,H_b]$, with disjoint child sets $V_i$ and block index $\pi$. Write $c_{st}(i,j)=\alpha_{st}A^B_{ij}+\beta_{st}A^B_{ji}$ for $i\ne j$. For any nonnegative finite measure $\nu$ on profiles use its unnormalized marginals $\nu_t,\nu_{st}$ and their pushforwards $\bar\nu_t,\bar\nu_{st}$ to indices. Define
\[
 \begin{split}
 F_s(\nu)&=\sum_{t\ne s}\left[
 \sum_{i\ne j} c_{st}(i,j)\bar\nu_{st}(i,j)
 +\sum_i\sum_{x,y\in V_i} L_{st}^{H_i}(x,y)\nu_{st}(x,y)\right],\\
 G_s(\nu;i,a)&=\sum_{t\ne s}\left[
 \sum_{j\ne i} c_{st}(i,j)\bar\nu_t(j)
 +\sum_{y\in V_i}L_{st}^{H_i}(a,y)\nu_t(y)\right]\qquad(a\in V_i).
 \end{split}
 \tag{3.6}
\]

**Theorem 3.2 (substitution of recommendations).** In (3.1) take $\nu=\mu|_{\{X_s\in S\}}$ without renormalizing. Then
\[
 R_s(S,a)=G_s(\nu;\pi(a),a)-F_s(\nu).
 \tag{3.7}
\]
Using (3.7) in (3.2) composes the full deviation polytopes. Each term involving a child in (3.6) can be evaluated recursively. For CCE the following smaller description is exact even for welfare optimization.

1. Give each block word $b'=(b'_1,\ldots,b'_k)$ a mass $\lambda_{b'}\ge0$, summing to one. For each occupied block $i$ of this word take a measure $\rho_{b',i}$ of mass $\lambda_{b'}$ on the child profiles $V_i^{\{s:b'_s=i\}}$.
2. In (3.6) use the block marginals of $\lambda$, the single marginals summed from the corresponding $\rho_{b',i}$, and within-block pair marginals summed from words with both players in that block. Impose $G_s(\mu;i,a)\le F_s(\mu)$ for every player and leaf.
3. Evaluate welfare by the first line of (3.6) term by term, including external effects and constants. Its minimum and maximum over these data are $W^-_{\rm CCE}$ and $W^+_{\rm CCE}$. Its unconstrained maximum with step 2's incentive inequalities omitted is $W^*$. For other deviation families use (3.7) with the full measures on the words. These extrema substituted into (3.3) give the price laws.

*Proof.* For the realized payoff a pair in different blocks receives its base coefficient. In a common block its full child term applies. A fixed replacement at $a$ needs only the other player's marginal, even on a restricted recommendation event. This proves (3.6)–(3.7). On a block word, the complete measure on the product of its child profiles may have arbitrary dependence. Its indicated projections give the measures in step 1. Conversely, on any positive-mass word, divide its child measures by that mass and take their independent product conditional on the word. More generally **every** coupling of these normalized measures works. Mixing with the word masses recovers exactly the data entering CCE and welfare. This characterizes the full CCE fibers as well as the projection. Linear optimization without incentive constraints gives the pure optimum by taking a point mass. For recommendation-dependent deviations one retains the full law for the restrictions in (3.7), since a recommendation in one block can reveal an action in another. Finally, each pair is evaluated at its first separating node, or at a common leaf for a coincidence. Hence the rules agree under reparenthesization and relabeling. $\square$

There is no requirement that the conditional law in a child itself be an equilibrium. A player can gain inside a child on one event and lose by the same unconditional switch on another. The distinction between a restricted measure and a probability normalized separately in each child is essential here.

### 3.3. Exact welfare faces for the directed interval game

Take the symmetric two-player game
\[
 u(x,y)=\tfrac12+\frac{A_{xy}-q A_{yx}}{q-1},
 \qquad (u_1,u_2)=(u(x,y),u(y,x)).
 \tag{3.8}
\]
Its welfare is $1-A_{xy}-A_{yx}$, the indicator of nonadjacency including equality. Thus $W^*=1$. If every in- and outdegree is $d$, a uniform deviation earns $1/2-d/n$ against every opponent. The independent uniform pair is Nash, while the uniform diagonal law is CCE since obedience earns $1/2$. Consequently
\[
 [W^-_{\rm CCE},W^+_{\rm CCE}]=[1-2d/n,1],
 \qquad W^-_{\rm CE}=1-2d/n .
 \tag{3.9}
\]
In fact every intermediate CCE welfare is realized by mixing the two laws.

**Theorem 3.3 (arithmetic of the best recommendations).** Let $D=I(n,d)$ with $n=qd+1$ and $d\ge1$. Put
\[
 h=\gcd(n,d+1)=\gcd(q-1,d+1),\quad
 L=n/h,\quad t=(d+1)/h-1,\quad \ell=\gcd(L,t).
 \tag{3.10}
\]
Then
\[
 \begin{array}{c|cc}
 &\operatorname{PoA}&\operatorname{PoS}\\ \hline
 \mathrm{CCE}&n/(n-2d)&1\\
 \mathrm{CE}&n/(n-2d)&n/(n-2(d+1-h)).
 \end{array}
 \tag{3.11}
\]
The worst CE is uniquely the uniform product. The best CE face has dimension $h\ell^2-1$. In particular if $h=1$ all CE coincide, although CCE includes an efficient law. The best and worst CCE faces have dimensions $n(n-2d)-1$ and $(n-1)^2-2$, respectively.

*Proof.* First average a CE over translations and player exchange. This preserves welfare and the CE inequalities. Conditional on the first action, the displacement of the second now has a law $r$ with $r_j=r_{-j}$, indexed cyclically. Write $b_j=\sum_{a=0}^{d-1} r_{j+a}$. In units of $A-qA^\top$, obedience earns $-(q-1)b_1$. Deviating by any displacement gives the inequalities
\[
 b_{j+d+1}-b_1\le q(b_j-b_1)\qquad(j\in\mathbb Z_n).
 \tag{3.12}
\]
Indeed a move to displacement $j+d$ has forward mass $b_{j+d+1}$ and backward mass $b_j$. Iteration around the orbit of $j$ shows $b_j-b_1\ge0$, since it is at most $q^L$ times itself. Starting at $j=1$ shows $b_{1+kh}=b_1$ for every integer $k$.

Average $r$ over shifts by multiples of $h$ to get $\bar r$. Its length-$d$ sum from 1 is still $b_1$. A length-$(d+1)$ sum from 0 has mass $(d+1)/n$ by periodicity. Hence
\[
 b_1=(d+1)/n-\bar r_0\ \ge\ (d+1-h)/n=t/L .
 \tag{3.13}
\]
The original welfare is $1-2b_1$. Equality requires that the original law give probability one to $Y\equiv X\bmod h$, since this event survives all the symmetries and $\bar r_0$ is its probability divided by $L$. The uniform law on all such pairs attains equality. Against a uniform same-class opponent each same-class action sees $t$ forward and $t$ backward points, and each other action sees $t+1$ of each. This proves (3.11).

To describe the full optimal face, index the vertices of each residue class as $r+ha$ with $a\in\mathbb Z_L$, $0\le r<h$. In the corresponding $L$-square of joint masses each row and column $z$ must satisfy
\[
 z_{a+t}=z_a,\qquad z_{a+1}\le qz_a\quad(a\in\mathbb Z_L).
 \tag{3.14}
\]
These conditions together with matching residues, nonnegativity and total mass one are sufficient as well. To see necessity, conditional on a recommendation, a uniform switch inside its class earns $-(q-1)t/L$ in unshifted units. The sum over players of these guarantees is attained at optimal welfare. Every supported recommendation must therefore make all actions in that class tie. For a normalized conditional vector $z$ let $b'_j=\sum_{a=0}^{t-1}z_{j+a}$. Ties give $b'_{j+t+1}-t/L=q(b'_j-t/L)$, so iteration around the finite orbit forces all $b'_j=t/L$. Taking differences gives the first equation of (3.14), also valid when $t=0$. An action strictly between class points $a$ and $a+1$ sees forward indices $a+1,\ldots,a+t+1$ and backward indices $a-t,\ldots,a$. The excess over the common payoff is $z_{a+t+1}-qz_a=z_{a+1}-qz_a$. When $h=1$, periodicity already forces uniformity since $\gcd(n,d)=1$. This proves necessity in every case. Conversely (3.14) makes the length-$t$ sums constant and rules out every profitable switch by the same computation. Homogeneity admits unnormalized or zero rows and columns. A period $t$ on $\mathbb Z_L$ amounts to period $\ell$, leaving an $\ell$-square of variables per residue. At equal positive allowed entries all ratio inequalities are strict. Only the normalization removes a dimension, proving the face formula.

At the worst welfare both players attain their uniform-deviation guarantees. For CE every action must tie conditionally on every supported recommendation. The preceding length-sum argument with $L=n,t=d$ forces each conditional law to be uniform, hence the product. For CCE it forces the two unconditional marginals to be uniform. In that case both realized unshifted payoffs must be $-(q-1)d/n$, equivalently $\mathbb E A_{XY}=\mathbb E A_{YX}=d/n$ by solving the two equations. These two constraints are independent on the coupling space. Otherwise $cA+c'A^\top$ would be additive in row and column as in Proposition 3.1. Zero diagonal makes it of the form $a_x-a_y$. Summing on successor edges gives $nc=0$ and reversing gives $nc'=0$. The positive product witnesses relative interior. At best CCE welfare the only allowed entries are the $n(n-2d)$ nonadjacent ordered pairs. The uniform law on them has uniform marginals and strict coarse inequalities, proving the other dimension. $\square$

### 3.4. An exact collapse at the first permitted return

Let $m=q+1$ players on a ring choose vertices, with indices modulo $m$. Write $r_i=A_{X_i X_{i+1}}$. In the first game each successful link pays its owner one. In the second it also costs the preceding player two, with one unit of initial endowment per player. Thus
\[
 u_i^{\rm link}=r_i,\qquad
 u_i^{\rm cost}=1+r_i-2r_{i+1},\qquad
 W^{\rm link}=\sum_i r_i,\qquad W^{\rm cost}=m-\sum_i r_i .
 \tag{3.15}
\]
Because $m\ge3$, the two games have identical realized deviation gains for **every** map and every profile. The external cost is independent of the action of the player who pays it.

**Theorem 3.4 (zero-welfare face).** For either CE or CCE, the cost game has worst welfare zero exactly when $g(D)=m$. Its zero-welfare face is the full simplex on the ordered directed $m$-cycles. If there is no such cycle, even the worst profile has welfare at least one. Let $Z(D)$ count these ordered cycles, with a starting position distinguished. Then
\[
 Z(B[H_i])=\sum_i Z(H_i)+
 \sum_{(i_0,\ldots,i_{m-1})\ {\rm ordered\ cycle\ in}\ B}
                  \prod_{j=0}^{m-1}|V_{i_j}|.
 \tag{3.16}
\]
In particular this also computes the dimension $Z(D)-1$ when the face is nonempty.

*Proof.* A zero profile follows arcs all around the ring. Repetition before the last step would give a forbidden shorter closed walk. Every player already receives the largest possible link reward, so every law on these profiles is CE. Conversely zero expectation of the nonnegative welfare forces support on zero profiles. In a substituted graph compress a cyclic word to its runs of equal block index. If more than one block occurs the resulting positive closed walk in $B$ must still have length at least $m$. Thus all steps change block and all indices are distinct. Each choice of representatives works independently. Internal cycles supply the first term in (3.16). $\square$

**Corollary 3.5 (prices on regular graphs).** For in- and outdegree $d$ and girth $m$, both equilibrium concepts give
\[
 \begin{array}{c|ccc}
 &W^*&\operatorname{PoA}&\operatorname{PoS}\\ \hline
 {\rm link}&m&n/d&1\\
 {\rm cost}&m&\infty&n/(n-d).
 \end{array}
 \tag{3.17}
\]
Indeed uniform deviations guarantee link reward $d/n$ to each player, and independent uniform play attains it at Nash. A cycle attains all link rewards and a constant profile maximizes cost-game welfare. The complement relation in (3.15) gives every entry. Adding an endowment $\varepsilon>0$ per player to the cost game gives finite PoA $(1+\varepsilon)/\varepsilon$ with the same equilibrium laws.

Even the link price is unbounded at each cutoff on strong prime graphs. Take $\mathbb Z_{mN}$ with steps $1,N$ for $N\ge2$. Short step sums lie strictly between $0$ and $mN$, the step $N$ closes in $m$ moves, and the successor step ensures strong connectivity. Any proper nonsingleton module has an incoming arc from outside by strong connectivity, hence at most two vertices by outdegree two. Its two vertices would have equal external out-neighborhoods and equal internal outdegrees. Orientation excludes adjacency, so their entire out-neighborhoods coincide. A nonzero translation preserving $\{1,N\}$ must exchange its points, which would require $2(N-1)\equiv0\bmod mN$, impossible. The price is $mN/2$.

This collapse is specific to the stated external cost. Girth first permits simultaneous link success at $q+1$, while the welfare assigned to that event depends on who bears the cost. Equations (3.15)–(3.17) show why no welfare conclusion of this kind can follow from unilateral incentives alone.

### 3.5. Learning a recommendation law on a substitution tree

There is a dynamic counterpart of (3.6). Within a child, only rounds in which an opponent enters that child can produce variation in the payoff of a switch. We quantify this using a tree of exponential learners and the stationary-distribution reduction of [Blum and Mansour](https://www.jmlr.org/papers/v8/blum07a.html).

**Theorem 3.6 (swap regret along destination paths).** Fix a substitution tree with leaves $V$. For one player let $f_t(a)$ be the payoff of $a$ against the round-$t$ opponents. We use full information and mixed play. For a node $B$ write $\omega_t(B)=\max_{a,a'\in B}|f_t(a)-f_t(a')|$ and $k_B$ for its number of children. For a leaf $a$ let $\mathcal P(a)$ be its strict ancestors. There is an online rule with mixed actions $\pi_t$ such that simultaneously for every swap $\phi$,
\[
 \sum_{t=1}^T\sum_x\pi_t(x)[f_t(\phi(x))-f_t(x)]
 \le\sum_x\sum_{B\in\mathcal P(\phi(x))}
 \left(\frac{\log k_B}{\eta_{xB}}+
       \frac{\eta_{xB}}8\sum_t\pi_t(x)^2\omega_t(B)^2\right)
 \tag{3.18}
\]
for prescribed positive rates. For the girth game against mixed opponents $w_t$, $\omega_t(B)\le q w_t(B)$ on the minimizing side, with the transposed analogue on the other side. For (3.5) the bound is
$\sum_{j\ne s}\operatorname{range}(0,\alpha_{sj},\beta_{sj},\gamma_{sj})\,\Pr_t[X_j\in B]$, where range is maximum minus minimum. In particular these bounds use the opponent's probability of reaching the destination block, even when the current action is elsewhere.

*Proof.* Maintain one independent tree of learners for each source $x$. Each internal learner begins uniform on the children, and their path probabilities define a stochastic row $Q_t(x,\cdot)$ on the leaves. Play a stationary law $\pi_t^\top Q_t=\pi_t^\top$ computed before the round. Existence follows as in §3.1. After observing the payoffs, let $v_{xB}$ be their average starting from node $B$ using that source's tree, with $v_{xa}=f_t(a)$ at leaves. Update learner $(x,B)$ by multiplying each child weight by $\exp(\eta_{xB}\pi_t(x)v_{x,\mathrm{child}})$ and normalizing. Its reward range is at most $\pi_t(x)\omega_t(B)$. The variance proof of (2.11), applied round by round, bounds the gain of always taking a specified child over this learner by the corresponding parenthesis in (3.18). Sum along the path to $\phi(x)$. The differences of expected continuation values telescope to $f_t(\phi(x))-v_{x,\mathrm{root}}$. Summing over sources with the factors $\pi_t(x)$ replaces the weighted root values by the actual mixed payoff, by stationarity. This proves (3.18). Outside any block two leaves in it have identical incidences to the opponent. The remaining mass can change each payoff by at most its entry range, proving both refinements. $\square$

On a one-level tree with payoff range at most $B_0>0$, summing $\pi_t(x)^2$ over $x$ gives at most one. With a common rate, the optimized bound for $n>1$ is $B_0\sqrt{nT\log(n)/2}$. If every player uses such a rule against the others' mixed actions, the average of the round product laws has each player's swap regret at most this bound divided by $T$. Every limit point belongs to CE by (3.1)–(3.2). This concerns expected deviations of those laws, without any assertion about a realized sampling error.

## 4. Incentive constraints on a directed type space

A vertex can be a private type, a service location or a bidder. The distinction matters. We first allow one buyer to misreport along arcs, then allow all reports, then use vertices as bidders competing for service. In all three models utility is value minus payment, transfers go to the seller, and the outside option has value and price zero. For lotteries we use expected utility.

### 4.1. What the girth permits one to check

For a fixed allocation $a_x$ to each report, let $b_x(a)$ be type $x$'s value for allocation $a$. Let $R$ list the permissible nontrivial deviations. Two cases are $R=E$ and all ordered pairs of distinct types. The incentive constraints and individual rationality (IR) are respectively
\[
 t_x-t_y\le c_{xy}:=b_x(a_x)-b_x(a_y)\quad ((x,y)\in R),
 \qquad t_x\le b_x(a_x).
 \tag{4.1}
\]
We allow real transfers. With other buyers present, the same test applies for each buyer at every fixed report of the others under dominant-strategy incentive compatibility (DSIC).

**Theorem 4.1 (finite Rochet criterion, taxation and horizon).** An allocation is implementable exactly when every cycle of $R$ has nonnegative total cost. When implementable, the coordinatewise greatest IR payment is the shortest distance to a new terminal with an arc of cost $b_x(a_x)$ from each $x$. With the convention that the maximum over no cycles contributes zero, the smallest uniform relaxation of the incentive inequalities is
\[
 \epsilon_* =\max\left(\{0\}\cup
  \left\{-|C|^{-1}\sum_{xy\in C} c_{xy}: C\text{ a simple cycle of }R\right\}\right).
 \tag{4.2}
\]
Let $L_{xy}$ be the minimum cost of a walk from $x$ to $y$ using at most $q$ deviations, with zero-length walks allowed and unreachable costs infinite. An exact test is nonnegativity of all closed walks of at most $\lceil |V|/q\rceil$ steps with costs $L$. This bound on the number of blocks is sharp for every order $n>q$ in the arc model.

*Proof.* Summing (4.1) cancels all transfers on a cycle. Conversely every closed walk decomposes into simple cycles by cutting at repetitions. With no negative cycle, deleting closed pieces gives shortest paths to the terminal among finitely many simple paths. Their distances obey (4.1) by prepending an arc. Summing along any path to the terminal bounds each feasible payment by its distance. This proves simultaneous revenue optimality for every prior at the specified allocation. Adding $\epsilon$ to each deviation cost proves (4.2). For unrestricted reports the menu of pairs $(a_y,t_y)$ implements the same rule since the truthful pair maximizes utility. Equal allocations have equal prices by the two comparisons. Under restricted reports the available submenus depend on the true type.

Any negative simple cycle can be split into at most $\lceil n/q\rceil$ consecutive blocks of length at most $q$. Replacing each by a cheapest block preserves negativity. A negative compressed walk expands to a negative walk in $R$. On a directed $n$-cycle with every arc of cost $-1$, fewer blocks cannot cover a positive return, and the full cycle is negative. Identity allocation with value one for the successor and zero for one's own outcome realizes these costs. $\square$

For $R=E$, girth makes every test through $q$ individual deviations vacuous. For unrestricted reports the deviation relation need not have large girth at all. Even if all short cycles pass, a longer one can fail. On $C_{q+1}$ give type $x$ value $q-1$ at $x$, value $q$ at its successor and zero elsewhere, and allocate each report its own outcome. The forward costs are $-1$ and all other nontrivial costs are $q-1$. Any closed walk of at most $q$ nontrivial steps contains a nonforward step, so its cost is nonnegative. The full forward cycle costs $-(q+1)$. Thus checking only short cycles fails in both interpretations. The block test retains endpoint information.

### 4.2. A directed service guarantee and its price

Assume here that $D$ is strong with at least two vertices. Write $O(y)$ and $I(y)$ for open out- and in-neighborhoods. Type $x$ values outcome $z$ at $M_{xz}$. An allocation $a_y$ is a probability on $V$ after report $y$. Impose a service guarantee $a_y(y)\ge h$, where $0\le h\le1$. A positive guarantee requires delivery at the reported location with positive probability, even though forwarding to a successor gives higher value. Any prior with full support is allowed. For each type, truthful gross value and IR revenue are bounded above by
\[
 W(h)=h+q(1-h)=q-(q-1)h .
 \tag{4.3}
\]
For $r_y\in\Delta(O(y))$ define the probability that a predecessor misses the forwarded outcome and two ways of aggregating it,
\[
 \begin{aligned}
 m_{xy}(r_y)&=r_y(O(y)\setminus O(x)) &&(x\to y),\\
 s_y&=\max_{r_y}\min_{x\to y}m_{xy}(r_y),\qquad s=\min_y s_y,\\
 \gamma&=\max_{(r_y)}\min_C\frac1{|C|}\sum_{xy\in C}m_{xy}(r_y).
 \end{aligned}
 \tag{4.4}
\]
Here the cycles are simple directed cycles in $D$. The extrema exist by compactness. Choosing each local optimizer gives $s\le\gamma$.

**Theorem 4.2 (implementation and full extraction).** The following two thresholds are exact.
\[
 \begin{array}{rl}
 \text{Implementation with arc deviations and IR}
   &\Longleftrightarrow (q-1)h\le q(1-h)\gamma,\\
 \text{Expected revenue }W(h)\text{ with IR}
   &\Longleftrightarrow (q-1)h\le q(1-h)s .
 \end{array}
 \tag{4.5}
\]
The second equivalence holds for either deviation relation. Whenever the first test passes, optimal welfare with arc deviations is $W(h)$. Every full-extraction rule has price $W(h)$ everywhere and allocation $h\delta_y+(1-h)r_y$ with $q(1-h)m_{xy}(r_y)\ge(q-1)h$ on every arc, and every such rule works even with unrestricted reports.

*Proof.* For the first test, move excess mass at $y$ and all mass outside $O(y)\cup\{y\}$ to successors of $y$. Increase $t_y$ by the gain in truthful gross value. This preserves truthful utility. On a unit moved from $y$, a predecessor of $y$ valued the old outcome at the maximum $q$, and on a unit moved from outside the closed neighborhood its gain is at most the truthful gain $q$. Thus no allowed imitator benefits. Apply the change to every report. All allocations now have the asserted form, with common truthful gross value $W(h)$. A predecessor cannot be a successor by $q$-freeness. Consequently
\[
 c_{xy}=W(h)-q h-q(1-h)(1-m_{xy}(r_y))
        =q(1-h)m_{xy}(r_y)-(q-1)h .
 \tag{4.6}
\]
The cycle criterion proves the first equivalence and the welfare claim. At $h=1$ any choice of the unused $r_y$ gives the same calculation.

If expected revenue attains the pointwise bound, every type pays that bound and attains it in gross value by full support and IR. Thus each allocation has precisely the stated form. With equal prices all arc costs must be nonnegative, yielding the test with $s$. For a distinct report $y$ off the arcs of $x$, type $x$ values its home component at zero and the remainder at most $q(1-h)\le W(h)$. This proves sufficiency for unrestricted reporting as well. $\square$

The cycle average in (4.4) also has a dual formula. Let $f$ be nonnegative arc weights of sum one with inflow equal to outflow at every vertex. Then
\[
 \gamma=\min_f\sum_y\max_{z\in O(y)}
                 \sum_{x\in I(y):\ z\notin O(x)}f_{xy}.
 \tag{4.7}
\]
Indeed the normalized circulations are the convex hull of uniform cycle laws. Following positive edges finds a cycle, and subtracting its smallest edge weight preserves balance while reducing support. Iterating gives the asserted convex decomposition after normalization. Finite minimax against these laws, using the convex hull of deterministic successor choices for the other player, gives (4.7) by independent maximization at each $y$.

The two tests can differ even on a one-arc deletion. From $I(2q+1,2)$ delete $0\to2$. Each vertex retains its unit step, and deletion preserves girth greater than $q$. Forward by two everywhere except at $0$, where the sole choice is $1$. Every incoming arc misses its report's forwarded outcome except $-1\to0$, which no rule can make miss. Thus $s=0$. A cycle through that arc must also use $0\to1$. In $q+1$ or fewer steps the total advance is at most $2q$, too small. Three consecutive unit steps starting at $-1$ and then $q-1$ double steps close a cycle of length $q+2$. Its unavoidable overlap gives an upper bound matched on all cycles by the indicated forwarding rule. Hence $\gamma=(q+1)/(q+2)$.

### 4.3. Substitution adds reciprocal probabilities

**Theorem 4.3 (substitution and sharp interval optima).** If the base and every child are strong with at least two vertices, then at $y$ in child $i$,
\[
 \frac1{s_y(B[H_j])}=\frac1{s_i(B)}+\frac1{s_y(H_i)},
 \qquad 1/0=+\infty .
 \tag{4.8}
\]
For an iterated lexicographic product of $r\ge1$ tight intervals $I(qd_j+1,d_j)$, $d_j\ge1$, both restricted and unrestricted implementation have the same sharp guarantee. At every feasible $h$ the optimal expected revenue and welfare are
\[
 h\le h_*:=\frac{q}{q+r(q-1)},\qquad
 \operatorname{Rev}^*=\operatorname{Wel}^*=W(h),\qquad
 \frac{\operatorname{Wel}^*}{\operatorname{Wel}^*|_{h=0}}=1-\frac{q-1}{q}h .
 \tag{4.9}
\]
At $h=h_*$ every feasible rule has equal prices across reports and assigns exactly $(1-h_*)/r$ to each of the $r$ sets of endpoints described below, in addition to its home mass $h_*$. The common IR price can be any real number at most $W(h_*)$.

*Proof.* Let a forwarded lottery have internal mass $u$. Internal predecessors see every external successor, while an external predecessor sees every internal successor. The best simultaneous minimum miss is therefore
$\max_{0\le u\le1}\min\{u s_y(H_i),(1-u)s_i(B)\}$. The two conditional choices are independent since only the block of an external successor matters. Equalizing the terms gives (4.8), with value zero if either factor vanishes.

Use tuple coordinates, with the arc determined by the first differing coordinate. At a single level a jump of $d_j$ from the report is missed by every predecessor since its total advance from that predecessor lies between $d_j+1$ and $2d_j<qd_j+1$. Thus $s_y=1/r$ by (4.8). Explicitly, put
\[
 F_j(y)=\{z:z_i=y_i\ (i<j),\ z_j=y_j+d_j\pmod{qd_j+1}\}.
 \tag{4.10}
\]
For any incoming arc first differing at $j$, all forwarded outcomes at other levels are visible to its tail, and all of $F_j(y)$ are missed. The predecessor $y-e_j$, where $e_j$ is the coordinate unit vector, misses precisely $F_j(y)$ among successors of $y$. Hence at any feasible $h$ the revenue optimizers in Theorem 4.2 are characterized by $a_y(F_j(y))\ge(q-1)h/q$ at every level in addition to the required support, home mass and price. Equal splitting among the outcomes $y+d_j e_j$ attains the bound for $h\le h_*$.

To prove necessity even with variable prices, put $u_y=a_y(y)$ and $b_y=a_y(O(y))$. Sum the constraints for types $y-e_j$ imitating $y$ over all $y,j$. Payments cancel because each translation is a permutation. The home outcome is valued at $q$ by all these imitators, and every successor is valued at $q$ by at least $r-1$ of them. Dividing by $r$ gives
\[
 0\ge\sum_y\big((q-1)u_y-q b_y/r\big)
   \ge |V|\big((q-1)h-q(1-h)/r\big).
 \tag{4.11}
\]
This proves the upper bound. At equality each $u_y=h_*$, $b_y=1-h_*$, every successor used is missed by exactly one of those predecessors, and every selected constraint binds. Hence the forwarded support lies in the union of the $F_j(y)$. The equalities now give
\[
 t_y-t_{y-e_j}=(q-1)h_*-q a_y(F_j(y)).
 \tag{4.12}
\]
Summing over $j$ makes $t_y$ the average of the prices at its unit predecessors. At a maximum all unit predecessors also maximize, and iterating reaches every tuple. Thus prices are constant and (4.12) forces the stated masses. The preceding construction works at every common IR price since deviations depend only on differences. $\square$

This computation separates strategic information from the scalar game value. The entire sequence of products has $v_q=1$ since each has uniform row and column sums equal to its order. Indeed two regular factors of orders $n,m$ and degrees $(n-1)/q,(m-1)/q$ give degree $m(n-1)/q+(m-1)/q=(mn-1)/q$ in both directions. The best service guarantee nonetheless falls strictly with the number of levels.

### 4.4. A competing-bidder model

Place one bidder at each vertex. A feasible winner set contains no two endpoints of an arc. This conflict rule forgets orientation, unlike the service problem. Let $F_D(b)$ be the largest sum of bids in such a set, allowing the empty set. Fix a permanent order to break ties. Write $b^{i0}$ for the vector with the $i$th bid zero.

**Theorem 4.4 (VCG and binary Myerson virtual surplus).** At nonnegative bids the welfare-maximizing Vickrey–Clarke–Groves rule with pivot payments has revenue
\[
 R_{\rm VCG}(b)=\sum_i F_D(b^{i0})-(|V|-1)F_D(b).
 \tag{4.13}
\]
If independent private values equal $H$ with probability $\rho\in(0,1)$ and $L$ otherwise, $0<L<H$, an optimal DSIC, ex post IR auction maximizes $F_D$ with scores
\[
 \phi(H)=H,\qquad \phi(L)=\frac{L-\rho H}{1-\rho}.
 \tag{4.14}
\]
Its expected revenue is $\mathbb E F_D(\phi(b))$. This upper bound holds also for Bayesian incentive compatibility and interim IR.

*Proof.* If $S$ wins, the pivot charge to bidder $i$ is $F_D(b^{i0})-\sum_{j\in S\setminus\{i\}}b_j$. The first term equals the optimum excluding $i$ since a zero bidder can be removed. The bidder's utility equals the chosen total evaluated at its true value and the others' bids, minus a quantity independent of its own bid. Truth optimizes this utility, which is then nonnegative since exclusion is feasible. Summation gives (4.13).

For the second assertion let $x_L,x_H$ and $t_L,t_H$ be interim winning probabilities and expected charges. The two incentive inequalities give $x_H\ge x_L$. Low IR and high truthfulness give $t_L\le Lx_L$ and $t_H\le Hx_H-(H-L)x_L$. Weighting by the two probabilities bounds expected payment by expected virtual contribution in (4.14). Summing bounds revenue by the expected pointwise maximum. With the other reports fixed, increasing a score strictly makes any previous winning bid remain winning. Hence the maximizing rule has monotone binary allocations even conditionally. Set both payment upper bounds to equality using those conditional allocations. Low truthfulness follows from $(H-L)(x_H-x_L)\ge0$, high truthfulness holds with equality, and both utilities are nonnegative. Independence gives the same expected bound with equality. $\square$

Here are exact evaluation formulas on tight intervals. For a consecutive lifted segment $[a,k]$ write $P(a,k)=0$ if $k<a$, extend scores periodically, and otherwise set
\[
 \begin{aligned}
 P(a,k)&=\max\{P(a,k-1),\ b_k+P(a,k-d-1)\},\\
 F_{I(n,d)}(b)&=\max\left\{P(d+1,n-1),\,
       \max_{0\le i\le d}\big[b_i+P(i+d+1,i+n-d-1)\big]\right\}.
 \end{aligned}
 \tag{4.15}
\]
The path recurrence splits on that endpoint. The vertices $0,\ldots,d$ are pairwise in conflict. If none wins, the remaining segment has no conflict across its ends since the omitted gap is long enough. If $i$ wins, erase its $d$ neighbors on either side and itself, again leaving a path with the indicated exclusion distance. This proves (4.15) for signed scores too. In a substitution one can apply the same optimization recursively since the indices of nonempty chosen pieces are independent, and conversely any independent system of pieces over independent indices is feasible. Thus $F_{B[H_i]}(b)=F_B((F_{H_i}(b|_{H_i}))_i)$.

For explicit ratios write $b^T$ for bids high exactly on $T$, $p_T=\rho^{|T|}(1-\rho)^{n-|T|}$ and $U=\sum_T p_T F_D(b^T)>0$. For $\rho H>L$ the auction in Theorem 4.4 serves only high types, charging each winner $H$. Its welfare and revenue are identical. The ratios to efficient expected welfare are
\[
 \frac{\mathbb E R_{\rm VCG}}{U}
   =\frac{\sum_T p_T\sum_i F_D((b^T)^{i0})}{U}-(n-1),
 \qquad
 \frac{\mathbb E R^*}{U}=\frac{\mathbb E\operatorname{Wel}^*_{\rm rev}}{U}
   =\frac{H\sum_T p_T F_D(\mathbf1_T)}{U}.
 \tag{4.16}
\]
For every parameter choice the optimal revenue ratio is $\sum_T p_T F_D(\phi(b^T))/U$ and welfare at that auction is obtained by summing true bids in the tie-broken maximizing sets with weights $p_T$. These are finite formulas using (4.15), without a search over mechanisms. At equal positive bids $a$ on a single interval, VCG extracts the entire welfare $a\lfloor n/(d+1)\rfloor$. Consecutive winners require circular gaps at least $d+1$, and spacing by $d+1$ realizes this many. Some rotation of such a set avoids each specified bidder, so every zeroing in (4.13) preserves the optimum.

## 5. Two strategic certificates for weighted CH

Both tests operate before the unknown column law is revealed. In the first, the row player has observed a single uniform round. In the second, a mediator draws one sample from the column law, then the cost is assessed on a fresh independent draw. In particular the second test must account for cross terms between different recommendations. Testing only the cost of the sampled column against its own response would give a false proof.

### 5.1. Mixing learning rates after one observation

Write $k_x=|O(x)|$ and fix the uniform column $U$. For a rate $\eta>0$ take the Euclidean follow-the-regularized-leader response
\[
 p^\eta=\arg\min_{p\in\Delta}
       \left\{\langle MU,p\rangle+\frac{\|p-U\|_2^2}{2\eta}\right\}.
 \tag{5.1}
\]
Allow $\eta=0$ for the unchanged initialization. A lottery over rates is drawn independently of the next column. To test such lotteries form the following table, using one row per distinct degree $t>\min k$ and one additional constant row denoted by $\infty$,
\[
 a_t(x)=(t-k_x)_+,\qquad a_\infty(x)=1,\qquad
 B_{ty}=a_t(y)+q\sum_{x\to y}a_t(x)-\sum_x a_t(x).
 \tag{5.2}
\]
Thus the inputs are just the degree histogram and the predecessor degree histograms, with the degree at the column itself.

**Theorem 5.1 (rate mixtures and equality).** The exact possible laws of (5.1) mixed over rates are the normalizations of nonzero $a=\sum_t\lambda_t a_t$ with $\lambda\ge0$. Equivalently their values as functions on the observed degrees are nonnegative, nonincreasing and convex in the sense of nondecreasing successive divided differences. The following is a sufficient test for $v\le1$,
\[
 \sum_t\lambda_t B_{ty}\le0\quad(y\in V),\qquad
 \sum_t\lambda_t B_{ty}<0\quad(y\notin X),\qquad X=\{x:a(x)>0\}.
 \tag{5.3}
\]
Here and below a nonzero combination is required. For a passing combination set $p=a/\sum a$, $M_X=M[X,X]$, $u=M_X^{-1}\mathbf1$. Then $v=1$ precisely under the following conditions,
\[
 (M^\top p)_X=\mathbf1,\qquad u>0,\qquad
                M[V\setminus X,X]u\ge\mathbf1 .
 \tag{5.4}
\]
At equality $u$ extended by zero is the unique optimal column law. The exterior inequalities are then automatically strict and the row law is unique, so every successful rate mixture reproduces the same function of degree.

*Proof.* The derivative of the objective is constant on positive coordinates at an optimum, and at least that constant on zero coordinates, by transferring mass between two actions. These conditions suffice by convexity. Since $(MU)_x=(1+qk_x)/n$, they give
\[
 p^\eta_x=\frac{(t-k_x)_+}{Z(t)},\qquad
 Z(t)=\sum_x(t-k_x)_+,\qquad \eta=\frac{n}{q Z(t)} .
 \tag{5.5}
\]
The function $Z$ increases continuously from zero to infinity for $t>\min k$. Between consecutive degrees the unnormalized vector interpolates linearly. Beyond the last degree it adds a constant to the last vector. Normalizing a conical combination gives a convex combination with weights proportional to the component masses. This proves the rate description including a single observed degree. For the functional description interpolate on the ordered degrees, extending constantly to the right. Put a hinge $(t-k)_+$ at every degree after the first with coefficient the upward jump in slope there. Add the last value as a constant. The slopes and final value agree, proving the assertion in both directions.

After dividing by $\sum a$, the left sides of (5.3) are the excess costs of the pure column deviations above budget one. This proves the bound. If $v=1$, strictness off $X$ forces every optimal column law onto $X$. Every row in $X$ must bind, so the law there is $u$, strictly positive by (1.2). Thus every internal column binds as well. Conversely the first condition in (5.4) gives $\mathbf1^\top u=p_X^\top M_X u=1$, and the other conditions make $u$ a winning column law at one. For each exterior row its score against $u$ has the form $qz/\det M_X$ for an integer $z$. It cannot equal one by (1.2). The resulting strict exterior row inequalities force any optimal row law onto $X$ and then $M_X^\top p_X=\mathbf1$ determines it. $\square$

This test is a finite linear program for each possible initial segment of degrees forming $X$. Normalize by $\sum a=1$ and maximize a common positive margin for the coordinates in $X$ and the negated excesses off $X$, setting all other coordinates of $a$ to zero. For the weaker test without the exterior strictness, failure means that one column law simultaneously beats **every** single-rate learner at budget one. Indeed apply finite minimax to $B$ divided by the respective row masses. This also gives an explicit obstruction to certification. The convexity condition is stronger than merely treating equal outdegrees alike.

### 5.2. A deviation using an independent sample

A swap of a sampled label $y$ is a stochastic row $R_{y,*}$ on actions $x$. We require it to avoid every predecessor of $y$. Thus it never pays $q$ on the observed label. Set $J_0=\mathbf1\mathbf1^\top$, $\operatorname{sym}F=(F+F^\top)/2$. For independent labels $Y,Z$ of law $w$ and $X'$ drawn from $R_{Y,*}$, the exact saving over unit budget is
\[
 1-\mathbb E M_{X'Z}=w^\top H w,\qquad H=J_0-\operatorname{sym}(RM).
 \tag{5.6}
\]
A pointwise budget on pairs would demand every entry of $H$ be nonnegative. The variance terms below allow some cross costs to exceed the budget.

**Theorem 5.2 (a quadratic test for a randomized swap).** Take a nonempty set $X$ of available rows. Require
\[
 \begin{gathered}
 R\mathbf1=\mathbf1,\quad R\ge0,\quad
 R_{yx}=0\ \text{if }x\notin X\text{ or }x\to y,\quad R_{xx}>0\ (x\in X),\\
 H=S+N,\qquad S=S^\top\succeq0,\quad N=N^\top\ge0\text{ entrywise},
                 \quad N_{yy}>0\ (y\notin X).
 \end{gathered}
 \tag{5.7}
\]
Then $v\le1$. At equality both optimal laws are unique and have identical support. A test for arbitrary nullity is given just below. Suppose first that $S[X,X]$ is positive definite or has nullspace spanned by a strictly positive vector. In the first case $v<1$. In the second normalize that vector to a probability $u$ and extend it by zero. The exact equality test is
\[
 N[X,X]=0,\qquad (Mu)_X=\mathbf1,\qquad
                         (Mu)_{V\setminus X}\ge\mathbf1 .
 \tag{5.8}
\]
At equality the optimal column law is uniquely $u$. The optimal row law in this case is $M_X^{-\top}\mathbf1$ extended by zero. For any $w$ with $\min Mw\ge1-\epsilon$ one has the quantitative estimate
\[
 \|S^{1/2}w\|_2^2+\sum_{y\notin X}N_{yy}w_y^2\le\epsilon .
 \tag{5.9}
\]

*Proof.* The minimum cost against $w$ is at most the average against $R^\top w$. Equations (5.6)–(5.7) give (5.9) and the bound for all $w$. At equality the two nonnegative terms in (5.6) both vanish. The exterior diagonal removes the exterior support. Vanishing of the remaining quadratic form for $S$ forces membership in the indicated nullspace by diagonalization. Positivity on $X$ now kills the entire indicated submatrix of $N$. The diagonal requirement on $R$ makes every row in $X$ positive in $R^\top u$, and their average cost is one. They must all bind. Conversely the scores in (5.8) attain one. Exterior rows are strict by the same divisibility argument as in Theorem 5.1, determining the unique minimizing law.

The requirement on $R$ rules out any constant strategy on a sinkless graph. A constant law would have to vanish on each vertex with an exit. There is also an algorithmic converse at the threshold. Put $p=R^\top w$. From $RMw+M^\top p=2\mathbf1-2Sw-2Nw$ and Cauchy–Schwarz in the form $S$ we obtain
\[
 \min Mw\ge1-\epsilon\quad\Longrightarrow\quad
 (M^\top p)_j\le1+\epsilon+2\sqrt{S_{jj}\epsilon}.
 \tag{5.9a}
\]
In particular every column law attaining one is converted into an optimal row law by this single randomized switch, even without the nullspace hypothesis. This conclusion uses both orders of the two independent samples.

For completeness the following is the equality test at **arbitrary** nullity. For each nonempty $U'\subseteq X$ closed under $R$ (no transition leaves $U'$), let $a=M_{U'}^{-1}\mathbf1$, $b=M_{U'}^{-\top}\mathbf1$. Equality holds exactly if one such subset passes
\[
 a,b>0,\quad \mathbf1^\top a=1,\quad
 M[V\setminus U',U']a>\mathbf1,\qquad M[U',V\setminus U']^\top b<\mathbf1 .
 \tag{5.9b}
\]
Both exterior gaps, when present, are at least $1/|\det M_{U'}|$. Only one subset can pass.

Indeed let $w$ attain one, set $U'=\operatorname{supp}w$, and take $p=R^\top w$. By (5.9), $U'\subseteq X$. The positive diagonal puts $U'$ inside the support of $p$, which is optimal by (5.9a). Thus all rows there bind and $w_{U'}=a$. Every exterior row is strictly above one by the determinant congruence. Hence $p$ has support exactly $U'$, making that set closed under $R$. Binding columns give $p_{U'}=b$, and now every exterior load is strictly below one by the same congruence. The two strict gaps have the asserted denominator bound. Conversely the masses of $a$ and $b$ agree by transposition, and (5.9b) gives a saddle. Its strict comparisons force every optimal law onto $U'$ and its positive coordinates force all internal equations, proving uniqueness. $\square$

### 5.3. Constructing and composing the swaps

**Proposition 5.3 (variance decomposition).** On a graph of order $l>1$ with both degrees $(l-1)/q$, use
\[
 R=\frac{q J_0-M^\top}{l(q-1)},\qquad
 H=\frac{(M-J_0)^\top(M-J_0)}{l(q-1)} .
 \tag{5.10}
\]
This swap has positive diagonal, avoids predecessors and has exact loss matrix $H$. Its nullspace is the constants. In particular $\min Mw\le1-\|Mw-\mathbf1\|^2/[l(q-1)]$.

More generally let the base and all children have swaps with positive diagonal, avoiding predecessors, with positive semidefinite loss matrices whose nullspaces are positive lines. Suppose each child has a positive row law $p_i$ with $M_i^\top p_i=\mathbf1$. On receiving $(i,y)$, sample the row index $j$ by $R_B(i,\cdot)$. If $j=i$ use the child's swap at $y$, otherwise draw from $p_j$. For a vector $w$ let $w_i$ be its unnormalized restriction to child $i$ and $a_i=\mathbf1^\top w_i$. The new swap satisfies
\[
 w^\top H w=a^\top H_B a+
                  \sum_i (R_B)_{ii}\, w_i^\top H_i w_i .
 \tag{5.11}
\]
Its nullspace is the line generated by distributing the positive base nullvector according to the normalized child nullvectors.

*Proof.* In (5.10) both row and column sums of $M$ equal $l$. The diagonal of $R$ is $1/l$ and $q-M_{xy}=0$ on arcs. Multiplication gives $J_0-RM=(M^\top M-l J_0)/(l(q-1))$, which is the asserted Gram matrix. The kernel follows by invertibility and $M\mathbf1=l\mathbf1$.

In the composition, predecessor avoidance is checked at the first differing index, or in the child if the indices agree. The diagonal probabilities multiply. For a signal from $i$ and selected row block $j$, the external part of the cost is $q(A_B a)_j$. The internal part for $j\ne i$ is $p_j^\top M_j w_j=a_j$. For $j=i$ its contribution after summing the signal inside $i$ is $(R_B)_{ii} w_i^\top R_i M_i w_i$. The corresponding base contribution would be $(R_B)_{ii} a_i^2$. Their difference proves (5.11), even on real vectors. Each term is nonnegative and each diagonal multiplier is positive, giving the nullspace formula. $\square$

In (5.10) distinct columns of $M$ can have negative centered inner product. Indeed the centered columns sum to zero and each has positive squared norm, so there must be a negative cross term. Thus the pairwise entry test really fails for this swap. For $w=e_i$ the variance bound in (5.10) is attained as an *expected* saving. No fixed law could realize that same strictly curved cost function for all $w$.

**Lemma 5.4 (additional reports and deletions).** Start with a swap on $X$ as in Proposition 5.3, writing its internal matrix as $M_0$. For each exterior label $y$ find $\tau(y)\in X$ such that every internal predecessor of $y$ points to $\tau(y)$. Fix each label of $X$ under $\tau$. Allow arbitrary deletion of internal arcs after choosing this comparison. With $P_{yi}=[\tau(y)=i]$ use $R[:,X]=P R_0$ and no exterior rows as outputs. Then
\[
 F=M_0P^\top-M[X,V]\ge0,\qquad
 H=P H_0 P^\top+\operatorname{sym}(P R_0 F) .
 \tag{5.12}
\]
These are certificates (5.7). If the internal nullvector gives score one on all original internal rows, losing even one internal arc forces strict inequality.

*Proof.* Predecessor avoidance follows from the comparison and the fact that deletion removes forbidden outputs. For an exterior label $F_{\tau(y),y}=1$ because the comparison rules out an arc from $\tau(y)$ to $y$. Thus $(P R_0 F)_{yy}\ge (R_0)_{\tau(y),\tau(y)}>0$ there. Expand (5.6), using $P J_0 P^\top=J_0$ with the appropriate dimensions. This gives the claimed decomposition with $S[X,X]=H_0$. Losing an internal arc lowers the score of its tail against the positive nullvector, which violates (5.8). $\square$

The two constructions use distinct information. The learner in (5.1) sees only $MU$ before choosing a distribution. A swap is allowed to depend on the observed label, but is forbidden to choose any of its attackers. The next section quantifies the difference.

## 6. A sharp rate count on strong prime graphs

### 6.1. A family with adjustable degrees

Fix $b\ge1$, $h=qb+1$, $3\le m\le h$, and $d\ge h$. Assign an index $j_i\in\{0,\ldots,m-1\}$ to each $i\in\mathbb Z_h$, using every index. Put
\[
 n_j=q(d+j)+1,\quad s=n_0,\quad t=n_{m-1},\quad
 X=I(h,b)[X_i],\quad X_i=I(n_{j_i},d+j_i).
 \tag{6.1}
\]
Thus $n_j$ refers to a size class, while $X_i$ is an individual cell. Write $L_i=\sum_{a=1}^b n_{j_{i+a}}$, $R_*=h+1$, $D_*=d+bt+R_*$. Use either choice of the integer $r_i$,
\[
 \begin{aligned}
 \mathcal A:\quad r_i&=R_*+bt-L_i,\\
 \mathcal B:\quad r_i&=R_*+bt-L_i+m-1-j_i .
 \end{aligned}
 \tag{6.2}
\]
For every $x\in X_i$ attach $r_i$ new vertices $z(x,l)$ with $1\le l\le r_i$. Their union in cell $i$ is $Z_i$, and $Z=\bigcup_i Z_i$. Order each $Z_i$ lexicographically by the cyclic labels starting at zero and then by $l$. In addition to the arcs of $X$ use exactly these arcs.

* The sole core predecessor of $z(x,l)$ is $x$.
* Its core exits are the next $d+j_i+1$ positions after $x$ inside $X_i$ and all vertices of $X_{i+a}$ for $1\le a\le b$.
* Its exterior exits are all vertices of $Z_{i+a}$ for $1\le a\le b$, **except** the $l$-th vertex of $Z_{i+1}$, counting from one.

The omission distinguishes reports of the same parent. It is well defined since
$r_i\le R_*+bq(m-1)+m-1\le h^2+1<R_*s\le |Z_{i+1}|$.
This construction varies the numbers of actions above each core vertex while preserving a fixed internal game. In contrast to the single added actions of [Pillar 66, §8](../astra_datg66_directed_symplectic_poisson_momentum_polytopes_allq/report.md), there are large interacting sets of reports. Their outgoing joins and the specified omissions will be used in both the degree calculation and the proof of primality.

**Theorem 6.1 (geometry and equilibrium).** Both families are strong, prime, nonnormal, irregular in both directions and have girth $q+1$. Their unique minimizing and maximizing laws agree and are
\[
 u_x=\frac1{h n_{j_i}}\quad (x\in X_i),\qquad u_z=0\quad(z\in Z),
 \qquad v_q=1 .
 \tag{6.3}
\]
Both pass the swap test. The exact minimum number of rates for (5.3) on $\mathcal A$ is $\lceil m/2\rceil$. On $\mathcal B$ even arbitrary mixtures of strategies depending only on a vertex's outdegree cannot certify one.

*Proof of the graph assertions.* Every vertex has paths in both directions to the strong core. Crossing cells requires positive advance at least $h$ in steps of at most $b$ after stationary steps are removed. Inside a cell every passage through an exterior vertex on a closed walk goes from its parent to a core vertex at positive displacement at most $d+j_i+1\le2(d+j_i)$ in two steps. Thus a walk of at most $q$ steps cannot close there either. Internal tight intervals witness the girth.

The core outdegrees in $\mathcal A$ and $\mathcal B$ are respectively $D_*+j_i$ and $D_*+m-1$. Every exterior vertex has outdegree at least
\[
 d+1+bs+bR_*s-1=d+(1+R_*)bs>D_*+2(d+m).
 \tag{6.4}
\]
Indeed $t<2s$, so it suffices that $(R_*-1)bs>R_*+2(d+m)$, which follows from $h\ge3,\ d\ge h,\ s\ge2d+1$ and $R_*=h+1$. In a given $Z_{i+1}$ the first vertex loses an incoming edge from one report per parent in $X_i$, whereas the last loses none. All other incoming counts agree, proving indegree irregularity. The cut $X,Z$ has $|Z|$ arcs one way and strictly more back. Some vertex therefore has unequal degrees, which give distinct diagonal entries of $AA^\top$ and $A^\top A$.

An interval $I(qe+1,e)$ is prime. A proper nonempty module has an outside predecessor by strength, so it lies in a window of $e$ consecutive positions. Lift the window to the integers. If $x$ is its first module point, $x-e$ is outside and hits only $x$ among the module points since $2e<qe+1$. For a module in the enlarged graph its core intersection is a module of $X$. The indices of the cells it meets in the core form a base module by testing missed cells. If all cells are met, no core point can be missing, since that point sends to the next cell and receives from the preceding one. The entire core then forces all exterior vertices by their nonuniform relation to the core. If just one cell is met the intersection is a singleton or that cell, by interval primality. No exterior vertex can join this intersection, since all points of the preceding core cell point to the intersection whereas an exterior vertex has just one core predecessor. A whole cell alone is split by its private reports. Finally a module entirely in $Z$ must have a common parent. Two different labels there have different omissions in the next exterior cell, outside that parent group. This rules out every proper nonsingleton module.

*Proof of the value and the swap test.* Each core cell has mass $1/h$ in (6.3). Internal multiplication gives $1/h$ in each direction and the joins give $qb/h$, so every core score and load is one. For $z=z(x,l)$, $x\in X_i$, write $e=d+j_i$. Then
\[
 (Mu)_z=1+\frac{q-1}{h n_{j_i}},\qquad
 (M^\top u)_z=\frac{q}{h n_{j_i}}<1 .
 \tag{6.5}
\]
The strict inequalities force both optimal supports inside $X$, and equalization against (6.3) there gives uniqueness by (1.2). To construct (5.7), use (5.10) on the base and children, compose by (5.11), and take $\tau(z)$ to be the immediate successor of its parent within $X_i$. Lemma 5.4 applies since that parent is the only internal predecessor. Its equality test is exactly (6.5) together with the internal scores.

*Proof of the sharp number of rates.* Write $f_j=1/n_j$. The values of the law on the core of $\mathcal A$ must be proportional to $f_j$ at the successive degrees $D_*+j$. Put
\[
 \begin{split}
 c&=f_{m-2}-f_{m-1},\qquad
 T=D_*+m-1+f_{m-1}/c=D_*+m-1+n_{m-2}/q,\\
 c_j&=f_{j-1}-2f_j+f_{j+1}>0\quad(1\le j\le m-2),\\
 f(k)&=c(T-k)_++\sum_{j=1}^{m-2} c_j(D_*+j-k)_+ .
 \end{split}
 \tag{6.6}
\]
Strict convexity follows directly from $f_j-f_{j+1}=q/(n_j n_{j+1})$. The first hinge gives the last two values. The remaining jumps in slope give exactly the prescribed second differences, hence all the earlier values. By (6.4) every exterior value is zero. Normalization therefore gives (6.3).

For consecutive interior knots $a,a+1$, replace their two hinges of coefficients $c',c''$ by a single hinge of coefficient $c'+c''$ at $a+c''/(c'+c'')$. The functions agree at every integer, because every integer lies weakly to the left of both knots or weakly to their right. Pair the interior knots consecutively, leaving at most one unpaired. This uses $1+\lceil(m-2)/2\rceil=\lceil m/2\rceil$ rates by (5.5). Conversely a successful combination must give (6.3) by uniqueness. The unchanged uniform strategy cannot occur with positive probability because exterior coordinates are zero. One hinge must be strictly beyond the last core degree. It contributes no second differences at interior core degrees. Each other hinge can contribute nonzero second differences at at most two adjacent interior degrees. All $m-2$ differences are positive, proving the matching lower bound. For $\mathcal B$ the core degrees coincide and (6.3) takes different values on them. No outdegree-only rule can produce it. $\square$

The rate count is unbounded at each fixed $q$ by increasing $b$ and using $m=h$. Even allowing an arbitrary distribution of rates with fewer distinct support points cannot improve the count. The argument concerns the specified one-observation procedure, and gives no such limitation on algorithms making further observations.

### 6.2. Simultaneous exclusions

**Theorem 6.2 (strict separation from earlier sufficient tests).** Neither family in Theorem 6.1 is certified by any of the following tests on the displayed graph.

1. The shortest-cycle strategy or the bounds (25), (27), (28) of Pillar 55, including arbitrary choices of the single sets and masses in those bounds. The independent blow-up hypothesis of its §7.4 fails as well.
2. The binary level-1 predecessor-space criterion (15)–(16) of Pillar 52 with any admissible positive coefficients.
3. The local scaling lower bound $L_-\ge1$ of Pillar 28, (16).

They fail the perfect level-1 homomorphism test to any directed cycle of length greater than $q$. They also admit no ordinary directed homomorphism to a tight interval. In particular the deterministic version of the inverse-column transfer of Pillar 52 to such a target is unavailable.

*Proof.* For any sufficient test producing a probability of load at most one, (6.3) forces its law exactly. The support $X$ contains triangles in its underlying undirected graph and has more than $q+1$ vertices. A shortest-cycle law, a law on an independent set and a law on two independent sets therefore all fail. This excludes Pillar 55's cycle test, the height-one return test and (28), respectively. At height at least two the return test requires acyclic forward balls of radius at least one at its roots. Every vertex here sees a full next core cell in its first ball. That cell contains a directed cycle, excluding all such roots.

For (25), let $f$ be a fractional kernel of mass $T_f$, so every undirected clique has $f$-mass at most one, and let $b_y$ be the cost of a fractional clique cover of $I(y)$. The conclusion at budget one would require
\[
 f_y+q b_y(1-f_y)\le T_f\quad\text{for all }y .
 \tag{6.7}
\]
Indeed these are the upper bounds being tested, and covering the incoming vertices and adjoining $y$ bounds the loads of $f/T_f$ by their normalized values. Hence $f=T_f u$. A window of $e+1$ core points of $X_i$ is a clique, giving $T_f\le h n_{j_i}/(e+1)<hq$ and $f_y\le1/(e+1)$ there. For a core vertex $y$ in this cell, $Z_{i-1}$ is independent and lies in $I(y)$. Thus $b_y\ge |Z_{i-1}|\ge s$ by summing the covering inequalities on that set. The left side of (6.7) is at least $qs d/(d+1)>qh$, since $d\ge h$ and $s=qd+1$. This contradicts the upper bound. The proof did not need the absorption inequalities.

The independent blow-up condition would require order at least $(q+1)$ times minimum outdegree for **every** choice of positive independent multiplicities. In (6.3) the open exit mass at $x\in X$ is $(1-u_x)/q>1/(q+1)$ since $u_x<1/(q+1)$. At exterior vertices it exceeds $1/q$. Mix in a sufficiently small positive rational fraction of the uniform law, preserving all strict inequalities by finiteness. Clear denominators and use those multiplicities. The outdegree at each clone is the old open exit mass times the new order, violating the condition.

For Pillar 52 use its unit vector $a$, yes vectors $x_i,f_y$, constants $D_0,k_0$ and positive coefficients $c_i$. Its requirements include $\|x_i\|^2=1/D_0$, $\|f_y\|^2\le k_0/D_0$, $\sum c_i x_i=a$, nonnegative answer inner products and $\langle x_i,a-f_y\rangle=0$ for $i\in I(y)\cup\{y\}$. A yes vector has inner product with $a$ equal to its squared norm, by orthogonality to its no vector. Pairing the identity with $a$ and $f_y$ gives $\sum c_i=D_0$ and $\sum_{i\in I(y)\cup\{y\}}c_i\le k_0$. Thus (16) at budget one supplies the **everywhere positive** law $c_i/D_0$ with loads at most $(qk_0-(q-1)\min_i c_i)/D_0\le1$. This contradicts (6.3).

Likewise for a doubly stochastic scaling $\operatorname{diag}(a) M\operatorname{diag}(b')$ with positive factors, let $z_i=a_i\min_{j:M_{ij}>0} b'_j$. By the column sums $M^\top z\le\mathbf1$. The criterion is $L_-=\sum z_i\ge1$, again giving an everywhere positive law. For a perfect level-1 map to a cycle of length $L>q$, the vectors $x_{i,a}$ for different answers at $i$ are orthogonal and sum to the same unit vector. On $i\to j$ every inner product across these two questions is zero unless the second answer is the cyclic successor of the first. Pairing with the unit vector on either side therefore gives
\[
 \|x_{i,a}\|^2=\langle x_{i,a},x_{j,a+1}\rangle=\|x_{j,a+1}\|^2 .
 \tag{6.8}
\]
The two vectors are equal. Inside a core cell of width $e$ there are walks from the same start back to itself of lengths $q+1$ and $q+2$. Use $q$ jumps of $e$ and a unit step, then split one jump into steps $1,e-1$. The answer vectors there are invariant under shifts by both lengths, hence by one, contradicting orthogonality and unit sum.

Finally the open successors of a point of a tight interval induce an acyclic graph, as their order in the forward window is strictly increasing on arcs. The image of a cycle inside an open neighborhood would be a positive closed walk there. This is impossible. $\square$

The last assertion about general intervals concerns ordinary homomorphisms. The level-1 impossibility just proved uses cycle targets. The theorem does not exclude all quantum transfers, arbitrary mixtures of bounds that separately exceed one, or applying earlier tests to auxiliary graphs. In particular the identity transfer with the optimal law already supplied would be circular as a separation benchmark.

## 7. Identical strategic data and distinct values

The following experiment hides entire sets of directed steps. The observer knows the labelled strategies, including the off-equilibrium learning data specified below, but does not receive the original adjacency matrix or the numerical payoff of the girth game at its saddle.

Fix $r\ge1$. Use
\[
 g=q+1,\qquad d=rg+1,\qquad l=qd+1=g(qr+1),\qquad
 T\subseteq\{1,\ldots,r\}.
 \tag{7.1}
\]
On $l$ core vertices $c_i$ and $l$ exterior vertices $z_i$ with cyclic indices form $D_T$ with exactly the following exits,
\[
 \begin{aligned}
 O(c_i)&=\{c_{i+a}:1\le a\le d,\ a\notin g T\}\cup\{z_{i+1}\},\\
 O(z_i)&=\{c_i,c_{i+1},\ldots,c_{i+d+1}\}.
 \end{aligned}
 \tag{7.2}
\]
Here $gT=\{ga:a\in T\}$. The sets of all core and exterior vertices will be denoted by $C$ and $Z$.

**Theorem 7.1 (support and learning blindness).** The graphs $D_T$ are strong, prime, irregular, nonnormal and have girth $g$. For different cardinalities of $T$ they are neither isomorphic nor opposite. All of the following observations are identical as $T$ varies.

* In the girth game the entire sets of optimal strategies, the CE polytope, the marginals of every CCE and the dimension of the CCE polytope.
* In the symmetric skew game with payoffs $K_{xy},K_{yx}$, the entire labelled Nash, CE and CCE sets, including the deviation gains of every map on every equilibrium law.
* In that skew game, simultaneous replicator, MWU, entropic FTRL, mirror-prox and OMD trajectories, including their full action payoffs and all expected swap regrets, from any common initialization constant on the classes of indices modulo $k=\gcd(l,2g)$ separately on $C,Z$.

Nonetheless
\[
 v_q(D_T)=\frac{1+q(d-|T|)}{l}=1-\frac{q|T|}{l}.
 \tag{7.3}
\]
Thus $T=\varnothing$ and $T=\{1\}$ separate equality from strictness for every cutoff. The learning assertion holds on a positive-dimensional set of **nonstationary** interior trajectories as well.

*Proof of the graphs and the girth game.* Project to the cyclic index. Every passage through an exterior vertex advances between $1$ and $d+2\le2d$ in two steps. A closed walk may be started in the core, and its total advance is positive and at most $d$ times its length. It must advance at least $l$. Steps $1,d$ remain, so the core is strong and closes in $q+1$ steps. The exterior incidences give strength, and each exterior vertex has indegree one and outdegree $d+2$. At a core vertex the indegree is $2d+2-|T|$ and outdegree $d+1-|T|$. Thus neither degree is constant. The unequal in- and outdegrees at an exterior vertex preclude normality. The total number of arcs decreases by $l$ per removed step, separating orders of deletion even up to reversal.

The core remains prime by the interval window proof in §6. The window of possible successors still has length $d$, and the distinguishing step $d$ is retained. If a module meets the entire core it must contain all exterior vertices by their mixed incidence with the core. If it meets one core point and an exterior point, the former has $d-|T|>1$ core predecessors versus one for the latter, impossible when testing the other core points. Two exterior points have distinct core predecessors. These are all cases.

Give each core vertex mass $1/l$ and each exterior vertex zero in both roles. On the core the score and load are (7.3). An exterior vertex has score $q(d+2)/l$ and load $q/l$, strictly bracketing the value. Thus both optimal laws are unique by (1.2) on the core. All CCE are confined to $C\times C$ by (3.4). Proposition 3.1 applied there gives dimension $(l-1)^2-1$ and a unique CE, the product, which remains CE against the exterior deviations. We make no assertion that the hyperplanes cutting out the girth-game CCE are identical.

*Proof of the skew equilibrium assertions.* Let $U_Z$ be uniform on $Z$. Against this law every core action earns $-(d+1)/l$ and every exterior action earns zero. It follows that the skew value is zero and every optimal law lives on $Z$. A probability $a$ on $Z$ is optimal exactly when
\[
 a_{i+1}\le \sum_{j=0}^{d+1} a_{i-j}\qquad(i\in\mathbb Z_l).
 \tag{7.4}
\]
Indeed the difference of these sides is the payoff of $c_i$ against $a$. All exterior actions tie. Consequently all Nash laws are independent pairs of laws satisfying (7.4). All CCE are arbitrary couplings of such marginals since the realized payoff vanishes there. For CE impose (7.4) also on every positive-probability conditional opponent law, which is necessary and sufficient by the same payoff calculation. All unilateral changes of action against a law on $Z\times Z$ see only entries incident with $Z$, identical in the entire family.

*Proof of learning blindness.* A change in $Kx$ from removing one step $ag$ has coordinates $x_{c_{i-ag}}-x_{c_{i+ag}}$ at core vertices and zero elsewhere. For every $a$ this vanishes on the stated subspace since $k\mid2g$. Translation by $k$ is a symmetry of each graph, so identical scores there give identical updated probabilities after normalization and identical vector fields. Induction, or uniqueness for the differential equation, proves the trajectory claims, including all intermediate predictors. For a mixed action $x$ against $y$ the expected gain from a switch $\phi$ is $\sum_i x_i((Ky)_{\phi(i)}-(Ky)_i)$. Thus every gain and its cumulative sum agree, including in the two-population version. At uniform play the scores on $C,Z$ are respectively $-(d+1)/(2l),(d+1)/(2l)$, independent of $T$. They yield a nonzero vector field and a nontrivial first exponential step, persisting on a relative neighborhood.

There is an exact maximality statement for one observation. With arbitrary exterior coordinates, equality of the entire skew payoff vectors across this family holds if and only if $x_{c_i}=x_{c_{i+2g}}$ for every $i$. The single deletion of step $g$ forces precisely these equalities, which imply the others. The condition is equivalent to period $k$ by the cyclic subgroup generated by $2g$. Observing all differences of payoffs suffices for the same statement, since the exterior difference is zero. $\square$

### 7.1. One missing deviation

**Theorem 7.2 (sharp recovery).** In the experiment of Theorem 7.1, with $q,r$ and the labels known, a single additional scalar strategic observation recovers the value. Among binary observations the sharp worst-case number is $\lceil\log_2(r+1)\rceil$ when comparisons with specified rational thresholds are allowed.

*Proof.* Play against the probability uniform on $c_g,c_{2g},\ldots,c_{rg}$. Record the signed gain $G_0$ of changing from $z_0$ to $c_0$ in the skew game. The former earns one. None of the sampled vertices can point to $c_0$, since their forward displacements from zero are positive and at most $d$ and $l>2d$. The latter earns $1-|T|/r$. Thus
\[
                 G_0=-|T|/r,\qquad v_q=1+(qr/l)G_0 .
 \tag{7.5}
\]
Zero extra observations fail by Theorem 7.1. There are $r+1$ different answers with the same old data. A binary decision tree of depth $b'$ has at most $2^{b'}$ leaves. Conversely bisect the remaining ordered list of possible gains by rational thresholds to attain this bound. For just the equality decision one comparison suffices and is necessary. $\square$

For general labelled graphs there is also a one-profile recovery rule if arbitrary precision and the full vector of gains are allowed. Index the vertices from zero and let $b_i=3^i/\sum_j3^j$. Against $b$ the vector of gains of changing the mixture $b$ to each pure action is $Kb$, since $b^\top Kb=0$. Multiply by the denominator and read each row as balanced ternary digits in $\{-1,0,1\}$. The least residue modulo three fixes the lowest digit uniquely, and subtraction and division give the rest. Orientation recovers $A$ from the positive digits. One can then solve (1.1) exactly by enumerating vertices of the rational strategy polytope with a value coordinate bounded between zero and $q$. This rule uses many bits. The scalar and bit optimality of (7.5) concerns only the much smaller experiment explicitly specified above.

## 8. Scope of the verification

The universal claims in §§1–7 follow from the arguments there. The [standalone verifier](verify_astra_datg73.py) is a separate finite check, with only the Python standard library. From the repository root run

```bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg73_directed_algorithmic_game_theory_cce_regret_mechanism_allq/verify_astra_datg73.py
```

All arithmetic on tested quantities uses integers or rational fractions. Exponential updates use a rational base with integral exponents. The divergence identity is checked after clearing denominators in the logarithms and exponentiating. The program neither integrates differential equations numerically nor uses approximate eigenvalues or optimization tolerances.

| Section | Finite checks |
| --- | --- |
| 2 | For $2\le q\le7$, tight widths 1 through 4, determinant cofactors, skew nullity, two conditional clocks, exact exponential updates on cycles, binary-sign moments, the sink gap, and both layer words of length $2(q+1)$. The layer checks include inverse columns on the character spaces and the squared linearized factors for two of the update rules. |
| 3 | For $2\le q\le9$, widths $1,2,3,5,9$, optimal interval laws, coarse and swap gains, and selected ranks of tight constraints. The tests include the nonconstant optimal blocks at $(q,d)=(7,9)$. Cycle traces, prices and the substitution count are computed separately. For $q\le5$ a dependent three-player law is checked by comparing direct switches to the block formulas. |
| 4 | For $2\le q\le11$, minimum costs through the first forbidden incentive cycle, greatest payments at the one-arc threshold, and all-report comparisons for the service allocation. Products of depth two are tested through $q=5$ and depth three through $q=3$. All subsets and binary profiles are checked on four small intervals at three high-value probabilities, including a zero virtual value. |
| 5–6 | The rate construction is evaluated for $2\le q\le12$, $1\le b\le7$, $d=h$ and $m$ in $\{3,h-1,h\}$ when admissible. Both full graphs are constructed at $(q,b,m)=(2,1,3),(3,1,4),(2,2,5)$, of orders 193, 216, 744, 834, 1145 and 1275. The program checks the saddle, curvature weights, actual FTRL optimality conditions, Gram and substitution identities entry by entry, exterior comparisons, a perturbed-law estimate and the witnesses for the exclusions. |
| 7 | For $2\le q\le7$, $1\le r\le3$, all 84 labelled instances. The tests include the payoff columns relevant to skew equilibria, the action of the skew matrix on a basis of the common input subspace, small-instance kernel ranks, the scalar recovery formula and balanced ternary reconstruction for $r=1$. |

For all graphs fully constructed in §§6–7 the program checks strong connectivity in both directions, tests the diagonal of each Boolean adjacency power through $q+1$, compares degrees and independently checks primality. To explain the last check, fix vertex 0. For every $i\ne0$, start with the pair $0,i$ and add any vertex distinguishing 0 from a current member. Every module containing the pair contains each forced addition. The program verifies that every such closure fills the graph. For modules avoiding 0, partition the other vertices, initially in a single block. Split a block by an incoming or outgoing relation to any vertex outside that block whenever possible. No module contained in the block can be split since the splitter is external to it. Ending in singletons excludes the remaining modules.

## 9. Conclusions

The determinant gives a frequency product and a denominator for strict support gaps. Neither role makes it a sufficient statistic for learning speed. At fixed cutoff even the number of learning rates needed to certify one can grow without bound. In contrast, an independent sample permits an action-dependent deviation with an exact variance decomposition and a direct conversion from near-optimal column play to a row guarantee. The exclusion of short returns enters the strategic theory in two different ways. It identifies the first possible welfare collapse in the ring interaction and it leaves open the first possible obstruction to prices. In the latter setting no short-cycle test alone suffices.

Theorems 5.1 and 5.2 are sufficient conditions. Theorem 6.1 proves their scope on explicit prime families, and Theorem 6.2 separates them from specified earlier tests. Theorem 7.2 gives the sharp additional information for a specified observation model. No construction here supplies either certificate on every $\mathrm{QFree}(q)$ graph. **Unrestricted weighted CH and the universal literal assertion are not proved here.** The finite checks are reproducible arithmetic evidence for the examples. The work makes no claim of Lean verification or of priority across the literature.

