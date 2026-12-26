# Directed control and the cost of a weighted girth certificate

**Pure DATG · Pillar 82 · Every integer \(q\ge2\)**

## Abstract

How much freedom to choose a minimizing row law is needed in the weighted girth game? We impose two restrictions. First, the law must be stationary for a controlled arc walk with bounded relative entropy rate. Second, it must be the law at a stopping time of the uncontrolled walk, started uniformly, by the last guaranteed return-free time. The first price is a supremum of logarithmic spectral deficits. The second test is a finite obstacle problem. Both have sharp equality tests. On four infinite families with the same tight interior the entropy price is exactly \(\log(1+r/d)\), while a single extra transition at each exterior site can make every finite stopping horizon fail. The graphs are strong, prime, irregular in both directions and nonnormal.

We develop the control equations behind these prices, including singular risk limits, heterogeneous composition, turnpikes with periodic corrections, and the continuum limit for a directed interval. A score-coupled population game exhibits symmetry breaking and oscillation. Even a nonconstant risk curve and the full sequence of value profiles for a specified observation class can hide arbitrarily many weighted values. We give sharp recovery bounds under explicit observation models.

**Scope.** Neither sufficient criterion holds on all free graphs. The unrestricted channel and optimized bridge games already detect weighted CH exactly, so strict separation from those equivalences would be a contradiction. We separate specific sufficient estimates below. We claim neither unrestricted CH nor a classification of arbitrary nonlinear population dynamics. Novelty here concerns the two restricted tests, their prices and the constructions in this program.

## 1. Conventions and the score game

Let \(D\) be a nonempty finite simple digraph, \(A_{ij}=[i\to j]\), \(O(i)\) its successor set, \(I(j)\) its predecessor set, \(n=|D|\), \(d_i=|O(i)|\), and \(\Delta\) the simplex. Laws are columns except when written on the left of a kernel as rows. Put \(U=\mathbf1/n\). The condition \(\mathrm{QFree}(q)\) excludes positive closed walks of length at most \(q\), equivalently cycles of those lengths by taking a shortest closed subwalk. In particular the graph is oriented. Under *any* adapted arc controls the first \(q+1\) successive sites are distinct. A repetition would give a forbidden closed segment. Even products of different supported stochastic matrices have zero diagonal in lengths \(1,\ldots,q\).

Define
\[
 M=I+qA,\qquad r(w)=Mw,\qquad
 v=v_q(D)=\max_{w\in\Delta}\min_i r_i(w)
          =\min_{p\in\Delta}\max_j(M^\top p)_j.                    \tag{1}
\]
Weighted CH means \(v\le1\). Taking \(w=U\) gives \(1+q\delta^+\le n\). A sink certifies the weighted assertion by taking the point mass there. At a sink finite control ends with the specified boundary payoff. Conservative walks assume nonempty successor sets. Irreducibility statements assume strength and at least two vertices. No holding arcs are inserted.

The minimax fact in (1) holds with \(p\) restricted to **any nonempty compact convex set** of laws, replacing the inner minimum on the left by the minimum pairing over that set. Indeed let \(C\) be its image under \(M^\top\) and \(a=\min_{x\in C}\max_j x_j\). For \(b<a\) take a closest pair \(x\in C,\ y\in(-\infty,b]^n\), which exists by compactness and coordinatewise projection. The nonzero vector \(x-y\ge0\) is supported where \(y_j=b\). Differentiating squared distance along each segment out of \(x\) in \(C\) gives \((x-y)\cdot(z-x)\ge0\) for \(z\in C\). Normalize \(x-y\) to a law. Its pairing with every \(z\) is at least \(b\). Pass to a subsequence as \(b\uparrow a\). The opposite inequality follows by pairing any two choices. We also use this closest-pair proof of strict separation for a point and a closed convex set.

**Interfaces.** For dynamic programming see [Fleming and Rishel](https://link.springer.com/book/10.1007/978-1-4612-6380-7). The finite exponential transform here is the relative-entropy control identity as in [Todorov](https://papers.nips.cc/paper_files/paper/2006/hash/d806ca13ca3449af72a1ea5aedbed26a-Abstract.html). For population games see [Lasry and Lions](https://doi.org/10.1007/s11537-007-0657-8) and [Discrete mean field games](https://arxiv.org/abs/0903.1620). These references give context. All arguments needed here are supplied below.

The comparisons with [21](../astra_datg21_channel_entropy_renyi_information_allq/report.md), [28](../astra_datg28_directed_optimal_transport_sinkhorn_schrodinger_allq/report.md) and [29](../astra_datg29_directed_markov_semigroups_bakry_emery_mlsi_allq/report.md) depend on exact channel quantifiers. Our change of law lives on the finite graph, with no boundary lift as in [63](../astra_datg63_directed_random_walks_martin_poisson_boundaries_allq/report.md). The population moves on arcs, distinct from strategy updates in [73](../astra_datg73_directed_algorithmic_game_theory_cce_regret_mechanism_allq/report.md). Relative to [78, §§6–8](../astra_datg78_directed_variational_gamma_convergence_free_boundary_allq/report.md), the new obstacle is an adapted exercise decision with a clock. Its feasible laws retain a transport constraint. The static coincidence conditions of that game reappear as (33), with the additional dynamical equalities (29) or (32).

## 2. Bellman equations on directed support

### 2.1. Comparison and verification

Let \(K_{ij}=A_{ij}/d_i\), or use a reference kernel positive exactly on the arcs where stated. A control \(P\prec A\) may put zero on allowed arcs. For a state cost or reward \(r\), usually \(Mw\), set
\[
 L_\theta f(i)=\theta^{-1}\log\sum_j K_{ij}e^{\theta f_j},
 \quad L_0 f=Kf,\quad L_{-\infty} f(i)=\min_{j\in O(i)} f_j,\quad
 L_{+\infty} f(i)=\max_{j\in O(i)}f_j,\qquad T_r f=r+L_\theta f . \tag{2}
\]
For finite nonzero \(\theta\),
\[
 L_\theta f(i)=\operatorname{ext}_{a\in\Delta(O(i))}
 \{a\cdot f-\theta^{-1}D(a\Vert K_i)\},\qquad
 a^*_j=\frac{K_{ij}e^{\theta f_j}}{\sum_k K_{ik}e^{\theta f_k}}.    \tag{3}
\]
Here \(\operatorname{ext}\) is maximum for positive \(\theta\), minimum for negative \(\theta\), and \(D(a\Vert b)=\sum_{a_j>0}a_j\log(a_j/b_j)\) with infinite cost outside support. Subtract the objective from \(L_\theta f(i)\) to get \(D(a\Vert a^*)/\theta\). Nonnegativity and strictness of KL follow by summing \(\log t\le t-1\) on the positive coordinates of \(a\), with equality only at one. Hard controls optimize a linear average, so are supported on extremizers. The minimizing soft problem uses positive penalty \(\tau D\) for \(\theta=-1/\tau\). At zero there is only passive evaluation.

For terminal \(f\), \(u_N=f,\ u_t=T_{r_t}u_{t+1}\) works for time-dependent frozen populations and history-dependent randomized controls. Condition on a history, apply (3) to its conditional row and induct backwards. Using the optimizing rows attains the bound. Replacing the continuation by \(\beta u_{t+1}\), \(0<\beta<1\), discounts future stage objectives, including future entropy charges. For constant \(r\) the discounted and additive equations are
\[
 u_\beta=r+L_\theta(\beta u_\beta),\qquad
 \lambda+h=r+L_\theta h.                                         \tag{4}
\]
Discounting the path reward inside a single exponential would instead change the risk parameter with time.

Each \(L_\theta\) preserves order and commutes with constant addition. Bounding a difference by its two extremes proves sup-norm nonexpansion. Backward subsolutions with smaller costs and terminal data lie below supersolutions by induction. For the discounted equation a positive maximum difference is at most \(\beta\) times itself. Iteration converges since successive differences are bounded by a geometric sequence. A residual of size \(\epsilon\) costs at most \(\epsilon/(1-\beta)\) in value. Bounded objectives justify passage to infinite horizon by geometric tails.

In the discrete viscosity convention, test a subsolution by any majorant on its successor stencil touching its value at the current site and require \(u_i\le r_i+L_\theta(\beta\phi)(i)\) there. Use the next time slice for the finite problem, and add \(\lambda\) on the left with \(\beta=1\) for the ergodic problem. Supersolutions use minorants and the reverse inequality. These tests are equivalent to the pointwise inequalities by order preservation and testing with the function itself. A purely local extremum in the discrete topology would discard the stencil. Ergodic comparison gives
\[
 \min_i(T_r b-b)_i\le\lambda\le\max_i(T_r b-b)_i                 \tag{5}
\]
for every \(b\) if an eigenpair exists. Iterate the inequalities and \(T_r^Nh=N\lambda+h\), use nonexpansion and divide by \(N\). This proves uniqueness of the constant without assuming uniqueness of the hard bias.

### 2.2. Exponential transform and the stationary variational principle

For finite nonzero \(\theta\) put \(B_\theta=\operatorname{diag}(e^{\theta r})K\). Exponentiating (2) gives
\[
 e^{\theta T_r^N f}=B_\theta^N e^{\theta f},\qquad
 T_r^N f(i)=\theta^{-1}\log\mathbb E_i^K
 \exp\!\left(\theta\big[\textstyle\sum_{t<N}r(X_t)+f(X_N)\big]\right).
                                                                    \tag{6}
\]
Products in time order replace the power for varying costs. This is the logarithmic Cole–Hopf duality in the Fleming–Rishel dynamic programming framework. Allowing the controller to select deterministic paths before applying risk evaluation at no control cost would simply give the hard optimum by monotonicity.

We give the linear argument needed here. For an irreducible nonnegative matrix \(B\) with no zero row, minimize \(\max_i(Bz)_i/z_i\) over positive vectors of sum one. A minimizing sequence with bounded ratios has a subsequential limit with \(Bz\le c z\). A zero coordinate would propagate along every arc, so the limit is positive. Write \(\rho\) for the minimum. If any inequality were strict, applying \((I+B)^{n-1}\), strictly positive by simple paths, to the slack and to the vector would lower the maximum ratio. Hence \(Bz=\rho z\). Taking a coordinate maximizing modulus relative to \(z\) of any complex eigenvector bounds its eigenvalue modulus by \(\rho\). The transpose has a positive eigenvector with the same eigenvalue by pairing. The quotient of two positive right eigenvectors is harmonic for \(B_{ij}z_j/(\rho z_i)\), hence constant by propagation of its maximum. This also proves uniqueness and positivity of the invariant probability of an irreducible kernel. Comparing \(\mathbf1\) with multiples of \(z\) gives the exponential growth rate of every row sum of \(B^k\), including in the periodic case.

On a strong graph the constant, bias and optimizing kernel are
\[
 \Lambda_r(\theta)=\frac{\log\rho(B_\theta)}{\theta},\qquad
 h=\theta^{-1}\log z,\qquad
 P^*_{ij}=\frac{(B_\theta)_{ij}z_j}{\rho z_i}.                     \tag{7}
\]
The bias is unique modulo constants. Write \(\mathcal F\) for nonnegative unit arc tables \(F\) with equal margins \(p\), and \(P_{ij}=F_{ij}/p_i\) on active rows. Then
\[
 J(F)=\sum_i p_iD(P_i\Vert K_i),\qquad
 \log\rho(B_\theta)=\max_{F\in\mathcal F}
       \{\theta p^\top r-J(F)\}.                                  \tag{8}
\]
Indeed the deficit is exactly \(\sum_i p_iD(P_i\Vert P_i^*)\), by cancellation of \(\log z\) against the two margins. Equality forces stationary support closed for \(P^*\), hence full support and its unique stationary table. The cost \(J\) is continuous, by expanding \(\sum F_{ij}\log F_{ij}-\sum p_i\log p_i-\sum F_{ij}\log K_{ij}\) on arcs with \(0\log0=0\). It is convex since conditional rows of a mixture are mixtures with weights proportional to row masses and \(x\log x\) is convex. It is bounded by \(\max_{i\to j}\log(1/K_{ij})\). Equations (3) and (4) also prove optimal long-run performance against all adapted controls by telescoping bounded biases, with error at most \(\operatorname{osc} h/N\) in the average for the optimizing policy.

### 2.3. Zero risk, extreme risk and accessibility

At zero set \(\Lambda_r(0)=\pi^\top r\), \(\pi\) the stationary law of \(K\). Solve \((I-K)h_0=r-\Lambda_r(0)\mathbf1\) with \(\pi^\top h_0=0\). The kernel consists of constants by the maximum argument, and the image is the centered hyperplane by dimension. With \(V_i=K_i h_0^2-(K_i h_0)^2\),
\[
 \Lambda_r(\theta)=\pi^\top r+\frac{\theta}{2}\pi^\top V+O(\theta^2).
                                                                    \tag{9}
\]
Taylor expansion on bounded vectors gives \(L_\theta b=Kb+\theta\operatorname{Var}_K(b)/2+O(\theta^2)\), with uniform remainder by bounded third derivatives of the log moment near zero. Take \(b=h_0+\theta k\) with \((I-K)k=(V-\mathbf1\pi^\top V)/2\), and use (5). The slope vanishes precisely when \(h_0\) is constant on each successor set, equivalently \(r_i-\pi^\top r=h_0(i)-h_0(j)\) on every arc. Then the entire curve is constant by telescoping.

A circulation decomposes into weighted uniform simple-cycle tables. Follow positive edges until a site repeats, subtract the smallest edge mass around the resulting simple cycle and repeat. Balance persists and the number of positive entries falls. The removed masses times cycle lengths sum to one. Write \(a_+,a_-\) for maximum and minimum cycle means of \(r\), and \(J_\pm\) for the least \(J\) on the corresponding extremal faces. Then
\[
 \Lambda_r(\theta)=a_\pm-J_\pm/\theta+o(1/|\theta|)
                  \qquad(\theta\to\pm\infty).                       \tag{10}
\]
For positive \(\theta\) the loss \(\theta a_+-\log\rho\) minimizes \(\theta(a_+-p^\top r)+J\). It is at most \(J_+\), and every limiting minimizer has extremal mean, giving the reverse limiting inequality by continuity. Replace \(r\) by \(-r\) for the other sign. The curve is nondecreasing by (8), taking a maximum of \(p^\top r-J/\theta\) for positive \(\theta\), a minimum for negative \(\theta\), and using (9).

For the hard minimum subtract \(a_-\) from all stage costs. Closed walks have nonnegative cost. Fix a site on a zero cycle and let \(h_i\) be the least adjusted cost to reach it, allowing length zero there. Removing cycles gives a finite minimum. At the target a zero cycle realizes the same value with positive length. Splitting off the first step gives (4). Negation handles the maximum. For every additive eigenpair,
\[
 \|T_r^N f-N\lambda-h\|_\infty\le\|f-h\|_\infty,\qquad
 \|(1-\beta)u_\beta-\lambda\mathbf1\|_\infty\le2(1-\beta)\|h\|_\infty.
                                                                    \tag{11}
\]
The first assertion is nonexpansion. For the second insert \(\lambda/(1-\beta)+h\) into the discounted update. Nonexpansion bounds the residual by \((1-\beta)\|h\|_\infty\). Apply discounted comparison.

On a general sinkless graph, for finite nonzero risk, from site \(i\) take the largest spectral radius of the reachable diagonal strongly connected blocks of \(B_\theta\), then take \(\log/\theta\). This gives the limiting average in (6). A singleton without a loop contributes radius zero. Indeed a path visits blocks in acyclic order, with at most \(n-1\) changes. Internal power entries are bounded by constants times the corresponding radius to that power by positive eigenvector comparison. There are at most \((N+1)^n\) choices of lengths per itinerary and only boundedly many crossing factors. A fixed positive path to a maximizing block followed by internal motion supplies the matching exponential lower bound. Some cyclic block is reachable. The hard rule takes the best reachable cycle mean by deleting cycles from any path and conversely repeating a best cycle after a fixed access path. At zero risk the answer is the hitting-probability mixture of the closed block means. From every transient site there is a positive path of length at most \(n\) to a closed block, so the entrance time has a geometric block tail. Condition at entrance and apply (11) inside each closed block. These limits require no common global bias.

## 3. Heterogeneous composition and exact model solutions

Let \(D=G[H_i]\) replace each base site by a nonempty child, keeping its internal arcs and joining all ordered pairs across each base arc. Projecting a closed walk with cross steps, suppressing the internal steps, proves preservation of freeness. Conversely each child and a transversal copy of \(G\) are induced. In a child of order \(n_i\) put \(e_{ix}=d^+_{H_i}(x)+\sum_{i\to j}n_j\). For a population with subvectors \(w_i\) of masses \(s_i\), and any continuation \(f\),
\[
 r_{ix}=(M_{H_i} w_i)_x+q\sum_{i\to j}s_j,\qquad
 (Kf)_{ix}=\frac{(A_{H_i} f_i)_x+\sum_{i\to j}\mathbf1^\top f_j}{e_{ix}}.
                                                                    \tag{12}
\]
These identities follow by disjoint counting. Apply the second to exponentials for the soft update. For a hard update take the extremum of the internal successor extrema and the reachable child extrema, omitting empty choices. This composes finite-horizon and discounted equations without homogeneity assumptions.

### 3.1. A scalar response per child at a trial spectral parameter

For \(e_{ix}>0\) let \(a_{ix}=e^{\theta r_{ix}}/e_{ix}\), \(C_i=\operatorname{diag}(a_i)A_{H_i}\). Solve
\[
 R_i(t)=\mathbf1^\top(tI-C_i)^{-1}a_i,\qquad
 \rho\big(\operatorname{diag}(R_i(t))A_G\big)=1,\qquad
 t>\max_i\rho(C_i).                                                \tag{13}
\]
If the base is strong with at least two vertices the unique root is \(\rho(B_\theta)\). For the proof write \(z>0\) for the full right eigenvector, \(b_i=\mathbf1^\top z_i\). Then \((tI-C_i)z_i=a_i\sum_{i\to j}b_j>0\). The strict inequality implies \(\rho(C_i)<t\) by the maximum-modulus ratio bound. Above the block radii the inverse is \(\sum_{k\ge0}C_i^k/t^{k+1}\) by the polynomial-times-geometric estimate of §2.3, or finite nilpotence when every block is zero. Thus \(b=\operatorname{diag}(R_i(t))A_G b\). Conversely a positive fixed vector reconstructs \(z_i\) from that inverse, with the required sums. Each \(R_i\) is positive and strictly decreasing by its series. Pairing a positive eigenvector at the larger parameter with a left eigenvector at the smaller proves strict decrease of the base radius. This proves existence, uniqueness and reconstruction. For a reducible base apply (13) on each nonsingleton strong component, retaining the original denominators and rewards. Singleton base components use \(C_i\) and its reachable blocks. Every path that can leave a child for another in the same nonsingleton component can also return to any of its sites, so this list is exhaustive. At zero use the invariant law or (9) on a conservative strong graph, and §2.3 otherwise.

For the hard interface at a trial mean \(c\), first check every internal cycle for nonnegative adjusted cost \(r-c\). If this holds let \(l_i(c)\) be the least sum of adjusted **vertex** costs over a nonempty internal path with arbitrary ends, charging the last site for departure. A singleton is allowed. Deleting repetitions shows that at most \(n_i\) sites suffice. Then
\[
 a_-\ge c\quad\Longleftrightarrow\quad
 \text{the internal checks hold and every base cycle has }
             \sum_{i\ \mathrm{on\ cycle}} l_i(c)\ge0.             \tag{14}
\]
Cut a crossing walk at its cross arcs. Its segments dominate these minima and the resulting base walk decomposes into cycles. Conversely the minimizing segments concatenate because every cross join is complete. Negation gives the upper extreme. On reducible graphs this is a global minimum, restricted to reachable components for a specified start. These laws are operadic in the literal sense that evaluating at any parenthesization gives the same result. Carry the original row weights \(a\) or costs \(r-c\) down the tree. For example to compute \((tI-C)^{-1}a\) with common external input one, child sums solve \(b_i=R_i(t)(1+\sum_{i\to j} b_j)\) by the same block equations. For \(t>\rho(C)\) the full resolvent exists and reconstructing child vectors gives uniqueness. For (14) the least nonempty path is the minimum of child sums along nonempty base paths, by the same cutting argument. Thus the formulas eliminate the same internal variables in any order. A standalone child constant would lose its exit denominator and boundary response.

### 3.2. Closed forms on tight intervals and cyclic towers

Write \(I(qd+1,d)\) for the forward steps \(1,\ldots,d\) modulo \(qd+1\), with \(d\ge1\). No sum of up to \(q\) steps wraps. For \(g\ge q+1\), the tower \(C_g^{\circ m}\), \(m\ge1\), on \(m\) digits in \(\mathbb Z/g\) advances the first changed digit by one and then allows an arbitrary suffix. It is free by substitution. Both graphs are strong by the unit cycle or by following a full outer revolution. They are regular in both directions, with degrees \(d\) and \(D_m=\sum_{j=0}^{m-1}g^j\), respectively. Counting by the first changed digit proves the latter. For the uniform score let \(c=(1+q d_{\rm out})/n\). Uniform laws on both sides give \(v=c\), which is one for intervals and for \(g=q+1\) towers. For every risk and either hard problem,
\[
 T_r^N 0=Nc\mathbf1,\qquad u_\beta=c\mathbf1/(1-\beta),\quad
 \Lambda=c,\quad h=0,\qquad
 T_r^N f=Nc+\theta^{-1}\log(K^Ne^{\theta f}).                       \tag{15}
\]
At zero replace the last term by \(K^N f\), and at the two extremes use the extremum over the support of each row of \(K^N\). These follow immediately by induction. For finite positive entropy price the optimizing stationary kernel is \(K\).

Here are explicit kernels for arbitrary terminal data. In the interval the entry from \(x\) to \(y\) is \(d^{-N}\) times the sum of the coefficients of \((X+\cdots+X^d)^N\) at exponents congruent to \(y-x\). For the tower let \(\omega=\exp(2\pi\mathrm i/g)\), \(\chi_a(x)=\omega^{a\cdot x}\), and for \(a\ne0\) let \(l\) be the last nonzero digit, numbered from one. Then
\[
 K^N_{xy}=g^{-m}\sum_a \xi_a^N\chi_a(x)\overline{\chi_a(y)},\qquad
 \xi_0=1,\quad
 \xi_a=\frac{g^{m-l}\omega^{a_l}+\sum_{j>l}g^{m-j}}{D_m}.           \tag{16}
\]
Indeed steps at earlier digits erase the character by uniform suffix averaging, steps at \(l\) multiply it by \(\omega^{a_l}\), and later ones preserve it. Orthogonality follows by summing a geometric series in each digit. This proves (16), while the coefficient formula counts step words. For nonuniform population the passive discounted answer is obtained on each character by multiplying its reward coefficient by \((1-\beta\xi_a)^{-1}\), and the centered passive bias by \((1-\xi_a)^{-1}\) off the constant mode, by (4). For intervals the corresponding multiplier uses \(\xi_a=d^{-1}\sum_{j=1}^d\exp(2\pi\mathrm i a j/n)\). For the hard discounted problem with arbitrary \(r\), one may also take the componentwise extremum of \((I-\beta P)^{-1}r\) over deterministic successor maps. The inverse sums the convergent discounted series and a greedy selector at the unique fixed point realizes equality simultaneously. The general laws (6)–(14) allow arbitrary scores.

An additional telescoping example works on either graph. Charge the transition \(i\to j\) the score \(r_i(w)\) plus an arc toll \(c-r_i(w)+b_i-b_j\), for arbitrary potential \(b\). Equivalently use total reward \(c+b_i-b_j\). Every path telescopes, so (15) becomes \(Nc+b+L_\theta^{[K^N]}(f-b)\), where the superscript means use the \(N\)-step row in (2). The constant stays \(c\) and the bias becomes \(b\). For the nonconstant *state-only* curves with genuine fluctuations see §9.

### 3.3. A nonuniform score solved by first returns

The cutoff also appears in the risk equation itself. On either regular model fix a site \(o\), put \(b=M^{-1}(e_o-U)\) and \(a=1/(2n(1+\|b\|_\infty))\). This inverse exists since \(\det M\equiv1\bmod q\). Equal column sums give \(\mathbf1^\top b=0\). Thus \(w=U+ab\) is a strictly positive law and
\[
             Mw=c_0\mathbf1+a e_o,\qquad c_0=c-a/n.                \tag{16a}
\]
Let \(g_0=q+1\) on the interval and \(g_0=g\) on the tower. This is the shortest return length at every site. The interval uses \(q\) steps of size \(d\) and one unit step. The tower uses its bottom cycle, and the substitution proof excludes shorter walks with cutoff \(g-1\).

Write \(t_i\) for the least nonnegative time from \(i\) to \(o\). For the interval it is the ceiling of the forward residue divided by \(d\). For a tower, if \(i\ne o\), it is the positive forward difference modulo \(g\) at the first differing digit. In fact changing an earlier digit would require at least \(g\) moves to restore it, and advancing the differing digit the stated number of times with the desired final suffix attains the bound. The hard maximizing value, with zero terminal charge and horizon \(N\), at discount \(0<\beta\le1\), is
\[
 c_0\sum_{k<N}\beta^k+a\sum_{j\ge0:\ t_i+jg_0<N}\beta^{t_i+jg_0}.   \tag{16b}
\]
Every visit is at least this late and this whole schedule is attainable by successive shortest returns. For degree at least two the hard minimum keeps only the possible time-zero visit since every row has an alternative to \(o\). In degree one the schedule is forced. Infinite discounted values follow by geometric summation, and the limiting maximal frequency is \(1/g_0\), versus zero when avoidance is possible.

For the complete finite-risk curve define the rational functions
\[
 G(s)=\frac1n\sum_\xi \frac1{1-s\xi},\qquad
 \Phi(s)=1-\frac1{G(s)},\qquad
 \Lambda_{Mw}(\theta)=c_0-\frac{\log s_\theta}{\theta},\quad
                 e^{\theta a}\Phi(s_\theta)=1.                     \tag{16c}
\]
The sum uses the \(n\) character multipliers including multiplicity in §3.2. The root is the unique positive one in the convergence range of the first-return series, and rational expressions use removable limits. This is a scalar algebraic specification at each tilt. At zero the answer is \(c\). More explicitly, if \(T_o\) is the first positive return from \(o\), then \(\Phi(s)=\mathbb E_o s^{T_o}\) and its coefficients through degree \(g_0-1\) vanish. Indeed \(G(s)=\sum_{k\ge0}(K^k)_{oo}s^k\) as a formal series by (16) and its interval counterpart. Splitting at the first return gives \(G=1+\Phi G\). Clearing denominators proves the rational identity wherever the return series converges, with removable values interpreted by continuity.

For existence divide the tilted matrix by \(e^{\theta c_0}\), take its positive eigenvalue \(\lambda\), and normalize its right vector by \(z_o=1\). The stationary control (7) changes the probability of each first-return path of length \(k\) by the factor \(e^{\theta a}\lambda^{-k}\), since the eigenvector ratios telescope. Return is certain under that control, with a geometric block tail by following positive paths back to \(o\) from each possible site. This proves the root equation at \(s_\theta=1/\lambda\), even for negative risk, and strict increase of the series in positive \(s\) gives uniqueness. Similarly \(z_i=\mathbb E_i s_\theta^{H_o}\) for \(i\ne o\), where \(H_o\) is the first hitting time, by summing transformed path probabilities to \(o\). Thus (7) gives the bias and optimizing policy as well. For degree at least two (16b) and avoidance give distinct extreme limits, so the curve is nonconstant. The graph girth enters as the first nonzero degree of the scalar equation.

## 4. Turnpikes and the periodic obstruction

### 4.1. Soft values, policies and transported populations

Fix a strong graph and finite \(\theta\ne0\), set \(P=P^*\) from (7), \(\nu\) its stationary law and \(b=e^{\theta(f-h)}\). Write \(R_N=T_r^N f-N\Lambda-h\). Conjugating (6) and multiplying the optimizing transitions along a path gives, for initial site \(i\),
\[
 R_N(i)=\theta^{-1}\log(P^N b)_i,\quad
 P^{(k)}_{xy}=P_{xy}\frac{(P^{k-1}b)_y}{(P^k b)_x},\quad
 \Pr_i(X_t=y)=P^t_{iy}\frac{(P^{N-t}b)_y}{(P^Nb)_i}.             \tag{17}
\]
Here \(k\) is the remaining horizon before a move. The middle formula follows from (3), and its successive ratios telescope to the last. Thus the entire optimizer is a terminal tilt of one stationary policy.

Let \(p\) be the gcd of positive closed lengths. Partition the graph into classes \(C_a\) by the length modulo \(p\) from a fixed root. This is well-defined by closing two paths with the same return path. Edges advance one class. The gcd at each site equals \(p\), since splicing any closed walk into a round trip to its starting site gives two lengths differing by that walk's length. All sufficiently large multiples of \(p\) occur as return lengths there. Indeed a finite set of lengths already has this gcd by successive integer gcd reduction. Divide by \(p\). Modulo one chosen length, the nonnegative sums of the others give the entire residue group, since a finite additive submonoid of a group is a subgroup and the gcd is one. Choose one representative per residue and add the chosen length repeatedly. Appending paths proves that for some multiple \(L\) of \(p\), \(P^L\) is positive on every class square.

Now \(\nu(C_a)=1/p\). Put \(\nu_a=p\nu|_{C_a}\), so \(\nu_a P=\nu_{a+1}\), and take
\(\epsilon=\min_{a,x,y\in C_a}P^L_{xy}/\nu_a(y)>0\).
After removing the common row \(\epsilon\nu_a\), the residual kernel has row sum \(1-\epsilon\). Thus it contracts oscillation on that class by \(1-\epsilon\), or total variation of laws supported there by that factor (sum absolute differences after applying the residual). With \(e_k=(1-\epsilon)^{\lfloor k/L\rfloor}\), \(0^0=1\), and \(x\in C_a\), this gives
\[
 |(P^k b)_x-\nu_{a+k}b|\le e_k\operatorname{osc} b,\qquad
 \|P^k_x-\nu_{a+k}\|_{\rm TV}\le e_k.                              \tag{18}
\]
The leftover steps preserve the class progression and cannot expand total variation. TV means half the sum of absolute differences. For the first inequality use the TV bound on a function of range \(\operatorname{osc}b\).

Hence values converge to the indicated log phase with error at most \(e_N\operatorname{osc}b/(|\theta|\min b)\). Each policy row differs from \(P_x\) in TV by at most \(e_{k-1}\operatorname{osc}b/\min b\), by comparing numerator and denominator to the same phase mean. The transported law in (17) differs from \(\nu_{a+t}\) by at most \(e_t+e_{N-t}\operatorname{osc}b/\min b\) in TV by the same argument. This is a two-sided exponential turnpike, with arbitrary initial laws handled by mixing. At zero risk the value remainder is \(K^N(f-h_0)\) and the transport is passive, so (18) suffices.

For each fixed start, convergence of the unphased value remainder is equivalent to equality of all the phase means of \(b\) (of \(f-h_0\) at zero). For transport an initial class distribution rotates exactly, precluding convergence to \(\nu\) unless it is uniform. With uniform class masses (18) proves convergence in the interior. Thus period one is necessary and sufficient for both unphased assertions for all data. On a directed cycle, a nonconstant class terminal charge rotates forever. The policy bound needs no such qualification.

### 4.2. A finite hard turnpike

For the minimum write \(c_i=r_i-a_-\). Call a site critical if it is on a simple zero-cost cycle for \(c\), and let \(L_*\) be the least common multiple of the lengths of these cycles. For each start and residue modulo \(L_*\) take the least adjusted path cost plus terminal \(f\) among paths of that residue visiting a critical site. This is a finite minimum over paths of length at most \(2nL_*\). Indeed use the enlarged state consisting of site, residue and a bit recording a critical visit. Repeated enlarged states can be cut without increasing cost. Every residue is possible by reaching a critical site and continuing for the required number of steps. A minimizing path can be extended there by any multiple of \(L_*\) for free.

Consequently these finitely many minima equal \(T_r^N f-Na_-\) for all sufficiently large \(N\) in the respective residues. To see why, a competing path avoiding critical sites splits into a simple remainder of length below \(n\) and simple cycles with strictly positive costs. If such cycles exist and \(\eta>0\) is their least mean, the adjusted cost including terminal payment is at least
\[
                 (N-n)\eta-n\|c\|_\infty-\|f\|_\infty.             \tag{19}
\]
Otherwise these paths have length below \(n\). Compare (19) to the largest of the finite minima once \(N\ge2nL_*\). This proves the assertion with a computable threshold. Moreover on *every* optimal path the sum of nonnegative slacks \(c_i+h_j-h_i\) is at most \(2\|h\|_\infty+2\|f\|_\infty\) by (11) and telescoping. Hence the number of moves outside the stationary minimizing rows is bounded independently of \(N\), by division by the smallest positive slack when one exists. This assertion does not place every exception at an endpoint. Negation handles maxima.

For constant scores the exact time after which all terminal extrema are independent of the starting point is the time of full positive support. In an interval with \(d\ge2\) this first occurs at \(\lceil(n-1)/(d-1)\rceil\), since the attainable integer sums fill \([N,Nd]\) by distributing increments over the \(N\) steps. In a tower with \(m\ge2\) it is \(g\). For each outer displacement use between one and \(g\) outer steps, putting all other moves first inside the initial child, and choose the suffix freely at the last crossing. At time \(g-1\), returning to the initial outer cell forces only internal moves, which cannot return to the initial vertex since that child has girth \(g\) (a bottom cycle and the projection argument). Earlier positive support would persist since each column is nonempty. A missing target is detected by a terminal indicator since some start reaches that target by following predecessors backwards. With a single digit or \(d=1\) the obstruction is exactly rotation.

## 5. The directed interval limit

Use the circle \(\mathbb T=\mathbb R/\mathbb Z\) with unit Lebesgue measure and shortest circular distance. The digraphon is
\[
 W_q(x,y)=[0<(y-x)\bmod1<1/q],\qquad
 \mathcal K f(x)=q\int_0^{1/q}f(x+s)\,ds,\qquad
 R(x)=\mathcal K a(x),                                             \tag{20}
\]
where \(a\ge0\) is a Lipschitz density of integral one. The strict endpoints preclude even pointwise positive short returns. The hard controller takes the infimum or supremum over this open interval, equivalently the extremum over its closure for continuous data. This relaxation matters for long-run optimization. The score diagonal disappears. Indeed on \(n=qd+1\) cells put \(x_i=i/n\) and \(w_i=\int_{x_i}^{x_i+1/n}a\). The outgoing union is \([x_i+1/n,x_i+(d+1)/n)\) modulo one. Its symmetric difference from the interval in (20) has length at most \(2/n\). Thus
\[
 \|Mw-R|_{\rm grid}\|_\infty\le (1+2q)\|a\|_\infty/n=:E_n .
                                                                    \tag{21}
\]
Moving the base point inside its cell costs at most another \(2/n\) in row symmetric difference, proving \(L^1\) convergence of the adjacency step kernels to \(W_q\). Averaging \(R\) over \(x\) gives one by translation, and \(a=1\) attains one everywhere. Thus the continuum free-entry game also has value one.

**Limit theorem.** Replace \(K\) in (2) by \(\mathcal K\) and \(r\) by \(R\). In particular the continuum backward equation at finite nonzero risk is
\[
 u_t(x)=R(x)+\theta^{-1}\log\!\left(q\int_0^{1/q}
                             e^{\theta u_{t+1}(x+s)}\,ds\right).
                                                                    \tag{22}
\]
The optimal density relative to the uniform increment law is the exponential divided by its mean, by the integrated version of (3), whose proof uses the same pointwise log inequality. At zero take the mean, and for discount replace \(u_{t+1}\) inside by \(\beta u\). The comparison and viscosity proofs of §2 apply on the full successor interval, and all these operators preserve continuity by uniform continuity of the data.

For a Lipschitz terminal function \(f\) sampled at the grid, the error after \(N\) stages is bounded for *all* parameters, including both hard endpoints, by
\[
 NE_n+\frac2n\left(N\,\operatorname{Lip}f+
              \frac{N(N-1)}2\operatorname{Lip}R\right).
                                                                    \tag{23}
\]
In the discounted problem it is at most
\((E_n+2\beta\operatorname{Lip}R/[n(1-\beta)])/(1-\beta)\).
Indeed send each of the \(d\) equal subintervals of \([0,1/q]\) to \(j/n\), where \(1\le j\le d\) is its index. The displacement is at most \(2/n\) by comparing the endpoints. Monotonicity and constant addition bound the difference between certainty equivalents of coupled observations by their uniform discrepancy. Translation gives Lipschitz constant at most \(\operatorname{Lip} f+k\operatorname{Lip}R\) after \(k\) steps and at most \(\operatorname{Lip} R/(1-\beta)\) at the discounted fixed point. Sum the one-step errors or use discounted comparison. Interpolating by nearest grid values costs at most one more mesh times the indicated Lipschitz bound.

**Ergodic limit.** At fixed finite nonzero \(\theta\) there is a unique normalized positive continuous solution of
\[
 \rho z=e^{\theta R}\mathcal K z,\qquad \int z=1,\qquad
 \Lambda_\infty(\theta)=\theta^{-1}\log\rho,\qquad h=\theta^{-1}\log z .
                                                                    \tag{24}
\]
The discrete constants differ by at most \(E_n+2\operatorname{Lip}h/n\), and the normalized eigenfunctions converge uniformly under linear interpolation. At zero risk both constants are one. In the two hard limits the continuum constants are \(\min R,\max R\), respectively, and the corresponding discrete constants converge to them.

*Proof.* We give the compactness details to avoid assuming strong positivity of a one-step interval operator. Let \(L=2q,\ \delta=1/(16qL)\). For any residue choose its lift \(s\in[1/2,3/2]\). For \(n\) large, to hit that residue in \(L\) increments choose the first \(L-1\) grid steps within \(\delta\) of \(s/L\). There are at least \(\delta n\) options per step for \(n\ge 2/\delta\), and the last step is fixed. Its distance from \(s/L\) is at most \(L\delta\), while the center has distance at least \(1/(4q)\) from both ends of \([0,1/q]\). Hence all steps lie in \([1/n,d/n]\). Every entry of \(K^L\) lies between \(\delta^{L-1}/n\) and \(1/d\le(q+1)/n\), the latter by conditioning before the last step. The continuum kernel likewise has a density after \(L\) steps bounded below by a positive constant, by integrating over the same first \(L-1\) intervals and using the final density \(q\).

For the discrete tilted powers multiply the bounds by \(e^{\mp L|\theta|q}\), respectively, since \(0\le r_i\le q\). Row sums of the one-step matrix bound its radius between \(e^{-|\theta|q}\) and \(e^{|\theta|q}\) by the eigenvector comparison. Thus the discrete eigenvectors normalized to mean one are bounded above and away from zero uniformly, by applying the power equation. Consecutive moving averages of these vectors differ by at most twice the sup norm divided by \(d\), and consecutive rewards differ by \(O(1/n)\) by (21) and Lipschitz continuity. The one-step eigen-equation now gives a common Lipschitz bound for the interpolants. Extract a uniformly convergent subsequence by taking convergent subsequences at a countable dense set and using a finite mesh and that bound to make the sequence uniformly Cauchy. Also extract the radii. The increment coupling and (21) pass the equation to (24), and the interpolation preserves the mean. For two positive solutions compare the maximum and minimum of their ratio to identify the radii. Equality at a maximum propagates to the entire circle by the strictly positive density after \(L\) steps, proving proportionality. Thus every subsequence has the same limit. Apply (5) to the sampled \(h\) for the asserted constant error. The continuum version of (11) identifies (24) as the long-run value. At zero the uniform measure is invariant. For completeness, the positive lower density above contracts oscillation on centered functions by a factor below one every \(L\) steps by subtraction of a constant kernel. Hence \(\sum_{k\ge0}\mathcal K^k(R-1)\) converges uniformly and solves the centered additive equation.

For hard minimization, any point can reach a minimum in at most \(q\) steps of the closed interval and can then hold. This proves the continuum average by comparison with the minimum, and for each finite horizon the open and closed values agree by continuity. On the grid choose a point within \(1/n\) of a minimum and take \(b=\lfloor\sqrt n\rfloor\) unit steps, then return in at most \(q+1\) steps by writing \(n-b\) as a sum of increments in \([1,d]\). The mean cost of this closed walk exceeds \(\min R\) by at most
\[
 E_n+\operatorname{Lip}R\,(b+1)/n+q(q+1)/b .                      \tag{25}
\]
Indeed every initial departure lies close to the minimum and each return cost is at most \(q\). The opposite bound is \(\min R-E_n\). Apply the argument to \(q-R\) for maximization. In particular holding in the relaxed continuum is a limit of long excursions, even though every discrete trajectory avoids short returns. \(\square\)

## 6. Two weighted CH criteria with exact prices

We now fix the uniform outgoing reference \(K\). The tests have no free reference policy or free initial law. The entropy threshold below is the price of retaining a fraction \(1-1/q\) of a uniform row and conditioning on it. The results give the price at every budget, so the choice is explicit and can be varied. The second test uses the entire guaranteed interval of distinct sites.

### 6.1. Criterion A — a risk-sensitive subsolution at every positive tilt

For \(t\in(0,1]^n\) form the rational monomials and matrix
\[
 b_i(t)=\frac{t_i\prod_{j\in O(i)}t_j^q}{\prod_jt_j},
 \qquad B(t)=\operatorname{diag}(b(t))K,\qquad \alpha_q=(q-1)/q.    \tag{26}
\]
**Theorem A.** It suffices that for every \(t\) there is a nonzero vector \(z\ge0\) with \(B(t)z\ge\alpha_q z\). Equivalently one may test \(\rho(B(t))\ge\alpha_q\) for all such \(t\). In a strong graph \(z\) may be required strictly positive. The exact price underlying this test is
\[
 \begin{split}
 \mathcal A(D)
 &=\min\{J(F):F\in\mathcal F,\ M^\top p\le\mathbf1\}\\
 &=\sup_{0<t\le1}-\log\rho(B(t))
  =\sup_{s>0,w\in\Delta} s\big(\Lambda_{Mw}(-s)-1\big).
 \end{split}                                                       \tag{27}
\]
The minimum of the empty set is infinity. In the last formula on a nonstrong graph use the global minimum over cyclic blocks for negative risk, with the original transition weights, i.e. use the full radius in (7). The test is exactly \(\mathcal A(D)\le\log(q/(q-1))\). It implies \(v\le1\), with a stationary control witness whose marginal is a feasible minimizing law at level one.

*Proof.* For reducible matrices take the maximum of the diagonal block radii by block triangularity. A positive eigenvector of a maximizing cyclic block extended by zero is a nonnegative subsolution at its radius. Conversely a subsolution at a positive level gives growth at least that level to the power \(N\) in a positive coordinate, excluding a smaller radius by §2.3. The stationary identity (8) also holds for a reducible matrix with positive row tilts. A circulation splits into its component circulations by cycle decomposition, with entropy rate the corresponding mass-weighted sum. On each cyclic block use the same ratio proof, retaining original arc probabilities even on rows with exits. The tilt identity then follows by taking the best block.

Set \(x_j=-\log t_j\). By (8),
\[
 -\log\rho(B(t))=\min_{F\in\mathcal F}
       \{J(F)+x^\top(M^\top p-\mathbf1)\}.                          \tag{28}
\]
Thus every feasible flow bounds the supremum from above. Conversely take any real \(a<\mathcal A(D)\) and the convex upper set of pairs
\[
 (y,b)\quad\text{with}\quad y\ge M^\top p-\mathbf1,\quad b\ge J(F)
                     \quad\text{for some } F\in\mathcal F .
\]
It is closed by compactness and convex by the perspective argument in §2.2. Strictly separate \((0,a)\) below this set by a normal \((x,\gamma)\) by the closest-point argument of §1. The coordinates must be nonnegative since the set is upper. If \(\gamma=0\), add a sufficiently small positive last coordinate, preserving the strict gap since \(J\ge0\). Divide by \(\gamma\) to obtain a trial vector in (28) with minimum above \(a\). This proves equality also for an infinite price. Writing \(x=sw\) and using \(B(t)=e^s\operatorname{diag}(e^{-sMw})K\) proves the risk formula. Omitting \(x=0\) costs nothing since the right side of (28) changes by at most a fixed constant times \(\|x\|_\infty\) from its value zero there. Compactness attains every finite minimum. Averaging \(Mw\) against its marginal proves the weighted assertion. \(\square\)

Equivalently, on a strong graph at every \(s,w\) the ergodic bound is \(\Lambda_{Mw}(-s)\le1+\log(q/(q-1))/s\). In exponential variables the direction of the inequality reverses because the risk parameter is negative. All entries in (26) are rational for rational trials. It suffices to test these trials by continuity of (28), and a fixed trial is a linear feasibility problem after normalizing \(z\). Alternatively a rational stationary flow proves success with integer arithmetic by clearing denominators in \(\prod_{F_{ij}>0}(F_{ij}/(p_i K_{ij}))^{F_{ij}}\le q/(q-1)\). The unrestricted cycle-hull test (G7) of [Pillar 53, Theorem 7](../astra_datg53_stallings_foldings_train_tracks_outer_space_allq/report.md) and [Pillar 66](../astra_datg66_directed_symplectic_poisson_momentum_polytopes_allq/report.md) only asks whether (27) is finite. The finite budget is a real restriction even on a tight graph.

**Boundary and optimal control.** For a prescribed positive marginal \(p\) admitting a strictly positive arc table with both margins \(p\), the minimum of \(J\) at those margins is attained uniquely and the optimizing rows have form
\[
                  P_{ij}=K_{ij}z_j/(Kz)_i,\qquad z>0.              \tag{29}
\]
Indeed strict convexity on the fixed margins gives uniqueness. Mixing toward a strictly positive feasible table rules out every zero arc at a minimizer, since the terms newly positive contribute \(c\epsilon\log\epsilon\), \(c>0\), while existing entries change by \(O(\epsilon)\). Differentiating along every zero-margin direction shows the gradient belongs to the span of the row and column constraints. This follows by taking the orthogonal complement of the constraint kernel in finite dimension. Thus \(\log(P_{ij}/K_{ij})+1\) is a row plus a column function, giving (29) by normalization. Conversely, subtraction of the two costs at the same margins leaves conditional KL to (29) because the log ratio splits into a row and a column term. With structural zeros one can first restrict to the union of supports of feasible tables, which admits a table positive there by finite averaging. Use the same formula with the denominator summed on that support, retaining the original \(K\) in the cost. No finite maximizing tilt in (27) is presumed.

### 6.2. Criterion B — stopping by the return-free horizon

For any terminal charge \(r=Mw\) define \(H_0=r,\ H_{k+1}=\min\{r,KH_k\}\) coordinatewise. Compute
\[
 \mathcal B_l(D)=\max_{w\in\Delta}U^\top H_l(Mw).
 \qquad\boxed{\quad\mathcal B_q(D)\le1\quad}                       \tag{30}
\]
**Theorem B.** The boxed condition implies weighted CH. The exact test is a single linear program. Maximize \(U^\top h_l\) over \(w\in\Delta,\ h_0=Mw,\ h_k\le Mw,\ h_k\le Kh_{k-1}\) for \(1\le k\le l\). Equivalently its value is
\[
 \min\left\{\max_j(M^\top p)_j:
 \begin{array}{l}
 a_0=U,\quad 0\le b_t\le a_t,\quad a_{t+1}=K^\top(a_t-b_t)\ (t<l),\\
 b_l=a_l,\quad p=\sum_{t=0}^l b_t
 \end{array}\right\}.                                             \tag{31}
\]
These are fixed linear inequalities for the graph, without optimization over reference walks. At \(l=0\) this is the uniform dual test. The values are nonincreasing in \(l\).

*Proof.* \(a_t\) is the mass alive at time \(t\) before the decision, \(b_t\) the mass exercising then. Conditional averaging over histories gives the constraints in (31) for any randomized stopping rule with passive continuation. Conversely exercise at site \(i\) with probability \(b_{t,i}/a_{t,i}\) whenever the denominator is positive. This realizes every feasible array by induction. Total mass telescopes to one. The resulting laws form a compact convex set. For fixed \(w\) the minimum expected exercise charge is \(U^\top H_l\) by backward conditioning, since continuation has expectation \(KH_{k-1}\). These values are the largest feasible \(h_k\) by monotonicity. Apply §1 minimax on the set of stopping laws to obtain (31), hence \(v\le\mathcal B_l\). A longer deadline admits all previous rules. \(\square\)

The complete optimality gap for any \(w\) and any such array is
\[
 p^\top r-U^\top H_l =
 \sum_{t=0}^l b_t^\top(r-H_{l-t})+
 \sum_{t<l}(a_t-b_t)^\top(KH_{l-t-1}-H_{l-t}).                    \tag{32}
\]
Expand and cancel using the flow equations. Thus equality requires optimal exercise and continuation on every positively used decision. For \(l\le q\), exercise at \(j\) occurs on at most one visit and
\(p_j\le\sum_{t\le l}((K^\top)^t U)_j\), the probability of visiting \(j\) by the deadline. Similarly the expected stopped visit indicator on any set is bounded by its hitting probability. For \(l>q\) the sum of single-time probabilities need no longer equal a hitting probability. This is the significance of the cutoff for this rule.

### 6.3. Equality rigidity for both criteria

For either successful test fix any certifying flow and its marginal or stopped law \(p\) with \(M^\top p\le\mathbf1\). For arbitrary normalized \(w\ge0\), put \(m=\min_i(Mw)_i\). The exact slack is
\[
 1-m=\sum_j w_j(1-(M^\top p)_j)+\sum_i p_i((Mw)_i-m).             \tag{33}
\]
Both sums are nonnegative and expansion proves the formula. Equality \(m=1\) holds precisely when both vanish. This gives an exact support test also at the boundary. In particular equality with **all \(w_j>0\)** is possible exactly when
\[
 p_* = M^{-\top}\mathbf1>0,\qquad
 w_* = M^{-1}\mathbf1>0,\qquad \mathbf1^\top p_*=1,               \tag{34}
\]
and then all equality inputs and all feasible duals are the indicated laws. Indeed (33) forces every column tight. The determinant of \(M\) and each coordinate of \(\operatorname{adj}(M^\top)\mathbf1\) are congruent to one modulo \(q\) by reduction to the identity. None can vanish. Thus the forced nonnegative \(p\) is positive, so all row scores equal one and \(w=w_*\). The two inverse sums agree by transposition. Conversely (34) gives equality directly. Pairing with each positive witness forces the same equalities for every other optimum. For unnormalized positive inputs the complete ray is the set of positive multiples of \(w_*\).

More specifically, on a graph satisfying (34), A succeeds exactly when the stationary table problem with margins \(p_*\) costs at most \(\log(q/(q-1))\), with the unique minimum given by (29) on its feasible support, and B succeeds exactly when the prescribed endpoint \(p_*\) is reachable in (31). For the converse implications simply use these witnesses. For necessity use uniqueness. At the equality input \(r=\mathbf1\), (32) has zero slack for all stopping choices, so uniqueness of the **law** need not imply uniqueness of the protocol. On tight intervals and tight towers both tests succeed at price zero and immediate stopping by regularity. Both optimizing laws are uniform by (34).

## 7. Four prime families and exact separation

### 7.1. Construction and exact prices

Fix \(g=q+1,\ h\ge3,\ m=qh+1,\ d=m+h,\ N=gm=qd+1\). Let
\(S=C_g[I(m,h),\ldots,I(m,h)]\) with old blocks \(B_i\) and sites \(x=(i,a)\). The two switches are \(r\in\{1,2m\}\) and \(\delta\in\{0,1\}\). Here \(r\) denotes a count. For every old \(x\) make \(r\) markers \(z(x,l)\) in a set \(Z\), with labels \(0\le l<r\). Use precisely these additional arcs.

* The sole old entrance to each \(z(x,l)\) is from \(x\).
* Its old exits are all of \(B_{i+1}\cup B_{i+2}\) if \(r=1\). If \(r=2m\), omit the site of index \(l\) in the ordered concatenation of these two blocks, numbered from zero.
* When \(\delta=1\), also send \(z((i,a),l)\) to \(z((i+1,a),l)\). When \(\delta=0\) there are no arcs inside \(Z\).

Write \(\ell=2m-[r=2m]\), \(n=N(1+r)\). Each old vertex has \(r\ell\) incoming marker arcs. Indeed in each of the two possible parent blocks every parent supplies \(r\) if nothing is omitted and \(r-1\) otherwise. Thus the degree and score table for \(\pi\) uniform on \(S\) is as follows.

| Site | Outdegree | Indegree | \(M\pi\) | \(M^\top\pi\) |
|---|---:|---:|---:|---:|
| Old | \(d+r\) | \(d+r\ell\) | \(1\) | \(1\) |
| Marker | \(\ell+\delta\) | \(1+\delta\) | \(q\ell/N\) | \(q/N\) |

**Theorem 7.1.** All four families are strong, prime, irregular on both sides, nonnormal, and of girth \(q+1\). Both optimal laws equal \(\pi\) uniquely, with \(v=1\). The uniform dual fails. The exact prices and decisions are
\[
 \mathcal A=\log(1+r/d),\qquad
 \mathcal B_l=1+\frac r{1+r}\left(\frac{\delta}{\ell+\delta}\right)^l
                          (q\ell/N-1)\quad(l\ge0),                 \tag{35}
\]
where \(0^0=1\).

| \(r\) | \(\delta\) | A at the stated risk budget | B at time \(q\) | Uniform dual |
|---:|---:|---|---|---|
| 1 | 0 | passes | passes | fails |
| 1 | 1 | passes | fails | fails |
| \(2m\) | 0 | fails | passes | fails |
| \(2m\) | 1 | fails | fails | fails |

*Proof of the geometry.* Every marker has an old entrance and old exits, and the old part is strong. A closed walk entirely on markers requires a multiple of \(g\) advances. Otherwise decompose at old visits. A marker excursion with \(k\) internal marker steps advances \(k+1\) or \(k+2\) blocks at cost \(k+2\). Old cross steps advance one, old internal steps zero. Positive total advance on a short closed walk is impossible modulo \(g\). Zero advance reduces to one interval. A transversal old cycle realizes \(g\).

A module is a set on which every outside vertex has constant incoming and constant outgoing incidence separately. If its old intersection meets at least two blocks, it meets all of them. Otherwise a missed block preceding a met block has a vertex pointing to that met block but missing another met block. Once every block is met, an omitted old vertex would point to members in the next block and miss those in the preceding block. Thus all old vertices belong and every marker is forced by its single old entrance. If the intersection meets just one block, no marker can join it since every vertex of the preceding old block points to the intersection whereas a marker has only one old predecessor. Two old vertices alone are distinguished by a marker of one of them. Finally a marker-only module requires identical old parent and identical old exits, forcing identical label. Thus there is no proper nonsingleton module.

The table gives unequal indegrees and unequal outdegrees across the two kinds of sites. Indeed \(2m>d+1\) and \(d+2m>2m\). At a marker the indegree differs from the outdegree, so the corresponding diagonals of \(A^\top A\) and \(AA^\top\) differ. Since \(q(2m-1)-N=(q-1)m-q>0\), both off-core score inequalities are strict. Pairing with \(\pi\) forces every optimal law to vanish on the markers and to equalize every old constraint. Invertibility modulo \(q\) of the principal score matrix proves uniqueness, as in (34). The uniform law fails the dual test since the old load exceeds one by \(r(q\ell-N)/n\).

*Proof of the prices.* A certifying stationary table must have both margins \(\pi\). Every active row stays old, costing at least \(\log((d+r)/d)\) by conditioning \(K_x\) on its old part. The extra divergence to the uniform old row is nonnegative. Those old rows preserve \(\pi\) by regularity, attaining the minimum. Thus A passes precisely when \(r(q-1)\le d\), giving the table.

There is also a rational witness directly in (26) to each failure of A. Take \(t_i=1/64\) on \(S\) and one on \(Z\). Then \(b_x=1\) on \(S\) and \(b_x=64^{N-q\ell}\le1/64\) on \(Z\). For \(r=2m\) take \(z=1\) on \(S\) and \(1/16\) on \(Z\). The old ratio \((B(t)z)_x/z_x\) is \((d+r/16)/(d+r)<1/2\) since \(d<3m/2\). The marker ratio is at most \(16/64\). Thus the radius is strictly below \(\alpha_q\) by maximum comparison.

For B test against \(w=\pi\). Old exercise costs one, marker exercise \(c=q\ell/N>1\). Stop immediately on hitting the old part, and otherwise at the deadline. No rule can pay less on a given passive path. The probability of remaining on markers throughout is \(s_l=(r/(1+r))(\delta/(\ell+\delta))^l\), giving the asserted lower bound. This rule stops with uniform law within each part, since marker continuation when present is a permutation, and each old vertex has \(r\ell\) marker entrances. Its load on every old column is \(1-s_l+s_l c\). On each marker column it is
\[
             (1-s_l)q/N+s_l(1+q\delta)/(Nr)<1,
\]
because \(N>q+1\). This proves the matching upper bound by (31). Thus when \(\delta=1\) every finite deadline fails, although the excess decays geometrically to zero. \(\square\)

For fixed \(q\) the unbounded parameter \(h\) gives infinitely many orders in every row. The result separates fully optimized tests at their stated budget and deadline. Raising the entropy budget or taking the closure of stopping laws with unbounded deadlines changes the tests.

### 7.2. Which earlier tests fail on the four families?

The following comparison uses the **whole graph** in every test. In particular a prefix may move through the markers. Write \(O(x)\) and \(I(y)\) for out- and in-neighborhoods. Put \(\ell=2m\) for \(r=1\) and \(\ell=2m-1\) for \(r=2m\). The final arc channel \(F\) chooses uniformly among the **old** successors of its current vertex, of which there are \(d\) on \(S\) and \(\ell\) on \(Z\). Thus \(F\) is precisely the Gibbs channel with weights \(\pi\) uniform on \(S\), since every row meets \(S\). Write \(h_\mu(P)=\sum_x\mu_x H(P_x)\) with natural entropy \(H\).

**Fresh final transition obstruction.** For any law \(\mu\) and any stochastic prefix \(K\) supported on walks of lengths \(0,\ldots,q-1\),
\[
 h_\mu(KF)-h_\mu(F)\le \log q-
 \min\left\{2\left(\frac{mh}{(N-1)(h+d)}\right)^2,
                      \log\frac{q\ell}{N}\right\}<\log q. \tag{E1}
\]
This includes adaptive and time-dependent prefixes with arbitrary clocks, provided the final draw given the intermediate state is fresh, i.e. independent of the previous history. The strict inequality below \(\log q\) also holds for **every** stochastic \(K\) with \(\operatorname{diag}(KA)=0\) and \(\mu K=\mu\), with no length restriction.

*Proof.* Put \(Q=KF\). Its outputs are old and it avoids diagonal hits, by freeness in the short case. A marker start contributes at most \(\log(N/\ell)<\log q\). For an old start \(x\in B_i\), equality at \(\log q\) requires \(Q_x\) uniform on \(S\setminus\{x\}\), since \(N-1=qd\). No intermediate old vertex in \(B_{i-1}\) is allowed as it sends positive mass to \(x\).

For a short prefix, assign each marker the block of its parent. A transition advances this block by at most two, but entering a marker from its parent costs one step without advancing. Equivalently, a passage from old to marker, through any marker steps and back to old, advances by one or two plus the number of marker steps, at cost two plus that number. Consequently a reachable intermediate marker has parent block \(B_{i+j}\) with \(0\le j\le q-2\). Its old outputs miss \(B_i\). Writing \(t=K_x(B_i)\) gives
\[
 Q_x(B_i\setminus\{x\})=th/d,\qquad Q_x(B_{i+2})\le 1-t.            \tag{E2}
\]
The target masses are \(h/d\) and \(m/(N-1)\), since \(m-1=qh\). Thus total variation \(e\) from the uniform target satisfies \(1-t\le ed/h\) and \(m/(N-1)\le e+1-t\). The entropy deficit is the divergence from that target and is at least \(2e^2\). Indeed grouping by a set attaining total variation only lowers divergence by convexity of \(s\log s\), and binary divergence in its first mass has vanishing value and derivative at the reference mass and second derivative at least four. This proves (E1).

For a stationary unrestricted prefix, any marker mass in \(\mu\) gives strict loss already. Otherwise \(K_x(Z)=0\) for all active \(x\), so (E2) again applies there. This proves the assertion. The strict gap is uniform also over stationary pairs by compactness of their closed feasible set and continuity. Replacing \(\pi\) by positive weights tending to it therefore still defeats all such pairs, even when chosen afresh for each weight. The same continuity argument applies to the compact set of short prefixes. \(\square\)

**Channel entropy.** This excludes the fresh constructions of [Pillar 21, §§5.4, 6–7](../astra_datg21_channel_entropy_renyi_information_allq/report.md), including the optimized stationary tests (16)–(18). Here are the implications in detail. Under \(X\sim\mu,\ U\mid X\sim K_X,\ Y\mid U\sim F_U\), write \(\nu=\mu K\). The chain rule obtained by expanding the joint probabilities gives
\[
 h_\mu(KF)-h_\nu(F)=I(U;Y\mid X)
 \ge C_K(\mu):=\sum_z\min_{y\in O(z)}
       \sum_{x:\mu_x K_{xz}>0}\mu_xK_{xz}
                 \log\frac1{K_x(I(y))}.                              \tag{E3}
\]
Indeed conditional on \(x,y\) the posterior of \(U\) lives on \(I(y)\), so its divergence from \(K_x\) is at least the log cost of restricting to that set, by subtracting the divergence to the conditional law there. Average and minimize per intermediate row. This proves the implication for (17) with \(\nu=\mu\), as well as for any stronger lower estimate of that quantity. In particular a matrix \(T\ge0\) with row sums \(q\) and \(TA\le J-I\) would give \(K=T/q\) with every nonempty logarithm at least \(\log q\). Use a stationary \(\mu\), which exists by taking a convergent subsequence of Cesàro averages of iterates of any law. Its shift changes the average by at most \(2/N'\) in \(\ell^1\) for \(N'\) terms. The collision test (18) implies the same gain by \(h_\mu(Q)\ge-\log\sum_{x,y}\mu_x Q_{xy}^2\), by Jensen.

For (16), take \(\nu=\mu\). On the active support write \(K^*_{zx}=\mu_xK_{xz}/\mu_z\) and \(u_y=\mathcal L(U\mid Y=y)\). Then \(\mathcal L(X\mid Y=y)=u_yK^*\), and the gain is
\[
 I(U;Y)-I(X;Y)=
 \sum_{y:\Pr(Y=y)>0}\Pr(Y=y)
       [D(u_y\Vert\mu)-D(u_yK^*\Vert\mu)].                           \tag{E4}
\]
This follows by writing mutual information as the average posterior divergence. Each \(u_y\) lives on \(I(y)\), exactly the domain of the proposed lower bound \(\log q\). Thus none of these tests can succeed. No claim is made here for history-dependent couplings of the **last** draw.

**Schrödinger bridges and transport.** In [Pillar 28, Theorem 3](../astra_datg28_directed_optimal_transport_sinkhorn_schrodinger_allq/report.md), let \(\operatorname{diag}(u)M\operatorname{diag}(b)\) be doubly stochastic with positive factors. Such factors exist here. Minimize \(\sum_x\log\sum_y M_{xy}\exp(z_y-z_x)\) pinning one coordinate. All terms are nonnegative by the loops, and a simple path from a minimum to a maximum makes the sum at least the oscillation, hence a minimum exists. Set \(b=\exp z\) and \(u_x=1/(Mb)_x\). The derivatives equal column sums minus one, vanishing also at the pinned coordinate by translation invariance. Now \(p_x=u_x\min_{y:M_{xy}>0} b_y>0\) satisfies \(M^\top p\le\mathbf1\) by the column sums. Since \(M\pi\ge\mathbf1\) strictly on \(Z\), the local scaling bound obeys
\[
 L_-=\sum_x p_x < p^\top M\pi\le1.                                  \tag{E5}
\]
Even the uniform-row geometric-mean test fails, since \(M\pi\) already gives a product strictly above one, persisting for nearby positive weights.

Both moving-input tests (26),(27) of its Theorem 6 fail for **all** choices of short prefix and input. Write \(s=\mu(Z),\ t=\nu(Z),\ a=\log(N/(N-1)),\ b_0=\log(\ell/d)>a\). The entropy ceilings used above and (E3) give
\[
 C_K(\mu)\le\log q+sa-tb_0.                                         \tag{E6}
\]
Each proposed charge is at least \(c|s-t|\) with \(c>a\). Indeed the directed unit-edge transport cost and total variation both dominate \(|s-t|\), by the mass crossing the cut. In (27) the total variation coefficient \(\log\max_x |O(x)|\) suffices by itself. In (26) the required upper bound on directed increments of \(\log\sum_{y\in O(x)}e^{z_y}\) includes \(z=0\). For \(r=1\) take an old-to-marker arc, and for \(r=2m\) a marker-to-old arc. The outdegree ratios are at least
\[
 \frac{2m}{d+1},\qquad \frac{d+2m}{2m},
\]
respectively, both above \(N/(N-1)\). For the first use \(2m-d-1=(q-1)h\ge1\) and \(N-1=qd>d+1\), for the second use \(d(N-1)>2m\). Thus \(sa-tb_0-c|s-t|<0\) unless \(s=t=0\). In that case the two input entropies of \(F\) coincide and (E1),(E3) give strict failure as well.

**Bakry–Émery and heat tests.** Both tests of [Pillar 29, Theorem 7](../astra_datg29_directed_markov_semigroups_bakry_emery_mlsi_allq/report.md) fail, regardless of the auxiliary stationary arc walk \(R\), the partition or the time. To see the implication let \(\mu>0\) be the stationary law, let \(K\) be any mixture of the first \(q\) powers starting at zero, and write \(f_y=u_y/\mu\) for the posterior densities in (E4). Then \(u_yK^*/\mu=Kf_y\) coordinatewise. With \(E(f)=\mu(f\log f)\) on densities and \(E_{\mathcal C}(f)=E(f)-E(\mathbb E_\mu[f\mid\mathcal C])\), the latter difference is the sum of within-cell divergences weighted by the posterior cell masses, by expansion. Conditioning on \(I(y)\) in each cell as in (E3) gives
\[
 \mathbb E_Y E_{\mathcal C}(f_Y)\ge B_{\mathcal C}:=
 \sum_x\mu_x\log\frac1{\max_{y\in O(x)}\mu(I(y)\mid\mathcal C(x))}.
\]
Consequently test (28), which requires \(E(f)-E(Kf)\ge c E_{\mathcal C}(f)\) with \(c B_{\mathcal C}\ge\log q\), contradicts (E1),(E4). This excludes curvature and commutator estimates used to establish that test.

For (27) set \(H_t=e^{t(R-I)}\) and let \(\rho\) be the infimum of \(-\mu[((R-I)f)\log f]/E(f)\) on positive nonconstant densities. Differentiation along the semigroup gives \(E(H_tf)\le e^{-\rho t}E(f)\) by integration and continuity at zero coordinates. For the full Poisson prefix this implies \(I(X;Y)\le e^{-\rho t}I(U;Y)\) by the posterior formula. The Poisson expansion is immediate from the exponential series. Reveal whether the jump count is below \(q\), of probability \(a_t\). This bit is independent of \(X\) and adds at most its binary entropy \(H_2(a_t)\) to the information about \(X\), by the chain rule. Hence \(a_t I_{\rm early}(X;Y)\le e^{-\rho t}I(U;Y)+H_2(a_t)\). Both conditional regimes preserve \(\mu\), so \(I(U;Y)\) stays fixed and dominates the one-cell bound \(B_0\). The proposed inequality \((a_t-e^{-\rho t})B_0\ge a_t\log q+H_2(a_t)\) would give early gain at least \(\log q\), again impossible.

**Why the unrestricted comparisons must tie.** For any sinkless graph the free channel threshold and fully optimized bridge threshold are each equivalent to weighted CH. Here are direct proofs to specify the boundary of the separations.

* For an arc channel \(P\), demand some law \(\mu\) and off-diagonal stochastic \(Q\) with \(\mu P=\mu Q\) and entropy gain at least \(\log q\). A dual probability \(p\) with \(M^\top p\le\mathbf1\) is never a point mass, by sinklessness. Solve \(x_j=\sum_i p_i(1-x_i)P_{ij}/(1-p_j)\). The right side maps the unit cube into \([0,1/q]^n\) and contracts in sup norm by \(1/q\), by the dual inequalities. Iterates converge by geometric summation. Clearing denominators and summing gives \(\sum_j x_j=1\). Put \(\mu_i=p_i(1-x_i)/(1-p\cdot x)\) and \(Q_{ij}=\mathbf1_{i\ne j}x_j/(1-x_i)\). The two outputs coincide, with law \((1-p_j)x_j/(1-p\cdot x)\). Since \(\log Q_{ij}\) splits on the active support into a row and a column term, the gain equals the divergence of the two joint laws, in the order \(P,Q\). At output \(j\) the first posterior lives on \(I(j)\) and the second is \(p\) conditioned off \(j\). This costs at least \(\log q\) by \(q p(I(j))\le1-p_j\). Conversely if CH fails, choose positive weights \(w\) with every score above one by perturbation in the simplex. Use \(P_{ij}\propto A_{ij}w_j\) in each row. The entropy bound for \(Q_i\) relative to \(w\) conditioned off \(i\), followed by cancellation of the matched output averages of \(\log w\), gives gain at most \(\sum_i\mu_i\log[(1-w_i)/w(O(i))]<\log q\).
* For fixed row law \(p\), maximizing the corrected bridge \(\mathbb E\log M_{XY}-I(X;Y)\) over all supported joint tables with that row law gives \(\sup_{w>0,\ \sum w=1}\sum_i p_i\log(Mw)_i\). Indeed expand each logarithm by Gibbs maximization over a row distribution (subtract its divergence to the normalized weighted row), then maximize the output average of \(\log w\), yielding minus the output entropy by the same divergence identity and approximation at zeros. Minimizing over \(p\) gives \(\log v_q\). Indeed \(v_q\ge1/n\) by uniform input, and a maximizing primal law approached by positive laws supplies the lower bound, and Jensen with a minimizing dual law supplies the upper bound.

For the specific final channel \(F\) on the four examples there is a particularly simple unrestricted response. Use \(\mu=\pi\) and, from each old site, the uniform row on all other old sites. Complete the marker rows arbitrarily off-diagonal. Regularity of the old graph gives the same output \(\pi\) under both channels. The gain is \(\log((N-1)/d)=\log q\), whereas (E1) rules out attaining it by any short fresh prefix.

Thus the obstructions concern genuine restricted sufficient conditions. A strict separation from either unrestricted formulation would contradict the displayed equivalences.

## 8. Score-coupled mean-field games

### 8.1. The transport equation, existence and the master equation

A player pays for congestion at the current site and in its directed field of view. Movement has its own entropy price. All players are individually negligible. In particular, a single deviation leaves the anticipated population trajectory unchanged. This is different from changing a population strategy in a finite matrix game.

Write laws as columns. Assume every vertex has a successor for conservative transport. At a sink one can instead stop, with zero continuation cost and the mass removed after the current charge. Equivalently send the mass to an absorbing cemetery of zero charge, outside the digraph. In that convention restrict \(M\) to the live coordinates, adjoining a zero row and column on the cemetery. This extension applies to the finite-horizon formulas below. Irreducibility assertions concern strong digraphs with at least two vertices.

Let \(K_i\) be uniform on the successors \(O(i)\) and \(\tau\ge0\). Write
\[
 H_i(b)=\min_{p\in\Delta(O(i))}\{p\cdot b+\tau D(p\Vert K_i)\},
 \qquad \mathcal P_i(b)=\arg\min_{p\in\Delta(O(i))}\{p\cdot b+\tau D(p\Vert K_i)\}.
 \tag{G1}
\]
At positive temperature the row is \(P_{ij}=K_{ij}e^{-b_j/\tau}/\sum_l K_{il}e^{-b_l/\tau}\) and \(H_i=-\tau\log\sum_l K_{il}e^{-b_l/\tau}\). Substitution into (G1) leaves the excess \(\tau D(p\Vert P_i)\), nonnegative by \(\log x\le x-1\) and zero only at \(P_i\). At zero temperature any law on minimizing successors works. In either case \(H\) preserves order, commutes with constant addition and is sup-norm nonexpansive by comparison of the same actions.

The discrete backward Hamilton–Jacobi–Bellman and forward Kolmogorov equations, with prescribed initial law \(a\) and continuous terminal charge \(B\), are
\[
 u_T=B(w_T),\qquad u_t=Mw_t+H(u_{t+1}),\qquad
 P_{t,i}\in\mathcal P_i(u_{t+1}),\qquad
 w_0=a,\quad w_{t+1}=P_t^\top w_t .
 \tag{G2}
\]
Backward induction proves optimality against every history-dependent deviation by conditioning on its next move. The last equation is consistency of the resulting law. For a periodic game of period \(l\) replace \(u_t\) on the left of the backward recursion by \(\lambda\mathbf1+h_t\), replace \(u_{t+1}\) throughout by \(h_{t+1}\), and take indices modulo \(l\) with no endpoint data. The stationary game has \(l=1\). Telescoping the Bellman inequalities over \(N\) moves shows that every policy costs at least \(N\lambda-O(1)\), and the specified rows attain \(N\lambda+O(1)\), since the periodic biases are bounded.

**Existence.** The finite game has a solution for every horizon. The stationary game has a solution on every strong graph as above. Both assertions include zero temperature.

*Proof.* We give the finite-dimensional fixed-point argument for completeness. For a continuous self-map \(F\) of a simplex, triangulate by repeated barycentric subdivision. A subdivision consists of the simplices of barycentres of nested nonempty faces. Indeed, ordering the barycentric coordinates from largest to smallest writes a point as a convex combination of the barycentres of the corresponding initial segments, with coefficients the successive coordinate drops times the segment sizes, using zero as the last comparison. Ties give shared faces. The new mesh in dimension \(d>0\) is at most \(d/(d+1)\) times the preceding one, since the barycentre of a larger face contains the smaller one's barycentre with weight at least \(1/(d+1)\). Absent a fixed vertex, label each vertex \(x\) by some \(i\) with \(x_i>F_i(x)\). Its label belongs to its face. The number of fully labelled small \(d\)-simplices is odd. This holds for a point. In dimension \(d\), count incidences with facets labelled by all of \(0,\ldots,d-1\). Interior facets count twice, and the eligible boundary facets lie on the face opposite \(d\) and count oddly by induction. A small simplex contributes once if fully labelled, twice if it has exactly the first \(d\) labels, and zero otherwise. Passing to a converging subsequence of fully labelled simplices of vanishing mesh gives \(x_i\ge F_i(x)\) for every \(i\), hence equality by summation.

For \(\tau>0\) guess a law on \(V^T\) for times \(1,\ldots,T\), read off its marginals, and solve backward with \(w_0=a\). Send the guess to the path law produced by the unique optimal rows started from \(a\). This continuous simplex map has a fixed point. The case \(T=0\) is immediate.

For the stationary problem fix \(w\), write \(f=Mw\) and solve \(b=f+H(\alpha b)\) for \(0<\alpha<1\). Iteration from zero converges by the geometric bound on successive differences. Since \(0\le f_i\le q\), we have \(0\le b_i\le q/(1-\alpha)\). Following a simple path to any other state gives
\[
 b_i-b_j\le (n-1)(q+\tau\log n).
 \tag{G3}
\]
Indeed a deterministic row costs at most \(\tau\log n\) in entropy and discounting \(b_j\ge0\) only decreases it. Subtract \(b_o\) at a fixed root and take a subsequential limit as \(\alpha\uparrow1\), also passing to the limit of \((1-\alpha)b_o\). This gives \(\lambda\mathbf1+h=f+H(h)\), \(h_o=0\). For \(\tau>0\) the pair is unique. Compare two solutions at a maximum and a minimum of the bias difference to obtain equality of the constants. At a maximum, equality in the comparison forces every successor to be a maximum, by strict increase of \(H_i\) in each successor coordinate. Strong connectivity propagates the equality. Compactness from (G3) and uniqueness imply continuity in \(w\).

The optimal stochastic matrix is positive on all arcs. An invariant law exists by taking a limit of subsequences of Cesàro averages of iterated laws, whose shift changes the average by at most \(2/N\) in \(\ell^1\). Every invariant law is positive by propagation. Subtract the largest multiple of one invariant probability that leaves the other nonnegative. The remainder has a zero coordinate and is invariant, hence vanishes. Thus the law is unique and continuous in \(w\) by compactness. The simplex fixed-point argument applied to this response law gives stationary consistency. Finally let \(\tau\downarrow0\) in either game. Bounds (G3) or finite backward induction give compactness of normalized values, and laws and rows are compact. Since \(0\le D(p\Vert K_i)\le\log n\), all limiting rows minimize the hard problem. This proves both assertions. \(\square\)

The finite-state **master equation** is implicit even in discrete time. Define \(\mathscr U_T(w)=\{B(w)\}\) and use the correspondence
\[
 \mathscr U_t(w)=
 \left\{Mw+H(b)\ \middle|\
 y=P^\top w,\quad b\in\mathscr U_{t+1}(y),\quad P_i\in\mathcal P_i(b)\right\}.
 \tag{G4}
\]
Here \(y,b,P\) range over compatible triples. Cutting an equilibrium after its first step gives membership. Conversely attach a continuation witnessing membership at \(y\). This proves exactness by induction, including at a bifurcation. For a single-valued branch write \(U_t(w)=Mw+H(U_{t+1}(y))\), with \(y\) solved simultaneously. In the stationary master equation add \(\lambda\mathbf1\) to the left and suppress the time indices. A stationary master solution on an invariant region need not extend to the whole simplex.

There is also a differential form of the discrete recursion. On a differentiable soft branch let \(P=P(b)\), \(b=U_{t+1}(y)\) and
\[
 L_w=\tau^{-1}\sum_i w_i\big(\operatorname{diag}P_i-P_i^\top P_i\big).
\]
For a tangent perturbation \(\xi\) of \(w\) the next-law perturbation \(\eta\) and the value variation satisfy
\[
 (I+L_w DU_{t+1}(y))\eta=P^\top\xi,\qquad
 DU_t(w)\xi=M\xi+P\,DU_{t+1}(y)\eta .
 \tag{G5}
\]
Indeed \(DH=P\) and differentiating the normalized exponentials gives the negative row covariance divided by \(\tau\). This proves (G5) without assuming the displayed linear system is invertible.

### 8.2. What the game measures about weighted CH

The maximized minimum **current** charge is \(v_q(D)\). Equivalently, with an agent free to choose its entry site, subtract the optimally priced continuation at each site before choosing the cheapest entry. Across initial laws and any corresponding finite equilibria with \(T\ge1\) this gives
\[
 v_q(D)=\max_{w_0}\min_i\{u_{0,i}-H_i(u_1)\}.
 \tag{G6}
\]
Existence for every \(w_0\) and (G2) prove the formula. With zero terminal charge and one step there is no subtraction. This free-entry experiment differs from charging a player constrained to remain on the network for a long time.

In fact let \(\mathcal C\) be the convex hull of the uniform laws on directed simple cycles in a strong graph. Let \(\gamma(w)\) be the optimal hard average cost against a population frozen at \(w\). Then
\[
 \gamma(w)=\min_{p\in\mathcal C}p^\top Mw,\qquad
 v_q(D)\le \Gamma:=\max_w\gamma(w)
 =\min_{p\in\mathcal C}\max_j(M^\top p)_j .
 \tag{G7}
\]
To see the first equality, erase cycles successively from any path, leaving fewer than \(n\) steps. Each erased cycle costs at least its length times the minimum cycle mean, which is attained asymptotically by reaching and repeating a minimizing cycle. The rest follows from finite minimax and \(\mathcal C\subseteq\Delta\). Equality with \(v_q\) holds exactly when a minimizing dual belongs to \(\mathcal C\), by attainment. At hard stationarity \(w\) itself is in \(\mathcal C\) and \(\lambda=w^\top Mw=\gamma(w)\). Indeed, the edge masses \(w_iP_{ij}\) form a circulation. Trace positive edges until a cycle closes, subtract its minimum flow around that cycle, and repeat. Each subtraction kills an edge, and the resulting decomposition weighted by cycle lengths gives the asserted law. Averaging the Bellman equation proves the identity. With soft rows add \(\tau\sum_i w_iD(P_i\Vert K_i)\) to \(w^\top Mw\). Neither a single equilibrium nor an uncontrolled orbit effects the maximization in (G6).

**Strict gap at the CH threshold.** Let \(L=q+1\). Add \(0\to2\) to the forward cycle on \(0,\ldots,L\). It is strong and its only simple cycles have lengths \(L,L+1\). Write \(m=p_1\) for a convex combination of their laws. All other coordinates are \((1-m)/L\) and \(0\le m\le1/(L+1)\). The load at \(2\) is \((q+1)(1-m)/L+qm\ge1\), and \(m=0\) attains maximum load one. Thus \(\Gamma=1\). Yet \(v_q<1\). Take \(m=1/(4L)\), order the short cycle as \((s_0,\ldots,s_{L-1})=(2,3,\ldots,L,0)\), and prescribe
\[
 c=(q+1-m)/L,\qquad
 p_1=m,\qquad p_{s_k}=\frac{c}{q+1}-\frac{qm(-q)^k}{1-(-q)^L}.
 \tag{G8}
\]
The final term has absolute value at most \(qm/(q-1)\le2m\) by the geometric bound \(q^L-1\ge(q-1)q^{L-1}\). Hence the coordinates are positive. Substituting yields load \(c\) on the short cycle, including the extra \(qm\) at \(2\). Summation of those equations gives total short-cycle mass \((Lc-qm)/(q+1)=1-m\). Load at \(1\) is strictly smaller than at \(2\), their difference in the order \(2\) minus \(1\) being \(p_2+(q-1)m\). This proves strictness with a positive dual.

### 8.3. Lasry–Lions monotonicity and exact equilibrium tests

**Classification.** Put \(Q(z)=z^\top Mz\). The Lasry–Lions condition for the score is \(Q(z)\ge0\) whenever \(\sum_i z_i=0\), since small multiples of all such vectors are differences of laws. For \(q>2\) it holds exactly on edgeless graphs. For \(q=2\) it holds exactly when the underlying undirected graph is a disjoint union of cliques. Strict monotonicity holds exactly on edgeless graphs.

*Proof.* On an edge \(ij\) the vector \(e_i-e_j\) has form value \(2-q\). In the borderline case the symmetric part \(S\) is the identity plus the underlying adjacency matrix. If positivity on the tangent space holds, polarizing at the null vector \(e_i-e_j\) forces \(S(e_i-e_j)\) perpendicular to that space. Its \(i\)-coordinate vanishes, so it is zero. Thus adjacent vertices have identical closed neighborhoods, and propagating along paths makes components cliques. Conversely each clique contributes the square of its coordinate sum. The identity matrix on an edgeless graph gives strictness. \(\square\)

For uniqueness one can restrict the test to differences of attainable laws. The precise identity explains this refinement. Write
\[
 R_i(p;b)=p\cdot b+\tau D(p\Vert K_i)-H_i(b),\qquad
 D_t=(w_t-\bar w_t)^\top(u_t-\bar u_t)
\]
for two solutions, with bars on the second. Then
\[
 \begin{split}
 D_t-D_{t+1}={}&Q(w_t-\bar w_t)\\
 &+\sum_i\{w_{t,i}R_i(P_{t,i};\bar u_{t+1})
       +\bar w_{t,i}R_i(\bar P_{t,i};u_{t+1})\}.
 \end{split}
 \tag{G9}
\]
To prove this, subtract the backward equations, evaluating both at the first optimal policy and restoring the excess for the second. Pair with \(w_t\). Interchange solutions and add. The forward equations give exactly \(D_{t+1}\). In the periodic setting constants disappear when paired with differences of laws, so the identity holds with biases too.

With the same initial law, \(D_0=0\). For a monotone terminal map \(B\), meaning \((a-b)^\top(B(a)-B(b))\ge0\), we have \(D_T\ge0\). If \(Q\) is nonnegative on all differences at each running time, every excess on a used row vanishes. At \(\tau>0\) this forces identical occupied rows and hence by forward induction identical laws. The backward equation then gives identical values and all rows. At \(\tau=0\) strict positivity on distinct law pairs, including strict terminal monotonicity, gives identical laws and values, allowing tied rows. The same summation over a full period starts and ends at the same pairing. In particular, for positive temperature and stationarity on a strong graph, nonnegativity on \(\mathcal C-\mathcal C\) suffices. Both laws have full support, hence the same rows, the same invariant law and the same normalized frozen bias and constant. A directed cycle of length greater than \(\max(q,3)\) has a unique stationary law and unique normalized bias despite failing global monotonicity, since movement is forced.

**Uniqueness at high temperature without a sign condition.** Suppose the terminal map is \(L_B\)-Lipschitz from \(\ell^1\) to \(\ell^\infty\). The finite game has a unique solution whenever
\[
              \tau>T L_B+qT(T-1)/2 .                              \tag{G9a}
\]
On a strong graph put
\[
 \sigma=\frac1{n(3n)^{n-1}},\qquad H_*=(n-1)\sigma^{-(n-1)}.
 \qquad \tau>4qH_*^2                                               \tag{G9b}
\]
The last inequality suffices for a unique normalized stationary equilibrium. Both statements include convergence by iterating the frozen response on laws. The stationary threshold is coarse and allows periodic graphs.

*Proof.* The soft row as a function of continuation \(b\) has Lipschitz constant \(1/\tau\) from sup norm to \(\ell^1\). Its derivative along \(v\) has norm \(\mathbb E|v-\mathbb Ev|/\tau\) under that row, at most \(\|v\|_\infty/\tau\) by the variance bound and Cauchy–Schwarz. Integrate along a line. For the finite path response take \(D\) to be the largest \(\ell^1\) difference between guessed laws at any time. Each score difference in sup norm is at most \(qD\), since the matrix entries are at most \(q\). Backward nonexpansion bounds the continuation difference at step \(t\) by \((L_B+q(T-t-1))D\). Propagating the two policies from the same initial law adds at most the maximum row discrepancy at each step, since a stochastic kernel contracts \(\ell^1\) by the triangle inequality. Summing gives the contraction factor in (G9a) after division by \(\tau\).

For stationarity suppose \(\tau\ge q\), implied by (G9b). Every optimizing row has mass at least \(\sigma\) per arc by (G3), because the bias oscillation divided by \(\tau\) is at most \((n-1)(1+\log n)\) and \(\exp(1)<3\) by summing the factorial series with \(k!\ge2^{k-1}\) for \(k\ge1\), strictly for \(k\ge3\). The same bound holds for soft rows at convex interpolations of any two normalized biases, and for their averages. For any such kernel the mean time to hit the root is at most \(H_*\). Indeed each block of \(n-1\) moves has conditional success probability at least \(\sigma^{n-1}\) by a simple path. Sum the geometric tail. Consequently if \(b-Qb=f\) and \(b_o=0\) for this kernel, then \(\|b\|_\infty\le H_*\|f\|_\infty\). Iterate up to first hitting or a deterministic cutoff and pass to the limit, the bounded terminal remainder vanishing by the tail bound.

Compare two frozen solutions at laws distance \(D\) in \(\ell^1\). By (5) the constants differ by at most \(qD\). Subtraction of the equations for their biases gives a Poisson equation for the difference, with kernel the average of the soft rows along the segment by \(DH=P\), and right hand side bounded by \(2qD\). Therefore the normalized biases differ by at most \(2qH_*D\) and the maximal policy row discrepancy is at most \(2qH_*D/\tau\). For the invariant laws \(\pi,\bar\pi\) of \(P,\bar P\), solve \(b-Pb=f-(\pi^\top f)\mathbf1\), \(b_o=0\), with \(\|f\|_\infty\le1\), as in §2.3. Then \(\|b\|_\infty\le2H_*\) and
\[
    (\bar\pi-\pi)^\top f=\bar\pi^\top(\bar P-P)b .
\]
Taking the supremum, attained by the signs of the coordinate differences, gives \(\|\bar\pi-\pi\|_1\le4qH_*^2D/\tau\). The contraction in each case gives convergence by geometric summation of successive differences in the closed set of probability vectors, and two fixed points cannot have positive distance. \(\square\)

There are also exact solution tests outside these sufficient regimes.

* In a periodic hard problem fix a period, normalize \(h_{0,o}=0\), and choose a nonempty set \(S_{t,i}\subseteq O(i)\) per row. Use variables \(w_t\), nonnegative edge flows \(J_t\), \(h_t\) and \(\lambda\). Require probability laws, row and column sums \(w_t,w_{t+1}\) for \(J_t\), and support in \(S_{t,i}\) on each row. Impose
\[
 \lambda+h_{t,i}\le (Mw_t)_i+h_{t+1,j}\quad(j\in O(i)),
 \qquad \text{equality for }j\in S_{t,i}.
 \tag{G10}
\]
The union of these finitely many polyhedra, projected to the variables of interest, is exactly the solution set. Divide used rows by their masses and choose arbitrary laws on the designated sets elsewhere. Conversely take the sets of minimizing successors. Uniqueness of any selected coordinates is equivalent to coincident finite upper and lower bounds on each over this union. A law of least period \(l\) requires that for each proper divisor \(d\) some coordinate differs at times \(t,t+d\). One can enumerate the coordinate and sign choices, requiring all selected differences to exceed a common strictly positive margin. This is a finite linear feasibility test, since a finite set of strict inequalities has a positive minimum slack at any witness. The finite version deletes \(\lambda\), fixes the endpoints as in (G2), and is polyhedral for an affine terminal charge.
* For soft stationarity on a strong graph let \(z_o=1\), \(z_i>0\). Form the matrix \(P_{ij}(z)=K_{ij}z_j/(Kz)_i\) and its unique invariant law \(\pi(z)\). Then normalized equilibria are in bijection with the positive roots of
\[
 (M\pi(z))_i+\tau\log\!\left(\frac{z_i}{(Kz)_i}\right)
       =\text{a common scalar }\lambda .
 \tag{G11}
\]
Indeed take \(h_i=-\tau\log z_i\) in (G1). For a prescribed period use \(z_t\) in the numerator and \(Kz_{t+1}\) in the denominator, normalize only \(z_{0,o}\), and impose \(w_{t+1}=P(z_{t+1})^\top w_t\) instead of substituting \(\pi\). This accounts for every branch without assuming irreducibility of the product over a period. A unique root gives uniqueness and distinct normalized roots give distinct normalized equilibria. For stationary solutions even the laws then differ by uniqueness of the frozen bias. This is an implicit test. An explicit phase diagram follows on a symmetry class.

### 8.4. Two different symmetry-breaking thresholds on the same graph

Take \(g=3q+1\). Vertices are \((i,s)\) with \(i\in\mathbb Z/g\) and lane \(s\in\{A,B\}\). From each vertex permit displacements \(1,2\) within its lane and \(1,2,3\) to the other lane. The unit moves make the digraph strong and through \(q\) steps the total displacement lies in \([1,3q]\), so it is \(\mathrm{QFree}(q)\). Put \(\sigma_A,\sigma_B\) for the uniform laws on the separate lanes. Consider solutions invariant under translation of \(i\). In a designated ordering of the lanes the law is \(x\sigma_A+(1-x)\sigma_B\), with labels understood in that ordering. We study both stationary solutions and solutions obtained by swapping the two lanes of the law and bias at every step. The latter use a moving ordering which swaps at each step. In both cases use the same two bias coordinates in the designated ordering, up to one common additive normalization.

**Theorem (two thresholds).** At positive temperature put \(\beta=(q-1)/(g\tau)\). The table counts normalized solutions with a fixed time origin in the indicated symmetry class. Equality at a threshold belongs to the one-solution regime for that row.

| Branch | Effective successor counts \((a,b)\) | One solution | Three solutions |
|---|---|---|---|
| Stationary | \((2,3)\) | \(\beta\le3\) | \(\beta>3\) |
| Lane swap each step | \((3,2)\) | \(\beta\le4/3\) | \(\beta>4/3\) |

The common solution has \(x=1/2\). The two extra swap solutions describe one nonconstant orbit of least period two, with the two choices of time origin. In particular, the onset of oscillation in this class precedes stationary multiplicity as temperature decreases.

*Proof.* The two costs in the current ordering are
\[
 f_A=\frac{(1+2q)x+3q(1-x)}g,\qquad f_B=f_A(1-x),
 \qquad f_A-f_B=-\frac{q-1}{g}(2x-1),
 \tag{G12}
\]
where \(f_A(1-x)\) denotes evaluation of the first affine function. Thus the quadratic form on the lane difference \(\sigma_A-\sigma_B\) equals \(-2(q-1)/g\). The count \(a\) is the number of arcs preserving the designated role and \(b\) the number changing it. For \(z=\exp(-(h_A-h_B)/\tau)\) the two role-change probabilities are \(b/(az+b)\) and \(bz/(bz+a)\). Each displacement carries a uniform phase law to a uniform phase law. Balancing the two flows and subtracting the two Bellman equations therefore give
\[
 x=\frac{z(az+b)}{az^2+2bz+a},\qquad
 \log\frac{z(bz+a)}{az+b}=\beta(2x-1).
 \tag{G13}
\]
Conversely, these equations give both balances exactly, with \(h_B=0\), \(h_A=-\tau\log z\) and \(\lambda=f_B-\tau\log((bz+a)/5)\).

Write \(t=(z-1)/(z+1)\) and \(k=(b-a)/5=\pm1/5\). Then \(2x-1=(1-k)t/(1-kt^2)\). Besides \(t=0\), the equation is
\[
 \beta=\frac{2(1-kt^2)}{(1-k)t}
       \left(\operatorname{arctanh}t+\operatorname{arctanh}(kt)\right).
 \tag{G14}
\]
The right side is even and grows strictly from \(2(1+k)/(1-k)\) to infinity on \(0<t<1\). Indeed integrate the geometric series for \(1/(1-t^2)\) on compact subintervals of \((-1,1)\). After removing the positive factor \(2/(1-k)\) the coefficient of \(t^{2n}\) for \(n\ge1\) is
\[
 \frac{1+k^{2n+1}}{2n+1}-\frac{k(1+k^{2n-1})}{2n-1}.
\]
It is positive for negative \(k\), and for positive \(k\) it is at least \(1/(2n+1)-(6/25)/(2n-1)>0\). Divergence follows from \(\operatorname{arctanh}t=\frac12\log((1+t)/(1-t))\). This proves the counts and exhausts the designated classes. No assumption that all equilibria inherit phase symmetry is used. \(\square\)

**An attracting periodic master branch at zero temperature.** In the hard game both pure lane laws are stationary equilibria, and alternating them gives a periodic equilibrium. The active cost is \(c_*=(1+2q)/g\) and the inactive cost is \(3q/g>c_*\). Take \(\lambda=c_*\), bias zero on the active lane and \((q-1)/g\) on the other. Every vertex can choose a successor in the next active lane, with uniform translation preserving its uniform law.

In fact the alternating orbit admits an optimal feedback attracting an open neighborhood in one step. Near \(\sigma_A\) prescribe next law \(\sigma_B\) and near \(\sigma_B\) prescribe next law \(\sigma_A\). Take disjoint relative neighborhoods and put \(U(w)=Mw-c_*\mathbf1\). The next bias vanishes precisely on the target lane. It remains to realize the prescribed next law. Write \(b_i=w_{i,A}+w_{i,B}\) and \(\epsilon_i=b_i-1/g\). From phase \(i\) send totals \(b_i/2+d_i\) and \(b_i/2-d_i\) to phases \(i+1,i+2\) of the target lane, splitting each source in these proportions. The required equations are
\[
 d_i-d_{i-1}=-(\epsilon_i+\epsilon_{i-1})/2 .
 \tag{G15}
\]
Their sum vanishes. Choose \(d_0=0\) and solve successively, so \(|d_i|\le g\|\epsilon\|_\infty\). If \(\|\epsilon\|_\infty<1/(4g^2)\), both totals are positive. These two displacements exist from either lane. The resulting feedback satisfies \(\lambda\mathbf1+U(w)=Mw+H(U(P(w)^\top w))\) throughout the neighborhoods, with strict preference for the target lane. This proves attraction for the stated selection. Other optimal splittings can behave differently. In particular the soft bifurcation count alone makes no stability assertion about a numerical best-response iteration.

### 8.5. Heterogeneous substitution of equilibria

Let \(D=G[H_1,\ldots,H_m]\) with nonempty children. Write \(w_i\) for the **unnormalized** vector in child \(i\), \(s_i=\mathbf1^\top w_i\), \(n_i=|H_i|\) and \(A_i=A_{H_i}\). Internal arcs retain their orientation, and a base arc gives the complete directed join. Thus the current charge and the global degree at \((i,x)\) are
\[
 f_{ix}=[(I+qA_i)w_i]_x+q\sum_{i\to j}s_j,\qquad
 d_{ix}=d_i^+(x)+\sum_{i\to j}n_j .
 \tag{G16}
\]
No internal irreducibility or positive internal degree is required. All base sums in this subsection refer to \(G\).

**Composition theorem.** In the soft game let \(b\) denote the next bias or value, \(z_{ix}=e^{-b_{ix}/\tau}\) and \(Z_i=\sum_x z_{ix}\). The following child equations coupled by scalar messages at each time are necessary and sufficient. Write \(w'_i\) for the next law in child \(i\) and \(u\) for the current value, including the constant \(\lambda\) on the left in the periodic convention.
\[
 \begin{split}
 B_{ix}^{\rm row}&=(A_i z_i)_x+\sum_{i\to j} Z_j,\qquad
 u_{ix}=f_{ix}-\tau\log(B_{ix}^{\rm row}/d_{ix}),\\
 r_{ix}&=w_{ix}/B_{ix}^{\rm row},\qquad R_i=\sum_x r_{ix},\\
 w'_{iy}&=z_{iy}\left((A_i^\top r_i)_y+\sum_{j\to i}R_j\right).
 \end{split}
 \tag{G17}
\]
Use the same boundary conditions as on the full graph. In the finite stopping convention a global sink contributes \(u_{ix}=f_{ix}\) and \(r_{ix}=0\), and its mass exits. For conservative transport every denominator is positive.

*Proof.* Every admissible outgoing edge to \((j,y)\) receives probability \(z_{jy}/B_{ix}^{\rm row}\), including the internal ones. Summing the edge masses into a vertex gives (G17), and summing the exponentials out of a vertex gives its Hamiltonian. Conversely these probabilities reconstruct all rows, verifying both equations and all endpoint conditions. Thus the interface sends child size, mass, exponential sum and the scalar \(R_i\) with their time indices. At nested joins sums of sizes, masses, exponentials and the global ratios \(r\) aggregate by ordinary addition. For each vertex the disjoint lists of external successors and predecessors at the successive levels partition its external neighbors. Hence iterating the interface with inherited external sums gives the identical equations for any grouping of the substitution. \(\square\)

At zero temperature transmit the minimum of the next bias in each target child as well as its minimizing set. The current Hamiltonian is the minimum of the internal successor minimum and the minima of reachable external children, ignoring empty lists. Route each source mass among the winning internal vertices and winning external children only. For a winning external child route the received mass arbitrarily on its minimizing set. The next internal law is the sum of these inflows and the internal transport. This is exact for laws and values. To retain individual policies keep the per-source splits on the minimizing sets, including a minimizing action at each unused row. Indeed a complete join offers every target vertex to every source, so a prescribed aggregate external split can always be realized by using the same proportions at the contributing rows. The same partition argument as above proves associativity with inherited alternatives. There is no claim that isolated child equilibria can just be concatenated.

For example, take a base forward cycle of length \(l>q\) with edgeless children of arbitrary sizes \(n_i\). On each child set \(w_{ix}=1/(l n_i)\). At every temperature the uniform outgoing policy is consistent, and a bias constant on each child satisfies
\[
 f_i=\frac ql+\frac1{l n_i},\qquad
 \lambda=\frac1l\sum_i f_i,\qquad h_i-h_{i+1}=f_i-\lambda .
 \tag{G18}
\]
The last differences telescope and every next value is constant on its successor set. This proves all equations, including at zero temperature.

## 9. When the entire risk curve misses the game

The experiment matters. We observe the value **at every starting vertex**, with the out-neighbor walk as reference and the score against the uniform population as reward. We allow every horizon, both ordinary extrema, and every risk parameter, including the linear limit. The terminal reward can be zero or, more generally, any function of the visible layer and type defined below. Even an additional time-dependent population that is uniform within each visible cell is allowed. The maximizing policy itself and the responses to arbitrary labeled terminal rewards are separate data. We give sharp recovery results for several precise ways of adding such data.

### 9.1. Two visible types and a hidden circulation

Fix \(g=q+1\), an integer \(d\ge3\), and \(1\le k\le d-1\). In each layer \(i\in\mathbb Z/g\) put \(d^2\) sites of type \(X\) and \(d^2\) of type \(Y\), numbered from zero in each type. Thus \(n=2gd^2\). All arcs advance one layer. Every \(X\) sends one arc to the \(Y\) with its own number. Every \(Y\) sends arcs to **all** \(X\)'s and to the \(d\) consecutive \(Y\)'s starting at its own number, cyclically. These arcs are public and fixed.

Privately identify the \(X\)'s in each layer with symbols
\[
 P_a\quad (a\in\mathbb Z/d),\qquad
 Z_{a,t}\quad(a\in\mathbb Z/d,\ 1\le t\le d-1).
 \tag{B1}
\]
The identifications are arbitrary bijections, independent across layers. The remaining arcs, all from \(X\) to \(X\), are specified by the following table. All targets are in the next layer.

| Source | Targets of type \(X\) |
|---|---|
| \(P_a\) | \(P_a,\ldots,P_{a+k-1}\) cyclically, and \(Z_{a,1},\ldots,Z_{a,d-k}\) |
| Any \(Z_{a,t}\) | All \(P_b\) |

Write \(D_k\) for any such realization. The vertices \(P_a\) are called primary. A private site \(Z_{a,t}\) is used if \(t\le d-k\), unused otherwise.

**Theorem B.1.** The \(D_k\) are strong of girth \(g\). Different \(k\)'s give nonisomorphic, non-opposite digraphs. With \(r=M\mathbf1/n\), put
\[
 r_X=\frac{1+q(d+1)}n,\qquad
 r_Y=\frac{1+q(d^2+d)}n,\qquad
 L(\theta)=\frac1\theta\log\frac{d e^{\theta r_X}+e^{\theta r_Y}}{d+1}.
 \tag{B2}
\]
The common risk-sensitive ergodic constant is \(L(\theta)\), with \(L(0)=(d r_X+r_Y)/(d+1)\). It is strictly increasing. The common zero-terminal risk-sensitive value at horizon \(T\ge1\) from a site of type \(c\) is \(r_c+(T-1)L(\theta)\). Nevertheless
\[
                     v_q(D_k)=\frac{1+qk}{gd}.
 \tag{B3}
\]
In particular \(D^+=D_{d-1}\) and \(D^-=D_1\) have a strict gap \(q(d-2)/(gd)\), approaching \(q/(q+1)\) at fixed \(q\).

*Proof.* Every vertex reaches every \(X\) two layers ahead. From an \(X\) use the matching then a \(Y\)-to-\(X\) arc, and from a \(Y\) first take a \(Y\)-to-\(Y\) arc. Prefix this route with any number of steps to choose the desired final layer. The matching then also gives access to every \(Y\). The layer clock forbids returns before \(g\), and the arcs \(P_a\to P_a\) between layers realize \(g\). Direct counting gives the following table.

| Target | Number per layer | Indegree | Number of incoming \(X\)'s |
|---|---:|---:|---:|
| Primary | \(d\) | \(2d^2-d+k\) | \(d^2-d+k\) |
| Used private | \(d(d-k)\) | \(d^2+1\) | \(1\) |
| Unused private | \(d(k-1)\) | \(d^2\) | \(0\) |
| \(Y\) | \(d^2\) | \(d+1\) | \(1\) |

The maximum indegree determines \(k\) and exceeds the common maximum outdegree \(d^2+d\). This proves the isomorphism assertions.

Each row of the reference walk has next-type law \((d,1)/(d+1)\), regardless of current type and private symbol. Consequently, conditional on the entire past, the next type has this fixed law. Successive types after the initial one are independent with that distribution. Taking the exponential moment of the sum gives (B2) and the stated horizon formula. The log of the moment for one new type has second derivative equal to the variance of \(r_c\) under weights proportional to \((d e^{\theta r_X},e^{\theta r_Y})\), strictly positive. Its secant slopes from zero are strictly increasing, with the tangent slope at zero obtained by differentiation. This also proves the curve is nonconstant despite the deterministic layer clock.

For the more general experiment, the score of a cell-constant population is cell-constant and common to the family. Indeed the current diagonal term is known and the next-cell arc counts are \((d,1)\) or \((d^2,d)\). The linear and exponential Bellman updates therefore preserve the common cell space, and so do the ordinary minimum and maximum since both next types are available. Induction works for time-dependent rewards, terminal data in this space and any common discount. In particular the ordinary zero-terminal values at unit discount are given by replacing \(L\) by \(r_X\) or \(r_Y\) for minimum or maximum, respectively. The same induction covers the one-step entropy optimization by the log-transform. Recording the absence of returns through step \(q\) adds a deterministic observation.

Finally take \(w=p\) uniform on the \(gd\) primary sites. At primary rows the score \(Mw\) is (B3) and at all other rows it is \(qd/(gd)\), strictly larger. The loads \(M^\top p\) are (B3) at primary columns, and at most \(q/(gd)\) elsewhere by the private incidences and the matching. Thus the same law supplies matching lower and upper bounds. Any optimal input must vanish off the primary set by the strict load gap, and must equalize all primary rows since \(p\) is positive there. On that set the score matrix has determinant congruent to one modulo \(q\), by reducing it to the identity. The solution is unique. Exchanging rows and columns proves uniqueness of the optimal row law too. \(\square\)

### 9.2. Sharp recovery by a marginal observation or by active probes

**Theorem B.2.** In the visible experiment above a single additional scalar suffices, even with unknown private identifications. Take the maximal marginal of the average one-stage population cost,
\[
 s=\max_j\left.\frac{d}{dt}\right|_{t=0+}
   \frac{\mathbf1^\top M((1-t)\mathbf1/n+t e_j)}n .
 \tag{B4}
\]
Writing \(\bar r=\mathbf1^\top r/n\), the recovery rule is
\[
 k=\frac{n(s+\bar r)-1}{q}-2d^2+d .
 \tag{B5}
\]
Zero added observations cannot suffice. Among binary queries comparing this marginal to chosen rational thresholds the exact worst-case number is \(\lceil\log_2(d-1)\rceil\).

*Proof.* Linearity makes \(s+\bar r\) the maximum column sum of \(M\) divided by \(n\). The indegree table proves (B5). There are \(d-1\) distinct possible answers (B3) for a single common visible record. A binary decision tree of depth \(b\) has at most \(2^b\) leaves. Bisecting the ordered list of remaining possible marginal values attains the lower bound, since (B5) is strictly increasing in \(s\) and all values are rational. \(\square\)

The maximum in (B4) is an aggregate observation. Its acquisition cost can be substantial. Here is a different sharp result when observations are made one site at a time.

**Theorem B.3.** Permit a probe at any labeled site \(j\), returning the entire one-stage score vector \(M e_j\). Equivalently one may query the one-step ordinary maximizing Bellman operator with terminal vector \(e_j\) and known running reward. Even given the complete public construction and all the common observations above, the minimum worst-case numbers of probes to recover \(v_q\) for unknown \(k\) and unknown private bijections are
\[
 \begin{array}{c|c}
 \text{deterministic adaptive}&d(d-3)+2\\
 \text{fixed in advance}&d(d-2)+1 .
 \end{array}
 \tag{B6}
\]
The result holds also for exact algorithms with a worst-case bound on every random tape and correctness on every tape.

*Proof.* Subtracting the diagonal and dividing by \(q\) returns the incoming column. A one-step maximum with the specified terminal gives the same column after subtracting the reward. A \(Y\) query is public. At an \(X\) target the table distinguishes the three possibilities from the column. A primary immediately gives \(k\). A used private column reveals its unique \(X\) predecessor, necessarily primary, so one further query suffices.

For the adaptive upper bound, query distinct \(X\)'s in one layer until one of these successes or until \(d(d-3)+1\) unused private columns have appeared. In the latter case only \(k=d-1\) has enough unused sites. For sharpness an adversary answers the first \(d(d-3)\) probes with public columns at \(Y\)'s and unused columns at \(X\)'s. These replies can be realized with either \(k=d-2\) or \(k=d-1\), using the common positions \(t\ge3\) in each layer. If the next query is a fresh \(X\), make it \(Z_{0,1}\) and choose any still unassigned \(X\) in the preceding layer to be \(P_0\). The two graphs give the same entire column there as well. Public or repeated probes require no assignment. The partial bijections extend since no layer has run out of positions. All remaining private choices may be made identically. Thus even this longer transcript admits two different values.

For the fixed upper bound probe \(d(d-2)+1\) distinct \(X\)'s of one layer. If no primary appears, write \(u,z\) for the numbers of used and unused replies. Two putative parameters \(k<l\) require \(u\le d(d-l)\) and \(z\le d(k-1)\), giving \(u+z\le d(d-2)\), impossible. For the lower bound, given any list of at most \(d(d-2)\) probes, put each queried \(X\) into a distinct position within its layer with \(1\le t\le d-2\). Complete the same private identifications for \(k=1,2\). Every queried private target has the very same unique \(X\) predecessor in the two realizations, and all \(Y\) columns are fixed. This proves sharpness. Fixing any random tape reduces the stated random version to the deterministic one. \(\square\)

**Scope of minimality.** If all labeled terminal rewards were part of the original value profiles, the one-step argument would already recover adjacency, so blindness under that interpretation is impossible. If arbitrary exact mixed scalar observations are allowed, even on an unknown labeled digraph a single bilinear measurement suffices. Number the vertices from zero, put \(B=q+1\), and normalize \(p_i\propto B^{ni}\), \(w_j\propto B^j\). Multiply \(p^\top Mw\) by the two known normalizers. The digit in position \(ni+j\) in base \(B\) is \(M_{ij}\), since each coefficient lies between zero and \(q\) and no two positions coincide. This recovers the whole matrix and hence the game. The example proves the zero-versus-one distinction on the class containing these graphs. Such a measurement carries many bits. Equations (B4)–(B6) quantify the cost under more specific observation rules without any digit encoding.


## 10. Reproduction and scope of the exact checks

Run [the standalone verifier](verify_astra_datg82.py) from the repository root.

```bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg82_directed_stochastic_control_hjb_mfg_allq/verify_astra_datg82.py
```

The recorded run used GNU time outside the verifier. It exited **0** in **10.65 s** wall time, with **24,588 KiB** peak RSS, zero warnings, empty standard error and zero bytecode cache artifacts in the deliverable directory. The program uses only the Python standard library. Arithmetic uses integers and fractions. Analytic inequalities and infinite families are proved above. Finite samples check their formulas independently of the limiting arguments.

| Test | Range | Exact checks |
|---|---|---|
| Bellman equations and substitution | \(2\le q\le12\) | Both discounted extrema, centered Poisson and slope equations, exponential conjugacy, optimal transport in time, eventual hard period, stopping slack and child responses |
| Interval and tower kernels | 55 intervals and 51 towers | \(d\in\{1,2,3,5,9\}\), \(g=q+1,q+2\), depths one through three subject to order at most 220, with \(2\le q\le12\) |
| First returns | 61 of those models of order at most 26 | Two exact tilts per model, the nonuniform population and normalized eigenvector, plus discounted hard schedules on all 106 models |
| Continuum | Same intervals and 11 additional mesh sizes | Exact cell integrals, displacement bounds, closing paths and the lower-density construction |
| Mean-field games | \(2\le q\le12\), 132 soft profiles | Two moving frames, six ratios per frame, hard feedback and local attraction, the tangent system, the strict cycle gap and heterogeneous transport |
| Marker families | 2,548 tuples, 32 full graphs, largest order 5,187 | All four cases for \(2\le q\le50,\ 3\le h\le15\) algebraically, full construction for \(h=3,\ 2\le q\le6\) and \(h=4,\ 2\le q\le4\) |
| Blind experiment | 98 graphs | \(2\le q\le8,\ 3\le d\le6,\ 1\le k<d\), all scores and loads, common type rows and moments, scalar and adversarial probe bounds |

**How the checks certify the finite statements.**

* For nonconstant risk, exponential coordinates are rational by design. For example a chosen positive vector \(z\) and radius \(\rho\) define multipliers \(\rho z_i/(Kz)_i\). Direct propagation checks (17) against separate evolution under the tilted kernel. In (16c) the two rational \(s\)'s are \(1/2\) and \(1+1/(2nd_{\rm out}^n)\). The checker solves the column resolvent and the hitting equations independently. Positivity of the reconstructed eigenvector proves that the corresponding tilt \(e^{\theta a}=1/\Phi(s)\) has the prescribed radius, as in §3.3. Thus no numerical root finder or logarithm is involved. Tower character cancellation is checked in integer residue histograms. An invariant histogram under addition of a nonzero digit has zero primitive-root sum since that translation multiplies the sum by a number different from one.
* The hard substitution check starts every distance at zero. After \(k\) simultaneous relaxations these are the best costs of walks of length at most \(k\) with unrestricted initial site, by splitting at the last edge. In the absence of a negative cycle, deletion of repetitions gives stabilization by \(n-1\) steps. Conversely a stable vector gives edge inequalities summing to nonnegative cost on every cycle. This explains the finite stopping rule for that check.
* For (21)–(25) use \(a(x)=1/2+2\min(x,1-x)\) on \([0,1]\). Its primitive there is \(x/2+x^2\) through \(1/2\), followed by \(1-(1-x)/2-(1-x)^2\), by differentiation and continuity. Windows centered at zero and at \(1/2\) give the minimum and maximum. Indeed a window of given length containing the smallest values has least integral, by comparing the two set differences of equal length, and likewise for the largest. Integration gives \(1/2+1/(2q)\) and \(3/2-1/(2q)\). For the mesh bound the program counts lattice choices for every residue with \(d=64L\), using the interval around \(s/L\) in §5.
* For (G5) use a one-step terminal map \(B(y)=M(y-K^\top U)\) at \(w=U\). The terminal value vanishes and the optimal kernel is \(K\). Taking \(\tau=4(1+q\max d_i)\) gives the strict contraction (G9a). The next-law derivative exists here. Indeed the response is smooth in both inputs, its derivative in the guessed next law has norm less than one by that same contraction, and changing the starting law by \(\epsilon\) in \(\ell^1\) changes the fixed point by at most \(\epsilon\) divided by one minus the contraction factor. Subtraction and first-order expansion therefore leave a remainder \(o(\epsilon)\). Inverting identity minus the response derivative by its norm-convergent geometric series proves the derivative formula. The check compares the solved system with direct differentiation of each row. For (G14) it checks the first 24 nonconstant series coefficients, the exact ratios \(1/3,2/3,1,3/2,3,7\), and lower bounds for the nonzero branches. For \(u=(R-1)/(R+1)\), \(R=z(bz+a)/(az+b)\), the expansion \(\log R=2\sum_{j\ge0}u^{2j+1}/(2j+1)\) follows by integrating a geometric series. After division by \(2x-1\) all terms are positive for \(z\ne1\), so even the tested 12-term partial sum supplies a rigorous lower bound.
* On every full marker graph the program checks the incidence conditions of the prime proof, the directed phases, the load and entropy ratios, the strict rational spectral witness where A fails, the stopping recursion through \(q+1\) and the row obstruction (E2) from the canonical old start. Block rotations and simultaneous rotations of the internal indices, carrying the omitted-site labels with them, send that start to any old site. For larger orders the stopping update after its first step uses the verified two-type counts. For orders at most 500 the program additionally checks all 273,188 unordered pairs across those graphs by closure. Every outside distinguisher of two members is forced into their module. Comparing each member with the first suffices by transitivity of equality. A previously certified pair inside the growing set already forces the whole graph. This justifies the early exits.
* The blind graphs use the canonical private labels. The program checks exact positive and negative exponential moments at \(\theta=\pm n\log2\) through horizon four after clearing a common scale, and the two hard horizons through five. It checks the indistinguishable full columns used by both adversaries in each layer, exhausts the fixed-query private count splits, and tests the digit recovery at \(d=3\). The induction on visible cells and the arbitrary relabeling arguments in §9 establish the unrestricted horizon and labeling assertions.

The two prices measure different restrictions on a row witness. In particular even on the same tight support the entropy expenditure can be above its budget, or the optimal stopping law can be approached at every large horizon without ever being attained. The four families isolate these possibilities. The remaining unrestricted problem is to produce a feasible row witness on every free graph, including when both constrained tests fail.

