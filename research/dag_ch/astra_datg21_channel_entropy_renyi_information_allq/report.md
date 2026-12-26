# Free inputs, posterior laws and the entropy of directed walks

**Directed Algebraic and Topological Graph Theory · Pillar 21 · All integer cutoffs \(q\ge2\)**

## Abstract

A single probability on the tails of a digraph gives a constructive solution of the common-output entropy problem for every arc channel. A linear solve determines the input. The entropy gain splits into a support term and a nonnegative divergence of reverse conditional laws. We compute the exact value and characterize all worst channels. On a hypothetical induced-minimal weighted failure the worst channel and its response are unique, at a critical coefficient strictly below \(q\).

We give two extensions to all Rényi orders. One uses a common potential and an auxiliary arc channel. The other tests the reverse channel after observing the arc event. The first has an exact variational transition at order one. Direct substitution of Arimoto conditional entropy fails at **every** other positive order, even on positive tight substitutions for every \(q\ge3\).

For walks, we separate marginal drift, time ambiguity and dependence of the last draw on the past. A directed overlap bound gives a weighted CH theorem applicable even when every adjacent pair of out-neighborhoods intersects. We construct strong prime graphs separating stationary and free inputs, homogeneous and time-dependent prefixes, fresh and correlated last draws, and reachable and unrestricted outputs. Unrestricted CH and unrestricted weighted CH remain open.

## 1. The critical coefficient

Take a finite nonempty simple loopless digraph with tail-row adjacency \(A\), order \(n\), successors \(O(i)\), predecessors \(I(j)\), and \(C=J-I\), where \(J\) is all ones. Write \(\Delta\) for probabilities, \(W=\sum_i w_i\) for the mass of a nonnegative vector and \(M_t=I+tA\). The condition `QFree(q)` excludes positive closed walks of length at most \(q\), equivalently cycles of these lengths by taking a shortest closed subwalk. In particular the graph is oriented. The graph statements are
\[
 \min_i(M_q w)_i\le W\quad(w\ge0),\qquad n\ge1+q\delta^+.            \tag{1}
\]
The first implies the second by uniform weights. The second on all free graphs is the contrapositive degree version of [`LiteralAllQCH q`](../../../LeanCH/DATG/Core.lean#L318). We use binary graphs throughout, distinct from the soft-kernel definition in that file.

A sink certifies (1) by itself. Assume sinklessness in channel problems. A stochastic matrix \(P\prec A\) may put zero on allowed arcs. Logarithms are natural, \(0\log0=0\), and a positive mass over zero in KL costs infinity. Put
\[
 h_\mu(P)=\sum_i\mu_i H(P_i),\qquad
 G(P)=\max_{\mu Q=\mu P,\ Q\prec C}\{h_\mu(Q)-h_\mu(P)\},\qquad
 \Gamma_q(D)=\inf_{P\prec A}G(P).
\]
The response includes \(\mu\in\Delta\). Its feasible set is compact and nonempty. The subscript records the intended comparison, since the game itself has no cutoff parameter. We use “optimal triple” in this nested sense. Changing \(P\) changes the feasible responses.

**Theorem 1.1 (value).** For a sinkless graph,
\[
\begin{split}
 r&=\exp\Gamma_q(D)
   =\inf_{w>0}\max_i\frac{(Cw)_i}{(Aw)_i}\\
  &=\max\{t\ge1:\exists p\in\Delta,\quad t p(I(j))\le1-p_j\ \text{for all }j\}\\
  &=\max\{t\ge1:v_D(t)\le1\},\qquad
 v_D(t)=\max_{w\in\Delta}\min_i(M_t w)_i.
\end{split} \tag{2}
\]
Thus \(r\ge q\) is equivalent to weighted (1). A coefficient \(t\ge1\) may be real. For an oriented graph \(r\ge2\).

*Proof.* First define \(r\) by the infimum over weights. The test at \(t\) says \(\min_i(M_t w)_i\le1\) on the simplex, by continuity from its interior. Separating the convex hull of the columns of \(M_t\) from the open orthant of vectors strictly above one gives the displayed \(p\). The separating normal is nonnegative by unboundedness and can be normalized to sum one. The converse follows by averaging. Separation at general levels gives \(v_D(t)=\min_p\max_j(M_t^\top p)_j\). The interval starts at 1 by \(A\le C\), ends at most at \((n-1)/\delta^+\), and \(v_D(r)=1\) by continuity. For orientation use \(w^\top M_2w\le1\) on the simplex.

Write \(P^w_{ij}=A_{ij}w_j/(Aw)_i,\ Q^w_{ij}=C_{ij}w_j/(Cw)_i\) for positive weights. Cancellation of the two output averages of \(\log w\) gives
\[
 h_\mu(Q)-h_\mu(P)=
 \sum_i\mu_i\big[D(P_i\Vert Q_i^w)-D(Q_i\Vert Q_i^w)\big].           \tag{3}
\]
Here \(D\) denotes KL. Substituting \(P^w\) bounds \(G(P^w)\) above by the largest log ratio in (2). The reverse bound follows from Theorem 2.1, or from \(Q=P\) if \(r=1\). \(\square\)

This refines the fixed-\(q\) equivalence of [Pillar 8, Theorem 11](../astra_datg8_directed_zeta_functions_and_dynamical_entropy_allq/report.md#7-the-precise-entropy-gap-for-weighted-ch). The implication from the order conjecture on **all** free graphs to the weighted conjecture on all of them needs a change of graph. A strict violation persists at positive integral masses \(a_i\) after perturbation and scaling. Replace \(i\) by the interval digraph on \(qLa_i+1\) vertices with forward steps \(1,\ldots,La_i\), completing all joins on old arcs. A short cycle is impossible inside a cell by summing steps, and one crossing cells would project to a short positive closed walk. The order is \(qL\sum a_i+n\) and the minimum degree at least \(L\min_i(M_q a)_i\). Large integer \(L\) contradicts the order bound. This is the reduction in [Pillar 8, Theorem 7](../astra_datg8_directed_zeta_functions_and_dynamical_entropy_allq/report.md#44-tight-twins-and-the-multiplicity-boundary).

## 2. Constructing the input and recognizing the worst channel

**Theorem 2.1 (linear construction and exact surplus).** Fix \(t>1\) and a certificate \(p\) from (2). For every \(P\prec A\) solve
\[
 x_j=\frac{\sum_i p_i(1-x_i)P_{ij}}{1-p_j}.                         \tag{4}
\]
The solution is unique, \(x\in\Delta,\ \max x_j\le1/t\). With \(Z=1-p\cdot x\), set
\[
 \mu_i=p_i(1-x_i)/Z,\quad Q_{ij}=C_{ij}x_j/(1-x_i),\quad
 \nu_j=(1-p_j)x_j/Z .
\]
Then \(\mu P=\mu Q=\nu\). Write \(U_j(i)=\mu_iP_{ij}/\nu_j\) and \(V_j(i)=\mu_iQ_{ij}/\nu_j\) on active columns. They satisfy
\[
 V_j=p(\cdot\mid i\ne j),\qquad
 h_\mu(Q)-h_\mu(P)
 =\sum_{\nu_j>0}\nu_j\left[
 \log\frac{1-p_j}{p(I(j))}+D(U_j\Vert p(\cdot\mid I(j)))\right]
 \ \ge\log t .                                                       \tag{5}
\]

*Proof.* No point mass can be a certificate, by an outgoing arc. The affine map on the right of (4) takes the unit cube into \([0,1/t]^n\) and has sup norm Lipschitz constant at most \(1/t\), by the column inequalities. Iteration gives a unique fixed point, also the unique linear solve since the homogeneous difference equation has only the zero solution. Summing the equations after clearing denominators gives \(\sum x_j=1\). The product table \(p_i C_{ij} x_j/Z\) has the stated margins. On the support of \(\mu_i P_{ij}\), its logarithm splits into a row and a column term. Thus the gain equals \(D(\operatorname{diag}(\mu)P\Vert\operatorname{diag}(\mu)Q)=\sum\nu_jD(U_j\Vert V_j)\). Condition \(V_j\) on \(I(j)\) to get (5). The same calculation makes \(Q\) the unique entropy maximizer on its active rows at this fixed input, since any competitor loses its KL to the product table. \(\square\)

This permits zeros in \(p\) and arbitrary transient behavior of \(P\). Stationarity of \(\mu\) for \(P\) would require \(p=x\) by the margin formulas. Formula (5) can be strict, so optimizing the input for a particular channel can improve on the guarantee.

**Theorem 2.2 (all worst channels).** For a fixed \(P\),
\[
 G(P)=\inf_{w>0}\max_i D(P_i\Vert Q_i^w),\qquad
 D(P_i\Vert Q_i^w)=\log\frac{(Cw)_i}{(Aw)_i}+D(P_i\Vert P_i^w).      \tag{6}
\]
If \(r>1\), the worst channels are exactly those for which some probability \(w\) with \(M_rw\ge\mathbf1\) satisfies
\[
 P_i\ll P_i^w,\qquad
 D(P_i\Vert P_i^w)\le\log\frac{r(Aw)_i}{1-w_i}\quad\text{for every }i. \tag{7}
\]
In particular every such weight gives a worst \(P^w\). Every row binding at \(w\) is forced. For any worst \(P\), an optimal response must use only rows attaining \(D(P_i\Vert Q_i^w)=\log r\), and must equal \(Q^w\) there, with matching outputs. These conditions also suffice.

*Proof.* For the reverse inequality in (6) separate a point \((0,s)\), \(s>G(P)\), from the hypograph of
\((\mu Q-\mu P,h_\mu(Q)-h_\mu(P))\) over all off-diagonal joint tables. This set is closed by compactness and convex by the perspective formula for conditional entropy. The entropy coefficient is nonnegative by downward closure and positive because zero residual is feasible. Normalize it to one. With separating potential \(z\), row maximization gives \(\log\sum_{j\ne i}e^{z_j}-P_i z-H(P_i)\), by subtracting the KL to the normalized exponential. Maximize over rows and take \(w_j=e^{z_j}\). This proves (6) with (3). The second identity is conditioning.

At \(r>1\) there is no vertex receiving arcs from every other vertex, since its column constraint would force \(p_j=1\). In a normalized minimizing sequence for (6) at value \(\log r\), any limit has \(M_rw\ge\mathbf1\) by the row ratios. Such a vector cannot be a point mass by the preceding observation, so all \(1-w_i\) and \((Aw)_i\) are positive. Lower semicontinuity gives (7). Conversely (7) bounds every row by \(\log r\), and (3) holds on the active columns by common output. Equality gives exactly the response conditions. Existence of \(w\) follows from \(v_D(r)=1\). At \(r=1\), if a chosen optimum is a point mass at \(j\), take every other row deterministically to \(j\) and \(j\) to any successor. Matching forces all used rows of \(Q\) to agree with \(P\). A nonvertex optimum works by (3) as before. \(\square\)

**Theorem 2.3 (positive rigidity and minimal failure).** Suppose \(r=q\) and some \(w>0\) in the simplex has \(M_qw\ge\mathbf1\). Then there are unique optimal laws \(w,p>0\), with \(M_qw=M_q^\top p=\mathbf1\). There is a unique optimal triple
\[
 P^*=P^w,\qquad \mu_i^*=\frac{p_i(1-w_i)}{1-p\cdot w},\qquad Q^*=Q^w. \tag{8}
\]
Every single added missing arc strictly violates weighted (1) on the enlarged graph, and deleting any arc makes \(r>q\) or creates a sink. A new arc need not preserve freeness. The same uniqueness and formula hold with \(q\) replaced by \(r\) on a hypothetical induced-minimal weighted failure at cutoff \(q\), where \(2\le r<q\).

*Proof.* In the first case positivity forces all dual columns tight. The integer matrix \(M_q\) is the identity modulo \(q\), so the determinant and every coordinate of \(\operatorname{adj}(M_q^\top)\mathbf1\) are \(1\bmod q\). Hence \(p>0\). All rows bind and invertibility gives uniqueness. An addition retaining a dual would have to retain the old unique dual, which overloads the new head. A deletion retaining a primal at level one would have to retain \(w\), which loses a binding row.

In the second case every point of \(F=\{w\in\Delta:M_rw\ge\mathbf1\}\) is positive. Otherwise its support is a proper induced failure at \(q\), since it is not a singleton and each row there gains \((q-r)(Aw)_i>0\). At a vertex of \(F\) the active rows restricted to \(\mathbf1^\perp\) span its dual, or a short line segment would be feasible. They have a nontrivial linear dependence there, given by an optimal probability \(p\) supported on the active rows with \(M_r^\top p=\mathbf1\). Thus all \(n\) rows are active. The restriction is injective, so all vertices coincide. If \(p_i=0\), the image of \(\mathbf1^\perp\) under \(M_r\), equal by dimension to \(p^\perp\), contains \(e_i\). A small perturbation would give another point of \(F\). Thus \(p>0\), and \(M_r\) is invertible since it also maps \(w\) to \(\mathbf1\notin p^\perp\). This argument needs no integer congruence at the unknown real \(r\).

In both cases (7) forces \(P^w\) and the response rows are forced wherever used. Matching, after canceling \(w_j>0\), gives \(M_r^\top b=(\sum b_i)\mathbf1\) for \(b_i=\mu_i/(1-w_i)\). This gives (8) and full support. \(\square\)

At coefficient \(q\) a minimal failure also has a positive score-game primal by restriction, then a positive dual by the congruence applied after dividing by \(v_D(q)>1\). For that primal \(u\), \(G(P^u)\le\max_i\log[q(1-u_i)/(v_D(q)-u_i)]<\log q\). The exact worst law is specified by (8) at the generally different coefficient \(r\).

## 3. Substitution and exact triples

Write \(G[H_1,\ldots,H_m]\) for substitution of nonempty cells, with all forward joins on the arcs of \(G\). Freeness is equivalent to freeness of base and cells by projection and choice of representatives. Use \(v_H(t)\) from (2) even for cells with sinks.

**Theorem 3.1 (heterogeneous law).** For a sinkless substitution \(X\),
\[
 \Gamma_q(X)=\log\max\left\{t\ge1:
 \max_{a\in\Delta_m}\min_i
       [a_i v_{H_i}(t)+t(A_Ga)_i]\le1\right\}.                      \tag{9}
\]
At the endpoint, base optimal probabilities for this diagonal game lift by multiplying by the corresponding cell optimizers, on both sides. Theorem 2.1 then gives responses for every \(P\), and Theorem 2.2 gives the worst channels.

*Proof.* With fixed cell masses the external part of each row score is fixed. The best internal minimum is exactly \(a_i v_{H_i}(t)\), independently in all cells, including zero masses. This proves the identity inside the threshold. Transposing and taking minima of maxima proves the dual lifting. Apply (2). This uses the score action of [Pillar 15, §1.2](../astra_datg15_operadic_substitution_and_grand_allq_unification/report.md#12-exact-game-action-and-rigidity) over the entire coefficient range. \(\square\)

One child gap does not suffice. Use a directed cycle of length \(L>q+1\) with identical cells \(I(s,d)\), \(s=qd+1\). Here \(I(n,d)\) has steps \(1,\ldots,d\bmod n\). Each child has \(r=q\), but the parent has \(r=(Ls-1)/(s+d)\), strictly decreasing in \(d\) by cross multiplication. This follows from the next computation.

**Proposition 3.2 (regular graphs and positive substitutions).** On any \(d\)-in/out-regular graph with \(d>0\), \(r=(n-1)/d\) and an exact triple is
\[
                 P=A/d,\qquad \mu_i=1/n,\qquad Q=C/(n-1).
\]
Indeed uniform laws solve both inequalities at that coefficient, and the two entropies differ by \(\log r\). Here are the resulting triples.

* For \(I(qd+1,d)\), \(r=q\). For \(I(qt+1,t)[C_{q+1}]\) the degree is \(t(q+1)+1\) and the order \((qt+1)(q+1)\), again \(r=q\). Here and below \(C_s\) denotes the directed cycle. These triples are unique by Theorem 2.3.
* A positive tight base with positive tight cells has both equalizers given by the products in (9). Formula (8) applies even with unequal cell sizes. Taking a cycle with one cell a \(C_{q+1}\) and all others singletons gives unequal in- and outdegrees at a neighboring singleton, hence non-normal adjacency by the diagonal of \(AA^\top-A^\top A\). Positive equality does not force a circulant or regularity. The additional ball constraints in [Pillar 6, Theorem 5.2](../astra_datg6_first_return_cohomology_and_positive_cocycles_allq/report.md#52-rigidity-at-equality-despite-independent-randomization) matter.
* On a finite Cayley graph with \(a\) distinct nonidentity steps and order \(N\), the answer is \(\log((N-1)/a)\). For the binary steps \(2^i,\ 0\le i<h\), modulo \(2^h-1\), \(h\ge q+1\), this gives \(r=(2^h-2)/h\ge q\). Carrying equal powers cyclically reduces any nonempty sum of at most \(q\) steps to a nonempty proper subset of the powers, which cannot sum to zero. The inequality follows from \(2^h-2\ge h(h-1)\) for \(h\ge3\), for instance by the binomial expansion.

**Haight–Ruzsa graphs.** For a finite abelian group \(G\) and \(S\subset G\) with \(S-S=G,\ 0\notin iS\) for \(1\le i\le q\), the Cartesian step set \(S^k\) on \(G^k\) gives
\[
              r=(|G|^k-1)/|S|^k\ge q .                              \tag{10}
\]
The triple is the regular one above even though every two rows intersect. To see the inequality, if finite \(E,B\) contain zero with \(0\) uniquely represented in \(E+B\), then \(|E+B|\ge |E|+|B|-1\). For \(e\in E\setminus\{0\}\) replace them by \(E\cup(e+B), B\cap(E-e)\). This preserves the sum of sizes and only shrinks the sumset. Uniqueness persists since \(e+b+b'=0\), \(e+b'\in E,\ b,b'\in B\) would force \(b=0,b'=-e\), impossible. Choose a replacement reducing the second size whenever possible. At termination \(E\setminus\{0\}\) is closed under addition of \(B\) and avoids zero, hence is disjoint from the subgroup generated by \(B\) by finiteness. Count this set and \(B\) in the sumset. Apply the inequality successively to \(B=\{0\}\cup S^k\) and its sumsets through \(qB\), using projection to exclude zero sums of steps.

Here is a specification of the large examples, following [Nathanson's Haight–Ruzsa method](https://arxiv.org/abs/1604.03015) and [Pillar 6, §6.2](../astra_datg6_first_return_cohomology_and_positive_cocycles_allq/report.md#62-removing-the-coupling-then-the-anchor). Start with the zero map on the trivial group and choose a prime \(\ell>q\). At stage \(j=1,\ldots,q\) adjoin one field coordinate for each pair \(a,b\) of nonnegative integer functions on the previous group with combined sum in \([1,q]\) and joint support of size \(j\). On \((v,z)\) retain the old map at \(v\) and put \(-a(v)z_{ab}/(a(v)+b(v))\) in each new coordinate, using zero at zero denominator. Any sum of one through \(q\) values \(f(u)+u\) or \(f(u)\) with at most \(j\) different inputs has a zero coordinate. With fewer than \(j\) different projections use the preceding stage. Otherwise each projection has one lift and the two multiplicity functions give the canceling coordinate. Translate the final union of values by the all-ones vector. Every difference \(u\) occurs and the zero coordinate of a sum becomes its nonzero length. Formula (10) uses the actual step cardinality, counting coincident values only once.

**Proposition 3.3 (terminal choices).** Put \(g=q+1\). For \(C_g[T_m]\), with \(T_m\) ordered transitively, \(r=q\). Use \(w=p\) uniform on the last vertices. A worst \(P=P^w\) sends a last vertex to the last vertex of the next cell and splits every other row equally between its own and the next last vertex. A maximizing input is \(\mu=p\). On active rows \(Q\) is uniform on the other \(q\) last vertices. Dual scores are one on last vertices and \(q/g\) elsewhere. Primal scores are one on last vertices and \(2q/g\) elsewhere. Thus (2) gives the value, and (7) certifies the chosen channel. In fact its row divergences to \(Q^w\) are \(\log q\) on last vertices and \(\log(g/2)\) elsewhere. Sending every row deterministically to the next last vertex would allow gain \(\log g\) on uniform nonterminal starts when \(m>1\).

More generally take a positive tight base and any nonempty cells with sinks. Put the base dual on one chosen sink per cell. Each column sees its external base contribution and at most the base diagonal contribution. This proves \(r\ge q\) for a sinkless composite, even if cross arcs are omitted. With full joins and every other cell vertex pointing to the chosen sink, the lifted primal also works, so \(r=q\). For the cycle base with full joins **every** \(P\) has a simple response. Start uniformly on the chosen sinks, follow the cycle of them for a uniform number of steps \(0,\ldots,q-1\), then sample \(P\). The output cell identifies the time given the start, and the last tail is uniform on the chosen sinks. This gives gain exactly \(\log q\) without requiring \(\mu P=\mu\). Section 8 exhibits strict stationary failure even on prime extensions.

**Proposition 3.4 (stationarity for every cell size).** The obstruction of [Pillar 8, §8.1](../astra_datg8_directed_zeta_functions_and_dynamical_entropy_allq/report.md#81-even-identical-local-return-laws-do-not-give-the-spectral-bound) extends to every \(m\ge2,\ q\ge3\). Put \(s=2^{1/m}\), \(\rho=1/(s-1)\) and repeat \(v_i=s^{m-i}\), \(1\le i\le m\), in each cell. Use the Parry channel \(P_{ij}=A_{ij}v_j/(\rho v_i)\), with indices now running over all vertices. Its exact maximum under the additional restriction \(\mu P=\mu\) is
\[
           \log\big((m(q+1)-1)/\rho\big)<\log q .
\]

*Proof.* The next cell contributes \(\sum_{k=0}^{m-1}s^k=\rho\) to \(Av\) and the internal suffix contributes \((v_i-1)\rho\). Reversing the order gives a left eigenvector proportional to \(1/v_i\), so \(P\) is doubly stochastic. Its unique stationary law is uniform by irreducibility. The coboundary \(\log v_j-\log v_i\) averages to zero, giving \(h(P)=\log\rho\). The uniform off-diagonal response attains the entropy ceiling. Finally \((1+3/(4m-1))^m>2\), since the first three binomial terms minus two, multiplied by \(2(4m-1)^2\), give \(m^2+m-2>0\). Thus \(\rho>(4m-1)/3\ge m+(m-1)/q\). Proposition 3.3 supplies a free response even for this \(P\).

At the endpoint \(q=2\) every stationary arc law on an oriented graph has a stationary response with gain \(\log 2\). On the active support mix \(P\) and its stationary time reversal equally. Their rows have disjoint supports and the average row entropies agree because the stationary joint table and its transpose have the same entropy. \(\square\)

## 4. Coupled Rényi and \(f\)-divergence games

### 4.1. A common potential

For probability rows \(u\ll v\) put
\[
 D_\alpha(u\Vert v)=\frac{\log\sum_{u_j>0}u_j^\alpha v_j^{1-\alpha}}{\alpha-1}.
\]
Use KL at 1, \(-\log v(\operatorname{supp}u)\) at 0 and \(\log\max u_j/v_j\) on the support at infinity. These limits follow by continuity, differentiation and the largest-term bound. Define
\[
 \mathcal B_\alpha(P)=\inf_{w>0}\max_i D_\alpha(P_i\Vert Q_i^w).
\]

**Theorem 4.1 (sharp order hierarchy).** For every \(0\le\alpha\le\infty\),
\[
 \inf_{P\prec A}\mathcal B_\alpha(P)=\log r,\qquad \mathcal B_1(P)=G(P),\qquad
 \mathcal B_0(P)=\log r(\operatorname{supp}P).                       \tag{11}
\]
The \(\mathcal B_\alpha(P)\) increase weakly with order and can increase strictly throughout. At infinity \(\mathcal B_\infty(P)\le\log b\) iff for every \(\epsilon>0\) there is a positive probability \(w\) satisfying the linear constraints \(P_{ij}(1-w_i)\le (b+\epsilon)w_j\) for \(i\ne j\). At order two the multiplicative objective in row \(i\) is \((1-w_i)\sum_{j:P_{ij}>0}P_{ij}^2/w_j\).

*Proof.* Conditioning the reference gives exactly
\[
 D_\alpha(P_i\Vert Q_i^w)=\log((Cw)_i/(Aw)_i)+D_\alpha(P_i\Vert P_i^w).
\]
The last term is nonnegative and vanishes simultaneously on all rows at \(P=P^w\). Interchange the two infima and apply (2). At zero use the actual support, at one use (6). Monotonicity follows from increasing secant slopes from zero of the convex log moment generating function of \(\log(u_j/v_j)\) under \(u\), using Hölder. The other assertions follow by substitution.

For sharpness let \(P\) translate a fixed nonuniform positive step law \(a\) on a Cayley graph. Then \(\mathcal B_\alpha(P)=\log(n-1)-H_\alpha(a)\), with \(H_\alpha(a)=\log\sum a_s^\alpha/(1-\alpha)\) and continuous endpoints. Uniform \(w\) gives the upper bound. For the reverse put \(b=1-\alpha\). The sum over rows of the power numerators \(\sum_s a_s^\alpha w_{is}^b\) is \(\sum_s a_s^\alpha\sum_j w_j^b\). The sum of denominators \(\sum_i(Cw)_i^b\) is at most \((n-1)^b\sum_j w_j^b\) for \(b<0\), at least this for \(0<b\le1\), by Jensen. Compare some ratio to the ratio of sums, reversing the inequality when dividing the logarithm by \(\alpha-1<0\). Orders 1 and infinity follow by taking limits at each fixed \(w\). Strictness follows from strict log-moment convexity. \(\square\)

With input \(\mu\), the mean order-two multiplicative objective is
\(\|D_{\sqrt{\mu_i(1-w_i)}}P D_{1/\sqrt w}\|_F^2\), where \(D_a\) denotes diagonal multiplication. At a positive equalizer the score operator \(L=D_{\sqrt p}M_qD_{\sqrt w}\) sends \(\sqrt w\) to \(\sqrt p\) and its transpose reverses this. Squaring entries gives
\(\|L-\sqrt p\sqrt w^\top\|_F^2=q-1-(q-1)p\cdot w\), since \(M_{ij}^2=qM_{ij}-(q-1)\delta_{ij}\). This recovers the mass-one case of [Pillar 2, Theorem 13](../astra_datg2_nonnormal_operator_resolvent_lovasz_allq/report.md#8-a-two-sided-singular-value-obstruction).

### 4.2. An auxiliary channel with matching outputs

**Theorem 4.2 (variational law).** Put \(\beta=\alpha/(\alpha-1)\), with \(\beta=1\) at infinity and \(0\) at order zero. Let \(R\) range over channels supported on \(\operatorname{supp}P\), and put
\[
 F_\beta(R)=\max_{\mu Q=\mu R,\ Q\prec C}
 \left[h_\mu(Q)-h_\mu(R)-\beta\sum_i\mu_i D(R_i\Vert P_i)\right].
\]
Then \(\mathcal B_\alpha(P)=\sup_R F_\beta(R)\) for \(1<\alpha\le\infty\), and \(\mathcal B_\alpha(P)=\inf_R F_\beta(R)\) for \(0\le\alpha<1\). At one set \(R=P\) with no penalty. In the upper-order range the entire supremum is one concave maximization on joint tables. At infinity the term involving \(R\) is linear.

*Proof.* For a probability \(u\) supported by \(P_i\), extremize
\[
             -u\cdot\log Q_i^w-H(u)-\beta D(u\Vert P_i).
\]
Expansion leaves \((\beta-1)H(u)+u\cdot(\beta\log P_i-\log Q_i^w)\). Taking a supremum for positive entropy coefficient and an infimum for negative coefficient gives \(D_\alpha(P_i\Vert Q_i^w)\) by the normalized exponential formula, including order zero. At \(\beta=1\) maximize a linear function. For lower orders each row can be minimized separately before the maximum over rows. Interchange the two infima and apply the separation proof of (6) with fixed row penalties.

For upper orders use joint tables \(L=\operatorname{diag}(\mu)R,\ K=\operatorname{diag}(\mu)Q\) of common row marginal. Their objective is \(H_K(Y\mid X)+(\beta-1)H_L(Y\mid X)+\beta\sum L_{ij}\log P_{ij}\), concave and continuous on the specified support. Separate the hypograph with column residual \(K^\top\mathbf1-L^\top\mathbf1\) as in (6). The row supremum just computed gives the opposite side. \(\square\)

Thus infinity simplifies the inner optimization, and order zero retains only the support graph. The latter still tests **weighted** CH of that graph.

### 4.3. A posterior formulation and general convex losses

**Theorem 4.3 (one-bit test).** For each individual order including both endpoints, the following is equivalent to weighted (1). For every \(P\prec A\) there is a common-output pair whose \(Q\)-table is proportional to \(p_i C_{ij}x_j\), with \(p,x\in\Delta,\ \max x_i<1,\ \max p_i<1\), such that, conditional on **each active output** \(j\), the divergence from the \(P\)-law to the \(Q\)-law of the bit \([i\in I(j)]\) is at least \(\log q\).

*Proof.* At an active \(j\) these bit laws are \(\delta_1\) and Bernoulli of parameter \(\theta_j=p(I(j))/(1-p_j)\). All Rényi divergences in this direction equal \(-\log\theta_j\). The construction (4) gives the assertion. Conversely take \(P\) positive on every arc. Every \(j\) with \(p(I(j))>0\) is active since the row support is precisely that of \(p\). The bit thresholds give all the inequalities in (2). \(\square\)

For a finite convex generator \(f\) with \(f(1)=0\), write \(D_f(u\Vert v)=\sum_{v_j>0}v_j f(u_j/v_j)\) for \(u\ll v\), and
\[
                 b_f(t)=t^{-1} f(t)+(1-t^{-1})f(0).
\]
This function is nondecreasing on \(t\ge1\) by the secant slope from 0. The exact identities are
\[
 \inf_{P\prec A,w>0}\max_i D_f(P_i\Vert Q_i^w)=b_f(r),\qquad
 D_f(\delta_1\Vert\operatorname{Bern}(\theta))=b_f(1/\theta).
\]
Condition on the arc event and apply Jensen there, with equality at \(P^w\). Take the infimum using continuity of \(b_f\). Thus use threshold \(b_f(q)\) when it separates \(q\) from every smaller argument. Strict convexity suffices. An affine generator is identically uninformative after integration. With \(f(0)=+\infty\), missing support can itself force infinite cost. For Tsallis take \(f(s)=(s^\alpha-s)/(\alpha-1)\), giving \((t^{\alpha-1}-1)/(\alpha-1)\), and take the logarithmic limit at 1. For Pearson \(\chi^2\) use \(t-1\), and for total variation \(1-1/t\). The posterior laws in (5) have at least their bit divergence by the same conditioning inequality. The bit test avoids treating a large within-event divergence as evidence of a small event.

## 5. Ordinary conditional entropies and Sibson information

There are several inequivalent ways to average a Rényi entropy. We use the same admissible pairs throughout, with \(\mu Q=\mu P=\nu\) and \(Q\prec C\). Write \(S_i=V\setminus\{i\}\), \(O_i=O(i)\), and let \(\|u\|_\alpha=(\sum_j u_j^\alpha)^{1/\alpha}\) on nonnegative vectors, with the maximum at infinity. Below one this is a concave homogeneous functional. For \(0<\alpha<\infty\), \(\alpha\ne1\), set
\[
 \beta=\frac{\alpha}{\alpha-1},\qquad
 h^A_\alpha(K)=-\beta\log\sum_i\mu_i\|K_i\|_\alpha,
 \qquad
 h^\downarrow_\alpha(K)=\frac{\log B_\alpha(K)}{1-\alpha},
 \qquad B_\alpha(K)=\sum_{ij}\mu_i K_{ij}^\alpha .
\]
For the conventions see [conditional Rényi entropies](https://www.mdpi.com/1099-4300/22/5/526) and [Sibson information](https://ieeexplore.ieee.org/document/11078297/). The first is Arimoto conditional entropy. The second is the Hayashi form, which averages the powers before taking the logarithm. For forward Sibson information put
\[
 L_\alpha(K)=\sum_j\left(\sum_i\mu_i K_{ij}^\alpha\right)^{1/\alpha},
 \qquad I^S_\alpha(K)=\beta\log L_\alpha(K).
\]
We test a gain of \(\log q\) in either conditional entropy or a drop of \(\log q\) in forward information. At order one the three tests agree by differentiation and the common output. The conditional functional \(H(\nu)-I^S_\alpha(K)\) uses precisely this last comparison.

### 5.1. A row test, a flow test and two different zero-order questions

**Theorem 5.1.** For \(0<\alpha\le\infty\), \(\alpha\ne1\), use \(\beta=1\) at infinity and write
\[
 F(t)=
 \begin{cases}
 (t_+)^\beta & \alpha>1,\\
 t^\beta\quad(t>0)&\alpha<1 .
 \end{cases}
\]
For each \(b\in\mathbb R^V\) define \(\lambda_i\) by
\[
 \sum_{j\in S_i} F(\lambda_i+b_j)=1 .
\]
For negative \(\beta\) use the branch where all arguments in this sum are positive. The free Arimoto test for **every** arc channel is equivalent to
\[
     \forall b\quad\exists i\qquad
                \sum_{j\in O_i} F(\lambda_i+b_j)\le 1/q.       \tag{5.1}
\]
The translations \(\lambda_i\) depend on the excluded vertex. At order two the weights are squared positive parts and the row functional is the Euclidean norm. At infinity one gets the ordinary positive part.

*Proof.* Write \(c=q^{-1/\beta}\). For \(\alpha>1\) the objective to minimize at fixed \(P\) is \(\sum_i\mu_i(\|Q_i\|_\alpha-c\|P_i\|_\alpha)\), with target at most zero. Below one maximize the same expression with target at least zero. Convexity or concavity follows from homogeneity and the triangle or reverse triangle inequality on the nonnegative cone. In joint tables the first term is a sum of homogeneous functions of the rows. Separate the residual \(\mu Q-\mu P\) and the epigraph or hypograph as in the Shannon argument. Compactness gives closedness, and \(Q=P\) guarantees a feasible residual of zero, so a strict separator has nonzero objective coefficient. For each multiplier \(-b\) the resulting row expression is
\[
 U(S_i,1)-\big(c\|P_i\|_\alpha-b\cdot P_i\big),\qquad
 U(S,a)=\mathop{\rm ext}_{p\in\Delta_S}(a\|p\|_\alpha-b\cdot p),
\]
where the extremum is a minimum above one and a maximum below one. The free input takes the same extremum over rows. A failure for some \(P\) means a single multiplier makes all expressions strictly positive above one or strictly negative below one. The adversary can choose the rows of \(P\) independently, so replace the parenthesis by \(U(O_i,c)\).

Now \(U(S,a)\) is the unique root \(u\) of \(\sum_{j\in S}F(u+b_j)=a^\beta\). Above one this follows by Hölder applied to \((u+b)_+\), with equality at probabilities proportional to \((u+b)_+^{\beta-1}\). At infinity take the uniform law on the strictly positive entries. Below one use probabilities proportional to \((u+b)^{\beta-1}\). Direct substitution gives value \(u\) and the gradient of the objective is constant there. This is a maximum by concavity. For completeness, on positive vectors the Hessian of \(\|p\|_\alpha\) in direction \(v\) has sign \(\alpha-1\), since after removal of the factor \((\alpha-1)\|p\|_\alpha^{1-2\alpha}\) it is
\((\sum p_j^\alpha)(\sum p_j^{\alpha-2}v_j^2)-(\sum p_j^{\alpha-1}v_j)^2\ge0\).
Continuity extends the assertion to the boundary. Comparing the two roots, remembering the decreasing branch below one, proves (5.1). \(\square\)

**Proposition 5.2.** At infinity \(h^A_\infty(K)=-\log\sum_i\mu_i\max_j K_{ij}\). For fixed \(P\) the gain test is exactly the following linear feasibility problem, with the minima interpreted as cut constraints. Choose \(\mu\in\Delta_V\), \(l_i\ge0\), and \(\nu=\mu P\) such that
\[
 q\sum_i l_i\le\sum_i\mu_i\max_j P_{ij},\qquad
 \nu(B)\le\sum_i \min\{\mu_i,l_i|B\setminus\{i\}|\}
                    \quad(B\subseteq V).                       \tag{5.2}
\]
Indeed a joint table has row supplies \(\mu_i\), column demands \(\nu_j\), and capacity \(l_i\) on each allowed entry of row \(i\). Each column subset receives at most the displayed sum. Conversely join a source to the rows with capacities \(\mu_i\), use the entry capacities, then join the columns to a sink with capacities \(\nu_j\). For the columns \(B\) on the sink side, minimizing over sides of each row gives cut capacity \(1-\nu(B)\) plus the displayed sum. A maximum flow exists by compactness. If its value is less than one, the vertices reachable from the source by residual edges exclude the sink and give a cut of that value, a contradiction. Taking \(l_i=\mu_i\max_jQ_{ij}\) proves necessity of the budget, and a feasible flow proves sufficiency. This Hall problem allows the input and the capacities to vary with \(P\).

**Proposition 5.3.** At fixed input the limit \(h^A_0(K)\) is the logarithm of the largest support size among its active rows, whereas \(h^\downarrow_0(K)\) is the logarithm of their \(\mu\)-average support size. The first assertion follows by bounding the weighted sum of row norms between a largest norm times its input mass and the largest norm. The second follows term by term.

For the Arimoto endpoint a fixed \(P\) passes exactly when there is a set \(U\) of at least two inputs, with \(W=\bigcup_{i\in U}\operatorname{supp}P_i\), such that
\[
 |W|-\mathbf1_{U\subseteq W}\ge q\max_{i\in U}|\operatorname{supp}P_i|,
 \qquad
 \forall i\in U\quad\exists k\in U\setminus\{i\}\quad P_{ki}<1 .
\]
Indeed a singleton input forces identical active rows. If the last condition fails, \(\nu_i=1-\mu_i\) for any law of support \(U\). All other rows must send everything to \(i\) and the remaining row is determined, again giving zero gain. Otherwise \(\mu_i+\nu_i<1\) on \(U\). For columns outside \(U\) a possible unit column is harmless if it is the only output, in which case the size bound already fails. With the size bound, all active off-diagonal pairs can receive positive mass. Reserve a sufficiently small common amount on each such pair. The residual row-to-column transportation cuts hold because every set of at least two rows sees all columns, and each singleton cut had strict slack. The same flow argument as above completes the table. The largest active output support is then exactly the left side.

Using a fully supported \(P\) gives ordinary CH as a necessary condition for this Arimoto endpoint. Even weighted CH is insufficient. For every \(q\ge3\) replace two nonconsecutive vertices of a directed \((q+1)\)-cycle by singleton cells and the other vertices by independent cells of size \(m\ge2\), with complete forward joins. A law placing mass \(1/(q+1)\) on every cell is a score dual. Take \(P\) uniform on each out-set. Since \(n-1=(q-1)m+1<qm\), an active row of size \(m\) precludes the target. All other rows together reach only the two singleton heads, too few for the gain.

### 5.2. A strict obstruction at every non-Shannon Arimoto order

**Theorem 5.4.** For every \(q\ge3\) and every fixed \(0<\alpha\le\infty\) other than one, some strong, positively balanced, tight \(q\)-free substitution fails (5.1). The order can be arbitrarily close to one on either side.

*Proof.* Write \(g=q+1\). On the base directed cycle let \(B=qA_{\rm base}-(J-I)\), so \((Bv)_i=v_i+qv_{i+1}-\sum_jv_j\). Let \(a_i=1\) except for two entries equal to \(g\). Use nonadjacent exceptional positions if \(\beta>0\), adjacent ones if \(\beta<0\). In cell \(i\) put the tight interval on \(N a_i\) vertices of degree \((Na_i-1)/q\), with \(N\equiv1\pmod q\). Short cycles cannot traverse the base or occur internally. Both score equalities hold for vertex weights \(1/(gNa_i)\), since internal score is \(1/g\) and the next or previous cell contributes \(q/g\).

Put \(t_i=a_i^{1/\beta}\), \(T=\sum_i t_i\), \(d_i=(Bt)_i/(a_iT)\) and \(m=g^{-1}\sum_i d_i\). If \(r\) counts base arcs internal to the two exceptional positions, then
\[
 gTm=(1/g-1)(g^{1/\beta}-1)(qr-2)>0 .
\]
Indeed both constant parts disappear against \(B\), and the indicator of the exceptional pair has quadratic form \(qr-2\). On the zero-sum space \(B=I+q\,\mathrm{shift}\) is invertible, since a cyclic shift preserves the Euclidean norm. Choose \(k\) of sum zero satisfying \(Bk=m\mathbf1-d\).

Set \(e=1/N\). Assign each vertex in cell \(j\) the same potential \(b_j=(1+e k_j/\beta)/t_j\), and evaluate the translated powers in row cell \(i\) at
\[
 u_i=\frac{e(1/a_i-m/(2g))}{\beta T},\qquad
 F_j(u,e)=(1+u t_j+e k_j/\beta)^\beta .
\]
Use per-vertex weights \((u_i+b_j)^\beta/N=F_j(u_i,e)/(Na_j)\). Every argument is positive for small \(e\). This is (5.1) with total normalized to \(g\), since dividing weights by \(g\) amounts to multiplying the potential and translation by \((gN)^{-1/\beta}\) in the original power. Denote the total off-diagonal mass by \(C_i\) and the out-mass by \(O_i'\). At \(u=u_i\),
\[
 C_i=\sum_j F_j-e F_i/a_i,\qquad
 q O_i'=(1-e/a_i)F_i+qF_{i+1},\qquad
 q O_i'-C_i=(BF)_i .
\]
Both masses \(C_i,qO_i'\) equal \(g\) at \(e=0\). Differentiation along \(u_i(e)\) gives
\[
 C_i'(0)=-\frac m{2g},\qquad
 (qO_i')'(0)=m-\frac m{2g}\frac{t_i+qt_{i+1}}T\ge m/2 .
\]
Thus \(C_i<g<qO_i'\) simultaneously for all large admissible \(N\). Adjust each translation to make \(C_i=g\). All the weights move upwards, also on the decreasing branch where the translation decreases. This strictly violates (5.1) on every row. The optimizing arc rows in its proof supply a single failing \(P\). \(\square\)

### 5.3. Power sums, Tsallis calibration and forward information

**Proposition 5.5.** For the power-sum test the exact analogue of the root comparison is
\[
 \forall b\quad\exists i\quad
 V(S_i,1)\ \begin{cases}\le&\alpha>1,\\ \ge&0<\alpha<1\end{cases}
 \ V(O_i,q^{1-\alpha}),\qquad
 V(S,a)=\mathop{\rm ext}_{p\in\Delta_S}
       \left(a\sum_j p_j^\alpha-b\cdot p\right).
\]
Here use a minimum above one and a maximum below. This follows by applying the same separation to the row perspectives of the power sums. For finite orders other than one the unique optimizer satisfies
\[
 p_j=\left(\frac{(u+b_j)_+}{a\alpha}\right)^{1/(\alpha-1)}
\]
above one, with \(u\) chosen to give sum one. Below one omit the positive part and take \(u>\max_{j\in S}(-b_j)\). These formulas follow by differentiating on positive entries. Above one, a zero entry requires \(u+b_j\le0\), and below one the infinite derivative excludes zeros. The normalization is strictly monotone wherever the sum is positive. At order two the test uses
\(B_2(K)=\|D_{\sqrt\mu}K\|_F^2\), a collision probability for two independent outputs conditional on the same input. This Hilbert–Schmidt norm uses the input metric and counting measure on outputs. Pillar 2's stationary conjugation also changes the output metric.

The order-infinity power-sum limit is \(-\log\max_{i\in\operatorname{supp}\mu,j}K_{ij}\), by the maximum term bound. Its feasibility test follows from (5.2) by fixing an active set \(U\) and replacing the budget by \(l_i=\mu_i\max_{k\in U,j}P_{kj}/q\), then taking the union over supports. This uses a single conditional entry cap on every active row.

For the averaged Tsallis functional \(T_\alpha(K)=(B_\alpha(K)-1)/(1-\alpha)\) the equivalent threshold is
\[
 T_\alpha(Q)\ge q^{1-\alpha}T_\alpha(P)
                  +\frac{q^{1-\alpha}-1}{1-\alpha}.
\]
This is the entropy of adjoining an independent uniform \(q\)-symbol to the original output. It follows by multiplying the two power sums. The order-one limit recovers the additive threshold.

**Theorem 5.6.** There is an exact column test for the forward Sibson formulation. Fix \(P,\mu\), and discard rows with \(\mu_i=0\) and columns with \(\nu_j=0\). For \(\alpha>1\), including infinity, the minimum achievable \(L_\alpha(Q)\) equals
\[
 \sup_{a,b}\left\{\sum_i\mu_i a_i+\sum_j\nu_j b_j\ \middle|\
    \sum_{i\ne j}\mu_i (a_i+b_j)_+^\beta\le1
                   \text{ for each active }j\right\}.           \tag{5.3}
\]
Below one the maximum equals the infimum with the same inequalities, where \(a_i+b_j>0\) on allowed active pairs and the positive part is omitted. Compare this value to \(q^{-1/\beta}L_\alpha(P)\), requiring at most that number above one and at least it below one. The input remains free. At infinity use \(L_\infty(K)=\sum_j\max_{i\in\operatorname{supp}\mu}K_{ij}\).

*Proof.* For any nonnegative array \(K\) on the allowed pairs, record its row totals weighted by \(\mu_i\), its column totals under \(\mu\), and the epigraph of \(L_\alpha\) above one or its hypograph below one. This is a closed convex cone. Bounded margins bound every entry since the retained inputs have positive mass. Separate an unattainable strict improvement at the prescribed margins \((\mu,\nu)\). The coefficient on the last coordinate is nonzero by feasibility. Homogeneity gives a linear bound with coefficients \(a,b\) and zero constant. Testing arrays supported in one column reduces the bound to the norm inequality
\[
 \sum_{i\ne j}\mu_i (a_i+b_j) x_i
 \le \left(\sum_{i\ne j}\mu_i x_i^\alpha\right)^{1/\alpha}
 \qquad (x\ge0)
\]
above one, reversed below one. Weighted Hölder and its maximizing powers give exactly (5.3). Below one testing single coordinates first forces positivity. The infimum of the left side divided by the right side is \((\sum_{i\ne j}\mu_i(a_i+b_j)^\beta)^{1/\beta}\), attained at \(x_i\) proportional to \((a_i+b_j)^{\beta-1}\) by the same tangent argument as in Theorem 5.1. This proves the dual statements by taking strict improvements tending to zero. \(\square\)

**Proposition 5.7.** At the pointwise order-zero limit,
\[
 I^S_0(K)=-\log\max_j\mu\{i\mid K_{ij}>0\}.
\]
Indeed \(L_\alpha(K)^\alpha\) lies between the largest column power sum and that sum times \(n^\alpha\). Weighted CH suffices for this endpoint for every \(P\). Choose a score dual \(\mu\), so \(q\mu(I(j))\le1-\mu_j\) for every in-neighborhood \(I(j)\). A point mass is impossible by sinklessness. Then \(\mu_j+\nu_j<1\) for every \(j\). The positive transportation construction in Proposition 5.3 gives a \(Q\) positive on every allowed active pair. At a column maximizing the support mass of \(P\), the support mass of \(Q\) is \(1-\mu_j\), at least \(q\) times as large. This argument takes the limit before optimizing.

**Theorem 5.8.** For each \(q\ge3\), the ordinary forward Sibson test fails on positive tight examples throughout some punctured neighborhood of one, with a different example on either side.

*Proof.* Take a positively balanced tight graph with \(M_qw=M_q^\top w=\mathbf1\), and fix \(P=P^w\). Theorem 2.3 gives the unique maximizing Shannon pair
\[
 Z=\sum_i w_i(1-w_i),\qquad \mu_i=\nu_i=w_i(1-w_i)/Z,
 \qquad Q=Q^w .
\]
For any fixed channel and input with positive active columns, differentiation gives
\[
 \left.\frac{d}{d\alpha}I^S_\alpha(K)\right|_{1}
   =\tfrac12\operatorname{Var}_{\mu_iK_{ij}}
                    \left(\log\frac{K_{ij}}{\nu_j}\right).
\]
Indeed writing \(\ell_{ij}=\log(K_{ij}/\nu_j)\) on positive entries, the first two derivatives at one of \((\sum_i\mu_i K_{ij}^\alpha)^{1/\alpha}\) are \(\sum_i\mu_iK_{ij}\ell_{ij}\) and \(\sum_i\mu_iK_{ij}(\ell_{ij}^2-2\ell_{ij})\). Expand \(\beta\log L_\alpha\) to first order.

The optimized drop for this fixed \(P\) has the same derivative as the drop at its unique order-one optimizer. To justify this, optimize on the compact set of stochastic rows and input, subject to the common output. The extension of \(I^S_\alpha\) at one is jointly continuous even at zero columns. In fact for \(s=\sum_i\mu_i K_{ij}^\alpha\) one has \(|s'|\le c\sqrt{s}\) uniformly near one by bounding \(x^{\alpha/2}|\log x|\) and applying Cauchy–Schwarz. Thus both terms in the derivative of \(s^{1/\alpha}\) tend uniformly to zero as \(s\to0\), since \(1/\alpha>1/2\) there. Apply the mean value theorem to \(\log L_\alpha\). Consequently all optimizers converge to the unique pair, where the active entries and columns are positive and the order derivative is continuous by Taylor expansion. The increment in the optimized value lies between the order increments at the old and the new maximizing pairs. Dividing by the order increment proves the derivative assertion from either side.

Under the two joint laws the log likelihoods are a constant minus \(\log(1-w_i)+\log(1-w_j)\), with different constants. Both marginals agree, so only the mixed term of the two variances survives. The optimized derivative is
\[
 \frac1Z\sum_{ij}(qA-C)_{ij} w_iw_j\log(1-w_i)\log(1-w_j).
\]
With \(g=q+1\), replace two cells of the base \(g\)-cycle by directed \(g\)-cycles and keep all other cells singletons. Use total weight \(1/g\) per cell. Internal terms vanish by regular tightness. The derivative is
\[
 \frac{[\log(1-g^{-2})-\log(1-g^{-1})]^2}{Zg^2}(qr-2),
\]
where \(r\) counts arcs between the two expanded cells. Choosing nonadjacent cells gives a negative derivative, hence strict failure just above one. Adjacent cells give a positive derivative, hence failure just below one. \(\square\)

### 5.4. A simultaneous sufficient condition

**Theorem 5.9.** Suppose a nonnegative matrix \(T\) satisfies \(T\mathbf1=q\mathbf1\) and \(TA\le C\), as in [Pillar 6, §5.1](../astra_datg6_first_return_cohomology_and_positive_cocycles_allq/report.md). Then every \(P\) admits one pair giving all the forward Sibson and power-sum gains simultaneously, including their pointwise limits. More generally for every convex \(f\) on \([0,q]\) with \(f(0)=0\) one has
\[
       \sum_i\mu_i f(qQ_{ij})\le q\sum_i\mu_i f(P_{ij})
                 \qquad\text{for every }j.                      \tag{5.4}
\]
Take \(\mu T=q\mu\) and \(Q=TP/q\). A stationary input exists by averaging iterates of \(T/q\) and taking a convergent subsequence. The pair is feasible by the two matrix conditions. In entry \((i,j)\) the coefficients \(T_{ik}\) for \(k\to j\) have sum at most one. Apply Jensen, filling any unused weight with zero, then average under \(\mu\) to get (5.4). For powers above one this gives
\(\sum_i\mu_iQ_{ij}^\alpha\le q^{1-\alpha}\sum_i\mu_iP_{ij}^\alpha\).
Below one reverse it by taking \(f(x)=-x^\alpha\). Summing directly or taking column roots before summing proves the respective tests. Limits preserve the gains. For Arimoto the same conclusion at a given order holds if the active row norms of \(P\) are constant at that order, by comparing the arithmetic and power means of the row norms of \(Q\). At infinity use the maximum over active rows. This last extra hypothesis is not used for the column comparison.

## 6. Arbitrary inputs, clocks and directed Shearer bounds

### 6.1. Exactly what the clock must preserve

Sample \(X=X_0\sim\mu\), a clock \(0\le T<q\), and an admissible prefix of length \(T\) ending at \(Z=X_T\). We may use a common trajectory and stop it, or sample a different history at each time. Append one arc to \(Y\). Assume \(\mathcal L(Y\mid Z)=P_Z\) and write \(\lambda=\mathcal L(Z)\), \(Q=\mathcal L(Y\mid X)\). By freeness there is no diagonal output on active rows. Fill inactive rows off the diagonal.

**Theorem 6.1 (full chain rule).** Output matching is exactly \((\lambda-\mu)P=0\). With no matching assumption,
\[
\begin{split}
 h_\mu(Q)-h_\mu(P)={}&H(T\mid X)-H(T\mid X,Y)+I(Z;Y\mid X,T)\\
 &-I(X,T;Y\mid Z)+\sum_z(\lambda_z-\mu_z)H(P_z).
\end{split} \tag{12}
\]
For a fresh last draw, conditionally independent of clock and prefix given \(Z\), the negative information term is zero. For an independent uniform clock the first term is \(\log q\). For a prefix with \(\lambda=\mu\) the last term is zero. These three assumptions recover [Pillar 8, (28)](../astra_datg8_directed_zeta_functions_and_dynamical_entropy_allq/report.md#7-the-precise-entropy-gap-for-weighted-ch).

*Proof.* The output law is \(\lambda P\). Expand \(H(Y\mid X)\) first using \(T\), then \(Z\). The last conditional entropy is \(H(Y\mid X,T,Z)=h_\lambda(P)-I(X,T;Y\mid Z)\). Subtract \(h_\mu(P)\). \(\square\)

In particular the weaker statement about \(Y\mid Z\) does not warrant dropping the history cost. With an independent uniform clock and successive kernels \(R_s\) the mean prefix is
\[
 K=q^{-1}\big(I+R_1+R_1R_2+\cdots+R_1\cdots R_{q-1}\big).
\]
For adaptive histories use \(K_{xz}=\Pr(Z=z\mid X=x)\). In either case \(\lambda=\mu K\) and freshness gives \(Q=KP\). Choosing \(\mu K=\mu\) suffices, even when each individual time changes the input. In fact with this choice \(h_\mu(KP)-h_\mu(P)=I(Z;Y\mid X)\). If \(P\) is singular, matching alone need not remove the drift term in (12). For example take complete joins around \(q+1\) independent layers of width three. Within every transition let the three rows on the next layer be \(\delta_1,\delta_2,(\delta_1+\delta_2)/2\). Start uniformly over layers at label three. Reset to a fair label one or two in the first prefix step and keep that label thereafter. Then \(\lambda P=\mu P\) but the drift is \(-(q-1)\log 2/q\). This also gives a nonstationary example with a genuine entropy correction.

### 6.2. Injective trajectories and entropy lost by omitting coordinates

Take **any** law of an admissible \(q\)-step trajectory \(X_0,\ldots,X_q\), with no Markov or stationarity assumption. Every realization is injective since a repeated vertex would give a short closed walk. Write \(X_S\) in increasing order, \(S_{<i}=\{j\in S:j<i\}\), and \(h_i=H(X_i\mid X_{<i})\).

**Theorem 6.2 (fractional covers with a directed remainder).** For nonnegative coefficients \(a_S\) with \(c_i=\sum_{S\ni i}a_S\ge1\), the exact surplus is
\[
\begin{split}
 \sum_S a_S H(X_S)-H(X_{0:q})={}&
 \sum_i(c_i-1)h_i\\
 &+\sum_S a_S\sum_{i\in S}
 I(X_i;X_{D_i(S)}\mid X_{S_{<i}}),
\end{split} \tag{13}
\]
where \(D_i(S)=\{0,\ldots,i-1\}\setminus S\). For each mutual information, condition on \(X_{S_{<i}}=s\) and take the **product** of the conditional marginals of \(X_i\) and of the omitted tuple. Let \(b_i(s)\) be its probability that the full prefix through \(i\), assembled with \(s\), is injective and follows arcs. The term is at least \(\mathbb E[-\log b_i(s)]\). In particular any single omitted \(j<i\) gives the lower bound
\[
 \mathbb E\left[-\log\left(1-\sum_v
 \Pr(X_i=v\mid s)\Pr(X_j=v\mid s)\right)\right].
\]

*Proof.* Subtract the two chain rules for each included coordinate. The conditional joint law is supported on the designated event. Its KL to the product is \(-\log b_i(s)\) plus its KL to that product conditioned on the event. Discard all tests except \(X_i\ne X_j\) for the last bound. \(\square\)

This is a support refinement of the fractional cover argument of [Madiman and Tetali](https://arxiv.org/abs/0901.0044). It also gives a quantitative Han inequality. Let \(A_k\) be the mean \(H(X_S)\) over \(k\)-sets and \(D(S)\) the sum of the event lower bounds from (13) for the cover of \(S\) by all its one-coordinate deletions with coefficients \(1/(|S|-1)\). For nonconsecutive \(S\), test injectivity and existence of directed walks of the prescribed lengths between successive selected coordinates. The same conditional support proof applies. Averaging over \((k+1)\)-sets gives
\[
       A_k/k-A_{k+1}/(k+1)\ge\mathbb E_{|S|=k+1}D(S)/(k+1).
\]
The direction of the inequality matters. These are upper bounds on joint entropy, with a correction for impossible recombinations.

**Proposition 6.3 (endpoints and overlap).** Let \(B_q^+(x)\) be the closed forward ball and \(N_{xy}=(A^q)_{xy}\). Then
\[
\begin{split}
 H(X_{0:q})&\le H(X_0)+\sum_{i=1}^q\mathbb E
    \log |O(X_{i-1})\setminus\{X_0,\ldots,X_{i-1}\}|,\\
 H(X_{0:q})-H(X_0)-\mathbb E\log N_{X_0 X_q}
 &\le H(X_q\mid X_0)\le\mathbb E\log |B_q^+(X_0)\setminus\{X_0\}|.
\end{split}                                                        \tag{14}
\]
The subtraction of visited vertices is redundant under freeness. Each bound follows by counting admissible values conditionally, with the lower bound counting intermediate bridges after fixing both endpoints. More precisely each log count minus its corresponding conditional entropy is an expected KL to a uniform law.

For a clock independent of a full prefix \(F=(X_0,\ldots,X_{q-1})\), append a fresh draw from \(P_{X_T}\) at the selected time. Put \(M(F,y)=\sum_{s<q}[P_{X_s y}>0]\). Then
\[
 H(T\mid X,Y)=I(T;F\mid X,Y)+\mathbb E\log M(F,Y)
       -\mathbb E D\!\left(\mathcal L(T\mid F,Y)\Vert
                    \operatorname{Unif}\{s:P_{X_sY}>0\}\right).      \tag{15}
\]
For uniform time, \(\mathbb E M=1+q^{-1}\sum_{s\ne t}\mathbb E P_{X_t}(\operatorname{supp}P_{X_s})\).
Indeed condition additionally on \(F\), then expand the entropy relative to the uniform law on feasible times. The mean counts each other feasible time once. For deterministic prefixes given the start the first term vanishes. For random paths a within-path overlap count alone does not control ambiguity given only \(X,Y\).

## 7. Sufficient weighted theorems from information loss

All results here certify (1) simultaneously for all weights. In particular a test made on just the uniform outgoing walk as the **last** channel would have weaker quantifiers. It suffices to test all \(P^w,\ w>0\), by (3).

**Theorem 7.1 (reverse contraction and a computable overlap condition).** Suppose \(K\) is stochastic, \(K A\) has zero diagonal and \(\pi K=\pi\). Restrict its input and intermediate states to \(S=\operatorname{supp}\pi\). Write
\[
 K^*_{zx}=\pi_xK_{xz}/\pi_z,\quad
 b_{xj}=K_x(I(j)),\quad
 L_{zj}=\sum_{x:K^*_{zx}>0}K^*_{zx}\log(1/b_{xj})\quad (z\to j).
\]
Each of the following conditions suffices.

1. For all active predecessor sets \(U_j=I(j)\cap S\ne\varnothing\),
\[
 \inf_{u\in\Delta(U_j)}
       \{D(u\Vert\pi)-D(uK^*\Vert\pi)\}\ge\log q.                    \tag{16}
\]
In particular it suffices that \((1-\eta)\log(1/\pi(U_j))\ge\log q\), where \(\eta=\sup_{u\ne\pi}D(uK^*\Vert\pi)/D(u\Vert\pi)\) on \(S\), using zero on a singleton.
2. The following single average suffices, even without (16),
\[
                   \sum_z\pi_z\min_{j\in O(z)} L_{zj}\ge\log q.      \tag{17}
\]
It suffices in turn that \(\sum_z\pi_z\max_{j\in O(z)}(K^*K)_z(I(j))\le1/q\).
3. A separate collision test is that for each \(P^w\), with \(Q=KP^w\),
\[
                    \sum_x\pi_x\sum_j Q_{xj}^2
                        \le e^{-h_\pi(P^w)}/q .                     \tag{18}
\]
The choices of \(K,\pi\) in (18) may depend on \(w\).

*Proof.* Let \(X\sim\pi,\ Z\mid X\sim K,\ Y\mid Z\sim P\) freshly, and \(\nu=\pi P\). The gain is \(I(Z;Y)-I(X;Y)\). Disintegrate over \(Y=j\). The conditional laws are \(u_j=\mathcal L(Z\mid j)\) on \(U_j\) and \(u_jK^*\), giving exactly the average of the differences in (16). KL on \(U_j\) costs at least \(-\log\pi(U_j)\) by conditioning, and data processing follows from the KL chain rule, proving the contraction test.

Alternatively the gain is \(I(Z;Y\mid X)\). Conditional on \(x,j\), the posterior of \(Z\) is supported on \(I(j)\). Relative to \(K_x\), conditioning costs \(-\log b_{xj}\). This gives the exact expansion
\[
 h_\pi(KP)-h_\pi(P)
 =\sum_{z,j}\pi_zP_{zj} L_{zj}
 +\sum_{x,j}\pi_x(KP)_{xj}
 D\big(\mathcal L(Z\mid x,j)\Vert K_x(\cdot\mid I(j))\big),           \tag{19}
\]
omitting null terms. Minimize the first term rowwise, then use Jensen for the further sufficient condition. Finally \(h_\pi(Q)\ge-\log\sum_x\pi_x\sum_j Q_{xj}^2\) by Jensen on the selected entry. Each successful test gives the required pair by \(Q=KP\), since \(KA\) has zero diagonal, with arbitrary completion if restricting to active rows. \(\square\)

For clarity the loss in (16) can itself be optimized without enumerating posteriors. Its infimum is
\[
 -\log\sup_{v>0,\ \pi v=1}\sum_{z\in U_j}\pi_z
                    \prod_x v_x^{K^*_{zx}}.                        \tag{20}
\]
Indeed \(D(a\Vert\pi)=\sup_{\pi v=1,v>0}a\cdot\log v\) by subtracting KL to \(\pi_xv_x\), approximating zeros. Insert this for the subtracted divergence and minimize in \(u\) by exponential normalization on \(U_j\). Each geometric mean is concave by weighted arithmetic–geometric mean applied after dividing by a positive point, giving a supporting tangent upper bound. The supremum is a concave maximization over a simplex after continuous extension.

**Corollary 7.2 (two local overlaps).** Let \(R\prec A\) have stationary law \(\pi\), with time reversal \(R^*\) on \(S\). Suppose
\[
 a=\max_{x\in S,j}R_x(I(j)),\qquad
 b=\max_{x\in S,\ j\ne x} R^*_x(I(j)),\qquad qa+b\le1 .              \tag{21}
\]
Then a homogeneous prefix gives the Shannon target for **every** \(P\) on a free graph.

*Proof.* Use \(K=q^{-1}\sum_{t<q}R^t\) on \(S\), with the same expression for its reversal using \(R^*\). Freeness excludes diagonal hits. For every \(x\in S\),
\(K_x(I(j))\le([x\in I(j)]+(q-1)a)/q\). For \(z\to j\), the reversed walk from \(z\) cannot be at \(j\) through time \(q-1\), since the reverse segment followed by \(z\to j\) would close. Hence \(K_z^*(I(j))\le(1+(q-1)b)/q\). Combining,
\[
             (K^*K)_z(I(j))\le [1+(q-1)b+q(q-1)a]/q^2\le1/q.
\]
Apply (19). \(\square\)

**Example 7.3 (irregular prime graphs with overlap at every arc).** Take binary steps modulo \(2^h-1\) for \(h\ge 3q+2\), and allow any subset of tails to add the step 3. Each step uses at most two binary tokens, so the carrying proof still excludes short returns. Use the uniform original binary walk as \(R\), with uniform stationary law. Two ordered distinct powers have a unique directed difference since positive differences are below half the modulus and the 2-adic valuation identifies the smaller exponent. Two distinct binary rows, or two distinct binary columns, therefore intersect in at most one place. Two powers with prescribed sum give at most two ordered representations by binary expansion, including the wrap of a repeated largest power. For (21) we need the sum count plus at most one added predecessor, giving \(a\le3/h\), and the difference count plus at most one, giving \(b\le2/h\). Thus (21) holds. A single added arc makes adjacency non-normal by unequal degrees. Every binary arc has a common successor by doubling, and an added arc has one at displacement four. Consequently no anchored prefix packing \(TA\le C\) with unit initial slot and a subsequent arc step is possible. The initial slot already saturates all its heads.

These graphs are strong by step one. A proper nonsingleton module must have an external successor by strength, hence size at most \(h+1\) by indegree. Any two rows intersect in at most three places, so each member has at least \(h-3\) internal successors. This exceeds the oriented average bound \(h/2\) for \(h>6\). The graph is prime. The example separates the entropy proof from the anchored packing requirement, without asserting that every other weighted certificate fails.


## 8. Strong prime separations

These comparisons optimize for a **fixed** arc channel \(P\). In each prefix model, \(T\) is uniform on \(0,\ldots,q-1\) and independent of \(X=X_0\), and \(Z=X_T\). A fresh last step has conditional law \(P_Z\) even given the clock and the entire prefix. The correlated model below only requires the indicated conditional law after averaging over histories. All models impose \(\mu Q=\mu P\), where \(Q\) is the output channel from \(X\) to \(Y\). Inactive rows may be filled arbitrarily on the allowed support. All maxima used below exist. There are finitely many histories, the probability simplices are compact, and the marginal and conditional constraints can be written as closed identities of joint probabilities. For a homogeneous kernel the parametrization uses finite matrix powers. Conditional entropy is continuous, including at zero input masses.

### Two marked cycle constructions

Write \(g=q+1\), with block indices modulo \(g\). Join every old vertex of \(B_i\) to every old vertex of \(B_{i+1}\). Use either of the following internal graphs and markers, with no other arcs.

* In the first graph \(B_i=\{a_i,b_i\}\) has the single internal arc \(a_i\to b_i\). The sole arc into \(p_i\) comes from \(a_{i-1}\), and \(O(p_i)=\{b_i\}\cup B_{i+1}\).
* In the second graph \(B_i\) is a directed \(m\)-cycle with \(m\ge g\). Choose \(r_i\in B_i\). The sole arc into \(p_i\) comes from \(r_{i-1}\), and \(O(p_i)=B_i\cup B_{i+1}\).

Both graphs are strong, since the old part is strong and every marker has old entrances and exits. Compress each passage through a marker in a closed walk to a block advance of one or two at cost two. Each ordinary crossing advances one at cost one, and internal arcs advance zero. A walk with a crossing or marker must accumulate a positive multiple of \(g\), so its length is at least \(g\). The internal graphs have no shorter cycles either.

Both graphs are **prime**. A module is a set whose vertices have identical incoming and outgoing incidences with every vertex outside it. Intersect any module with the old graph. If the intersection meets several blocks, it meets all of them. Otherwise a missing block immediately preceding a met block distinguishes it from every other met block. Once all are met, an omitted old vertex distinguishes its next and previous blocks. All old vertices together force every marker by the unique incoming arc of the marker. Inside one block the old intersection is empty, a singleton, or the block. Indeed a proper nonempty module of a directed cycle has an outside predecessor seeing just one of its vertices. The two-vertex case is automatic. An old intersection equal to \(B_i\) forces \(p_{i+1}\) by its unique incoming arc, after which \(B_{i+2}\) distinguishes that marker from \(B_i\).

Suppose the only old member is \(x\) and the module contains \(p_i\). Their old out-sets must agree off \(x\). For cycle blocks this is impossible since \(2m-1>m+1\). For two-vertex blocks, if \(x=a_j\), equality of the two three-element profiles forces \(j=i\). If \(x=b_j\), deleting \(b_j\) from \(\{b_i\}\cup B_{i+1}\) must leave the entire block \(B_{j+1}\), again forcing \(j=i\). In either case \(b_{i-1}\) distinguishes them. Distinct markers have distinct old out-sets, which also excludes nontrivial marker-only modules. This proves primality.

### Stationarity versus free input

**Proposition 8.1.** For every \(q\ge3\) the first graph admits a rational \(P\) whose best stationary gain is strictly below \(\log q\), while a free input achieves at least \(\log q\) with a deterministic homogeneous prefix.

*Proof.* Use the uniform law on \(\{b_i\}\cup B_{i+1}\) from both \(a_i\) and \(p_i\). From \(b_i\) use probabilities \(2/3,1/3\) on \(a_{i+1},b_{i+1}\), respectively. No output is a marker. On old vertices this channel is irreducible and doubly stochastic, so the only stationary law \(\pi\) is uniform on the \(2g\) old vertices. Its conditional entropy is \(\log 3-\tfrac13\log 2\). Under the common-output constraint every active row of \(Q\) stays old. The uniform off-diagonal channel on the old vertices preserves \(\pi\) and attains the row entropy ceiling. Hence the exact stationary maximum is
\[
 \log(2g-1)-\log 3+\tfrac13\log 2 < \log q .
\]
Indeed \((2g-1)/q\le 7/3\) and \(2\cdot7^3<9^3\).

Take instead \(\mu\) uniform on the \(b_i\), and use \(b_i\to b_{i+1}\) in every prefix step. This preserves \(\mu\), so the output agrees with \(\mu P\). For each start, the \(q\) possible final blocks are distinct and the last-step distribution in each is the same ordered pair of probabilities. The gain is exactly \(\log q\). In the weighted score game the same \(\mu\) works on both sides. The row scores on \(b_i\) are one and the others are \(2q/g\). The column scores on \(b_i,a_i,p_i\) are respectively \(1,q/g,0\). \(\square\)

### Fresh last steps versus correlated paths and unrestricted output

**Proposition 8.2.** In the second graph let \(N=gm\), \(d=m+1\). Use \(P\) uniform on the \(d\) old successors at each old vertex, and uniform on the \(2m\) old successors at every marker. The optimized gains satisfy
\[
 \max_{\mathrm{fresh\ adaptive}}\big(h_\mu(Q)-h_\mu(P)\big)
 < \log q
 = \max_{\mathrm{correlated}}\big(h_\mu(Q)-h_\mu(P)\big)
 \le \max_{\mathrm{free}}\big(h_\mu(Q)-h_\mu(P)\big)
 = \log\frac{N-1}{d}.
\]
The last inequality is strict precisely for \(m>g\). The correlated maximum holds even with \(Y=X_{T+1}\) on one trajectory independent of the clock and \(\mathcal L(Y\mid Z,T)=P_Z\).

*Proof.* All active outputs are old by the common marginal. A marker start contributes at most \(\log(N/(2m))=\log(g/2)<\log q\). An old start contributes at most \(\log((N-1)/d)\), which is at least \(\log q\) since \(N-1-qd=m-g\). The uniform old input, together with uniform off-diagonal output on the old vertices, attains the latter bound since the old graph is regular in both directions.

For paths of lengths one through \(q\), an old start \(x\in B_i\) reaches only \(qd\) old endpoints. They consist of the \(q\) other blocks and the next \(q\) internal successors of \(x\). Indeed every crossing or passage through a marker advances by a positive amount no larger than its cost, precluding a return to the initial block by time \(q\). Every indicated endpoint is attained. Hence even correlated paths contribute at most \(\log q\) in gain, with equality at an old start only for uniform output on those \(qd\) endpoints.

With a fresh last step, time zero already assigns \(1/(qd)\) to each old out-neighbor of \(x\). At time one every possible successor \(z\) has \(\operatorname{supp}P_z\) intersecting \(\operatorname{supp}P_x\). An internal successor sees the entire next block, a crossing successor sees its own internal successor there, and the possible marker sees the entire next block. Thus some already filled endpoint gets strictly more mass. No active row can attain the required gain. Compactness gives strict inequality at the maximum, even allowing the prefix law to depend on the clock.

For equality with correlated paths start uniformly on old vertices. Independently choose one mode for the entire trajectory. With probability \(1/d\) follow the internal successor at every step. With probability \(m/d\) use an independent uniform vertex in the next block at every step. At every time the current vertex is uniform old in each mode, so conditioning on \((Z,T)\) retains the original mode probabilities and gives exactly \(P_Z\). The output is uniform old marginally. Given \(x\), each of the \(q\) internal endpoints receives \(1/(qd)\) and each vertex in each of the \(q\) external blocks receives \((m/d)/(qm)=1/(qd)\). This proves equality and exhibits the role of conditioning on history.

For comparison, the uniform old law has minimum row score and maximum column score both \((1+qd)/N\) in the full graph. The remaining marker row and column scores are \(2mq/N\) and \(q/N\), respectively. These are weighted CH examples even when the fresh construction fails. \(\square\)

### Homogeneous versus time-dependent kernels

**Proposition 8.3.** For every \(q\ge3\) take \(D=I(2q+1,2)\), with increments \(1,2\) modulo \(n=2q+1\), and let \(P\) be deterministic increment one. Then
\[
 \max_{\mathrm{homogeneous}}\big(h_\mu(Q)-h_\mu(P)\big)
 < \log q+\frac{q-1}{q}\log 2
 = \max_{\mathrm{time\ dependent}}\big(h_\mu(Q)-h_\mu(P)\big)
 < \log(2q)
 = \max_{\mathrm{free}}\big(h_\mu(Q)-h_\mu(P)\big).
\]
Here a homogeneous prefix uses a single arbitrary state-dependent Markov kernel \(R\) at all times. The middle value is also optimal among arbitrary adaptive prefixes.

*Proof.* Increment one ensures strong connectivity. A walk of length one through \(q\) has total increment in \([1,2q]\), so there is no return. A nonempty proper module has some \(i\) inside with \(i-1\) outside. Hence it lies in \(\{i,i+1\}\), and \(i-2\) distinguishes that pair. The graph is prime.

Every active output row has increments in \(1,\ldots,2q-1\), with increment one of mass exactly \(1/q\). The remaining mass has maximum entropy when each other increment has mass \(1/(2q)\), giving the displayed middle value since \(h_\mu(P)=0\). Use uniform input, a fair first prefix step and only increments two thereafter. For \(T=t\ge1\) the possible output increments are \(2t,2t+1\), equiprobably. Translation invariance preserves the uniform law and gives the desired optimum.

If a homogeneous \(R\) attained it, every active row would have the indicated probabilities. The common output and invertibility of the permutation \(P\) imply
\[
       \mu\left(\frac1q\sum_{t=0}^{q-1}R^t\right)=\mu .
\]
Consequently all one-step successors of active states under \(R\) are active. Increment two arises only at time one, forcing \(R_{x,x+1}=1/2\) at each active \(x\). Increment three then receives \(1/(2q)\) at time one and another \(1/(4q)\) at time two, a contradiction. Compactness makes the optimum strictly smaller. Uniform input and the full uniform off-diagonal channel give the unrestricted maximum. Here the separation concerns the optimized values. A deterministic homogeneous prefix of increments two already obtains \(\log q\). \(\square\)

## 9. When the time of a prefix transition matters

Write \(k=q-1\). Choose a uniform independent prefix length in \(0,\ldots,k\) and take a fresh last step from \(P\). We compare three suprema of \(h_\mu(Q)-h_\mu(P)\), always optimizing the input subject to \(\mu Q=\mu P\). In the first two, the prefix uses respectively one stochastic kernel \(R\) on the arcs or an ordered list \(R_1,\ldots,R_k\) on the arcs. The third allows any off-diagonal \(Q\). All three comparisons on a given example use the same \(P\).

If \(P\) is invertible, matching is precisely stationarity of \(\mu\) for the mean prefix kernel, by cancelling \(P\) on the right. In the homogeneous case this is equivalent to \(\mu R=\mu\). Indeed \(\sum_{t=1}^k(z^t-1)\) has no zero in the closed unit disk except the simple zero at one, by equality in the triangle inequality. The factor left after division by \(z-1\) is invertible at \(R\) because every eigenvalue has modulus at most one.

**Proposition 9.1.** For every \(q\ge3\) there is a strong prime \(q\)-free digraph on which the three suprema are strictly increasing in the order above. At \(q=2\) the two Markov classes coincide by definition.

*Proof.* Take \(L=q+1\) cyclic layers, each with labels \(1,\ldots,m\), \(m\ge2\). Every arc advances one layer. The allowed label transition is identity except at layer \(A=0\), with all transitions, and \(B=1\), with rows \(\{i,m\}\) for \(i<m\) and \(\{m\}\) for \(i=m\). Here letters for layers are local to this section. Let \(P\) advance with label unchanged. The full transition at \(A\) gives strong connectivity. Every proper nonempty module receives an arc from outside, so it lies in a single layer. Its labels are separated by outgoing profiles, or at \(A\) by incoming profiles. Girth follows from layer advance.

Every matched input has uniform layer masses, by stationarity for the average of the first \(q\) powers of layer advance starting with the identity. Time is recovered from the output layer given the input. In the homogeneous case write \(p\) for the conditional label law at \(B\), \(K\) for its kernel, \(S=\operatorname{diag}(p)K\), and \(c=pK\). The gain minus \(\log q\), multiplied by \(qL\), is at most
\[
 kH(p)+k h_p(K)+\binom{k}{2} H(c)
 = kH(S)+\binom{k}{2}H(c).
\]
Indeed, for each prefix length \(t=1,\ldots,k\), there is one starting layer seeing \(A\) alone, one seeing \(B\) alone, and \(t-1\) seeing both. Stationarity and concavity bound the conditional entropies in the first and third cases by \(H(p),H(c)\). Taking every row at \(A\) equal to \(p\) attains both bounds. Every edge law \(S\) on \(B\) is realizable this way.

The column sizes of \(B\) are \(d_j=1\) for \(j<m\) and \(d_m=m\). At fixed \(c\), take uniform conditionals within columns. Maximizing the resulting \((qk/2)H(c)+ k\sum c_j\log d_j\) by the Gibbs formula gives
\[
 c_j=\frac{d_j^{2/q}}{m-1+m^{2/q}},\qquad
 \max\text{ homogeneous gain}
 =\log q+\frac{k}{2L}\log(m-1+m^{2/q}).
\]
In particular the maximizing \(p,K\) are positive on all allowed entries.

Allow the reset at \(A\) at prefix step \(t\) to have law \(p_t\), keeping \(K\) fixed. Take any stationary input for the mean prefix kernel. At \(B\) its conditional law is the average of the \(p_t\), by looking back \(1,\ldots,k\) steps after cancelling the identity term. Keep this average equal to \(p\). The scaled excess is now exactly
\[
 \sum_{t=1}^k \big[H(p_t)+(k-t)H(p_tK)\big]+k h_p(K).
\]
The reset at step \(t\) occurs in a prefix ending immediately after it and in \(k-t\) longer prefixes that also use \(B\). Perturb \(p_1,p_k\) by opposite displacements \(\pm\varepsilon(e_1-e_m)\). The two derivatives from \(H(p_t)\) cancel, leaving
\[
 (k-1)K_{11}\log(c_m/c_1)>0.
\]
This proves strict improvement. Even a history-dependent fresh prefix can reach at most \(1+km<Lm-1\) outputs per row. Uniform input and uniform off-diagonal output attain the unrestricted \(\log(Lm-1)\). \(\square\)

### A strict separation at the CH threshold

Proposition 9.1 leaves both Markov values above \(\log q\). A second construction moves that very threshold between them.

**Theorem 9.2.** For every \(q\ge3\) there is a strong prime \(q\)-free graph and a rational arc channel for which every matched homogeneous prefix has gain below \(\log q\), while a matched time-dependent Markov prefix has gain strictly above it.

*Proof.* Use the preceding two exceptional layers and another complete reset layer \(D\). Set
\[
 d=4q(q+2)^2,\quad m=qd+1,\quad
 \delta=1/(4q^2(q+2)^2),\quad b=6q,\quad N=bm/\delta.
\]
Take \(b+N\) cyclic layers of width \(m\). On the first \(b\) layers indexed from zero the forward transitions are identity except at \(A=q,B=q+1,D=3q\), with the choices just described. On the remaining \(N\) layers allow internal interval arcs with increments \(1,\ldots,d\) modulo \(m\), and forward transitions to every label except the current one. Call these remaining layers internal layers. A short return can neither wind around the layers nor around an internal interval. Strong connectivity follows because forward transitions have nonempty rows and columns and there is a complete reset. A proper nonempty module receives an external arc, so lies within at most two consecutive layers. If it meets both, a forward predecessor of a member in the first distinguishes the two. Within one layer use the distinct forward profiles or, at \(A,D\), distinct incoming profiles. This proves primality.

Use identity forward \(P_a\) in the first \(b\) layers. In internal layers give total probability \(a\) uniformly to internal arcs and \(1-a\) uniformly to forward arcs, where \(0\le a\le a_*=d/(m+d)\). Each forward block is invertible, as \(J-I\) is invertible. A signed left null vector vanishes by solving backwards starting at a destination with no internal arcs. Thus throughout this interval the feasible homogeneous pairs form the same compact set \(\mu R=\mu\). Their maximum excess over \(\log q\) is continuous in \(a\) by uniform continuity on the compact product.

Stationarity makes the mass \(f\) crossing each layer boundary the same. An ordinary layer has mass \(f\), an internal layer mass at least \(f\). If \(f=0\), all positive-mass prefixes stay inside their starting layer. Splitting the last step according to whether it stays gives gain at most
\[
 a\log q+(1-a)\log\frac{m}{m-1}<\log q
\]
since the output supports have sizes at most \(m-1,m\) and the corresponding last-step supports have sizes \(d,m-1\).

At \(a=0\) choose a forward-only prefix with a stationary input, resetting uniformly at \(A\), using identity when allowed elsewhere and a forward derangement on internal layers. Time is decoded by layer. The averaged last-step entropy is unchanged by stationarity, and the reset into \(B\) yields strictly positive additional information since \(P_0\) there is the identity shift.

At \(a=a_*\), from an internal-layer start compare the output with the uniform law on the other \(m-1\) labels of that layer and the next \(q\) layers, a set of size \(q(m+d)\). If the first prefix step stays internally with probability \(\beta\ge1/2\), prefix lengths zero and one alone give the next layer mass at least \((1+\beta)(1-a_*)/q\), against uniform mass \((1-a_*)/q\). If \(\beta<1/2\), the current layer outside the start and its internal successors gets at most \(\beta(q-1)a_*/q\), against uniform mass \((q-1)a_*/q\). Indeed a positive prefix reaching that event must stay internally from its first step and end with an internal draw. Thus relative entropy from uniform is at least \(2(a_*/(2q))^2\ge2\delta\) by the binary Pinsker inequality. This inequality follows by grouping an event and its complement and using the second derivative \(1/[x(1-x)]\ge4\) of binary divergence in its first argument. The last-step entropy is
\[
 \log(m+d)-(1-a_*)\log(m/(m-1))\ge\log(m+d)-\delta.
\]
Each such row therefore loses at least \(\delta\) from the target. Each ordinary start can contribute at most \(\log m\) above target by the support bound \(qm\). For \(f>0\) the aggregate excess is at most \(f(b\log m-N\delta)<0\).

Let \(a_0<a_*\) be the largest parameter with nonnegative homogeneous maximum. At \(a_0\) the maximum is zero and any optimizer has \(f>0\). Replace the transition at \(D\) by a reset to its stationary conditional output law. This preserves stationarity and cannot decrease the objective by row concavity, because every prefix visiting \(D\) has only deterministic steps around it. More explicitly, the input label law reaching \(D\) from any of those starting layers is its stationary conditional law there. Averaging the old row entropies is bounded by the entropy of their common mixture.

Now the contribution of \(A,B\) can be optimized independently. All prefixes touching either have deterministic surroundings. With the reset at \(D\), changing the stationary conditional laws after \(A\) through \(D\) changes no other contribution. Starts strictly after \(B\) through \(D\) see only deterministic shifts or the reset, with entropy independent of the starting label. Hence we can install the maximizing \(p,K,c\) from Proposition 9.1, using \(p\) at layer \(B\) and \(c\) from the following layer through \(D\). This satisfies each one-step balance equation, including the one just after the reset. The local excess is the expression previously scaled by \(qL\), now multiplied by \(f/q\).

Apply the same opposite perturbations at steps \(1,k\). To preserve matching, solve
\[
 \mu'=\mu'\frac1k\sum_{t=1}^k R_1\cdots R_t
\]
by keeping the original input outside layers \(B,\ldots,D\) and filling these layers in increasing order from the right-hand side. Each depends only on earlier layers in the ordinary buffer, has mass \(f\), and the law at \(B\) is the unchanged average \(p\). Outside equations are unchanged. Paths seeing a changed reset end inside this interval, and paths starting in the interval and leaving it lose all label dependence through the reset at \(D\). For the same reason other entropy contributions are unchanged. The strictly positive derivative in Proposition 9.1, scaled by \(f/q\), gives strictly positive excess at \(a_0\). This very pair stays matched for all \(a\), so by continuity some rational \(a>a_0\) gives the claimed strict inequalities. \(\square\)

**Effective choice of the channel.** The proof need not assume that the crossing is unique or that the maximum is monotone. The following terminating search specifies a rational parameter if one wants an entirely arithmetic construction. Dovetail over rational \(a\in(0,a_*)\), rational matched time-dependent pairs and subdivisions of the compact homogeneous probability boxes. Check positive excess for each proposed rational pair by clearing denominators and exponentiating. For the homogeneous upper bound discard boxes violating normalization, support or stationarity by interval arithmetic. On the rest bound the objective by writing the conditional entropy as a difference of joint and marginal entropies. Rational bounds on \(-x\log x\) converge uniformly under subdivision. One can use \(-x\log x\le2\sqrt{x}\) near zero and the series
\[
 \log x=2\sum_{j\ge0}\frac{((x-1)/(x+1))^{2j+1}}{2j+1}
\]
with geometric tail elsewhere. The series follows by integrating the geometric series for \(1/(1-z^2)\). The near-zero bound follows from \(\log y\le y-1\) at \(y=x^{-1/2}\). At a parameter with strictly negative homogeneous maximum, sufficiently fine boxes give a finite upper certificate. Otherwise a convergent subsequence of undecided boxes of vanishing diameter would yield a feasible point with nonnegative excess.

To see why the search finds a rational positive witness, approximate the original maximizing stationary edge law on its support by rational circulations. Such an approximation follows by repeatedly subtracting a minimum edge mass along a positive cycle until the circulation is exhausted, then approximating the positive cycle coefficients and normalizing. Rows of zero mass can be filled arbitrarily on the arcs. For positive-mass rows the conditional probabilities converge. Reset \(D\) to the corresponding rational conditional mean, and install rational approximations of \(p,K\) and \(c=pK\) using the same balance rule. A sufficiently close rational displacement and the triangular recursion give a rational matched witness converging in all relevant rows and laws. Strict positivity persists. The first parameter receiving both certificates, in any fixed dovetailed enumeration, suffices.

**Scope of the finite checks.** The verifier checks the endpoint inequalities for ten cutoffs \(3\le q\le12\) by the displayed layer counts. For \(3\le q\le5\) it uses \(m=2^q\), so the optimizing column ratio is four, and checks the homogeneous entropy formula and the strict improvement at \(\varepsilon=p_m/4\) by exact products. Shorter models with two internal layers and forward derangements for the prefix test the triangular recursion and all 78 layer balance equations. The huge graphs in Theorem 9.2 are specified by formulas. The crossing and termination of the rational search are proved analytically. No numerical crossing or enumeration of those graphs is claimed.

## 10. What remains open

**The unrestricted graph problem.** For every free sinkless support one still needs \(r\ge q\). The linear solve (4) turns a dual certificate into a response for arbitrary \(P\). It does not supply the certificate on an unknown support. Equivalently one could construct a matched response at the target for each \(P^w\) without first finding \(p\). A hypothetical minimal failure has the full-support, unique triple in Theorem 2.3. Excluding that triple using the short-return exclusions is the missing structural step.

**What the entropy bounds can and cannot pay for.** Equations (13)–(15) quantify forbidden recombinations and hidden histories. The single-start entropy bound in (14) still cannot exceed the size of the ball. In particular freeness does not give the small bridge multiplicities needed to run its lower bound backwards. This is the limitation recorded as ENT-LIT-01 in the CH corpus strategy catalogue. Theorems 6.1 and 7.1 retain the input and the output constraint throughout. Neither injectivity alone nor the general data processing inequality supplies (16) or (17). Proposition 8.2 rules out universal success of fresh prefixes even on strong prime graphs. Whether history-dependent couplings with only the pooled final-channel constraint always suffice **at the target** whenever weighted CH holds is a separate question. The strict loss compared to an unrestricted optimum above the target does not decide it.

**Orders and structure.** Theorems 4.1–4.3 preserve the graph threshold, with different optimization variables. Theorem 5.4 rules out one ordinary conditional replacement across all non-Shannon orders for \(q\ge3\). Theorem 5.8 is local in order, and we do not give a classification of the ordinary Sibson test at every distant order, or of the power-sum test on all free graphs. The dual programs and packing implications are exact within their stated quantifiers. No classification of positive tight prime supports follows from uniqueness of their channel triple.

## 11. Exact finite verification

The [standalone verifier](verify_astra_datg21.py) uses Python integers and `fractions.Fraction`. For a linear combination \(\sum_l a_l\log b_l\) with positive rational bases it clears the exponent denominators, then compares products of integer powers on opposite sides. GCD cancellation makes equality checks possible even with large linear-solve denominators. Rational power checks use integer exponents, squared comparisons or parameters chosen to give exact roots. Polynomial reduction handles the Parry example. No result rests on a floating-point comparison.

| Topic | Finite evidence |
|---|---|
| Value, saddle conditions, substitution | 53 optimal triples, 33 independent positive equalizer solves, 30 heterogeneous values on both sides of and at the threshold, 35 linear responses of which 20 are nonstationary |
| Reverse laws and stationary obstruction | 1,245 posterior convex-loss inequalities, 25 Parry examples checked modulo \(s^m-2\) with integer threshold comparisons, 3 reversal mixtures |
| Cayley graphs | 12 binary step systems, 4 difference-basis products, 844 field-coordinate cancellations over all allowed local multiplicities at the tested cutoffs |
| Orders | 30 escort extrema, 10 quadratic and 10 half-order dual rows, 180 column power identities, 10,912 Hall cuts, 20 Sibson dual equalities and 8 derivative signs |
| Obstructions | 8 order-zero support examples and 22 compressed Arimoto substitutions with 170 row types, using \(\beta=-1,1,2\) |
| Trajectories | 16 clock identities, 572 injective paths, 98 Han covers, 1,229 conditional product events, 4 bridge and overlap laws |
| Contraction and collisions | 192 reversed information tests, 12 sharp collision checks, 4 laws with positive residual in (19) |
| Prime and clock examples | 16 graphs in §8, 5,018 pair module closures, 28 mode-conditioned time slices checked after mixing, plus the compressed bounds and reset computations detailed in §9 |

The common log-product routine evaluated 4,030 relations. The prime and reset checks also implement their own product comparisons. The counts describe finite evidence, not a machine proof of the quantified theorems. In particular the full Haight–Ruzsa towers and the graphs with \(N\) internal layers in Theorem 9.2 were not enumerated. The verifier checks the cancellation rules and the threshold inequalities symbolically in their finite parameters, and separately tests the two-mode laws and the perturbation on tractable models. Differentiation, compactness, the crossing argument and the conditional minimal-counterexample argument are paper proofs. No Lean verification or literature-wide novelty claim is made.

Run from the repository root with

~~~bash
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 /usr/bin/time -v /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg21_channel_entropy_renyi_information_allq/verify_astra_datg21.py
~~~

The timed run exited **0**, emitted **zero warnings**, used **20,316 KiB** peak RSS and took **3.36 seconds** of wall time. No bytecode cache was created.
