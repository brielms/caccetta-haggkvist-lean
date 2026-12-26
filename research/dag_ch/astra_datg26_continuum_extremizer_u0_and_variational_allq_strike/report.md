# Directed girth at a continuum maximum

**DATG · Pillar 26 · All integers \(q\ge2\)**

## Abstract

We study the largest essential outdegree floor \(\alpha_q\) of a measurable directed graph with zero short-cycle densities. A measurable minimum-boundary argument gives the Caccetta–Häggkvist bound for kernels with ergodic symmetry, including **all compact group convolutions**, and for a class defined by positive intertwiners. We classify equality for kernels whose outgoing supports are arbitrary arcs in a common circular coordinate. A projection to two layers, using the finite bipartite theorem of Ai, Gutin, Hao and Liu, gives the sharp upper bound on the floor \(1/[h(\lfloor q/h\rfloor+1)]\) under any cyclic grading of order \(h>1\). Consequently every regular maximizer mixes exponentially. We give an independent analytic proof of the cyclic bound for \(h\ge4\).

At the maximum we distinguish edge maximization from regularization. The resulting dichotomy links a possible failure of return saturation to measurable primality. In the remaining regular branch any module carries an entire rescaled maximizer. We derive an exact entropy game, a two-measure compactification, and a formula for the possible excess \(q\alpha_q-1\) in terms of nested minimizing sets and two nonnegative losses.

**Scope.** The last formula has an undetermined sign comparison. This paper does not prove unrestricted Caccetta–Häggkvist (CH), unconditional pointwise saturation, or unconditional primality. All finite checks are reproducible in [the accompanying verifier](verify_astra_datg26.py). They are independent of the infinite-dimensional proofs.

## 1. Conventions and the extremal problem

Work on a standard atomless probability space \((X,\mu)\). All set identities, inclusions of measurable sets and assertions about kernels are modulo the relevant null sets unless stated otherwise. Use \(0\le W\le1\), \(Tf(x)=\int W(x,y)f(y)\,d\mu(y)\), \(d_W=T1\), \(\delta(W)=\operatorname{ess\,inf}d_W\), and \(e(W)=\int d_W\). Let \(J\) denote the constant-one kernel, or the all-ones matrix in finite formulas. The transposed kernel acts by \(T^*\). Write \(W^{[j]}\) for the integral over the \(j-1\) intermediate vertices of a path of \(j\) edges. We require
\[
 t_j(W)=\int W^{[j-1]}(x,y)W(y,x)\,d\mu^2=0,\qquad 2\le j\le q.
\]
These are the cycle densities, equal to \(\operatorname{Tr}(T^j)\) by the Hilbert–Schmidt trace pairing. Length one is a zero-diagonal convention. The diagonal of an arbitrary representative has no invariant integral. Put \(\mathcal Q_q=\{W:t_2=\cdots=t_q=0\}\), \(a=1/q\), \(\alpha=\alpha_q=\sup_{\mathcal Q_q}\delta\). Passing to \(S=1_{\{W>0\}}\) preserves all vanishing tests, since the integrands are nonnegative. In particular \(S+S^\top\le1\), and \(a\le\alpha\le1/2\) by the forward circle of length \(a\) and orientation respectively.

For a binary kernel let \(O_x,I_x\) denote its outgoing and incoming sets. Write \(d(x)=\mu O_x\), \(d^-(x)=\mu I_x\), and put
\[
 R_j(x)=\{y:S^{[j]}(x,y)>0\},\qquad
 B_k(x)=\bigcup_{1\le j\le k} R_j(x),\qquad B_0(x)=\varnothing.
\]
Use \(B_k^-\) for the corresponding reversed balls and \(H_k(x,y)=1_{B_k(x)}(y)\). These are **positive** lengths. For a.e. root \(B_{q-1}(x)\cap I_x=\varnothing\). All path supports are unchanged by replacing \(S\) by \(W\), by Fubini. If \(\delta(W)=b>0\), every \(R_j(x)\) has measure at least \(b\) for a.e. \(x\). Indeed for a.e. \(u\in R_{j-1}(x)\), almost all of \(O_u\) belongs to \(R_j(x)\).

### The starting equivalence and the choice of kernel

Here are the parts of [Pillar 11, Theorems 3–6](../astra_datg11_directed_flag_algebras_limits_and_digraphons_allq/report.md) we use. For a finite nonempty digraph \(D\) write \(A=A_D\) in tail rows, \(g(D)\) for the shortest cycle length, and \(v(M)=\max_{p\in\Delta}\min_i(Mp)_i\) on the probability simplex. Then
\[
 \alpha=\sup_{g(D)>q}\frac{\delta^+(D)}{|D|}
        =\frac1q\sup_{g(D)>q} v(I+qA).
 \tag{1}
\]
In particular \(\alpha=a\) is equivalent to the literal \(q\delta^+(D)\le |D|-1\).

Sampling \(n\) independent points from a binary kernel excludes every forbidden cycle a.s. by testing the finitely many injections. Conditional on its source, each degree is binomial with \(n-1\) trials and success probability at least the floor. For each \(\epsilon>0\) the chance of any degree below \((n-1)(\delta-\epsilon)\) is at most \(n\exp(-2(n-1)\epsilon^2)\). The reverse transfer uses equal cells. Completing joins along \(A\) between cells of masses \(p_i>0\) and filling their interiors by a kernel of floor \(c\) gives floor \(\min_i((Ap)_i+cp_i)\). Crossing cycles compress to positive closed walks by suppressing constant runs. Taking \(c=a\), then using uniform \(p\) in the opposite direction, proves (1). This recovers the missing unit even when a finite violation has \(q\delta^+=|D|\).

In the relaxed class \(W+W^\top\le1,\ t_j=0\) for \(3\le j\le q\), use the cut norm \(\|Z\|_\square=\sup_{A,C}|\int_{A\times C}Z|\) and common measure-preserving relabelings. Compactness follows by refining the common partition by the two witness sets whenever the conditional expectation has cut error \(>\epsilon\). Projection energy increases by \(>\epsilon^2\), so at most \(4^{\lceil\epsilon^{-2}\rceil}\) cells suffice. Interval presentations of bounded-size step kernels are totally bounded. Align a summably Cauchy subsequence and take a weak-star limit in the unit ball of \(L^\infty\). Testing each rectangle passes the Cauchy bound to the limit. The linear constraints pass weakly and the cycle tests of length at least three pass by telescoping, bounding each term by the cut norm via layer cakes at the two exposed endpoints. The floor is upper semicontinuous since row integrals converge in \(L^1\). The binary lift
\[
 L(W)((x,u),(y,v))=1_{\{0<(v-u)\bmod1<W(x,y)\}},\qquad u,v\in\mathbb T
 \tag{2}
\]
preserves both degrees. The opposite phase intervals are disjoint, and longer forbidden products project to null sets. Thus one can maximize the floor and then the edge integral on the relaxed class and lift. Denote the resulting binary maximizer by \(B\), and set
\[
 e_* = e(B),\qquad s(x)=\alpha/d_B(x),\qquad U_0=L(sB).
 \tag{3}
\]
In particular \(U_0\) is binary and out-regular of degree \(\alpha\). Any maximizer \(U\) satisfies
\[
 \operatorname{ess\,inf}_{x\in A}\int_A U(x,y)\,d\mu(y)\le\alpha\mu(A)
 \quad(\mu(A)>0)
 \tag{4}
\]
by normalization. Hence no proper positive set is absorbing. We call this irreducibility.

## 2. A measurable minimum-boundary theorem

The rooted argument of [Hamidoune](https://arxiv.org/abs/0902.1680) and [Pillar 2, §2](../astra_datg2_nonnormal_operator_resolvent_lovasz_allq/report.md) charges certain marked edges to a reverse boundary. A singleton has no cost here. We impose its outgoing set in the expansion. This requires a new treatment of ties.

For a measurable \(F\) let
\[
 N(F)=\{v:\int_F S(u,v)\,d\mu(u)>0\},\quad
 G_x(F)=F\cup O_x\cup N(F),\quad c_x(F)=\mu(G_x(F)\setminus F).
\]
Admissibility means \(\mu(F\cap I_x)=0\). Let \(\kappa_x\) be the infimum of \(c_x\) over admissible sets.

### Theorem 1. Least minimizers and an exact excess identity

There is a jointly measurable family \(K_x\) of least minimizers, unique modulo null sets. Put \(k_x=\mu K_x,\ \partial_x=G_x(K_x)\setminus K_x\). Mark the relation
\[
 M=\{(x,y):y\in O_x\cap K_x\},\qquad
 D=\{(x,y)\in M:x\notin N(K_y)\}.
\]
For a.e. pair in \(D\), \(K_y\subsetneq K_x\) modulo null sets, with \(k_y<k_x\). Define
\[
 L_y=\mu\big(\partial_y\setminus[(O_y\setminus K_y)
              \cup\{x:(x,y)\in M\setminus D\}]\big),\qquad
 C_x=1-d(x)-(q-1)\kappa_x .
\]
Both are nonnegative. With \(|D|=\mu^2(D)\),
\[
 \boxed{\quad q e(S)-1=(q-1)\big(|D|-\textstyle\int L\big)-\int C.\quad}
 \tag{5}
\]
In particular, for \(S=U_0\) with \(\alpha>a\), writing \(\Delta=(q\alpha-1)/(q-1)\),
\[
 |D|\ge\Delta,\qquad
 \kappa_x\le\alpha-\Delta,\qquad
 \Delta/\alpha\le k_x\le1-d^-(x) \quad\text{a.e.}
 \tag{6}
\]

**Proof.** In the weakly compact metrizable product of two real \(L^2\) unit balls take the closed convex constraints
\[
 0\le f\le g\le1,\quad f(u)\le g(v)\text{ a.e. on }S(u,v)=1,\quad
 \langle 1_{I_x},f\rangle=\langle 1_{O_x},1-g\rangle=0.
 \tag{7}
\]
The first two constraints are norm closed by subsequence convergence, hence weakly closed. Minimize \((\int(g-f),\int f)\) lexicographically. For almost every common threshold \(t\in(0,1)\), \(F_t=\{f>t\}\) is admissible and \(G_x(F_t)\subseteq\{g>t\}\). Conversely admissible sets supply indicator pairs. Layer cake proves equality of primary values with \(\kappa_x\) and gives minimizing sets. The map \(F\mapsto G_x(F)\) preserves finite unions and sends an intersection into the intersection. Thus \(c_x\) is submodular and the intersection of two minimizing sets minimizes. The secondary minimum is the least possible mass of a minimizing set, again by layer cake. Intersecting shows that any such set is contained in every minimizer. At a lexicographic optimum almost all levels must give this same set and its exact expansion. Thus the unique optimal pair is \((1_{K_x},1_{G_x(K_x)})\).

For measurability regard the two pins \(1_{I_x},1_{O_x}\) as parameters in strong \(L^2\). Pairing with weak variables on bounded balls is jointly continuous here. For any weakly closed subset \(Q\) of the pair space, the minimum of \(\int(g-f)+t\int f\) restricted to \(Q\) is lower semicontinuous in these parameters, with empty value \(+\infty\), by compact projection. Its right derivative at zero on feasible parameters is the smallest secondary cost among primary minimizers. Indeed testing with such a minimizer gives the upper bound, and any limit of optimizers as \(t\downarrow0\) minimizes the primary cost and gives the lower bound. The two restricted values are therefore Borel. Equality of both with the unrestricted values tests membership of the unique optimizer in \(Q\). Weak and strong Borel structures agree here by separability. Simple-function approximation in \(L^2\) and passage to a subsequence on the product give jointly measurable representatives.

For a.e. pair \(y\in K_x\) one has \(O_y\subseteq N(K_x)\) by Fubini. On \(D\), \(K_y\) avoids \(I_x\). Thus \(K_x\cup K_y\) is admissible at \(x\), and \(K_x\cap K_y\) at \(y\). Their forced expansions lie in the union and intersection, respectively, of the two original expansions. For the intersection this uses \(O_y\subseteq N(K_x)\). Adding costs forces both minima, so leastness at \(y\) gives \(K_y\subseteq K_x\).

To exclude equalities of positive pair measure, consider an atom \(K\) of the law of \(K_x\) in \(L^2\), and \(E=\{x:K_x=K\}\). Admissibility gives zero edge mass from \(K\) to \(E\). If \(F=K\cap E\) has positive mass, for a.e. \(y\in F\) both \(O_y\) and \(N(K)\) miss \(F\). Removing \(F\) from \(K_y\) cannot increase the boundary, contradicting leastness. Thus \(\mu(K\cap E)=0\). Independent samples agreeing outside the countably many atoms have probability zero. This proves strictness.

On \(M\setminus D\) the point \(x\) belongs to \(\partial_y\) a.e., since \(x\in I_y\) and the pin excludes it from \(K_y\). This charge is disjoint from \(O_y\setminus K_y\) by orientation. Integrating gives \(\int\kappa=e(S)-|D|+\int L\). The expansions of \(B_j(x)\) are \(B_{j+1}(x)\), and the sets for \(0\le j<q\) are admissible. The first increment is \(d(x)\), the others at least \(\kappa_x\). Hence \(C_x\ge0\), proving (5). Finally \(\mu(O_x\cap K_x)\ge d(x)-\kappa_x\). For \(U_0\) this is at least \(\Delta\), and almost every row within \(K_x\) has at least \(\alpha-\kappa_x\) inside, since all exits land in \(\partial_x\). Apply (4) to obtain (6). \(\square\)

Here \(C_x\) sums \(1-\mu B_q(x)\) and the excesses of the later increments over \(\kappa_x\). A second restriction follows immediately. In (6) there must be positive marked mass outside \(D\), since otherwise each row would send at least \(\Delta\) to strictly smaller \(k\). A positive lower quantile of mass less than \(\Delta\), or the lowest atom if larger, precludes this. More precisely choose \(t\) with \(\mu\{k<t\}<\Delta\) and \(\mu\{k\le t\}>0\) using the \(\Delta/2\)-quantile. Thus both types of charge occur.

## 3. Symmetry, transport and compact groups

### Theorem 2. Ergodic and fractional symmetry

Any one of the following hypotheses on \(S\) implies \(\delta(W)\le e(S)\le a\).

1. The mass \(k_x\) is essentially constant.
2. A group of measure-preserving automorphisms preserving \(S\) acts ergodically.
3. For a.e. pair \(x,y\) there is a positive bistochastic operator \(P\) on \(L^2(\mu)\) commuting with \(T_S,T_S^*\) such that
\[
 P1_{O_x}=1_{O_y},\qquad P1_{I_x}=1_{I_y}.
 \tag{8}
\]

Under 2 or 3 both support degrees are constant, equal to \(d=e(S)\). Almost every forward and backward ball gains at least \(d\) at every step through \(q\). At \(\delta(W)=a\), \(W=S\), and all these increments equal \(a\).

**Proof.** If \(k\) is constant, (5) applies with \(|D|=0\). In fact \(\kappa_x=d(x)\) a.e. since the empty set is admissible and \(\int\kappa\ge e(S)\). Every increment is at least this. Under 2 the minimum and its least mass are invariant measurable functions, as are the degrees. The null sets here may depend on the group element. Apply the same argument to the transpose.

For 3, \(P1=P^*1=1\). It is an \(L^2\) contraction by Jensen. For a fixed pair use two copies of the space and call bounded functions \(f,f'\) matched when \(Pf=f'\) and \(P^*f'=f\). Equivalently \(f(u)=f'(v)\) a.s. in the bistochastic coupling defined on rectangles by \(\langle 1_B,P1_A\rangle\) for \(u\in A,v\in B\). The coupling exists by the ordinary Markov kernel representation on standard spaces, or by taking the consistent joint laws on refining finite generating partitions. The equivalence follows by integrating the squared difference. In particular both pins match by (8) and equality of norms. Matched functions are closed under bounded Borel combinations, form paired sub-\(\sigma\)-algebras on indicators, and are carried to matched functions by \(T_S,T_S^*\) by both commutations. The corresponding isomorphism preserves integrals.

Project an admissible pair in (7) onto the source sub-\(\sigma\)-algebra by conditional expectation. This preserves the pins, costs and order. For sets \(A,B\) of that algebra the expression
\[
 \int_{A\times B} S(u,v)(f(u)-g(v))\,d\mu^2
 =\int_A f T_S1_B-\int_B g T_S^*1_A
\]
is unchanged by projection and is nonpositive. Finite disjoint unions of these rectangles and then the whole product algebra give the inequality, in particular on the set where the projected difference is positive. This proves the projected arc constraint. The matched functions on the other copy obey the same rectangle inequalities, so the same costs are feasible there. Reverse with \(P^*\) to get both lexicographic values equal. Integrating the pins gives constant degrees. The transpose has the same hypothesis. At equality all increments bind by the total mass bound, and \(e(S)-e(W)=0\). \(\square\)

This is a continuum version of the finite positive-intertwiner argument. Transport of a row and a column replaces transport of a point mass. Commutation by itself would allow the projection onto constants for any doubly regular input.

**Haar consequence.** For any compact group \(G\) with normalized Haar measure \(m\), and any Haar measurable \(0\le f\le1\),
\[
 W(x,y)=f(x^{-1}y)\in\mathcal Q_q
 \quad\Longrightarrow\quad \int f\,dm\le m\{f>0\}\le1/q .
 \tag{9}
\]
Simultaneous left translation is ergodic, by averaging a translated indicator over the group. Inversion also gives the right-handed convention. Neither centrality nor a dense set of finite subgroups is needed. For a finite group use the same proof on atoms, or equal independent cell blowups with arbitrary within-cell symmetries. The balls miss their own cell, improving the conclusion to \(1+q|\{f>0\}|\le |G|\). An invariant kernel on a compact homogeneous probability space lifts to the group along the orbit map, or one may apply 2 directly.

For completeness a nonmetrizable compact group causes no loss. Approximate \(f\) in \(L^1\) by continuous \(f_n\). The map
\(g\mapsto((u,v)\mapsto f_n(ugv))_{n\ge1}\)
is continuous into a countable product of sup-norm spaces by compactness. Equality of images is a closed, two-sided translation-invariant equivalence, hence the fibers are cosets of a closed normal subgroup. The quotient is compact metrizable and all \(f_n\) factor through it. The pullback is isometric on \(L^1\) by Haar pushforward, so \(f\) factors a.e. Each edge increment in a cycle of length at least two has Haar marginal. Thus the cycle integrals for the measurable quotient representative are unchanged.

**Connected equality and stability.** We record a stronger consequence of the inverse product-set theorem of [Jing and Tran, Theorem 1.2](https://arxiv.org/pdf/2006.01824#page=7). This paragraph alone uses that inverse theorem. If \(G\) is connected and \(2a<1\), put \(\eta=a-\int f\). For sufficiently small \(\eta\) there is a continuous surjection \(\chi:G\to\mathbb T\) with
\[
 \|f-1_{\chi^{-1}((0,a))}\|_1=O_q(\eta).
 \tag{10}
\]
In particular equality forces a circle pullback. At \(2a=1\), equality instead means \(f=1_A\) and \(A,A^{-1}\) partition the group a.e., directly by the reciprocal test.

Here are the details for \(2a<1\). Reduce to the metrizable case as above. Write \(A=\{f>0\}\), \(C=\{1_A*1_A>0\}\), using continuous convolution. The last \(q-2\) increments in Theorem 2 give
\(m(A\cup C)\le 2a+(q-2)\eta\).
There is a conull-in-\(A\) subset \(A'\) with \(A'A'\subseteq C\). Indeed take symmetric shrinking identity neighborhoods. Left and right local averages of \(1_A\) converge to it in \(L^1\) by translation continuity. Along a common subsequence they converge a.e. For \(u,v\in A'\) the two events \(ut,t^{-1}v\in A\) occur together on positive Haar mass of \(t\) in a sufficiently small neighborhood. This proves the assertion.

Take a small \(r>0\) with \(\eta\le r\) and compact \(K\subset A'\) of mass \(s>a-2r\). Put \(b=a/2\). The continuous function \(g\mapsto m(K\cap gK)\) has maximum \(s>b\) and average \(s^2<b\). Choose \(g\) giving \(b\) by connectedness, and put \(E=K\cap gK\). By the connected Kemperman inequality \(m(PQ)\ge\min(1,m(P)+m(Q))\) for nonempty compact sets (also in [Jing–Tran](https://arxiv.org/pdf/2006.01824#page=2)),
\[
 m(EK)\le 2m(K^2)-m((K\cup gK)K)
 \le 4a+2(q-2)\eta-3s+b
 \le b+s+O_q(r).
\]
Here \(3s-b\le1\). The inverse theorem used here says that for fixed positive \(\lambda=\min(m(E),m(K),1-m(E)-m(K))\), product excess less than \(c(\lambda)\epsilon\min(m(E),m(K))\) implies containment in inverse images of arcs under one continuous circle quotient, of lengths at most \(1+\epsilon\) times the respective masses. We have arranged \(\lambda=b\) exactly. Taking \(\epsilon\) a sufficiently large constant times \(r\), and adjusting the second arc to length \(a\), yields \(I=(\theta,\theta+a)\) with \(\xi=m(A\triangle\chi^{-1}I)=O_q(r)\).

The uniform convolution error is at most \(2\xi\) by telescoping. Hence \(C\) contains the inverse image of \(I+I\) trimmed by \(2\xi\) at each end, from the triangular convolution on the circle. Comparing this union with \(A\) gives \(m_{\mathbb T}(I\setminus(I+I))\le(q-2)\eta+5\xi\). Translating by \(-2\theta\) shows the left side is \(\min(a,\operatorname{dist}_{\mathbb T}(\theta,[-a,0]))\), since \(3a\le1\). Move \(\theta\) into that interval at cost \(O_q(r)\). Orientation gives \(m_{\mathbb T}(I\cap(-I))\le2\xi\) before the move. Afterwards the overlap is \(2\min(-\theta,a+\theta)\), so one endpoint is within \(O_q(r)\). Reverse \(\chi\) if needed and use \(\|f-1_A\|_1\le\eta\). Take \(r=\eta\) if positive. At \(\eta=0\) let \(r\downarrow0\). Only finitely many characters can occur eventually, since the modulus of their pairing with \(1_A\) tends to \(\sin(\pi a)/\pi>0\) and distinct characters are orthogonal. A constant subsequence proves (10).

## 4. Cyclic gradings and the peripheral spectrum

### Theorem 3. Sharp cyclic bound and mixing at the maximum

Suppose \(X\) is partitioned into \(h\ge2\) measurable layers of positive masses \(m_i\), with arcs only from layer \(i\) to \(i+1\bmod h\). Put \(t=\lfloor q/h\rfloor\). Then
\[
 \delta(W)\le c_h:=\frac1{h(t+1)}<\frac1q.
 \tag{11}
\]
The constant is sharp. More generally any measurable labeling by \(\mathbb Z/h\) has mass of incorrectly labeled edges
\[
 \int W(x,y)1_{\{\ell(y)\ne\ell(x)+1\}}\,d\mu^2
 \ \ge\ \frac{(\delta(W)-c_h)_+^2}{2(1-c_h)} .
 \tag{12}
\]
For every out-regular maximizer \(U\), the only peripheral spectral value of \(T_U\) is \(\alpha\), simple. With \(P=T_U/\alpha\) there is a unique invariant probability density \(\pi>0\) a.e., and some \(C<\infty,\ \rho<1\) such that
\[
 \operatorname{ess\,sup}_{x,y}|P^{[n]}(x,y)-\pi(y)|\le C\rho^n,\qquad n\ge2 .
 \tag{13}
\]
Here \(P^{[n]}\) denotes the density kernel of the power. Thus the stationary walk is mixing, in particular weakly mixing.

**Proof of (11).** We use one finite input, [Ai, Gutin, Hao and Liu, *Directed girth in bipartite digraphs*, Theorems 1.3 and 1.5](https://arxiv.org/pdf/2612.37087#page=2), a December 2026 preprint. A finite bipartite digraph of girth at least \(2r\), with positive vertex weights and outgoing weight at least one everywhere, has total weight at least \(2r\). The application below takes this theorem as an external result. We give a second proof without it for \(h\ge4\).

Write \(d=\delta(W)>0\), since zero is immediate. Pick two layers \(A,B\) at forward separations \(j,h-j\). Between them use the indicators of \(W^{[j]}>0,W^{[h-j]}>0\) respectively. Their raw outgoing floors \(u,v\) are both at least \(d\) by the last-step observation in §1. A positive \(2l\)-cycle density in this compression implies a positive \(lh\)-cycle density in \(W\), by replacing indicators by the path kernels and expanding by Tonelli. Thus \(l\le t\) is excluded. Give the two layers the measures \(\mu|_A/v,\mu|_B/u\). Each outgoing mass is at least one. Sampling their normalized union as in §1 yields bipartite graphs with girth at least \(2(t+1)\) and minimum degree at least \((n-1)(1/Z-\epsilon)\) with probability tending to one, where \(Z=m_A/v+m_B/u\). The finite theorem gives
\[
 2(t+1)\le m_A/v+m_B/u\le (m_A+m_B)/d .
 \tag{14}
\]
For \(t=0\) the same inequality follows from the two target masses. Choose the two lightest layers. Equality in (11) is attained by equal independent cells on a directed cycle of length \(h(t+1)\), labeled modulo \(h\).

**Independent spectral argument.** Normalize \(P(x,y)=W(x,y)/d_W(x)\). It is compact, \(\|P\|_{\rm HS}^2\le1/d\), with nonzero eigenvalues in the unit disk since eigenfunctions are bounded. Multiplication by the phase of the grading rotates the spectrum by an \(h\)-th root of unity, including multiplicities. Take \(z_i=\lambda_i^h\) once per nonzero orbit, counting multiplicities, \(z_1=1\). The Hilbert–Schmidt eigenvalue bound and the trace formula for trace-class powers give
\[
 \sum_i |z_i|^{2/h}\le1/(hd),\qquad \sum_i z_i^l=0\quad(1\le l\le t).
\]
The polynomial \(F(z)=1+2\sum_{l=1}^t(1-l/(t+1))z^l\) has boundary real part \(|1+z+\cdots+z^t|^2/(t+1)\). Its Poisson integral at radius \(r\) is at least \((1-r)/(1+r)\) by the minimum of the Poisson kernel and boundary mean one. Thus for \(h\ge4\),
\[
 \Re(F(z)-1)\ge-2r/(1+r)\ge-\sqrt r\ge-r^{2/h}.
\]
The first orbit contributes \(t\) to the vanishing sum of \(F-1\). This forces \(1/(hd)\ge1+t\).

**Stability.** Retain only correctly labeled edges, obtaining \(V\). Any positive restriction of \(V\) has normalized floor at most \(c_h\) by (11), with zero floor if some layer is missing. Fix \(c_h<b<\min(1,d)\) when \(d>c_h\). Starting with the whole space repeatedly remove all rows of the remaining set with outgoing \(V\)-mass into it below \(b\) times its mass. The intersection is null, since otherwise continuity from above would contradict the restriction bound. A row removed after mass \(z\) has gone loses at least \([d-b-(1-b)z]_+\) to incorrect labels. Summing over the batches dominates the integral of this decreasing function on \([0,1]\). Let \(b\downarrow c_h\) to obtain (12).

**Spectral conclusion.** The Cesàro means of \((P^*)^n1\) are bounded by \(1/\alpha\) for regular \(U\). A weak \(L^2\) limit is an invariant density, whose positive support is absorbing, hence conull by (4). For \(Pf=\lambda f,\ |\lambda|=1\), equality in Jensen after integrating against \(\pi\) gives \(f(y)=\lambda f(x)\) on almost every arc. The modulus is constant by irreducibility applied to level sets. For \(\lambda=1\) the same argument on real and imaginary parts gives constants. Normalize a nonzero \(f\) to unit modulus. All powers of \(\lambda\) are eigenvalues by taking powers of \(f\), hence \(\lambda\) has finite order by compactness. If its order is \(h>1\), \(f^h\) is constant and the phase classes give the forbidden grading (11). They have positive mass by stationarity. Power boundedness on \(L^2\) follows from one smoothing step into \(L^\infty\) and subsequent sup contraction. It excludes a Jordan block at one. Compact spectral theory gives uniqueness of the invariant density (any invariant law with a density becomes bounded in one step) and an exponential norm bound on \(P^n-1\otimes\pi\) on \(L^2(\mu)\). Multiplying on both sides by \(P\) gives (13) by the uniformly bounded \(L^2\) row and column norms. Mixing of cylinder events follows by conditioning at the intervening times and extends to all events by approximation. \(\square\)

A deterministic measure-preserving factor \(F(y)=R(F(x))\) along arcs, with \(R\) invertible on a standard target, must be trivial here. Indeed the image law has fibers of mass at least \(\alpha\) at the next states seen a.s., so stationarity and equivalence of \(\pi\,d\mu\) and \(\mu\) leave only finitely many states. Irreducibility makes them one cycle. This argument concerns deterministic evolution. A stochastic quotient, an eigenfunction strictly inside the spectral circle and symmetry under a compact group are different notions. For example the forward circle shift has the nonconstant eigenfunctions \(e^{2\pi i jx}\), \(j\ne0\), with eigenvalues \(\int_0^a e^{2\pi i js}\,ds\) of modulus strictly below \(a\).

**Uniformity at fixed cutoff.** In (13) the constants can even be taken to depend only on \(q\), uniformly on regular maximizers. The relaxed class of §1 with constant degree \(\alpha\) is cut compact. Its members also satisfy (4) by lifting restrictions, and a cyclic grading would lift under (2), so the preceding spectral argument applies to all of them. On the Hilbert quotient \(L^2/\mathbb C1\) the induced operator \(\bar P\) therefore has spectral radius below one. For kernels bounded by one in modulus, cut convergence to zero implies operator norm convergence to zero. Indeed the \(L^\infty\)-to-\(L^1\) norm is at most \(16\) times the cut norm by splitting real and imaginary parts into signs and using layer cakes. The \(L^1\)-to-\(L^\infty\) norm is at most one, so interpolation suffices. Thus for fixed \(j\) the norm of \(\bar P^j\) is continuous in the cut metric, since common relabelings preserve constants and norms. The open sets \(\|\bar P^j\|<1/2\), \(j\ge1\), have a finite subcover. Repeating the applicable exponent and using \(\|P^r\|\le1/\alpha\) for all \(r\ge1\) gives uniform exponential decay on the quotient. Applying \(I-1\otimes\pi\) to a representative of minimum norm costs at most \(1+1/\alpha\), since \(\pi\le1/\alpha\). Sandwiching by \(P\) gives the asserted uniform version of (13).

### Representatives with bounded return times

The same projection extends [Pillar 14, Theorems 8–9](../astra_datg14_graph_cstar_algebras_kms_and_free_prob_allq/report.md). Let \(A_i\subseteq F_i\), the \(F_i\) disjoint, \(\mu A_i>0\), with \(h\ge2\) cyclic labels. Rows of \(A_i\) send only to \(F_{i+1}\). Almost every \(y\in F_i\setminus A_i\) has positive integrated reach to \(A_i\) in at most \(b_i\) steps. Put \(M=\sum_i\mu F_i\), \(l=h+\sum_i b_i\). Then
\[
 \delta(W)\le \frac{M}{h(\lfloor q/l\rfloor+1)} .
 \tag{15}
\]
Indeed send \(y\) to itself on \(A_i\), and otherwise to a random representative with density \(r_y\) proportional to \(1_{A_i}\sum_{j=1}^{b_i} W^{[j]}(y,\cdot)\). The image of the raw block measure on \(A=\bigcup A_i\) has density \(v(z)=1+\int_{(\cup F_i)\setminus A}r_y(z)\,d\mu(y)\). On \(A\) define
\[
 v(z')K(z,z')=W(z,z')+\int_{(\cup F_i)\setminus A} W(z,y)r_y(z')\,d\mu(y).
\]
This is unit-bounded after division by \(v\), and has floor at least \(\delta(W)/M\) under \(v\,d\mu/M\). In a cyclic product the \(v\)'s cancel. Expanding each term gives old walks with nonnegative measurable weights, total length at most \(jl\) for \(j\) turns. A null old product stays null under the weights. Thus turns through \(\lfloor q/l\rfloor\) vanish. Apply (14) at that turn count, including its zero case. This permits arbitrary remaining rows and unequal blocks.

## 5. An inverse theorem for circular rows

### Theorem 4. Arbitrary outgoing arcs in a common coordinate

Let \(\theta:X\to\mathbb T\) push \(\mu\) to Lebesgue measure. Suppose the support of a.e. row is \(\theta^{-1}(J_x)\) for a measurably chosen open arc \(J_x\) of arbitrary start and length. Then \(\delta(W)\le a\). Equality holds precisely for the two orientations
\[
 W(x,y)=1_{\{0<\pm(\theta(y)-\theta(x))\bmod1<a\}} .
 \tag{16}
\]
In particular the starting endpoint need not be prescribed. Ordinary intervals in a common linear coordinate have strict inequality, since each model in (16) wraps across the cut on positive row mass.

**Proof.** Assume \(\delta(W)\ge a\), so almost all arc lengths are at least \(a\). Almost no \(J_x\) contains \(\theta(x)\) in its interior. Otherwise on a positive set of rows one fixed rational subarc contains the source and is contained in its row, contradicting \(t_2=0\). All subsequent arguments use the binary support. In particular a positive-measure set of tuples of independent sources forming a prescribed short directed cycle is impossible.

Write \(\theta(x)=ia+t_x\), \(i\in\mathbb Z/q,\ 0\le t_x<a\). Call a row aligned if its length is \(a\) and its initial endpoint is \(ja+t_x\bmod1\) for some label \(j\). Tag it by \(j\). Every other row has a grid point \(ja+t_x\) strictly inside its arc. Tag such a row by one such \(j\) and a positive rational lower bound on its distance to the endpoints within the arc, using a countable measurable choice. Call these tags interior tags.

For each label and tag the pushforward in the \(t\) coordinate is dominated by Lebesgue measure. Fix a common Lebesgue point \(t\in(0,a)\) of all the countably many densities, at which the tag densities sum to one for each label. Take any one positive-density tag per label. We can realize any strict ordering of finitely many offsets, with prescribed labels and those tags, on a positive product-measure set arbitrarily near \(t\), even with repetitions of labels. Indeed put the offsets in disjoint ordered subintervals of fixed relative lengths inside \((t-\epsilon,t+\epsilon)\). Differentiation gives positive mass in each such interval for small \(\epsilon\). Thus the following finite tests are tests on positive-volume products, despite the null measure of the unperturbed grid.

A row of label \(i\) aligned at \(j\) hits the point of label \(j\) if \(t_j>t_i\) and the point of label \(j+1\) if \(t_{j+1}<t_i\). An interior tag hits its specified point for all sufficiently small perturbations, and that point has different label by the preceding interior exclusion. If some gap index \(j_0\) is unused by the aligned tags, order the \(q\) offsets strictly decreasing around the circle except for the ascent from \(j_0\) to \(j_0+1\). Every aligned row hits a point, since failure would require \(t_j\le t_i\le t_{j+1}\). Every interior row also hits a point. A finite graph with positive outdegree has a cycle of length at most its order, a contradiction. Consequently all tags are aligned, and the chosen starts form a permutation \(\sigma\) of the labels.

Color \(i\to\sigma(i)\) red and \(i\to\tau(i)=\sigma(i)+1\) blue. Red requires a strict increase in offset, blue a strict decrease. Any mixed closed walk of length at most \(q\) gives a forbidden cycle integral. Give each occurrence its own offset, identifying only the final endpoint with the starting occurrence. The strict inequalities on the cyclic list are consistent because both signs occur, including at length two. Realize a linear extension by the positive-volume test above.

For a red permutation cycle of length \(r\) and a blue one of length \(s\) meeting at a label, concatenation gives \(r+s>q\). If they met at two labels, following red between them and blue back, and then using the complementary two paths, would give two mixed closed walks of total length \(r+s\le2q\). Hence they meet once, \(r+s=q+1\), and cover all labels. If \(r>1\), the blue cycle through any other label of this red cycle is disjoint from the first blue cycle and can meet the red cycle only once. It must be a singleton, forcing \(r=q\). Otherwise \(r=1\) and \(s=q\). Thus either \(\sigma\) or \(\tau\) is the identity, giving respectively the forward or backward rule.

This holds for every choice of positive tags. Two choices differing at just one label cannot both be different permutations. Therefore the rule is determined a.e. at each common offset. If both signs occur on positive offset sets, pair forward and backward sources with distinct offsets and choose their two labels so the forward circular displacement is between zero and \(a\). This is possible for every pair of distinct offsets by choosing the same or the next label. Integrating gives positive reciprocal mass. The sign is therefore fixed. Length \(a\) and degree at least \(a\) force binarity, and the converse follows by summing positive increments. \(\square\)

### A recursive equality class

At a node of mass \(p\) allow either circular rows as above or a finite digit \(I(m,d)\), \(m\ge qd+1,\ d\ge1\), sending label \(i\) to \(i+1,\ldots,i+d\bmod m\) by complete joins. Child probabilities \(p_i>0\) may vary by node. Assume infinite rays have zero mass (equivalently the largest mass at depth \(n\) among unended nodes tends to zero, by finite branching). Require the circular leaves to be \(q\)-free. This class is \(q\)-free by the first separating digit and cyclic compression, with floor at most \(a\). Equality occurs exactly when every reached digit is tight \(m=qd+1\), all its probabilities are uniform and every circular leaf has (16), with either sign independently.

To see this, at a digit with child floors \(b_i\) the normalized floor is \(\min_i((Ap)_i+p_i b_i)\) where here \(p_i\) denote conditional probabilities. If \(b_i\le a\), the average of the comparison scores \((Ap)_i+a p_i\) over the **labels** is \((d+a)/m\le a\). This proves the bound for finite trees. Truncating an infinite tree at depth \(n\) changes row degrees by at most the largest remaining node mass. Apply the bound also to all subtrees. At equality all comparison scores bind and every \(b_i=a\). The matrix \(I+qA\) has determinant one modulo \(q\), so the unique solution on a tight digit is uniform. Conversely uniform tight digits pass the target \(a\) down exactly, and the terminal error vanishes. This includes genuine infinite first-difference shifts. A uniform finite bound on the number of intervals per row **depending on the input** could not by itself simplify the general problem, since every finite step kernel admits one.

## 6. Saturation and the two optimization problems

For a binary \(U\), define
\[
 D_U(x,y)=\sum_{j=1}^{q-1}U^{[j]}(y,x),\qquad
 Z_U=1-U-H_{q-1}^{\top}.
 \tag{17}
\]
The tests imply \(Z_U=1_{\{U=0,\ D_U=0\}}\) a.e. This is the indicator of the defect in single-edge blocking. In particular
\[
 \int Z_U(x,y)\,d\mu(x)=1-d^-(y)-\mu B_{q-1}(y).
 \tag{18}
\]

### Theorem 5. Return measures and support maximality

For any nonnegative direction \(0\le V\le1-U\), the measure testing its first variation in \(t_j\) has density \(jU^{[j-1]}(y,x)\) on ordered pairs. All first variations vanish precisely when \(V\) is carried by \(Z_U\). The following are exact consequences for the kernel \(B\) of (3).

* Every positive-measure subset of \(\{Z_B=1\}\) gives a positive mixed cyclic integral with **at least two** new edges and total length at most \(q\).
* On disjoint \(A,C\) with \(D_B=0\) a.e. on \(A\times C\), \(B=1\) there a.e. More generally, for disjoint \(A,C\) with \(B^{[j]}=0\) on \(C\times A\) for \(1\le j\le q-3\), the defect has zero mass on \(A\times C\).
* If the bounded-length return relation \(D_B>0\) has a representative whose boundary has product measure zero in a separable metrizable presentation with the given Borel law, then \(Z_B=0\).
* With \(\widetilde B((x,u),(y,v))=B(x,y)\) on the space of \(U_0\),
\[
 Z_{U_0}=(\widetilde B-U_0)+\widetilde Z_B+
           (\widetilde H_{q-1,B}^{\,\top}-H_{q-1,U_0}^{\,\top}).
 \tag{19}
\]
All three terms are nonnegative. Hence \(\int Z_{U_0}\ge e_*-\alpha\), and \(Z_{U_0}=0\) iff \(e_*=\alpha\) and \(Z_B=0\). These statements about \(U_0\) and its defect hold identically on its minimal profile factor.

**Proof.** Expand \(t_j(U+tV)\) by subsets of positions on the labeled cycle. Rotation gives the first coefficient. All coefficients are nonnegative, so addition is feasible exactly when all nonconstant mixed integrals vanish. Any positive addition to \(B\) would preserve the degree floor and increase \(e_*\). For a direction from \(A\) to \(C\) every gap between consecutive new edges has at least one old edge, since the sets are disjoint. A word with at least two new edges therefore has at most \(q-3\) old edges in any one gap. Integrate out the internal vertices of that gap. The stated absence of old paths kills the word. A single new edge is handled by (17) when the direction is restricted to the defect. This proves both rectangle conclusions, with an empty range allowed. Under the boundary assumption the exterior of the return relation is covered off the diagonal by countably many disjoint-side basic rectangles, proving the third claim. Equation (19) follows by subtraction and monotonicity of path supports. When \(e_*=\alpha\), \(s=1\) a.e. and the lift is a pullback. Path integrals commute with measure-preserving pullback by successive integration. The construction of the minimal factor is given below. \(\square\)

There is further regularity even without the boundary hypothesis. In the strong joint profile topology the functions \(U^{[j]}(x,y)\), \(j\ge2\), have continuous versions as pairings of the row at \(x\) and the column at \(y\) through \(T_U^{j-2}\). Thus these positivity sets are open. In particular \(t_{q+1}(B)>0\). Otherwise \(\{B^{[2]}>0\}\) is a countable union of rectangles modulo null sets, disjoint from all reversed paths of lengths \(1,\ldots,q-1\) by the vanishing traces through \(q+1\). The rectangles can be cut into disjoint-side pieces off the diagonal on the original standard space. Theorem 5 gives \(1_{\{B^{[2]}>0\}}\le B\). Induction by composition gives \(B^{[j]}\le B\) for all \(j\), hence every cycle density vanishes. For a direct contradiction, sample \(n\) points. The induced digraph is acyclic a.s. and has a sink, contrary to the positive floor and the sampling estimate. The same conclusion \(t_{q+1}>0\) holds for \(U_0\), since its lift contains the lifts of increments in \((0,\alpha)\) on every old edge. Near the phase configuration of \(q+1\) equal increments \(1/(q+1)<\alpha\) the phase volume is positive.

**Why the first derivative requires care.** On two sets \(A,C\) of mass \(1/2\) put just one old direction \(C\to A\), with values sampled from a bipartite relation \(D(c,a)\). On \(A\times C\) propose the transpose of its complement. There are no old returns there. For a simple all-parameter example split both halves into \(n\ge2\) equal cells and use \(D(c,a)=[i(c)=i(a)]\). The first derivatives all vanish, but the alternating four-edge coefficient is positive whenever that length is tested. There is a stronger atomless example in which **every** positive subdirection of the proposed direction already has a positive four-edge term. Take independent sequences of bits on both halves, with bit \(i\ge1\) having probability \(1/(i+1)\) of being one. Let \(D\) mean that the two sequences have a one at some common index. Its complement has probability \(\prod_{i\ge1}(1-(i+1)^{-2})=1/2\). Every positive rectangle meets \(D\) in positive measure. Indeed a positive event forces bit \(i\) to be zero a.s. only on an index set of finite sum of bit probabilities, by independence. Two such sets cannot cover all indices. The bit laws are atomless because even the largest cylinder probability tends to zero.

For a positive proposal \(E\subseteq D^\complement\) in the reverse direction, the kernel \(K(a,a')=\int 1_E(a,c)D(c,a')\,d\mu(c)\) is positive for almost every pair with the first row of \(E\) of positive mass, by the rectangle property applied to that row. Thus \(\int K(a,a')K(a',a)>0\). This example concerns the specified directions, without any claim of extremality of the old kernel. Openness of a positivity relation alone does not make its complement a countable union of rectangles modulo null sets.

## 7. The minimal factor, modules and metric information

The row and column laws of \(B\) have no atoms. In fact if rows coincide on a positive set \(A\), orientation forces the common row to vanish on \(A\). For \(2\le j\le q\), \(\int_{A^2}B^{[j]}=0\). Replace the first row in the path by that of the endpoint in \(A\), using the independently integrated intermediate vertex. The result is \(\mu(A)\) times the integral over \(A\) of the rooted \(j\)-cycle density. Inserting a circle inside \(A\) is now safe, since a mixed cycle would contain an old path back to \(A\). This violates edge maximality. The argument for columns follows by reversing the insertion. Equality of two lifted rows in (3) implies equality of their averaged supports downstairs, and likewise for columns since \(s>0\). This proves atomlessness for \(U_0\) too.

Use the metric \(\operatorname{dist}(x,y)=\mu(O_x\triangle O_y)+\mu(I_x\triangle I_y)\) and map \(x\) to the joint \(L^1\) profile \(Z(x)\). Its law \(\lambda\) has separable complete support \(Y\), since binary functions form a closed subset of \(L^1\). On binary functions squared \(L^2\) distance is \(L^1\) distance. With \(P\) conditional expectation onto \(\sigma(Z)\), pairing with functions gives \(T=PTP\). Testing rectangles yields \(U_0=U^\#(Z(x),Z(y))\) for a measurable kernel on \(Y^2\). On a conull set in \(Y\) its profiles pulled back are the original pairs, so it is twin-free there. Any exact factor recovering the kernel contains \(\sigma(Z)\), since it recovers both profiles. In particular on \(U^\#\) every such factor is an isomorphism modulo null sets. This is the minimality relevant here. Compare [Lovász and Szegedy on the topology of graphons](https://arxiv.org/abs/1002.4377).

A **module** is a positive set \(A\) such that for a.e. outsider both incidences with \(A\) are essentially constant on \(A\), separately in each direction. Proper means \(\mu A<1\). This permits arbitrary internal structure. A mixed excursion outside a module cannot return to it in at most \(q\) steps with positive integrated mass. Indeed the first and last incidences are independent of their endpoints in the module, so tying the endpoints gives positive rooted return mass. Consequently the interior can be replaced by any \(q\)-free kernel.

### Theorem 6. Primality dichotomy and profile complexity

For (3) and \(U^\#\) the following conclusions hold.

* If \(e_*>\alpha\), there is no proper module.
* If \(e_*=\alpha\), every maximizer is binary and regular. Every proper module of \(U_0\) or \(U^\#\), with normalized measure, is itself a maximizer. The modules form a laminar family, and a proper submodule has at most \(\alpha\) times its parent's mass, with the whole space allowed as parent.
* In both branches a module of mass \(p\) and normalized internal degree \(c\) has \(0<c\le\alpha\) and is separated from its complement in the row metric by at least \(2pc\). In particular connected joint or row support suffices for primality.
* No finite-rank operator represents these kernels. For any finite measurable partition of positive masses \(p_i\), let \(X_i,X_i'\) be independent conditional samples in cell \(i\), independent between cells. Then
\[
 \sum_i p_i\,\mathbb E\operatorname{dist}(X_i,X_i')
       \ \ge\ \alpha\min_i p_i^2 .
 \tag{20}
\]

**Proof.** In a regular kernel the internal outgoing mass \(pc\) is constant on a module by uniform exits, and \(c\le\alpha\) by restriction. Zero would give an atom of the row law. On the module itself an outside row has all zero or all one entries, so comparison with an inside row costs at least \(p\min(c,1-c)=pc\) there. Equality of the two total degrees means the positive and negative parts of the difference have equal integral, giving \(2pc\) over the whole space. The two conditional profile supports are therefore separated closed pieces covering the support, including on completion. Similarly any recovering factor of the kernel detects module membership.

Consider two overlapping modules with three positive pieces \(D=A\setminus A', F=A\cap A', E=A'\setminus A\). Their union is a module. Between these pieces the incidences are either empty throughout or a transitive order \(D\to F\to E,\ D\to E\), or its reverse. Indeed every point of \(D\) sees \(F,E\) alike and every point of \(E\) sees \(D,F\) alike. Fubini on \(D\times E\) forces each such binary value to be constant. In the ordered case the first piece earns at least the masses of the other two, and the last earns at most its own mass within the union. Uniform exits contradict regularity.

Rotate the phase of the lift by \(t\). A module and its rotate have equal masses and overlap for small \(t\) by \(L^1\) translation continuity. If distinct, the independent alternative gives \(pc\le\mu D\), which is impossible for sufficiently small \(t\). Thus the module is invariant under all small rotations, hence all rotations. Averaging gives \(A=A_0\times\mathbb T\) modulo null sets. Phase averaging of its incidences makes \(A_0\) a module of \(B\) by taking supports. Irreducibility gives positive exits from \(A\). At almost every outside target receiving from all of \(A\), averaging over the full source phase gives \(s(x)B(x,y)=1\) for a.e. \(x\in A_0\). Thus \(s=1\) there. The interior in \(B\) has the same normalized degree \(c\). Replacing it by a copy of \(B\) preserves the degree floor and gains \(p^2(e_*-c)\) in edge mass. Maximality forces \(c=e_*=\alpha\), proving the first branch.

If \(e_*=\alpha\), any maximizer and its support have integral \(\alpha\), hence coincide and are regular. Any module must bind internally by replacement. Crossing modules are impossible, since in the independent alternative one can fill \(D\to E\) inside the union safely and increase the integral. For a proper module some outside rows must send to it by irreducibility of the ambient maximizer. They then hit it completely, giving mass at most \(\alpha\). Repeat inside a parent. This proves laminarity and the mass bound. In particular the family is countable modulo null sets, since above each positive mass threshold chain lengths are bounded and disjoint families there are finite. Modules downstairs lift to modules upstairs, and the metric separation descends.

A finite-dimensional space of dimension \(r\) contains at most \(2^r\) distinct indicator functions modulo null sets. For any finite selection take a basis from it and evaluate outside exceptional sets at points giving an invertible evaluation matrix. Such points exist since the evaluation vectors span essentially by linear independence. Binary coordinates at these points determine each function. A finite-rank kernel has a.e. row in a single finite-dimensional space, contrary to atomlessness.

For (20) sample a graph on the \(X_i\), setting its diagonal zero. It is \(q\)-free a.s. by absolute continuity of the joint laws. Some \(i\) has \((Ap)_i+\alpha p_i\le\alpha\) by substitution of a maximizer. Thus the weighted sum \(\sum_i p_i(\alpha-(Ap)_i)_+\) is at least \(\alpha\min_i p_i^2\). For \(i\ne j\), replacing a conditional row average by the sampled entry costs in expectation at most \(\mathbb E|U(X_i,X_j)-U(X_i,X'_j)|\) by Jensen. Summing with weights \(p_i p_j\) uses only the cross-cell column differences in (20). Within cell \(i\) the omitted average costs \(p_i^2 u_i\) with \(u_i\) its normalized edge density, at most \(1/2\). The within-cell row and column terms together pay at least \(p_i^2\,2u_i(1-u_i)\) by changing the two endpoints of an independent pair one at a time. This covers the omitted average and proves (20). \(\square\)

**The precise finite modular alternative.** In the regular branch a partition into \(n>1\) modules has a \(q\)-free binary quotient \(A\) with
\[
 (A+\alpha I)p=\alpha\mathbf1,\qquad
 \det(A+\alpha(I-J))=0 .
 \tag{21}
\]
Indeed cross entries are constant by both module conditions and internal floors bind. In particular the determinant vanishes at \(\alpha\) as a polynomial in the scalar argument, of leading coefficient \(1-n\). Conversely any \(q\)-free finite \(A\) and positive probability \(p\) solving the first equation at the actual optimum give a regular modular maximizer by substitution of \(U_0\). Its modules survive passage to the minimal factor by separation. If \(\alpha>a\), this quotient would itself violate the finite game, since \((Ap)_i+a p_i=\alpha-(\alpha-a)p_i>a\). This algebraic obstruction does not settle existence. A single proper module with arbitrary exterior need not supply a finite partition. At the known threshold, infinite digit examples show why removing twins alone does not establish primality.

**Metric entropy and dimension.** For the joint law put \(b(r)=\sup_z\lambda(B(z,r))\). Then \(b(r)\downarrow0\) as \(r\downarrow0\). Otherwise tightness provides points in a fixed compact set within the offending balls. A convergent subsequence would give an atom. This holds separately for both marginal profile laws. It implies that every countable partition into sets of diameter \(<r\) has Shannon entropy at least \(\log(1/b(r))\). Equal-mass \(n\)-cell coding by one profile per cell has mean distance error at least \(\alpha/(2n^2)\) by (20) and the triangle inequality. A further consequence for the row law is a uniform \(\epsilon>0\) with \(\mu R_j(x)\ge\alpha+\epsilon\) for all \(j\ge2\) a.e. Otherwise the \(\alpha\)-mass rows from a penultimate set of mass at least \(\alpha\) would all lie inside a target set of mass at most \(\alpha+\epsilon\), giving row diameter at most \(2\epsilon\).

Every conull Borel profile space has a nonempty perfect compact subset. Take a positive compact subset and then the support of the restricted law. In general its Hausdorff dimension is a separate question. An exact formula for the **lower Hausdorff dimension of the law**, the infimum of dimensions of positive-measure Borel sets, is
\[
 \operatorname*{ess\,inf}_{z\sim\lambda}
 \liminf_{r\downarrow0}\frac{\log\lambda(B(z,r))}{\log r}.
 \tag{22}
\]
Indeed below the right side restrict any positive set to a positive part with a uniform small-radius upper mass bound \(r^s\), then sum over covers centered in that part. Above the right side a positive set has arbitrarily small balls of mass \(>r^s\) at each point. A disjoint subfamily whose fivefold dilates cover the set has \(\sum r^s\le1\), giving dimension at most \(s\) by arbitrarily fine covers. This uses the metric five-times covering lemma, obtained by greedily taking maximal disjoint families in successive dyadic radius ranges.

For (16) the joint distance at circular separation \(t\le1/2\) is \(4\min(t,a)\). For the uniform infinite digit \(I(m,d)\), two sequences first differing after \(l\) common digits have distance between \(2a m^{-l-1}\) and \(2m^{-l}\), by the cylinder separation above (the distance proof uses only regularity and \(c=a\)) and equality of exterior profiles. A depth-\(l\) cylinder has mass \(m^{-l}\). In both examples balls of small radius \(r\) have mass comparable to \(r\), giving Hausdorff dimension one and covering entropy \(\log(1/r)+O(1)\) by packing and covering. The second support is totally disconnected. Neither the topology nor a universal numerical dimension for a hypothetical supercritical maximum follows from atomlessness.

## 8. The dual measure and incoming mass

### Theorem 7. A cut bound, a duality criterion and a bilateral realization

Every maximizer \(U\), regular or otherwise, has the following cut and tail estimates. For \(s=\mu S\),
\[
 \int_{S\times S^c}U\ \ge\
 \int_0^s [\alpha(1-s)-(1-\alpha)z]_+\,dz
 =
 \begin{cases}
 \alpha s-(1+\alpha)s^2/2,&s\le\alpha,\\
 \alpha^2(1-s)^2/[2(1-\alpha)],&s\ge\alpha .
 \end{cases}
 \tag{23}
\]
Consequently for \(0\le t<\alpha^2/2\),
\[
 \mu\{d^-\le t\}\le 2(1-\alpha)t/\alpha^2,\qquad
 \int(d^-)^{-p}<\infty\quad(0<p<1).
 \tag{24}
\]
There is an exact probability multiplier on the weak row support with barycenter \(\alpha1\). A multiplier given by a probability density on \(X\) exists exactly when approximate dual densities can be chosen uniformly integrable.

There also exists a standard atomless space with two probability laws \(\mu_+,\mu_-\), a binary kernel \(V\) free under their average \(\lambda\), and
\[
 \int V(x,y)\,d\mu_+(y)=\alpha,\qquad
 \int V(x,y)\,d\mu_-(x)=\alpha
 \quad\text{for }\lambda\text{-a.e. free variable}.
 \tag{25}
\]
Under \(\mu_+\) this is a regular maximizer, and under \(\mu_-\) its transpose is one. These laws need not be identified with the law of (3).

**Proof of the cut estimate.** Use the deletion argument of (12) starting in \(S\), now removing all rows below \((\alpha+u)\) times the current mass internally, \(0<u<1-\alpha\). By (4) the limiting set has measure zero. After mass \(z\) has been removed, any row in the next batch has outgoing mass to \(S^c\) at least
\([\alpha-z-(\alpha+u)(s-z)]_+\).
Sum the left-endpoint estimates and let \(u\downarrow0\), obtaining (23). If a subset of the lower tail has mass \(b\le1-\alpha\), apply (23) to its complement to get \(tb\ge\alpha^2 b^2/(2(1-\alpha))\). A subset of mass \(1-\alpha\) is impossible in the indicated range. This proves the tail bound and integration on dyadic sublevels gives (24).

**The invariant density.** In the regular case (23) gives a quantitative conclusion even if no uniform in-degree floor is known. Let \(H(b)\) be the integral of \(\pi\) on a lowest-density set \(A\) of mass \(b\), splitting a level set as necessary. For \(b\le b_0=1-\alpha/2\), (23) applied to \(A^c\) gives incoming cut mass at least \(c b^2\), \(c=\alpha^2/8\). In the smaller-\(s\) branch it suffices to check the concave quadratic at \(s=\alpha/2,\alpha\). Each outside source contributes at most \(b\). To minimize the weighted contribution with weights \(\pi\), one can fill the lowest remaining \(cb\) mass of sources at capacity \(b\). Formally subtract the quantile at \((1+c)b\) from the weights and compare signs above and below that level. Stationarity now implies
\[
 \alpha H(b)\ge b[H((1+c)b)-H(b)] .
\]
Since \(\pi\le1/\alpha\), \(H(b_0)\ge1/2\). Iterating for \(N=\lceil\log(b_0/b)/\log(1+c)\rceil\) gives \(H(b)\ge (b/(1+\alpha))^N/2\). The increasing quantile of \(\pi\) at \(b\) is at least \(H(b)/b\). Thus its negative logarithm is bounded above by \(O_q(1+|\log b|^2)\), and \(\log\pi\in L^r(\mu)\) for every finite \(r\ge1\).

**Variations.** Replacing \(\mu\) by \(w\mu\), for \(w\ge0,\int w=1\), preserves freeness and only drops tests on discarded rows. Hence \(\operatorname{ess\,inf}_\mu T_Uw\le\alpha\). Testing \(1\pm th\) after normalization, for bounded real \(h\) and small \(t>0\), gives
\[
 \operatorname{ess\,inf} T_Uh\le\alpha\int h\le\operatorname{ess\,sup} T_Uh .
 \tag{26}
\]
For mean-zero \(h\) the right derivative of the floor equals
\(\lim_{\epsilon\downarrow0}\operatorname{ess\,inf}_{d_U<\alpha+\epsilon} T_Uh\).
For the lower bound exclude the complement at any fixed \(\epsilon\) for small \(t\), and for the upper bound take \(\epsilon=t^2\). In particular the derivative is nonpositive.

Separation in \(L^1\) by bounded functions in (26) puts \(\alpha1\) in the norm closure of the convex set of \(T_U^*p\) for probability densities \(p\). Choose such \(p_n\) with \(T_U^*p_n\to\alpha1\), also in \(L^2\) by boundedness of the outputs. Then \(\int p_n(d_U-\alpha)\to0\). Push \(p_n\mu\) to the weak support of the row law in the weakly compact metrizable \(L^2\) unit ball. A weak limit \(\nu\) of a subsequence gives
\[
 \int r\,d\nu(r)=\alpha1,\qquad \langle r,1\rangle=\alpha
 \quad \nu\text{-a.s.}
 \tag{27}
\]
Indeed all support means are at least \(\alpha\). Uniform integrability gives a weakly convergent \(L^1\) subsequence by the Dunford–Pettis theorem, yielding an actual density \(p\) with \(T_U^*p=\alpha1\). Conversely one can use the constant sequence of any such density. Any positive a.e. dual density forces regularity by pairing. Even a nonnegative density implies \(\operatorname{ess\,inf}d^->0\) by uniform absolute continuity of its integral on sets (use \(\int_{I_y}p\ge\alpha\)).

For a regular maximum, \(p=1\) is a dual precisely in the doubly regular case. Otherwise both strict sides of \(d^-=\alpha\) have positive measure by averaging, and
\[
 \|d^--\alpha\|_1\le \alpha\liminf_n\|p_n-1\|_1.
 \tag{28}
\]
Indeed \(T_U^*\) has \(L^1\) norm \(\alpha\). For the stationary density in (13) one has \(T_U^*\pi=\alpha\pi\), so stationarity and the dual equation coincide for the same probability density exactly when it is \(1\) and the kernel is doubly regular. No exclusion of that branch follows from the finite arc-minimal irregularity theorem. If \(e_*>\alpha\), however, the kernel of (3) has a further restriction. Every approximate dual on the lift that is obtained by lifting an approximate dual for \(B\) assigns asymptotically zero mass to each set \(d_B\ge\alpha+\epsilon\). Indeed use \(\int p_n(d_B-\alpha)\to0\) and \(\|T_B^*((1-s)p_n)\|_1=\int p_n(d_B-\alpha)\). This supplies such approximate duals without any absolute continuity assertion for their limit.

**Bilateral compactification.** Take \(0<b<\alpha\) tending to \(\alpha\). By (1) choose a finite \(q\)-free graph of least order with \(Ap>b\mathbf1\) for a probability \(p\). Every strict witness has full support by restriction. For \(N=A-bJ\), \(Nz\ge0\) implies \(z\ge0\). Otherwise move from \(p\) along \(z\) to the first zero coordinate. The image remains strictly positive, so the resulting nonzero vector contradicts minimality after normalization. Applying this to both signs of a kernel vector shows invertibility, and \(H=N^{-1}\ge0\). Put \(\Lambda=\mathbf1^\top H\mathbf1\), \(x=H\mathbf1/\Lambda,\ y=H^\top\mathbf1/\Lambda\). Both are positive laws with
\[
 Ax=A^\top y=c\mathbf1,\qquad c=b+1/\Lambda\le\alpha.
 \tag{29}
\]
The upper bound uses the step kernel with weights \(x\).

Use cells of masses \((x_i+y_i)/2\), carrying two densities \(f_b,g_b\) of the respective laws. Both are bounded by two and sum to two. Pass to a cut-convergent subsequence in the relaxed space of §1, relabeling the densities along with the kernels. Extract weak \(L^2\) limits \(f,g\) of the densities. With limiting kernel \(K\), \(T_b f_b\to T_K f\) strongly in \(L^1\). Indeed the cut error against a bounded density is at most four times the cut norm in \(L^1\), by layer cakes and testing positive and negative sets, and the fixed Hilbert–Schmidt operator is compact. Similarly for \(T_b^*g_b\). Equation (29) passes to the limit. Apply (2) with the densities unchanged on phase fibers. This proves (25), including freeness for both laws by absolute continuity relative to \(\lambda\). \(\square\)

### What becomes of the bilateral floor

The measure \(dF=V\,d\mu_-d\mu_+/\alpha\) has margins \(\mu_-,\mu_+\). The associated operator \(C:L^2(\mu_+)\to L^2(\mu_-)\) is a contraction by conditional Jensen, and the exact centered energy is
\[
 \|C-1\otimes1\|_{\rm HS}^2=1/\alpha-1 .
 \tag{30}
\]
Here \(1\otimes1\) sends a function to its \(\mu_+\)-mean. The formula uses \(V^2=V\). For a single regular binary \(U\) and exact dual \(p\), the same formula holds with \(\mu_-=p\mu,\mu_+=\mu\). The equations alone even permit mutually singular laws. Take two copies of the interval with \(\mu_+\) on the first and \(\mu_-\) on the second. Use \(U_0\) inside the first, its transpose inside the second, and only second-to-first edges across, given by a circular band of width \(\alpha\). No cycle crosses, and (25) holds by the two constant cross degrees. This illustrates the logical limitation of the equations without describing the particular compactness limit. If the singular mass of \(\mu_-\) relative to \(\mu_+\) is below \(\alpha\), the absolutely continuous part gives a uniform positive in-degree floor under \(\mu_+\) by the argument after (27).

Compare [Pillar 15, formula (19)](../astra_datg15_operadic_substitution_and_grand_allq_unification/report.md). Even in the finite approximation (29) the inverse gives a second coupling \(G=H/\Lambda\) with margins \(x,y\). With \(K_+=A D_x/c,\ Z=D_x^{-1}G\), where \(D_x=\operatorname{diag}x\), direct multiplication gives
\[
 K_+ Z=(1-b/c)I+(b/c)\mathbf1 y^\top,\qquad
 Z K_+=(1-b/c)I+(b/c)\mathbf1 x^\top .
 \tag{31}
\]
Thus the centered inverse scale \(1-b/c\) goes to zero. More intrinsically no compact operator from the infinite-dimensional centered \(L^2(\mu_+)\) can have a positive lower singular bound there, as is seen on an orthonormal sequence. An inverse bound on every nonconstant direction cannot survive with a fixed positive constant. In contrast (13) gives a genuine Markov minorization at a finite time by a positive multiple of \(\mu|_{\{\pi\ge1/2\}}\). A minorization by a positive multiple of **all** of \(\mu\) at some time is equivalent to an essential positive in-degree floor. One direction follows by stationarity and \(\pi\le1/\alpha\), the other from \(P^*\pi=\pi\), positivity of \(\pi\) a.e. and (13). Indeed the integral of \(\pi\) over sets of measure bounded below is uniformly positive. This separates the two uses of positivity.

## 9. Three variational descriptions of the remaining inequality

### Theorem 8. Free input, protected loads and short returns

Let \(U=U_0\) or \(U^\#\) on its own probability space and \(T=T_U\). A channel has measurable row densities \(P_x\) with respect to \(\mu\). For an input density \(p\), write \(m_p=\int p(x)P_x\,d\mu(x)\) for the output density. Use relative entropy \(D\) and the extended nonnegative mutual information \(I_p(P)=\int p(x)D(P_x\Vert m_p)\,d\mu(x)\). Then
\[
 \boxed{\quad
 \inf_{P_x\text{ carried by }O_x}\ \sup_{p} I_p(P)
       =-\log\alpha .
 \quad}
 \tag{32}
\]
With \(\mathcal D=\{p\ge0:\int p=1\}\), the following conditions are each equivalent to \(\alpha=a\).

1. The left side of (32) is at least \(\log q\).
2. With \(F_y=B_{q-1}(y)\cup\{x:Z_U(x,y)=1\}\), let \(c_p(y)\) be the minimum relative entropy to \(p\,d\mu\) of a probability carried by \(F_y\), with infinite cost if \(p(F_y)=0\). Then
\[
 \inf_{p\in\mathcal D}\int \left[1-a-\exp(-c_p(y))\right]_+\,d\mu(y)=0 .
\]
3. There is a sequence \(p_n\in\mathcal D\) with
\[
 \|((q-1)T^*p_n-H_{q-1}p_n-Z_U^\top p_n)_+\|_1\longrightarrow0 .
 \tag{33}
\]
4. With the quantities of (5),
\[
 |D|\le\int L+\frac1{q-1}\int C .
 \tag{34}
\]

In these formulas a kernel applied to a density means integration in its second coordinate. We give below an equivalent spectral test with an explicit cut-norm remainder and an exact version with protected target charges.

**Proof of (32).** For fixed input and output laws the independent channel \(Q_x=m_p\) maximizes conditional entropy. When the differential entropies are finite, \(h_p(Q)-h_p(P)=I_p(P)\) with \(h_p(P)=-\int p(x)P_x(y)\log P_x(y)\,d\mu^2\). This is precisely the continuum free-input response of [Pillar 8, Theorem 11](../astra_datg8_directed_zeta_functions_and_dynamical_entropy_allq/report.md) and [Pillar 21](../astra_datg21_channel_entropy_renyi_information_allq/report.md). Singleton exclusions have product mass zero. Absolute continuity of the channel rows is essential for invariance under changes on null sets. Otherwise one could place an exceptional common target in every row and send all mass there. The information definition avoids subtraction of infinities.

Here is a proof of the required information-radius fact even for unbounded channels. Let \(c=\sup_p I_p(P)<\infty\), since the infinite case needs no lower bound. For any density \(r\),
\[
 \int p(x)D(P_x\Vert r)\,d\mu(x)=I_p(P)+D(m_p\Vert r).
 \tag{35}
\]
This is the relative entropy chain rule, obtained by factoring the density ratio through \(m_p\) and integrating. It holds with infinite values by the nonnegative divergence formula or truncation. Take \(p_n\) approaching \(c\). Applying (35) to two inputs against the output of their half mixture bounds the average divergence of their outputs to that mixture by \(c-(I_{p_n}+I_{p_m})/2\). Pinsker's inequality makes \(m_{p_n}\) Cauchy in \(L^1\), with probability limit \(r\). For any \(p\) and \(0<t<1\) the same calculation on \((1-t)p_n+tp\) gives
\[
 t\int p(x)D(P_x\Vert (1-t)m_{p_n}+tm_p)\,d\mu(x)
 \le c-(1-t)I_{p_n}(P).
\]
Let \(n\to\infty\), then \(t\downarrow0\), using lower semicontinuity of relative entropy in total variation (from its supremum over finite partitions). Thus the left integral without \(t\), against \(r\), is at most \(c\) for every \(p\). Testing normalized indicators gives \(D(P_x\Vert r)\le c\) a.e. But conditioning \(r\) on \(O_x\) bounds this divergence below by \(-\log((T r)(x))\). By reweighting \(\operatorname{ess\,inf}(T r)\le\alpha\). Hence \(c\ge-\log\alpha\).

Conversely for \(P_x=U(x,\cdot)/\alpha\), (35) against density one gives
\[
 I_p(P)=-\log\alpha-D(T^*p/\alpha\Vert1).
 \tag{36}
\]
The last divergence tends to zero along the approximate dual sequence of (26), since these outputs are uniformly bounded and converge in \(L^1\). This proves (32). Attainment of the supremum for this channel is equivalent to an actual dual density. The constant input attains it iff incoming degrees are constant. The distinction between a supremum and an attained response is essential.

**Proof of the return tests.** By (17), \(H_{q-1}+Z_U^\top=J-U^\top\). Conditioning the reference law on \(F_y\) gives the minimizing response, since the excess cost of any other law is its divergence from this conditional law. Thus \(\exp(-c_p(y))=1-T^*p(y)\), including the zero-mass convention. The expression in condition 2 is the best \(L^1\) positive-part error in \(T^*p\le a\), exactly \(\alpha-a\) by integration and (26). The best error in (33) is \(q\) times this. When the defect vanishes this is a pure short-reach entropy test at the cutoff \(\log(q/(q-1))\), with convergence of the bounded mass deficit. It extends the finite return test of [Pillar 18, §3.2](../astra_datg18_directed_expanders_mixing_cutoff_allq/report.md). Equation (5) proves the claim for (34). \(\square\)

### Power balls and the charge that is lost

In the convention of [Pillar 9, §1](../astra_datg9_directed_sheaves_and_gammoids_allq/report.md), continuum \({\rm PB}(k)\) is
\[
 \forall w\in\mathcal D,\quad
 \operatorname{ess\,inf}_x\big(kTw(x)-H_k^\top w(x)\big)\le0.
 \tag{37}
\]
It asks for a backward ball against an outgoing row. Exactly as in (26), (37) is equivalent to
\(\inf_{p\in\mathcal D}\|(kT^*p-H_kp)_+\|_1=0\).
Indeed this is the \(L^1\) distance between the convex set of these outputs before taking positive parts and the nonpositive cone. A positive distance gives strict separation by a nonnegative bounded \(w\), which normalizes to a witness. Conversely pair a purported strict witness against the approximating outputs, first truncating and renormalizing \(w\) since the bounded kernels act continuously from \(L^1\) into \(L^\infty\).

At \(k=q-1\), (37) implies (33). It is equivalent to (33) if \(Z_U=0\). The subtraction of the defect in (33) is exactly the weakening required on a general support. Under either symmetry hypothesis 2 or 3 in Theorem 2, the constant dual certifies (37) simultaneously through \(q\), since \(k d^-\le\mu B_k(x)\). At a supercritical regular maximizer even \(w=1\) violates (37) at \(q-1\) by at least \(q\alpha-1\) at a.e. root, since \(B_{q-1}^-(x)\) misses \(O_x\). In particular the obstruction is uniform in the roots in this model.

### A spectral formula with a controlled cut error

Let \(H=H_{q-1}\), \(m=\int H>0\), \(z=\int Z_U\). For nonnegative \(L^2\) densities \(Q\) on the square supported by \(H^\top\), with integral one, the exact optimum is
\[
 \min_Q\|Q-J\|_2^2=\frac1m-1,\qquad
 m=1-\alpha-z.
 \tag{38}
\]
Cauchy–Schwarz gives the unique minimizer \(H^\top/m\). This is a joint density optimization with free row masses. Disjointness gives \(\langle U-\alpha J,Q-J\rangle=-\alpha\). The Cauchy bound \(\alpha/(1-\alpha)\) on the minimum in (38) therefore loses exactly \(z/[m(1-\alpha)]\).

For an operator version take the real singular expansion \(U-\alpha J=\sum_i s_i f_i\otimes g_i\), and a finite rank kernel \(V\) approximating \(Q-J\). Then
\[
 \alpha=-\sum_i s_i\langle f_i,Vg_i\rangle
         -\langle U-\alpha J,Q-J-V\rangle .
 \tag{39}
\]
The series converges absolutely by the Hilbert–Schmidt pairing. To use only cuts to control an approximation, reverse the roles. Let \(U_N=\sum_{i\le N}s_i f_i\otimes g_i\), and \(Q-J=\sum_j b_j u_j\otimes v_j\) be its own singular expansion. Truncate the latter at \(l\) to \(V_l\). Put
\[
 A_l=\operatorname{ess\,sup}_x\Big(\sum_{j\le l}b_j u_j(x)^2\Big)^{1/2},
 \qquad B_l=\operatorname{ess\,sup}_y\Big(\sum_{j\le l}b_j v_j(y)^2\Big)^{1/2}.
\]
Use \(Q=H^\top/m\), so nonzero singular functions are bounded by the kernel bound divided by the corresponding singular value. For any finite rank \(D\) one has
\[
 \left|\alpha+\langle D,V_l\rangle\right|
 \le \sqrt{\alpha(1-\alpha)}\,\Big(\sum_{j>l}b_j^2\Big)^{1/2}
      +K A_l B_l\|U-\alpha J-D\|_\square ,
 \qquad K=\frac{2\pi}{2-\pi/2}.
 \tag{40}
\]
Indeed subtract the exact pairing and factor \(V_l\) into inner products of the displayed weighted vector fields. To verify the constant, let \(M(Z)\) be the supremum of \(|\int Z\langle u,v\rangle|\) over finite-dimensional real unit-ball fields. Pad to unit length in separate coordinates. Signs of common Gaussian projections have expected product \(2\arcsin\langle u,v\rangle/\pi\), by the uniform angle in their plane. Products of signs cost at most \(4\|Z\|_\square\). Higher powers are tensor inner products, and the nonnegative coefficients of \(\arcsin t-t\) sum to \(\pi/2-1\). Hence \(M(Z)\le2\pi\|Z\|_\square+(\pi/2-1)M(Z)\), proving (40).

Thus an exact test is
\[
 \lim_{l\to\infty}\lim_{N\to\infty}
       -q\langle U_N,V_l\rangle\le1.
 \tag{41}
\]
One can replace \(U_N\) by any labeled cut-convergent finite rank approximants to \(U-\alpha J\), by (40). The order matters because the vector-field bounds may grow. The reachability projection must be formed from the actual support. Tiny positive entries can change it discontinuously. The test locates the missing bound on the signed pairings and does not assert it by spectral truncation.

### A movable charge in an atomless space

An identity operator on \(L^2\) is singular as a kernel measure. Moving an actual singleton of probability zero cannot yield a positive protection. Instead let \(G\ge0\) be a bounded row-stochastic density kernel, \(b\) a bounded probability density and \(\epsilon\ge0\). Write \(\mathcal C_\epsilon\) for the weak \(L^2\) closure of the convex set \(\{qT^*p+\epsilon(b-G^*p):p\in\mathcal D\}\). Then
\[
 \Phi_\epsilon(b,G)
 =\sup_{w\in\mathcal D}
     \left[\epsilon\langle b,w\rangle+
      \operatorname{ess\,inf}(qT-\epsilon G)w\right]
 =\min_{v\in\mathcal C_\epsilon}\operatorname{ess\,sup}v.
 \tag{42}
\]
The closed set of loads is weakly compact by uniform boundedness. If its minimum essential supremum exceeds a threshold, strict tests against normalized indicators cover this set. Take a finite subcover. The compact convex image of the loads under these tests misses the lower orthant at that threshold. Strict separation supplies nonnegative weights summing to one after normalization. The mixture of these indicators tests every load above the threshold with a uniform margin, giving the lower bound in (42) by varying \(p\). The reverse follows by pairing, first for bounded prices and then by truncation. Equivalently,
\[
 \Phi_\epsilon(b,G)=
 \min\{c:\inf_{p\in\mathcal D}
      \|(qT^*p+\epsilon(b-G^*p)-c)_+\|_1=0\}.
 \tag{43}
\]
The closure in (42) matters since the essential supremum need not be continuous in the strong load norm. Formula (43) follows directly by the separation proof of (37), with \(K=qU+\epsilon(1\otimes b-G)\). Bounded tests suffice by truncation. For finite step data the hull is already generated by densities.

Integrating the load or testing \(w=1\) gives \(\Phi_\epsilon\ge q\alpha\). By (26) and \(G\ge0\) one has \(\Phi_\epsilon\le q\alpha+\epsilon\|b\|_\infty\). Thus for fixed \(b,G\), \(\lim_{\epsilon\downarrow0}\Phi_\epsilon\le1\) is equivalent to CH. At a prescribed positive \(\epsilon\), a single pass \(\Phi_\epsilon\le1\) suffices. With any price \(w\) satisfying \(qTw=c1\) and \(\langle b,w\rangle\ge\operatorname{ess\,sup} Gw\), it forces \(c\le1\). This is the protected-maximum implication. For a stochastic selector \(P\) with invariant probability density \(p\), a load bound
\(qPT+\epsilon(G-PG)\le J\)
on kernels similarly gives \(qT^*p\le1\) by integration. These forms retain cancellation under averaging.

For the following substitution calculation use the same definition of \(\Phi\) for any binary kernel. On a partition into \(n\) equal cells use \(G\) equal to conditional averaging inside each cell, \(b\) uniform on the selected cell. For an outer graph \(A\) with complete joins and a doubly regular degree-\(a\) child inside each cell, the value \(\Phi_{\epsilon/n}(b,G)\) is exactly the finite protected game
\[
 \max_{w\in\Delta}\{\epsilon w_r+\min_i[(1-\epsilon)w_i+q(Aw)_i]\}.
 \tag{44}
\]
Indeed \(w_i\) denotes allocated mass. Conditional averaging gives \(Gw=nw_i\) in that cell for the corresponding input density. The internal minimum is at most its conditional mean \(a w_i\), and constant conditional densities attain this in all cells. No identity kernel on points was inserted. [Pillar 23, §2](../astra_datg23_one_protected_maximum_and_bilateral_coupling_allq/report.md) disproves the proposed universal \(1/n\) protection in [Pillar 15, §8](../astra_datg15_operadic_substitution_and_grand_allq_unification/report.md) for every \(q\).

Even at exact continuum equality, prescribed partitions can defeat **every** positive protection. In the forward circle take \(R=(0,a/2)\), \(G\) averaging on \(R,R^c\), \(b=1_R/\mu R\). The density \(w=1/2+1_{\cup_{i=0}^{q-1}(R+ia)}\) has \(qTw=1\), with \(Gw\) strictly below \(\langle b,w\rangle=3/2\) off \(R\). For \(F=(a/2,a)\), \(u=1_F/\mu F-1\), every row in \(R\) has \(Tu=1-a\), while \(Gu\) there equals \(\langle b,u\rangle\). Thus \(w+\tau u\) for small positive \(\tau\) is a probability price with protected score strictly above one uniformly on \(R\), and retains strict slack on \(R^c\) by boundedness. This proves failure at any \(\epsilon>0\) for that choice of cell. The conclusion concerns imposed protection, with unprotected value exactly one.

## 10. Where the general proof stops

Four facts can now be imposed together on the particular \(U_0\) of (3) if \(\alpha>a\).

* Its minimal presentation is twin-free and has infinite rank. The stationary walk mixes exponentially and satisfies the quantitative obstruction (12) to every periodic grading.
* The dual barycenter (27), incoming tail bound (24), and free-input value (32) hold. Neither the stationary input nor uniform input is automatically a dual.
* At a positive mass of marked pairs the least admissible sets strictly descend, and other pairs pay the reverse charge. The descent mass has to exceed both explicit losses in (34) in their indicated combination.
* Either there is genuine phase trimming, giving primality and a positive defect in (19), or every maximizer binds on all rows and any modular recursion must preserve the full optimum.

The geometric and symmetry arguments prevent the excess by different mechanisms. Symmetry fixes the size of the minimizing sets. Circular order turns a missing endpoint into a finite cycle on independently perturbed points. A cyclic grading permits the two-layer projection. None of these follows from a qualitative mixing rate. In particular [Pillar 18, Theorem 7.2](../astra_datg18_directed_expanders_mixing_cutoff_allq/report.md) concerns arbitrary proposed score weights against the ordinary finite walk. It supplies no sign for (34) on the regular limit. Likewise the short-word estimates in [Pillar 14, §7](../astra_datg14_graph_cstar_algebras_kms_and_free_prob_allq/report.md) control moments rather than positivity sets. The remaining question is whether a regular maximizing support can sustain the strict reverse of (34), equivalently the positive optimum error in (33). No claim of a counterexample follows from failure of a sufficient test.

## 11. Reproducibility and finite controls

Run from the project root.

```bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg26_continuum_extremizer_u0_and_variational_allq_strike/verify_astra_datg26.py
```

The [verifier](verify_astra_datg26.py) uses integers and rational numbers throughout its mathematical tests, writes no files and has no third-party imports. The recorded run passed **202,568 checks in 81 families**. A GNU time replay took **3.63 seconds** with peak RSS **17,276 KiB**, exit status zero and no warnings. The checks concern finite representations of the identities. They cannot certify a compactness argument, a new universal inequality, or a cited external theorem.

| Routine | Checks | What is compared |
|---|---:|---|
| Moser | 62,721 | Every admissible set for 266 weighted inputs, intersections of minimizers, half-grid coarea, both charge branches, (5), noncommuting steps and fractional intertwiners |
| Period | 15,843 | All two-layer projections of 218 models, equal and unequal masses, return composition, sharpness, exact rational Fejér tests and a finite-time minorization |
| Geometry | 56,510 | All 46,232 permutations at orders two through eight, the mixed-walk test by independent iteration through order seven, gap perturbations, interval displacement and protection failure |
| Towers | 20,002 | Nonuniform quotient scores, first-difference adjacency, backward and forward degrees, ball increments, module incidences, cylinder distances and the exact unresolved tail |
| Bilateral | 170 | Distinct positive laws, centered energy, both inverse identities and entropy identities after clearing log denominators |
| Returns | 6,780 | Cumulative versus exact powers, both defect terms, signed pairings, weighted corrected loads, cycle-polynomial coefficients and mixed insertions |
| Cuts | 39,840 | Exact circle cell integrals, all label cuts on the tested grids, vector tests, delayed representatives and independent double enumeration on small grids |
| Protected blocks | 702 | Lifted prices compared to (44), and exact nonnegative dual loads |

### Why these controls separate the hypotheses

**Strict descent is real.** Take a directed cycle \(K\) of \(q+1\) labels of mass one each. Every label also sends to a label \(b\) of mass one. Follow \(b\) by \(q\) successive cells of mass two each, sending completely to the next cell. The last sends to two fixed distinct labels of \(K\). Normalize by the total. Every row has raw degree two. Any closed walk leaving the cycle traverses the corridor and is longer than \(q\). The graph is strong. At a last-cell root the set \(K\) is admissible and its forced boundary costs just one. Thus the integrated deficit is positive and strict descent occurs, even with regular outgoing rows. A single complete join from one cell into a terminal cell gives equality in the charge inequality \(\int(d-\kappa)\le |D|\). These controls explain why averaging minima can lose information. The finite stationary version of this caution also appears in the corpus source CH.StrictCorrection.MoserStationaryMinimumControl.

**Noncentral steps.** In \(C_3\rtimes C_{2(qd+1)}\) the second coordinate acts by inversion at odd parity. Use all steps \((u,v)\) with \(1\le v\le2d\), except \((2,1)\). Conjugation can move an included step to the omitted one. A product of at most \(q\) steps has second-coordinate sum strictly between zero and the modulus. Its density deficit from \(a\) is \((q+6)/(6q(qd+1))\). The separate order-twelve enumeration tests all 242 nonempty step sets compatible with orientation, each at its own girth minus one.

**Unequal laws.** Use \(q+1\) cyclic layers with four positions apiece. In zero-based labels the successive rows to the next layer are \(\{1\},\{0,2\},\{0,3\},\{2,3\}\). The unnormalized right and left vectors per layer are \((1,2,1,1)\) and \((2,1,1,1)\). Every corresponding score equals two. After normalization this gives \(c=2/(5(q+1))\) in (29), with a nonconstant incoming law under the right weights. The code checks (31) at \(b=c(1-1/n^2)\) by multiplying the candidate coupling back on both sides. A rational identity \(\sum_j a_j\log r_j=0\) is checked as \(\prod_j r_j^{L a_j}=1\) for a common denominator \(L\). No numerical value of a logarithm or eigenvalue enters a decision.

**Two kinds of approximation.** For circle grids of order \(n=qd\) the conditional entries are \(1/2\) at offsets \(0,d\), one at offsets \(1,\ldots,d-1\), and zero elsewhere. This follows by comparing the two within-cell uniform offsets. These entries integrate cuts exactly. Treating their positive diagonal cells as a free support would be invalid. For a depth-\(l\) first-difference truncation with \(m=qd+1\) the empty diagonal cells instead give a free graph of order \(m^l\) and degree \((m^l-1)/q\). Each row loses \(a m^{-l}\). Conditional averaging fills those cells by \(a\), whereas continuing the construction fills them by a directed copy. The distinction underlies both the diagonal credit in (1) and the support caution after (41).
