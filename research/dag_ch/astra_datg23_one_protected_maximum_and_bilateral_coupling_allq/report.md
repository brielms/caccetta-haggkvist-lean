# How much of a maximum can a directed graph protect?

**Directed Algebraic and Topological Graph Theory · Pillar 23 · Integer cutoffs \(q\ge2\)**

## Abstract

The One Protected Maximum Conjecture of [Pillar 15, (26)](../astra_datg15_operadic_substitution_and_grand_allq_unification/report.md) is **false for each cutoff**. Two nested chains of directed cycles and one missing arc suffice. The resulting prime graph has incomparable open neighborhoods in both directions and a unique maximum in each positive equalizer. Its game slack is exponentially small in its order. We give separating prices, the exact algebraic threshold and its leading term, and an obstruction even to non-uniform diagonal discounts with a prescribed charge. The construction has proper walk-closed sets.

For arbitrary digraphs we characterize the entire feasible set by finitely many univariate determinant tests. Feasibility can return at an isolated endpoint after failing immediately to the right of zero. We compute the initial slope on the two optimal faces. We characterize the shape of every positive diagonal selector at positive equality, give a constructive entropy conversion, and strengthen the bilateral cut bound by retaining both projected directions and the inverse trace of a Schur complement.

A balanced reversal gives prime irregular examples with \(W=1\) and unique maxima. Its exact girth is three, so it answers the existential question in the stated domain at its lower endpoint only. A separate family of reversed joins satisfies strict weighted CH and generates under short walks for every cutoff. **No all-cutoff free sharp irregular construction or unrestricted CH proof is claimed.**

## 1. The two games and the logical target

Let \(D\) be a finite nonempty simple loopless digraph, \(A_{ij}=[i\to j]\), \(O(i),I(i)\) its open neighborhoods, \(M=I+qA\), \(J=\mathbf1\mathbf1^\top\), and \(\Delta\) the probability simplex. Freeness means no positive closed walk of length at most \(q\), equivalently directed girth greater than \(q\). A module is a set seen identically in both directions by each outsider. Prime means that no proper nonsingleton module exists. A walk-closed set contains the vertices of every walk of length at most \(q\) between its members. In a free graph a module is walk-closed, since changing the first tail of an exterior excursion to its last vertex would give a forbidden return.

For a real matrix \(B\) use finite minimax
\[
 v(B)=\max_{w\in\Delta}\min_i(Bw)_i
     =\min_{p\in\Delta}\max_j(B^\top p)_j .
\]
Weighted CH is \(v(M)\le1\), or \(\min_i(w_i+q w(O(i)))\le w(V)\) for every \(w\ge0\). At unit weights it gives \(n\ge q\delta^++1\). Conversely, at the level of universal statements a strict weighted failure can be perturbed and cleared to integers \(a_i>0\) with \(Ma\ge(a(V)+1)\mathbf1\). Replace vertex \(i\) by the cyclic interval \(I(qLa_i+1,La_i)\) with steps \(1,\ldots,La_i\), completing joins along old arcs. Internal step sums and projection of crossing walks preserve freeness. Order \(qLa(V)+n\) and minimum degree at least \(L(a(V)+1)\) violate the order bound for \(qL>n\).

The matrix \(M\equiv I\bmod q\) is invertible. Write \(x=M^{-1}\mathbf1,\ y=M^{-\top}\mathbf1,\ W=\mathbf1^\top x=\mathbf1^\top y\). If both vectors are positive, \(x/W,y/W\) are the unique optimal laws and \(v(M)=1/W\). Indeed each optimal law pairs to equality against the opposite strictly positive law, forcing every constraint tight. For a protection parameter \(e\in[0,1]\) and charge distribution \(b\in\Delta\) define
\[
 \phi_b(e)=v(M+e(\mathbf1 b^\top-I))
 =\max_{w\in\Delta}\{\min_i((M-eI)w)_i+e b^\top w\}.
\]
Thus \(\phi_{e_r}(e)\) is Pillar 15's \(\psi_D(1;e e_r)\) with the parameter shown explicitly. Here \(e_r\) denotes a coordinate vector. A pass means \(\phi_b(e)\le1\). Define \(\epsilon_*(D,r)\) as the supremum of positive passes for \(b=e_r\), assigning zero to an empty set. Compactness makes every positive supremum a maximum. Packing and covering have common value
\[
 L_b(e)=\sup_{u\ge0}\{\mathbf1^\top u:(M-eI)^\top u\le\mathbf1-e b\}
       =\inf_{w\ge0}\{(\mathbf1-e b)^\top w:(M-eI)w\ge\mathbf1\}.
\]
This is LP duality with value \(+\infty\) for an unbounded packing. Nonnegative coefficients allow scaling down to mass one, so a pass is exactly \(L_b(e)\ge1\). With a sink at \(e=1\) the packing is unbounded and the probability formulation still applies.

On a positive pair every passing probability \(u\) satisfies
\[
                  W-1\ \ge\ e(b^\top x-u^\top x).                  \tag{1}
\]
This follows by testing its column constraints on \(x\). For a maximum root the right side is nonnegative. [Pillar 15, Theorem 5](../astra_datg15_operadic_substitution_and_grand_allq_unification/report.md) gives a strong prime, two-sided irregular, open-antichain positive pair with \(W<1\) if CH fails, by minimizing order and then arcs. **Every pair** of vertices of that obstruction generates the whole graph under short walks. The conjecture in its §8 imposes only primality in place of this last condition. The distinction matters below.

## 2. A prime counterexample to one protected maximum

**Theorem (one missing join arc).** Fix any integer \(q\ge2\), put \(m=q+1\), and take any depth \(h\ge3\). There is a strong prime \(q\)-free digraph on \(n=m+2hq\) vertices, irregular in both directions, with both open families antichains and \(x,y>0\). Each equalizer has a unique maximum. Write
\[
 a=-1/q,\qquad c=(1-a^m)^{-1},\qquad t=m^{-h-1},\qquad
 \eta=1-cm^{-2h}.
\]
Then
\[
 W=1+\frac{qt^2}{\eta},\qquad
 \frac{W-1}{W}\le\epsilon_*(D,r)
 < B:=4q^2m^{-2h-1}<\frac1n
\]
at the maximum, with the same threshold on reversal. In particular **Pillar 15, Eq. (26) is false for every cutoff**. For fixed \(q\) the threshold is exponentially small in the order, so even replacing \(1/n\) by any fixed inverse power of \(n\) cannot repair it.

**Construction.** Use the directed cycle \(C_m\) with steps \(+1\) and slots \(0,\ldots,q\). Start with a marked singleton \(T_0\). Make \(T_j\) by substituting \(T_{j-1}\) in slot zero, leaving the other slots singleton and keeping the mark. In the outer cycle put two copies of \(T_h\) at 0 and 1, leaving all other slots singleton. Call the resulting graph \(D_0\), and the two marks \(u,v\), respectively. Delete just \(u\to v\) to obtain \(D\). The reflection \(i\mapsto1-i\) at the outer level and \(i\mapsto-i\) at every inner level gives an isomorphism to the reverse that exchanges the marks.

The order follows from \(|T_h|=1+hq\). No short return can cross a cycle of slots, and deletion preserves this property. Each child is strong, and at least one arc of each required outer join remains. The two marked vertices have identical internal outdegrees. Their respective external outdegrees are \(|T_h|-1\) and 1. Reverse by reflection.

To check incomparability, two tails in the same slot have incomparable internal rows by recursion. For two distinct slots \(i,j\), the tail in \(i\) reaches the next slot, which the other cannot reach unless \(j=i+1\). In that case the second tail misses itself internally. If the first row has the unique omission, the second tail also misses an internal predecessor by orientation and strong connectivity, so still cannot contain the first row. This proves both ordered comparisons and reflection handles columns.

For primality, a module touching at least two outer slots must touch them all. Otherwise there is a touched slot followed by an untouched one. Some vertex of the latter receives from a chosen member of the former and from no member in any other touched slot. Even at the damaged join there is such a vertex. Once all slots are touched, no outside vertex can remain in slot 0, since it receives from slot \(q\) but not from 1. None can remain in 1, since it sends to 2 but not to 0. In an intact \(T_j\) the same argument for touched slots, with full joins, shows that a module crossing slots is the whole graph. A nonsingleton module inside one slot must lie in slot zero. Recursion thus puts the mark in every nonsingleton module of \(T_j\). In \(D\), any such module confined to a child is distinguished by the opposite mark. This proves primality.

Either large child is closed under walks of length at most \(q\) between its members. A walk leaving and returning would need at least \(m\) changes of outer slot. Thus this example **does not** refute a version restricted to graphs in which every pair generates the whole vertex set by short walks. Equation (26) as stated has no such restriction.

### Exact inverse and the obstruction

Let \(M_0=I+qA_{D_0}\), \(Z=M_0^{-1}\). A leaf \(i\) of the substitution tree has depth \(d_i\) counting cycle nodes from the outer one. The vector \(s_i=m^{-d_i}\) solves both equalizer equations for \(D_0\) and has mass one. Indeed every cycle divides the mass equally among its slots, and internal scores pass that mass to the parent. The first column of the cycle score inverse is
\[
 R_j=\frac cq a^{[j-1]_m},\qquad R_j+qR_{j+1}=[j=0],
\]
where brackets in the exponent denote least nonnegative residues.

For leaves \(i,j\) let \(\ell\) be their first differing level and \(b\) the difference of their slot labels there, row minus column modulo \(m\). For \(i=j\) use \(\ell=d_i,b=0\). Then
\[
 Z_{ij}=m^{2\ell-d_i-d_j}
 \left(R_b+(R_0-1)\sum_{k=1}^{\ell-1}m^{-2k}\right).
\]
To see this, solve for a point source in a child. If its local inverse column has total \(z\), the block totals solve the cycle system with source \(z\) at that slot, by pairing each child equation with its mass-one left equalizer. In any other child the answer is the new total times its right equalizer. In the source child the old answer acquires \((R_0-1)z\) times its right equalizer. Here \(z\) is the local left equalizer at the source. At the separating node this gives the \(R_b\) term, also for equal leaves using the last cycle. Each successive common ancestor contributes the stated correction with two more factors \(1/m\).

Consequently \(-6/7\le q Z_{ij}\le8/7\). Indeed \(c\le8/7\), \(|R_0|\le1/7\), the negative part of \(qR_b\) is at most \(4/7\), and the correction costs at most \(8q/(7(m^2-1))\le2/7\). Also \(qZ_{vu}=c m^{-2h}\). The rank-one update gives
\[
 M^{-1}=Z+\frac q\eta Z e_u e_v^\top Z,\qquad
 x=s+\frac{qt}{\eta}Ze_u,\qquad
 y=s+\frac{qt}{\eta}Z^\top e_v .
\]
Summing proves the formula for \(W\). Since \(\eta\ge1-8/(7\cdot3^6)>48/49\), both equalizers have entries at least \(t/8\), and differ from \(s\) by less than \(2t\) in sup norm. Every outer singleton therefore exceeds every coordinate in the large children by at least
\[
 m^{-1}-m^{-2}-4t>1/(2m).
\]
The singleton coordinates of \(x\) are \(1/m+(qt/\eta)m^{-h}R_j\) for \(2\le j\le q\), all distinct. The maximum occurs at the smallest available odd index in this range if one exists, and at the only index otherwise. Reflection identifies the reverse maximum.

Let \(p\) be any probability meeting the protected row at that maximum \(r\) and parameter \(e\in(0,1]\). Every vertex has an exit, so some target constraint gives \(q p_i\le1\) for each \(i\). The \(q-1\) outer singletons can hold at most \((q-1)/q\) in total. Pairing the constraints with \(x\) gives
\[
 W-1\ge e(x_r-p^\top x)\ge\frac{e}{2mq}.
\]
Thus \(\epsilon_*\le2mq(W-1)<B\). The reverse estimate follows from reflection. The strict inequality \(nB<1\) follows from \(n\le(2h+1)m\) and \(4(2h+1)<m^{2h-2}\) for \(h\ge3\), by the geometric growth of the right side. Finally \(p=y/W\) works at \(e=(W-1)/W\) for **any** root or mixture, giving the lower bound. The game value is exactly \(1/W<1\), so weighted CH holds strictly on every nonzero weight vector.

Even mixtures of the high coordinates fail. The variation between singleton coordinates is at most \(4t m^{-h}\) by the formula for \(R_j\). Thus for any probability \(b\) on those singletons,
\[
 b^\top x-p^\top x\ge 1/(2mq)-4t m^{-h}>1/(3mq).
\]
Here \(24q<m^{2h}\). Pairing now gives \(e\le3mq(W-1)<B\) as well.

There is also an explicit separating price at every \(B\le e\le1\). Choose one successor \(f(i)\) of each outer singleton and put
\[
 z=x+\frac{e}{2mq}\sum_{i\ {\rm outer\ singleton}}e_{f(i)}.
\]
The singleton scores under \(M-eI\) increase by at least \(e/(2m)\). Each other score was already at least \(1-e x_r+e/(2m)\). Subtracting \(z(V)-e z_r\) from this common lower bound leaves at least \(e/(2mq)-(W-1)>0\). For a mixture of the singleton roots the additional loss is at most \(4etm^{-h}\), still leaving strict separation by the mixture estimate.

### An algebraic specification of the actual threshold

For **every depth \(h\ge3\)** the threshold is the unique real zero in \((0,B_1)\), \(B_1=2mq(W-1)\), of the integer polynomial
\[
        (\mathbf1-e e_r)^\top\operatorname{adj}(M-eI)\mathbf1-\det(M-eI).
\]
We give the isolation proof because a single-root pass need not be monotone. At \(B_1\) and beyond the mass argument above is strict, since the singleton gap strictly exceeds \(1/(2m)\).

Write \(H=M^{-1}\) and use \(\|f\|_s=\max_i |f_i|/s_i\) and its induced matrix norm. The identity \(1-R_0=c\) and \(c\le81/80\) (a positive \(a^m\) requires \(q\ge3\)) improve the earlier entry bounds to
\[
 -c(1/q+1/(q+2))\le q Z_{ij}\le c.
\]
Since \(\eta>99/100\), both \(x_i/s_i,y_i/s_i\) lie strictly between \(1/5\) and \(21/10\). Further,
\[
 \max\{\|qZ\|_s,\|qZ^\top\|_s\}\le3(h+1),\qquad
 \max\{\|qH\|_s,\|qH^\top\|_s\}\le(25/4)(h+1).
\]
Indeed, in a row of the rescaled matrix the factor multiplying the bracket in the inverse formula is \(m^{2\ell-2d_j}\). Its sum over any one slot at level \(\ell\) is at most one, because the unsquared local leaf masses sum to one. At each separation level the \(q\) other slots contribute at most \(c(q/(q-1)+q/(q+2))\le5c/2\) in total to the absolute row sum for \(qZ\). The diagonal contributes at most \(c(q^{1-m}+1/(q+2))\le c/2\) once. The transpose permutes the slot differences. The rank-one update multiplies these bounds by at most \(1+c/\eta\), since \(s_u=s_v=\min s_i\) and \(|qZ_{ij}|\le c\).

For \(0\le e\le B_1\) set \(\theta=e(25/4)(h+1)/q\). Then
\[
 q\theta\le\frac{25(h+1)q^2}{2\eta m^{2h+1}}<1/10,\qquad
 m\theta<3/20 .
\]
For the first inequality after replacing \(\eta\) by \(99/100\), the upper bound decreases with \(h\ge3\) and \(q\ge2\), and \(m/q\le3/2\). Both perturbed inverses therefore exist. Put
\[
 w(e)=(M-eI)^{-1}\mathbf1,\qquad
 p(e)=(M-eI)^{-\top}(\mathbf1-e e_r).
\]
Their differences from \(x,y\) are \(e(I-eH)^{-1}Hx\) and \(e(I-eH^\top)^{-1}H^\top(y-e_r)\). Since \(\|y-e_r\|_s\le m\), the geometric series gives
\[
 \|w(e)-x\|_s\le (21/10)\theta/(1-\theta)<1/(4q),\qquad
 \|p(e)-y\|_s\le m\theta/(1-\theta)<1/5 .
\]
Both vectors are positive. Thus they solve the covering and packing programs with common value \(L(e)=\mathbf1^\top p(e)=(\mathbf1-e e_r)^\top w(e)\). We have \(L(0)>1>L(B_1)\). At a crossing \(p(e)\) is a probability. Differentiation of the inverse and the preceding mass estimate give
\[
 L'(e)=p(e)^\top w(e)-w_r(e)<-1/(2mq)+2\max_i s_i/(4q)=0 .
\]
Every crossing is strictly descending, hence there is only one. No parameter beyond \(B_1\) works. This proves the specification and shows the passing set here is exactly the interval through the displayed root.

**Corollary (leading term).** For each fixed cutoff as the depth tends to infinity,
\[
 \frac{\epsilon_*}{W-1}\longrightarrow \frac{m(q+2)}2,
 \qquad \epsilon_*\sim\frac{q(q+2)}{2m^{2h+1}} .
\]
Indeed \(\|x-s\|_\infty,\|y-s\|_\infty<2t\), so both differences tend to zero even in the ordinary one-norm. The preceding weighted norm bounds also tend to zero uniformly for \(0\le e\le B_1\) and control the one-norm since \(\sum s_i=1\). Hence \(L'(e)=s^\top s-1/m+o(1)\) uniformly. The squared mass of the local law of \(T_h\) is \(m^{-2h}+q\sum_{j=1}^h m^{-2j}\to 1/(q+2)\). Thus \(s^\top s\to(q-1+2/(q+2))/m^2\), and the limiting derivative is \(-2/(m(q+2))\). Apply the mean value theorem between zero and the threshold.

## 3. The feasible set, its initial slope and sharp rigidity

### Exact global characterization

**Theorem (determinant test).** For any graph and root put \(N=M-J,\ R=\mathbf1 e_r^\top-I\). Stack \(I\) above \(-(N+eR)^\top\) to form the \(2n\) affine rows of \(G(e)\). For every choice \(S\) of \(n-1\) rows put
\[
 B_S=\begin{pmatrix}\mathbf1^\top\\G_S\end{pmatrix},\quad
 d_S=\det B_S,\qquad z_S=\operatorname{adj}(B_S)e_1 ,
\]
where \(e_1\) here selects the first equation. Ignore identically zero determinants. Let \(\mathcal T\) contain 1 and the real roots in \((0,1]\) of the nonzero polynomials \(d_S,(Gz_S)_i\) for all these choices. Then
\[
 \boxed{\quad\epsilon_*=\max\big(\{0\}\cup
 \{a\in\mathcal T:\exists S,\ d_S(a)\ne0,\ d_S(a)G(a)z_S(a)\ge0\}\big).\quad}       \tag{2}
\]
In particular positivity is exactly the existence of one passing sign test in this finite list. The polynomials generating the list have degree at most \(n\). Replacing \(e_r\) by any rational \(b\) works unchanged.

*Proof.* A pass is a probability satisfying \(G(e)u\ge0\). A nonempty feasible polytope has a vertex, where the mass row and \(n-1\) active rows can be chosen independent. Cramer's rule gives \(u=z_S/d_S\), hence precisely the displayed signs. Off the finite list all signs are constant on each open interval. Feasibility is closed under limits by compactness of the simplex. The largest positive feasible point is therefore on the list. This proves (2), including isolated points and degenerate vertices. For a pass throughout some right neighborhood of zero use the same test with signs of the **lowest** nonzero coefficients and retain identically zero inequalities. This is a second, local, necessary and sufficient criterion. \(\square\)

There is also a price description. For each \(w\in\Delta\) remove the open interval on which **every** inequality
\[
                (Mw)_i-1+e(w_r-w_i)>0
\]
holds. Intersecting half-lines gives the endpoints by division, with zero slopes tested directly. The complement of the union in \((0,1]\) is exactly the passing set by minimax. A list of prices can sometimes certify an entire excluded region without any vertex enumeration.

### What the two faces determine

Let \(v=v(M)\), \(\mathcal X=\{w\in\Delta:Mw\ge v\mathbf1\}\) and \(\mathcal Y=\{p\in\Delta:M^\top p\le v\mathbf1\}\). At \(v=1\) these are the sharp primal and dual faces.

**Theorem (one-sided derivative).**
\[
 \phi_b'(0+)=
 \max_{w\in\mathcal X}\min_{p\in\mathcal Y}(b-p)^\top w
 =\min_{p\in\mathcal Y}\max_{w\in\mathcal X}(b-p)^\top w .             \tag{3}
\]
For a positive pair this reduces to \((W b^\top x-y^\top x)/W^2\).

*Proof.* Write \(R_b=\mathbf1 b^\top-I\). With optimizers \(p_e,w_e\) at \(e>0\), use any \(w\in\mathcal X,p\in\mathcal Y\) to sandwich the difference quotient between \(p_e^\top R_b w\) and \(p^\top R_b w_e\). The values are Lipschitz by the payoff bound, hence limits of optimizers on subsequences are optimal at zero. Take a converging subsequence for both laws and the quotient. The lower bound holds for every \(w\), the upper for every \(p\). Minimax on the compact faces squeezes both to the same value. All subsequences give (3). \(\square\)

If \(v<1\), a minimizing law passes every \(e\le1-v\). If \(v>1\), a neighborhood of zero fails. At equality either strict sign in (3) decides the initial behavior, with a negative sign giving success. For zero slope the coefficient test after (2) still decides it. A primal minimum-coordinate test would incorrectly allow arbitrary centers in place of the optimal dual face.

**Two separations.** Use an outer \(C_m\), \(m=q+1\), with just slot zero replaced by another \(C_m\). Here \(x=y\) gives mass \(1/m\) to each singleton and \(1/m^2\) to each inner vertex. At root 1, the slope is strictly positive. In fact the positive passing set is **exactly \(\{1\}\)**. By (1) any successful law must be supported on outer singletons and every column must bind, since \(x>0\). Column 1 requires \((1-e)u_1=1-e\). For \(e<1\) this contradicts the bound \(u_1\le1/q\) from any exit. At 1 the uniform law on the \(q\) singletons works. Thus the supremum need not measure an initial interval. In a second example use \(T_2\) of §2 in slot zero. A middle leaf \(r\) has \(x_r=1/m^2>\min x=1/m^3\), yet \(x^\top y\ge q/m^2>x_r\), so **all sufficiently small** positive parameters pass. In both examples the sharp primal law is unique. These calculations disprove the proposed characterization even with positive equalizers.

### A stronger obstruction at equality

**Theorem (arithmetic rigidity).** Suppose \(x,y>0,\ W=1\), \(x\) is nonconstant, and \(r\) maximizes \(x\). The passing set of positive parameters is finite. Any rational pass \(e=a/b\) in lowest terms with \(b>1\) requires \(b\mid q-1\) and every nonmaximizer to be an out-neighbor of \(r\). In particular \(1/n\) fails on every such strong free graph of order greater than one. With fewer than \(q\) maximizers on a sinkless graph, \(\epsilon_*=0\).

*Proof.* By (1) any passing \(u\) is supported on the maximizers, and \((M^\top-eI)u=\mathbf1-e e_r\) by positivity. For any nonmaximizer \(j\), the \(j\)th Cramer numerator must vanish, even if the matrix is singular, by multiplying by the adjugate. At zero that numerator is \(\det(M)y_j\ne0\). This proves finiteness. For rational \(e\) the integer matrix \(bM^\top-aI\) is invertible modulo \(b\), so is nonsingular over the rationals, and denominators of \(u\) are units modulo \(b\). The equation gives \(u\equiv e_r\bmod b\). At any nonmaximizer \(j\) we have \(q u(I(j))=1\). Reduction gives \(q[r\to j]\equiv1\bmod b\), proving the claim. Strong freeness gives \(n\ge q+1\). Finally each center has mass at most \(1/q\) by an exit constraint. \(\square\)

Thus a unique maximum is unnecessary for the fixed-scale obstruction. At a maximum of a positive pair the full dichotomy is as follows. If \(W<1\), (1) gives zero. If \(W>1\), strict slack gives positivity. At \(W=1\), constant \(x\) permits all sufficiently small parameters by the matrix construction in §5. For nonconstant \(x\) one need test only the positive roots through 1 of **one** nonmaximizer numerator, using (2)'s feasibility signs there. This criterion includes singular roots.

## 4. Sharp irregularity and walk closure

### Sharp equalizers under a balanced reversal

The following test separates the equality issue from the strict-failure issue. It gives an infinite family at every parameter. Its directed girth is **exactly three**, so its intersection with the admissible domain is precisely the endpoint \(q=2\). In particular, the proposed strict rigidity statement quantified over all \(q\ge2\) is false. The construction does not decide strict rigidity at larger cutoffs.

**Proposition.** Fix \(q\ge2\) and \(t\ge1\). Write \(m=3q+1\), \(s=qt+1\). In \(I(m,3)\) replace each slot \(0,\ldots,3q-1\) by a copy of \(I(s,t)\), with one marked vertex \(a_i\) in each. Leave slot \(3q\) a singleton \(z\). Use the complete substitution and then **reverse** the arcs
\[
          a_i\longrightarrow a_{i+2\bmod 3q}\qquad (0\le i<3q).
\]
The resulting graph is strong, prime, irregular in both directions and has both open-neighborhood families antichains. Every pair generates the graph under walks of length at most \(q\). Its two equalizers coincide and are given by
\[
       x_z=y_z=1/m,\qquad x_v=y_v=1/(ms)\quad(v\ne z).
\]
Thus \(W=1\), there is a unique maximum in both orientations and the protection threshold there is zero.

*Proof.* The selected arcs have base step two or three. They form disjoint cycles of length \(3q/\gcd(2,3q)\ge3\). The original graph has no digons, so reversal introduces neither digons nor parallel edges. The marked vertices in slots zero and two and an unmarked vertex in slot one form a triangle. The displayed laws solve both equalizations before the reversal by the constant block masses and internal tightness. Each affected row and column exchanges one marked vertex for another of equal mass, proving both identities afterwards. The laws are nonconstant, which precludes either constant degree sequence by invertibility. Within a slot the distinct internal neighborhoods have equal cardinality. Across slots, the three external out-slots are distinct intervals of length three. To see that the row from slot \(i\) cannot be contained in that from \(j\), choose a slot of \(O(i)\setminus O(j)\) in the base. If there is a choice other than \(j\), take an unmarked representative there (count \(z\) as unmarked). Otherwise the difference is exactly \(\{j\}\). If \(j\) is a singleton its own row misses it. In a large slot the first row hits every unmarked vertex whereas the second hits at most \(t<s-1\) internally. Transposition gives the identical argument on the reversed base order. Strong connectivity follows from the intact consecutive joins around the base.

For the closure assertion first observe that **every** pair generates \(I(qd+1,d)\), for any \(d\ge1\). Orient the shorter circular separation as a forward interval of length \(h\le\lfloor(qd+1)/2\rfloor\). For any intermediate position \(b\), a walk through it costs
\(\lceil b/d\rceil+\lceil(h-b)/d\rceil\le q\), since \(h\le(q-1)d+1\) and the sum is at most \(\lfloor(h-2)/d\rfloor+2\). Thus there is a consecutive pair \(i,i+1\). Going back from \(i+1\) to \(i\) in \(q\) steps of size \(d\) forces \(i+1+d\). All intervening positions from \(i+1\) to \(i+1+d\) are forced by two steps. Repeating this implication fills the circle.

Apply this argument internally if the initial pair is in one large slot. The whole slot is then present. An unmarked member reaches the mark in its own slot in two steps through the mark two slots ahead in the order skipping \(z\), so the closure meets two slots. For an initial pair in distinct slots this already holds. All intermediate positions used in the base argument lift with arbitrary unmarked representatives, since each traversed arc in those forcing walks of length at least two has an unmarked endpoint. Hence every slot is represented. Now the walk from the preceding slot to the following slot through any prescribed member of a given slot uses only intact consecutive joins. This fills every slot. A module in a \(q\)-free graph would be walk-closed, but here primality is needed even for the controls. Directly, an outside unmarked representative in a distinguishing base slot would distinguish members in two different slots. Equivalently the projection of a mixed module must be a base module. The base is prime by the closure argument and freeness (an exterior excursion from a module closes by changing its first tail to its last vertex). A mixed module must therefore meet every slot, making any outsider impossible by the intact preceding and following joins, which distinguish the two adjacent slots. A module in one large slot must be the entire slot by the internal version of this same interval argument and is distinguished by an external mark.

Finally pair any proposed protected inequality at \(z\) with \(x\). Positive protection forces the center law to have mean coordinate at least \(x_z\), hence to be concentrated on \(z\). An out-neighbor then receives load \(q>1\). The transpose has the same obstruction. \(\square\)

### How much of a join must a new short excursion destroy?

Here is a barrier to making the counterexamples generate under short walks. It permits changes at every vertex and does not assume that the perturbed equalizers are known.

**Proposition (loss of a cross join).** Let \(D_0=I(m,d)[H_i]\), where \(m=qd+1\) and \(d\ge1\). Suppose the children are strong, \(q\)-free and have positive probability laws \(w_i\) solving both internal equalizations. Singletons qualify. Put \(s|_{H_i}=w_i/m\), so \(M_0s=M_0^\top s=\mathbf1\). Modify arbitrary cross arcs, keeping all internals, to obtain a \(q\)-free graph \(D'\). Define the largest loss in units of one slot by
\[
 L=m\max_v\max\{s(O_0(v)\setminus O'(v)),\ s(I_0(v)\setminus I'(v))\}.
\]
If \(L<1/2\), every new arc reverses an old arc. Unless \(q=2\), the original arc joined consecutive slots. For such a reversal \(v\to u\), with \(u\in H_i\), \(v\in H_j\), every old arc of
\[
 B_a^+(u;H_i)\times B_b^-(v;H_j)\qquad(a,b\ge0,\ a+b\le q-2)
\]
is deleted, where the balls are closed. Two consequences follow.

* If every pair generates by short walks and at least one slot is nonsingleton, then
\[
 L\ge \min\big\{1/2,\ \min_{i,z\in H_i,\,\pm}w_i(B_{q-2}^\pm(z;H_i))\big\}.
\]
For \(q>2\) this lower bound is at least \(1/q\).
* If \(L<1/2\) and even one of \(M's\ge\mathbf1\), \((M')^\top s\ge\mathbf1\) holds, then either \(D'=D_0\) or \(q=2\).

*Proof.* Any prescribed two consecutive base arcs still lift between arbitrary endpoints. The two sets of possible intermediate vertices in their common slot each have normalized mass greater than half. A longer prescribed base walk lifts by choosing arbitrary surviving steps until its last two edges. A new cross arc has forward displacement \(k>d\). Its return displacement is \(h=m-k\le(q-1)d\). If \(q=2\) then \(h\le d\), giving the reversal immediately. Otherwise if \(h\ge2\), write it as a sum of \(\max(2,\lceil h/d\rceil)\le q-1\) positive steps at most \(d\). The lifted return is forbidden. Thus \(h=1\) whenever \(q>2\). In either case the old forward arc cannot survive, and any surviving arc of the stated rectangle would give a closed walk of length at most \(a+b+2\).

Without new arcs every slot stays closed under short walks, by projection. The rectangles with one radius zero prove the first bound. For positive radius, an internal closed one-ball in either direction weighs \(w_i(z)+(1-w_i(z))/q\ge1/q\).

Finally the one-sided hypothesis gives \(s^\top(M'-M_0)s\ge0\). Each reversal contributes zero and each unpaired deletion contributes a strictly negative amount. Thus every deletion is reversed. If \(q>2\), the rectangle with radii \((1,0)\) now forces \(v\to u'\) for every internal successor \(u'\) of \(u\). Propagating along paths in the strong child forces all of \(H_i\) to lose their old arc into \(v\), contradicting \(L<1/2\). With no reversals there were no deletions either. \(\square\)

For iterated substitutions of sharp intervals the ball lower bound is at least \(\min\{1/2,(q-2)/q\}\). Indeed an interval of step size \(d\) has \((q-2)d\) exterior sites reached by radius \(q-2\), with the entire corresponding slots available. In the initial slot induction supplies at least the fraction \((q-2)/q\), and the singleton starts the induction. Dividing by \(qd+1\) proves the assertion in both directions.

The distinction between the old law and the reoptimized laws is essential to the second conclusion. The bound by balls needs no such hypothesis. When \(q=2\) those balls have radius zero, and the marked reversal above loses exactly one marked atom per affected row and column.

### A walk-generating prime family at full protection

**Theorem.** For every \(q\ge2\) let \(n=5q+1\). On \(\mathbb Z_n\) use steps \(1,3,4,5\) everywhere and add just the arc \(0\to2\). This graph is strong, \(q\)-free, prime and irregular on both sides. Both open families are antichains, every pair generates all vertices by walks of length at most \(q\), and \(x,y>0\) have unique maxima at \(2,0\) respectively. Here \(W>1\) and \(\epsilon_*=1\) at **every** root in both orientations.

*Graph proof.* Step one gives strength and the maximum step excludes a short return. Reflection \(i\mapsto2-i\) identifies the transpose. The exceptional row has size five and the others size four. No translate of \(\{1,3,4,5\}\) other than itself fits in \(\{1,\ldots,5\}\), since the two extreme points differ by four and \(n\ge11\). Distinct translates are different by the unique largest circular gap. This proves incomparability.

Use only the four common steps to prove generation. Orient a pair in the shorter forward direction at distance \(a\le\lfloor n/2\rfloor\). For \(a>1,\ a\ne3\), first take step one. The remaining \(a-1\) is representable in \(\lceil(a-1)/5\rceil\) steps. Use fives and the remainder, replacing a five and a remainder two by three and four. The total length is at most \(q\) since \(a-1\le5(q-1)\). For \(a=3\) the return distance is \(5q-2\), attained by two fours and \(q-2\) fives. A forced gap four splits as one and three. Thus a consecutive pair is always present. From \(i,i+1\) the return of \(q\) fives forces \(i+6\), and \(i+1\to i+2\to i+6\) forces the next point. This generates the circle. Any module would be walk-closed, since an excursion to the exterior and back of length at most \(q\) would close by replacing its first vertex by its last. This proves primality.

For root \(r\) use uniform mass on \(r+5j\), \(0\le j<q\). Their open rows lie in the disjoint intervals of five consecutive positions partitioning the complement of \(r\). Thus \(qA^\top u\le\mathbf1-e_r\), proving full protection. Reflection gives the reverse.

*Proof of positivity.* Write \(S z(i)=z(i+1)\) and define \(z\) by
\[
 (q^{-1}I+S+S^3+S^4+S^5)z=e_0 .
\]
Multiplication by \(q\) gives a matrix congruent to \(I\bmod q\), so this is well-defined. We show
\[
        \max_i z_i-z_2<1,\qquad z_i>z_2\quad(i\ne2).
\]
Since \(\sum z_i=q/(1+4q)>0\), also \(1+z_2>0\). The equalizer is then
\[
 x_i=\frac1{1+4q}\left(1-\frac{z_i}{1+z_2}\right).
\]
Indeed the new arc adds \(q x_2 e_0\) to the old score, canceling the displayed correction. This proves positivity and the unique maximum. Reflection proves both for \(y\). Finally \(n=(1+4q)W+q x_2<nW\).

Here is a finite integer certificate for the infinite tail. For \(q\ge18\), put \(b_i=B_i/1000\) on \(-25\le i\le25\) and zero elsewhere, with consecutive entries
\[
\begin{array}{rrrrrrrrrrrrrrrrr}
-1&1&1&-2&2&-1&-2&5&-5&1&7&-13&12&0&-18&31&-24\\
-7&50&-74&49&32&-131&173&-91&-114&336&-394&150&359&156&-121&-185&-53\\
82&92&12&-51&-43&2&29&19&-5&-16&-8&5&8&3&-3&-4&-1
\end{array}
\]
for \(B\). Direct summation gives
\[
 \|B\|_1=2984,\qquad
 \|1000e_0-(S+S^3+S^4+S^5)B\|_1=26 .
\]
The indices from \(-30\) through \(25\) are distinct modulo \(n\). In cyclic convolution the matrix in the equation for \(z\) is convolution by a kernel \(a\). Thus \(a*b=e_0-c\) with \(\|c\|_1\le(26+2984/q)/1000<1/5\). Since \(z=b*\sum_{j\ge0}c^{*j}\), the sup norm error is at most \(\|b\|_\infty\|c\|_1/(1-\|c\|_1)<1/10\). Now \(B_2=-394\), all other entries lie in \([-185,359]\), and the error in a difference is less than \(1/5\). This proves both inequalities.

**Exact finite part of the proof.** On the entire prefix \(2\le q<18\) the same rational algorithm verifies \(8(\max z_i-z_2)<7\) and \(z_2<\min_{i\ne2}z_i\). Start with five formal variables \(Z_0,\ldots,Z_4\), and form affine expressions in increasing index order by
\[
 Z_{i+5}=[i=0]-Z_i/q-Z_{i+1}-Z_{i+3}-Z_{i+4}
 \quad(0\le i<n).
\]
Solve the five linear equations \(Z_{n+j}=Z_j\) for \(0\le j<5\). These encode exactly the nonsingular cyclic system. The accompanying function `check_interval_perturbation` implements this finite arithmetic and rechecks every original row, both equalizers and the structural claims. \(\square\)

## 5. Moving different amounts at different vertices

Write \(E=\operatorname{diag}(a_i)\), \(0<a_i\le1\). Use column charges \(c\ge0\), which may have the form \(e b\) or \(E b\) for \(b\in\Delta\). These are distinct conventions. With a positive pair and a probability \(u\), put \(\sigma=\mathbf1-c-(M-E)^\top u\). Then
\[
         W-1=\sigma^\top x+\sum_i u_i(c^\top x-a_i x_i).            \tag{4}
\]
Consequently a single passing row (\(\sigma\ge0\)) proves weighted CH whenever \(c^\top x\ge\max_i a_i x_i\). This is the calibration used below. Without it, one may trade column slack against a loss on the right of (4). For instance, taking \(b=u,\ c=E b\) cancels the discount entirely.

### Stochastic selectors and substitution

**Theorem.** Suppose \(P,B\) are row stochastic and some probability \(\pi\) satisfies \(\pi^\top P=\pi^\top B=p^\top\). Then
\[
                 P(M-E)+BE\le\beta J
                    \quad\Longrightarrow\quad M^\top p\le\beta\mathbf1 .          \tag{5}
\]
For \(B=I\) the hypothesis on \(\pi\) is automatic by stationarity. In that case one may replace \(E\) by \(sE\), \(0<s\le1\), changing \(P\) to \(P'=LP\) where \(L=s(I-(1-s)P)^{-1}\).

*Proof.* Average the rows by \(\pi\). For the second assertion the geometric series makes \(L\) stochastic and \(L(I-P)=s(I-P')\). Multiply \(PM+(I-P)E\le\beta J\) by \(L\). \(\square\)

For arbitrary cells with laws \(u_i\) supported on their respective cells, apply the same argument to the matrix with entries \(D_{ij}=\max_{v\in V_j}(u_i^\top M)_v\) in place of \(M\). The resulting dual is \(\sum_i p_i u_i\), since every individual target load is bounded by the corresponding cell maximum. This allows incomplete joins. More sharply, impose (5) separately for each target \(v\in V_j\), using loads \(\sum_i P_{ri}(u_i^\top M)_v\) in place of \((PD)_{rj}\) and the same correction \(((B-P)E)_{rj}\). Stationary averaging still cancels that correction.

For exact composition put
\[
 \Psi_{D,E}(t;c)=\min_{u\ge0,\ \mathbf1^\top u=t}
                  \max_j\{((M-E)^\top u)_j+c_j\}.
\]
Under a complete substitution \(X=G[H_i]\) in the directed-girth operad,
\[
 \Psi_{X,E}(t;c)=\min_{t_i\ge0,\ \sum t_i=t}
    \max_j\{\Psi_{H_j,E|_j}(t_j;c|_j)+q\sum_{i\to j} t_i\}.         \tag{6}
\]
Indeed each incoming external load is constant on its target block and the internal minima are simultaneously attainable, including at zero mass. The formula is associative by grouping leaf masses in either order. The one-vertex profile is \((1-a)t+c\). At \(B=I\) the full-matrix test at \(\beta\) is exactly the conjunction of (6) at \(t=1,c=E e_r\) for all roots, since its rows can be chosen independently. For fixed \(B\) the analogous rows have \(c=E B^\top e_r\). When common mixing must also be imposed, retain the attaining or feasible row laws and check the marginal equation in (5). The profile alone forgets it. Deleting cross arcs only lowers the value in (6).

### Which diagonal works at equality?

**Theorem (shape and construction).** Assume \(x,y>0,\ n>1\). At \(W=1\), a stochastic \(P\) with
\(P(M-E)\le J-E\) must be irreducible and satisfy
\[
             E x=t\mathbf1,\qquad P=(J-E)(M-E)^{-1}.               \tag{7}
\]
Conversely for every positive pair, set \(\beta=1/W,\ p=y/W,\ H=M^{-1}\). Choose
\[
 \rho=\min\{1/2,\ \min_i p_i/(8\|H\|_\infty)\},\qquad
 E_{ii}=\rho\,\min_j x_j/x_i
\]
with the maximum absolute row-sum norm. Then
\[
                   P=(\beta J-E)(M-E)^{-1}>0,\quad P\mathbf1=\mathbf1,\quad
                   P(M-E)+E=\beta J .                             \tag{8}
\]
In particular the existence of some positive diagonal with (5) at \(B=I,\beta=1\) is equivalent to \(W\ge1\). At equality all sufficiently small multiples of \(D_{1/x}\) work, and no other shape works.

*Proof.* At equality any stationary probability is the unique dual \(y>0\). The nonnegative matrix slack has vanishing \(y\)-average in every column, so the inequality is equality. The matrix \(J-E\) is invertible since \(\sum 1/a_i>1\) by the rank-one determinant formula. Thus \(P,M-E\) are invertible. If \(P\) has a proper closed communicating class \(R\), its stochastic restriction \(P_R\) is invertible by block triangularity. For \(j\notin R\) we obtain \(P_R M_{Rj}=\mathbf1\), so \(M_{Rj}=\mathbf1\), impossible since these entries are zero or \(q\). Every reducible finite chain has a proper closed class. Now \(P E x=E x\) by the matrix equality, and the maximum principle for an irreducible stochastic matrix forces constancy. This proves (7). It also explains why arbitrary coordinatewise shrinking cannot preserve feasibility.

For (8) the Neumann series gives \(\|(M-E)^{-1}\|_\infty\le 2\|H\|_\infty\). The difference from \(\mathbf1p^\top\) equals \((\mathbf1p^\top-I)E(M-E)^{-1}\), of norm at most \(4\rho\|H\|_\infty\le\min p_i/2\). As \((M-E)x=(\beta J-E)x=(1-\rho\min x_i)\mathbf1\), the row sums are one. Here \(x_i\le1\) by the equalizer equations. This proves the assertions using (5) for necessity. \(\square\)

There is an a priori, albeit very small, scale. Let \(D=(nq)^n\). Hadamard bounds the determinant and all cofactors in modulus by \(D\). By integrality \(\min y_i\ge1/D,\ W\le n^2 D,\ \|H\|_\infty\le nD\). Thus the same proof allows the fixed multiplier \(\rho=1/(8n^3D^3)\) in (8). This gives a single **calibrated root** test equivalent to weighted CH on a positive pair, at any designated root, by (4) and (8). The formula specifies a scale without measuring slack. Certifying the inequality at that scale still requires a mathematical argument.

### Why a prescribed root charge can still be too large

**Theorem.** On the graphs of §2 even allowing arbitrary \(0\le E\le I\) and \(c=e b\) supported on the outer singletons, subject to \(a_i x_i\le c^\top x\), forces exponentially small \(e\) for each fixed \(q\) as \(h\to\infty\). In particular for all sufficiently deep chains the prescribed \(1/n\) fails. This includes the charge \(E e_r\) with \(a_r=1/n\) at a maximum whenever the calibration holds.

*Proof.* Use \(\Delta_0=W-1\), \(\lambda=c^\top x\), and the notation \(t,m\) of §2. By (4) the slack has \(\|\sigma\|_\infty\le s:=8\Delta_0/t\), and \(\sum_i u_i(\lambda-a_i x_i)\le\Delta_0\). The exit cap \(u_i\le1/q\) puts at least \(1/(2q)\) on one of the two large children. Descend its nested zero slots for \(\ell=\lfloor h/2\rfloor\) steps. At a node \(H\) write \(T\) for its zero child and \(z=u(T)\). All columns in \(H\) except possibly the marked leaf have the same external load. Let \(c_0\) be one minus this load. There is no charge here. The first singleton column gives
\[
             c_0\le qz+u_1+s .
\]
Each singleton mass \(u_j\le c_0/q\), by its exit into the next slot, taking an unmarked head in \(T\) at the wrap. Such a head exists at every step used. Thus
\[
 u(H)\le z+c_0\le (1+q^2/(q-1))z+2s\le 2m z+2s.
\]
At the final node \(T'\), iteration gives \(u(T')\ge l:=(2m)^{-\ell}/(2q)-2s/(2m-1)\). This is positive for sufficiently large \(h\), since \(s=O_q(m^{-h})\) and \(\sqrt{2m}<m\). Every leaf there has \(x_i\le m^{-\ell-2}+2t\), by depth. By (4) and \(a_i\le1\),
\[
        e/(2m)\le\lambda\le m^{-\ell-2}+2t+\Delta_0/l .
\]
All three upper terms decay exponentially. Reflection proves the reverse statement. \(\square\)

This bound concerns a prescribed charge with a verifiable sign in (4). Removing that sign may permit larger charges while losing the implication to CH.

### Further prime families with a prescribed selector

**Corollary.** Start with \(I(qd+1,d)\). Choose any nonempty set of its arcs, expand precisely the slots incident to the chosen arcs into marked \(T_j\)'s of arbitrary positive depths, and delete the mark-to-mark arc over each chosen arc. The result is strong, free, prime, irregular on both sides and satisfies **strict** weighted CH for nonzero weights. The diagonal and selector (8) computed on the intact tree certify it at unit level without solving the damaged game.

*Proof.* Complete substitution preserves freeness by projection, and the surviving joins give strength. Within each expanded slot a deepest cycle contains a mark and an unmarked sibling of equal old degrees. At a tail slot the mark alone loses outgoing arcs and at a head slot it alone loses incoming arcs. For a module meeting two slots its projection must be a base module, since any outside slot has a representative untouched by deletions. Hence it meets all slots by interval primality. In each expanded slot every unmarked outsider distinguishes the incoming and outgoing neighboring slots, so every unmarked member is inside. The mark cannot remain outside either, by the now included untouched representatives of both neighboring slots. A module within one slot must contain its mark if nonsingleton, by the recursion of §2, and is then distinguished by the opposite mark. This proves primality.

On the intact tree the mass divided equally at each branching solves both equations. Apply (8) and decrease entries of \(M\), keeping the selector. Equality in the damaged game would require an optimal primal for the intact graph, necessarily that same positive law. A deleted arc lowers one of its binding rows strictly. Compactness gives strict inequality. \(\square\)

### A strict weighted theorem with a reversed join

The next family crosses the join barrier in §4. Its new arc overloads the intact dual, and every pair generates the graph under short walks. We make no positivity assumption about the reoptimized equalizers.

**Theorem.** Let \(m=q+1,\ s=qd+1,\ d\ge1\), and choose an integer \(k\) with \(1\le k\le q-1\) and \(k\ge q-2\). Replace slots 0 and 1 of \(C_m\) by two copies \(H_0,H_1\) of \(I(s,d)\), with marked zeros \(u,v\). Write \(\delta_i\) for internal directed distance. Delete from the \(0\to1\) join precisely the arcs \(a\to b\) with
\[
             \delta_0(u,a)+\delta_1(b,v)\le k,
\]
and add \(v\to u\). The new graph is strong, prime, two-sided irregular, open-antichain on both sides and \(q\)-free. Every pair generates it. It satisfies **strict weighted CH**.

*Proof of structure.* Every vertex in \(H_0\) still reaches every head \(b\) with \(\delta_1(b,v)=q\). Likewise every column in \(H_1\) retains every tail at distance \(q\) from \(u\). Thus the graph is strong. A short simple cycle must use the new arc. The remaining path from \(u\) to \(v\) must cross the join once, since a whole extra lap costs \(m\) steps. The deletion rule makes its length at least \(k+2\), giving a cycle of length at least \(k+3>q\). The loss \(L\) of §4 is exactly \((kd+1)/s\), attained at a mark. Degrees vary already among the tails in \(H_0\). Reflection exchanging the slots by \(i\mapsto1-i\) and negating the internal coordinates identifies the transpose.

Within each large slot the internal rows distinguish all ordered pairs. Each singleton tail sends to its entire following slot, which no other row covers, and no other row is confined to that slot. A tail in \(H_1\) reaches slot 2, whereas a tail in \(H_0\) does not. For the other comparison, the latter has \(d\) internal heads, of which the former can reach only \(u\), and only from \(v\). In the one remaining possibility its sole internal head is \(u\), so it is the immediate predecessor of \(u\) on a step-one cycle. Its internal distance from \(u\) is \(q\) and its full join cannot fit in the internal row of \(v\). This gives the antichains.

A pair in one large slot generates that slot by the interval argument of §4. It then forces a vertex of the other by a two-step walk through the reversed arc, using an intact tail at distance \(q\) from \(u\) or an intact head at distance \(q\) to \(v\). Given members of two different slots, consider both simple forward segments of the base between them. Each segment of length at least two lifts between its prescribed endpoints because the one damaged join has no empty row or column, and all other joins are full. Segments of length one have no interiors to force. Hence every slot is represented. From slot \(q\) through any intact tail in \(H_0\) to a represented vertex of \(H_1\) forces such a tail. From there through \(H_1\) to 2 forces all of \(H_1\), and an intact head forces all of \(H_0\) in turn. This proves generation and hence primality.

*Proof of the strict bound.* The intact dual gives mass \(c=1/(ms)\) to each vertex of the two large slots and \(1/m\) to each singleton. Move the entire mass of \(v\) to its immediate predecessor \(w=v-1\) in \(H_1\). This cancels the overload at \(u\). The exterior loads from \(H_1\) to slot 2 are unchanged. Internally the only increases in the column scores are \(c\) at \(w\) and \((q-1)c\) at \(v\), since the two step intervals differ by exchanging one endpoint. At \(v\) and at **each** of its \(d\) internal predecessors the old join lost at least \(qc\) from \(u\), as \(k\ge1\). All columns therefore have score at most one, with strict slack on those \(d+1\) vertices.

If a primal probability had every score at least one, pairing would force zero mass on those \(d+1\) vertices and equality of every row except possibly \(v\). At \(v-d\) the entire closed internal row has zero mass. Its exterior contribution \(q\) times the mass at slot 2 must be one. Every other binding row in \(H_1\) then has zero internal mass too, so \(H_1\) is empty of mass. The binding equations in \(H_0\) are now just its internal equalizer equations. They force total mass one there, contradicting the positive mass at 2. Compactness gives the strict bound. By (5) a constant selector at any sufficiently small positive diagonal is then available from a strictly feasible dual. \(\square\)

## 6. From the selector to an entropy gain

Here the selector is \(P\), an arbitrary input arc channel is \(R\prec A\), and \(C_{\rm off}=J-I\). The entropy in [Pillar 8, Theorem 11](../astra_datg8_directed_zeta_functions_and_dynamical_entropy_allq/report.md) compares **arc and off-diagonal** channels. A selector may put mass anywhere, including on the diagonal. In general subtracting its own entropy does not express that theorem. We give the conversion, using [Pillar 21, Theorem 2.1](../astra_datg21_channel_entropy_renyi_information_allq/report.md) and retaining the slack of (5).

Assume no sinks. Take (5) at \(\beta=1\) and let
\[
 d_j=\sum_i\pi_i[J-P(M-E)-BE]_{ij}=1-p_j-q p(I(j))\ge0.
\]
For each \(R\) solve the linear system
\[
 (1-p_j)z_j=\sum_i p_i(1-z_i)R_{ij},\quad
 Z=1-p^\top z,\qquad
 \mu_i=p_i(1-z_i)/Z,\qquad Q_{ij}=[i\ne j]z_j/(1-z_i).
\]
No \(p_j=1\) is possible by an exit constraint. The fixed-point map obtained by division carries the unit cube into \([0,1/q]^n\) and has sup norm contraction factor at most \(1/q\). Its unique solution sums to one by summing the equations. Thus \(Q\prec C_{\rm off}\) is stochastic and \(\mu^\top R=\mu^\top Q=\nu^\top\), with \(\nu_j=(1-p_j)z_j/Z\). On active columns write \(U_j(i)=\mu_i R_{ij}/\nu_j\). For natural logarithms and \(h_\mu(R)=\sum_i\mu_i H(R_i)\),
\[
 \boxed{\quad h_\mu(Q)-h_\mu(R)=\log q+
 \sum_{\nu_j>0}\nu_j\left[
 \log\!\left(1+\frac{d_j}{q p(I(j))}\right)
 +D_{\rm KL}\!\left(U_j\middle\|p(\cdot\mid I(j))\right)\right].\quad}       \tag{9}
\]
Indeed the \(Q\)-table equals \(p_i z_j/Z\) off diagonal. On the support of the \(R\)-table its logarithm splits into row and column terms. Equal margins imply that the gain is the divergence of the \(R\)-table from the \(Q\)-table. Condition on the output and then on \(I(j)\) to get (9), including zero entries by restriction to positive support. Equality requires both zero averaged slack and equality of the indicated conditional laws at every used output. For the literal selector comparison one adds \(h_\mu(R)-h_\mu(P)\) to (9). No uniform \(\log q\) gain over the selector itself is possible. On \(C_{q+1}\) the uniform selector works with \(E=0\) and the positive small-diagonal selectors (8) approach it, whereas every off-diagonal row has entropy at most \(\log q\).

Conversely if the channel condition holds for every \(R\), apply it to \(R_{ij}=A_{ij}w_j/w(O(i))\) for \(w>0\). The row entropy inequality \(H(Q_i)+Q_i\cdot\log w\le\log\sum_{j\ne i}w_j\) follows by nonnegativity of divergence to the normalized weights. The arc rows attain the analogous equality on \(O(i)\). Cancel the common output to obtain \(\log q\le\max_i\log((w(V)-w_i)/w(O(i)))\). Continuity gives weighted CH, hence (8) provides a positive diagonal selector on the positive-pair domain. The common input generally depends on \(R\).

## 7. Bilateral cut and inverse bounds

This section uses a strong graph on \(n>1\) vertices with a positive equalizer pair, allowing short cycles in the controls. Write \(D_z=\operatorname{diag}(z)\), \(d=n-1\), and set
\[
 K_+=MD_x,\quad K_-=M^\top D_y,\quad
 C=D_{\sqrt y}MD_{\sqrt x},\quad
 a=\sqrt{x/W},\quad b=\sqrt{y/W}.
\]
The two stochastic maps are adjoints between \(L^2(x)\) and \(L^2(y)\) since \(D_yK_+=K_-^\top D_x\). They contract by Jensen. In orthonormal coordinates \(Ca=b,\ C^\top b=a\). Write \(T=C|_{a^\perp}:a^\perp\to b^\perp\), \(B=TT^\top\). In this section \(P\) denotes a scalar product of squared singular values. Then
\[
 U=\operatorname{tr}B=qW-1-(q-1)x^\top y,\qquad
 P=\det B=(\det M)^2\prod_i x_i y_i.
\]
Indeed \(M_{ij}^2=qM_{ij}-(q-1)[i=j]\) and the constant singular value is one. Every lower bound reaching \((q-1)(1-x^\top y)\) forces \(W\ge1\), since the difference between \(U\) and that target is \(q(W-1)\).

### The baseline comparison

To specify exactly which quantities from [Pillar 15, Theorem 6](../astra_datg15_operadic_substitution_and_grand_allq_unification/report.md) will be compared, write \(\Gamma S=S\cup\bigcup_{i\in S}O(i)\). Let \(r_0\in S\subsetneq V,\ S\cap I(r_0)=\varnothing\) and put \(Y=y(S), X=x(\Gamma S), t=x_{r_0}, h_0=y_{r_0}\). The one-cut quantity is
\[
 L_S=\frac{th_0^2+(Y-th_0)^2/(X-t)-Y^2/W}{Y(1-Y/W)} .
\]
Indeed the table \(D_y M D_x\) has margins \(y,x\). Restricting its rows to \(S\) gives column totals \(c_j\) supported in \(\Gamma S\), with \(c_{r_0}=th_0\). The squared image norm under \(C^\top\) of the centered indicator in orthonormal coordinates is \(\sum_j c_j^2/x_j-Y^2/W\). Separating the root and using Cauchy on the rest gives the numerator. The denominator is the squared input norm. Thus \(\lambda_{\max}(B)\ge L_S\), with equality in this Cauchy step at a singleton.

For \(d>1\), the lower side of (19) takes the maximum of
\[
 \mathcal D(L_S,P),\qquad \max(L_S,f_*)+(d-1)f_*,\qquad
 t_*+(d-k)\max\{f_*,(P/p_*)^{1/(d-k)}\}.
\]
Here \(f_*\) is the inverse floor defined below when its hypotheses hold, otherwise use zero. The trace and determinant \(t_*,p_*\) are for the compression to \(k\) independent centered contrasts as defined below. The first expression is \(dP^{1/d}\) for \(L_S^d\le P\), and \(L_S+(d-1)(P/L_S)^{1/(d-1)}\) otherwise. This follows by fixing the largest eigenvalue, applying AM–GM to the rest and minimizing on the allowed interval. The second expression uses the common floor on those remaining directions. The propagated estimate below proves the third and strengthens it. The upper inequality \(U<(q-1)(1-x^\top y)\) in (19) is specific to \(W<1\).

### Both stationary metrics

Write \(T_\pm\) for the centered blocks of the **individual** walks in their own stationary probability metrics, with \(z_+=x,\ z_-=y\). For each sign set
\[
 P_\pm=(\det M)^2\prod_i(z_\pm)_i^2,\qquad
 A_\pm=\max\left\{dP_\pm^{1/d},\quad
  \max_{2\le j\le q}
   \frac{|\operatorname{tr}T_\pm^j|^2}{\|T_\pm^{j-1}\|_{\rm HS}^2}\right\}.
\]
**Stationary bound.** With \(\Delta=(q-1)\|x-y\|_2^2\),
\[
 U\ \ge\ \tfrac12(A_++A_-+\Delta)
 \ \ge\ dP^{1/d}+\tfrac12\Delta .
\]
For a \(q\)-free input every trace numerator uses \(\operatorname{tr}T_\pm^j=\sum_i(z_\pm)_i^j-1\).

*Proof.* For either sign and stationary law \(\pi\), the full squared norm is \(\sum_{ij}\pi_i K_{ij}^2/\pi_j\). Substituting \(K_{ij}^2=q(z_\pm)_j K_{ij}-(q-1)[i=j]\,(z_\pm)_i^2\) and using stationarity gives \(U_\pm=\|T_\pm\|_{\rm HS}^2=qW-1-(q-1)\|z_\pm\|_2^2\). Thus \(2U-U_+-U_-=\Delta\). AM–GM on squared singular values gives the determinant term since \((\det T_\pm)^2=P_\pm\). Hilbert–Schmidt Cauchy–Schwarz on \(T_\pm^\ast,T_\pm^{j-1}\) gives the other term. The denominators are positive by invertibility. Only holds contribute to the indicated traces under freeness. Finally \(P_+P_-=P^2\). In particular unequal marginals give a strict improvement over \(dP^{1/d}\). \(\square\)

### An inverse floor valid on either side of equality

For any real matrix \(R\) of row sum one put
\[
 \omega(R)=\tfrac12\max_{i,k}\sum_j|R_{ij}-R_{kj}|,\qquad
 g=\frac{1}{\min\{\omega((K_+K_-)^{-1}),\,\omega((K_-K_+)^{-1})\}} .
\]
**Inverse bound.** \(0<g\le\lambda_{\min}(B)\). Where the inverse minorization of [Pillar 15, (19)](../astra_datg15_operadic_substitution_and_grand_allq_unification/report.md) applies, \(g\ge f_*\).

*Proof.* Subtract the midpoint of the range of a function from all its coordinates before pairing with two rows. This gives \(\operatorname{osc}(Rv)\le\omega(R)\operatorname{osc}(v)\), even for signed \(R\), with \(\operatorname{osc}(v)=\max v-\min v\). The inverse products on the two centered spaces have real eigenvectors and the same eigenvalues, reciprocals of the eigenvalues of \(B\). Apply the inequality to a nonconstant eigenvector on each side.

For the comparison, let \(\delta=1-W>0,\ G=\delta(M-J)^{-1}=\delta M^{-1}+xy^\top\). Assume the lower bounds
\[
 G_{ij}\ge\ell_{ij}=\max\{[i\ne j]/|\det M|,\ [j\to i]\delta/q\},
 \qquad
 \alpha=W\min_{i,k}\frac{\sum_j\ell_{ij}\ell_{kj}/y_j}{x_i x_k},
 \qquad f_*=\delta^2/(1-\alpha).
\]
These are hypotheses on controls and consequences of minimality in Pillar 15. Direct multiplication gives
\[
 D_x^{-1}G D_y^{-1}G^\top
 =\delta^2(K_-K_+)^{-1}+(1-\delta^2)\mathbf1 x^\top/W.
\]
The stochastic left side dominates \(\alpha\mathbf1 x^\top/W\), so \(0\le\alpha<1\) by invertibility. Its rows have pairwise total variation at most \(1-\alpha\). Taking row differences proves \(\delta^2\omega((K_-K_+)^{-1})\le1-\alpha\). \(\square\)

### Independent contrasts and propagated contrasts

Let \(E,F\) have \(k\) orthonormal columns in \(b^\perp,a^\perp\), respectively, \(1\le k<d\). Examples are orthonormalizations of \(D_{\sqrt y}(\mathbf1_S-y(S)\mathbf1/W)\) and the analogous vectors for \(x\). Let \(\Pi_E,\Pi_F\) be their projections and \(h=d-k\).

**Two-sided cut bound.** Let \(L=T^{-\top}F\) and \(\Pi_L\) project onto its columns. Then
\[
\begin{split}
 U\ \ge\ &
 \|E^\top T\|_F^2+\|TF\|_F^2-\|E^\top TF\|_F^2\\
 &+\max\left\{h\big(P\det(E^\top L)^2\big)^{1/h},\quad
 g\big(d-2k+\operatorname{tr}(\Pi_E\Pi_L)\big)\right\}.
\end{split}
\]
*Proof.* Split \(T\) into four orthogonal blocks. The first line counts three blocks exactly once. In bases beginning with \(E,F\), the last block \(D\) has \((\det D)^2=P\det(E^\top L)^2\). Indeed when \(D\) is invertible, block elimination gives \(\det T=\pm\det D\det S\) with \(S\) its Schur complement, and the corresponding inverse block is \(S^{-1}\). Continuity covers singular \(D\). Apply AM–GM to \(DD^\top\). Also \(T(I-\Pi_F)T^\top\) has kernel \(\operatorname{im}L\) and nonzero eigenvalues at least \(g\), by compressing \(T^\top T\) to \(F^\perp\) within the centered space. Taking its trace against \(I-\Pi_E\) gives the second alternative. \(\square\)

**Propagated cut bound.** Take \(\operatorname{im}F=\operatorname{im}(T^\top E)\). Write
\[
 H=E^\top B E,\quad t_*=\operatorname{tr} H,\quad p_*=\det H,\quad
 \tau=\operatorname{tr}(H^{-1}E^\top B^2E),\quad
 Z=\operatorname{tr}((I-\Pi_E)B^{-1}),\quad r=(P/p_*)^{1/h}.
\]
Then
\[
 \boxed{\quad U\ \ge\ \tau+h r+g^2(Z-h/r)\quad
 \ge\ t_*+h\max\{g,r\}.\quad}
\]
Here \(\tau-t_*=\|(I-\Pi_E)BEH^{-1/2}\|_F^2\). This improves the multicut term of (19) strictly if the cut space is not invariant under \(B\), or if the residual Schur complement is nonscalar.

*Proof.* In a basis beginning with \(E\), write \(B=\left(\begin{smallmatrix}H&J_0^\top\\ J_0&B_0\end{smallmatrix}\right)\). The residual block of \(T\) times its transpose is \(S=B_0-J_0 H^{-1}J_0^\top\) by the formula for the projection onto \(T^\top E\). Therefore \(U=\tau+\operatorname{tr}S,\ \det S=P/p_*,\ \operatorname{tr}S^{-1}=Z\), using the trailing block of \(B^{-1}\). In particular \(S^{-1}\preceq g^{-1}I\), so the eigenvalues \(\lambda_i=\lambda_i(S)\) are at least \(g\). Jensen's inequality for \(u\mapsto e^u-g^2 e^{-u}\), strictly convex on \([\log g,\infty)\), gives
\[
 \sum_i(\lambda_i-g^2/\lambda_i)\ge h(r-g^2/r).
\]
AM–GM on the reciprocals gives \(Z\ge h/r\), strictly for a nonscalar \(S\). The displayed correction to \(t_*\) follows by expanding \(E^\top B^2 E\). \(\square\)

All quantities preceding the radicals admit rational evaluation. For example, use raw centered columns \(E_0,F_0\) in function coordinates with Gram matrices \(R_y=E_0^\top D_y E_0,\ R_x=F_0^\top D_x F_0\). Then \(\det(E^\top L)^2=\det(E_0^\top D_y K_-^{-1}F_0)^2/(\det R_y\det R_x)\). In the propagated bound use \(B=K_+K_-\) in the \(y\)-metric, subtracting the constant contribution one when tracing on a complementary space that still contains constants.

### Exact controls and tightness

Take \(C_n\) with \(n=q\) (short-girth control) or \(n=q+1\) (sharp free graph), \(c=1/(q+1)\). Then \(x=y=c\mathbf1,\ W=nc\), and
\[
 U=nc^2(1+q^2)-1,\qquad P=c^{2n}(1-(-q)^n)^2,\qquad
 L_{\{0\}}=U/d.
\]
The last equality follows by cyclic symmetry and equality in the singleton Cauchy step of (19). Indeed \(C=c(I+qS)\) with \(S\) the cyclic shift. On \(C_q\), \(H_N=(M-J)^{-1}=M^{-1}+cJ\), where
\[
 M^{-1}=\sum_{j=0}^{q-1}(-q)^jS^j/(1-(-q)^q).
\]
The most negative coefficient is \(-q^{q-2}/|1-(-q)^q|\ge-c\), strictly for \(q>2\), while the reverse arc coefficient is \(q^{q-1}/|1-(-q)^q|>c/q\). Thus \(H_N\ge0\), strictly positive off diagonal, and \(q(H_N)_{ji}\ge1\) on every arc \(i\to j\). Since \(\det(M-J)=(1-W)\det M\), integrality of the adjugate proves the other entry floor. For the one-dimensional centered space the direct check is \(g=f_*=U=P\). For \(n\ge3\) the singleton propagated correction is
\[
 \tau-t_*=\frac{2q^2 c^4 n(n-3)}{(n-1)^2 L_{\{0\}}}.
\]
Indeed the diagonal entries of \(CC^\top\) and its square are constant. The centered normalized singleton therefore sees the first two spectral moments divided by \(d\). Their variance divided by the first moment is the correction. The traces of \(S+S^\top\) and its square are \(0,2n\), with constant eigenvalue \(2\), giving the formula.

The asymmetric controls \(A_q\) are independent blowups of \(C_{q+1}\) with successive sizes \(2,3,1,\ldots,1\). For sizes \(n_i\), the forward layer values obey \(u_i=(1-u_{i-1})/(qn_i)\), and the reverse values obey the backward recurrence. A complete circuit contracts \([0,1]\) into its interior. They cannot agree, since agreement would force alternating values and hence alternating sizes, incompatible with the unique double and triple layers. Freeness follows by projection.

For comparison with (19), take \(L=L_{\{0\}}\), and use two cuts, the singleton and its closed out-ball of radius one. Independently on the opposite side use the last vertex and its closed in-ball of radius one. Labels follow the cyclic order, keeping layers consecutive. Each table entry is the exact integer \(\lfloor1000\,b/U\rfloor\) for the indicated lower bound \(b\). The columns give \(L\), the original AM–GM expression \(\mathcal D(L,P)\), the original \(\max(L,f_*)+(d-1)f_*\) where applicable, \(t_*\), the full multicut term in (19) with \(f_*=0\) where inapplicable, the new propagated bound, and the three-block sum plus its complementary **determinant** term alone.

| \(q\) | input | \(L\) | \(\mathcal D\) | floor | \(t_*\) | multicut | propagated | independent |
|---:|:---|---:|---:|---:|---:|---:|---:|---:|
| 5 | \(C_q\) | 250 | 971 | 281 | 517 | 977 | 998 | 900 |
| 5 | \(C_{q+1}\) | 200 | 968 | — | 412 | 973 | 994 | 779 |
| 5 | \(A_q\) | 106 | 276 | — | 312 | 414 | 554 | 665 |
| 7 | \(C_q\) | 166 | 983 | 184 | 339 | 985 | 997 | 660 |
| 7 | \(C_{q+1}\) | 142 | 982 | — | 290 | 984 | 996 | 576 |
| 7 | \(A_q\) | 75 | 274 | — | 224 | 364 | 455 | 499 |
| 9 | \(C_q\) | 125 | 989 | 135 | 253 | 990 | 997 | 503 |
| 9 | \(C_{q+1}\) | 111 | 989 | — | 224 | 990 | 997 | 450 |
| 9 | \(A_q\) | 58 | 290 | — | 174 | 352 | 419 | 393 |

The script checks these and the underlying inequalities at \(q\in\{2,5,6,7,8,9\}\), using only \(k<d\). To compare \(h(r-g^2/r)\) with a nonnegative \(ha\), compare \(r^h\) to the \(h\)-th power of the positive root of \(u^2=au+g^2\). Reduce that power to \(A u+B\) and square only after checking signs. Thus no singular-value approximations enter the table. In particular the strong compression on cycles still leaves slack on sharp inputs. The \(C_q\) tests exercise the inverse hypotheses while deliberately violating freeness. They supply no free failure.

## 8. What remains open

**OPM as stated is settled negatively.** The graphs of §2 are admissible for (26) at every \(q\). They defeat both orientations, every charge on the high singletons at the proposed scale, every inverse-polynomial replacement for fixed \(q\) along deep enough chains, and the calibrated non-uniform version at that scale. They are strict **successes** for weighted CH. In contrast, the reversal family of §4 has zero slack and zero positive protection at its maximum, with freeness exactly when \(q=2\). It also satisfies the stronger walk-generation condition at that endpoint. Consequently neither walk generation alone nor allowing an arbitrary positive scalar repairs OPM on the entire stated domain.

**Sharp irregularity.** The question whether such a graph can *ever* occur has answer yes. The construction with \(W=1\) does not give an admissible example for each larger cutoff. The existence or exclusion of sharp prime irregular positive pairs at general \(q>2\), and of walk-generating free OPM counterexamples at those cutoffs, remain unresolved here. The loss lemma excludes a concrete class of perturbations. The interval family and the reversed-join theorem show why the all-pairs condition is useful even though it cannot by itself restore the universal scalar assertion. Excluding \(W=1\) on a class would still leave the strict-failure side \(W<1\) to address.

**An exact surviving target.** The following statement, quantified over strong free prime two-sided irregular open-antichain positive pairs for which every pair generates by short walks, is equivalent to unrestricted CH at each cutoff. Set \(D_0=(nq)^n,\ \rho=1/(8n^3D_0^3),\ a_i=\rho\min x/x_i\). Require, at just one vertex \(r\),
\[
 \exists u\in\Delta,\qquad
        (M-D_a)^\top u\le\mathbf1-a_r e_r.                         \tag{10}
\]
In fact when \(W\ge1\), (8) supplies all rows. Conversely (4) makes \(W<1\) impossible even at a single row. The minimality reduction in §1 gives the universal implication. This is an exact reformulation. Inserting the unknown game value into (8) supplies no proof of (10) at unit level. The reciprocal shape is forced at sharp positive equality for a simultaneous selector.

A more structural sufficient target uses the extra hypotheses of the minimum. In the notation of §7 require that for some proper nonempty contrast space of dimension \(k<d\), on either side, the maximum of the stationary, independent and propagated lower bounds reach \((q-1)(1-x^\top y)\). For this target one may restrict to candidates with the inverse entry bounds and the strict rooted boundary inequalities of Pillar 15, Theorem 5. The propagated estimate identifies two specific sources of improvement over (19), the part of \(BE\) outside the cut space and the dispersion of the residual reciprocal eigenvalues. A proof must force enough of them from the graph structure. Merely taking \(k=d-1\) makes the Schur formula an exact evaluation of \(U\) with a scalar remainder, so that choice alone provides no new sign information. No argument here forces the required energy in general.

## 9. Exact verification and scope of the computations

The [standalone verifier](verify_astra_datg23.py) uses Python integers and rational arithmetic. From the repository root run

~~~bash
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 /usr/bin/time -v /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg23_one_protected_maximum_and_bilateral_coupling_allq/verify_astra_datg23.py
~~~

| Calculation | Exact checks |
|---|---|
| General threshold | All 64 loopless labelled three-vertex digraphs at each of \(2,5,8\), every root. Of 576 games, 354 have positive supremum and 15 of these have no initial passing interval. The three-row minors have degree at most two since the slope matrix has rank two. Quadratic surd signs and 2,880 direct LP comparisons check (2), including a rational sample below all positive breakpoints by the coefficient bound. |
| Faces | Ten differentiated equality systems and perturbed LPs, including five isolated passes at one. |
| One deletion | Depths 3 and 4 at \(q=2,3,5,7,11\), and depth 7 at \(2,3,5\). Both full inverse identities, 18,094 module closures, proper walk-closed children, 26 orientations and algebraic isolating intervals. The positive lower bound \((W-1)/W\) uses a feasible probability. Independent integer elimination at \(B_1\) gives matching covering and packing values below one. Explicit prices also separate all high mixtures at \(B,1/n,1\). |
| Sharp reversal | Seven controls, including three free examples, 34,773 pair closures for each of the module and walk tests, exact girth, mark losses, equalizers and forced point-mass obstruction. |
| Full protection | The finite prefix of 16 cutoffs and three tail samples for the interval perturbation, the Laurent residual certificate, 43,915 pairs by translation, disjoint covers in both orientations at every root. |
| Variable diagonals | Eighteen deep-chain mass bounds, 16 selectors including four failure-side controls, 12 profile compositions with local reconstruction against the full LP, four multi-deletion graphs and 14 strict reversed-join LPs with 3,018 pair closures. |
| Entropy | 28 equal-output checks with exact comparison of both sides of (9) by cancellation of rational logarithm arguments using integer greatest common divisors. |
| Bilateral | 18 pairs, 36 stationary laws, all short traces where applicable, independent minors, reciprocal floors, propagated Schur complements and the nine rows of the table in §7. |

All graph statements outside the explicitly identified finite prefix have mathematical proofs above. The samples of prime free graphs are nonexhaustive. The proof of the interval family's equalizer inequalities includes the finite rational prefix as indicated in §4. No Lean verification or unrestricted closure is claimed.

