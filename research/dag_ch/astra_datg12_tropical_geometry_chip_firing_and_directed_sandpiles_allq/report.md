# Directed sandpiles, interval gonality and the marked Jacobian of the CH score

**DATG · Pillar 12 · All integer cutoffs \(q\ge2\)**

## Abstract

Two integral operators govern different games on a digraph. The Laplacian conserves chips. The score operator \(M=I+qA\) measures the return on an allocation. On the sharp interval graph \(I(n,d)\), \(n=qd+1\), they are linked by an integral identity. After removing the two cyclic subquotients of order \(n\), the shifted group becomes the ordinary critical group of **another interval graph on the same vertices**, with \(q-1\) forward steps. In particular
\[
 |\operatorname{Jac}_q(I(n,d))|=n^2\kappa(I(n,q-1)).
\]
We give two small Smith presentations, a cyclicity criterion and a group-theoretic explanation of the two factors of \(n\). For outgoing divisor equivalence we prove
\[
 \operatorname{gon} I(n,d)
 =\min\left\{\binom{d+1}{2},\,n-\lfloor n/d\rfloor\right\}
 \qquad(2\le d<n).
\]
The proof uses a periodic burning process. On every strong Eulerian simple oriented graph, gonality is at least the minimum outdegree. A single added arc can invalidate the bound and preserve arbitrarily large girth.

For substitutions we compute each root cofactor, the two Smith forms and the shifted mark. For cycle fibers the integral extension can be calculated prime by prime. Its failure to split is visible at every cutoff. For integer score thresholds the least cost has an eventually periodic correction governed exactly by the order of the all-ones class. We give potential and firing criteria for weighted CH, a finite obstruction involving both marked groups and a pair of strong graphs indistinguishable by those groups but separated by equality in weighted CH.

These are all-parameter proofs and conditional tests. **The universal CH inequality remains open here.** The last section specifies the separate finite calculations. The proofs of the formulas below do not rely on those calculations. Claims of priority would require a wider literature review.

## 1. Two games and three quotients

Take a nonempty finite simple loopless digraph, \(A_{ij}=[i\to j]\), with \(n\) vertices, \(e\) arcs, \(d_i=d_i^+\), \(O_i=N^+(i)\), \(I_i=N^-(i)\), and \(\delta=\min d_i\). Let \(g\) be its directed girth, infinite for a DAG. The predicate `QFree(q)` means \(g>q\), equivalently no closed walk of positive length at most \(q\). Write \(\mathbf1\) for the constant column and \(J=\mathbf1\mathbf1^\top\). Our targets are
\[
 \min_i(Mw)_i\le \deg w:=\mathbf1^\top w\quad(w\ge0),
 \qquad n\ge 1+q\delta,\qquad M=I+qA.                       \tag{1}
\]
The second follows by taking \(w=\mathbf1\). For the converse between **universal** statements, perturb a strict failure to a positive rational one and scale to an integral witness \(w\). Substitute \(I(qNw_i+1,Nw_i)\) at each vertex, joining fibers completely along arcs. Short cycles cannot wrap inside a fiber or project to a positive closed walk in the base. The new minimum degree is at least \(N\min_i(Mw)_i\) and the order is \(qN\deg w+n\). Take \(qN>n\). See also [DATG 3, §§1–3](../astra_datg3_quiver_path_algebra_nullstellensatz_modq_allq/report.md).

Use \(L=\operatorname{diag}(d)-A\). Outgoing firing at \(i\) subtracts \(L^\top e_i\) from a column of chips. Write \(L_r\) for deletion of row and column \(r\), and \(\operatorname{coker} X=\mathbb Z^{\#\mathrm{rows}}/X\mathbb Z^{\#\mathrm{columns}}\). Distinguish
\[
 \operatorname{Jac}(D,r)=\operatorname{coker}L_r,\qquad
 \operatorname{Pic}^0(D)=\mathbb Z^V_0/L^\top\mathbb Z^V,\qquad
 \operatorname{Jac}_q(D)=\operatorname{coker}M .
\]
Here \(\mathbb Z^V_0=\ker\deg\). The outgoing sink group is \(\operatorname{coker}L_r^\top\), with the same invariant factors as the first group and a natural perfect pairing with it when finite. Indeed for any nonsingular integral matrix \(X\) the pairing of transpose and ordinary cokernels is \(u^\top X^{-1}v\bmod\mathbb Z\). Integrality against every \(u\) detects \(v\in X\mathbb Z^n\). We keep track of the transpose whenever vertex classes matter. Denote the orders of \([\mathbf1]\) for \(M\) and \(M^\top\) by \(h_R\) and \(h_L\), respectively.

### 1.1. Trees and the root emission

A rooted in-arborescence gives each nonroot one exit and sends every path to \(r\). Its count is \(\kappa_r=\det L_r\). To see the directed matrix-tree theorem in this convention, expand the determinant by multilinearity in the rows, choosing one \(e_i^\top-e_j^\top\) for each nonroot, with column \(r\) omitted. A cycle makes the selected rows dependent. Otherwise ordering by distance to \(r\) gives a unit triangular determinant. This proof works with arc weights by multiplying the weights of selected arcs. In particular
\[
 \operatorname{adj}L=\mathbf1\kappa^\top,\qquad L^\top\kappa=0.       \tag{2}
\]
If the rank is below \(n-1\) both sides of the first identity vanish. Otherwise its columns are constant by \(L\mathbf1=0\). Empty determinants are 1.

Assume strong connectivity in the sink-free game, with \(n>1\). Put \(b=\gcd_i\kappa_i\), \(\pi=\kappa/b\). Deleting coordinate \(r\) identifies the degree-zero lattice with the nonsink lattice. In passing from the outgoing sink group to \(\operatorname{Pic}^0\) the additional relation is the root emission \(\beta_r=(A_{rj})_{j\ne r}\). Its order is \(\pi_r\), since the integral kernel of \(L^\top\) is generated by the primitive vector \(\pi\). Thus
\[
 |\operatorname{Pic}^0(D)|=b,\qquad
 \operatorname{Pic}^0(D)=\operatorname{Tor}(\operatorname{coker}L^\top).
\]
The second assertion follows by splitting off the degree map to \(\mathbb Z\). In the Eulerian case \(\pi=\mathbf1\), so all roots give the same factors. This distinction is central to [Farrell and Levine, *CoEulerian graphs*](https://pi.math.cornell.edu/~levine/coEulerian.pdf).

### 1.2. Burning, stabilization and winnability

Fix a reachable sink \(r\), stop all chips there, and let \(T=L_r\). The killed random walk has transition matrix \(P_{ij}=A_{ij}/d_i\) off the sink. Within \(n\) steps there is a uniformly positive probability of absorption from every state. Consequently \(T^{-1}=(I-P)^{-1}\operatorname{diag}(1/d_i)\ge0\). The potential \(u=T^{-1}\mathbf1>0\) drops by one in the pairing with the chip vector at every legal outgoing firing. Hence stabilization terminates. If a nonnegative script \(z\) gives a stable upper bound \(f-T^\top z<d\), a legal script cannot first exceed \(z\) at \(i\). Just before that firing its coordinate at \(i\) has received at most the scripted arrivals and paid all its scripted departures. Comparing two completed scripts proves uniqueness.

For either \(C=T\) or \(T^\top\), call \(f\ge0\) **superstable** if no \(0\ne z\in\mathbb Z_{\ge0}^{n-1}\) has \(f-Cz\ge0\). Each class has exactly one such representative. Add a sufficiently large integral multiple of \(C(C^{-1}\mathbf1)\) to enter the orthant, clearing denominators. Repeated nonnegative script subtractions terminate by \(\mathbf1^\top C^{-1}f\). For uniqueness, if \(f-f'=Cz\), then \(f-Cz^+\ge0\). On positive coordinates of \(z\) this follows from \(f'\ge0\) and the off-diagonal signs, and on the others from \(f\ge0\). Exchange the representatives for \(z^-\).

For \(C=T\) superstability says exactly that every nonempty nonsink set \(S\) has some \(i\in S\) with
\[
                    f_i<|O_i\setminus S| .                           \tag{3}
\]
A failed test on \(S\) permits subtracting \(T\mathbf1_S\). Conversely take the maximum level set of any nonzero feasible script. These are the outgoing **parking functions**. Burn \(r\), then inspect arcs into burned vertices in a fixed queue order, ignoring burned tails. A tail skips its first \(f_i\) inspections and burns on the next, retaining that arc. A stalled set fails (3). Conversely, if (3) fails on a set then its first burn is impossible. To invert the map, run the queue on an in-tree, burning at the prescribed parent arc and counting skipped inspections. Each parent is eventually processed, so the two algorithms invert one another. This gives the parking/tree bijection directly, in the spirit of [Chebikin and Pylyavskyy](https://arxiv.org/abs/math/0307292). With cyclic orders at nonsinks each tree is also an acyclic rotor configuration. For the sandpile action and rotor routing see [Holroyd et al.](https://arxiv.org/abs/0801.3306).

There is also an explicit, choice-dependent bijection to the outgoing superstable representatives. Fix a Smith decomposition \(PTQ=\operatorname{diag}(s_i)\). Send a parking function \(f\) to the unique \(T^\top\)-superstable representative of the class of \(Q^{-\top}Pf\). Indeed the two Smith coordinate maps are \(P\) and \(Q^\top\) modulo the same diagonal. This also gives a tree bijection by composing with the queue above.

For \(T^\top\) on an Eulerian graph use (3) on the reverse graph. In general the full script test is safe. For example take \(I(n,2)\), add \(0\to3\), root at 0 and take ones only at \(n-2,n-1\), \(n\ge6\). The reduced matrix is unchanged by that arc. Outgoing parking fails on the whole nonsink set, while reverse burning in order \(1,\ldots,n-1\) succeeds. The reduced matrix here still comes from the original Eulerian graph.

A divisor \(F\in\mathbb Z^V\) is **winnable** if \(F\sim E\ge0\), with equivalence modulo \(L^\top\mathbb Z^V\). Its rank is \(\min\{\deg Z: Z\ge0,\ F-Z\text{ unwinnable}\}-1\) over integral \(Z\). Gonality is the least degree with rank at least one. Equivalently the union of the supports of effective representatives must be \(V\). Legal firing and divisor equivalence answer different questions.

There is a finite winnability algorithm even without balance. For each root-emission translate \(F_{\ne r}+j\beta_r\), \(0\le j<\pi_r\), take the \(T^\top\)-superstable representative \(s_j\). Winnability is equivalent to \(\min_j\deg s_j\le\deg F\). Indeed every effective representative reduces in its translate by nonnegative scripts, and their nonsink degree loss is the number of chips delivered to \(r\). Conversely put the remaining degree at the root. Testing \(F-e_i\) for all \(i\) gives an exact rank-one test.

## 2. What girth, degree and balance force

**Theorem 2.1 (free choices at the end of a burning order).** Let \(D\) be strong with \(n\ge2\) and girth \(g>q\). For every root \(r\),
\[
       \kappa_r\ge\prod_{v\in S}d_v\ge\delta^{g-1}\ge\delta^q,           \tag{4}
\]
where \(S\) consists of the last \(g-1\) vertices ordered by increasing distance *to* \(r\).

**Proof.** Fix a shortest-path exit in the prefix except at \(r\). Every choice of exits on \(S\) works because \(D[S]\) is acyclic and the prefix never reenters \(S\). Equivalently burn the zero prefix and burn the suffix in reverse topological order with arbitrary parking entries \(0,\ldots,d_v-1\). One may multiply the product by the tree count of the induced prefix. \(\square\)

If \(K>C=\sum_{i\ne r}(d_i-1)\) chips start at \(u\in O_r\), the nonsink odometer \(z\) satisfies
\[
 \sum_{i\ne r} d_i z_i\ge(g-1)(K-C),\qquad \sum_{i\ne r}z_i\ge g-1 .
\]
Label chips through the firings. At least \(K-C\) reach \(r\), each along a path of length at least \(g-1\). Even the first arrival requires that many firings. Also, the balanced multiset with \(\pi_i\) copies of every exit of \(i\) decomposes into simple directed cycles. At least \(\pi_i d_i\) cycles are needed for any fixed \(i\), giving \(\sum_j\pi_jd_j\ge g\max_i\pi_i d_i\). A directed cycle itself has gonality and tree count one for arbitrary girth.

**Theorem 2.2 (degree bound).** For a strong Eulerian simple oriented graph,
\[
            \operatorname{gon}(D)\ge\delta\ge\lambda(D)\ge\kappa_V(D),
\]
where the last two parameters are directed arc and vertex connectivity with the usual separating-cut conventions.

**Proof.** Suppose \(E\ge0\) has degree \(k<\delta\). For any effective \(E'=E-L^\top z\), each nontrivial upper level set \(S=\{z\ge j\}\) has
\[
 k\ge E(S)\ge\sum_{v\in S}(L^\top z)_v
   =\sum_{S\to S^c}z_{\rm tail}-\sum_{S^c\to S}z_{\rm tail}
   \ge|\partial^+ S|.
\]
The two boundary counts agree. In the underlying unit undirected graph each such cut has size at most \(2k\). Use the [Gomory–Hu cut-tree theorem](https://www.wisdom.weizmann.ac.il/~/robi/papers/AKT-SubcubicUnweightedGomoryHu-STOC21.pdf) and contract tree edges of weight \(>2k\). A leaf block \(X\), or the entire set for a one-node tree, has \(|\partial^+X|\le k\). No cut of undirected size at most \(2k\) splits it, by the path minimum property. Thus **every** such \(z\) is constant on \(X\).

For \(s=|X|\), orientation gives \(|\partial^+X|\ge s\delta-\binom{s}{2}\ge\delta\) if \(1\le s\le2\delta\). Hence \(s>2\delta\). At most \(k\) vertices of \(X\) have an outside predecessor. On all others \(L^\top z\) vanishes by balance, leaving more than \(k\) fixed coordinates. Some fixed coordinate is zero. Rank one is impossible. The connectivity inequalities follow from directed Menger or the usual cut bounds. \(\square\)

**Failure without balance.** For any \(q\) take \(n\ge2q+2\), \(3\nmid n\), and add \(0\to3\) to \(I(n,2)\). A simple cycle of length at most \(q\) advances at most \(2q+1<n\). Both connectivities and \(\delta\) equal 2, since one missing vertex can be skipped and some vertex has outdegree 2. Yet the gonality is 1. In the old degree-zero group the differences \(u_i=e_i-e_{i+1}\) obey \(2u_i+u_{i+1}=0\) and generate. The unchanged firing rows other than row 0 already generate the old relations by balance. The new relation kills \(e_0-e_3=3u_0\). The old order \((2^n-(-1)^n)/3\) from §3 is prime to 3 for \(3\nmid n\), as is also seen by expanding \((-2)^n=(1-3)^n\bmod9\). Thus every degree-one divisor is equivalent to every vertex.

## 3. Interval circulants

Let \(I(n,d)\) have vertices \(\mathbb Z/n\) and steps \(1,\ldots,d\), \(1\le d<n\). Its girth is \(\lceil n/d\rceil\), by the least possible number of summands of \(n\) from that interval. It is Eulerian and has vertex and arc connectivity \(d\). After fewer than \(d\) deletions of vertices, consecutive survivors can still advance around the circle. For \(n=qd+1\) both sides of (1) are sharp at the uniform law. For \(n>qd+1\) summing the scores proves strict slack for every nonzero weight.

### 3.1. Classical and shifted Smith forms at any length

Write \(N_n(X)=1+\cdots+X^{n-1}\),
\[
 B_d(X)=d+(d-1)X+\cdots+X^{d-1},\qquad
 F_d(X)=1+q(X+\cdots+X^d),\qquad
 F_d^*(X)=X^d+qN_d(X).
\]
Let \(C_f\) denote multiplication by \(X\) on \(\mathbb Z[X]/(f)\) in the power basis for monic \(f\). For a finite full-row-rank presentation \(U\) use \(\Delta_0(U)=1\) and \(\Delta_j(U)\) the gcd of absolute \(j\)-minors. The following matrices specify **every** invariant factor by \(\Delta_j/\Delta_{j-1}\). Omit unit factors, or pad with leading ones to recover the original matrix size. The same rule through the rank followed by zeros applies to singular square presentations.

**Theorem 3.1.** With a size-zero presentation for \(B_1=1\),
\[
\begin{aligned}
 \operatorname{Jac}(I(n,d),r)&\simeq\operatorname{coker}N_n(C_{B_d}),\\
 \kappa(I(n,d))&=|\det N_n(C_{B_d})|
 =\frac1n\prod_{\zeta^n=1,\ \zeta\ne1}
                       (d-\zeta-\cdots-\zeta^d),\\
 \operatorname{Jac}_q(I(n,d))&\simeq
              \operatorname{coker}\big(C_{F_d^*}^{\,n}-I\big),\\
 \det M&=\prod_{\zeta^n=1}F_d(\zeta),\qquad h_R=h_L=1+qd .          \tag{5}
\end{aligned}
\]
The matrix sizes are \(d-1\) and \(d\) regardless of \(n\).

**Proof.** Work in \(R=\mathbb Z[X]/(X^n-1)\), choosing the cyclic shift convention for the matrix in question. Inversion of \(X\) conjugates the two directions. The augmentation ideal \((1-X)R\) is the degree-zero lattice and multiplication by \(1-X\) identifies it with \(\mathbb Z[X]/(N_n)\), by cancellation in \(\mathbb Z[X]\). The Laplacian polynomial is \((1-X)B_d\), so its torsion is \(\mathbb Z[X]/(B_d,N_n)\). For the score, inversion and multiplication by the unit \(X^d\) replace \(F_d\) by \(F_d^*\). Reduce by each monic polynomial first. This is the companion-ring method, compare [Noferini and Williams](https://arxiv.org/abs/1908.07331). The eigenvalues of a shift give the products, with the factor \(n\) from the sum of the equal cofactors, the linear coefficient of \(\det(L+zI)\). Both equalizer vectors are \(\mathbf1/(1+qd)\), proving the mark orders. \(\square\)

In particular for \(d=1\) the ordinary group vanishes and the shifted group is cyclic of order \(|1-(-q)^n|\). For \(d=2\) the ordinary group is cyclic of order \(|N_n(-2)|=(2^n-(-1)^n)/3\). For fixed \(d\ge2\) all roots \(\alpha\) of \(B_d\) have modulus \(>1\), since \(\sum_{j=1}^d X^j=d\) in the closed disk forces \(X=1\). Consequently
\[
 \kappa(I(n,d))=\frac{d^n}{\binom{d+1}{2}}
           \prod_{B_d(\alpha)=0}|1-\alpha^{-n}|
 \ \sim\ \frac{d^n}{\binom{d+1}{2}} .
\]
Here roots count with multiplicity, \(|\prod\alpha|=d\) and \(B_d(1)=\binom{d+1}{2}\).

### 3.2. The dual interval hidden in the sharp score

**Theorem 3.2.** Set \(n=qd+1\), \(P\) the forward shift, \(S=P+\cdots+P^d\), \(Y=P^d\), \(U=\mathbb Z^n_0\), and
\[
       K=qI-N_q(Y),\qquad H=\operatorname{Jac}(I(n,q-1),0).
\]
Then \(K\) is the relabeled out-Laplacian for \(H\). There is a filtration
\[
 0\subseteq\langle[\mathbf1]\rangle\subseteq U/KU
     \subseteq\operatorname{Jac}_q(I(n,d))
 \quad\text{with successive quotients}\quad
 \mathbb Z/n,\ H,\ \mathbb Z/n .                                    \tag{6}
\]
Moreover \(\operatorname{Tor}\operatorname{coker}(M-J)\simeq H\), and
\[
        |\det M|=n^2\kappa(I(n,q-1)).
\]
The shifted group needs at most \(\min(d,q)\) generators.

**Proof.** The \(q\) translates of the step interval partition all nonzero residues. Hence
\[
                 N_q(Y)S=J-I,\qquad M=J+KS .                        \tag{7}
\]
Since \(\gcd(d,n)=1\), \(Y\) is a full shift. On \(U\) the determinant of \(S\) has absolute value one, by the product of \(\zeta(1-\zeta^d)/(1-\zeta)\) over the nontrivial \(n\)-th roots. Thus \(SU=U\) integrally. Degree modulo \(n\) gives the last quotient of (6) since \(\deg Mv=n\deg v\) and \(M\mathbb Z^n\cap U=MU=KU\). The kernel of \(U/KU\to U/K\mathbb Z^n\) is \(K\mathbb Z^n/KU\simeq\mathbb Z^n/(U+\mathbb Z\mathbf1)\simeq\mathbb Z/n\). The marked element is represented by \(\mathbf1-Me_0=-KSe_0\). It generates this kernel since \(\deg Se_0=d\). Also \(S\mathbb Z^n+\mathbb Z\mathbf1=\mathbb Z^n\) by the same coprimality, so \(KS\mathbb Z^n=K\mathbb Z^n\).

For the second small presentation put \(f(Z)=1+q\sum_{j=1}^d Z^{n-qj}\). We have \(P=Y^{-q}\), and modulo \(Z^n-1\)
\[
           (Z^q-1)f(Z)=(1-Z)(q-N_q(Z))=:p(Z).
\]
The right side is monic of degree \(q\) and belongs to \((f,Z^n-1)\). Adjoin it as a redundant relation and reduce by it first. The resulting presentation is
\[
              [\, C_p^n-I\ \mid\ f(C_p)\,] .                        \tag{8}
\]
This is \(q\) by \(2q\). Together with (5) it proves the generator bound. \(\square\)

**Corollary 3.3 (cyclicity).** Write \(\tau=|H|\) and \(\tau_{\rm odd}\) for its odd part. The sharp shifted group is cyclic exactly when
\[
 H\ \text{is cyclic},\qquad
 \gcd(n,\tau_{\rm odd})=1,\qquad
 \gcd\big(n,qd(d+1)/2\big)=1 .                                     \tag{9}
\]

**Proof.** A subquotient of a cyclic group is cyclic. Away from primes dividing \(n\), (6) identifies the primary group with that of \(H\). At \(p\mid n\) the dimension modulo \(p\) is the degree of \(\gcd(X^n-1,F_d)\) over \(\mathbb F_p\), by the polynomial presentation. The common root 1 must be simple in \(F_d\), since it is multiple in \(X^n-1\). This gives the last gcd. On other \(n\)-th roots \(S\) is nonzero and \(J\) vanishes, so (7) tests exactly the other roots of \(K\). At an odd \(p\mid n\) simplicity forces \(q\not\equiv1\bmod p\), since \(qd\equiv-1\). The derivative of \(q-N_q(X^d)\) at 1 is \(-dq(q-1)/2\), a unit. Thus an extra root is equivalent to \(p\mid\tau\), by the one free factor of the full Laplacian. At \(2\mid n\), \(q,d\) are odd and \(K\) reduces to \(-\sum_{j=1}^{q-1}X^{jd}\). An extra root requires an odd prime dividing both \(n\) and \(q-1\), already excluded by the derivative condition at that prime. This proves both directions. \(\square\)

For any slack length, (5) and the same polynomial gcd test at primes dividing the determinant decide cyclicity without a sharpness hypothesis. A few exact instances illustrate that neither cyclicity nor noncyclicity characterizes sharpness. Entries are nonunit factors in divisibility order.

| \(q,d\) | ordinary at \(qd+1\) | shifted at \(qd+1\) | shifted at \(qd+2\) |
|---|---|---|---|
| \(2,2\) | 11 | 25 | 65 |
| \(5,2\) | 683 | 50218751 | 16, 14944336 |
| \(5,3\) | 272, 26384 | 16, 112, 61359872 | 1018085359376 |

### 3.3. Exact outgoing gonality

**Theorem 3.4.** For \(2\le d<n\), with \(T_d=\binom{d+1}{2}\),
\[
 \boxed{\operatorname{gon}I(n,d)=\min\{T_d,n-\lfloor n/d\rfloor\}.}    \tag{10}
\]
For \(n=qd+1\) the second term is \(q(d-1)+1\). For \(d=1\) gonality is 1.

**Proof, upper bounds.** Put \(d,d-1,\ldots,1\) chips at the first \(d\) sites, then zeros. Firing in cyclic order is legal, because earlier sites supply all missing chips by the time each vertex is reached. One round restores the divisor. Alternatively put one chip everywhere except at \(\lfloor n/d\rfloor\) cyclically spaced holes with successive gaps at least \(d\). Add \(L^\top\mathbf1_{\rm holes}\). No site loses more than one, and each hole gains at least \(d-1\). The two supports cover the circle.

**Proof, stabilization.** In any vertex order at least \(T_d\) arcs point backwards. The first \(d\) vertices have at least \(d,d-1,\ldots,1\) later predecessors. The natural order attains this count. An infinite legal game on a strong digraph fires every vertex infinitely often, since an infinitely firing vertex forces all successors to do the same by bounded total chips. Stop when all have fired and order vertices by their last firing times. Each backwards arc accounts for a chip received after the head's last firing. Hence any effective divisor of degree \(<T_d\) stabilizes. Stabilize a putative rank-one divisor of that degree to \(E\), \(0\le E_j<d\).

**Proof, local witnesses.** For each zero \(i\) of \(E\), take \(E+L^\top u\ge0\) positive at \(i\), shifting \(u\) by a constant to have minimum zero. Then \(u_i>0\). The proper set \(U_i=\{u>0\}\) satisfies
\[
    E_j\ge |U_i\cap\{j-d,\ldots,j-1\}|\qquad(j\notin U_i).
\]
No \(U_i\) contains \(d\) consecutive sites, since stability would propagate membership all around the circle.

**Proof, periodic burning.** Repeat \(E\) periodically along the line. Beginning with \(d\) unmarked positions, mark site \(j\) if \(E_j=0\) or the number of marks in the previous \(d\) positions exceeds \(E_j\). A wave starts at a zero with no mark in its preceding window. Until the next such restart every marked site, reduced modulo \(n\), belongs to that seed's \(U_i\). Indeed a new mark with a nonempty preceding window is forced by the displayed inequality, and the \(d\) predecessors are distinct. Thus there are never \(d\) consecutive marks. The phase modulo \(n\) and the last \(d\) bits give a finite deterministic state, so a periodic tail has period \(P_0\) divisible by \(n\).

With no marks the required bound is immediate. Otherwise write the cyclic tail as alternating runs of \(a_i\) marks and \(b_i\) unmarked positions. Each unmarked site costs at least one chip, and the first after run \(i\) costs at least \(a_i\). It costs at least \(a_i+1\) if \(b_{i-1}+a_i<d\), since it also sees the preceding run's last mark. Consequently
\[
 \frac{P_0}{n}\deg E
 \ge P_0-\#\{i:b_{i-1}+a_i\ge d\}\ge P_0-P_0/d .
\]
Integrality gives (10). For the single-step cycle any one chip can travel everywhere. \(\square\)

### 3.4. The Riemann–Roch interval

For comparison with [Baker–Norine](https://arxiv.org/abs/math/0608360), the Eulerian directed theorem of [Hujter and Tóthmérész, Theorem 4.1](https://arxiv.org/pdf/1511.03568) gives, for \(\tau_f\) the minimum feedback arc set size and \(K_D(v)=d_v-2\),
\[
 \deg F-g_{\max}+1\le r_D(F)-r_D(K_D-F)\le\deg F-g_{\min}+1,
 \quad
 \begin{cases}
 g_{\max}=e-\tau_f-n+1,\\
 g_{\min}=\tau_f-n+1 .
 \end{cases}                                                        \tag{11}
\]
This is an invoked theorem. The order argument above computes \(\tau_f=T_d\) for the interval, since deleting all backwards arcs suffices and every acyclic remainder has a topological ordering. Thus the width at sharpness is \(nd-2T_d=(q-1)d^2\). In general the scalar \(g_{\rm dir}=e-n+1\) counts the cycle-space dimension of the connected underlying multigraph. It exceeds \(g_{\max}\) by \(\tau_f\). Already on an oriented cycle every nonnegative degree \(k\) has rank \(k\), and the proposed equality \(r(0)-r(K_D)=1-g_{\rm dir}\) reads \(1=0\). The all-ones mark below is distinct from \(K_D\).

## 4. Substitution over the integers

Let \(G\) also denote the adjacency matrix of a loopless base with \(m\) vertices. Replace \(i\) by a nonempty \(H_i\) of size \(n_i\). Use all arcs from fiber \(i\) to fiber \(j\) when \(G_{ij}=1\). Write \(U\) for the matrix of fiber indicators, \(N=U^\top U=\operatorname{diag}(n_i)\), \(c=G(n_i)_i\), and
\[
 C=\operatorname{diag}(c)-GN,\quad B_i=L(H_i)+c_i I,\quad
 R_i(z)=\det(L(H_i)+zI)/z,\qquad R_i=R_i(c_i).
\]
The polynomial quotient is evaluated **after** division. In particular \(R_i(0)\) is the sum of the internal root cofactors. The substituted graph is \(q\)-free if and only if the base and all fibers are, by projection and by choosing representatives.

### 4.1. All roots, including singular cases

**Theorem 4.1.** For \(r\) in fiber \(k\), let \(\kappa_k(C)=\det C_k\), where here \(C_k\) denotes a principal deletion. Then
\[
 \boxed{\displaystyle
 \kappa_r=\kappa_k(C)\prod_{i\ne k}R_i\,
       \frac{(\mathbf1^\top\operatorname{adj} B_k)_r}{n_k}.}          \tag{12}
\]
The total over the root fiber is \(\kappa_k(C)\prod_i R_i\). When \(H_k\) is Eulerian the single-root answer is this total divided by \(n_k\).

**Proof.** The full Laplacian is \(\bigoplus B_i-UGU^\top\). The subspace of fiber constants is invariant, with induced matrix \(C\). On the quotient the external term disappears. Adding separate indeterminates \(z_i I\) in the fibers gives
\[
 \det(L+\bigoplus_i z_iI)
 =\det(C+\operatorname{diag}z)\prod_i R_i(c_i+z_i).
\]
This follows by taking the determinant first on the constants line in each internal block and then on its quotient. Compare the linear coefficient of \(z_k\), using \(\det C=0\), to obtain the root total \(a_k\). From (2), the row of root counts on fiber \(k\) satisfies
\[
 \kappa_{[k]}^\top B_k=\left(\sum_i G_{ik}a_i\right)\mathbf1^\top
                       =\frac{c_k a_k}{n_k}\mathbf1^\top .
\]
The second equality follows on multiplying by \(\mathbf1\). For \(c_k>0\) invert \(B_k\), which is strictly diagonally dominant. Since \(\det B_k=c_k R_k\), (12) follows. If \(c_k=0\), the fiber has no outgoing cross arcs. The deleted matrix is block triangular, with the internal root minor and the determinant on the other fibers. The latter is \(\det C_k\prod_{i\ne k}R_i\) by the same constants argument with the original \(c_i\) retained. Now use (2) inside \(H_k\). Balance makes the root counts within \(k\) equal by the formula in either case. \(\square\)

### 4.2. The shifted determinant and mark

For every integral adjacency matrix \(A\) we have \(M\equiv I\bmod q\), so \(M\) is nonsingular and its cokernel has order prime to \(q\). Put
\[
 M_i=I+qA(H_i),\quad x_i=M_i^{-1}\mathbf1,\quad
 \sigma_i=\deg x_i,\quad h_i=\operatorname{lcd}(x_i),\quad
 P=I+qG\operatorname{diag}(\sigma_i),\quad W=P\operatorname{diag}(h_i).
\]
Here \(\operatorname{lcd}\) means least common denominator, also the order of the mark. \(W\) is integral, even for signed equalizers.

**Theorem 4.2.** For the substitution \(D\),
\[
\begin{aligned}
 \det M(D)&=\det P\prod_i\det M_i,\\
 0\longrightarrow\operatorname{coker} W
 &\xrightarrow{\,U\,}\operatorname{Jac}_q(D)
 \longrightarrow\bigoplus_i\operatorname{Jac}_q(H_i)/\langle[\mathbf1_i]\rangle
 \longrightarrow0,\\
 h_R(D)&=\operatorname{lcd}(W^{-1}\mathbf1_m).                       \tag{13}
\end{aligned}
\]
Transposition gives the left mark by reversing base and fibers.

**Proof.** Apply the determinant lemma to \(\bigoplus M_i+qUGU^\top\), using \(U^\top(\bigoplus M_i)^{-1}U=\operatorname{diag}(\sigma_i)\). If \(M(D)z\) is fiber-constant, then \(M_i z_i=\ell_i\mathbf1_i\) for integers \(\ell_i\), so \(\ell_i=h_i a_i\) and \(z_i=h_i a_i x_i\). The resulting vector is \(UW a\), and all such vectors occur. Modding out by fiber constants kills exactly the external terms and the individual marks. The global mark comes from \(\mathbf1_m\). \(\square\)

### 4.3. A Smith formula retaining the extension

The following calculation uses only local Smith transformations and a border on the base. It works over \(\mathbb Z\), including zero factors. For the shifted matrix take \(D_i=M_i,\ R=qG\). For the rooted Laplacian take \(D_i=B_i,\ R=-G\), deleting the root coordinate in \(D_k\) and in \(U\). Denote the resulting indicator matrix by \(V\). Compute \(P_iD_iQ_i=\operatorname{diag}(s_{i\ell})\) with unimodular transformations. For \(\alpha=(i,\ell)\) set
\[
 b_\alpha=(P_i\mathbf1)_\ell e_i^\top,\qquad
 c_\alpha=-Re_i(\mathbf1^\top Q_i)_\ell,\qquad
 E=I_m-\sum_{s_\alpha=1}c_\alpha b_\alpha .
\]
With \(T=\{\alpha:s_\alpha\ne1\}\), the full nonunit Smith factors including zeros are those of
\[
 \begin{pmatrix}
   \operatorname{diag}(s_\alpha)_{\alpha\in T} &(b_\alpha)_{\alpha\in T}\\
   (c_\alpha)_{\alpha\in T} &E
 \end{pmatrix}.                                                       \tag{14}
\]
Stack \(b_\alpha\) as rows and \(c_\alpha\) as columns. A deleted singleton gives an empty local block. Indeed the border
\(\left(\begin{smallmatrix}\bigoplus D_i&V\\-RV^\top&I_m\end{smallmatrix}\right)\)
is equivalent to the desired matrix plus \(I_m\) by integral elimination. Apply the local transformations instead and eliminate their unit pivots to obtain (14). Thus the formula specifies all determinantal divisors even when no rational inverse of a local block exists. The two transformed constant vectors carry essential information.

### 4.4. Cycle modules at sharpness

Let \(h=q+1,\ m=qt+1,\ t\ge1,\ G=I(m,t)\) in adjacency notation. Write \(D=G[C_h]\) with consistently oriented cycles. It is Eulerian of degree \(1+th\), order \(mh=1+q(1+th)\) and girth \(h\). The right and left shifted marks have order \(mh\). Use the following parameters separately.

| operator | \(a\) | \(R\) | \(D_0=aI+R\) |
|---|---:|---|---|
| full Laplacian | \(t\) | \(-G\) | \(L(G)\) |
| shifted | \(-1\) | \(-qG\) | \(-M(G)\) |

Set \(\alpha=1+ha\), \(F_j=\sum_{i=0}^{j-1}\alpha^i\), \(T=\sum_{j=0}^{h-1} F_j\), \(w=1+aT\), \(K=TD_0-wI\). Thus \(F_h=hw\), by summing \(\alpha^j=1+(\alpha-1)F_j\). The symbols \(w,T,K\) are local to this calculation.

**Theorem 4.3 (cycle compression).** Up to unit factors each full presentation is equivalent to
\[
                 E=\begin{pmatrix}hD_0&K\\0&hwI_m\end{pmatrix}.       \tag{15}
\]
Drop the single free factor in the Laplacian case. With the respective choices of \(w\),
\[
 \boxed{\kappa(D)=h^{2m-2}|w|^m\kappa(G),\qquad
      |\operatorname{Jac}_q(D)|=h^{2m}|w|^m|\det M(G)|.}              \tag{16}
\]

**Proof.** The block form is \(\alpha I-P_h\) within each fiber plus the constant interaction \(R\), where \(P_h\) is a cyclic shift. For the score multiply block rows by \(-P_h^{-1}\) and reverse each cycle's indexing. Write \(p_i=x_{i0}\), \(u_i=x_{i1}-x_{i0}\). Subtract successive equations within each fiber to eliminate the constant interaction. The differences obey \(x_{i,j+1}-x_{ij}=\alpha^j u_i\), with wraparound \(F_h u_i=0\). These are integral unit eliminations, leaving \(x_{ij}=p_i+F_j u_i\). The first equations become \(hD_0p+(RT-I)u=0\), and \(RT-I=K\). This proves (15). For trees use (12) with \(C=hL(G)\) and \(R_i=((1+ht)^h-1)/(ht)=hw\). The other order is the determinant of (15). \(\square\)

**Prime-by-prime evaluation.** At every odd prime, and also at 2 if \(h\not\equiv2\bmod4\), the group presented by (15) has the same primary part as
\[
         \operatorname{coker}(h^2 D_0)\ \oplus\ (\mathbb Z/|w|)^m.    \tag{17}
\]
For \(p\nmid h\) clear \(K=(T/h)hD_0-wI\) using the two diagonal blocks. For \(p\mid h\), \(T\equiv\binom h2\bmod p\). Under the stated conditions this is zero, \(w\) is a unit and \(K\) is invertible locally. Pivot on \(K\). The remaining matrix is \(-h^2wK^{-1}D_0\), giving (17). In particular a naive splitting into the two diagonal blocks of (15) fails for every \(h\ge3\). Some odd prime divides \(h\) or \(4\mid h\). At such a prime the full dimension modulo \(p\) is \(m\), whereas the two diagonal blocks together would give \(2m\).

For completeness let \(h\equiv2\bmod4\), \(b=v_2(w)\), and let \(d_j,k_j\) be the Smith entries of \(D_0,K\) including zeros. Use \(v_2(0)=\infty\). Put \(s_0=0\) and \(s_\ell=\log_2|\ker(E\bmod 2^\ell)|\). These are integer counts given by
\[
 s_\ell=
 \begin{cases}
 \ell m+\sum_j\min(\ell,v_2(k_j)),&1\le\ell\le b+1,\\
 (b+1)m+\sum_j\min(\ell-1,1+v_2(d_j)),&\ell\ge b+2 .
 \end{cases}                                                         \tag{18}
\]
Differences \(s_\ell-s_{\ell-1}\) count factors with valuation at least \(\ell\), including free factors. Together with the other primes this specifies the Smith list by aligning valuations in nondecreasing order, padding with zeros on the left for units.

Indeed \(T\) is odd. In the first range the bottom row vanishes and the image of \([hD_0,K]\) equals that of \(K\) by \(T(hD_0)-hK=hwI\). In the second range the lower equation forces \(u=2^{\ell-1-b}z\), with \(z\) taken modulo \(2^{b+1}\). For each chosen lift translate \(p'=p+Tu/h\) over the integers localized at 2. The upper equation is \(hD_0p'=wu\). It requires \(hD_0p'=0\bmod 2^{\ell-1}\), then fixes \(z\bmod2\), leaving \(2^{bm}\) lifts. Counting \(p'\) modulo \(2^\ell\) gives the second line. For example the shifted factors for \(t=1,q=5\) are \(868,7812,15624,15624,15624,15624,562464\).

## 5. The integer score game and its normal forms

There is no positive conserved degree for the moves \(M e_i\), since \(M\) is nonsingular. Subtracting a column when affordable terminates by total degree, but the terminal configurations need not be unique modulo the lattice. On a directed cycle arbitrary piles at one site are terminal for this rule, an infinite set for a finite quotient. Also every class has an effective representative by adding a large multiple of \(M\mathbf1\). Directly importing the sink-free rank definition would make every debt winnable.

We therefore specify the invariant meant by **integer \(q\)-gonality at level \(N\)** in this chapter. For positive integers \(N\) put
\[
 \gamma_D(N)=\min\{\deg w:w\in\mathbb Z_{\ge0}^V,\ Mw\ge N\mathbf1\},
 \qquad
 \rho_D=\min\{\deg w:w\ge0\text{ real},\ Mw\ge\mathbf1\}.
\]
Put \(\gamma_D(N)=0\) for \(N\le0\). This is a definition for the scoring game. The level-one value is the minimum size of a set meeting every closed out-neighborhood. Together the levels characterize weighted CH in (1) by the equivalences
\[
 \rho_D=\lim_{N\to\infty}\gamma_D(N)/N,\qquad
 (1)_{\rm weighted}\ \Longleftrightarrow\ \rho_D\ge1
 \ \Longleftrightarrow\ (\forall N)\ \gamma_D(N)\ge N
 \ \Longleftrightarrow\ (\exists p\ge0)\ \deg p=1,\ M^\top p\le\mathbf1.    \tag{19}
\]
Rounding up a scaled optimum costs less than \(n\) extra chips. The last assertion is covering LP duality, with a dual of mass at least one scaled down to one. Thus a winning cheap cover **excludes** a winning dual. A strict failure can be converted to an integral cover of mass \(<N\) by rational approximation and clearing denominators.

### 5.1. A finite staircase and the exact period

Write \(x=M^{-1}\mathbf1,\ y=M^{-\top}\mathbf1,\ \sigma=\deg x=\deg y\), \(h_R=\operatorname{lcd}(x)\), \(h_L=\operatorname{lcd}(y)\). Put \(G_q=\operatorname{Jac}_q(D)\), \(a=[\mathbf1]\). For this subsection assume \(x,y>0\). Then \(\rho_D=\sigma\) by pairing. The minimum-cost slack of a class \(c\in G_q\) is
\[
 \tau(c)=\min\{y^\top s:s\ge0\text{ integral},\ [s]=c\}.
\]
Take the lexicographically first minimizer. These representatives give a bijection between \(G_q\) and a finite downward-closed set of nonnegative configurations. Indeed addition of standard basis classes generates the finite group as a monoid, and replacing a subconfiguration by a cheaper or lexicographically earlier one improves its containing configuration. Equivalently use shortest paths from zero with step \([e_i]\) costing \(y_i\), breaking ties on the exponent vector. A cheapest path never repeats a state. Thus \(\deg s\le |G_q|-1\). This is a replacement for the parking bijection in the score game, with its cost and tie rule specified. Any strictly positive costs give a staircase, but the following identity uses these specific costs.

**Theorem 5.1.** For every \(N\ge1\)
\[
 \gamma_D(N)\ge N\sigma+\tau(-Na),                                  \tag{20}
\]
with equality for all \(N\) at least
\[
 \left\lceil (|G_q|-1)\max_{ij}|(M^{-1})_{ij}|/\min_i x_i\right\rceil .
\]
The correction \(\gamma_D(N)-N\sigma\) is eventually periodic with **least period \(h_R\)**. At *all* levels it vanishes exactly on multiples of \(h_R\), and it is nonincreasing along each progression of step \(h_R\).

**Proof.** A cover has slack \(s=Mw-N\mathbf1\) of class \(-Na\), and \(w=Nx+M^{-1}s\) has degree \(N\sigma+y^\top s\). Conversely this lift of a least representative is integral and is nonnegative past the stated threshold. Zero correction forces zero slack, equivalent to integrality of \(Nx\). Adding \(h_R x\) gives the monotonicity. The staircase costs are periodic with period \(h_R\), and any eventual period must preserve the zero progression. \(\square\)

For an exact finite formula even below the threshold, minimize \(y^\top s\) over slacks of class \(-Na\) with \(M^{-1}s\ge-Nx\) and \(y^\top s\le nN-N\sigma\). The uniform cover proves the cutoff, and positivity makes this a finite set. Without positivity a general exact enumeration uses \(0\le\deg w\le nN\). Neither enumeration is needed for the following interval algorithm.

### 5.2. A terminating potential calculation at every interval threshold

Fix integral mass \(m\ge0\). Write \(w_j=S_j-S_{j-1}\), \(S_0=0,\ S_{j+n}=S_j+m\). Nonnegativity and covering are exactly
\[
 S_j\ \ge\ \max\left\{S_{j-1},
 \left\lceil\frac{N+(q-1)S_{j-d}+S_{j-d-1}}{q}\right\rceil\right\}
 \quad(0\le j<n).                                                    \tag{21}
\]
This follows by telescoping the \(d\) outgoing weights starting after \(j-d\). Initialize all \(n\) entries at zero, imposing the drift outside the fundamental range. Repeatedly raise a deficient entry to the right side. Reject if \(S_0\) must rise or some entry must exceed \(m\). Otherwise stop at a fixed point. Monotonicity keeps every entry below any feasible normalized prefix vector, so rejection certifies impossibility. There are at most \((n-1)m\) successful unit increases. A fixed point gives the chips by differences. Feasibility is monotone in mass by adding chips. Binary search up to \(nN\) gives an exact algorithm for every \(q,n,d,N\), including slack lengths.

Two closed evaluations are useful.

* For \(h=q+1,\ N=kh+r,\ 0\le r<h\),
\[
 \gamma_{C_h}(N)=kh+
 \begin{cases}
 0&r=0,\\
 \lceil h/2\rceil&r=1,\\
 h&2\le r\le q .
 \end{cases}                                                         \tag{22}
\]
Subtract \(k\mathbf1\) from any cover. For \(r>0\) each nonpositive entry \(-s\) forces its predecessor to be at least \(r+qs\). These disjoint pairs cost at least \(r+(q-1)s\) each, and unpaired entries cost at least one. For \(r=1\) take a circular zero-one word with no adjacent zeros and \(\lceil h/2\rceil\) ones. Otherwise use all ones. The case \(r=0\) follows by summation.
* For \(n=qd+1\), \(\gamma_{I(n,d)}(1)=\lceil n/(d+1)\rceil\), and \(\gamma_{I(n,d)}(N)=q+1\) for \(2\le N\le q\). The cyclic gaps between positive sites have length at most \(d+1\), with a gap of \(d+1\) requiring weight at least \(N\) at its start. For \(k\) positive sites the cost is at least \(k+(N-1)\max(0,n-kd)\), at least \(q+1\) in the second range. Equally spaced gaps up to rounding with maximum \(d+1\) in the first case and \(d\) in the second attain the claims.

### 5.3. Integer substitution

For the arbitrary substitution of §4,
\[
 \gamma_D(N)=\min_{z\in\mathbb Z_{\ge0}^m}
 \left\{\sum_i z_i:\ z_i\ge\gamma_{H_i}\big(N-q(Gz)_i\big)
                           \ \text{for every }i\right\}.              \tag{23}
\]
Indeed \(z_i\) is the mass in fiber \(i\). External scores are constant there, and one may pad each internal optimum to mass \(z_i\). The search can be restricted to \(\sum z_i\le nN\) for positive \(N\). In particular (22) and (23) evaluate every level of the cycle modules with only \(m\) mass variables. Fractionally, writing \(\lambda_i=1/\rho_{H_i}\), the best minimum score at unit mass is
\[
          1/\rho_D=\max_{z\ge0,\ \deg z=1}\min_i
                          \{\lambda_i z_i+q(Gz)_i\}.
\]
Optimizing each internal distribution proves both directions. This proves closure of weighted CH under substitution whenever the base and all fibers satisfy it.

## 6. Firing certificates for weighted CH

### 6.1. Root potentials, arborescence weights and repairs

**Theorem 6.1.** On a strong digraph write \(\pi\) for its primitive period, \(P=\deg\pi\), and \(a_v=1+qd_v\). For each \(v\), extend \(u^{(v)}=L_v^{-1}\mathbf1\) by zero at \(v\). Then
\[
      1+\sum_{j\in O_v}u_j^{(v)}=P/\pi_v,\qquad
      M^\top\pi=(a_v\pi_v)_v .                                      \tag{24}
\]
In particular any one of the following conditions suffices for weighted CH.

1. For every root \(v\) there is a potential \(f^{(v)}\) vanishing there, with \((Lf^{(v)})_i\le1\) off the root and \(\sum_{j\in O_v}f^{(v)}_j\ge qd_v\).
2. Give a traversal leaving \(i\) cost \(1/d_i\). For every \(v\), the sum over \(j\in O_v\) of the least costs of paths \(j\leadsto v\) is at least \(qd_v\).
3. For some \(0<C\le P\) there are removals \(0\le r\le\pi\) of mass at most \(P-C\) with
\[
                 q\sum_{i\in I_v} r_i\ge(a_v\pi_v-C)_+
                 \qquad\text{for every }v.                          \tag{25}
\]

**Proof.** Pair \(Lu^{(v)}\) with \(\pi\) to obtain the first identity, and use \(A^\top\pi=\operatorname{diag}(d)\pi\) for the second. Condition 1 gives \(f^{(v)}\le u^{(v)}\) by entrywise nonnegativity of the killed inverse, hence \(a_v\pi_v\le P\). This supplies the dual \(\pi/P\). The converse for this particular dual follows by taking \(f=u\). After clearing denominators the extremal potential is a script for the matrix \(L_v\), transposed relative to outgoing firing, with the same net loss at each nonsink. For condition 2 use shortest costs as potentials. Their inequalities along the \(d_i\) exits sum to \((Lf)_i\le1\). For condition 3 use \((\pi-r)/\deg(\pi-r)\), since every unnormalized load is at most \(C\). All strict load bounds imply strict slack for every positive weight. \(\square\)

A direct girth corollary of condition 2 holds if every simple directed cycle \(Z\) satisfies
\[
       \sum_{i\in Z}1/d_i\ \ge\ q+\max_{i\in Z}1/d_i .
\]
Close each minimum-cost return by its starting arc. For instance this applies whenever each cycle contains at least \(q\) vertices of degree one **other than any prescribed vertex on it**. It also suffices that \(g\ge1+q\max_i d_i\), by counting the return steps. The basic hypothesis \(g>q\) alone supplies only \(q\) steps, each potentially cheaper than one.

Condition 3 has a useful entirely numerical sufficient test. Write \(b_v=(a_v\pi_v-C)_+/q\). If \(\sum b_v\le P-C\) and \(b_v\le\sum_{i\in I_v}\pi_i\) for each \(v\), distribute \(b_v\) within the indicated predecessor capacities independently for each \(v\). Take the coordinatewise maximum of the resulting vectors. The sum bound follows by comparison with their sum, and (25) holds. Shared predecessors can give much greater savings than this bound anticipates.

**Two all-cutoff examples.** Two internally disjoint directed cycles of length \(q+1\) sharing just one root have \(\pi=\mathbf1\) and \(P=2q+1\). The root has load \(P\), all other loads \(q+1\). This proves (1) even though the shortest-cost test can lose at a degree-one vertex. The mark can be exponentially large in the same example, as seen below.

For an example of (25), take a directed \(h=q+1\) cycle of independent layers with complete joins to the next layer. Use singletons at a nonempty set of \(l\) mutually nonconsecutive indices and doubletons elsewhere. Let \(s_i\) be the layer sizes. In arbitrary common units the period has weight \(1/(s_i s_{i+1})\) per site in layer \(i\), with total \(P=(h+l)/2\). Loads on singleton layers are \(q+1/2>P\), and every other load is at most \(C=h/2\). Remove mass \(1/2\) uniformly from the layer preceding each singleton. The resulting weights are \(1/(2s_i)\) per site and (25) holds with total removal \(l/2\). For \(l\ge2\) the uniform strategy also fails since \(2h-l<1+2q\). Thus a single round of deletions repairs a failing period. This class also follows from substitution, giving an independent check. Neither regularity nor equal indegrees is required by the criterion.

Weighted CH on a terminal strong component suffices for the graph by extending a dual by zeros. A singleton sink supplies its own dual. No global strong connectivity is needed for this application.

### 6.2. The common quotient of the score and the surplus

Put \(B=M-J\), so \(Bw\) records the surplus over the budget at each vertex. Let \(h_0=\operatorname{den}(\sigma)\) in lowest terms, \(D_M=|\det M|\) and \(D_B=|\det B|\). The permutation expansion of \(\det M\) has only disjoint directed cycles off the diagonal. Thus on a graph of finite girth \(g>q\)
\[
          \det M\equiv1\bmod q^g,\qquad D_M\equiv\pm1\bmod q^g .
\]
For a DAG the determinant is 1. Every Smith factor is a unit modulo \(q\). Neither the sign nor the mark is specified by these congruences.

**Theorem 6.2 (removing both marks).** Without positivity hypotheses define
\[
 \Phi=\mathbb Z^n/(M\mathbb Z^n+\mathbb Z\mathbf1)
      =\mathbb Z^n/(B\mathbb Z^n+\mathbb Z\mathbf1),\qquad
 \mathcal R=\ker\big(\Phi\xrightarrow{\,h_0y^\top\bmod\mathbb Z\,}
                                      \mathbb Q/\mathbb Z\big).
\]
Then
\[
 |\mathcal R|=\frac{D_M h_0}{h_R h_L}.
\]
If \(\sigma\ne1\), the same construction for \(B\) gives the identical kernel and
\[
 D_B=D_M|1-\sigma|,\quad
 h_R(B)=h_R|1-\sigma|,\quad h_L(B)=h_L|1-\sigma| .
\]
Here \(h_R(B),h_L(B)\) refer to the orders of the two all-ones marks for \(B\). If \(\sigma=1\), instead
\[
                   \mathcal R\simeq\operatorname{Tor}\operatorname{coker}B.       \tag{26}
\]

**Proof.** Adding \(\mathbb Z\mathbf1\) absorbs the difference of the two matrices. The character is well-defined since \(y^\top M=\mathbf1^\top\) and \(h_0\sigma\) is integral. Its image has order \(h_L/h_0\), while \(|\Phi|=D_M/h_R\). The determinant lemma gives the formula for \(D_B\). Comparing the two ways to quotient by the mark gives its order, also after transposition. For \(B\) the equalizers are \(x/(1-\sigma),y/(1-\sigma)\) and their mass has denominator \(h_0|1-\sigma|\) by coprimality. Hence the character changes by at most a sign. At \(\sigma=1\), \(B\) has rank \(n-1\) with left null vector \(y\). Its cokernel torsion is represented precisely by integral vectors \(v\) with \(y^\top v=0\). Every class in the kernel on \(\Phi\) has \(y^\top v\) integral. Subtracting that many ones gives the unique such lift modulo \(B\mathbb Z^n\), since \(y^\top\mathbf1=1\). \(\square\)

The order identity refines the divisibility in [DATG 3, (8)](../astra_datg3_quiver_path_algebra_nullstellensatz_modq_allq/report.md#3-the-marked-cokernel-and-a-denominator-obstruction) by specifying a group. At sharp intervals the group in (26) is exactly \(H\) from (6).

### 6.3. A finite obstruction for a minimal failure

We record the hypotheses of minimality precisely. If (1) fails, restrict to a smallest failing vertex set and delete arcs until every remaining arc is essential. Call the result \(D\) again. It is strong, by the terminal-component argument. On this graph
\[
 T=B^{-1}\ge0,\qquad qT_{ji}\ge1\ (i\to j),\qquad
 x,y>0,\quad 0<\sigma<1 .                                           \tag{27}
\]
Indeed a witness \(v\ge0,\ Bv>0\) has full support. If \(Bz\ge0\) with a negative coordinate of \(z\), follow \(v+tz\) to its first boundary point. Restricting to its support gives a smaller failure. Taking both signs of a kernel vector proves invertibility and testing the columns of the inverse proves nonnegativity. If \(qT_{ji}<1\), the inverse after deleting \(i\to j\) is \(T+qTe_i e_j^\top T/(1-qT_{ji})\ge0\), a contradiction. Write \(\lambda=\mathbf1^\top T\mathbf1\). Then
\[
     x=T\mathbf1/(1+\lambda),\quad y=T^\top\mathbf1/(1+\lambda),
     \quad (1-\sigma)^{-1}=1+\lambda .
\]
These reductions and the next two inputs are from [DATG 3, Theorems 4–5](../astra_datg3_quiver_path_algebra_nullstellensatz_modq_allq/report.md#32-what-a-strict-failure-would-require). We recall the arguments to expose the additional integral tests.

* Taking the trace of \(BT=I\) gives
\(\lambda=e-n+\operatorname{tr}T+\sum_{i\to j}(qT_{ji}-1)>e-n\).
For strictness, \(\operatorname{adj}B\equiv(1-n)I+J\bmod q\). A vanishing diagonal of \(T\) requires \(n\equiv2\bmod q\), while equality on an arc forces \(\det B\equiv1-n\equiv0\bmod q\). There is at least one arc. Thus \(1/(1-\sigma)>g_{\rm dir}\). Regular outdegree \(d\) would give \(\lambda=n/(1+qd-n)\le n\), incompatible with the trace if \(d\ge2\). Degree one contradicts girth. Apply the same argument on the left.
* Put \(a_0=1+q\delta,\ S=\{i:d_i>\delta\}\), \(s=|S|>0\). Then \(h_R\ge a_0+q^{\lceil g/s\rceil}\). Indeed \(z=\mathbf1-a_0 x=qM^{-1}(d-\delta\mathbf1)\). At distance \(r\) to \(S\), \(h_R z_i\) is divisible by \(q^{r+1}\) by the geometric series modulo powers of \(q\). For \(u\in S\), \(\sum_{i\in O_u}z_i=d_u-\delta-1/q+a_0 x_u/q\), so some successor has positive \(z_i\). Choose such a successor and a shortest path from it to \(S\). Cycling on \(S\) gives a closed walk, so one of these segments including its first arc has length at least \(\lceil g/s\rceil\). At that successor \(h_R z_i=h_R-a_0(h_R x_i)\) is positive with the stated divisibility. The transpose statement uses the excess indegrees.

The second restriction can be large even on a slack graph. On the two cycles sharing a root in §6.1 let \(h=q+1\) and \(D_*=1-2(-q)^h\). The common root has equalizer coordinate \(X=(1-q/D_*)/h\), obtained by iterating \(u\mapsto1-qu\) along the branches. At distance \(j\) to the root the value is \(1/h+(-q)^j(X-1/h)\). All are positive since \(q^h<|D_*|\). Moreover \(D_*X=(D_*-q)/h\) is integral and coprime to \(D_*\), as any common divisor divides \(q\). Thus \(h_R=h_L=|D_*|\). The uniform dual is strict on every nonroot column, and a probability supported only at the root fails to attain equality on the interior of a branch. Exponential mark size by itself is compatible with strict slack.

**Theorem 6.3 (two integral tests).** On the minimal failure above set \(k_R=h_R(B)=h_R(1-\sigma)\), \(k_L=h_L(B)\), and \(b=h_R x\). For any \(\ell\ge1\), use \(Q=q^\ell\) and
\[
       V_\ell=\sum_{j=0}^{\ell-1}(-q)^j A^j .
\]
All fractions with denominator prime to \(q\) below are interpreted modulo \(Q\).

1. Let \(m_i\) be the least positive integer in the residue class \(h_R(V_\ell\mathbf1)_i\bmod Q\) with \(q m_i\ge k_R d_i^-\). Then
\[
  \sum_i m_i\le h_R-k_R,\qquad
  m_i+q\sum_{j\in O_i}m_j\le h_R\quad(\text{each }i).                \tag{28}
\]
There is a simultaneous transpose test with \(k_L,h_L\).
2. For each ordered pair take the least nonnegative integer \(c_{ij}\) with
\[
 \begin{aligned}
 c_{ij}&\equiv D_B(V_\ell)_{ij}+D_M x_i y_j\bmod Q,\\
 c_{ij}&\ge1\quad(i\ne j),\qquad
 q c_{ij}\ge D_B\quad(j\to i).
 \end{aligned}
\]
Then
\[
            \sum_j c_{ij}\le D_M x_i,\qquad
            \sum_i c_{ij}\le D_M y_j.                               \tag{29}
\]
Each difference is a nonnegative multiple of \(Q\). In particular on every reversed arc \(j\to i\) the first term of the residue vanishes through precision \(\ell=g-1\).

**Proof.** The integral vector \(b=k_R T\mathbf1\) obeys \(q b_i\ge k_R d_i^-\) by (27). Also \(M^{-1}\equiv V_\ell\bmod Q\). Hence \(m\le b\), and (28) follows from \(Mb=h_R\mathbf1\) and \(\deg b=h_R-k_R\). For part 2 the nonnegative integral matrix
\[
                    D_B T=D_B M^{-1}+D_M x y^\top
\]
has row and column sums \(D_M x,D_M y\). Off the diagonal it is strictly positive, since it equals \(\pm\operatorname{adj}B\) and off-diagonal entries are \(\pm1\bmod q\). Apply the arc inequalities, then round down within the required residue classes. A walk from \(i\) to \(j\) on \(j\to i\) has length at least \(g-1\). \(\square\)

The degree floors in (28) couple the surplus mark to the score mark. The entry tests in (29) constrain each row and column budget separately. They are hereditary sufficient exclusions if **every** possible minimal subgraph is ruled out. Obtaining the equalizers and determinants can itself be expensive, and the tests do not furnish a graph-independent contradiction.

**First bad budget.** Let \(N_*\) be the least \(N\) with \(\gamma_D(N)<N\) on this same minimal graph. Then
\[
 g_{\rm dir}<\frac{1}{1-\sigma}\le N_*\le h_R,\qquad
 N_*(1-\sigma)\ge 1+\tau(-N_*a).                                    \tag{30}
\]
Here \(a=[\mathbf1]\) in \(G_q\). The upper bound uses \(b\), of cost \(h_R-k_R\), and the other bounds use (20). There is an exact finite alternative over the **surplus** group. With \(t=T^\top\mathbf1>0\),
\[
 N_*=1+\lambda+
 \min\{t^\top z:z\ge0\text{ integral},\ [z]=-[\mathbf1]
                              \text{ in }\operatorname{coker}B\}.    \tag{31}
\]
Indeed failure with an integral budget means \(Bw\ge\mathbf1\), with least admissible threshold \(\deg w+1\). Write \(Bw=\mathbf1+z\). The class condition makes \(w=T(\mathbf1+z)\) integral and (27) makes it positive. Taking degrees proves (31). A cheapest \(z\) has degree at most \(D_B-1\) by the same shortest-path proof. In particular \(k_R=1\) gives \(N_*=1+\lambda=h_R\). This is a conditional first-failure formula, with no claim of an actual failing \(q\)-free graph.

## 7. A strong obstruction to detecting equality

Call a graph **sharp** if some probability \(w\) has \(Mw\ge\mathbf1\) and weighted CH holds. Call it **strictly slack** if every probability has some score below one. Positivity of both equalizers would make this distinction a question about \(\sigma\). The next example shows how much information can be lost when that hypothesis is absent.

**Theorem 7.1.** For every \(q\ge2\) there are two strong \(q\)-free graphs with the same labeled in- and outdegrees, all rooted tree counts, sink-free Picard group, sandpile group at a designated root, and shifted cokernels with both marks and their perfect pairing. Even \(\sigma\) is identical. One graph is sharp and the other strictly slack.

**Construction.** Use a core \(0\to1\to\cdots\to q\to0\) of length \(h=q+1\). Core indices below are taken modulo \(h\). Add vertices \(u,a,b,t_1,t_2\) and common arcs
\[
 0\to u,\qquad u\to1,2,a,b,\qquad t_1,t_2\to1,2 .
\]
The last notation gives both exits to each \(t_i\). Specify the remaining exits by the table.

| graph | \(O_a\) | \(O_b\) |
|---|---|---|
| \(D\) | \(1,2,t_1\) | \(1,3,t_2\) |
| \(D'\) | \(1,t_1,t_2\) | \(1,2,3\) |

**Proof, geometry and game.** All vertices reach the core and are reached from it. An excursion leaving at 0 and returning at index \(j\in\{1,2,3\}\) takes at least \(j\) steps, including when \(3=h\). Thus no cycle shortens the core. The uniform core probability as a dual has load 1 on the core, \(q/h\) at \(u\), and zero elsewhere. A sharp primal probability must therefore be supported on the core. Summing the core scores there forces all of them to equal 1, and invertibility of the core score makes the law uniform. In \(D\) every exterior vertex sees at least two core vertices, so the law works. In \(D'\) vertex \(a\) sees only one.

**Proof, shifted data.** Order \(a,b\) last and write the score as
\(\left(\begin{smallmatrix}C&U\\ V&I_2\end{smallmatrix}\right)\).
The two columns of \(U\) are \(qe_u\). The sum of the rows of \(V\) agrees between the graphs. Unimodular block elimination gives \((C-UV)\oplus I_2\). The right mark on the surviving block becomes \(\mathbf1-U\mathbf1_2\), and the left becomes \(\mathbf1-V^\top\mathbf1_2\). All three data coincide. The row and column changes act contragrediently in the inverse pairing. The eliminated coordinates contribute 2 to the actual scalar \(\sigma\) in both cases, proving the stronger assertion before reduction modulo integers.

**Proof, classical data.** The table preserves incoming totals as well as row sizes. There are \(h+5\) vertices and \(h+15\) arcs, so \(g_{\rm dir}=11\) throughout. Delete \(u\) from \(L\) and order the remaining blocks as \((a,b),(t_1,t_2),\text{core}\). The diagonal blocks of this triangular matrix are \(3I_2,2I_2,L(C_h)+e_0e_0^\top\). The last has determinant 1 by the tree formula. The first two have relatively prime orders, so locally at each prime the other block can be eliminated. Thus the root group has factors \(6,6\) and \(\kappa_u=36\). The labeled tree vector obtained from (2) is
\[
 \kappa_a=\kappa_b=12,\quad \kappa_{t_1}=\kappa_{t_2}=6,\quad
 \kappa_0=144,\quad\kappa_1=216,\quad\kappa_2=276,\quad
 \kappa_j=288\ (3\le j\le q).
\]
Indeed the incoming equation at \(u\) gives \(\kappa_0=4\kappa_u\). The equations at \(a,b,t_1,t_2\) give the displayed exterior values and then the core equations propagate in order. The extra inflow to index 3 goes to 0 when \(h=3\). The gcd is 6, so both degree-zero groups are cyclic of order 6. \(\square\)

This separates sharpness within strong graphs even after retaining arithmetic and tree data. Both graphs satisfy CH. The example does not show that such invariants cannot contribute to a proof of the weak inequality. It rules out using those data alone to recognize its equality face.

## 8. Verification and remaining questions

Run from the repository root with the requested interpreter.

```bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg12_tropical_geometry_chip_firing_and_directed_sandpiles_allq/verify_astra_datg12.py
```

The [standalone verifier](verify_astra_datg12.py) uses integer Euclidean Smith reduction, fraction-free Bareiss determinants, rational elimination with `fractions.Fraction`, and explicit combinatorial enumeration. Its mathematical checks use no floating point. The Linux peak-RSS assertion uses the stricter decimal limit of 600,000,000 bytes. The tests are deterministic, require assertions enabled, and write no files.

| Finite check | Scope and independent comparison |
|---|---|
| Interval groups | 104 parameter triples, including 35 sharp cases. Compare reduced minors and full scores to the companions, the augmented presentation (8), the kernel and quotient in (6), the surplus torsion, and the cyclicity test. |
| Substitution | Six mixed bases including singular fibers and zero external degree, every root. Compare direct Smith reduction to the transformed border. Ten cycle products check both operators and the prime formulas. |
| Divisors | 36 interval cases enumerate chip multisets by degree and group them in the full firing lattice, testing support unions. Ten added-chord graphs check gonality one. |
| Burning and firing | 24 roots compare parent maps to enumerated trees, residue classes and determinants. Opposite legal scheduling orders give the same odometer. The root-emission orders and travel bounds are checked. Six roots also use bounded enumeration of all feasible nonnegative scripts. |
| Riemann–Roch | 23,214 class and degree pairs on \(I(n,2)\) for \(n=5,7,9,11\) and \(I(7,3)\). Compute ranks from effective predecessor classes, recover both endpoints in (11), and include negative complementary degrees. |
| Shifted thresholds | Compare (21) to direct cover enumeration on six small intervals. Check (22) through four periods and the short-threshold formulas for \(2\le q\le11\). Five full staircases contain 194 representatives in total. Direct enumeration checks (23) at ten thresholds on two cycle products. |
| Potential and barrier examples | For \(2\le q\le9\) verify (24), the repair, the exact branch order, the common quotient and signed inverse residues, and the degree, cofactor, Smith, Schur and score data of Theorem 7.1. |

These finite ranges supply regression tests for the proofs. In particular they supply no sample of a minimal \(q\)-free failure. The first-bad-budget formulas and the row and column restrictions are implications of (27). The remaining difficulty is to exclude all such simultaneous realizations or construct one. Even for the classical theory, extending (10) to general nested tight substitutions would require control of how a burn propagates across more than one fiber. Formula (14) retains the lattice extension but does not by itself determine which low-degree effective supports occur.

