# Directed arithmetic geometry of short-cycle-free digraphs

**DATG 54 · Artin factors, divisor ranks and the weighted Caccetta–Häggkvist inequality**

## Abstract

Fix an integer \(q\ge2\). Three kinds of arithmetic data give weighted inequalities here. A complete linear system of rank one gives a family of dual laws, with a strict example in which both counting measure and the primitive firing period fail. On a strong graph with at least two vertices, a rooted class number at most three forces \(q+1\) rows with disjoint successor sets. On a voltage cover of a directed circle with arbitrary nonempty parallel bundles, the trivial Artin value at \(-q\) satisfies a sharp inequality forced by the other factors through cancellation of short returns. This proves weighted CH for every finite deck group on these bases. Equality occurs only on the single circle of length \(q+1\).

There is a limit to recovery from closed walks. Two strong prime digraphs of order \(q+6\) have equal Artin functions for **every finite monodromy** under one identification of fundamental groups, equal Smith factors at every corresponding root, and isomorphic graded Picard groups preserving every rank. Their game values are \(1\) and \(h/(h+f_h)\), where \(h=q+1\) and \(f_h=(1-(-1/q)^h)/h\). One marked divisor difference separates them.

We also give a periodic Chebotarëv formula, compute the first two pole radii of tight intervals, determine the eventual growth of **each** primary Smith factor in interval towers, and give substitution formulas including ranks. The unrestricted conjecture remains open.

## Conventions and antecedents

Graphs for CH are nonempty, finite, simple and loopless. A quotient may have loops and parallel arcs. Its matrix \(A_{ij}\) counts arcs from \(i\) to \(j\). A positive closed walk contains a directed cycle by cutting at a repeated vertex. Thus \(\mathrm{QFree}(q)\) means that all positive closed walks have length greater than \(q\). A graph is strong if every vertex reaches every other. A module is a vertex set seen identically by each outsider in both directions. A graph is prime if its only nonempty modules are singletons and the whole graph.

With \(\mathbf1\) the column of ones, let \(\Delta\) consist of nonnegative columns of sum one. Write
\[
 M=I+qA,\qquad v_q(D)=\max_{w\in\Delta}\min_i(Mw)_i,\qquad
 L=\operatorname{diag}(A\mathbf1)-A.                                      \tag{1}
\]
The maximum exists by compactness. A dual law \(p\in\Delta\) gives the upper bound \(\max_j(M^\top p)_j\) by averaging. Equality forces every row of positive dual mass to be tight and the primal law to be supported on tight columns. In particular matching lower and upper bounds prove the value without a minimax assumption. Taking \(w=\mathbf1/n\) shows that \(v_q\le1\) implies \(n\ge q\delta^++1\), the assertion called **LiteralAllQCH q** on this class.

Conversely, a strict weighted violation can be made positive rational by continuity, then scaled to positive integers \(w_i\) with \(\min_i(Mw)_i\ge1+\sum w_i\). Replace vertex \(i\) by the cyclic interval of order \(qNw_i+1\) and steps \(1,\ldots,Nw_i\), with full joins along outer arcs. Short walks cannot wrap within a cell, and deleting internal steps from a mixed return would give a forbidden outer return. The order is \(qN\sum w_i+n\) and the minimum degree is at least \(N\min_i(Mw)_i\). Taking \(qN>n\) contradicts universal literal CH at the same cutoff. This is a statement about universal quantifiers.

[DATG 8, §§2–4](../astra_datg8_directed_zeta_functions_and_dynamical_entropy_allq/report.md) supplies the antecedents for directed voltages, substitution and the sheet average. [DATG 12, §§1–4 and 7](../astra_datg12_tropical_geometry_chip_firing_and_directed_sandpiles_allq/report.md) treats the two integral quotients, the interval presentation and an earlier pair with one designated root. [DATG 39, §4](../astra_datg39_directed_nonabelian_harmonic_analysis_uncertainty_allq/report.md) studies two orbits, including internal masks. Our circular bases may have arbitrarily many orbits. The unconditional bundle theorem uses no internal masks. [DATG 43, §9](../astra_datg43_total_positivity_talaska_immanants_quiver_mutation_allq/report.md) gives a related construction with two hidden vertices. We give the proofs needed below and distinguish these antecedents from the extensions. No claim of historical priority is needed.

## 1. Artin factors and the distribution of prime walks

A regular voltage cover has sheets \(g\in G\), \(k=|G|\), and arcs \((i,g)\to(j,g\alpha_e)\) over \(e:i\to j\). Deck translations act on the left. The quotient by a subgroup \(H\) uses right cosets \(Hg\), with right multiplication on these cosets. Denote it by \(D_H\). For a complex representation \(\rho\) of dimension \(b_\rho\), define
\[
 (A_\rho)_{ij}=\sum_{e:i\to j}\rho(\alpha_e),\quad
 (B_\rho)_{ef}=[t(e)=s(f)]\rho(\alpha_e),\quad
 F_\rho(u)=L_D(u,\rho)^{-1}=\det(I-uA_\rho).                         \tag{2}
\]
Here \(s,t\) are source and target. The directed Hashimoto operator follows actual directed arcs. No formal inverses are adjoined. On a \(q\)-free graph there is no immediate reversal. On a base with short cycles we count all composable pairs, including opposite arcs. Suppressing them downstairs would change the lift problem. Put \(Z_D=L_D(u,\mathbf1_G)\) for the trivial representation. Primes are primitive closed arc words modulo cyclic rotation. Reversal is never factored out.

### Theorem 1. Induction, descent and periodic Chebotarëv

For every such cover, writing \(\alpha(P)\) for the product along a prime up to conjugacy,
\[
\begin{aligned}
 F_\rho(u)&=\det(I-uB_\rho)
   =\prod_P\det(I-u^{|P|}\rho(\alpha(P))),\\
 Z_{\widetilde D}&=\prod_{\rho\in\widehat G}L_D(u,\rho)^{b_\rho},
 & Z_{D_H}&=\prod_{\rho\in\widehat G}L_D(u,\rho)^{\dim V_\rho^H},\\
 L_{D_H}(u,\sigma)&=L_D(u,\operatorname{Ind}_H^G\sigma),
 & v_q(D_H)&=\frac{v_q(D)}{[G:H]},\qquad
 v_q(\widetilde D)=\frac{v_q(D_H)}{|H|}.
\end{aligned}                                                        \tag{3}
\]
The \(H\)-voltage on the left uses the chosen coset representatives. For the lift, freeness is equivalent to either condition
\[
 \prod_\rho F_\rho(u)^{b_\rho}\equiv1\pmod {u^{q+1}},
 \qquad |P|\,\operatorname{ord}(\alpha(P))>q\quad\text{for every prime }P.
                                                                         \tag{4}
\]

Suppose the lift is strong and the spectral radius \(R\) of \(A\) exceeds one. Let \(P_0\) be the gcd of closed lengths upstairs. There is a homomorphism \(\tau:G\to\mathbb Z/P_0\) giving the displacement of cyclic classes. If \(C\) is a conjugacy class, the number \(\pi_C(m)\) of primes of length \(m\) with voltage in \(C\) is zero unless \(m\equiv\tau(C)\pmod{P_0}\). On the allowed progression,
\[
 \pi_C(m)=\frac{P_0 |C|}{k}\frac{R^m}{m}
       +O\left(\frac{\theta^m+R^{m/2}}m\right),\qquad
 \lim_{N\to\infty}
 \frac{\sum_{m\le N}\pi_C(m)R^{-m}}{\sum_{m\le N}\sum_{C'}\pi_{C'}(m)R^{-m}}
 =\frac{|C|}{k}.                                                       \tag{5}
\]
Here \(\theta\) is any positive number below \(R\) and above every nonperipheral eigenvalue modulus upstairs. In particular, an unsmoothed assertion of equal proportions at each length would miss a congruence.

**Proof.** Take the rectangular arrays \(U_{ie}=[s(e)=i]I\) and \(V_{ej}=[t(e)=j]\rho(\alpha_e)\). Then \(UV=A_\rho,\ VU=B_\rho\). Eliminating either diagonal block in the matrix with diagonal identities and off-diagonal blocks \(uU,V\) gives the determinant equality. Triangularizing a square matrix \(T\) and expanding each scalar logarithm gives \(-\log\det(I-uT)=\sum_{m\ge1}u^m\operatorname{tr}(T^m)/m\) formally. A power \(P^a\) contributes \(|P|\) rooted words with trace \(\chi_\rho(\alpha(P)^a)\). Regrouping proves the Euler product.

Here are the representation facts used in the proof. Averaging an inner product makes every finite-group representation unitary, so invariant orthogonal complements give a sum of irreducibles. An intertwiner between irreducibles is zero or an isomorphism by its kernel and image. An equivariant endomorphism is scalar by subtracting an eigenvalue. Consequently multiplicity equals the dimension of the corresponding intertwiner space. The induced space consists of functions \(f:G\to V_\sigma\) with \(f(hg)=\sigma(h)f(g)\), acted on by right translation. Evaluation at \(1\) identifies intertwiners from \(V_\rho\) into this space with \(H\)-intertwiners from \(V_\rho\) into \(V_\sigma\). The inverse sends \(T\) to \(v\mapsto[g\mapsto T\rho(g)v]\). This proves reciprocity, including multiplicities \(b_\rho\) in the regular representation and \(\dim V_\rho^H\) for cosets. In coset coordinates \(x\alpha_e=hy\) contributes the block \(\sigma(h)\), exactly the intermediate voltage. Decomposition of these ordinary block matrices proves (3) for determinants. Direct sums multiply factors, and a representation inflated from a quotient uses exactly the projected labels.

For masses with fiber totals \(w\), the sum of scores above \(i\) is \((Mw)_i\) because each arc acts by a matching. Equal division attains the average in every fiber. This proves the game formulas even for nonnormal \(H\). The projection onto constants on sheets is the trivial isotypic projection. Nontrivial constituents govern which voltage assignments are free. The formal logarithm and nonnegative counts of lifted walks prove (4), since the first return over a word of voltage \(g\) closes after \(\operatorname{ord}(g)\) turns. A loop with a generator of \(C_{q+1}\) exhibits cancellation among factors.

For an exact prime formula let \(W_C(m)\) count rooted closed base walks in the class. Then
\[
 W_C(m)=\frac{|C|}{k}\sum_\rho\overline{\chi_\rho(C)}\operatorname{tr}A_\rho^m
 =\sum_{a\mid m}\frac ma\sum_{B:\,B^a=C}\pi_B(m/a).                  \tag{6}
\]
Here \(B^a\) means the conjugacy class of a power. To see the first equality average the regular character at \(c^{-1}g\) over \(c\in C\). Its value is \(k[ g\in C]/|C|\). In an irreducible the average of \(\rho(c^{-1})\) commutes with the group, hence is scalar with trace \(\overline{\chi_\rho(C)}\). Expand the regular character and sum over walks. The second equality counts rotations. It determines prime counts recursively.

For clarity we give the spectral argument. For an irreducible nonnegative adjacency \(T\) with a cycle, its spectral radius \(R_T>0\) has a positive right eigenvector. Indeed for real \(s>R_T\) the positive series \(\sum_{j\ge0}T^j\mathbf1/s^{j+1}\) is the resolvent applied to \(\mathbf1\), by triangular or Jordan form. Its sum of entries diverges as \(s\downarrow R_T\) since the maximum row sum of \(T^j\) is at least \(R_T^j\). Normalize to sum one and take a convergent subsequence. The resulting eigenvector has no zero by irreducibility. Transpose for the left vector. Diagonal scaling and division by \(R_T\) give a stochastic matrix. Its powers are bounded, excluding Jordan blocks on the unit circle. In a unit-modulus eigenvector a coordinate of maximum modulus forces equal modulus and a common phase change along every exit, hence throughout the graph. Closed lengths force the eigenvalue to be a root of unity of order dividing their gcd. Conversely path length from a fixed vertex modulo this gcd defines a well-defined class \(c(v)\) by appending a common return path. Each arc increments it by one. The corresponding phase vectors supply all those roots, each simple because one coordinate determines the vector.

Lift the positive eigenvectors \(r,l\) of the base with \(l^\top r=1\), dividing the lifted left vector by \(k\). This proves equality of radii by the stochastic scaling. The peripheral projections, obtained by multiplying right and left vectors by opposite class phases, sum in the \(((i,1),(i,g))\) entry of the \(m\)-th power to \(P_0R^m r_i l_i/k\) when the displacement agrees with \(m\), and to zero otherwise. The other Jordan blocks contribute \(O(\theta^m)\), since the strict margin absorbs polynomial factors. The difference \(c(gv)-c(v)\) is constant along arcs, hence constant everywhere, and defines the homomorphism \(\tau\). Sum over \(i,g\in C\). The proper powers in (6) cost at most \(\sum_{j\le m/2}\operatorname{tr}A^j=O(R^{m/2})\). This proves the asymptotic. Each residue progression contributes \((\log N)/P_0+O(1)\) to the harmonic sum by comparison with the integral of \(1/x\). The errors are summable after weighting. This gives (5). If \(R=1\), two different exits at a vertex would give two distinct first-return words and, by repetition to equal length, exponential growth. The strong base is then a single circle with just one prime. \(\square\)

The induction formalism has a classical undirected counterpart in [Stark and Terras, *Zeta Functions of Finite Graphs and Coverings II*](https://www.sciencedirect.com/science/article/pii/S0001870800919170). The directed convention in (2) explains why no reverse-edge correction occurs here.


## 2. Class numbers and the two special points

Write \(L_r\) for principal deletion at \(r\), \(\kappa_r=\det L_r\), and \(\operatorname{Jac}(D,r)=\operatorname{coker} L_r\), where \(\operatorname{coker} T=\mathbb Z^s/T\mathbb Z^t\) for an \(s\times t\) integer matrix. A divisor is an integral column on the vertices. Its degree is the coordinate sum. Two divisors are equivalent if their difference belongs to \(L^\top\mathbb Z^V\), since firing a vertex pays one chip per exit. The Picard group is this quotient of all divisors, and \(\operatorname{Pic}^0\) is its degree-zero part. Strong connectivity is assumed for class numbers and ranks.

### Theorem 2. Rooted norms, tight intervals and pole geometry

Let \(L_\rho=\operatorname{diag}(d_i^+)\otimes I_{b_\rho}-A_\rho\). In a strong regular lift,
\[
 \widetilde\kappa_{(i,g)}=\frac{\kappa_i}{k}
       \prod_{\rho\ne\mathbf1}\det(L_\rho)^{b_\rho},\qquad
 |\operatorname{Pic}^0(D)|=\gcd_i\kappa_i.                           \tag{7}
\]
For an outregular base of degree \(d>0\), \(F_{\mathbf1}\) has a simple zero at \(1/d\), the other factors have none there, and
\[
 \left.\frac{F_{\mathbf1}(u)}{1-du}\right|_{u=1/d}
   =d^{1-n}\sum_i\kappa_i,\qquad
 \det L_\rho=d^{nb_\rho}F_\rho(1/d),\qquad
 \det(I+q\widetilde A)=\prod_\rho F_\rho(-q)^{b_\rho}\ne0.           \tag{8}
\]
In particular \(-q\) is a score determinant point. It does not generally count ordinary trees.

Let \(I(n,d)\) be the graph on \(\mathbb Z/n\) with forward steps \(1,\dots,d\), \(1\le d<n\), and set \(f_d(X)=\sum_{j=1}^d X^j\). For \(n=qd+1\), with \(\zeta=e^{2\pi i/n}\), the exact answers are
\[
\begin{aligned}
 F_j^{\rm bouquet}(u)&=1-u f_d(\zeta^j),&
 Z_I^{-1}&=\operatorname{Res}_X(X^n-1,1-u f_d(X)),\\
 \kappa(I)&=\frac1n\prod_{j=1}^{n-1}(d-f_d(\zeta^j)),&
 |\det(I+qA_I)|&=n^2\kappa(I(n,q-1)).
\end{aligned}                                                        \tag{9}
\]
For \(d\ge2\) the first pole is \(1/d\), simple, and the next radius is
\[
 \theta_{n,d}^{-1},\qquad
 \theta_{n,d}=\frac{\sin(\pi d/n)}{\sin(\pi/n)}>\sqrt d.             \tag{10}
\]
Only \(j=\pm1\) attain the second modulus. Thus the open annulus \(1/d<|u|<1/\theta_{n,d}\) is maximal up to the next poles. Under the directed Ramanujan convention that all nonperipheral eigenvalues have modulus at most \(\sqrt d\), no such interval or its finite regular covers is Ramanujan. The reciprocal determinant has poles and no finite zeros. For \(d=1\) it is \((1-u^n)^{-1}\) and all poles are peripheral.

**Proof.** Expand \(\det L_r\) by choosing an exit \(i\to j\) at each nonroot, contributing the row \(e_i^\top-e_j^\top\) with the root column removed. A cycle makes the selected rows dependent. Otherwise they are triangular with diagonal ones in distance order. Thus \(\kappa_r\) counts arborescences oriented to the root, and is positive by taking shortest-path exits. Since \(L\mathbf1=0\), its adjugate is \(\mathbf1\kappa^\top\), so \(L^\top\kappa=0\) and \([z]\det(L+zI)=\sum\kappa_i\). The lifted tree vector is proportional to the repeated base vector, since the latter solves the same left null equations by the matchings. Decompose the determinant with \(zI\) added using (3) and compare linear coefficients. This proves (7) for each root, including the factor \(1/k\). In the regular case put \(I-uA=(1-du)I+uL\) and apply the same comparison. The integer determinant at \(-q\) is \(1\bmod q\), giving nonvanishing even for each complex factor.

For use throughout, integer row and column operations reduce any integral presentation to Smith diagonal form. Move a smallest attainable positive nonzero pivot to the corner, using signs as needed. Division with remainder clears its row and column, since a nonzero remainder would give a smaller pivot. If the pivot fails to divide any remaining entry, add that row into the first row and divide again, a contradiction. Continue on the remaining block. The gcd \(\Delta_j\) of absolute \(j\)-minors is invariant by multilinearity and reversibility. The positive factors are consequently \(\Delta_j/\Delta_{j-1}\) through the rank, with \(\Delta_0=1\). Their product is the torsion order, their last is the exponent, and replacing each by its \(p\)-part gives the Sylow group. Empty products and trivial exponents are one. This proves the same factors for transpose presentations. The degree map splits by any vertex, so the torsion of \(\operatorname{coker}L^\top\) is \(\operatorname{Pic}^0\). The maximal minors are the adjugate entries, proving the gcd assertion. In particular for Eulerian graphs, in which all in- and outdegrees agree, the tree vector is constant. Deleting a coordinate identifies the degree-zero lattice with \(\mathbb Z^{n-1}\), and the omitted firing is the negative sum of the others. Thus the two finite groups then have the same factors. For irregular graphs the extra root firing matters, as in [Farrell and Levine](https://arxiv.org/abs/1502.04690).

The interval is a lift of the bouquet with labels \(1,\ldots,d\). The cyclic shift \(P\) has eigenvalues the \(n\)-th roots of unity, with geometric progression eigenvectors. This gives the first three expressions of (9), taking the resultant of a monic polynomial with another to be the product of the latter over its roots with multiplicity. The girth is \(\lceil n/d\rceil\) since the least positive wrap is \(n\) and it can be split into that many steps. At \(n=qd+1\), both uniform laws give \(v_q=1\), uniquely by (8) and equality in the averages.

For the last identity of (9) write \(S=f_d(P),\ Y=P^d,\ K=qI-\sum_{i=0}^{q-1}Y^i\). The translates of the steps partition the nonzero residues, hence \(I+qS=\mathbf1\mathbf1^\top+KS\). The shift \(Y\) is a full cycle since \((n,d)=1\). Thus \(K\) is the Laplacian of a relabeled \(I(n,q-1)\). On the sum-zero space the determinant of \(S\) has modulus one by multiplying \(\zeta^j(1-\zeta^{jd})/(1-\zeta^j)\) for \(j\ne0\). The determinant of \(K\) there is the sum of its cofactors, and the score on the constants is \(n\). This proves the identity.

For \(x=\pi\min(j,n-j)/n>0\), the nontrivial modulus is \(|\sin(dx)|/\sin x\). On \((0,\pi/d)\) it decreases strictly, since \(t\cot t\) decreases on \((0,\pi)\) by differentiation. Farther out, up to \(\pi/2\), the bound \(1/\sin(\pi/d)\le d/2\) follows from the chord bound for sine. The first value is at least \(2d/\pi>d/2\). It is smallest at \(n=2d+1\), where it equals \(1/(2\sin(\pi/(4d+2)))>(2d+1)/\pi>\sqrt d\). For the last inequality \((2d+1)^2/d\ge25/2\) for \(d\ge2\), and \(\pi<22/7\) follows, for example, by integrating \(x^4(1-x)^4/(1+x^2)>0\) from zero to one, which gives \(22/7-\pi\). This proves (10). The eigenvalues downstairs persist on fiber constants. They remain nonperipheral because the lifted row sum is \(d\). \(\square\)

**Exact radii in covers.** For any strong regular cover of a \(d\)-outregular graph let \(\Theta\) be the largest modulus strictly below \(d\) among all the roots of \(\det(zI-A_\rho)\), taking zero if none. The proof of Theorem 1 gives exactly the peripheral poles \(d^{-1}e^{2\pi i j/P_0}\), all simple, and the next radius \(1/\Theta\) with \(1/0=\infty\). For an individual factor the first radius is the reciprocal spectral radius of its block, interpreted as infinite at radius zero. This is an algebraic prescription even for nonnormal blocks. For example the squared moduli are among the nonnegative real roots of the product polynomials of pairs of eigenvalues of a real total matrix. After removal of the peripheral roots the largest nonnegative such product is exactly \(\Theta^2\), since conjugate pairs occur and all products are bounded by it. One may form the product polynomial by the characteristic polynomial of the tensor square on the remaining factors.

There is a closed answer for the cyclic winding cover \(I(mn,d)\to I(n,d)\). Label each step by its carry across \(n\). On character \(j\bmod m\) the factor is
\[
 \prod_{\xi^n=\exp(2\pi i j/m)}(1-u f_d(\xi)).                        \tag{11}
\]
Indeed the one-step twisted shift has \(n\)-th power the indicated scalar, and the other steps are its powers. Thus (8)–(10) apply with the enlarged order for the spectral and ordinary tree products, using \(\theta_{mn,d}\) in (10). The tight shifted identity requires \(n=qd+1\) at the order where it is used. The radii \(1/\theta_{mn,d}\) approach \(1/d\) since \(\sin x/x\to1\). No positive common annular width survives this tower.

## 3. Integral towers and Smith factors

### Theorem 3. Effective Iwasawa constants and individual primary slopes

Give the arcs of a strong \(q\)-free base integer voltages \(a_e\), reduce modulo \(p^j\), and assume all levels strong. Write \(m=p^j\),
\[
 P(X)=\det\left(\operatorname{diag}(d_i^+)-
                         \left(\sum_{e:i\to l}X^{a_e}\right)_{il}\right),
 \qquad F(T)=(1+T)^b P(1+T)=\sum_i c_i T^i,                           \tag{12}
\]
where \(b\ge0\) clears negative exponents. Set \(\mu=\min_{c_i\ne0}v_p(c_i)\), \(s=\min\{i:v_p(c_i)=\mu\}\), \(\lambda=s-1\). Let \(J\) be the largest positive \(j\) with \(e_j=p^{j-1}(p-1)\le s\), or zero. For a root over \(r\) let \(v_j\) be the valuation of its class number. Then
\[
\begin{aligned}
 v_j &= v_0-j+\sum_{i=1}^j v_p\left(\operatorname{Res}_T
                   (\Phi_{p^i}(1+T),F(T))\right),\\
 v_j &=\mu p^j+\lambda j+\nu\quad(j\ge J),\qquad
 \nu=v_J-\mu p^J-\lambda J.
\end{aligned}                                                        \tag{13}
\]
Here \(\Phi_{p^i}(X)=\sum_{j=0}^{p-1}X^{jp^{i-1}}\), and the Sylow order is \(p^{v_j}\). The same constants except for the initial valuation adjustment apply to \(\operatorname{Pic}^0\). All levels are \(q\)-free by projection. Their game values are \(p^{-j}v_q(D)\).

For an interval tower of orders \(Np^j\), \(N\ge qd+1\), define
\[
 B_d(X)=d+(d-1)X+\cdots+X^{d-1},\quad C=C_{B_d},\quad
 U_n=I+C+\cdots+C^{n-1}.                                             \tag{14}
\]
Here \(C_f\) is multiplication by \(X\) modulo monic \(f\) in ascending power order. Every invariant factor of the rooted group at order \(n\) is obtained from the \((d-1)\)-square \(U_n\) by the gcd rule of Theorem 2, omitting units. For \(d=1\) the group is trivial. For \(d\ge2\), take \(\ell\) least with \(p^\ell\ge d-1\), \(j_0=\ell+[p=2]\), and
\[
 r_p=\dim_{\mathbb F_p}\ker(C^{Np^\ell}-I).
\]
List the positive \(p\)-valuations of the Smith factors at \(j_0\) in increasing order, padded on the left with zeros to length \(r_p\), as \(b_1,\ldots,b_{r_p}\). For every \(j\ge j_0\),
\[
 \operatorname{Jac}(I(Np^j,d))_{(p)}
 \simeq\bigoplus_{\alpha=1}^{r_p}\mathbb Z/p^{\,b_\alpha+j-j_0}\mathbb Z,
 \qquad(\mu,\lambda,\nu)=(0,r_p,\ \sum b_\alpha-r_p j_0).            \tag{15}
\]
Thus the exponent gains exactly one \(p\)-power per level after \(j_0\) if \(r_p>0\).

**Proof.** By (7) at level \(j\), the class number is \(\kappa_r p^{-j}\prod_{\xi^{p^j}=1,\ \xi\ne1}P(\xi)\). All factors are nonzero by strength, so \(P\) is nonzero and \(s\ge1\) by \(P(1)=0\). Clearing a monomial changes absolute norms by a unit. Grouping by order gives the first line of (13). Taking the gcd over roots works because all are scaled by the same positive rational factor.

Here is the valuation calculation without a power series preparation theorem. In the free rank \(e_i\) algebra with relation \(\Phi_{p^i}(1+T)=0\), multiplication by a polynomial has determinant its product over these distinct roots. This follows by evaluation over \(\mathbb C\). The relation is monic, reduces to \(T^{e_i}\bmod p\) by the geometric sum and Frobenius, and has constant term \(p\). Thus \(T^{e_i}=-pV(T)\) with \(V(0)=1\). Work with rational coefficients of denominator prime to \(p\). Any polynomial over this local ring with unit constant term has invertible multiplication matrix, since modulo \(p\) the matrix is triangular with unit diagonal. In particular \(V\) is a unit. The determinant of multiplication by \(T\) has valuation one. When \(e_i>s\), divide \(F\) by \(p^\mu\). Each term below degree \(s\) is divisible by \(p=-T^{e_i}/V(T)\), so one can factor out \(T^s\) and what remains is a unit modulo \(T\), hence a unit by the same triangular test. The norm valuation is \(\mu e_i+s\). Summing and using \(\sum_{i=1}^j e_i=p^j-1\) proves (13). These formulas concern directed arborescence groups. For broader context see [Gonet on graph Jacobians](https://arxiv.org/abs/2106.11221) and [Lei and Müller on abelian towers of digraphs](https://arxiv.org/abs/2601.19571).

For the interval presentation work in \(\mathbb Z[X]/(X^n-1)\), choosing the shift direction for outgoing firing. The sum-zero lattice is the ideal generated by \(1-X\). Cancellation identifies it with \(\mathbb Z[X]/(1+\cdots+X^{n-1})\). The Laplacian polynomial is \((1-X)B_d\). Quotient and reduce by the monic \(B_d\) first to obtain exactly (14). For example \(d=2\) gives the single factor \((2^n-(-1)^n)/3\).

To prove (15) work modulo \(p^a\) for arbitrary \(a\ge1\). Write \(T=C^N-I\). High powers have stable image and kernel by finiteness. For a power \(T^M\) past stabilization its image and kernel are complementary, since \(T\) acts bijectively on the image and every vector can be matched there after applying \(T^M\). These summands are \(C\)-invariant. They have bases obtained by lifting bases of their reductions modulo \(p\) inside the summands. Indeed the union has determinant a unit, hence is a basis of the whole space, and the direct sum forces the separate spans. On the kernel summand \(T\) modulo \(p\) is nilpotent of index at most \(d-1\), and it is invertible on the other summand. Frobenius gives \(T^{p^\ell}=C^{Np^\ell}-I\bmod p\). Thus the first summand has rank \(r_p\). On the second, \(C^{Np^j}-I\) is invertible modulo \(p\) for every \(j\), hence \(U_{Np^j}\) is invertible there by multiplication by \(C-I\).

On the first summand \(Y=C^{Np^j}\equiv I\bmod p\) for \(j\ge\ell\), and for \(p=2\) one further squaring gives \(I\bmod4\). For \(j\ge j_0\), expansion at \(Y=I+E\) gives
\[
 U_{Np^{j+1}}=U_{Np^j}\sum_{a'=0}^{p-1}Y^{a'},\qquad
 \sum_{a'=0}^{p-1}Y^{a'}=pI+\sum_{t=1}^{p-1}\binom p{t+1}E^t
                         =p\cdot(\text{invertible matrix}).         \tag{16}
\]
All correction terms are multiples of \(p^2\), including the last by the extra squaring when necessary. One may take precision \(a\) arbitrarily large before dividing by \(p\). Thus on this entire summand, including any initial units, each step adds one to each Smith valuation. Reduction of an integer Smith diagonal modulo \(p^a\) records its valuations truncated at \(a\), recoverable from image sizes modulo \(p,\ldots,p^a\). Letting \(a\) exceed all valuations at the levels being compared proves (15). \(\square\)

**Agreement of the two slope formulas.** In the winding tower, the polynomial of (12) before shifting is explicitly
\[
 P(Y)=(-1)^{N(d+1)+d}(Y-1)\det(YI-C^N).                            \tag{16a}
\]
In fact by the twisted shift it is the product of \(d-f_d(\xi)\) over \(\xi^N=Y\). Factor \(d-f_d(X)=(1-X)B_d(X)\), interchange the two products of root differences, and use the eigenvalues of \(C\), with multiplicities. This gives (16a) including its sign, as a polynomial identity even at repeated roots. The leading coefficient is a unit. The order at \(Y=1\) modulo \(p\) is one plus the dimension of the generalized \(1\)-eigenspace of \(C^N\), hence \(1+r_p\). Indeed the stable kernel and image argument over the field splits off exactly the nilpotent part of \(C^N-I\). Thus (13) and (15) agree on the slope. Formula (15) gives the individual factors even when several have the same slope.

**Two explicit towers.** From a vertex take \(b=p^c\) internally disjoint directed petals of length \(h=q+1\), each returning with voltage \(+1\). Optionally take \(b\) more with voltage \(-1\). At level \(m=p^j\) every intermediate vertex on a petal path equals its endpoint as a divisor class, by its single exit. The remaining relations are \(b(e_i-e_{i+1})\) in the first case and \(b(2e_i-e_{i-1}-e_{i+1})\) in the second. All graphs are Eulerian. For \(m\ge2\) this gives
\[
\begin{array}{c|c|c|c}
 &P(X)&\operatorname{Jac}&(\mu,\lambda,\nu)\\ \hline
 +&b(1-X)&(\mathbb Z/b)^{m-1}&(c,0,-c)\\
 \pm&b(2-X-X^{-1})&(\mathbb Z/b)^{m-2}\oplus\mathbb Z/(bm)&(c,1,-c).
\end{array}                                                          \tag{17}
\]
Indeed for unscaled two-sided relations all successive differences agree and their sum vanishes, giving one generator of order \(m\) after removing the free degree. Sending each vertex to its index modulo \(m\) witnesses exact order. The one-sided unscaled differences generate the entire sum-zero lattice. Scaling multiplies each nonzero Smith factor by \(b\). The symbols follow by the same unit elimination on the paths, retaining the final voltage. At \(m=1\) both groups are trivial. These are examples with positive \(\mu\) as soon as \(c>0\).


## 4. Rank, reflection and substitution

A divisor is effective if its coefficients are nonnegative, and winnable if equivalent to an effective divisor. Its complete linear system \(|D|\) consists of those effective representatives. Define its rank to be the least degree of an effective \(Z\) such that \(D-Z\) is unwinnable, minus one. Its rank is at least one exactly when the union of supports in \(|D|\) is all vertices. Gonality is the least degree of such a class. We use the outgoing version of the Baker–Norine definition. The distinction between firing conventions and hypotheses for reflection is important in [Asadi and Backman](https://arxiv.org/abs/1012.0287) and [Kiss and Tóthmérész](https://arxiv.org/abs/1511.03568).

### Theorem 4. Composition of Artin functions, class numbers and ranks

Substitute nonempty digraphs \(H_i\) of sizes \(n_i\) at the vertices of a strong loopless outer graph with adjacency \(G\) on at least two vertices. An outer arc gives the complete rectangle between its cells. Denote the result by \(X\). Use a single voltage on each outer rectangle and arbitrary internal voltages, all in a common finite group. Put \(E_i=\mathbf1_{n_i}\otimes I_{b_\rho}\), \(T_i=I-u(H_i)_\rho\), \(R_i=E_i^\top T_i^{-1}E_i\). Then
\[
 F_{X,\rho}(u)=\prod_i\det T_i\,
          \det\!\left(I-u\,\operatorname{diag}(R_i)G_\rho\right).         \tag{18}
\]
Write \(b_i=\sum_jG_{ij}n_j,\ B_i=L(H_i)+b_i I,\ K=\operatorname{diag}(b_i)-G\operatorname{diag}(n_i)\). For \(v\) in cell \(i\),
\[
 \kappa_v(X)=\left(\prod_j\frac{\det B_j}{b_j}\right)
      \det K_{\widehat i}\,\frac{b_i}{n_i}(\mathbf1^\top B_i^{-1})_v.    \tag{19}
\]
Here \(\widehat i\) indicates principal deletion. One singleton outer vertex instead returns its given cell.

For the integral law use generators \(e_v\) and \(y_i\), with relations
\[
 y_i=\sum_{v\in H_i}e_v,\qquad
 \sum_{w\in H_i}(B_i)_{vw}e_w=\sum_jG_{ij}y_j\quad(v\in H_i).           \tag{20}
\]
Give \(e_v\) degree one and \(y_i\) degree \(n_i\). Let \(\Gamma\) be the degree-zero subgroup, fix a vertex \(o\), and set \(x_v=[e_v-e_o]\). On \(\Gamma\) give each cell the cost \(\ell_i(z)\) of the shortest sum of its \(x_v\)'s equal to \(z\), allowing repetitions, the empty sum and cost \(+\infty\) when impossible. For \(D\) of degree \(d\) and \(z=[D-de_o]\), one has
\[
\begin{aligned}
 \ell(z)&=\min_{\sum z_i=z}\sum_i\ell_i(z_i),\\
 r(D)&=\min_{a\in\Gamma}\max\{\ell(a),\,d+1-\ell(z-a)\}-1,\\
 \operatorname{gon}(X)&=1+\min_{z\in\Gamma}\max_v\ell(z-x_v).
\end{aligned}                                                         \tag{21}
\]
The last two formulas apply to any strong digraph with its own vertex marks. A sufficient Riemann–Roch condition is that the set
\(\mathcal P=\{z:\ell(z+x_v)\le\ell(z)\ \forall v\}\)
have one common length \(g\) and satisfy \(\mathcal P=k_0-\mathcal P\). For any divisor \(K_0\) of degree \(2g-2\) with mark \(k_0\),
\[
                   r(D)-r(K_0-D)=\deg D+1-g.                        \tag{22}
\]

**Proof.** Let \(E\) be the block diagonal of the \(E_i\). The twisted operator is \(\bigoplus (H_i)_\rho+EG_\rho E^\top\). Factor the internal pencils and eliminate the two rectangular factors as in Theorem 1. This proves (18) over the rational function field and hence after cancellation at every argument. No matrix-valued factors were commuted.

Each \(B_i\) is invertible by strict diagonal dominance, seen by testing a largest coordinate of a nullvector. Let \(U\) have the cell indicators as columns. For the Laplacian use \(\bigoplus B_i-UGU^\top\). Since \((B_i+zI)^{-1}\mathbf1=\mathbf1/(b_i+z)\), the same determinant identity gives
\[
 \det(L(X)+zI)=\prod_i\frac{\det(B_i+zI)}{b_i+z}\,\det(K+zI).          \tag{23}
\]
Indeed the remaining determinant is \(\det(I-G\operatorname{diag}(n_i/(b_i+z)))\). The row vector obtained by putting \(\det K_{\widehat i}(b_i/n_i)\mathbf1^\top B_i^{-1}\) in block \(i\) has cell totals \(\det K_{\widehat i}\). It is left null by the cofactor equations for \(K\). Comparing sums by the coefficient of \(z\) in (23) proves (19). Strong connectivity follows by traveling around the outer graph, which also allows returning to any vertex of the same cell.

Eliminating the \(y_i\)'s in (20) gives exactly the outgoing firing rows. Thus \(\Gamma=\operatorname{Pic}^0(X)\). The marks generate this finite group even with nonnegative coefficients, since a negative generator is a positive multiple of itself. Grouping effective sums by cell proves the first formula of (21). Because \(x_o=0\), a class of degree \(d\) is effective up to equivalence exactly for \(d\ge\ell(z)\). Removing a divisor of mark \(a\) and degree \(j\) is possible for \(j\ge\ell(a)\) and destroys winnability for \(j>d-\ell(z-a)\). Minimization proves the other two formulas. In particular a cost calculation needs at most \(|\Gamma|-1\) letters on any reachable shortest path, since a repeated partial sum can be removed.

These are substitution laws with the indicated local matrices and marks retained. They compose under nesting. Internal firing rows acquire the additional external degree on their own generator and subtract the same external cell sums, exactly as in (20). An internal sum generator can therefore be eliminated before or after the outer ones. Sum costs associate by regrouping all decompositions of a fixed element. The rectangular determinant formulas are eliminations of the same final matrix under either bracketing. A cell's abstract unmarked Jacobian and its numerical rank alone are not the inputs of this law. Freeness is equivalent to freeness of the outer graph and of every cell, by projecting mixed walks and lifting outer cycles.

For (22), a maximal unwinnable divisor is one that becomes winnable on adding any vertex. Its degree is \(\ell(z)-1\) by adding \(o\), and the remaining conditions are exactly membership in \(\mathcal P\). Every unwinnable divisor can be increased to one of these, since all degrees at least \(\max\ell\) are winnable. For the set \(\mathcal N\) of all maximal unwinnable divisors, including equivalent translates,
\[
                 r(D)+1=\min_{N\in\mathcal N}\deg (D-N)^+.           \tag{24}
\]
Indeed the indicated removal leaves a divisor bounded above by \(N\), whereas any successful removal leaves a divisor dominated by some \(N\). Here the positive part is coordinatewise. Under the stated assumptions \(N\mapsto K_0-N\) permutes \(\mathcal N\), and \(\deg N=g-1\). The two minima then differ by the constant \(\deg(D-N)\), proving (22). This argument imposes no universal reflection assumption. \(\square\)

**Ranks in two families.** In the one-sided tower of (17), with \(b,m\ge2\), the marks are zero and the \(m-1\) standard generators of \((\mathbb Z/b)^{m-1}\), since the path interiors equal their endpoints. The length is the sum of the least residues. The only maximal mark has all residues \(b-1\), so (22) holds with \(g=(b-1)(m-1)\) and \(k_0\) twice that mark. Gonality is \(\min(b,m)\). A pile of \(b\) can be placed at any one mark, and one chip at each mark also works. Below degree \(b\) the counts at all nonzero marks are determined by their residues, and the zero count by the degree, so at least \(m\) chips are needed to cover all marks.

For \(I(2q+1,2)\), put \(N=2q+1,\ B=(2^N+1)/3\). The successive differences \(e_i-e_{i+1}\) are \((-2)^i\) times the first by firing. This generator has order \(B\) by (14), so the marks relative to zero are \(((-2)^i-1)/3\bmod B\). These give every rank by (21). The gonality is three. Indeed \(2e_i+e_{i+1}\sim2e_{i+1}+e_{i+2}\) by firing, so three suffice. In degree two two different unordered pairs of **distinct** indices cannot have the same mark. After multiplication by three they would give equal sums of two signed powers of two modulo \(2^N+1\). Cancel common indices. The absolute difference is below the modulus and the largest remaining power exceeds the sum of the smaller ones. Doubled indices also have distinct marks since \(B\) is odd and the marks are distinct by the same estimate. Thus a class contains at most one distinct pair and one doubled point, covering at most three vertices.

## 5. A Picard obstruction to large incoming loads

Write \(W_j\subset\operatorname{Pic}^j\) for the classes of effective divisors of degree \(j\), empty for negative \(j\). By (21) this is a finite length ball after a degree translation. For a vertex \(v\) put \(I_v=N^-(v)\) and write \(S_v\) for the set of degree-one classes of its predecessors. A multiple \(bS_v\) denotes a \(b\)-fold sumset, with \(0S_v=\{0\}\).

### Theorem 5. Rank-one divisors and a strict prime family

Suppose a strong \(q\)-free graph has a class \(F\) of degree \(m>0\) and rank at least one. For a nonnegative integer \(B\le m\), suppose the following exclusions hold for integers \(a,b\).
\[
 F\notin a[e_v]+bS_v+W_{m-a-b}
 \quad\text{for all }v,\quad a,b\ge0,\quad a+b\le m,\quad a+qb>B.       \tag{25}
\]
Then \(v_q\le B/m\). Every probability mixture of \(E/m,\ E\in|F|\), is a dual law with this bound. For \(B=m\), put \(w=M^{-1}\mathbf1\). Equality holds exactly when \(w\) is a probability and \((M^\top E)_j=m\) for every \(j\) with \(w_j>0\) and every \(E\in|F|\). The primal is then unique.

For every \(q\) there are strong prime examples of exact rank one satisfying (25) with \(m=3(3q+1)\), \(B=9q\), although the uniform law and the positive left Laplacian nullvector normalized to mass one both have a column of load greater than one.

**Proof of the test.** The excluded sums are exactly the possibility of placing \(a\) chips at \(v\) and \(b\) on predecessors in some representative, with unrestricted remainder. Thus (25) is equivalent to the coordinate bound \(M^\top E\le B\mathbf1\) simultaneously throughout the linear system. The rank condition supplies a mixture of full support by averaging one representative covering each vertex. Equality at one against this mixture forces \(Mw=\mathbf1\), with a unique solution since \(\det M\equiv1\bmod q\). Equality against each representative gives the load assertion. Conversely such a law attains one. The same reasoning explains why a numerical gonality alone does not enter the test.

**Construction.** Put \(l=q+1,\ h=3q+1,\ n_0=lh,\ r=2(n_0+3),\ H=3r/2\). On \(l\) cyclic layers of width \(h\) take
\[
 (i,j)\to(i,j+1),\qquad (i,j)\to(i+1,j+s)\quad(0\le s\le2).           \tag{26}
\]
All indices are cyclic in their respective coordinates. This graph \(D_0\) is strong and Eulerian, and every return either advances at least \(l\) layers or stays on a horizontal \(h\)-cycle. Let \(F_i\) give three chips to each site of layer \(i\). Firing that layer sends \(F_i\) to \(F_{i+1}\).

In fact \(|F_0|=\{F_i\}\) on \(D_0\). Write an effective representative as \(F_i-L^\top z\) with \(\min z=0\), possible by balance. If \(z\ne0\), any maximum vertex outside layer \(i\) has all predecessors at the maximum by effectivity and balance. Its whole horizontal layer and then the preceding layers back through \(i\) are maximal. If all maxima are in \(i\), the three external predecessors of a maximum there each have a deficit of at least one. The three available chips force its horizontal predecessor to be maximal too. Again layer \(i\) is maximal. Subtract its indicator from \(z\), replacing \(F_i\) by \(F_{i+1}\). This decreases the nonnegative script sum and leaves a zero coordinate, proving the assertion by induction.

Take \(u=(l-1,0),\ c=(0,0)\). Replace \(u\to c\) by \(u\to x\). On indices modulo \(r\) form the ordinary cubic graph consisting of a circle and its antipodal matching. Introduce a vertex \(z_a\) for each index and \(y_e\) for each undirected edge. Add \(x\to z_a\) for all \(a\), and \(z_a\to y_e\) for each incident edge. Send \(y_{\{0,1\}}\) to \(c\). Send all other \(y_e\)'s to the start of a common chain of \(q-2\) new vertices ending at \(x\), directly to \(x\) when the chain is empty. The modified digraph \(D\) is strong. A return in the new part takes at least \(q+1\) steps, and collapsing any excursion from \(u\) to \(c\) only shortens an old return. Hence it is \(q\)-free.

**The integral groups.** In the firing presentation the sum of the old rows is \(e_c-e_x\). Thus \(x=c\) in degree one. All chain vertices and \(y_e\)'s equal \(c\) by their single exits. The old relations are now precisely the old firing rows. The only remaining relations on \(t_a=[e_{z_a}-e_c]\) are \(3t_a=0,\ \sum t_a=0\), the latter from \(x\). Conversely these relations imply every original row, so
\[
 \operatorname{Pic}^0(D)\simeq\operatorname{Pic}^0(D_0)\oplus(\mathbb Z/3)^{r-1},
 \qquad
 \operatorname{Jac}(D,x)\simeq\operatorname{Pic}^0(D_0)\oplus(\mathbb Z/3)^r .
                                                                         \tag{27}
\]
For the second assertion retain all firings except \(x\) in the degree-zero lattice. The relation from the sum of old rows remains, while the selector sum disappears. Transpose does not change the abstract Smith factors.

Projecting the new vertices to \(c\) sends every effective representative of \(F_0\) to some \(F_i\). Away from the fiber of \(c\) nothing changes. Its three chips, when present, may be distributed on the \(H+q\) sites with class \([e_c]\), or all put at one \(z_a\). Indeed the selector counts have to agree modulo three by (27), and \(r>3\) forces common residue zero. Thus
\[
              |\,|F_0|\,|=l-1+\binom{H+q+2}{3}+r,\qquad r(F_0)=1.      \tag{28}
\]
Every vertex can be covered, whereas two chips prescribed in different projected layers cannot be covered simultaneously.

**Loads and primeness.** On an old target, the previous layer contributes at most nine incoming chips and its own layer contributes at most three horizontal chips plus three at the site. Only one projected layer is occupied. At \(c\) the extra incoming edge from the exceptional \(y\) uses the same three chips as \(c\) itself, giving at most \(6q\) from its own layer. At any new target all incident chips from the fiber together total at most three, and the possible predecessor \(u\) lies in a different layer. Thus every load is at most \(9q<3h\). In contrast, at the common chain entrance (or \(x\)) there are at least \(H-1\) predecessors and \(1+q(H-1)>n_0+1+r+H+q-2\), since the difference is \(3(q-2)n_0+7q-13\ge1\). The unnormalized stationary firing weights on old sites, \(x\), each \(z_a\), each \(y_e\) and each chain site are respectively
\[
                      1,\quad 3/2,\quad 1/2,\quad 1,\quad H-1.        \tag{29}
\]
Each incoming sum equals outdegree times the displayed weight, including \(x\) with \(1+(H-1)=H\). Its score load at \(x\) exceeds total mass by \(r+q-2-n_0>0\).

A proper module with at least two members in a strong graph has a common exterior predecessor and a common exterior successor. No such module contains \(x\), because its successors have only one predecessor. No chain vertex can occur since every predecessor of it has a single exit. A selector would force the module inside the selectors by its unique predecessor, and distinct incidence rows distinguish them. An edge vertex would force the module inside the edge vertices, distinguished by their endpoint pairs. An old-only module must lie in a single old out-neighborhood, hence in two consecutive layers with at most four sites. Two members in the same layer force the horizontal successor of each into the module since that successor sees only one of them as a horizontal predecessor. Iteration fills the layer, too large. For a pair in layers \(i,i+1\), a retained vertical predecessor of the first in layer \(i-1\) distinguishes it, since \(l\ge3\). This completes the proof. \(\square\)


## 6. Few arborescences at one root

### Theorem 6. A class number of at most three

Let \(D\) be strong, \(q\)-free, with at least two vertices. If \(|\operatorname{Jac}(D,r)|\le3\) for some \(r\), then there are \(h=q+1\) vertices \(S\) with pairwise disjoint open successor sets. Consequently \(v_q(D)\le1\). For any such \(S\), equality holds precisely when \(S\) induces a directed \(h\)-cycle and every exterior vertex has at least two successors in \(S\). The primal law at equality is the uniform law on \(S\), uniquely.

**Proof.** Choose a tree \(T\) by shortest directed paths to \(r\). Depth is distance to \(r\), and \(m\) is maximum depth. A successor of \(r\) has depth at least \(q\) by girth, so \(m\ge q\). Call a non-tree arc from a nonroot exceptional if its head is not a descendant of its tail in \(T\). Switching the tail's tree exit to this arc gives a new tree because the new head's tree path avoids the tail. There are at most two exceptional arcs globally. Two exceptional arcs from distinct tails to the same head would yield at least four trees, since both switches can be made simultaneously. Thus their heads must be distinct.

Start from a deepest leaf and follow the tree along \(x_0,\ldots,x_q\). In the first \(q\) rows any extra arc is exceptional. Indeed an arc to a descendant would have to descend at least \(q\) levels by girth, past depth \(m\). These extra arcs cannot reach the path. A jump ahead by more than one contradicts shortest distance, and a return to an earlier vertex closes too soon. Row \(x_q\) cannot hit \(x_1,\ldots,x_q\) by girth. Therefore the only possible collision is a head \(v\) of an exceptional arc \(x_j\to v,\ j<q\), also hit by \(x_q\). The latter arc cannot be a tree exit, as its head would have depth \(m-q-1\), while \(x_j\to v\) implies depth at least \(m-j-1\ge m-q\). It must lead to a descendant, since two exceptional arcs cannot share a head, and this holds automatically if \(x_q=r\). It descends exactly \(q\) levels, so \(v\) is another deepest leaf.

Use its tree path \(y_0=v,\ldots,y_q=x_q\). It misses \(x_j\), since reaching it in \(j\) steps would close a walk of length \(j+1\le q\). If there is a collision again it uses a second exceptional arc \(y_i\to w,\ i<q\), with \(w\) a deepest leaf below \(x_q\) and \(w\ne v\). This exhausts the exceptional arcs. If \(y_1\ne x_1\), use \(x_0,\ldots,x_{q-1},y_0\). Their tree successors are distinct by depth and the inequality of the first successors. Any extras have distinct heads of depth \(m\), while tree successors have smaller depth. If \(y_1=x_1\), the paths agree from index one, so \(j=0\). The path from \(w\) avoids \(y_i\) by exceptionality. It also misses \(x_0\), since \(w=x_0\) would either put \(y_i\) on its path or give the digon \(x_0\leftrightarrow y_0\). Its first \(q\) rows have only tree exits and the last row cannot collide with them. This gives \(S\) in every case.

Uniform mass on the rows of \(S\) loads each column by at most \((1+q)/h\), strictly less outside \(S\). At equality an attaining law must live in \(S\) and each row there must score one. Every row in \(S\) must have an exit into the support unless the law is a point mass at that row. A point mass fails at any successor by orientation. Hence \(D[S]\) has a directed cycle, necessarily spanning, and disjointness excludes any further internal arcs. The core score is invertible and gives the uniform law. Exterior rows require at least two successors on that circle. These conditions also suffice. \(\square\)

**A prime example attaining the class threshold.** Take the circle on \(N=q+4\) vertices with additional arcs \(0\to2,\ 1\to4,\ 2\to4,\ 3\to5\). Every simple cycle uses the closing arc and skips at most two vertices, since the two-step skip at \(1\) precludes all other skips, and of the remaining three unit skips at most two can coexist. Girth is \(q+2\). Rooting at \(N-1\) gives sixteen independent choices and the incoming tree equations then give
\[
             (\kappa_i)=(8,4,6,3,13,16,\ldots,16).                   \tag{30}
\]
Indeed the entries at \(0,1,2,3\) are successively half the incoming sums and those from \(4\) onward are the incoming sums. A proper nonsingleton module must be the two exits of a branching vertex by considering an entering circle edge. The four possibilities \(\{1,2\},\{2,4\},\{3,4\},\{4,5\}\) are distinguished respectively by \(3,0,1,1\). The uniform column load at \(4\) is \((1+3q)/N>1\), yet rows \(\{0,2,4,5,\ldots,N-1\}\) partition the targets and give \(v_q\le(q+1)/(q+2)\). In particular the hypothesis concerns one root, not a bound on all cofactors.

## 7. A special value on a circular base with loops

Let a cyclically indexed multigraph on \(r\ge2\) vertices have \(a_i>0\) arcs from \(i\) to \(i+1\) and \(b_i\ge0\) loops at \(i\), with no other arcs. Write \(d_i=1+qb_i\) for the **diagonal score** in this section. Let the lift have \(k\) sheets, with matchings over all arcs. Put
\[
 P=\left|\prod_i d_i-F_{\mathbf1}(-q)\right|=q^r\prod_i a_i,\qquad
 \Delta_i=k-d_i.                                                     \tag{31}
\]
Indeed the two terms of the determinant are the identity and the full circular permutation, giving \(F_{\mathbf1}(-q)=\prod d_i-(-q)^r\prod a_i\).

### Theorem 7. A determinant inequality with unequal diagonal terms

If the lifted graph is simple and \(q\)-free, then \(d_i\le k\) for a regular voltage cover. More generally, for any matching cover with these inequalities the condition
\[
                 P^{1/r}\ \le\ (r-1)k+\left(\prod_i\Delta_i\right)^{1/r}
                                                                         \tag{32}
\]
implies \(v_q(\widetilde D)\le1\). If every \(d_i<k\), strictness in (32) implies strict slack. Under (32) with \(d_i<k\), equality for \(r\ge3\) requires and suffices that the \(d_i\) be constant, the \(a_i\) be constant, and \(d_i+qa_i=rk\). For \(r=2\) with positive deficits, equality requires and suffices that
\[
             qa_0-k>0,\quad qa_1-k>0,\quad
             (qa_0-k)(qa_1-k)=\Delta_0\Delta_1 .                    \tag{33}
\]
In particular for a common \(d_i=d\) and \(k>d\) one recovers the bound \(P^{1/r}\le rk-d\) as the test. The hypotheses use the trivial Artin special value and the loop counts, independently of individual cross multiplicities.

**Proof.** We first prove the finite product inequality needed for the loops and for §8. If \(U,V\) contain the identity \(1\), uniquely represented in \(UV\), then \(|UV|\ge |U|+|V|-1\). Among \(X,Y\) containing \(1\), with \(XY\subseteq UV\) and the same uniqueness property, maximize first \(|X|+|Y|\) and then \(|X|\). For \(z\in X\cap Y,\ z\ne1\), consider
\[
       (X\cup Xz,\ Y\cap z^{-1}Y),\qquad
       (X\cap Xz^{-1},\ Y\cup zY).                                 \tag{34}
\]
Both contain \(1\) in each component. Their products lie in \(XY\). A new representation of \(1\) in the first would require \(z^{-1}\in Y\), by writing \((xz)y=x(zy)\), and in the second it would require \(z^{-1}\in X\). Both are impossible. The two size sums add to twice the old sum, since \(|X\cap Xz|=|X\cap Xz^{-1}|\) and likewise for \(Y\). Both must attain the old maximum. Yet \(Xz=X\) would imply \(z^{-1}\in X\), so the first grows \(X\), a contradiction. Hence \(X\cap Y=\{1\}\), and \(X\cup Y\subseteq UV\) proves the inequality. This is the unique-representation form of the Scherk–Kemperman argument.

If a set \(T\subseteq G\) admits no product of one through \(t\) letters equal to \(1\), apply this inequality to \((\{1\}\cup T)^{j-1},\{1\}\cup T\) for \(j\le t\). Thus
\[
                              k\ge1+t|T|.                            \tag{35}
\]
The distinct labels on the loops at one site satisfy this with \(t=q\) by freeness. This proves \(d_i\le k\).

By (3) a strict failure requires probability totals \(x_i\) with \(d_i x_i+qa_i x_{i+1}>k\) everywhere. All \(x_i\) are then positive. For a weak inequality at \(k\) the same positivity follows when all \(d_i<k\). Multiply the inequalities after moving \(d_i x_i\) to the other side. For the weak version we get
\[
 P^{1/r}\ \ge\
 \left(\prod_i\left[\Delta_i+\sum_{j=1}^{r-1}k\,x_{i+j}/x_i\right]\right)^{1/r}
 \ \ge\ \left(\prod_i\Delta_i\right)^{1/r}+(r-1)k.                 \tag{36}
\]
The first comparison is strict for a strict violation. The second is the superadditivity of the geometric mean on nonnegative columns. Divide each row of the array by its sum, apply arithmetic–geometric means down every column and sum. The column of each offset has original geometric mean \(k\) by cyclic cancellation. This proves the test.

With positive deficits equality forces all row-normalized columns to be constant down their entries. For \(r\ge3\), comparing offsets one and two gives \(x_{i+2}/x_{i+1}\) constant and hence one. Then all \(\Delta_i\) agree, and equality in the scores forces the claimed cross sizes. The converse uses uniform totals. For \(r=2\) the two row equalities are \((qa_i-k)x_{i+1}=\Delta_i x_i\), equivalent to (33) for positive totals. \(\square\)

**A prime separation with loops downstairs.** Put \(r=q,\ G=C_{q+1}\times S_3,\ k=6(q+1)\). Give the first cross bundle every nonidentity label, all other cross bundles only the identity, and place a single loop at site \(1\) labeled by a generator of the first factor. A return of length at most \(q\) either uses just the loop or exactly one full circuit without a loop. Neither has identity voltage. The lift is simple and strong because the circuit voltages generate \(G\) and directed products in a finite group generate the same subgroup. Its maximum incoming score is \(1+qk>rk\). Nevertheless
\[
 P=q^q(k-1)<((q-1)k)^q.
\]
Indeed \(q/(q-1)\le2,\ k>4\), and \(2^q<k^{q-1}\). All deficits are positive. For primeness, a proper module must lie inside the exits of a common exterior predecessor. Within one layer two vertices are distinguished by different cross neighborhoods in the next layer. A mixed module can only be the two exits of a loop-layer vertex, one in layer \(1\) and one in layer \(2\bmod r\). The former has an additional successor in layer \(1\) outside the pair. If the second layer is not zero, its vertex has no such exit. If it is zero, that vertex has at least \(k-2>1\) outside exits into layer \(1\). In either event the two exit patterns differ. The quotient has loops and the lifted graph is irregular in both directions.

Zero deficits really can occur. On \(q+1\) layers put a directed \((q+1)\)-circle inside each and full joins to the next. This is a \(k=q+1\) sheet cyclic cover with all \(b_i=1,\ a_i=k\). It is free by projection of mixed walks and inspection of internal ones. Both uniform laws are sharp and (32) binds.

## 8. Unconditional descent on cyclic bundles

### Theorem 8. Arbitrary deck group and arbitrary positive bundle sizes

Let \(r\ge2\) and let a circular base have no loops and only nonempty cross bundles \(A_i\subseteq G\) of distinct voltages, of sizes \(a_i\). For **every** finite group \(G\) of order \(k\), freeness of the regular lift implies
\[
 \left|1-F_{\mathbf1}(-q)\right|^{1/r}
        =q\left(\prod_i a_i\right)^{1/r}
        \le\frac q r\sum_i a_i\le rk-1,\qquad v_q(\widetilde D)\le1.   \tag{37}
\]
Equality in the game holds exactly on the single directed \((q+1)\)-cycle. In particular the base need not be free, abelian monodromy is unnecessary, and the test does not require a bound on the maximum multiplicity beyond simplicity. The implication from (4) to (37) connects all isotypic factors to a bound at the single trivial special value.

**Proof.** Write \(t=\lfloor q/r\rfloor\). If \(t=0\) then \(q a_i\le qk\le rk-1\), with equality possible only if \(k=1,\ r=q+1\). Uniform averaging gives the claim in this case. Suppose \(t\ge1\). Every cyclic product \(T_i=A_i A_{i+1}\cdots A_{i+r-1}\) avoids identity in powers one through \(t\), hence \(t|T_i|\le k-1\) by (35). In particular \(k\ge t+1\). We show
\[
                         a_i+a_{i+1}\le \frac{2k}{t+1}.             \tag{38}
\]

Fix the adjacent sets \(A,B\). A translate of \(AB\) is contained in \(T_i\) by choosing one label on each remaining bundle. Maximize \(|X|+|Y|\), then \(|X|\), over nonempty sets with \(XY\subseteq AB\). For every \(z\in X^{-1}X\cap YY^{-1}\) both pairs in (34) have nonempty components and their products lie in \(XY\). By the same size sum argument the first cannot grow \(X\), so \(Xz=X\). Its second component must then have the old size, giving \(zY=Y\). Conversely every simultaneous stabilizer belongs to this intersection. Thus the intersection is a subgroup \(H\). Write \(h=|H|\), \(X=\bigsqcup_{\alpha=1}^{s}x_\alpha H,\ Y=\bigsqcup_{\beta=1}^{u}Hy_\beta\). The \(su\) sets \(x_\alpha H y_\beta\) are disjoint. An equality \(x_\alpha a y_\beta=x_{\alpha'}b y_{\beta'}\) with \(a,b\in H\) would give
\((x_{\alpha'}b)^{-1}(x_\alpha a)=y_{\beta'}y_\beta^{-1}\in H\)
by the intersection property, forcing both indices to agree. Consequently \(|XY|=suh\). Since \(tsuh\le k-1\) and \(h\mid k\), one has \(k\ge(tsu+1)h\). Finally
\[
 2(tsu+1)-(t+1)(s+u)=(t-1)(s+u-2)+2t(s-1)(u-1)\ge0.                 \tag{39}
\]
Using \(|A|+|B|\le(s+u)h\) proves (38).

Sum around the circle. Since \(q\le r(t+1)-1\),
\[
       q\left(\prod a_i\right)^{1/r}\le q\,\frac{\sum a_i}r
       \le \frac{qk}{t+1}\le rk-\frac{k}{t+1}\le rk-1.               \tag{40}
\]
Apply Theorem 7 with \(d_i=1<k\). Equality requires \(k=t+1,\ q=r(t+1)-1\). Then \(|T_i|\le1\), so all \(a_i=1\) by translating individual sets inside the product. The lift is a union of cycles of total order \(rk=q+1\), hence freeness forces one cycle. Its uniform law is sharp and unique by invertibility. \(\square\)

**Individual factors and class numbers.** For a circular base write \(S_i(\rho)=\sum_{g\in A_i}\rho(g)\), \(T_\rho=S_0(\rho)\cdots S_{r-1}(\rho)\), and \(a=\prod_i a_i\). With no loops the formulas, the last for a strong lift at a vertex over \(j\), are
\[
 F_\rho(u)=\det(I-u^r T_\rho),\qquad
 \det L_\rho=\det(aI-T_\rho),\qquad
 \widetilde\kappa_{(j,g)}
    =\frac{a}{k a_j}\prod_{\rho\ne\mathbf1}
                    \det(aI-T_\rho)^{b_\rho}.                         \tag{40a}
\]
Indeed in a block circle with scalar diagonal blocks \(c_i I\) and next blocks \(-z S_i\), divide each row block by \(c_i\). Elimination around the chain leaves \(I-z^r T_\rho/\prod c_i\) at the first site. Restoring the diagonal factors gives \(\det((\prod c_i)I-z^r T_\rho)\) by polynomial continuation. Taking \(c_i=1,z=u\) or \(c_i=a_i,z=1\) proves the two identities. A rooted tree downstairs chooses one arc in every bundle except at the root, proving the last assertion by (7). In particular the poles of a block are all \(r\)-th roots of reciprocals of its nonzero eigenvalues of \(T_\rho\), counted with multiplicity. With loops, replace \(c_iI\) in the adjacency pencil by \(C_i=I-u\sum_{g\ {\rm loop\ at}\ i}\rho(g)\). The same proof gives \(\prod_i\det C_i\) times \(\det(I-u^r C_0^{-1}S_0\cdots C_{r-1}^{-1}S_{r-1})\). The order of these factors inside the determinant matters.

**A family without commutativity or balance.** Use \(G=S_3,\ r=\lfloor q/2\rfloor+1,\ A_0=G\setminus\{1\}\), and \(A_i=\{1\}\) elsewhere. One circuit cannot return and two exceed the cutoff. The lift is strong and prime. An exterior predecessor confines a proper module to one layer, where a matching on at least one side distinguishes vertices. Since \(k>t+1\), slack is strict. When \(q>r\), the largest incoming score \(1+5q\) exceeds \(6r\) (write \(q=2s+\epsilon\) and use \(q>r\)). The special value still passes. For each nontrivial irreducible, \(\sum_{g\in G}\rho(g)=0\) since averaging projects onto invariants. Thus \(T_\rho=-I\) there. Formula (40a) gives
\[
 Z_{\widetilde D}^{-1}=(1-5u^r)(1+u^r)^5,\qquad
 \widetilde\kappa_{(j,g)}=6^4\,5/a_j.                              \tag{40b}
\]
Here the exponent five is the sum of the squares of the nontrivial dimensions. The two pole radii are \(5^{-1/r}\) and \(1\). The short term in the trivial factor cancels in the full product.

**Scope of descent.** Given the quotient and the number of sheets there is no further numerical variation of the game with the other factors. For example, every nontrivial matching cover of a \(q\)-free base satisfying the inequality is strictly slack. Above an arbitrary base the exact requirement is \(v_q(D)\le k\). Equations (32) and (37) are sufficient arithmetic information in their stated classes. They do not assign a game value to an arbitrary list of Artin functions.


## 9. Simultaneous blindness, even with nonabelian twists

### Theorem 9. Equal ranks and all rooted groups, unequal games

For every \(q\ge2\) there are strong prime \(q\)-free graphs \(D,D'\) of order \(h+5,\ h=q+1\), with the following properties.

* Their labeled degree pairs, all rooted Smith factors, and graded Picard groups with rank agree, the last under a specified degree-preserving isomorphism. Both have gonality two and satisfy a genus-two Riemann–Roch formula.
* There is a single identification of their fundamental groups under which all finite-group Artin functions agree, as do the twisted Laplacian determinant polynomials. This includes every abelian twist. All corresponding connected finite covers have matching labeled rooted tree counts.
* Their exact game values are
\[
 v_q(D)=1,\qquad v_q(D')=\frac{h}{h+f_h}<1,\qquad
                   f_j=\frac{1-(-1/q)^j}{h}.                         \tag{41}
\]
Either a single binary question about a marked degree-zero class, or one bit of a marked return, recovers which member is sharp.

**Construction.** Use a core \(0\to1\to\cdots\to h-1\to0\), with all core indices taken modulo \(h\). Add \(u,a,b,x,y\). In addition to the core, both graphs have
\[
 0\to u,\qquad u\to1,2,a,b,\qquad x\to2,3,\qquad y\to1,2.
\]
The remaining exits are
\[
\begin{array}{c|cc}
 &O_a&O_b\\ \hline
 D  &1,2,x&1,3,y\\
 D' &1,x,y&1,2,3 .
\end{array}                                                          \tag{42}
\]
They are strong by passage through the core. Every excursion from \(0\) to a core index \(j\in\{1,2,3\}\) costs at least \(j\) steps, even if \(3\) represents zero. Thus no simple cycle is shorter than \(h\). The labeled degrees agree by inspection.

For primeness a module containing two core vertices contains the entire core. Otherwise an entering core edge has its exterior tail seeing just one core member. Once the core is included, \(u\) is forced by \(0\to u\), then \(a,b\) by \(u\) and then \(x,y\) by their entrances. More explicitly each omitted vertex at each step receives from some but not all of the included set. With just one core vertex, its preceding core tail would have to hit all module members. The only nonsingleton possibility is \(\{1,u\}\), distinguished by \(a\). With no core, the incoming and outgoing incidences to the core distinguish all exterior pairs except \(a,y\) in \(D\), distinguished by \(u\), which cannot be in their module since its own core incidences differ. This proves primeness.

**All twists.** Regard the underlying graph as a one-dimensional complex, allowing formal inverses only when identifying its fundamental group. Contract the two tree edges \(u\to a,u\to b\). The resulting multigraphs are the same, including the six exits now at \(u\) to \(1,1,2,3,x,y\). Match the two exits to \(1\) by their original tails. To see explicitly the marking induced on loops, extend the contracted forest to a spanning tree by the same tree in the common graph. Paths to and from the root along this tree identify each remaining arc with a free generator. Indeed inserting these tree paths expresses every loop as a product of the generators, and collapsing the tree reads precisely that word after free cancellation. Corresponding voltage assignments, up to changes of sheet coordinates, are therefore obtained by giving the two contracted arcs identity voltage and matching the other labels. Tree normalization is possible by choosing the new coordinate recursively along tree edges. It changes each matrix by block diagonal similarity.

In \(I-u_0 A_\rho\), the block on \(a,b\) is the identity, and the only incoming blocks there are both \(-u_0 I\) from \(u\). Eliminating \(a,b\) contributes the sum of the six blocks \(-u_0^2\rho(g_e)\) in the surviving row at \(u\), each at its matched head. No products have been reordered. Thus every \(F_\rho\) agrees. The same elimination in \(zI+L_\rho\) has two equal pivots \((z+3)I\) and the same correction with coefficient \(-1/(z+3)\). The polynomial identity follows first over rational functions and then at every \(z\). This is stronger than an equality of one-variable zetas. The directed edge functions agree by (2).

**All rooted Smith forms.** With unit entries suppressed, the answer for both graphs is
\[
\begin{array}{c|c|c}
 \text{root}&\kappa&\text{factors}\\ \hline
 0&144&6,24\\
 1&210&210\\
 2&270&270\\
 j,\ 3\le j<h&288&6,48\\
 u&36&6,6\\
 a,b&12&2,6\\
 x,y&6&6 .
\end{array}                                                          \tag{43}
\]
Deleting \(u\) gives triangular blocks \(3I_2,2I_2,L(C_h)+e_0e_0^\top\), the last of determinant one by the tree count. Thus \(\kappa_u=36\). The incoming equations give \(\kappa_0=4\kappa_u,\ \kappa_a=\kappa_b=\kappa_u/3,\ \kappa_x=\kappa_y=\kappa_a/2\). At \(1\) the sum is \(144+36+12+12+6=210\), at \(2\) it is \(210+36+12+6+6=270\), and at \(3\), when present as a further index, it is \(270+12+6=288\). The other rows propagate the latter number. The equation at zero follows from the sum of equations. This also proves the claimed tree matching in all common connected covers. For any permutation representation the lifted cofactor vector is proportional to the repeated base vector by local bijectivity, and the derivative of the common Laplacian determinant fixes the proportionality. Connectivity for a common monodromy agrees, since the tree-normalized edge permutations generate the same orbits. In a finite cover of a strong graph, a lifted arc can be followed back by lifting a base return and repeating the resulting closed word through the finite order of its permutation. Thus connected components are strong.

The gcd in (43) is six. The full cokernel of \(L\) is therefore \(\mathbb Z\oplus\mathbb Z/6\), by the maximal-minor calculation and squarefreeness. Omitting a column of \(L\) leaves its column span unchanged since the sum of columns is zero. Deleting row \(i\) then quotients this cokernel by the class of \(e_i\). A two-generator presentation with one relation of coefficient six and one extra relation shows that there are at most two nonunit invariant factors, the first dividing six after padding to two.

For \(p=2,3\), the left nullspace of \(L\bmod p\) has dimension two. The reduced nullity is two if every left nullvector vanishes at the root, and one otherwise, by extending the vector by zero and using the redundant column. To compute it, denote the coordinates by their vertex names, using \(c_j\) on the core. With alternatives in the order \(D,D'\), the equations apart from the redundant zero equation are
\[
\begin{aligned}
 4u&=c_0,\quad 3a=3b=u,\quad 2x=a,\quad 2y=b\ \text{or }a,\\
 c_1&=c_0+u+a+b+y,\qquad
 c_2=c_1+u+(a\ \text{or }b)+x+y,\\
 c_j&=c_2+b+x\qquad(3\le j<h).
\end{aligned}                                                        \tag{44}
\]
Modulo two, \(x,y\) are free and \(c_1=y,\ c_2=x\), with all other coordinates outside \(x,y,1,2\) zero. Modulo three, \(a,b\) are free, \(x=-a,\ y=-b\) or \(-a,\ c_1=a\) or \(b,\ c_2=a-b\), and \(u,c_0,c_j\ (j\ge3)\) vanish. This determines the first padded factor at every root. Division of the order by that factor gives the second in (43).

**Degree and rank.** Use \(0\) as origin. The vertex marks below, in \(\mathbb Z/6\), kill every firing row by direct substitution, and generate the group. Its order is six by (7), so these are faithful coordinates.
\[
\begin{array}{c|ccccc|c}
 &\text{core},u&a&b&x&y& W_1\\ \hline
 D &0&1&5&3&3&\{0,1,3,5\}\\
 D'&0&2&4&3&3&\{0,2,3,4\}.
\end{array}                                                          \tag{45}
\]
Write \(S=W_1\). Both lists satisfy \(S=-S,\ S+S=\mathbb Z/6\), and have trivial translation stabilizer. The latter follows since the complementary pair has difference of order three, whereas a nontrivial translation permuting two elements must have order two. The map \((d,z)\mapsto(d,z+3d)\) from the first graded Picard group to the second is additive and carries every effective set \(dS\) onto the corresponding set because \(S'=S+3\). It preserves rank by subtraction of effective classes. This assertion concerns class loci, without individual marked vertex multiplicities.

Explicitly the rank is \(-1\) in negative degree. In degrees zero and one it is zero on the effective locus and \(-1\) off it. Indeed in degree one no single mark can contain every vertex class. In degree two the rank is one for \(z=0\) and zero otherwise, since \(z-S\subseteq S\) means equality of these sets and forces \(z=0\). Some effective class of degree two always differs from the given one. In degree \(d\ge3\) the rank is \(d-2\). Removing up to \(d-2\) chips leaves degree at least two, and at degree \(d-1\) the removed mark can be arbitrary so the residual degree-one mark can miss \(S\). This proves gonality two and
\[
                       r(d,z)-r(2-d,-z)=d-1                         \tag{46}
\]
by substitution, including the middle degree by \(S=-S\).

**Exact saddle laws.** The uniform dual on the core has load one there and strictly less outside. Any equality law must therefore be supported on the core, where summation and invertibility force uniformity. It works in \(D\) since every exterior row sees at least two core vertices. Row \(a\) in \(D'\) sees only one.

For the exact deficit in \(D'\) use **unnormalized** primal and dual vectors \(w,p\) given by
\[
\begin{array}{c|ccc}
 &0&i\ (1\le i<h)&\text{exterior}\\ \hline
 w&f_h&f_i&0\\
 p&0&f_{h-i}&p_a=f_h,\ \text{all others zero}.
\end{array}                                                          \tag{47}
\]
The recursion \(f_0=0,\ f_j+q f_{j+1}=1\) gives primal score one on every core row except \(0\), which scores \(1+f_h\). Row \(a\) scores \(q f_1=1\). Every other exterior row has two distinct core targets. Among \(f_1,\ldots,f_h\) the strict minimum is \(f_2=(q-1)/q^2\), so two distinct entries sum to more than \(1/q\). All core columns of the dual have load one by the recursion, including column \(1\) through the mass at \(a\). Outside, the only possible positive loads are \(f_h\) and \(qf_h=1-f_{h-1}<1\). Both masses equal \(\sum_{j=1}^h f_j=1+f_h/h\) by the geometric sum. Normalization proves (41). Strict exterior column inequalities and tight rows \(a,1,\ldots,h-1\) determine the primal uniquely by the same recursion.

**Minimal distinction for this pair.** Under (45) the class \([e_a-e_0]\) has order six in \(D\) and order three in \(D'\). Thus the single bit \(3[e_a-e_0]=0\) separates them. There is also a local analytic bit. At \(b\) the return counts through length \(h-1\) vanish, and there is one return of length \(h\) via \(3\) in each graph. At length \(h+1\) only the direct exit \(b\to2\) can work. The exit via \(y\) to \(2\) takes an additional step, and the exit to \(1\) also costs too much. A detour through a further circuit is longer still. Consequently
\[
               (A_D^{h+1})_{bb}=0,\qquad (A_{D'}^{h+1})_{bb}=1.      \tag{48}
\]
This is the first distinguishing coefficient at \(b\) of the diagonal resolvent, equivalently of the ratio of the vertex-deleted to the full determinant. Zero additional bits cannot separate equal data, and one suffices on this pair. This is a minimality statement for the two examples only. In particular the examples obstruct detection of equality, without furnishing a violation of the weak inequality. \(\square\)


## 10. Exact finite verification and open questions

The arguments in §§1–9 are uniform proofs for integer \(q\ge2\). The computations below are independent finite checks. They do not establish a limit, an identity at untested parameters or the universal CH inequality. The standalone [verification script](verify_astra_datg54.py) uses the Python standard library, integer matrices, finite groups and fields, rational intervals and fractions. Bareiss divisions and Newton trace divisions are checked for zero remainder. The Smith calculation uses integer row and column operations with the divisibility test on the remaining block. No floating-point approximation is used.

| Subject | Finite calculations |
|---|---|
| Artin representations and primes | At \(q=2,3,5\), use \(I(2q+1,2)\), giving the two arcs entering zero a transposition and a three-cycle in \(S_3\). Check both operator polynomials in all irreducibles, the six-sheet polynomial, both characters induced from a subgroup of order two, the special values, tree norm and fiber averages. Compare class traces with primitive necklaces through length \(q+5\), removing powers by their actual class. Three further cyclic covers test the period restriction. |
| Intervals | For \(q\in\{2,3,5,7\}\), \(1\le d\le5\), check 20 zeta and class-number products, shifted determinants and Smith presentations. At every \(d\ge2\) compare the squared moduli by disjoint rational bounds at the maximum and check the non-Ramanujan inequality independently on the sum-zero Gram matrix. |
| Towers | For \(p=2,3,5\) check the carry symbol (16a), winding double covers, conductor norms and individual valuations on 208 interval levels, with observed slopes from zero through four. Compare with full reduced Smith forms through order 45. Check 60 petal levels at \(q=2,5,7,\ p=2,3,\ b=p\) by norms, using the full rooted presentations at the first levels. |
| Ranks and substitution | Four two-step intervals of gonality three and eight one-sided covers test degree-one marks, gonality and reflection where asserted. At \(q=2,3,5\) substitute three doubletons, with one internal arc in the first cell, and singletons elsewhere on the \((q+1)\)-circle. Compare the two twisted determinants at \(2|X|+1\) arguments, all tree cofactors, the integral border, and the length formula against effective-set subtraction on every class through degree \(\max\ell+3\). |
| Picard and tree criteria | At \(q=2,3,5,8\) check the cubic construction, projection of firing rows, residual selector relations, representative counts, support, loads, primeness and both failed comparison laws. The two smaller instances also use direct full root determinants and residual Smith forms. At \(q=2,3,5,8,11\) check (30) and both equality outcomes on a circle with one extra vertex. |
| Cyclic bundles | Exhaust 9,182 ordered nonempty mask pairs in \(S_3\) and cyclic groups of orders two through six, including the extremal pair, common stabilizer and 1,696 admissible positive power cutoffs. Solve 100 distinct two-cell games by rational saddle laws. Check five irregular prime \(S_3\) lifts including (40b), thirteen sharp circle presentations, four prime examples with a loop downstairs including the inflated standard twist, and four sharp examples with zero deficits. |
| Blindness | At \(q=2,3,5,8,11\) check all rooted Smith forms, both exact saddles, the rank tables and reflection, and the marked return. Compare noncommuting standard \(S_3\) adjacency and Laplacian twists and check the rooted norm at every vertex of connected sign double covers. The joint assertion over **all** finite representations follows from the symbolic elimination in §9. |

For the rational pole comparison, the sequence \(U_0=1,\ U_1=t,\ U_j=tU_{j-1}-U_{j-2}\) at \(t=2\cos\alpha\) is \(\sin((j+1)\alpha)/\sin\alpha\) by the addition law. Ignoring zeros, the variations up to \(U_{n-1}\) count multiples of \(\pi\) strictly between zero and \(n\alpha\). Thus bisection at the second change isolates \(2\cos(2\pi/n)\) inside \([-2,2]\). Starting instead with \(2,t\) in the same recurrence gives \(2\cos(j\alpha)\). Rational interval multiplication now bounds \(d+2\sum_{s=1}^{d-1}(d-s)\cos(2\pi js/n)=|f_d(\zeta^j)|^2\). The proof of (10) is independent of the bisection.

**Measured run.** The requested command used 3.01 seconds of wall time and 20,996 KiB maximum resident memory. Exit status was **0** with **zero warnings** under warnings-as-errors. A subsequent search of this directory found **zero** Python cache directories or bytecode files.

~~~bash
/usr/bin/time -v env OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg54_directed_arithmetic_geometry_artin_l_jacobians_allq/verify_astra_datg54.py
~~~

### Open problems

1. **Branching quotients.** For regular voltage covers of a strongly connected multibase with several overlapping directed circles, find conditions on the Artin factors that force the simultaneous score inequalities to have no solution above the sheet number. Applying (38) around individual circles leaves the problem of paying for several outgoing bundles at one vertex.
2. **Internal voltages.** Can the freeness congruence (4) force weighted CH on every circular base with arbitrary loop sets? Theorem 7 gives a sufficient product comparison. Failure of that comparison would still leave the unequal-diagonal game to analyze.
3. **Class numbers and rank.** Determine the least possible rooted tree count when all \(q+1\) row sets have a pair of intersecting successor sets. For strong graphs on at least two vertices Theorem 6 gives the lower bound four. More generally, can the geometry of the effective loci guarantee a class passing (25), or a useful mixture of classes, without computing an entire linear system?
4. **Marked recovery.** Determine how many marked differences, or how many vertex-deleted Artin series, suffice to decide equality on strong prime graphs of bounded Picard exponent. The one bit of §9 suffices for those two graphs. The unmarked data there include every finite monodromy and every divisor rank.
5. **Integral growth beyond intervals.** Characterize the cyclic voltage symbols for which the individual Sylow factors eventually split into a fixed number of linearly growing exponents and a family of bounded exponents with computable multiplicities. The order law (13) alone does not determine this decomposition.

The weighted certificates apply under their stated arithmetic or covering hypotheses. **Unrestricted all-\(q\) Caccetta–Häggkvist remains open.**

