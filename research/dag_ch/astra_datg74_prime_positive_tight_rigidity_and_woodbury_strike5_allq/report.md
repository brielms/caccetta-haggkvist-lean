# Positive tightness, arc prices and spectral certificates for directed girth

**Pure DATG · Pillar 74 · Fifth all-cutoff investigation**

## Abstract

We give restrictions on positive equality in free digraphs, including rigidity for cyclic interval orders, restrictions on two weight levels and obstructions to extending a tight interval. General prime irregular existence above the tournament endpoint remains open. The finite searches cover specified perturbations of the tight interval.

At a least-order, least-arc weighted failure the counting threshold for minimum degree can be attained only with exactly one excess arc. That case forces a prime irregular positive tight graph at the same cutoff. In either orientation the excess of the failure above its minimum degree admits **no fractional cover of cost at most the counting deficit** by common heads. We give local inverse bounds, a simultaneous dispersion calculation, exact signed arc tests and stronger restrictions when all inverse diagonal entries vanish. In particular the latter case has minimum semidegree at least three and every one-vertex deletion is saturated. At least \(g-\gcd(g,2)\) deletions would yield smaller prime factors with unequal laws, where \(g=q+1\).

Two certificates use deletion laws in different ways. In a subcritical principal block one may eliminate the overload of a given row by subtraction when the resulting row is nonzero, nonnegative and passes the remaining columns. For general shores one may distribute slack by target and test all independent choices of a bottleneck target. Examples distinguish fixed menus, genuinely overloaded roots and unrestricted tests. We do not obtain unrestricted Caccetta–Häggkvist.

## 1. Conventions and reductions

The two starting points are [Pillar 60, §§4–7 and 9](../astra_datg60_grand_50pillar_synthesis_and_allq_strike3/report.md) and [Pillar 70, §§2–8 and 10](../astra_datg70_deletion_loss_eta_and_simplex_strike4_allq/report.md). We use standard finite-dimensional linear algebra, separation and compactness. The graph and game implications needed here are given explicitly.

Graphs are finite, nonempty, loopless and simple. The integer \(q\ge2\) is fixed, \(g=q+1\), and free means no directed cycle of length at most \(q\). This excludes positive closed walks of those lengths by taking a shortest closed subwalk. In particular opposite arcs are forbidden. Use tail rows, \(O_i,I_i\) for successors and predecessors, \(d_i^+,d_i^-\) for their sizes, \(n=|V|,\ e=|E|\), \(J=\mathbf1\mathbf1^\top\) and column laws (probability vectors). Write \(x(S)=\sum_{i\in S}x_i\). Set
\[
 M=I+qA,\quad N=M-J,\quad
 v=\max_{w\in\Delta_V}\min_i(Mw)_i
 =\min_{p\in\Delta_V}\max_j(M^\top p)_j,\quad \varepsilon=v-1 .
 \tag{1.1}
\]
Indeed separate the convex hull of the columns from the open orthant strictly above the first optimum. Its separating normal toward the orthant is nonnegative by unboundedness and normalizes to a row law. Pairing proves the reverse inequality. Thus passage \(v\le1\) is certified by a nonzero \(u\ge0\) with \(u^\top N\le0\). Failure means \(Nx>0\) for some \(x\ge0\). A positive tight pair consists of positive probabilities with \(Mw=M^\top p=\mathbf1\). Positivity forces every optimum to bind against its opponent, so both laws are unique by \(M\equiv I\bmod q\). The same invertibility holds on induced graphs. Primality excludes a proper nonsingleton module, a set whose vertices have identical incidence in both directions with every outsider. Normality means \(AA^\top=A^\top A\).

Weighted passage on every free graph implies \(q\min_i d_i^+\le n-1\) by uniform play. Conversely a strict witness can be perturbed to positive rational entries and cleared to give \(Ma\ge(a(V)+1)\mathbf1\) for positive integral \(a\). Substitute at \(i\) a cycle of order \(qLa_i+1\) with all forward steps through \(La_i\), and make all joins along old arcs complete. Short walks cannot wrap internally or project to a positive short base return. The order is \(qLa(V)+n\) and each outdegree is at least \(L(a(V)+1)\), violating the counting bound when \(qL>n\).

### 1.1. Minimality

At an induced-minimal failure every strict witness has full support, by restriction. If \(Nz\ge0\) and \(z\) has a negative coordinate, adding a nonnegative multiple of \(z\) to a strict witness up to its first zero contradicts full support. Testing both signs of a null vector and then inverse columns proves
\[
 T=N^{-1}\ge0,\quad T_{ij}>0\ (i\ne j),\qquad
 X=T\mathbf1,\quad Y=T^\top\mathbf1,\quad
 B=\mathbf1^\top X=1/\varepsilon,\quad w=X/B,\quad p=Y/B .
 \tag{1.2}
\]
For the off-diagonal assertion use
\(\operatorname{adj}N\equiv(1-n)I+J,\ \det N\equiv1-n\bmod q\),
by taking cofactors of \(I-J\) (multiply the proposed adjugate by \(I-J\) over the rationals). The identities \(NX=N^\top Y=\mathbf1\) give positive saddle laws at \(1+1/B\). A terminal strong component would inherit strictness on restriction, so the graph is strong. Reversal preserves induced minimality since a smaller reverse failure could first be reduced to an induced-minimal one, then transposed back by (1.2). At \(q=2\), orientation gives \(x^\top Mx\le(\mathbf1^\top x)^2\) for nonnegative \(x\), so failure requires \(q>2\).

A **minimum** below first minimizes order among all free failures at this cutoff and then arc count. Reversal preserves both minima. At minimum order alone every safe supergraph is still a failure. Its two open neighborhood families are antichains. Indeed if \(O_i\subseteq O_j\) with \(i\ne j\), one can insert \(j\to i\) if absent, since a short return from \(i\) to \(j\) would close by changing its first tail to \(j\). Then row \(j\) beats \(i\) strictly at the positive equalizer, a contradiction. Transpose for the incoming claim. For \(x\ne y,\ x\not\to y\), some \(z\in O_x\setminus O_y\) must have distance to \(y\) at most \(q-1\). Otherwise all missing arcs from \(y\) to \(O_x\) can be added at once, creating an inclusion, since a simple cycle uses just one exit at \(y\). This proves diameter \(q\), since an arc requires return distance at least \(q\).

### 1.2. Shores and what the spectral alternative decides

For nonempty proper \(S\) use
\(\mathcal P_S=\{u\in\Delta_S:M_S^\top u\le\mathbf1\}\), extending by zero. For \(C_i=V\setminus\{i\}\) and \(u^i\in\mathcal P_{C_i}\), write
\[
 (u^i)^\top N=t_i e_i^\top-Z_{i:},\quad Z_{ii}=0,\quad Z\ge0,\quad
 t_i=q u^i(I_i)-1,\quad
 \eta_i(u^i)=q-1-t_i+Z_{i:}\mathbf1=n-2+q-q(d^+)^\top u^i .
 \tag{1.3}
\]
Write \(\eta_i=\max\eta_i(u^i)\) on a nonempty polytope. Pairing with \(w\) at a positive saddle gives \(t_i w_i=\varepsilon+Z_{i:}w\). At \(v\ge1\) we have \(t_i>0\), since equality at zero would give a global dual omitting \(i\). At a minimizing \(w_i=m\),
\[
 q-1-\eta_i=\varepsilon/m+
 \min_{u^i}\sum_j Z_{ij}(w_j-m)/m .
 \tag{1.4}
\]
This proves the unique-minimum obstruction of Pillar 70. At positive equality a tied minimum works exactly if a law has slack only on the minimum level. The question in Pillar 60, §9 asks for success **in at least one orientation**, with the two antichains, diameter \(q\) and hereditary proper passage. A nonconstant law alone would not disprove it.

Write \(U\) for the rows \((u^i)^\top\), \(D_t=\operatorname{diag}(t_i)\) and \(R=D_t^{-1}Z\) on overloaded rows \(t_i>0\). On a nonempty set \(F\) of such roots, put \(R_F=R[F,F]\). A convex mixture of these laws passes exactly if \(\rho(R_F)\ge1\). Indeed the active residual is \(D_t(I-R_F)\) and all exterior loads already pass. Below one the inverse series is nonnegative, precluding a nonzero nonnegative mixture with nonpositive residual. Otherwise a nonnegative left Perron vector divided coordinatewise by \(t_i\) gives the mixture after normalization. For completeness a nonnegative square matrix has such a vector at its spectral radius by adding a positive constant to every entry, normalizing transpose multiplication on the simplex and applying Brouwer's fixed point theorem. The fixed vector is positive, and comparison in the maximum norm scaled by it bounds every eigenvalue modulus by its eigenvalue. Pass to a convergent subsequence as the perturbation vanishes, using continuity of polynomial roots. For radius below one the power series converges by Jordan form.

For all roots together a nonoverloaded law already passes. Otherwise \(\rho(R)<1\) gives
\[
 T=(I-R)^{-1}D_t^{-1}U,\qquad NT=TN=I,\quad T\mathbf1>0 ,
 \tag{1.5}
\]
by \(UN=D_t(I-R)\), proving strict failure. Conversely at failure with all deletion laws available, a strict witness \(x\) satisfies \(x>Rx\) by averaging the strict inequalities, so the scaled maximum norm gives radius below one. In particular a strict separation from unrestricted Pillar 70, Theorem 3 **including its easy alternative**, on this domain would be impossible.

For the comparisons we also recall the hitting test of Pillar 70, Theorem 4. If no set of at most the row rank \(d\) of the listed laws meets every positive residual support, a convex mixture passes. To see this, at each column take the convex hull of laws with nonpositive residual there. Every \(d\) or fewer hulls share a listed point, and the affine dimension is at most \(d-1\) by normalization. If a minimal subfamily with empty intersection had more than \(d\) members, choose a point in all but the omitted member for each omission. These points are affinely dependent. Splitting a dependence by signs gives equal convex combinations on disjoint index sets. Each hull contains one of the combinations, a contradiction. A common point passes all columns. This proves the comparison criterion without assuming necessity.

## 2. Positive equality above the tournament endpoint

### 2.1. The search domain

For a positive tight pair, summing the adjugate solution for \(M^{-1}\mathbf1\) gives \(n\equiv1\pmod q\), since every numerator and the denominator are one modulo \(q\). On \(n=q d+1\) write \(I(n,d)\) for the cyclic interval with steps \(1,\ldots,d\). Before drawing structural conclusions we searched the following neighborhood of these intervals. Remove one or two distinct arcs, requiring at least one tail at zero, then add one or two distinct original nonarcs. Any deletion pattern of that size rotates to an allowed one. We count labeled results with this convention, without identifying rotations. Test freeness by reachability and solve \(Mw=\mathbf1\) exactly, testing positivity and mass one. The table counts free trials.

| \(q\) | \(d=2\) | \(d=3\) | \(d=4\) | Positive probability solutions over the three columns |
|---|---:|---:|---:|---:|
| 3 | 185 | 320 | 519 | 0 |
| 4 | 429 | 722 | 1185 | 0 |
| 5 | 819 | 1400 | 2305 | 0 |

In all 7,884 trials the column test alone suffices for rejection. No inference about unsearched orders or arbitrary perturbations is needed in the following proofs.

### 2.2. An interval with one arc missing

**Theorem 2.1.** For \(q\ge3\), a free graph on the same labeled circle that omits exactly one arc of \(I(qd+1,d)\), with *any number* of other arcs inserted, has no positive tight pair. For a second statement valid already at \(q\ge2\), let a free host on more than one vertex have every row an initial forward interval in a common cyclic order, with lengths allowed to vary. If a **spanning** subgraph is positive tight, the host and the subgraph coincide and are a regular interval.

**Proof.** First prove the last assertion for \(q\ge2\), using the last-exit argument of [Pillar 56](../astra_datg56_directed_coarse_hyperbolic_cat0_helly_allq/report.md). The positive tight column law of the subgraph gives scores at least one in the host, so there is no sink. Let \(f\) choose each host row's last exit and take a periodic orbit. From each orbit point \(x\), the next \(q\) open intervals on this walk are disjoint and miss \(x\). A first completion of a turn in at most \(q\) steps would allow shortening the last step to \(x\), against freeness. Thus their total mass is at most \(1-w_x\). Summing around the orbit counts each row's open mass \(q\) times. The score inequalities give the opposite bound on the sum. Hence every window has equality. Positivity forces coverage of all points other than the start, so \(f^q(x)=x-1\) on the orbit. Closure under the predecessor gives the whole circle. Now \(f\) commutes with this shift, so the interval lengths are constant, and their sum over \(q\) steps is \(n-1\). Every row binds, so no arc can be missing by positivity.

For \(d=1\), every row has an exit since \(w_i<1\), whence some directed cycle exists and must span. An extra chord would close a shorter cycle. A spanning cycle retaining all but one arc of another has the same closing arc.

Let \(d\ge2\). For a new chord let \(L\) be its forward return distance along unit steps, so \(1\le L\le(q-1)d\). If \(2\le L<(q-1)d\), there are two arc-disjoint old returns of length at most \(q-1\). For \(L\le d\) use the direct step and the steps \(1,L-1\). For \(L=kd+r>d\) with \(1\le r<d\) use \(k\) steps of size \(d\) and one of size \(r\), putting the latter first or last. Their interior vertices have different residues modulo \(d\) in coordinates along the return segment. For \(L=kd>d\), use \(k\) steps of size \(d\), or the list \(1,d,\ldots,d,d-1\) with \(k-1\) middle steps of size \(d\), of length \(k+1\le q-1\). The same residue argument applies. One deletion cannot break both returns.

Thus a chord either reverses a deleted unit arc or has step \(d+1\), the latter requiring a deleted step of size \(d\) along its all-\(d\) return. In the reversal case write the deleted arc as \(0\to1\) by rotation. No other insertion is possible. Row 1 then contains 0 and all the remaining targets of 0, giving a strictly larger score for every positive law. If the deletion is of size \(d\), all rows except the damaged one remain initial segments. The damaged tail cannot add a \(d+1\) step since the old return of that chord ends at this tail and never leaves it. Thus this row too is an initial segment. With zero insertions and any deleted step, use the original interval as host. The first assertion follows. \(\square\)

### 2.3. A degree grid for two weights

**Theorem 2.2.** Suppose the column law of a positive tight pair has exactly two primitive entries \(b<a\), meaning that the probability vector is the normalization of those integer entries with \(\gcd(a,b)=1\). Let \(L,H\) be the low and high classes of sizes \(l,h\). Write \(n=qd+1\). Then \(a=b+qt\) for an integer \(t\ge1\), and
\[
 \begin{aligned}
 d_i^+&=d+t s_i,\\
 b s_i&=h-[i\in H]-q|O_i\cap H|,\\
 a s_i&=q|O_i\cap L|-l+[i\in L],\qquad s_i\in\mathbb Z,\\
 h&\ge b,\qquad l\ge a\ge q+1,\qquad
 2t\le\Delta^+-\delta^+\le t(\lfloor h/b\rfloor+\lfloor l/a\rfloor).
 \end{aligned}                                                     \tag{2.1}
\]
In particular two weights cannot give a unique minimum. The transpose statement applies to a two-valued row law independently.

Suppose the two class subgraphs pass weighted CH and \(\Delta^+-\delta^+<qt\). Then there are fixed counts of exits to each class within each class. On \(H,L\) the integers \(s_i\) respectively equal \(C,-D\), with
\[
 C,D>0,\quad C+D<q,\quad
 h\ge Cb+1,\quad l\ge Da+1,\quad
 q\mid 1+(C+D)b,\qquad p(H)=D/(C+D).                             \tag{2.2}
\]
If \(p=w\), there is in addition an integer
\[
 k=hC/b=lD/a>\max(C^2,D^2),\qquad q\mid k+CD.                   \tag{2.3}
\]
In particular \(h/b,l/a\ge2\), both are strictly above \(\sqrt{q/2}\), and at spread \(2t\) both are at least \(q-1\).

**Proof.** Clearing the column equation makes all entries congruent modulo \(q\), hence both are units modulo \(q\). Expanding the equation about the constant \(b\) gives \(b(d_i^+-d)=t(h-[i\in H]-q|O_i\cap H|)\). Since \(\gcd(t,b)=1\), define \(s_i=(d_i^+-d)/t\in\mathbb Z\). Expanding about \(a\) gives the other identity. The row equation gives \(\sum p_i d_i^+=d\). Constant degree would force a uniform column equalizer by invertibility, so both signs of \(s_i\) occur. Equation (2.1) follows by bounding each positive \(s_i\) by \(h/b\) and each negative magnitude by \(l/a\).

Within each class the \(s_i\) are congruent modulo \(q\) by the second line of (2.1), so the strict spread condition makes both classes constant. A negative high-class value would give internal outdegree above \((h-1)/q\) everywhere in that class, contradicting passage on uniform input. A positive low-class value is excluded by the third line in the same way, using \((l-1)/q\). Both signs occur, giving the stated arrangement. Integrality of \((h-1-Cb)/q\) and \((h+Db)/q\) gives the divisibility, and averaging \(s_i\) against \(p\) gives its asserted mass. The nonnegative internal degrees give the size bounds.

For \(p=w\) the mass identity says \(ahC=blD\), making \(k\) integral by coprimality, with its strict bound from (2.2). Since \(h\equiv-Db\pmod q\), the relation \(kb=hC\) gives the other divisibility. Thus \(2k>k+CD\ge q\). Both ratios \(k/C,k/D\) exceed \(\sqrt k\), and \(k/C\ge C+1/C\ge2\), with \(k/D\ge D+1/D\ge2\) as well. At spread \(2t\) we have \(C=D=1\), so \(k\ge q-1\). \(\square\)

**Realization of the narrow-spread regime.** For every \(q\ge3\), put \(m=q-1\), take positive \(C+D=m\), and color the positions of \(I(m^2,m-1)\) periodically with period \(m\), using \(D\) high and \(C\) low positions per period. Replace each high position by a singleton and each low position by \(I(a,t)\) for \(a=qt+1\), with complete joins on the original arcs. A closed walk crossing blocks projects after suppression of internal steps to a closed walk of positive length. Neither interval permits a return through length \(q\), by its total advance. Give each position equal mass, uniformly inside, in both laws. Each internal score equals its position mass, and each outer row and column has \(m-1\) neighbors, so both laws equalize. This gives \(b=1, h=mD,l=mCa\). Each outer row sees every other residue modulo \(m\) exactly once, giving \(s_H=C,s_L=-D\) by (2.1). Thus spread \((q-1)t\) is attained and \(k=(q-1)CD\). These are decomposable models. In particular they do not resolve prime existence.

### 2.4. Arbitrarily many added vertices

**Theorem 2.3.** Let \(U=I(l,d)\), \(l=qd+1\), be an induced interval of a positive tight free graph, with \(d\ge1\), and let the remaining nonempty set be \(F\). Assume the column law in primitive integer units is \(b\) on \(U\), \(a\) on \(F\), and the row law in its own primitive units is \(B\) on \(U\), \(A_0\) on \(F\). Either law may be constant. Write \(X_v=O_v\cap U,Y_v=I_v\cap U\) for \(v\in F\).

Then \(|F|=qk\) for an integer \(k\), every old vertex sends to and receives from exactly \(k\) new vertices, and \(e(F)=qk^2-k\). For each of the two nonconstant laws the corresponding degree spread is at least the absolute difference of its two primitive entries.

For \(q\ge3\) there is the following alternative.

* If every \(X_v,Y_v\) is nonempty, then \(\gcd(a,A_0)\mid q-2\). At least \(2k\) vertices have \(|X_v|+|Y_v|=2d+1\). At each of these vertices \(X_v\) is a cyclic interval and \(Y_v\) is exactly the complement of \(X_v+\{0,\ldots,(q-2)d\}\).
* If any \(X_v\) is empty, then \(a\mid l\) and all \(|X_u|\) are multiples of \(a\). An empty \(Y_v\) gives \(A_0\mid l\) and divisibility of all \(|Y_u|\) by \(A_0\).

In particular, suppose the two laws agree and \(a>b\). In a **prime** example, \(a\ge q+1\) must be a proper divisor of \(l\). With \(u=l/a\), write \(r\) for the positive residue of \(2u\) modulo \(q\). The number \(z\) of new vertices with at least one empty old incidence satisfies
\[
 z\ \ge\ \left\lceil\frac{qk r}{(q-2)u+r}\right\rceil .           \tag{2.4}
\]
This rules out, for instance, every prime old order for that common heavy extension, with no bound on \(k\).

**Proof.** The order congruence gives \(|F|=qk\). The old equations subtract the internal score \(lb\) or \(lB\), giving the two cross counts. Thus \(\sum_{v\in F}|X_v|=\sum_{v\in F}|Y_v|=lk\). The new equations give
\[
 \begin{aligned}
 b(q|X_v|-l)&=a(qk-1-q d_F^+(v)),\\
 B(q|Y_v|-l)&=A_0(qk-1-q d_F^-(v)).
 \end{aligned}                                                     \tag{2.5}
\]
Summing proves the arc count. With \(s_v=(q|X_v|-l)/a\), coprimality gives \(s_v\in\mathbb Z\) and \(b s_v\equiv -1\pmod q\). The \(s_v\) sum to zero and none vanishes, so their range is at least \(q\). The difference \(d_v^+-(d+k)=(a-b)s_v/q\) proves the spread assertion. Using \((q|Y_v|-l)/A_0\) gives \(d_v^--(d+k)=(A_0-B)(q|Y_v|-l)/(qA_0)\) and the same range argument. Empty-set assertions follow from (2.5) and \(\gcd(a,q)=\gcd(A_0,q)=1\).

When both incidences are nonempty, the set \(X_v+\{0,\ldots,(q-2)d\}\) misses \(Y_v\), since every such advance is realizable in at most \(q-2\) old steps. Each addition of \(\{0,1\}\) to a nonempty proper set increases its size by its number of cyclic runs. Thus \(|X_v|+|Y_v|\le 2d+1\). Equality forces one run already at the first step and complete coverage by the expansion and \(Y_v\). If all vertices have both incidences, the sum of \(|X_v|+|Y_v|-2d\) is \(2k\), forcing the claimed number of equalities. At equality \((q|X_v|-l)+(q|Y_v|-l)=q-2\). This gives the divisibility.

With a common heavier new weight, \(a\ge q+1\) contradicts that divisibility, so some incidence is empty. Both families then have cardinalities divisible by \(a\) using (2.5). If \(a=l\), every old incidence is empty or full, making \(U\) a proper nonsingleton module. In the prime case put \(x_v=|X_v|/a,y_v=|Y_v|/a\). Now \(q(x_v+y_v)-2u\) sums to zero. When both incidences are present it is at most \((q-2)/a<1\), so it is nonpositive and at most \(-r\) by congruence. Here \(\gcd(u,q)=1\) and \(q>2\) guarantee \(r\ne0\). At each other vertex the expression is at most \((q-2)u\) because \(x_v+y_v\le u\). Summing gives (2.4). \(\square\)

The divisibility exception has a genuine nonprime boundary. Keep the old interval as one position of an outer \(I(qk+1,k)\), leaving all other positions single. Equal position masses and uniform old masses give \(a=l,b=1\) in both laws. The walk projection and equalization calculation of §2.3 apply with outer degree \(k\) and internal degree \(d\). Exactly \(2k\) new vertices see the old block on one side, and the rest miss both sides. All \(qk\) have at least one empty incidence.

These restrictions concern specified classes. In particular a nonuniform positive law need not have a unique minimum, and an obstruction in one orientation does not defeat the existential choice of orientation in [Pillar 60, §9, question 3](../astra_datg60_grand_50pillar_synthesis_and_allq_strike3/report.md).

### 2.5. Exact minimum losses on the equality models

In both decomposable constructions of §§2.3–2.4, **every** minimum leaf \(i\) has \(\eta_i=q-1\) in both orientations. Indeed the minima are precisely the vertices in the nonsingleton slots. On deleting \(i\) from its interval, a sink gives a point dual. Otherwise follow the last surviving exit in cyclic order and put equal masses on a periodic orbit. For each starting point of the orbit the successor sets of the next \(q\) tails are disjoint and miss that point, by their successive forward intervals of total advance at most \(q t\) in an interval of size \(qt+1\) and step bound \(t\). Hence at any surviving target, summing the indicators of coverage over starting points gives \(q\) times its number of arriving orbit tails, bounded by the orbit length less its own orbit indicator. This is exactly the dual bound. Reversal uses the reverse cyclic order.

Replace the old conditional row law in this slot by the orbit or sink law with unchanged slot mass. All loads outside the slot stay one by the complete joins. Inside, the residual is the internal centered residual times the slot mass. Thus the only possible slacks lie at minimum leaves. Formula (1.4) gives the exact optimum and shows why these nonuniform models still pass the minimum test.

## 3. Local inverse bounds at a minimum

From here through §6 assume a minimum unless a weaker hypothesis is stated. Every arc \(i\to j\) costs \(qT_{ji}\ge1\). Otherwise \(N-qe_i e_j^\top\) has inverse \(T+qT_{:i}T_{j:}/(1-qT_{ji})\ge0\) by multiplication, and applying it to \(\mathbf1\) contradicts arc minimality. Put
\[
 s_{ij}=qT_{ji}-1\quad(i\to j),\qquad
 H_i^+=T_{ii}+\sum_{j\in O_i}s_{ij},\quad
 H_i^-=T_{ii}+\sum_{k\in I_i}s_{ki}.
\]
The diagonals of \(NT,TN\) give respectively
\[
 Y_i=d_i^+-1+H_i^+,\quad X_i=d_i^--1+H_i^-,\quad
 B=e-n+\operatorname{tr}T+\sum_{i\to j}s_{ij}.
 \tag{3.1}
\]
The strict pointwise floors also occur in [Pillar 71, (34)](../astra_datg71_two_cell_bipartite_and_low_color_quotient_ch_allq/report.md). The following residues give simultaneous arithmetic refinements. Let \(L=|\det N|,\ \sigma=\operatorname{sgn}\det N\), and use least nonnegative residues. Put
\[
 c=[\sigma]_q/L,\qquad a=[\sigma(2-n)]_q/L,\qquad b=[q\sigma-L]_{q^2}/L .
 \tag{3.2}
\]
Off-diagonal entries are at least \(c\), diagonals at least \(a\), and every \(s_{ij}\ge b\). Indeed \(LT=\sigma\operatorname{adj}N\), and multiplying the off-diagonal congruence by \(q\) raises the modulus to \(q^2\). Thus
\[
 \operatorname{tr}T\ge na,\quad \sum s_{ij}\ge eb,\quad
 H_i^\pm\ge a+b d_i^\pm>0,\qquad B\ge e-n+na+eb .
 \tag{3.3}
\]
For strictness, \(a=0\) requires \(n\equiv2\bmod q\) and \(b=0\) requires \(q\mid L\), hence \(n\equiv1\bmod q\). More precisely \(b=0\) requires \(e-(n-1)/q\equiv1\bmod q\), since \(\det N\equiv1-n+qe\bmod q^2\) by expanding at \(I-J\) to first order. Replacing \(L\) in the denominators by \(n!(q-1)^n\) gives weaker bounds by the permutation expansion.

### 3.1. Two-step counts and overlap

Set \(P_i^+=\sum_{j\in O_i}d_j^-\), counting two-step walks from \(i\) with the second arc traversed backwards, and \(P_i^-=\sum_{j\in I_i}d_j^+\). Substitution in \(M X=M^\top Y=(B+1)\mathbf1\) gives
\[
 \begin{aligned}
 B+2&=d_i^-+q(P_i^+-d_i^+)+H_i^-+qH^-(O_i),\\
 B+2&=d_i^++q(P_i^--d_i^-)+H_i^++qH^+(I_i).
 \end{aligned} \tag{3.4}
\]
Both give strict lower bounds on \(B+2\) after dropping the last two terms. Writing \(\delta^\pm,\Delta^\pm\) for minimum and maximum degrees and \(l_\pm=\delta^\pm-1+a+b\delta^\pm>0\), we have
\[
 \Delta^+\le (B+1-l_-)/(q l_-),\qquad
 \Delta^-\le (B+1-l_+)/(q l_+),\qquad
 q(1+b)P_i^+\le B+1-X_i+q(1-a)d_i^+ .
 \tag{3.5}
\]
Use \(X_i\ge l_-,Y_i\ge l_+\) in the equalizations for the first two bounds, then (3.3) inside the successor sum for the third. For \(m_{ik}=(A^2)_{ik}\), summing scores over \(O_i\) and eliminating \(X(O_i)\) gives
\[
 q^2\sum_k m_{ik}(d_k^--1+a+b d_k^-)
 \le (q d_i^+-1)(B+1)+X_i .
 \tag{3.6}
\]
The exact left side uses \(X_k\). All \(m_{ik}\) vanish for \(k=i\) and for \(k\in I_i\) since a failure has \(q>2\). With \(S_i=(\bigcup_{j\in O_i}O_j)\setminus O_i\) and \(h_i=\max_{k\in S_i}m_{ik}\), there is a distinct-head bound
\[
 q^2 h_i X(S_i)\ge (q d_i^+-1)(B+1)+X_i-q^2\sum_{k\in O_i}m_{ik}X_k .
 \tag{3.7}
\]
Separate the two kinds of endpoint in the exact identity. Strength ensures \(S_i\ne\varnothing\) since \(O_i\) has no exit to \(i\). Reversal exchanges \(+,-\), \(X,Y\), \(A,A^\top\) and leaves all hypotheses unchanged.

For \(i\ne k\) the off-diagonal equation \(T_{ik}+qT(O_i,k)=Y_k\), with \(T(S,k)=\sum_{j\in S}T_{jk}\), gives
\[
 T_{ik}+qT(O_i\setminus O_k,k)
 =|O_k\setminus O_i|-1+T_{kk}+\sum_{j\in O_k\setminus O_i}s_{kj}.
 \tag{3.8}
\]
Subtract the common heads from (3.1). For \(r_{ik}=|O_i\setminus O_k|\) and \(h_{ik}=[k\in O_i]\), the right side is at least
\(c+q((r_{ik}-h_{ik})c+h_{ik}a)\).
Only omitted arcs contribute to the sum. For nonnegative prices on comparison rows \(i\ne k\) with \(\sum_{i:j\notin O_i}\lambda_i\le1\) for each \(j\in O_k\),
\[
 \sum_{j\in O_k}s_{kj}\ge
 \sum_{i\ne k}\lambda_i
 [c+q((r_{ik}-h_{ik})c+h_{ik}a)-|O_k\setminus O_i|+1-T_{kk}]_+ .
 \tag{3.9}
\]
Here \([x]_+=\max(x,0)\). Multiply individual nonnegative demands by prices, sum and use the capacities. This prevents charging one expensive omitted arc many times.

## 4. Degree excess, fractional covers and dispersion

**Theorem 4.1.** Use either orientation, writing
\[
 d=d^+,\quad \delta=\min d,\quad r=n-1-q\delta,\quad
 z_i=d_i-\delta,\quad E=\sum z_i,\quad D=\max z_i,\quad H=\{i:z_i>0\}.
\]
Then
\[
 \begin{gathered}
 r\ge0,\quad 1\le\delta\le\lfloor(n-1)/q\rfloor,\quad
 D\ge\lceil(r+1)/q\rceil,\quad \max d\ge\lceil n/q\rceil,\\
 \tau=\min\{\mathbf1^\top u:u\ge0,\ Au\ge z\}>r,\qquad E\ge r+1 .
 \end{gathered} \tag{4.1}
\]
If \(m\) disjoint pairs of excess rows each share a head, \(E\ge r+m+1\). At \(E=r+1\) the rows indexed by \(H\) have pairwise disjoint open exit sets, \(|H|\le q\), and \(X_i>1\) for all \(i\). For \(r>0\),
\[
 \begin{aligned}
 rB+n
 &=q\big((\delta-1)E+\sum_i z_i^2+\sum_i z_i H_i^+\big),\\
 B&\ge
 \frac{q\big((\delta-1+a+b\delta)E+(1+b)\sum_i z_i^2\big)-n}{r},
 \qquad
 \sum_i z_i^2\ge E^2/|H| .
 \end{aligned} \tag{4.2}
\]
Thus a spread of one is impossible for \(r\ge q\). The case \(r=0\) forces \(E=1\), with further consequences in Theorem 4.2.

**Proof.** Since \(N\mathbf1=qz-r\mathbf1\), we have
\[
 qTz=\mathbf1+rX,\qquad qY^\top z=n+rB . \tag{4.3}
\]
If \(r<0\), then \(X\le\mathbf1\) and \(B\le n\), whereas \(n\ge q+1\) by strength and freeness implies \(\delta\ge2\) in this case, contradicting (3.3). Since \(p^\top N\mathbf1=n/B>0\), the largest degree satisfies (4.1). Substitution of (3.1) into (4.3), then (3.3) and Cauchy–Schwarz, gives (4.2).

For a fractional cover \(u\) of cost \(C=\mathbf1^\top u\), the exact relation is
\[
 (C-r)X=\mathbf1-u+Tu+qT(Au-z).
 \tag{4.4}
\]
Use \(qTA=I-T+X\mathbf1^\top\) and (4.3). If \(C\le r<n\), a coordinate with \(u_i<1\) makes the right side strictly positive there. The minimum exists by compactness on any feasible cost sublevel. One may pay \(z_i\) at any one head per row. Each disjoint pair sharing a head saves one unit by paying a joint unit there and covering the remaining demands separately. This proves the excess bounds. When \(E=r+1\) disjointness gives \(\delta |H|+E\le n\), hence \(|H|\le q\). For every \(h\in H\) and any \(i\) choose \(j\in O_h\setminus\{i\}\) since \(d_h\ge2\). Then \(qT_{ih}\le X_i-T_{ij}<X_i\) by \(TN=I\). Multiplying by \(z_h\) and summing gives \(1+rX_i<EX_i\).

For \(r=0\), \(qTz=\mathbf1\). If \(i,k\in H\) are distinct choose \(j\in O_i\setminus\{k\}\). Then \(q(Tz)_j\ge qT_{ji}+qT_{jk}>1\). For a sole exceptional row \(i\), the arc floor gives \(z_i=1\) by testing any of its heads. This proves the assertion. \(\square\)

The cover proof gives a stronger test at each vertex. For any \(u\) of cost \(C>r\) covering \(z\), (4.4) yields \(X_i\ge(1-u_i+(Ku)_i+q(K(Au-z))_i)/(C-r)\) using **any** known entrywise lower bound \(0\le K\le T\). Also (4.3) and the arc floors alone give \(1+rX_j\ge\sum_{i\in I_j}z_i\), with the fractional contributions of nonarcs still available from (3.2).

### 4.1. The counting residue forces an irregular prime equality

**Theorem 4.2.** If \(r=0\) and \(i\) is the sole exceptional row, then
\[
 T_{:i}=\mathbf1/q,\quad Y_i=n/q,\quad
 T_{ii}=1/q,\quad s_{ij}=0\ (j\in O_i).
 \tag{4.5}
\]
For each \(j\in O_i\) the graph obtained by deleting \(i\to j\) is positive tight with \(w'=\mathbf1/n,\ (p')^\top=T_{j:}/X_j\). At most one of these \(d_i\) row laws is uniform. Consequently there exists at this cutoff a strong prime nonnormal free positive tight graph of order at most \(n\), with distinct equalizers, at least one of them nonuniform.

**Proof.** The column follows from (4.3). Row \(j\) of \(T\) annihilates the modified centered matrix on the left, and constant outdegree gives the asserted right law. All diagonal entries of \(T\) are positive by \(n\equiv1\bmod q\) and (3.2). Uniformity of the row law would mean all indegrees become \(\delta\), specifying the unique originally high head. There are at least two choices of \(j\).

We justify descent to a prime graph, since primeness after deleting an arc is not automatic. In any positive tight graph of order at most \(n\), with all smaller free graphs passing, let \(S\) be a proper nonsingleton module. The restriction of each law normalized on \(S\) equalizes internally, since exterior contributions are constant on the module. Averaging either set of constant scores against the opposite conditional law gives the same bilinear value, hence the internal value \(v_S\le1\). Contract the module with its common incidences. The quotient is free since a cycle through the contracted point lifts using any member. The aggregated column law is positive and scores one except at the contracted point where it scores \(1+w(S)(1-v_S)\). The smaller quotient passes, so pairing with a dual forces every column load to be one. This dual is strictly positive since each Cramer numerator for \(M^\top p=\mathbf1\) is \(1\bmod q\). Thus \(v_S=1\). The aggregated row law also equalizes, because its internal term was \(p(S)v_S\).

The original laws are products of the quotient and conditional laws. A discrepancy \(p\ne w\) survives in at least one factor, although a uniform column law need not aggregate to a uniform law. Descend in a discrepant factor until prime, retaining \(p\ne w\). With the smaller-order hypothesis, a positive tight graph is strong, since restriction to a proper terminal component of mass \(s<1\) would give scores \(1/s>1\). A normal adjacency makes \(M\) normal, and normality of the zero-one adjacency equates the two vertex degrees by the diagonal entries of its commutator. Hence \((A-A^\top)\mathbf1=0\), and commutation gives \((A-A^\top)M^{-1}\mathbf1=0\), forcing \(p=w\). Thus the prime factor is nonnormal. \(\square\)

### 4.2. A pointwise form of the dispersion bound

Write \(\eta_*=\min_i\eta_i,\ \beta=q-1-\eta_*\). At an induced-minimal failure (1.4) implies \(\beta>0\). On each deletion independently choose a law maximizing \(f_i=(\eta_i(u^i)-\eta_*)/t_i\), which is nonnegative at the maximum. The maximum exists since \(t_i\) is positive on a compact polytope. With these choices,
\[
 \boxed{\quad \beta X=\mathbf1+(I-R)^{-1}f,\qquad
 \beta B=n+\sum_{h\ge0}\mathbf1^\top R^h f .\quad} \tag{4.6}
\]
Indeed \((I-R)X=D_t^{-1}\mathbf1\) by (1.5), while
\(((I-R)\mathbf1)_i=(q-1-\eta_i(u^i))/t_i\).
Subtract and invert. The same equation holds for any choices with their own \(f\). Taking loss maximizers of least overload gives the dispersion in Pillar 70, (33), by retaining the \(h=0\) term, and the optimized quotients give (34). Truncation through \(h=k\) is sharp at coordinate \(i\) exactly when no positive path of length greater than \(k\) from \(i\) ends at a positive \(f\), by nonnegativity. In particular \(B\min w\ge1/\beta\), the weight bound of Pillar 60, (B6).

Here is a joint estimate allowing each vertex to use its strongest constraint. For a matrix \(0\le K\le T\) put
\[
 J_i^-=\max(a,K_{ii})+
 \sum_{u\in I_i}\max\{b,qK_{iu}-1\},\quad
 G_i=\max\left\{d_i^--1+J_i^-,\ (K\mathbf1)_i,\
 \frac{1+\sum_{h=0}^k(R^hf)_i}{\beta}\right\}.
 \tag{4.7}
\]
One may include any of the lower bounds from (4.4) inside the maximum. Thus
\[
 B\ge\max\{\mathbf1^\top G,\ \max_i(G_i+qG(O_i)-1)\}.
 \tag{4.8}
\]
This follows from \(G\le X\) by (3.1), (3.3), (4.6) and the equalization. Equality in a sum requires exactness at every contributing coordinate and is sufficient there. One can improve \(G\) by replacing it with its pointwise maximum with \(D_t^{-1}\mathbf1+RG\), since \(X=D_t^{-1}\mathbf1+RX\). Reversal gives independent lower bounds on \(Y\) using the transpose of the same matrix. For \(K\) one may take the entrywise maximum of the forward two-step matrix in (F1) and its transposed reverse. The column rewards of general shores in §9.1 bound column **sums** and may replace the corresponding sum bounds, without assigning the full reward to individual entries.

## 5. Arc changes and contractions

### 5.1. Arbitrary signed changes, including a singular reduced matrix

Collect changes by distinct tails \(i_1,\ldots,i_k\), put \(U=(e_{i_a})_a\) and let column \(a\) of \(V_0\) be the indicator of removed heads minus that of added heads at \(i_a\). Write
\[
 N'=N-qUV_0^\top,\qquad K=qV_0^\top TU,\qquad C=I-K .
 \tag{5.1}
\]
The same factorization works with repeated tails for separate arcs. Eliminating first one and then the other diagonal block of
\(\begin{pmatrix}N&qU\\V_0^\top&I\end{pmatrix}\)
by unit block triangular operations gives \(\det N'=\det N\det C\). When \(C\) is invertible, multiplication gives
\[
 T'=T+qTU C^{-1}V_0^\top T . \tag{5.2}
\]
Thus every safe change to a graph with fewer arcs forces either singular \(C\) or at least one strictly negative entry of (5.2). Conversely at minimum order those alternatives suffice for passage, since any failure at that order obeys (1.2). This converse uses the order hypothesis on the free final graph.

**Theorem 5.1 (signed budget).** Without any invertibility assumption on \(C\), passage of the changed game is equivalent to
\[
 \exists h\in\Delta_k,\ s\ge0:\qquad
 h^\top(K-I)=s^\top TU,\qquad qh^\top V_0^\top T\ge s^\top T .
 \tag{5.3}
\]
In particular, for every safe change saving arcs there is one common \(h\) satisfying \(h^\top K\ge h^\top,\ h^\top V_0^\top T\ge0\). For a singular update with equality \(h^\top K=h^\top\), a nonnegative row \(h^\top V_0^\top T\) already gives passage by setting \(s=0\).

**Proof.** A passing nonzero dual row \(y^\top\) has \(y^\top N'=-s^\top\) for some \(s\ge0\). Writing \(h^\top=y^\top U\) gives \(y^\top=(qh^\top V_0^\top-s^\top)T\). Thus \(h\ne0\), since otherwise \(y\le0\). Normalize the entire identity by \(h^\top\mathbf1\) and multiply by \(U\). Conversely (5.3) defines this nonnegative \(y\) with \(y^\top U=h^\top\), so it is nonzero and has the required loads. \(\square\)

For pure deletions \(K\ge0\) and passage is exactly \(\rho(K)\ge1\). Below one (5.2) is nonnegative by the inverse series. At or above one a nonnegative left Perron vector \(h\) gives \(y^\top=h^\top V_0^\top T\ge0\), nonzero by \(y^\top qU=\rho h^\top\), with \(y^\top N'=(1-\rho)h^\top V_0^\top\le0\). At radius one a right Perron vector \(z\) gives \(N'TUz=0\) and \(TUz\ge0\) nonzero. This recovers [Pillar 22, Theorem 9.1](../astra_datg22_multicover_trace_hypergraphs_and_minimal_rigidity_allq/report.md). Indexed by individual removed arcs \(i_a\to j_a\), the matrix is \((qT_{j_a i_b})_{ab}\). Every nonempty principal submatrix has radius at least one already from its diagonal. Thus the pure integral deletion threshold by itself adds nothing to the single arc floors. It does **not** assert a sign for all higher determinants of \(I-K\).

When the union with all added arcs is free, let \(P,W\) be the tail and head columns of those additions, with multiplicities one per arc. The union is still a failure by monotonicity, so
\[
 T^+=T-qTP(I+qW^\top TP)^{-1}W^\top T\ge0 .
\]
The middle inverse exists by the determinant formula. If the removed arcs have tail and head columns \(U_-,V_-\), any net saving therefore forces
\[
 \rho\left(qV_-^\top TU_- -
 q^2 V_-^\top TP(I+qW^\top TP)^{-1}W^\top TU_-\right)\ge1 .
 \tag{5.4}
\]
This is exact for passage after the changes by the pure deletion proof. It includes the interaction through the two rectangular cross blocks. If the union is unsafe, (5.3) still applies to a safe final graph.

### 5.2. Sharp star inequalities and exchange costs

Fix a tail \(i\), let \(P_i=\{y:d(y,i)=q\}\) using directed distance, and \(F_i=P_i\setminus O_i\). The possible free rows are exactly the subsets of \(P_i\), since shortest returns to \(i\) avoid exits of \(i\). For changes deleting \(S\subseteq O_i\) and adding \(A_0\subseteq F_i\), write \(v_0=1_S-1_{A_0}\) and \(\alpha=qv_0^\top T_{:i}\). The exact star rule of Pillar 22, Theorem 9.2 is passage iff \(\alpha\ge1\). Indeed first add \(A_0\). The new column \(i\) is \(T_{:i}/(1+q1_{A_0}^\top T_{:i})\) by (5.2), and deleting \(S\) now uses the one-dimensional threshold. If \(S=\varnothing\) passage is impossible by monotonicity.

There is also an entrywise condition. Whenever \(\alpha\ge1\), (5.3) requires
\[
 qv_0^\top T\ge s^\top T,\qquad s\ge0,\quad s^\top T_{:i}=\alpha-1 .
 \tag{5.5}
\]
When \(\alpha<1\), minimum order and (5.2) require
\[
 (1-\alpha)T_{ab}+qT_{ai}(v_0^\top T)_b\ge0
 \tag{5.6}
\]
strictly for \(a\ne b\). For equal-size swaps the surviving failure is again arc-minimal, so the left side is at least \((1-\alpha)/q\) whenever \(b\to a\) is an arc of the new graph. In particular the entrywise constraint on a passing swap involves columns other than \(i\).

For a column \(k\) let \(l_m(k)\) be the sum of the \(m\) smallest entries of \(qT[O_i,k]\) and \(u_m(k)\) the sum of the \(m\) largest of \(qT[F_i,k]\), with empty sums zero. Then for \(0\le m\le\min(|F_i|,d_i^+-1)\)
\[
 l_{m+1}(i)-u_m(i)\ge1,\qquad l_{m+1}(k)-u_m(k)\ge0\quad(k\ne i).
 \tag{5.7}
\]
Take the extremizing subsets separately for each column in (5.5). For two deletions \(x,y\) and one safe insertion \(z\), this gives \(qT_{zi}\le1+s_{ix}+s_{iy}\) and \(T_{zk}\le T_{xk}+T_{yk}\) at all other columns. The first inequality of (5.7) over all \(m\) suffices to exclude **all** arc-saving changes of this row, because any further deletion can only decrease the game. Reversing gives corresponding tests on incoming stars. No saturation hypothesis is used.

### 5.3. Principal restrictions, mergers and splits

Delete coordinates \(R_0\), keep \(C_0=V\setminus R_0\ne\varnothing\), and change the kept game to \(N_{C_0,C_0}-qU_{C_0}V_{0,C_0}^\top\), with \(U,V_0\) extended by zero on \(R_0\). Write \(E_R\) for the matrix of removed unit columns. If \(T_{R_0,R_0}\) is invertible then
\[
 (N_{C_0,C_0})^{-1}=T_{C_0,C_0}-
 T_{C_0,R_0}T_{R_0,R_0}^{-1}T_{R_0,C_0}.
 \tag{5.8}
\]
Indeed eliminate the removed block in \(T\) by unit block triangular factors and invert. The converse invertibility follows by the same elimination in \(N\). Apply (5.2) to this right side for any further changes. For a nonempty removed set and a free result, a nonsingular final inverse must have a negative entry by minimum order.

A condition that also covers singular blocks is the existence of \(h\ge0\), a nonnegative \(s\) supported on \(C_0\) and unrestricted \(\xi\) with
\[
 y^\top=(qh^\top V_0^\top-s^\top+\xi^\top E_R^\top)T\ge0,\qquad
 y^\top E_R=0,\quad y^\top U=h^\top,\quad y^\top\mathbf1=1 .
 \tag{5.9}
\]
A dual on the kept vertices, extended by zero, supplies \(\xi\) from its omitted loads. Conversely multiplying (5.9) by \(N\) and restricting proves passage. This characterizes the constraints even when a change touches no positively weighted tail. Merging a block into any representative, with prescribed incident arcs, is exactly this operation. For a split followed by mergers or deletions leaving at most \(n\) vertices, label the result by any injection into the old vertices and use the actual adjacency difference on those labels. A free outcome of lower order, or equal order with fewer arcs, must obey (5.9). A split increasing order has **no** such implication from minimality.

There is a direct quantitative form for contractions. For a block \(S\) with \(2\le|S|<n\) use existential exterior incidences and drop loops. A short quotient cycle through its new point lifts to an exterior excursion from \(S\) back to \(S\) of length at most \(q\), and every such excursion gives a short closed walk after contraction. The unrestricted quotient may therefore be unsafe. Aggregate \(w\) to \(x\) by giving the point mass \(w(S)\). The centered quotient scores have form \(\varepsilon\mathbf1+g'\), \(g'\ge0\). Indeed exterior rows can only gain. The internal graph passes by order, so one interior row has internal score at most \(w(S)\) and external contribution no larger than the quotient's. This proves the assertion also at the new point.

Consequently some short excursion exists. In particular there is no proper nonsingleton module, since one could close such an excursion by changing its first tail to the endpoint. This also excludes externally identical twins. If deleting quotient arcs \(F\) repairs all short excursions, take **any** passing row law \(\lambda\) of the repaired graph. Then
\[
 q\lambda^\top F x\ \ge\ \varepsilon+\lambda^\top g',\qquad
 q\max_i(Fx)_i\ge\varepsilon+\min_i g'_i .
 \tag{5.10}
\]
Pair the repaired scores with \(\lambda\), which exists by order. This is a weighted cost restriction on every repair, in addition to (5.9). Transposing the entire contraction gives the version with aggregated \(p\) when the reversed repair is used.

## 6. What a zero inverse diagonal would force

### 6.1. A trace cost depending on the degree profile

For any \(i\in H\) separate the term \(h=i\) in (4.3). For \(h\ne i\) in \(H\), using an exit \(j\ne i\) as in Theorem 4.1 gives \(qT_{ih}\le X_i-c\). Therefore
\[
 q z_i T_{ii}\ \ge\
 1+(r+z_i-E)X_i+(E-z_i)c .
 \tag{6.1}
\]
In particular, in addition to (3.3),
\[
 \operatorname{tr}T\ge
 \sum_{i\in H:\ z_i\ge E-r}
 \frac{1+(r+z_i-E)l_-+(E-z_i)c}{qz_i}.
 \tag{6.2}
\]
Both orientations constrain the same diagonal, so the coordinatewise maximum of the bounds is valid. At \(E=r+1\) every high row costs at least \(1/(qz_i)\) on the diagonal.

### 6.2. Structure in the simultaneous exception

**Theorem 6.1.** Suppose \(T_{ii}=0\) throughout. In both orientations,
\[
 \begin{gathered}
 d_i\ge3,\qquad r\equiv1\bmod q,\quad r\ge1,\qquad
 E\ge r+D+1,\qquad \sum_{i\to j}s_{ij}\ge eb>0,\\
 \eta_i=q-1-1/X_i,\qquad
 p^{(-i)}=T_{i:}^\top/X_i,\qquad w^{(-i)}=T_{:i}/Y_i .
 \end{gathered} \tag{6.3}
\]
Each deletion is positive tight, saturated under safe insertions, and has both open antichains. Every missing arc between distinct vertices has a return of length at most \(q-1\) avoiding any prescribed third vertex. For \(x\ne y\), if \(|O_x\setminus O_y|=1\), its sole member is \(y\). The same restriction holds on incoming sets.

**Proof.** The two laws in (6.3) are positive on the deletion and equalize there by \(TN=NT=I\). Conversely a positive tight deletion makes its centered matrix singular, giving \(T_{ii}=0\) by cofactors. With \(T_{ii}=0\), (1.3) multiplied by \(T_{:i}\) forces \(Z_{i:}=0\) by off-diagonal positivity. Thus every deletion law is the displayed one, \(t_i=1/X_i\), proving the loss formula. In particular every root fails the proposed lower bound for the loss. At a minimum weight its deficit is exactly \(1/\min X\), and \(\beta=1/\min X\) in this case.

Any safe addition to a positive tight graph raises its value strictly. Otherwise a dual for the enlarged graph would be a dual for the old one, forced by uniqueness to be strictly positive, and its formerly binding added column would overload. Here an enlarged deletion would contradict minimum order. Hence each deletion is saturated. The argument in §1.1 excluding inclusions applies since no new safe arc is available and the equalizers are positive. Deleting any third vertex now proves both the return assertion and the singleton-difference restriction. A degree-one row cannot survive deletion of its head without becoming a sink. For degree two with exits \(x,y\), deletion of \(x\) leaves the singleton row to \(y\), so the open antichain forces indegree one there at \(y\). Since the original indegrees are at least two by the degree-one argument on reversal, \(x\to y\) is necessary. Deleting \(y\) forces \(y\to x\), impossible. Finally \(n\equiv2\bmod q\) follows from (3.2), giving the claims for \(r,b\), and (6.1) at a largest excess gives \(E\ge r+D+1\). \(\square\)

### 6.3. Arithmetic with the two ends of a walk retained

All rational congruences below have denominators coprime to \(q\). Put \(H_0=M^{-1}\), \(x=H_0\mathbf1,\ y=H_0^\top\mathbf1,\ W=\mathbf1^\top x\). At the exception,
\[
 \begin{aligned}
 &W=B/(B+1),\quad H_0=T-XY^\top/(B+1),\qquad
 x_i y_i=(W-1)(H_0)_{ii}\equiv W-1\pmod {q^{q+1}},\\
 &\Big(\sum_{k=0}^{q}(-q)^k (A^k\mathbf1)_i\Big)
  \Big(\sum_{k=0}^{q}(-q)^k ((A^\top)^k\mathbf1)_i\Big)
 \equiv \sum_{k=0}^{q}(-q)^k\mathbf1^\top A^k\mathbf1-1
 \pmod {q^{q+1}} .
 \end{aligned} \tag{6.4}
\]
Indeed multiplication gives the rank-one inverse identity and \(x=X/(B+1),\,y=Y/(B+1)\). Vanishing diagonals give the product identity. Truncate the geometric inverse of \(I+qA\) at degree \(q\), valid by multiplication, and use absence of positive short closed walks in each diagonal.

Writing \(P=\sum_i d_i^+d_i^-\), reduction and summation give
\[
 \begin{aligned}
 d_i^++d_i^- &\equiv e-(n-2)/q\pmod q,\qquad q^2\mid 2(n-2),\\
 n&\equiv\sum_{k=0}^{q}(-q)^k(n-1-k)\mathbf1^\top A^k\mathbf1
 \pmod {q^{q+1}},\\
 q^2 P&\equiv(n-2)(n-qe)\pmod {q^3},\\
 n-2 &\equiv q(e-d_i^+-d_i^-)
  +q^2\left(d_i^+d_i^-+(Ad^+)_i+(A^\top d^-)_i-P\right)\pmod {q^3}.
 \end{aligned} \tag{6.5}
\]
For the first congruence keep degrees zero and one in (6.4). Summing it and using \(q\mid n-2\) gives \(q^2\mid n(n-2)\), hence the divisibility displayed. For the walk sum use \(\sum_i x_i y_i=\mathbf1^\top H_0^2\mathbf1\), whose \(k\)-th coefficient carries multiplicity \(k+1\). For the third line sum \((x_i-1)(y_i-1)\), congruent in total to \((n-2)W\), and use \(q\mid n-2\). For the last line expand the product through degree two, noting \(\mathbf1^\top A^2\mathbf1=P\). The first two lines recover Pillar 70, (39). The vertex products in (6.4) retain conditions lost by summing.

In particular a spread sum \((\Delta^+-\delta^+)+(\Delta^--\delta^-)<q\) forces **constant total degree** here, since all totals are congruent. If either direction has constant degree, (4.1) fails. If both vary and total degree is constant, the directions have opposite deviations of equal size from their means. The congruences and inverse bounds do not presently exclude this latter case or resolve the simultaneous exception in general.

### 6.4. How many deletions must exhibit a discrepancy?

**Theorem 6.2.** At least \(s=g-\gcd(g,2)\) vertices have either \(T_{ii}>0\) or a positive tight deletion whose two laws differ. In particular if all diagonals vanish, at least \(s\) different deletions have distinct equalizers. Each of these contains, after taking factors, a strong prime nonnormal positive tight example at the same cutoff of strictly smaller order. Thus the simultaneous exception would itself answer the prime irregular existence question affirmatively.

**Proof.** Let \(F\) be the vertices with zero diagonal and equal deletion laws. For \(i\in F\),
\[
 T_{ij}/X_i=T_{ji}/Y_i\quad\text{for every }j .
\]
For two distinct members the positive entries cancel, yielding \((X_i/Y_i)(X_j/Y_j)=1\). If \(|F|\ge3\), all these ratios equal one, so every such column of \(T\) equals its transposed row. Consequently \((N-N^\top)T_{:i}=0\), since both products with \(N\) and \(N^\top\) give \(e_i\). The columns are independent. A shortest directed cycle has length \(g\) by §1.1 and no chord, since a chord closes a shorter directed cycle. On its vertices \(A-A^\top\) has kernel given by \(z_{j+1}=z_{j-1}\) cyclically, of dimension \(\gcd(g,2)\). Thus \(n-|F|\ge s\).

If \(|F|\le2\), we need \(n\ge s+2\). In fact \(n\ge g+2\). Order \(g\) would give the cycle alone, which passes. At order \(g+1\) there is one outside vertex. It has a nonempty predecessor set and successor set on the cycle. From any predecessor \(a\) to any successor \(b\) the forward cyclic displacement must be at most two, since the two-edge detour followed by the remaining cycle has length at least \(g\). It cannot be zero by orientation. Thus the two sets cannot both have size at least two, as distinct two-position forward windows have intersection of size at most one. If the outside vertex has just one successor, its singleton row is contained in the row of that successor's cycle predecessor. If it has just one predecessor, its singleton incoming set is contained in the incoming set of that predecessor's cycle successor. Either contradicts an antichain. This proves the count. Factor descent now follows from the proof of Theorem 4.2. \(\square\)

A conditional quantitative consequence is worth isolating. If all smaller prime positive tight graphs at this cutoff have identical equalizers, then at least \(s\) diagonal entries are positive, each at least \(1/L\) by integrality. Thus \(\operatorname{tr}T\ge s/L\), including in the residue where (3.3) alone has zero trace floor. It suffices to exclude **discrepant** prime pairs for this consequence. A common nonuniform law is a different possibility.

## 7. A signed certificate below the principal spectral threshold

### 7.1. Canonical correction of a seed law

Take overloaded singleton deletion rows \(U\) indexed by \(F\), write \(G=V\setminus F\), and suppose \(\rho(R_F)<1\). Put
\[
 C=(UN)_{:F}=D_t(I-R_F),\quad
 P=C^{-1}U,\quad H=C^{-1}Z_{:G}.
\]
Both \(P,H\) are nonnegative and \(PN=[I,-H]\) in column order \(F,G\). For a prescribed nonzero \(a\ge0\) with \(b^\top=a^\top N\), form
\[
 v_0^\top=a^\top-b_F^\top P,\qquad
 d^\top=b_G^\top+b_F^\top H .
 \tag{7.1}
\]

**Theorem 7.1.** The three tests
\[
              v_0\ge0,\qquad v_0\ne0,\qquad d\le0                 \tag{7.2}
\]
certify weighted CH. They are necessary and sufficient for a nonzero dual in the entire affine space \(a^\top+\operatorname{rowspan}U\). They require just one reduced solve and comparisons in vertex coordinates. Scaling the seed positively has no effect on the test.

**Proof.** The corrected row has residual \((0,d^\top)\). Every candidate in the affine space with residual \(-s^\top\le0\) on \(F\) has the unique form \(v_0^\top-s^\top P\), by invertibility of \(C\). Its residual on \(G\) is \(d^\top+s^\top H\). Both inequalities for the candidate therefore imply the corresponding inequalities for \(v_0\), and nonzero nonnegativity is preserved under that increase. Conversely take \(s=0\). Normalize the resulting row and use (1.1). \(\square\)

This is a signed use of the deletion simplex. When \(b_F\ge0\), the correction subtracts a nonnegative combination of the selected rows. The test need not search over signed coefficients. It also works for a proper-shore menu with a square selected block \(C\) having nonnegative inverse and all other residual columns nonpositive, by the same proof.

**Equality.** Given success, equality \(v=1\) holds exactly if some probability \(w\) has \(Nw\ge0\), with equality on the support of \(v_0\) and \(w_j=0\) for \(d_j<0\) on \(G\). Pairing proves necessity and sufficiency. In the presence of a positive tight pair, success is equivalent to \(a^\top\in\mathbb R_{>0}p^\top+\operatorname{rowspan}U\). In fact every dual must be proportional to \(p\), all exterior inequalities must bind, and the projection in (7.1) fixes \(p^\top\) and annihilates \(U\). For an equality example take the \(g\)-cycle, \(F=\{0,1\}\), and the two predecessor point laws. Their active residual is upper triangular with diagonal \(q-1\), so \(R_F^2=0\). With \(a=\mathbf1+e_{g-1}+e_0\), the correction returns \(\mathbf1\) exactly. Unit degrees give positive tightness.

### 7.2. Two overlapping fans

For every \(q\ge2,\ k\ge4q+8\) set \(n=q(2k+1)\) and use the directed unit cycle on \(0,\ldots,n-1\). Put \(a=3k+1,\ b=3k+3\) for two target vertices in this subsection. In the prefix of length \(3k\) take the consecutive blocks \(B_0,C_0,A_0\) of size \(k\) in that order. Add exits to \(b\) from \(B_0,C_0\) and to \(a\) from \(C_0,A_0\).

The graph is strong. Any cycle must use the wrap edge and traverse the whole suffix from \(b\) through \(n-1\) or a longer segment, so there is no return through \(q+1\). The two target indegrees are \(2k+1\), all others one. Outdegrees take values one, two and three. The degree imbalance at \(a\) proves nonnormality. A proper nonsingleton module would have an outside predecessor by strength, hence fit inside a row consisting of the next prefix or post-prefix vertex (at most \(3k\)) and a subset of the two targets. It must contain a target. That target's successor, either \(a+1\) or \(b+1\), lies outside the row and receives only from that target, a contradiction.

Take \(F=\{a,b\}\). For deletion of \(a\) give total mass \(1/(2q)\) uniformly to \(C_0\) and the rest uniformly to \(A_0\). For deletion of \(b\) use \(B_0\) instead of \(A_0\). Each other column outside \(F\) has load at most \((q+1)/k<1\). The two rows give
\[
 C=\begin{pmatrix}q-1&-1/2\\-1/2&q-1\end{pmatrix},\qquad
 \rho(R_F)=1/(2(q-1))<1 .
 \tag{7.3}
\]
The all-ones seed has centered loads one at both targets and \(1+q-n\) elsewhere, so even the uniform dual fails. **Every convex combination of the seed law and the two deletion laws fails**, since the sum of its loads after centering on \(F\) is positive. The deletion rows are independent by their private blocks, so the rank and hitting test of Pillar 70, Theorem 4 also fails on these rows. Individual overloaded tests and cycle products on this block fail.

By (7.1) subtract each row with coefficient \(1/(q-3/2)\le2\) from the all-ones seed. The remainder is at least \(1-4/k>0\) at each vertex. Outside \(F\) the centered loads are at most \(1+q-n+4<0\), since a centered probability load is at least \(-1\). This proves (7.2). The game passes strictly, since equality would force every row to bind and hence \(w=M^{-1}\mathbf1>0\) by the cofactor congruence, contradicting the strict exterior slacks.

### 7.3. Which earlier tests succeed?

For reference, the partition test B.1 of Pillar 60 uses a partition equitable in both directions (each cell has constant incoming and outgoing counts to every cell). At a root \(x\) let \(B_j(x),B_s^-(x)\) be the positive forward and reverse balls through the indicated radii. At cell \(C'\) let \(\lambda_j\) minimize the size in \(C'\) of \((O_x\cup\bigcup_{i\in S}O_i)\setminus S\) over
\(B_j(x)\subseteq S\subseteq V\setminus(B_{q-j}^-(x)\cup\{x\})\).
The first test asks for a common probability on roots giving nonnegative averages at every cell of
\(\sum_{j=1}^{q-1}\lambda_j-(q-1)|O_x\cap C'|\).
The second replaces the last pin by \(|I_x\cap C'|\).

Here every equitable partition is discrete. Indegree distinguishes the target set. Its two members differ in the number of length-two walks into it, a count constant within equitable cells by multiplication of cell counts. Indeed \(a\) reaches \(b\) in two steps and \(b\) reaches neither target in two. Starting from the now singleton \(b\), its unique successor is a singleton by equitability of incoming counts. More generally the unique nontarget successor of any identified singleton is a singleton. Thus the unit cycle, with both targets already identified, gives all singletons. For any singleton price both balls \(B_{j+1}(x),B_{q-j}^-(x)\) are disjoint since the girth exceeds \(q+1\). Taking \(S=B_j(x)\) or the full admissible upper set avoids the priced point on the boundary in at least one choice. In the latter case the boundary lies in the reverse ball since all predecessors of \(x\) were excluded. Thus all pin costs vanish, defeating the first test after summing over cells.

For the second test the required law \(\nu\) must satisfy \(\nu(O_y)\ge(q-1)\nu(I_y)\) for every \(y\). For \(q>2\) let \(m=\max\nu_i>0\). At \(y=i+1\) we obtain \(2\nu_i\le\nu_{i+2}+\nu_a+\nu_b\), and \(2\nu_i\le\nu_{i+2}\) when \(i+1\) is outside the prefix. Starting at each target and iterating the latter twice yields \(\nu_a,\nu_b\le m/4\). Applying the former inequality at a maximizer is now impossible. For \(q=2\) the singleton test always passes by minimax for \(A^\top-A\), whose value equals its negative. Equitable coarsening also passes because a minimum of sums is at least the sum of minima.

Theorem C of Pillar 60 **passes**. In the absence of a \(g\)-cycle one needs a law \(p\) for which each incoming mass \(p_u,\ u\in I_y\), can be supplied by distinct capacity in rank two pointing to \(u\), and each rank \(3,\ldots,q\) has mass at least \(p(I_y)\). Ranks are exact directed distances to \(y\) and the capacities are the law itself, used separately for each \(y\). Take uniform mass on the cycle \(0,b,b+1,\ldots,n-1\). The only exterior target receiving positive mass is 1. Distances along the supported cycle cannot be shortened by leaving it, since the only such exit is \(0\to1\) and reentry is at \(b\), already a direct exit. For target 1 the unique last step is from 0. Thus each positive demand has one supporting vertex of the same mass in each required rank, with the rank-two vertex sending to the positive predecessor.

Nor is there failure for every other choice of overloaded singleton laws. Choose the \(q+1\) tails \(b,b+2,\ldots,b+2q\), all inside the suffix with distinct singleton heads disjoint from the tails (the size bound on \(k\) gives \(b+2q+1<n\)). For two such tails \(r,s\), delete the head of \(r\), give \(r\) mass \(3/(2q)\), give \(s\) zero and divide the remainder among the other \(q-1\) tails. Their individual masses are below \(1/q\). Exchange \(r,s\) for the second law. Cross slacks are one and overloads \(1/2\), so even equal mixing passes strictly. This is the two-root mechanism of Pillar 70, §5.2. The separation in (7.3) concerns exactly the supplied rows and is strict even allowing their convex hull with the uniform seed.

## 8. A spectral test for several demands per shore

### 8.1. Allocating each column separately

Take a finite nonempty menu of proper-shore probabilities \(u^a\), extended by zero, satisfying their internal column bounds. Write
\[
 (u^a)^\top N=B_{a:}-Z_{a:},\qquad
 B_{aj},Z_{aj}\ge0,\qquad B_{aj}Z_{aj}=0,\qquad E_a=\{j:B_{aj}>0\}.
 \tag{8.1}
\]
Here \(B,Z\) refer to the menu and may be rectangular. An empty \(E_a\) already supplies a dual, so assume all \(E_a\) are nonempty. Split each unit of slack at its original column. Choose
\[
 f_{abj}\ge0,\qquad f_{abj}=0\quad(j\notin E_b),\qquad
 \sum_b f_{abj}\le Z_{aj}.
 \tag{8.2}
\]
For every demand label \(b\) a policy \(\sigma\) chooses one \(j=\sigma(b)\in E_b\), independently of other labels. Define
\[
 K^\sigma_{ba}=\frac{f_{ab,\sigma(b)}}{B_{b,\sigma(b)}},\qquad
 H_b(x)=\min_{j\in E_b}\frac{\sum_a f_{abj}x_a}{B_{bj}},\qquad
 r(f)=\min_\sigma\rho(K^\sigma).
 \tag{8.3}
\]
The minimum in a row is taken **after** summing all supplies to that column. This allows unrelated columns to have different suppliers. For singleton overloads at distinct roots, assigning every relevant slack to its only possible demand gives \(K= D_t^{-1}Z_F^\top\) with roots ordered as labels. This is diagonally similar to the transpose of the matrix in Pillar 70, Theorem 3.

**Theorem 8.1.** A split with \(r(f)\ge1\) certifies \(v\le1\). The following identities give both a fixed-split test and its exact scope when the split can vary. The simplex here is on labels.
\[
 \begin{aligned}
 r(f)&=\max\{\lambda\ge0:\exists x\in\Delta,\ H(x)\ge\lambda x\},\\
 \max_f r(f)&=\max\{\lambda\ge0:\exists x\in\Delta,\ Z^\top x\ge\lambda B^\top x\}.
 \end{aligned}
 \tag{8.4}
\]
In particular the optimized test succeeds exactly when a mixture of the menu is a dual. A fixed split can be used with lower bounds on the radii of its policies. For instance, a directed cycle of entries of product at least one in **each** policy suffices, and the cycle may depend on the policy. Indeed traversing the cycle \(k\) times gives a diagonal entry at least one in arbitrarily high powers, impossible at radius below one.

**Proof.** If \(H(x)\ge\lambda x\) then every \(K^\sigma x\ge\lambda x\), so every radius is at least \(\lambda\). Otherwise, for \(\lambda>0\), powers of \(K^\sigma/\lambda\) tend to zero while dominating \(x\) on application to \(x\). The convergence follows by triangularization over the complex numbers, since powers of a Jordan block of eigenvalue of modulus below one decay even with their polynomial factors.

For the reverse inequality put \(H_\delta(x)=H(x)+\delta(\sum_a x_a)\mathbf1\) with \(\delta>0\). Maximize \(\lambda\) subject to \(H_\delta(x)\ge\lambda x\) on the simplex. A maximum exists by continuity and the upper bound obtained by summing the inequalities. It is positive by uniform input. At a maximizing \(x\), write \(y=H_\delta(x)\). If even one coordinate strictly exceeds \(\lambda x\), monotonicity of \(H\) and the strict increase in the added term give \(H_\delta(y)>\lambda H_\delta(x)=\lambda y\) in every coordinate. Normalizing the positive \(y\) then contradicts maximality by homogeneity. Hence \(y=\lambda x\), so \(x>0\). Choose a policy attaining the minimum in each row. It has \(K^\sigma x\le\lambda x\), hence radius at most \(\lambda\) by the norm \(\max_b |z_b|/x_b\). Thus \(H_\delta(x)\ge r(f)x\). Take a convergent subsequence of the simplex points as \(\delta\downarrow0\), proving the first assertion.

Now sum \(\sum_a f_{abj}x_a\ge\lambda x_b B_{bj}\) over \(b\) to obtain \(Z^\top x\ge\lambda B^\top x\). Conversely put \(d_j=(B^\top x)_j\) and take
\[
 f_{abj}=Z_{aj}\,x_b B_{bj}/d_j\quad(d_j>0),\qquad
 f_{abj}=0\quad(d_j=0).
 \tag{8.5}
\]
This supplies every required amount. The last maximum in (8.4) exists since the sum of demands is at least the smallest positive row sum of \(B\), and all variables then range over compact sets. At \(\lambda=1\) the mixture \(u_*=\sum_a x_a u^a\) has nonpositive centered loads by (8.1). Pairing gives the bound. \(\square\)

**Exact rigidity.** For any successful \(x\), equality of the game with one holds precisely if there is a probability \(w\) with \(Nw\ge0\), binding on the supports of all participating laws, and \(w\) supported on the zero columns of \(u_*^\top N\). These conditions suffice by pairing. At equality an optimal \(w\) must meet them since all inequalities in that pairing bind. In particular, given a positive tight pair, every split has \(r(f)\le1\), by multiplying \(Z^\top x\ge\lambda B^\top x\) by \(w^\top\) and using \(Bw=Zw>0\). Success for a specified split is equivalent to existence of \(x\in\Delta\) with
\[
 \sum_b f_{abj}=Z_{aj}\quad(x_a>0,\ \text{all }j),\qquad
 \sum_a x_a f_{abj}=x_b B_{bj}\quad(\text{all }b,j).
 \tag{8.6}
\]
Indeed, at success both the unused supplies and the excess allocations are nonnegative and their sum at each column is \(((Z-B)^\top x)_j\). Its pairing with \(w>0\) vanishes, proving each asserted equality. Conversely (8.6) implies \(H(x)=x\). Every policy has \(K^\sigma x=x\), and \(u_*=p\) by uniqueness. If the split is free the only condition at positive tightness is \(p\in\operatorname{conv}\{u^a\}\), by (8.4). For instance on the directed \((q+1)\)-cycle take all point laws, each with its successor deleted. Each demand is \(q-1\), each row supplies one on its \(q-1\) nonincident columns, and equal coefficients with the unique full allocation give (8.6). The uniform laws equalize by the unit degrees.

### 8.2. A menu requiring every label at every cutoff

For \(L\ge2q+3\), let \(m=4L\). Use \(L\) cyclic phases \(P_i\), each with groups \(0,\ldots,m-1\). Every arc goes to the next phase. Every group has one leader sending to the whole next phase. In each phase other than zero, group \(a\) has one more point, sending to the next phase except its group \(a\). In phase zero each group has \(m\) more points, one omitting each possible group from its exits in the next phase.

The girth is \(L\), since each arc advances one and the leaders give a full circuit. Each row reaches a leader, and leaders can reach every vertex, proving strength. A proper module must have an outside predecessor by strength, so it lies in one phase. Distinct groups there have different predecessors in the preceding phase, and two points of one group have different rows in the next phase. This proves primality. There are \(n=m(m+2L-1)\) points. Every column in \(P_1\) has indegree \(m^2\), versus \(2m-1\) in all other phases. Its outdegree is at most \(2m\), so the diagonal of the normality identity fails. The outdegrees also vary, and \(1+qm^2>n\) defeats the uniform dual. No singleton deletion can be overloaded since each target has another target with exactly the same incoming set. An overload at the deleted target would violate that other column.

For each label \(a\) let \(v_a\) be the point of group zero in \(P_0\) omitting group \(a\) of \(P_1\). Fix one leader in each of \(P_2,P_4,\ldots,P_{2q}\) as fillers. Define
\[
 c_0=\frac1{4m},\qquad
 c_a=\frac{2m-1}{2m(m-1)}\quad(a\ne0),\qquad
 t_a=\frac{c_a}{1-c_a},\qquad
 S=\sum_a c_a=1-\frac1{4m}.
 \tag{8.7}
\]
These give \(0<t_a<1\). For label \(a\) delete all of \(P_1\) except group \(a\), giving distinct shores. Take \(u^a\) with mass \((1+t_a)/q\) on \(v_a\) and the remaining mass equally on the \(q\) fillers. Off \(P_1\) all loads are strictly below one. Indeed the support phases are pairwise nonconsecutive, diagonal masses are below one and the arrival load from any filler is exactly the total remaining mass. On group \(j\) of \(P_1\) the centered load is \(-1\) if \(j=a\) and \(t_a\) otherwise.

**Theorem 8.2.** These \(m\) laws pass (8.3) strictly. Every proper nonempty subfamily fails to contain a dual in its convex hull, equal averaging of all laws fails, and the matrix of entrywise minima over the policies is zero.

**Proof.** At a column in group \(j\) the sole supplier is label \(j\). For each \(b\ne j\) assign it the fraction \(c_b/(S-c_j)\) of that unit. Set all other allocations to zero. In row \(b\) every policy choosing a column in group \(j\ne b\) has its only nonzero entry in column \(j\), of value \((1-c_b)/(S-c_j)\). Thus entrywise minima vanish, yet on \(x_b=1-c_b\) every policy gives the row ratio
\[
 \frac{(K^\sigma x)_b}{x_b}=\frac{1-c_j}{S-c_j}>1.
 \tag{8.8}
\]
After normalization (8.4) applies, and all column loads of the resulting mixture are strictly below one. Indeed on group \(j\) the unnormalized centered load is \(S-c_j-(1-c_j)=S-1\). Omitting any label \(j\) leaves every participating law overloading that group. With equal averaging the centered load in group zero is \(((m-1)t_1-1)/m>0\) by \(c_1>1/m\). \(\square\)

### 8.3. Exact comparisons with the earlier tests

* **Pillar 70, Theorems 3 and 4.** Genuinely overloaded singleton rows are impossible on the graph. Any feasible singleton deletion law therefore already gives a dual, and a law avoiding any prescribed vertex exists by taking one leader per phase uniformly with the specified vertex avoided. Its loads are bounded by \((q+1)/L<1\). On the displayed menu the rows are independent by their private coordinates \(v_a\), so a hitting set of size at most the rank exists even on every subfamily. In fact two groups hit all overloads. The rank obstruction thus fails for these data. If different shores or laws are allowed, Theorem 4 succeeds. To see this set \(h=m/(q(m-1))\). For each \(j=0,1,2,3\), give each \(v_a\) mass \(h/m\), reducing the mass at \(v_j\) by \(h/(2m)\) and increasing that at \(v_{(j+2)\bmod4}\) by the same amount. Divide \(1-h\) equally among the same fillers. The original common arrival load on \(P_1\) is \(qh(1-1/m)=1\). Delete group \(j\) of \(P_1\). The change overloads just that group, and the other phases have strictly subunit loads by the same disjointness of phases. These four laws have rank at most three, since opposite pairs sum to the same vector. Four disjoint overload sets need four hits. This establishes the distinction between the chosen menu and the entire graph.
* **Pillar 60, Theorem B.1.** Every two-sided equitable partition refines the phases. The rows in \(P_{L-1}\) alone have degree above \(2m\). Once a whole phase is a union of cells, positive exit count into it identifies the preceding phase as a union of cells. For a cell indicator, every pin \(\lambda_{j,q-j}\), \(1\le j\le q-1\), costs zero. For root \(x\), the forward ball through \(j+1\) and the reverse ball through \(q-j\) use disjoint phases since \(L>q+1\). If the priced phase misses the former use the forward ball through \(j\) as shore. Otherwise use the complement of the latter ball and the root. Both choices obey the pins. In the second case the boundary lies in the reverse ball, since the shore misses all predecessors of the root. Thus at every indicator the first test gives only \(-(q-1)|O_x\cap C|\), which cannot average nonnegatively on every cell since every row has exits. For the second test add \(|I_x\cap C|\). Summing over cells with coefficient \(1/|P_i|\) for cells in \(P_i\) gives at every row at most \(1-(q-1)(m-1)/m<0\) when \(q>2\). At \(q=2\) the second test always passes. Its singleton inequalities are the nonnegative averaged columns of the skew matrix \(A^\top-A\), which has value zero by minimax and sign reversal.
* **Pillar 60, Theorem C.** This test passes. Use one leader per phase, each of mass \(1/L\). For a target in \(P_i\), the chosen leader in \(P_{i-1}\) is its only positive predecessor. Give the whole demand to the reverse ranks. In each rank \(k=2,\ldots,q\) the chosen leader in \(P_{i-k}\) pays \(1/L\), with the rank-two leader sending to the demanded predecessor. The ranks are exact by phase advance and the full rows. No shortest-return payments are needed. The same phase argument proves hereditary weighted CH directly. If some occupied phase is followed by an empty phase, it supplies a sink. If all are occupied, use one representative per phase uniformly, with every load bounded by \((q+1)/L\).

## 9. Formal controls and exact verification

### 9.1. Exact controls for the inverse inequalities

The first control has a genuine adjacency matrix and a forbidden cycle. The second is a rational matrix without a graph realization. Both have nonnegative inverses. They test different implications of the estimates.

For a centered matrix \(N\) with inverse \(T\ge0\), a singleton action at \(i\) satisfies
\[
 a\ge0,\quad a_i=0,\quad a^\top N=e_i^\top-R_{i:},
 \qquad R_{i:}\ge0,\quad R_{ii}=0 .
\]
It is precisely a deletion law divided by its positive overload, with inverse normalization by \(a(V)\). Multiplication by \(T\) gives
\(a^\top=T_{i:}-R_{i:}T\). In particular the actions are bounded, and so are their slacks by the defining equation. Starting from \(L^0=0\), use the recursion of Pillar 70, (37), at any finite depth,
\[
 L^{h+1}_{ij}=\max_a\bigl(a_j+R_{i:}L^h_{:j}\bigr).
 \tag{F1}
\]
All action sets below are nonempty. Subtracting the maximand from \(T_{ij}\) gives \(R_{i:}(T-L^h)_{:j}\), so \(0\le L^h\le T\) inductively.

For any proper-shore law \(u\), its centered loads are nonpositive on its support. Write \(u^\top N=b^\top-z^\top\) with disjoint positive and negative parts. At column \(j\), given \(0\le H\le T\), the packing of Pillar 70, (47), buys reward \(u_j+z^\top H_{:j}\) at demand \(b\), in arbitrary nonnegative multiples under total componentwise budget \(\mathbf1\). The reward is at most \(b^\top T_{:j}\) by multiplication. With just singleton actions and \(H=L^h\) its optimum is \(\sum_iL^{h+1}_{ij}\), since each action uses just its own unit budget after scaling.

#### All depths and all shores on a forbidden cycle

**Proposition F.** For \(n=q\), set \(P_{i,i+1}=1\) cyclically with other entries zero, and \(N=I+qP-J\). Write
\[
 x=(-1/q)^{q-1},\qquad
 H_* = \frac{(q+1)(1-x)}{2q+1+x},\qquad r=1-H_* .
\]
Then
\[
 \begin{aligned}
  &T_{ii}=\frac{2r}{q+r},\qquad T_{i+1,i}=\frac2{q+r},
   \qquad T\mathbf1=T^\top\mathbf1=\mathbf1,\\
  &L^h=T-r^hP^hT,\qquad
    \sum_{ij}L^h_{ij}=q(1-r^h) \qquad(h\ge1).
 \end{aligned} \tag{F2}
\]
At budget \(\mathbf1\) and \(H=L^h\), adding **every** proper-shore law leaves the singleton optimum unchanged for each column and every \(h\ge0\).

**Proof.** Index an action at \(i\) backwards, writing \(a_m\) here for its coordinate at \(i-m\), \(1\le m\le q-1\), and put \(H=a(V)\). Let \(s_m=R_{i,i-m}\). Then
\[
 qa_1=1+H,\qquad qa_{m+1}=H-a_m-s_m\ (1\le m\le q-2),
 \qquad s_{q-1}=H-a_{q-1}.
\]
Set \(c_m=(1-(-1/q)^m)/(q+1)\), \(C=\sum_{m=1}^{q-1}c_m\). Iteration and summation give
\[
 \begin{aligned}
 a_m&=c_m H-(-1/q)^m-
          \frac1q\sum_{k<m}(-1/q)^{m-1-k}s_k,\\
 (1-C)H&=\frac{1-x}{q+1}-\sum_{k=1}^{q-2}c_{q-1-k}s_k,\qquad
 1-C=\frac{2q+1+x}{(q+1)^2}.
 \end{aligned} \tag{F3}
\]
In each \(a_m\), raising any free \(s_k\) subtracts at rate \(c_m c_{q-1-k}/(1-C)\), plus the direct effect in the first line. Any compensating direct increase is at most \(1/q^2\) and requires \(m\ge k+2\), hence \(q\ge4\). In that range \(c_j\ge(q-1)/q^2\), \(1-C\le2/(q+1)\), and \((q-1)^2(q+1)>2q^2\), since \(q^2(q-3)>q-1\). Thus all coordinates are maximized together by setting the free slacks to zero. This is feasible. A point mass at the predecessor divided by \(q-1\) is feasible, so the computed coordinates dominating it are nonnegative, and the last slack is the sum of the other coordinates. This also proves \(H=H_*>0\) there. Since \(N\mathbf1=\mathbf1\), the remaining slack is \(r=1-H_*\). It is positive when \(q>2\) because it then includes \(a_1>0\), and zero when \(q=2\).

Stack these maximizing actions in \(B\). Then \(BN=I-rP\), invertible since \(0\le r<1\) and \(P^q=I\). Thus \(T=(I-rP)^{-1}B\ge0\) by geometric summation. It is circulant since \(N\) commutes with \(P\), and both sum identities follow from those of \(N\). Its first backward coordinate is positive in every row, and the shifts in the geometric sum give strict positivity throughout when \(r>0\). At the diagonal, \(B_{ii}=0\) gives \(T_{ii}=rT_{i+1,i}\) and \(NT=I\) gives \(T_{ii}+qT_{i+1,i}=2\).

For (F1), suppose \(T-L^h=r^hP^hT\), starting at \(h=0\) with coefficient one. The gap for an action is \(r^hR_{i:}T P^h e_j\), which is \(r^h\) times one coordinate of \(T_{i:}-a^\top\). Thus the same maximizing row of \(B\) minimizes the gap, leaving \(r^{h+1}(P^{h+1}T)_{ij}\). This proves (F2).

To include all shores, fix a set \(E\) of possible overloads, impose \(u_E=0\), nonnegative loads on \(E\) and nonpositive loads elsewhere. Every proper-shore law lies in such a sign region by taking its actual overloads. At a vertex of this probability polytope with \(m\) positive coordinates at least \(m-1\) columns must bind. Otherwise on the positive support a nonzero direction preserves normalization and all binding loads, allowing a small perturbation in both signs. Every vertex has an overload since the loads sum to one. If there were two or more, then \(m>1\). Each binding or overloaded column \(j\) needs \(u_{j-1}>0\), since \(u_j<1\) and \(u_j+qu_{j-1}\ge1\). These columns have distinct predecessors, requiring at least \(m+1\) positive entries. Consequently every vertex is a singleton deletion law. A bounded polytope is generated by its vertices, as can also be seen by moving to both endpoints of any available line in its minimal face and inducting on dimension. The parts \(b,z\) are linear within the region, so this decomposition preserves both demand and reward. This proves the packing assertion. \(\square\)

The pointwise degree law here is \(1=T_{ii}+(qT_{i+1,i}-1)\), with both degrees one. Every nonempty arc deletion has budget matrix with diagonal \(2q/(q+r)>1\). Its spectral radius is at least that diagonal, by the corresponding repeated diagonal term in every power (or by tracing the powers and bounding the trace by the order times the corresponding power of the radius). In fact every replacement with fewer than \(q\) arcs leaves a sink, so no such graph can sustain strictness. The original graph fails strictly at uniform laws with \(\varepsilon=1/q\). Every proper induced graph has a sink. Every deletion loss is \(q-2\) by the constant degree, so the minimum and dispersion bounds are exact. The optimizing deletion rows above give \(R=rP\), of radius \(r\) by its row sums and constant eigenvector.

The reverse calculation transposes \(L^h\), by replacing \(P,T\) with \(P^\top,T^\top\) and using commutation. At depth two even the two estimates of Pillar 70, (40), agree at \(q(1-r^2)\). Indeed \(qL^2_{i+1,i}\ge q B_{i+1,i}=1+H_*>1\). Replacing \(T\) by \(L^2\) loses \(r^2(T_{i+2,i}+qT_{i+3,i})=r^2\) at each diagonal equation by \(NT=I\), since \(r=0\) if the shift by two fixes \(i\). The fraction missed tends to \(1/4\) as \(q\) grows by (F2). None of this satisfies freeness. The forbidden cycle is the entire graph.

#### A two-column demand attaining the entire inverse bound

Take indices \(0,1,2,3\) and
\[
 T=\begin{pmatrix}0&2&2&3\\1&1&1&1\\2&1&1&3\\1&2&1&1\end{pmatrix},
 \qquad
 N=\frac15\begin{pmatrix}-2&3&1&0\\0&-5&0&5\\1&11&-3&-5\\1&-4&2&0\end{pmatrix}.
 \tag{F4}
\]
Multiplication gives \(NT=I\). The nonzero diagonal entries in \(N\) preclude any graph interpretation. Here adding one proper shore realizes the full bound at **every** column with \(H=L^1\), whereas even the maximum of forward and transposed reverse \(L^2\) misses entry \((1,1)\) by \(1/12\).

At root zero take \(R_{0:}=0\), possible because \(T_{00}=0\). For root 3 use \(R_{3:}=e_0^\top/3\), and at root 2 use \(R_{2:}=e_0^\top/2\). The resulting nonnegative actions have zero coordinate at their root by (F4). Thus rows \(0,2,3\) reach \(T\) at depth two. At root 1 write \(R_{1:}=(a,0,b,c)\). Then
\[
 2a+b+2c=1,\qquad 3a+3b+c\le1,\qquad c\ge1/4
 \tag{F5}
\]
by the zero at 1 and nonnegativity at 3, which imply \(4c\ge1+3b\). At root 3 the slack \((d,e,f,0)\) has \(3d+e+3f=1\), so its cost \(2d+e+f\) against column 1 of \(T\) is at least \(1/3\). The choice \(f=1/3\), \(d=e=0\) is feasible. Thus \((T-L^1)_{31}=1/3\), and (F5) forces a depth-two gap at least \(1/12\) at \((1,1)\). It is attained with \(a=c=1/4,\ b=0\), for which the action is \((3/4,0,1/4,0)\).

For the transpose, row 1 slack \((a,0,b,c)\) satisfies \(a+b+c=1\) and \(2a+b+3c\le1\) by the action's coordinate 2. Hence \(b=1\), feasible with action \(e_3\). At transpose root 2 the slack \((d,e,0,f)\) satisfies \(2d+e+3f=1\), so its cost \(d+e+f\) against column 1 of \(T^\top\) is at least \(1/3\), attained by \(f=1/3\) alone. Transpose roots 0 and 3 admit zero slack and \(e_0^\top\), respectively. Thus reverse \(L^2_{11}=2/3\).

Finally take the unnormalized shore law
\[
 u^\top=(3,0,0,1)=(e_1+e_2-e_0)^\top T,\qquad
 u^\top N=(0,1,1,0).
 \tag{F6}
\]
Dividing by four and buying four units uses exactly the budgets of 1 and 2 together. The reward is \(u_j+L^1_{0j}=T_{1j}+T_{2j}\), as row zero was already exact. Fill budgets 0 and 3 with the actions above. The reward equals the upper bound \(\sum_i T_{ij}\) for every \(j\) with this one packing. Its total over columns is \(23\). This demonstrates a strict gain from additional shores in the unrestricted matrix calculus. It does not assert that the gain occurs on a free failure.

### 9.2. Separating the assumptions in the controls

A nonfree induced-minimal failure with an actual simple adjacency matrix can only be a chordless directed cycle of length at most \(q\). Indeed take a shortest forbidden cycle. Its vertex set already fails by uniform input since \(1+q\) exceeds its length. It must span, and any extra chord would create a shorter cycle. Conversely such a cycle fails and every proper nonempty induced graph has a sink. This explains the limitation of the graph controls. In particular the cycle in (F2) has \(r=-1\) in §4, precisely where the use of \(n\ge q+1\) in Theorem 4.1 matters.

Two further comparisons test the signs of the inverse.

* Add \(0\to h\) to \(I(qd+1,d)\), \(d+1\le h\le qd\). This breaks freeness since the forward return has length \(\lceil(qd+1-h)/d\rceil\le q-1\). The centered matrix satisfies \(N\mathbf1=qe_0\). It is invertible. Indeed if \(Nz=0\), left multiplication by \(\mathbf1^\top\) gives \(qz_h=0\) by the original column sums. Hence the original centered matrix kills \(z\), making \(z\) constant by invertibility of the original \(M\), and thus zero. The special column \(T_{:0}=\mathbf1/q\) therefore holds exactly. For the 140 choices in the table every inverse has a negative entry. These controls meet the exceptional degree and column identities, without the entire inverse condition.
* For a **free** comparison take the directed \(g\)-cycle with \(0\to z\to\{1,2\}\) added. Every new cycle has length at least \(2+g-2=g\), and uniform core laws extended by zero certify equality. The last centered row has sum \(q-1\) on old columns and the last centered column has sum \(-1\) on old rows. Thus \(T_{:z}=(\mathbf1_g^\top,0)^\top/(q-1)\) and \(T_{z:}=(-\mathbf1_g^\top,0)\), with the first expression denoting the concatenated column. For invertibility, left multiplication of a putative kernel equation by the old all-ones row extended by zero first forces zero at \(z\), then the old kernel forces a constant on the cycle, and finally the new row forces zero. This graph meets the local zero-diagonal product and walk congruence (6.4) at \(z\), by the rank-one and truncation proof there, but has the wrong sign on its inverse row. The rank-one formula is valid here since both \(N,M\) are invertible. The displayed positive and negative parts are essential.

### 9.3. Reproducibility

The [standalone verifier](verify_astra_datg74.py) uses integer bit sets, fraction-free elimination and rational Gauss–Jordan solves. The interval search checks the computed column directly in the original equations. For the small packing problems it enumerates supports and binding columns of the sign regions. With support size \(m\) at least \(m-1\) independent binding columns together with normalization are necessary at a vertex, by the two-sided perturbation argument after (F3). Conversely all retained candidates are checked against their original signs and internal bounds. The bound for each packing is verified by feasible column prices evaluated on every vertex, or by the exact inverse upper bound with a matching feasible packing. No spectral radius is inferred from numerical approximation.

| Calculation | Finite range and checks |
|---|---|
| §2 interval perturbations | \(q=3,4,5\), \(d=2,3,4\), all 7,884 free trials in §2.1. No positive probability column equalizer. |
| §2 models | \(3\le q\le8\), \(t=1,2\), all \(1\le C\le q-2\) in the periodic model, 42 constructions. Also \(1\le d,k\le3\) in the 54 outer interval controls. Every minimum deletion is checked in both orientations, with disjoint return lists through degree three. |
| §§3–6 and §9.2 | Forbidden cycles \(2\le q\le12\). Pointwise and trace identities, Schur deletions, and each replacement of the exits of 0 and 1 by \(0\to j,\ 2\le j<q\) in the signed test. For the extra-vertex free control, the inverse signs and local product through modulus \(q^{q+1}\), plus the skew rank of the core, over the same range. Chords at \(2\le q\le8,\ d=2,3\), all 140 choices. |
| §7 | Equality cycles \(2\le q\le10\). Two fans with \(2\le q\le9,\ k=4q+8,4q+11\), orders 66 through 855. Original loads, signed correction, modules inside every possible predecessor row, distances, reverse ranks, equitable distinctions and the alternate menu. |
| §8 | Equality cycles \(2\le q\le9\). Phases with \(2\le q\le5,\ L=2q+3,2q+4\), orders 1,148 through 4,648. Actual exit masks, whole-group incidences, leader paths, all policy row alternatives and the four-law comparison. The common vector checks all policies without enumerating their Cartesian product. |
| §9.1 | Cycle depths 1 through 4 at \(2\le q\le12\). Through \(q=6\) all 142 distinct sign-region vertices in total and all 119 nonempty arc deletions, comparing Woodbury with independent inversion. Both orientations of (F4), including \(11/12,2/3\) and the joint reward 23. |

Run from the repository root.

~~~bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg74_prime_positive_tight_rigidity_and_woodbury_strike5_allq/verify_astra_datg74.py
~~~

The timed run on this host exited 0 with zero warnings in 12.24 seconds and used 17,724 KiB peak resident memory. A directory scan found no bytecode cache. These measurements refer only to the finite verification.

## 10. The surviving problem

**Prime equality.** The obstruction at a unique minimum is exact by (1.4). The search and Theorems 2.1–2.3 neither construct nor exclude a general prime irregular positive tight graph for \(q\ge3\). A two-level law cannot have a unique minimum, even without primeness. The common-heavy interval extension has a divisor obstruction for every number of added vertices of the prescribed type. Neither a restriction on equalizers nor a finite negative search decides the existence problem outside these hypotheses. The tournament sequence of Pillar 70 already refutes the original universal question at its lower endpoint. Above that endpoint, a resolution of the minimum test by counterexample must exclude successful tied minima in both orientations, as well as check the other hypotheses in §1.2.

**Minimum failures.** The cover obstruction (4.1) concerns the incidence of the excess rows, beyond their number. The degree and dispersion bounds can be combined point by point, yet they are lower bounds on the reciprocal margin. Even a large finite such bound permits a smaller positive margin. The zero-diagonal alternative is severely restricted by (6.1)–(6.5) and Theorem 6.2. Its consistency with all the graph and inverse requirements is open. Ruling out smaller discrepant prime equalities would give a positive trace bound and exclude this branch. Ruling out prime graphs with distinct positive tight laws also at the current order would remove the remaining \(r=0\) profile. Neither implication rules out \(r>0\) with positive trace.

**Which certificates distinguish the two families?** Here a menu consists of the specified deletion rows. The signed test also uses the fixed uniform seed for the fans. The partition comparisons include optimization over the averaging law.

| Test | Two fans of §7 | Phases of §8 |
|---|---|---|
| All-vertex uniform dual | Fails | Fails |
| Any one row of the displayed menu | Fails | Fails |
| Pillar 70, Theorem 3, genuinely overloaded singleton rows | Fails on the displayed rows, succeeds on a different pair | No such row anywhere |
| Pillar 70, Theorem 4, hitting obstruction | Fails on the displayed menu | Fails on the displayed menu, succeeds on another menu |
| Pillar 60, B.1 first version | Fails | Fails |
| B.1 second version | Fails for \(q>2\), passes at the endpoint | Fails for \(q>2\), passes at the endpoint |
| Pillar 60, C | Passes | Passes |
| Optimized split (8.4) on the displayed rows | Fails even with the uniform seed added to the convex hull | Passes strictly, requires every label |
| Signed correction (7.2) with the displayed singleton rows | Passes | No overloaded singleton inputs |

In particular these families give no separation from C. A failure of the rank test on one menu gives no conclusion about unrestricted choices of shores. A single nonoverloaded singleton row, when available, makes a spectral calculation unnecessary.

**The exact spectral bottleneck.** On any free graph with passing proper induced subgraphs and order greater than one, choose one loss maximizer per deletion. If all overloads are positive and \(\rho(R)<1\), (1.5) constructs a failure. Conversely an induced-minimal failure makes **every** such selection subcritical. Equivalently a universal proof must produce a nonoverloaded row or rule out a positive vector \(x\) with
\[
             t_i x_i>\sum_j Z_{ij}x_j\qquad\text{at every root}. \tag{10.1}
\]
Indeed strict domination gives a contracting scaled maximum norm, and radius below one gives \(x=(I-R)^{-1}\mathbf1\). At a minimum the signed correction must fail for every seed and subcritical block, and every shore split must have a policy of radius below one. Optimizing the seed over arbitrary laws would simply allow an already successful dual. The missing step is a graph-forced choice of rows, capacities or a controlled seed that violates these simultaneous restrictions. The inverse controls show why discarding freeness, even while retaining an entire family of packing bounds, is insufficient. **Unrestricted weighted and literal Caccetta–Häggkvist remain open.**
