# Positive equality, fractional covers and repaired contractions

**Pure DATG · Pillar 83 · Seventh all-cutoff investigation**

## Abstract

On more than one vertex a common positive tight law has largest atom at most \(1/(q+1)\). At equality the graph splits into a cyclic substitution. A sharp layer inequality measures the discrepancy needed to exceed the same bound with two different laws. For \(q\ge3\), a strong discrepant example at order \(2q+1\) would need at least three levels and primitive range at least \(3q\) on **each** side. At order \(3q+1\) two levels cannot give a prime irregular common law. An arbitrary simultaneous rewiring of the last interval jump is rigid under a one-sided degree floor.

At a minimum failure the ordinary excess packing has explicit global and rooted witnesses. A diagonal version has an exact signed optimum. The simultaneous zero-diagonal case obeys a modular restriction on the exceptional vertices that can be iterated through \(q-1\) digits. We derive small-excess exclusions and a power-of-\(q\) lower bound for two exceptional vertices.

An affordable cover gives a constructive spectral test using only selected deletions. Extending the bare cover implication to all free graphs, even strong prime graphs with affordable covers in **both** directions, is equivalent to unrestricted weighted CH. A second certificate resolves a class of contraction repairs by a capacitated bipartite network. Both have exact equality tests. No prime irregular positive tight example above the tournament endpoint was found. Prime discrepancy, prime common-law irregularity and general CH remain open.

## 1. Setting and inputs

Write \(q\ge2,\ g=q+1\). A free digraph is finite, nonempty, simple, and has no positive closed walk of length at most \(q\), equivalently no cycle of those lengths. Use tail rows \(A\), successors \(O_i\), predecessors \(I_i\), order \(n\), arc count \(e\), and column probabilities. For a vector \(x\), write \(x(S)=\sum_{i\in S}x_i\). Set
\[
 M=I+qA,\quad N=M-J,\quad J=\mathbf1\mathbf1^\top,\qquad
 v=\max_{w\in\Delta}\min_i(Mw)_i
 =\min_{p\in\Delta}\max_j(M^\top p)_j.                         \tag{1.1}
\]
We use finite minimax and finite LP duality with attainment. A dual is a probability with \(N^\top p\le0\). Passage means \(v\le1\). Strict failure means \(Nx>0\) for some \(x\ge0\). Primitive weights of a rational probability are obtained by clearing denominators and dividing by the gcd. A positive tight pair satisfies \(Mw=M^\top p=\mathbf1\) with \(p,w>0\). Pairing with a positive opponent forces every optimal constraint to bind. The solutions are unique since \(M\equiv I\bmod q\), also on principal sets. No coordinate of either solution can vanish since every adjugate numerator is \(1\bmod q\). A module has identical external incidences in both directions at all its members. Prime excludes proper nonsingleton modules. Nonnormality means \(AA^\top\ne A^\top A\).

We use the following established inputs with their original hypotheses. Links are relative to this report.

* [Pillar 70, \1–2 and Theorem 3](../astra_datg70_deletion_loss_eta_and_simplex_strike4_allq/report.md) gives the game reduction, deletion prices and the principal spectral alternative. On \(C_i=V\setminus\{i\}\) a deletion law \(u^i\) is a probability supported there with internal loads at most one. Write
\[
 (u^i)^\top N=t_i e_i^\top-Z_{i:},\quad Z_{ii}=0,\quad Z\ge0,
 \qquad t_i=q u^i(I_i)-1,\quad \eta_i(u^i)=q-1-t_i+Z_{i:}\mathbf1. \tag{1.2}
\]
  The optimized loss is the maximum. A nonpositive overload gives a dual. For positive overloads on \(F\), a mixture passes iff \(\rho(R_F)\ge1\), \(R_F=(Z_{ij}/t_i)_{i,j\in F}\).
* [Pillar 71, (3), Theorems 2.1–2.2 and 4.1](../astra_datg71_two_cell_bipartite_and_low_color_quotient_ch_allq/report.md) supplies the equitable compression, bipartite bounds and two-orbit theorem. In particular the only strong sinkless bipartite graph with value one is the \(g\)-cycle when \(g\) is even.
* [Pillar 74, \1–6](../astra_datg74_prime_positive_tight_rigidity_and_woodbury_strike5_allq/report.md) is the starting point throughout. A **minimum** minimizes order among free failures and then arc count at that order. Both orientations are minima. The graph is strong and prime with both open antichains, diameter \(q\) and every arc on a \(g\)-cycle. At even an induced-minimal failure,
\[
 T=N^{-1}\ge0,\quad T_{ij}>0\ (i\ne j),\quad X=T\mathbf1,\quad
 Y=T^\top\mathbf1,\quad B=\mathbf1^\top X,\quad
 (w,p,v)=(X/B,Y/B,1+1/B).                                      \tag{1.3}
\]
  At a minimum \(qT_{ji}\ge1\) on \(i\to j\), and \(Y_i>d_i^+-1,\ X_i>d_i^--1\) by (3.1)–(3.3) there. We invoke the two-level grid, the counting and descent theorems, the signed star rule and the zero-diagonal identities below. No minimality is tacitly imposed on a positive tight graph.

At any positive tight pair \(n\equiv1\bmod q\) by summing the adjugate numerators. Write \(n=qd+1\). Then \(\sum p_i d_i^+=\sum w_i d_i^-=d\) by summing the equalizations. A constant outdegree is equivalent to uniform \(w\), and a constant indegree to uniform \(p\). For \(q=2\) orientation gives \(x^\top N x\le0\) on nonnegative \(x\), ruling out failure. The positive-equality exclusions below specify when they need \(q\ge3\).

## 2. A cut inequality for distinct laws

**Theorem 2.1.** At a positive tight pair on more than one vertex, let \(a=w_i,\ c=p_i,\ b=(1-a)/q,\ d'=(1-c)/q\), and put \(V_0=\frac12\|w-p\|_1\). At every root
\[
 q V_0\ \ge\
 (1-\min(a,c))\big((q+1)\max(a,c)-1\big).                        \tag{2.1}
\]
For \(q\ge3\) equality at any root forces \(p=w,\ a=c=1/g\). For a common law, at every \(q\ge2\), equality at a root forces a cyclic substitution with all \(g\) slots of mass \(1/g\), the root alone in its slot, and positive tight conditional laws in every slot. Conversely such a substitution with common conditional laws has equality at its singleton slots.

**Proof.** Use the positive distance layers \(L_1,\ldots,L_{q-1}\) from \(i\), and put all remaining vertices except \(i\) in \(L_q\), including unreachable points. Write \(P_j=p(L_j), W_j=w(L_j)\) and \(S_j=\bigcup_{k\le j}L_k\). We have \(W_1=b,\ P_q\ge d'\) since \(I_i\subseteq L_q\). Put flow \(p_x w_y\) on \(x\to y\). Outflow minus inflow at \(x\) is \((p_x-w_x)/q\). For \(j<q\), the root contributes \(cb\) into \(S_j\) and takes nothing back. Every forward crossing of the cut in the graph with the root removed is from \(L_j\) to \(L_{j+1}\). Therefore
\[
 P_j W_{j+1}\ \ge\ cb+(p(S_j)-w(S_j))/q.                       \tag{2.2}
\]
In fact the difference is exactly the mass of missing ordered pairs across these successive layers, plus the total backward flow across the cut outside the root.

The arithmetic means of \(P_1,\ldots,P_{q-1}\) and \(W_2,\ldots,W_q\) are at most \(d'\) and exactly \(b\). By AM–GM some product in (2.2) is at most \(bd'\). Since \(w(S_j)-p(S_j)\le V_0-(a-c)_+\), we get
\[
 V_0\ge (a-c)_+ + q b(c-d'),
\]
which expands to (2.1) in both orders of \(a,c\).

At equality all products are at least \(bd'>0\), so both means and both AM–GM comparisons bind. Thus \(W_j=b,\ P_j=d'\) at all levels, every prefix realizes the same discrepancy, and every cut binds. For \(q\ge3\) subtract the first two prefix discrepancies to obtain \(b=d'\). Hence \(a=c\), the discrepancies vanish and \(V_0=0\), forcing \(a=1/g\). With a common law the same conclusion follows directly for \(q=2\). Positivity and the exact cut gap give complete successive joins and no backward arcs between layers. Both root incidences are complete on their prescribed layers by their masses. The two equations restricted to each layer, subtracting the next or previous mass contribution \(q/g\), give the claimed conditional laws. Conversely projection of a short closed walk would give a short return in a slot or on the outer cycle, and substitution of the conditional laws checks both equations. \(\square\)

Thus in a prime common-law example larger than \(g\) all atoms are strictly below \(1/g\). A singleton row would require \(w_i+qw_j=1\), impossible, and likewise for a singleton column. With both laws different the right side of (2.1) gives a strict discrepancy cost. This also limits asymmetric perturbations with small denominator.

**Proposition 2.2 (twisting joins).** Start from a substitution of strong positive tight children, including possible singletons, in a positive tight base, with common product law \(w\) on the whole graph. Preserve the interiors and allow arbitrary omissions or reversals of the cross pairs, with no new unordered pairs. If \(q\ge3\), freeness and preservation of this common law force every child to remain a module.

**Proof.** The sum of \(w_iw_j\) over arcs equals \((1-\sum w_i^2)/q\), so positivity forbids even one omitted pair. An outsider completely joined to a child must see it in one direction. Otherwise a path in the child from a vertex hit by the outsider to a vertex hitting it crosses the two parts by an arc closing a triangle. Apply this to every outsider. The product law assertion for the starting construction follows by multiplying each internal score by its slot mass and adding the external score. \(\square\)

This proposition fixes the law. The search in §5 also allows the law and the underlying pairs to change.

## 3. Small order and primitive weights

### 3.1. The degree reduction

We record the ball fact used here, in the form of [Pillar 22, Theorem 2.2](../astra_datg22_multicover_trace_hypergraphs_and_minimal_rigidity_allq/report.md). In a free graph of minimum outdegree at least \(b=2,3\), \(q\ge b\), each positive forward ball of radius \(k\le q\) contains at least \(bk\) points.

Here are details for self-containment. Trim to \(b\) exits. Use least failing \(k\) over cutoffs at least \(\max(k,b)\), exact layers \(S_i\), positive balls \(X_i\), \(F=X_{k-1}, Z=S_k\). The first layer is acyclic, so a sink there forces \(|S_2|\ge b\). If \(k>b\), each \(x\in S_1\) reaches at least \(b(k-1)\) points other than itself in \(X_k\) through \(k-1\) steps, hence misses at most \(b-2\) other points. These paths stay in \(F\) before their last step, so all predecessors of \(x\) in \(F\) are missed by girth. Peel vertices of \(S_1\) with no incoming arc from the remaining \(F\). A surviving vertex misses all peeled points, as does the last peeled vertex for all earlier points. Thus not all can peel. A source in the remaining first layer has a predecessor in the remaining \(F\). This contradicts the missed-point bound for \(b=2\), proving that case.

For \(b=3,k=3\), write \(|S_2|=3+t\). If \(|X_3|\le8\), then \(0\le t\le2\) and the induced \(X_2\) has outdegree at least \(1+t\), with degree three on \(S_1\). For \(t=2\) its two-step bound at a vertex with at least three predecessors needs \(1+6+3\) points by girth. For \(t=1\) use the degree-two bound and an indegree of at least three, needing \(1+4+3>7\). For \(t=0\) each sink in \(S_1\) hits all \(S_2\), and each sink in the acyclic \(S_2\) sends back to \(S_1\). The head of any back arc must be at distance at least two inside \(S_1\) from its nearest sink. Thus the three points form a directed path without a skip, with unique source \(a\), and all back arcs enter \(a\). Now \(a\) hits at least two of the three points in \(S_2\). A shortest return from \(a\) through \(S_2\) exists by following exits to a sink, and uses at most two points there, a contradiction.

For \(b=3,k>3\), peeling and the one missed point show that no point peels and a first-layer source \(a\) has exactly one predecessor \(x\) in \(F\). Also \(Z\ne\varnothing\), since otherwise a vertex of indegree at least three in \(F\) and its \((k-1)\)-ball would require \(3k+1\) points. On \(X_k-\{x\}\) redirect exits to \(x\) from \(F-\{x\}\) into \(a\) and give every point of \(Z\) exits precisely \(S_1\). No collision or loop is possible by uniqueness and orientation. A cycle through \(Z\) costs at least \(k\) by layers. Any other simple cycle uses at most one redirection, expandable by one step. Thus the new graph is \((k-1)\)-free. Its order is at most \(3k-2\). A point of \(Z\) misses all \(Z\) in its positive \((k-1)\)-ball, so \(|Z|\le1\). Every indegree is at most three by the \((k-2)\)-ball bound and therefore exactly three. But each of the other two first-layer points has at most one old predecessor in \(F\) and at most one from \(Z\), impossible.

**Corollary 3.1.** At order \(bq+1\), \(b=2,3,\ q\ge b\), either minimum degree at least \(b\) forces both degrees identically \(b\). Indeed each opposite degree is at most \(b\) by the \((q-1)\)-ball and double counting finishes. At order \(g\) a strong graph is just the cycle since every chord shortens it. In particular a prime common-law irregular example needs \(n\ge3q+1\), and any irregular example there has both minima at most two.

### 3.2. The two-level classification at \(2q+1\)

**Theorem 3.2.** For \(q\ge3\) at order \(2q+1\), a strong positive tight graph with two levels on either side is the \(g\)-cycle with one point replaced by a \(g\)-cycle, with complete joins. In particular both laws agree.

**Proof.** Use reversal to work with \(w\). Write the primitive entries as \(b<a\), with multiplicities \(l,h\) in \(L,H\). By Pillar 74, Theorem 2.2, \(a=b+qt,\ t\ge1,\ l\ge a,\ h\ge b,\ \gcd(b,q)=1\). Thus \(t=1\). For \(s_i=d_i^+-2\),
\[
 b s_i=h-[i\in H]-q|O_i\cap H|,\qquad
 a s_i=q|O_i\cap L|-l+[i\in L].                               \tag{3.1}
\]
Some row is a singleton by the strict degree variation about two. It hits \(H\) by the first equation. Write \(e_0=1\) for a high singleton tail and zero otherwise. Then \(h=q-b+e_0,\ l=q+b+1-e_0\), fixing the type of every singleton tail.

If \(e_0=0\), high tails have \(s_i\ge0\) and hit only lows. Lows have \(s_i\equiv-1\bmod q\) and \(s_i\le h/b\le q-1\). Apart from singleton exits to highs the only possibility is \(b=1,s_i=q-1\), hitting every other low and no high. At most one such tail exists by orientation. If none exists the graph is bipartite, excluded by Pillar 71, Theorem 2.2. Otherwise this tail receives from a high by strength, and that high receives from a different low, closing a triangle.

If \(e_0=1\), all low tails have \(s_i\ge0\), so \(h<q\) would preclude all exits from low to high. Hence \(b=1,h=q,l=g\). Each low has \(s_i=0\) or \(q\), and \(q\) would require \(q+2\) low targets. Each thus hits one low and one high. The lows form a \(g\)-cycle internally by freeness. High tails have either one high exit alone or all lows as exits. Starting at the high successor of a low and following high exits must lead to an all-low sender by acyclicity. At least \(q-1\) internal steps are necessary to avoid a short return to the starting low. The path therefore spans \(H\), with every low hitting its first point. This is exactly the substitution stated. Uniform slot masses \(1/g\) split equally inside the expanded slot check both equations and give uniqueness. \(\square\)

### 3.3. Three successive levels

**Theorem 3.3.** In a strong positive tight graph at \(2q+1\) with \(q\ge3\), neither law can have exactly the three primitive entries \(b,b+q,b+2q\).

**Proof.** Denote levels \(0,1,2\) by \(L,U,H\) of sizes \(l,m,h\), and work with \(w\). There is a singleton tail of level \(e_0\). It hits \(H\). Indeed an exit sum at any two rows differs by at most two primitive units, and some row hits \(H\). Since \(q>2\) a lower singleton target is impossible. Equating total primitive mass with the singleton score, then comparing any row of level \(k\), outdegree \(D\) and sum \(K\) of its target levels gives
\[
 l=h+b+1-e_0,\quad m=2q-2h-b+e_0,\quad
 b(D-1)=q(2-K)+e_0-k.                                        \tag{3.2}
\]
Thus \(K\le2,\ \gcd(b,q)=1\), and all singleton tails have level \(e_0\).

For \(b\ge3\), reducing modulo \(b\) fixes a unique \(K\) for each class, and the three values form a permutation. Level \(e_0\) sends only to single high targets, so \(e_0\ne2\). For \(e_0=1\) lows require \(K=1\) to avoid being closed. Their internal degree \((q+1)/b\) must equal one by the degree-two ball bound and \(l<2q+1\). But \(b=q+1\) cannot divide \(2q-1\), required by \(K=0\) at highs. For \(e_0=0\), highs require \(K=1\) to avoid closure of \(H\cup L\). Thus \(b\mid q-2,\ b\mid 2q-1\), giving \(b=3,\ q=3r_0+2,\ r_0\ge1\). Each low hits one high, each high one middle and \(r_0\) lows, each middle just \(2r_0+2\) lows. Now \(m=6r_0+1-2h,\ l=h+4\le3r_0+4\). The three-step relation \(L\to H\to U\to L\) has outdegree \(2r_0+2>l/2\), forcing a loop or digon by counting. For \(r_0\ge2\) either return is forbidden. For \(r_0=1\) strength gives \(m\le h\) since only highs hit middles, forcing \(h=3,m=1\). The unique middle's low successors give a loop in the relation.

For \(b=2\) the cutoff is odd and (3.2) gives \(l\le q+1\), with \(l\le q\) when \(e_0=2\). For \(e_0=0\) lows are singleton tails, since the other possible \(K=0\) requires \(q+1\) low exits. Highs must have \(K=0\) by parity and sign. Thus \(L\cup H\) is closed. For \(e_0=1\) lows have \(K=1\) by parity, giving internal degree \((q+1)/2\ge2\), impossible. For \(e_0=2\) the highs cannot have \(K=0\) by the size of \(L\), so are closed.

For \(b=1\), \(l\le q+1\) when \(e_0=0\) and \(l\le q\) otherwise. If \(e_0=0\), each middle has \(K=1\) since \(K=0\) requires \(2q\) low targets. Hence \(m\ge q+1\) by a cycle, and \(l\ge q-1\). As \(h=l-2\), this gives \(q\le4\), and \(h>0\) forces \(q=4,h=1,l=3\). Every low must then be a singleton since \(K=1\) requires \(q\) low targets. The high must hit a low, a digon. If \(e_0=2\) some high is nonsingleton by strength. It needs \(K=1\) and \(q\) low targets, giving \(l=h=q,m=1\). Each low must therefore have \(K=2\) with one high and two low targets, violating the degree-two bound.

Finally take \(b=1,e_0=1\). Each low has either one high and one low target or two middle targets, since \(K\le1\) would need too many lows. Each high has one middle and \(q-1\) low targets. Hence \(l\ge q-1\). At \(l=q-1\) all highs hit all lows and each middle is a singleton to a high. Either low type closes a digon or triangle. At \(l=q\), \(h=q-1,m=2\). Each high misses exactly one low, so at most one low can send to it. Some low sends to both middles. Neither middle can be nonsingleton, as it would hit all lows. Both thus hit highs, and each high so hit must miss every low sending to both middles to avoid a triangle. There is exactly one such low and at most \(h-1=q-2\) highs available to the other \(q-1\) low senders, a contradiction. \(\square\)

Combining these results, any irregular prime or discrepant strong positive tight graph at \(2q+1\) has both minimum degrees one, both maximum degrees at least three, and on each side at least three levels with primitive range at least \(3q\). Indeed entries are congruent modulo \(q\), and Corollary 3.1 rules out a uniform side. For a prime irregular graph the common-law case at this order is excluded altogether by Theorem 2.1.

### 3.4. Two levels at the next order

**Theorem 3.4.** A strong prime positive tight graph with a nonconstant common law at \(3q+1,\ q\ge3\), needs at least three levels.

**Proof.** By §2 and the mean degree, each minimum is two. In the grid of Pillar 74 the step \(t\) divides the deviation \(2-3\), hence \(a=b+q\). Use (3.1) with \(s_i=d_i^\pm-3\ge-1\) in either direction. Write \(k,j\) for high and low counts, respectively. At a degree-two row \(k=1\) or 2.

* A high tail with \(k=2\) gives \(l=a\). At every high vertex \(j\) is divisible by \(a\) in both directions, making the lows a module.
* A low tail with \(k=2\) gives \(l=a+1,h=2q-b\). Each low has \(j=0\) or \(a\) in each direction. An internal arc would force its tail to hit all other lows and each of them to receive from all others, contradicting orientation among those others. Thus all low deviations are \(-1\). Highs have \(k\le1\) since \(k=2\) gives \(bs_i=-b-1\). For \(b>1\) coprimality fixes \(k\) and hence high deviation \(C\). The mean equation \(ahC=b(a+1)\) is impossible modulo \(a\). For \(b=1\) the high deviation is at least \(q-2\), and \(ah(q-2)>l\), again impossible.
* A low tail with \(k=1\) gives \(h=q-b,l=2q+b+1\). All highs have \(k=0,\ s_i=C=(h-1)/b\). Lows have \(k\le1\), necessarily one for \(b>1\) by coprimality. Count entrances to highs using the same high formula in reverse. Then \(h(3+C)\le l\), with equality for \(b>1\). Using \(h=bC+1,\ q=b(C+1)+1\), this says \(bC(C+1)+C\le3b\). Equality is impossible for \(b>1\) by separating \(C=0,1,\ge2\). For \(b=1\) only \(C=1,q=3,h=2,l=8,a=4\) remains, attaining the forbidden maximum \(1/g\).
* A high tail with \(k=1\) gives \(h=q+1-b,l=2q+b\). For \(b>1\) the low equation precludes \(k=1\) by divisibility and \(k\ge2\) by \(s_i\ge-1\), contradicting strength. Thus \(b=1,h=q,l=2q+1\). High deviations are \(-1,q-1\) for \(k=1,0\), low deviations \(0,q\) respectively. The highs are acyclic, so at least one has \(k=0\). Their deviation sum is nonnegative. The weighted mean forces exactly one such high and all low deviations zero, in both orientations. The highs therefore form one path \(H_0\to\cdots\to H_{q-1}\). Each low receives from one high and sends to one high, with two internal neighbors in each direction.

  A bridge \(H_i\to u\to H_j\) via a low with \(j\le i\) must have \((i,j)=(q-1,0)\) by freeness. The \(q+2\) low predecessors of \(H_0\) thus coincide with the low exits of \(H_{q-1}\). Call this set \(B_0\). Each earlier \(H_i\) sends to one remaining low \(T_i\), which must hit \(H_{i+1}\) since the resulting bijection from \(0,\ldots,q-2\) to \(1,\ldots,q-1\) strictly increases each index. An arc from \(B_0\) to \(T_1\) closes in \(q\) steps via \(H_2,\ldots,H_{q-1}\). An arc \(T_i\to T_1\) for \(i>1\) closes in \(i+1\) steps. Thus \(T_1\) has at most one low predecessor, impossible. \(\square\)

## 4. Skew rank, arithmetic and stable colors

**Theorem 4.1.** Put \(K=A-A^\top\) and \(H=M^{-1}\). At positive equality
\[
 p-w=qH^\top K w,\quad H-H^\top=-qH^\top K H,\quad
 \det M\equiv1\pmod {q^{q+1}},\quad |\det M|\ge q^{q+1}-1           \tag{4.1}
\]
where the last bound assumes \(n>1\). For a strong graph of girth \(l_0\), \(\operatorname{rank}K\ge l_0-\gcd(l_0,2)\). With \(s=|\det M|\) the vectors \(s p,s w\) are integral and congruent to \(\operatorname{sgn}(\det M)\mathbf1\bmod q\). For either side of a discrepant pair,
\[
 s\|K w\|_2\ge\sqrt{2},\qquad
 \|p-w\|_2\ge \frac{q\sqrt{2}}{s\,(1+q\sqrt{\Delta^+\Delta^-})}.  \tag{4.2}
\]
Here \(Kw\) may be replaced by \(Kp\) in the first inequality.

**Proof.** Subtract the two linear systems and use the difference of inverses. Each nonidentity permutation term of the determinant contains a directed cycle of length at least \(g\), giving the modulus. The adjugate gives the integrality and residues. Absolute determinant one is impossible for a positive probability on more than one point. A shortest cycle is chordless and its skew restriction has kernel \(z_{j+1}=z_{j-1}\), giving the rank bound. If \(Kw\ne0\), its pairing with the positive \(w\) vanishes by skew symmetry, so it has both signs. This gives (4.2) by integrality and \(\|A\|_2\le\sqrt{\Delta^+\Delta^-}\), the latter by Cauchy–Schwarz within rows and summation. Reverse for \(p\). \(\square\)

The bound on the determinant is already attained by the \(g\)-cycle for even \(g\), by the two permutation terms. It is a lower bound for discrepant pairs, without a claim of attainment there.

**Theorem 4.2.** In a strong positive tight graph on more than one vertex, refine from one color by retaining the previous color and both neighbor color multisets until stable (directed 1-WL). Color classes carry constant entries of both laws. If their number is \(k\) and the quotient out-count matrix is \(B_0\), then both per-vertex laws have common denominator dividing \(|\det(I+qB_0)|\), which divides \(|\det M|\). For a discrepant pair at least one pair of cells has unequal opposite arc totals. With exactly two cells of sizes \(at,bt\), \(\gcd(a,b)=1\), put \(h_0=\lfloor q/2\rfloor+1\). Then
\[
 t\mid n,\quad \gcd(t,q)=1,\quad
 2t\ge3h_0,\quad
 (\Delta^+-\delta^+)+(\Delta^--\delta^-)\ge a+b .               \tag{4.3}
\]
The size inequality is strict for \(h_0\ge3\). The two cells cannot be orbits of an automorphism group. In particular at prime order, or at order \(2q+1\), discrepancy requires at least three colors. The same lower bound of three holds at \(3q+1\) for \(q\ge3\). The general two-color case remains open.

**Proof.** The constant-on-cells subspace is invariant under both matrices, and the restrictions of \(M,M^\top\) are conjugate transposes by the diagonal matrix of cell sizes. Invertibility and Cramer's rule give the denominator statement. Extending the cell indicators to an integral basis by adding all but one unit vector per cell gives a block triangular integral matrix, proving divisibility. Equal opposite arc totals on all pairs would give identical restricted operators, hence identical laws.

With two cells the cross out-counts are \(bc,ae_0\) for positive integers \(c,e_0\) by counting and strength. Their difference in density is \((c-e_0)/t\ne0\). Apply Pillar 71, Theorem 2.1 to get \(3\le c+e_0\le2t/h_0\). Equality in the upper bound for \(h_0\ge3\) forces equal densities. The out-minus-in degrees on the two cells are \(b(c-e_0),-a(c-e_0)\), giving the spread bound. Also \(n\equiv1\bmod q\). At prime order \(t=1\). At \(2q+1\), \(a+b\) is odd and at least three, so \(t\le(2q+1)/3<3h_0/2\).

At \(3q+1\), (4.3) gives \(a+b<4\) since \(h_0\ge(q+1)/2\). Three cannot divide \(3q+1\), so \(a=b=1,\ t=(3q+1)/2\) and \(q\) is odd. Let the internal degrees be \(r_1,r_2\). In the centered quotient the diagonal deficits are \((t-1-qr_i)/t\), and the cross entries are \((qc-t)/t,(qe_0-t)/t\). All four numbers have the same strict sign by the positive left and right kernel equations. A zero would force them all zero, impossible since \(q\nmid t\). Negative sign forces \(c,e_0\le1\), contradicting distinctness. Positive sign forces \(c,e_0\ge2\). Suppose \(c<e_0\) by relabeling. Both minimum degrees are at most two by Corollary 3.1. From the outdegrees \(r_1+c,r_2+e_0\) and indegrees \(r_1+e_0,r_2+c\) this gives \(c=2,\ r_1=r_2=0\). The resulting strong bipartite graph is excluded by Pillar 71, Theorem 2.2.

For the orbit assertion, the two transitive internal graphs have nonnegative diagonal deficits in the game quotient by Pillar 71, §4. Positive right and left equalizers in the centered two-by-two game then require both cross entries positive unless the matrix is zero. Indeed if a diagonal vanishes, its row and column equations force both cross entries to vanish and then also the other diagonal. The zero matrix contradicts invertibility of the uncentered restriction. In the positive case write \(u,v'\) for the centered cross entries and \(D_1,D_2\) for the diagonal deficits. Pillar 71, (17) gives \(D_i\ge(u+v')/2\), while singularity gives \(D_1D_2=uv'\). Thus \(u=v'\), precluding discrepancy. \(\square\)

More generally if one law has at least \(m\) distinct entries then \(k\ge m\). A nonconstant law forces degree spread at least two in its corresponding orientation by the integral mean. A uniform side of a discrepant pair is still possible in these necessary conditions, and is precisely the type relevant before factor descent in Pillar 74, Theorem 4.2.

## 5. Simultaneous rewiring and a search with broken blocks

**Theorem 5.1.** Fix \(q\ge3,\ d\ge2,\ n=qd+1\). On the labeled circle retain every forward step \(1,\ldots,d-1\). In a free graph with minimum outdegree at least \(d\), the only possibility is the interval \(I(n,d)\), except for \(d=2\) when the steps \(1,q+1\) also work. The latter is the same interval after multiplication by \(q+1\) modulo \(2q+1\). The statement holds with minimum indegree instead by reversing the circle and the graph.

**Proof.** Any additional jump has size \(d+s,\ 0\le s\le q-1\), since its return by old steps must have forward length greater than \((q-1)(d-1)\). Select one such jump at each tail. Start at a maximum \(s=m\) and follow the selected jumps. Put \(S_k=\sum_{j=1}^k s_j\) along this walk. Whenever
\[
 0\le (q-k)d+1-S_k\le(q-k)(d-1),\qquad k\le q,                  \tag{5.1}
\]
old steps (possibly none) close the walk, impossible.

Suppose \(m\ge2\). The first \(k\) with \(S_k\ge q-k+1\) satisfies \(k\le q-m+1\le q-1\), and \(S_k\le q-k+1+m\) by integrality of the previous prefix. The upper inequality in (5.1) holds. For \(d\ge3\), \(m\le(q-k)(d-1)\), giving the lower one too. For \(d=2\) the remaining distance is at least \(q-k-m\ge-1\). To escape we need \(k=q-m+1,\ S_{k-1}=m,\ S_k=2m\).

Write \(r_0=q-m\). After every maximum jump come \(r_0-1\) jumps of size two and then a maximum jump at the tail \(v=i-(m+1)\) modulo \(n\), where \(i\) started the walk. If \(r_0\ge2\), shorten the final two before \(v\) to one. We are at \(v-1\) after \(r_0\) steps with distance \(m+2\) to close in \(m\) steps. A selected jump of size at least three suffices followed by ones. If its size is two we arrive at \(v+1\). This is the successor of the maximum tail \(v-(m+1)\), so has selected jump two. That jump and \(m-2\) ones finish. Thus \(r_0=1\), and the maximum tails are closed under subtracting \(q\), hence are the entire circle.

If \(m=1\), the first \(d+1\) jump must be followed by \(q-2\) jumps of size \(d\). Otherwise the first crossing above occurs by \(q-1\), with \(m\le(q-k)(d-1)\). The \(q\)-th jump must be \(d+1\) or the total is \(n\). Its tail is \(i-d\bmod n\), so every tail is maximal by coprimality, contradicting \(q\ge3\). The case \(m=0\) is the ordinary interval. These conclusions apply to every selector, so an extra choice at a single tail is impossible by changing just that selection. Both intervals are free since \(q\) standard jumps advance at most \(n-1\), and \(2(q+1)\equiv1\bmod 2q+1\) proves the relabeling. \(\square\)

This goes beyond the one-missing-arc theorem in the number of changed rows, with a different hypothesis on the retained arcs. It excludes both the uniform-side discrepancy and the excess row of a minimum at \(r=0\) in this family.

### 5.1. Finite checks

The first search exhausts \(q^{qd+1}\) selectors per entry, with prefix pruning. Assign tails in label order, discarding a jump precisely if there is already a return through \(q-1\) steps. This prunes only impossible extensions. For \(q=3,\ 2\le d\le7\) and \(q=4,5,\ 2\le d\le4\) the labeled survivor counts are two at \(d=2\) and one otherwise. All are prime with uniform equalizers. Here is a primality proof for every standard interval. A pair at shorter circular distance at least two forces the point one step after its first member into any module containing it, since it receives from the first alone. For a consecutive pair \(i,i+1\) the point \(i-d\) distinguishes them. All intervening points distinguish the endpoints by opposite directions. Repeating gives the whole circle.

For the second search we allow arbitrary non-equitable cross wiring. Distribute \(d-1\) increments cyclically from slot zero over \(g\) slots. In slot \(j\) with \(a_j\) increments place \(I(qa_j+1,a_j)\), using a singleton at zero increments. Join consecutive slots completely on the outer cycle. This gives \(qd+1\) vertices in concatenated order with a spanning unit cycle. Projection proves freeness and equal slot masses divided uniformly prove positive tightness. The expanded slots are modules.

Keep the spanning cycle. For trial \(k=1,\ldots,128\) initialize \(s=k+1000d+100000q\). Each draw updates
\[
 s\longleftarrow(6364136223846793005s+1442695040888963407)\bmod2^{64}.
\]
Retain each remaining seed arc in lexicographic order if the upper three bits of the draw give an integer below \(k\bmod8\). List all absent nonloop arcs lexicographically. Shuffle backwards from index \(j=\text{length}-1\) to 1, swapping with the next draw modulo \(j+1\). Insert each arc in that order exactly when safe. An unsafe arc remains unsafe, so every output is saturated. Deduplicate labeled matrices within each line.

| \(q\) | \(d\) | \(n\) | Distinct | Prime | Prime irregular | Positive unit-mass column | Positive tight pairs | Prime irregular pairs |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|3|3|10|101|47|47|1|1|0|
|3|4|13|115|44|44|1|1|0|
|3|5|16|108|59|59|1|1|0|
|3|6|19|118|55|55|1|1|0|
|3|7|22|126|48|48|1|1|0|
|4|3|13|104|30|30|1|1|0|
|4|4|17|120|18|18|1|1|0|
|5|3|16|108|18|18|1|1|0|
|5|4|21|122|11|11|1|1|0|

Irregular means at least one varying degree sequence. The table is a deterministic sample. It excludes neither unsaturated graphs nor other saturated completions. For the finite primality test close each pair under all outside vertices distinguishing a current member from the first member by incoming or outgoing incidence. Every module containing the pair contains the closure by induction, and a stabilized closure is itself a module. Thus all closures being full is necessary and sufficient. The solves use fraction-free elimination with nonzero leading minors by reduction modulo \(q\), followed by checking the original equations. The searches found no new irregular positive tight prime to which Target 3 could be applied. The starting substitutions admit the deletion laws of Pillar 74, §2.5 at every minimum leaf. To see this, replace the conditional law of the deleted slot by its interval deletion dual, leaving all external loads unchanged. Its slacks lie on the minimum level. Formula (1.4) there gives \(\eta_i=q-1\) in both orientations at every such minimum. On the regular intervals the same equality follows immediately from constant degree whenever the deletion law exists.

## 6. What the packing measures

For the chosen orientation put
\[
 \delta=\min d_i^+,\quad z=A\mathbf1-\delta\mathbf1,\quad
 r=n-1-q\delta,\quad E=\sum z_i,\quad D=\max z_i,\quad H_+=\{i:z_i>0\}.
\]
The reverse quantities use a minus superscript, and \(H_-\) denotes the reverse high set. For \(\delta=0\) there is a sink and passage is immediate. By LP duality
\[
 \tau=\min_{u\ge0,\,Au\ge z}\mathbf1^\top u
     =\max_{\mu\ge0,\,A^\top\mu\le\mathbf1}\mu^\top z.             \tag{6.1}
\]
Unit prices cover, and zero-demand tails can be dropped from a packing. A feasible pair has gap \(u^\top(\mathbf1-A^\top\mu)+\mu^\top(Au-z)\). Optimality of the pair is equivalent to saturation at every positively priced head and tight cover constraints at every positive packing entry. For packing mass \(L\) and unused capacity \(h=\mathbf1-A^\top\mu\),
\[
 \mu^\top z-r=1-h(V)-\delta(L-q),\qquad
 N^\top\mu=(q-L)\mathbf1+\mu-qh .                               \tag{6.2}
\]
These follow by substitution. Thus an excess witness has \(L<q+1/\delta\) for positive \(\delta\). A nonzero packing is itself a dual after normalization precisely if \(\mu_j\le L-q+qh_j\) everywhere. A high objective alone gives no such implication.

**Theorem 6.1 (three packing formulas).** At a positive equalizing pair at value \(v\ge1\) let \(m=\min p\). Then
\[
 \mu=\frac{q p}{v-m},\quad h=\frac{p-m\mathbf1}{v-m},\qquad
 \mu^\top z=r+\frac{(n-r)(v-1)+rm}{v-m}.                        \tag{6.3}
\]
Here \(n>1\). In particular an irregular outdegree at positive equality forces \(\tau>r>0\). At an induced-minimal failure set \(\lambda^i=qT_{i:}^\top/X_i\). Then
\[
 A^\top\lambda^i=\mathbf1+(e_i-T_{i:}^\top)/X_i,\qquad
 z^\top\lambda^i=r+1/X_i.                                       \tag{6.4}
\]
At an arc minimum, if \(I_i\) contains a tail of degree \(\delta\), the cover optimum for the demands with \(i\) removed satisfies
\[
 \tau(D_{\rm graph},z-z_i e_i)\ \ge\ r+(1-qz_iT_{ii})/X_i.       \tag{6.5}
\]

**Proof.** The left equalization gives \(qA^\top p=v\mathbf1-p\) and \(qz^\top p=nv-1-q\delta\). At equality the strict degree variation about the mean makes \(r>0\). Use \(TN=I\) and \(qTz=\mathbf1+rX\) for (6.4). Remove the low tails and \(i\) from \(\lambda^i\). Only column \(i\) could exceed one. Its low predecessor \(k\) removes at least \(1/X_i\) by the arc floor \(qT_{ik}\ge1\). Only \(i\) costs objective, proving (6.5). \(\square\)

At \(r=1\) with simultaneous zero diagonal this forces a cover cost strictly above one after dropping any single demand, with at most one exception. Indeed if \(I_i\subseteq H_+\), then \(\sum_k T_{ik} z_k=T_{i:}\mathbf1_{I_i}\) by (6.4) and the zero diagonal. Strict off-diagonal positivity gives \(H_+\setminus\{i\}=I_i\) and unit demands there. Two such roots in \(H_+\) would give a digon, two outside it identical in-sets, and one of each nested in-sets. These violate the open antichain or orientation. In particular a configuration made coverable by one head on deleting either of two distinct demands is excluded in this branch.

**Theorem 6.2 (diagonal prices).** At an induced-minimal failure, permit signed prices with \((A+I/q)u\ge z\). The unique minimizer, the unique dual and the minimum are respectively
\[
 u_*=\mathbf1-\frac{n-r}{B+1}X,\qquad
 \mu_*=\frac{qY}{B+1},\qquad
 C_*=\frac{rB+n}{B+1}.                                          \tag{6.6}
\]
Imposing \(u\ge0\) increases the minimum strictly iff \((n-r)\max X_i>B+1\). The ordinary \(\tau\) is at least this nonnegative diagonal minimum.

**Proof.** Free primal signs require the dual equality \(M^\top\mu=q\mathbf1\). By (1.3) the displayed solution is positive. Direct substitution gives \(Mu_*=qz\), and summing gives \(C_*\). Positive dual entries force all constraints tight at an optimum, so invertibility gives uniqueness. Nonnegative feasible prices exist, and minimization on a bounded cost sublevel attains the minimum. This proves the strictness test and the final comparison by inclusion. \(\square\)

More precisely at a minimum one can use **any** entrywise floor \(0\le K_0\le T\) in the following constraint on an ordinary cover of cost \(C\):
\[
 (C-C_*)X_i\ \ge\ (u_*)_i-u_i+
 \big(K_0[u+q(Au-z)]\big)_i.                                   \tag{6.7}
\]
Subtract \(N u_*=qz-C_*\mathbf1\) from \(Nu\) and multiply by \(T\). Equality holds exactly where \(T-K_0\) vanishes on all positive entries of the bracket in that row. This retains the original arc and comparison floors of Pillar 74, (3.4)–(3.9), alongside a price gap that is strictly above the counting deficit. It gives no uniform positive lower bound for the failure margin.

## 7. Degree profiles and zero diagonals

### 7.1. Packing across degree levels

**Theorem 7.1.** At a minimum let \(s\) count the singleton out-rows, and put \(H_j=\{i:z_i\ge j\}\) for \(1\le j\le D\). For each \(j\) let \(\alpha_j\) be the largest number of pairwise disjoint exit sets among \(H_j\). Then
\[
 2(E-r)>\sum_{j=1}^D (|H_j|-\alpha_j),\qquad
 \alpha_j\le\min\{q-s,\lfloor n/(\delta+j)\rfloor\}.              \tag{7.1}
\]
In particular when \(\delta=1\), \(2E>3r+1\). When \(E=r+1\), one has \(\delta\ge2,\ |H_+|\le q-1\), and \(D\ge\lceil(r+1)/(q-1)\rceil\). For \(r=0\) necessarily \(\delta\ge4,\ n\ge4q+1\). The assertions apply separately to both orientations.

**Proof.** A packing restricted to any level has entries at most one. Those above \(1/2\) have disjoint exit sets, giving total at most \((|H_j|+\alpha_j)/2\). Sum the bounds using (6.1) and Pillar 74, (4.1). Singleton exits are private by the open antichain, so they can be adjoined to each disjoint list. Any \(q+1\) disjoint rows give a uniform dual, since each column sees at most one selected predecessor. The other bound counts heads. At \(\delta=1\), the first level alone contributes at least \(n-s-(q-s)=r+1\). In particular \(E=r+1\) would require \(r<1\). The case \(r=0,\delta=1\) gives the cycle. In the band \(E=r+1\) the high rows are disjoint by Pillar 74. If there were \(q\), their union would have size \(q\delta+E=n\). Each high vertex then has a high predecessor, yielding a cycle on at most \(q\) vertices. The spread bound follows by summing demands. Finally \(r=0\) at either \(\delta=2,3\) contradicts Corollary 3.1 and the one excess arc forced by Pillar 74, Theorem 4.2. \(\square\)

In particular a minimum with \(E\le r+c\) can have at most \(2c-1\) cumulative missing disjoint representatives in (7.1), and a private arc requires \(r<2c-1\). When \(E=r+1,D=1\) we have \(r\le q-2\). When \(\delta=1,D=1\), also \(E\le n-1=q+r\), so \(r<2q-1\).

There is a useful interaction with signed changes at \(r=0\). Write \(i\) for the unique excess row. In the notation of Pillar 74, §5.2 every other legal head at that tail costs exactly the same \(qT_{ji}=1\) as a present one by (4.5). Thus **every** legal row of size \(\delta+1\) is again a minimum, and every legal row of size \(\delta\) yields a positive tight graph. Indeed the star parameter for a replacement is the old size minus the new one. At equal size it is zero. For the smaller size first go to any legal one-point extension and use (4.5) there. Legal heads are unchanged by modifying exits of \(i\) since the return stops on first reaching \(i\). At most one size-\(\delta\) row can balance all indegrees, since the entering counts from the other tails are fixed. Theorem 5.1 above excludes a retained interval of radius \(\delta-1\) in **every** one of these replacements except possibly that balanced smaller one. The signed exchange applies even when the starting graph admits further safe insertions.

### 7.2. Lifting the two-ended walk congruence

Assume from now to the end of §7 that \(T_{ii}=0\) everywhere. Use the two actual minima \(\delta^+,\delta^-\), write \(z^+,z^-\) for the two excess vectors, and set \(S=H_+\cup H_-\). By Pillar 74, (6.3)–(6.5), in each direction
\[
 \delta^\pm\ge3,\quad r^\pm\equiv1\bmod q,\quad
 E^\pm\ge r^\pm+D^\pm+1,\quad
 q^2\mid 2(n-2),\quad x_i y_i\ \text{is constant modulo }q^{q+1},
 \quad x=M^{-1}\mathbf1,\quad y=M^{-\top}\mathbf1.               \tag{7.2}
\]
Congruences of rationals use denominators prime to \(q\). In particular each support has at least two vertices.

**Theorem 7.2.** Suppose \(S\ne V\). Put \(K=A-A^\top\). If the only vector \(u\) on \(S\) over \(\mathbb Z/q\mathbb Z\) with \(K[V\setminus S,S]u\) constant is zero, then
\[
             q^{q-1}\mid z_i^+,\ z_i^- \quad\text{for every }i.   \tag{7.3}
\]
For \(q\ge6,\ |S|=2\), the hypothesis always holds, and \(E^\pm\ge2q^{q-1}\).

**Proof.** Suppose \(z^+=q^m u,\ z^-=q^m v'\) for \(0\le m\le q-2\), beginning with \(m=0\). Put \(H=M^{-1}\). Multiplication gives
\[
 (1+q\delta^+)x=\mathbf1-q^{m+1}Hu,\qquad
 (1+q\delta^-)y=\mathbf1-q^{m+1}H^\top v'.
\]
Multiply pointwise and use (7.2). After division by \(q^{m+1}\) the vector
\[
 Hu+H^\top v'-q^{m+1}(Hu)\mathbin{\circ}(H^\top v')             \tag{7.4}
\]
is constant modulo \(q^2\). Reduction modulo \(q\) at an ordinary vertex outside \(S\) gives \(u+v'\equiv0\) everywhere. At the ordinary vertices both factors in the product vanish modulo \(q\). Using \(H\equiv I-qA\bmod q^2\), comparison there gives exactly constancy of the restricted skew product modulo \(q\). The hypothesis yields one more factor \(q\) in both vectors. This iterates even for composite \(q\).

For \(S=\{a,b\}\), one distance between them is at least four since the sum is at least \(q+1\), and it is at most \(q\). On that shortest path the point two steps from the start misses both endpoints in both directions. Forward shortcuts contradict minimal length and reverse arcs would close in at most \(q\) steps. Thus the constant is zero. If only one coefficient is nonzero, its vertex has no ordinary neighbor, contradicting the degree floor. If both are nonzero, every ordinary vertex adjacent to one is adjacent to both, since a sole incident coefficient occurs with sign \(1\) or \(-1\). Choose \(z\in O_a\setminus O_b\) by the open antichain. Either \(z=b\) or \(z\to b\), so the distance is at most two. Reversing the roles gives the same bound back, a contradiction. This proves injectivity modulo constants. The two nonempty supports of size at least two now give the claimed excess. \(\square\)

As a numerical consequence of the same proof, when (7.3) holds the spread in each direction is at least \(q^{q-1}\). Also \(n\ge q^{q-1}+\delta^\pm+\delta^\mp+1\) by orientation at a maximum. Outside this regime it suffices to exhibit one nonzero residue vector to defeat the stated rank hypothesis. The proof makes no inference from ordinary real rank alone.

**Theorem 7.3.** Suppose the two minima coincide, with common excess sum \(E\). Then \(E>q\). If \(2E<n\), one has \(E\ge3q/2\), strengthened to \(E\ge2q\) for odd \(q\) or \(4\mid q\). In the same range \(D^++D^-\ge q\).

**Proof.** Write \(s_i=z_i^++z_i^-\), \(\delta=\delta^+=\delta^-\), and \(t=(n-2)/q\). The first line of Pillar 74, (6.5), gives \(s_i\equiv E-t\bmod q\), since \(n\equiv2\bmod q\). If \(2E\ge n\) then \(E>q\) by (7.2). Otherwise some \(s_i=0\), so every \(s_i\) is a multiple of \(q\), and \(q\mid2E\). Each high support has size at least two, giving \(E\ge q\) and the spread sum. Set \(u=z^+,v'=z^-\). Subtract the last congruences of Pillar 74, (6.5), at two vertices, divide by \(q^2\), and cancel the constant terms and the multiples of \(s_i\). This gives constancy modulo \(q\) of
\[
 c_i=u_i v'_i+(Au)_i+(A^\top v')_i-s_i/q .                     \tag{7.5}
\]
If \(E=q\) then \(S=\{a,b\}\) with \(s_a=s_b=q\), and \(u_a=u,\ u_b=q-u,\ v'_a=q-u,\ v'_b=u\) in scalar notation. The bound \(E\ge r+D+1\) gives \(2\le u\le q-2\). Comparing an ordinary point with \(a\) in (7.5) modulo \(\gcd(q,u)\) gives zero versus \(-1\), hence the gcd is one. Consequently \(q\ge5\). On ordinary points \(c_i\equiv u(K_{ia}-K_{ib})\bmod q\). The differences lie in \([-2,2]\) and so are identical as integers. A positive constant forbids any ordinary out-neighbor of \(a\), a negative one any ordinary in-neighbor. Zero makes \(a,b\) a module. All are impossible.

For even \(q\) sum (7.5) modulo two. The order is even. Since \(v'_i\equiv u_i\bmod2\), the products sum to \(E\bmod2\), and the two adjacency terms sum to zero modulo two by the even total degrees. Hence \(E\equiv 2E/q\bmod2\). If \(4\mid q\), \(q/2\mid E\) already makes \(E\) even, giving \(q\mid E\). This proves the stated bands. \(\square\)

**Theorem 7.4.** In fact at simultaneous zero diagonal with equal minima, \(E\ge2q\) unconditionally.

**Proof.** First suppose \(2E<n\). By Theorem 7.3 the only remaining possibility below \(2q\) is \(E=3q/2,\ q\equiv2\bmod4,\ q\ge6\). Write \(\ell_i=s_i/q\) on \(S\). These positive integers sum to three. In particular \(|S|=2\) or 3. Put \(C\) equal to the common residue in (7.5). Then
\[
 \gcd(q,(u_i)_{i\in S})=1,\qquad
 nC\equiv -3\sum_i u_i^2-3\pmod q .                              \tag{7.6}
\]
Indeed any common divisor divides all \(v'_i\) as well. Comparing an ordinary point with one having \(\ell_i=1\) forces it to divide one. Summing (7.5) gives \(3\sum_i u_i v'_i+2\delta E-3\), proving the other formula. We have \(t\ge q/2\) by (7.2), \(\delta\le t\), and an odd number of the \(u_i\) are odd. When \(q=6\), (7.6) gives \(2C\equiv0\bmod6\) since the sum of the squares is odd.

If just \(u_a\) is odd, at each ordinary point (7.5) modulo two records adjacency to \(a\). Some ordinary point is adjacent to \(a\) by the degree floor, hence all are, and \(C\) is odd. Thus \(qt+2-|S|\le2\delta+2q\), requiring \((q-2)q/2\le2q+1\). This excludes \(q\ge10\). At \(q=6\) the same bound gives \(t=\delta=3\), and adjacency to at least 17 points forces \(\ell_a=2\). Thus there is just one other exception \(b\), with total degree 12, so some ordinary point misses \(b\). There \(C\equiv\pm u_a\), and oddness forces \(C\equiv3\bmod6\). Both \(u_a,u_b\) are then divisible by three, contrary to (7.6).

Otherwise three \(u_i\) are odd, \(|S|=3\), and all \(\ell_i=1\). At exceptional points (7.5) modulo two equals the internal undirected degree in \(S\), because the product and \(-1\) cancel. The sum of three such degrees is even, so \(C\) is even. Every ordinary point sees either zero or two exceptions. If \(C\ne0\bmod q\), all see two and
\(2(qt-1)\le6\delta+3q\), impossible for \(q\ge10\) using \(t\ge q/2\). At \(q=6\) evenness already gives \(C=0\bmod6\). Thus \(C=0\) throughout this case. Join two exceptions if an ordinary point sees them both. There is no isolate by the degree floor, so this graph on three vertices is connected. At each such point (7.5) gives equality up to sign of the corresponding \(u_i\) modulo \(q\). Since \(0<u_i<q\), the three values belong to \(\{a,q-a\}\) for one \(a\). Their sum \(3q/2\) forces \(a=q/2\), again contradicting (7.6).

Finally if \(n\le2E\le4q-2\), then \(t=\delta=3\), \(q\ge4\), and \(q\mid2t\), hence \(q=6\). Now \(n=20,\ E\in\{10,11\}\). The minimum \(s_i\) is at most one, and cannot be zero since \(6\nmid2E\). Thus \(E-t\equiv1\bmod6\), forcing \(E=10\) and \(s_i=1\) throughout. Then \(e=70,\ P=\sum_i d_i^+d_i^-=240\). Pillar 74, (6.5) requires \(q^2P\equiv(n-2)(n-qe)\bmod q^3\). But \(216\) divides \(8640\) and does not divide \(-7200\). This completes the exclusion. \(\square\)

In particular at \(r^+=r^-=1\) these bounds apply without a separate equal-minimum hypothesis. They do not decide the branch with many exceptional vertices. Pillar 74, Theorem 6.2 still forces at least \(g-\gcd(g,2)\) distinct deletions with discrepant laws. By §3 any prime discrepant factor at the first possible order must pass both three-level restrictions. The deletions themselves need not be prime.

## 8. A cover certificate on selected deletions

### 8.1. Signed prices and the spectral obstruction

**Theorem 8.1.** Let \(u\) be any real price vector, \(C=\sum u_i\), satisfying
\[
 (A+I/q)u\ge z,\qquad C\le r,\qquad
 h=(\mathbf1-u)_+,\qquad F=\{i:h_i>0\}.                         \tag{8.1}
\]
It suffices for weighted CH that **only the roots in \(F\)** admit deletion laws. An ordinary cover of cost at most \(r\) is admissible. One may take the laws independently, including loss maximizers. A direct dual is obtained by the finite averaging construction below. In the presence of a positive tight pair, (8.1) holds exactly for
\[
 u=\mathbf1-(n-r)w .
                                                                    \tag{8.2}
\]
For an ordinary affordable cover at positive equality necessarily \(\delta=(n-1)/q,\ w=\mathbf1/n,\ u=0\), and these conditions suffice. This does not force a uniform \(p\).

**Proof.** We have \(C\le r<n\) so \(F\ne\varnothing\), and
\[
 N(\mathbf1-u)=(C-r)\mathbf1-q[(A+I/q)u-z]\le0.
\]
If some \(t_i\le0\), its law passes. Otherwise apply each law to the last inequality. Replacing negative coordinates of \(\mathbf1-u\) by zero can only decrease the pairing for \(i\in F\), because every other coefficient in (1.2) is nonpositive. Thus
\[
                       t_i h_i\le\sum_{j\in F}Z_{ij}h_j.          \tag{8.3}
\]
This directly contradicts (10.1) of Pillar 74 by taking a maximum of \(h_i/x_i\), even if actions outside \(F\) have not been supplied. For a construction set \(s_i=\sum_{j\in F}Z_{ij}h_j\) and \(P_{ij}=Z_{ij}h_j/s_i\) on \(F\). Take a stationary probability \(\pi\) of this stochastic matrix, which exists by compactness of Cesàro averages, and can be found by solving linear equations on a closed communicating class. Use mixture coefficients proportional to \(\pi_i/s_i\). At \(j\in F\) the incoming slack before normalization is \(\pi_j/h_j\ge t_j\pi_j/s_j\), and all other residual columns are nonpositive.

At positive equality, pairing the untruncated inequality with \(p>0\) forces \(C=r\) and every constraint tight. Invert \(M\) to get (8.2), which also suffices by substitution. For an ordinary cover \(Au\ge z,\ u\ge0\), equality in \((A+I/q)u=z\) forces \(u=0\). This proves the rigidity. In general for the constructed dual \(p_*\), game equality holds exactly if there is a probability \(w_*\) with \(Nw_*\ge0\), binding on \(\operatorname{supp}p_*\), supported where \(N^\top p_*=0\). Necessity and sufficiency follow by pairing. \(\square\)

For an ordinary cover one can improve the test without any further deletion solve. Write \(d_0=(u-\mathbf1)_+\). With the same positive part \(h\) the **exact** surplus in (8.3) is
\[
 s_i-t_i h_i=r-C+
 (u^i)^\top\big[u+q(Au-z)\big]+ Z_{i:}d_0\qquad(i\in F).         \tag{8.4}
\]
Indeed \(h=\mathbf1-u+d_0\) and \(d_{0,i}=0\). Thus even an over-budget cover works when the last two terms pay the deficit at each selected root. At a positive pair every participating root must have zero surplus, there can be no escaping slack from the support of \(\pi\), and the mixture equals \(p\). These conditions follow by pairing with \(w>0\). Conversely zero surplus on the stationary support and no escape give exact centered loads for that mixture. Existence of a positive right equalizer is still needed for a positive pair.

A graph-only selection for use with (8.3)–(8.4) is the following. At \(i\), use the point law at any tail with sole exit \(i\) if available. Otherwise take two distinct predecessors \(a,b\) with no common exit other than \(i\). Give each mass \(3/(4q)\). Take a set \(P\) of at least \(q\) other tails outside \(\{i,a,b\}\) whose exits are pairwise disjoint, avoid \(i,a,b\), and miss \(O_a\cup O_b\). Distribute the rest equally on \(P\). Require in addition that \(a,b\) be nonadjacent and \(P\cap(O_a\cup O_b)=\varnothing\). Each special tail then receives only its own diagonal load, its private targets at most \(3/4\), and every filler column at most
\[
             (q+1)(1-3/(2q))/|P|<1 .
\]
The deleted column has load \(3/2\). Thus this is a deletion law of overload \(1/2\). In the point case the overload is \(q-1\). Labels break any ties. The criterion is sufficient whenever these witnesses exist on the priced roots. Their absence does not exclude other selections. At the \(g\)-cycle all predecessor actions work with \(u=0\) and bind exactly in (8.3).

### 8.2. Why an unrestricted cover theorem would be decisive

**Theorem 8.2.** At each \(q\ge2\) weighted CH for all free graphs is equivalent to the implication
\[
 \tau^+\le r^+,\quad\tau^-\le r^-\quad\Longrightarrow\quad v\le1
 \quad\text{on strong prime free graphs}.                        \tag{8.5}
\]
The implication with the forward bound alone is therefore equivalent too. The forward prices in the reduction can be chosen zero-one.

**Proof.** Only the reverse implication needs proof. Suppose a minimum failure \(G\) of order \(m\) exists. Choose an arc \(i\to j\). Add a chain
\(i\to v_1\to\cdots\to v_L\), \(L\ge qm+1\). Each nonlast new vertex also sends to \(\{j\}\cup O_j\) in the old graph, and the last sends to all old points. No other arc is added. The graph is strong. A short simple cycle cannot traverse \(v_L\) since the backwards chain is forced. Any other new cycle uses a prefix entered at \(i\). Replace it through the old reentry by \(i\to j\) or \(i\to j\to k\). This gives a positive old return no longer than the new one. The old strict law extended by zero still wins. New nonlast scores are \(q(w_j+w(O_j))=v+(q-1)w_j>1\). The last scores \(q\).

The old graph is prime by minimality. A module meeting it in two or more points contains it all by intersection. Every nonlast new vertex splits it since its old exits include \(j\) and miss \(i\) by orientation. Then \(v_L\) also splits the enlarged set by its unique incoming chain arc. A module of chain vertices alone is split by the predecessor of the earliest. A module with exactly one old point and some \(v_k,\ k\ge2\), is split by an old predecessor of that point. A mixed pair with \(v_1\) is split by \(v_2\). This proves primality.

Each row has at most one new exit and the minimum degree is positive, so one unit at each old head covers the forward excess. The new minimum is at most \(m\), giving \(r^+\ge m\). In reverse the minimum is one. Each old indegree in \(G\) is at most \(m-q\), since a path of \(q-1\) steps from that vertex has distinct positive points missing all its predecessors, by freeness and strength. Thus its new excess is at most \(L+m-q-1=r^-\). All old points receive from \(v_L\), so this entire reverse price can be placed at that single point. Chain vertices have zero reverse excess. This contradicts (8.5). \(\square\)

This is a reduction, with no asserted free failure. The availability of the selected deletion laws in Theorem 8.1 is genuine information. In the padding construction deleting most of the added chain need not preserve passage on the remaining vertices. In particular the original induced graph fails by hypothesis.

## 9. A contraction with a capacitated lift

### 9.1. The exact repair test

Let \(S\) be independent with \(2\le |S|<n\), \(C_0=V\setminus S\), and contract it using existential incidences. Delete quotient arcs \(F_0\) to repair all short returns, permitting deletions at either end of the contracted point. Supply a dual \((y,s)\) of the repaired quotient in order \(C_0,*\), where \(s\) is the mass at the point. Extend \(y\) by zero on \(S\). Put
\[
 b_i=1-q y(I_i)\ (i\in S),\qquad
 a_j=(1-y_j)/q-y(I_j),\quad E_j=I_j\cap S\quad(j\in C_0).          \tag{9.1}
\]
These capacities use the **original** graph. Reject a negative capacity. For nonempty identical sets \(E_j\) keep only their smallest \(a_j\), denoted \(a_E\). Empty sets need only the sign check.

**Theorem 9.1.** Suppose the distinct sets \(E\) can be partitioned into two families \(\mathcal L,\mathcal R\), disjoint within each family. Add dummy classes to include each \(i\in S\) exactly once on each side, with dummy capacity \(s\). Form a network with source arcs of capacities \(a_E\) to the left classes, one arc of capacity \(b_i\) from the left to the right class of each \(i\), and sink arcs of capacities \(a_E\) from the right classes. The following inequalities for all \(U\subseteq\mathcal L,\ W\subseteq\mathcal R\), with dummies included, certify weighted CH:
\[
 \sum_{E\in\mathcal L\setminus U}a_E+
 \sum_{i:L(i)\in U,\ R(i)\notin W} b_i+
 \sum_{E\in W}a_E\ \ge\ s .                                    \tag{9.2}
\]
They are necessary and sufficient for a dual lifting these exact exterior masses. This also gives a deletion-law selection. Apply the construction with a root removed, extend by zero, and test its original overload. For a root in \(S\) with fixed exterior masses this deletion calculation simply deletes the corresponding middle edge and its own column restriction. In using this last variant one checks (9.1) only at the surviving columns.

**Proof.** A lift \(p=y+x\) needs precisely
\[
        0\le x_i\le b_i,\qquad x(E)\le a_E,\qquad x(S)=s,         \tag{9.3}
\]
by expanding \(M^\top p\) and independence. Flow through the middle edges is exactly such a vector. Conversely the class sums extend it to a flow. A flow of greater value can be scaled down. The left side of (9.2) lists every cut capacity. To recall the finite flow proof, maximize value on the compact set of feasible flows. A source-to-sink path of positive residual capacities would increase it, using backward arcs to cancel flow. Otherwise the reachable set cuts only saturated forward edges and zero backward flow, so its cut equals the value. This proves the equivalence and the deletion variant. A canonical selection can successively minimize edge coordinates in label order on the compact face of value \(s\).

For any lift, exterior slacks are \(q(a_j-x(E_j))\), interior slacks \(b_i-x_i\). Game equality is equivalent to a probability \(w\) with \(Nw\ge0\) binding on the positive rows of the lift and supported on the zero slacks, by pairing. At positive tightness every lift is unique and necessarily
\[
 x_i=b_i>0,\qquad \sum b_i=s,\qquad x(E_j)=a_j\quad(j\in C_0),\quad y>0. \tag{9.4}
\]
Conversely with a positive right equalizing probability these conditions give positive tightness. In particular identical incoming subsets must have identical original capacities. A singleton flexible vertex works by the same network argument, or directly by (9.3). For a nontrivial equality example take a \(g\)-cycle and two nonadjacent points as \(S\) when \(g\ge4\), deleting all quotient arcs. Uniform original masses give \(s=2/g\) and all equations (9.4). The two successor constraints are disjoint. \(\square\)

The role of the repair is to provide an exterior profile at lower order. Conditions (9.1)–(9.3) themselves work for any fixed profile. In particular no inference about passage on an unsafe quotient is required. For the exact link with Pillar 74, (5.10), let \(Q\) be the unrepaired adjacency and \(Q'=Q-F_0\). For a column law \(w\) let \(\bar w\) aggregate the block. Let \(P\) lift a quotient row vector by splitting its block coordinate in proportions \(x_i/s\) (arbitrary proportions when \(s=0\)). With \(\lambda=(y,s)\), let
\[
 g'=(I+qQ)\bar w-P^\top Mw,\quad
 \sigma=\mathbf1-(I+qQ')^\top\lambda .
\]
Each component of \(g'\) is nonnegative since inside \(S\) a diagonal score is at most \(w(S)\), and every exterior incidence can only increase on contraction. Direct subtraction gives
\[
 \mathbf1^\top w-(P\lambda)^\top Mw
      =\sigma^\top\bar w+\lambda^\top g'-q\lambda^\top F_0\bar w. \tag{9.5}
\]
Thus (9.2) chooses one splitting that pays every repair charge simultaneously on the unit columns, hence on all \(w\). At a failure equalizer the right side instead equals \(-\varepsilon\) for **every** splitting. At a minimum every applicable profile must therefore have a negative capacity or a cut of cost below \(s\). Equivalently one may run the lift on just the roots in (8.1) and use (8.4) to pay the residual overloads. This couples a repair at the level of individual columns with the cover test, without using the unknown failure law to select the flows.

## 10. Separations on free, strong, prime graphs

For comparisons we use [Pillar 60, Theorem C](../astra_datg60_grand_50pillar_synthesis_and_allq_strike3/report.md) and [Pillar 74, Theorems 7.1 and 8.1](../astra_datg74_prime_positive_tight_rigidity_and_woodbury_strike5_allq/report.md). In C, absent a \(g\)-cycle, each positive predecessor of a target must receive its own mass from rank-two predecessors of it, using distinct capacity, and ranks three through \(q\) must each have at least the total predecessor mass. Ranks are distances **to** the target. These conditions always suffice by choosing only reverse payments. With \(g\)-cycles C also allows shortest-return payments. The signed test of 74 projects a prescribed seed on a subcritical block. Its optimized split test succeeds exactly when the supplied laws have a passing convex mixture. The menu and the seed are part of any separation statement.

### 10.1. A price removes a root

Take the unit cycle on \(n=q+2\) labels and add \(0\to2\). It is strong, and its shortest cycle has length \(q+1\). A proper nonsingleton module would fit inside an outside predecessor's row by strength, so would be \(\{1,2\}\), split by 3. Both degrees vary and unequal degrees at zero imply nonnormality. The uniform dual fails at 2.

Here \(r=1,\ z=e_0,\ \tau=1\) by cover \(e_1\) and packing \(e_0\). Use \(F=V-\{1\}\) and at every such root take the point law at its unit predecessor. These are loss maximizers since their tails have minimum degree. Each overload is \(q-1\). Equation (8.3) binds except at root 2, where the surplus is one. Uniform mixing on these \(q+1\) roots already gives a dual because the selected tails have disjoint singleton exits.

For a precise signed comparison take the uniform seed and the displayed laws at \(F-\{2\}\). The row sums of the restricted \(R\) are at most one, with a strict deficit wherever the predecessor is still in that block. The block is \(\{0,3,4,\ldots,q+1\}\). Root 3 is the only one whose predecessor is outside the block and its slack goes to every other block member. Thus within two steps every row loses mass, giving spectral radius below one. The unnormalized seed residual is \(-1\) on that block and \(q-1\) at 2.

The signed correction succeeds. Since the active inverse is nonnegative it adds a nonnegative combination to the seed, producing a vector \(v'\) of total mass \(m\ge n\). The entries at 0 and 1 stay one. The projection binds all selected columns, so \(v'_j+qv'_{j-1}=m\) for \(j=3,\ldots,q+2\) with indices modulo \(n\). Summing its centered loads gives \(qv'_0-m=q-m\), and the centered load at 1 is \(q+1-m<0\). The remaining load at 2 is \(-1\). Thus the subcritical menu alone fails the convex test while projection of the uniform seed passes. On the larger block \(F\) the split test passes by uniform mixing and the signed subcritical hypothesis fails.

Theorem C passes with equal masses on \(0,2,3,\ldots,q+1\). For a supported target the supported cycle gives exact incoming ranks by freeness and its length \(g\). For target 1 the path must end via 0, giving the required initial ranks there as well. In each case the single rank-two payer points to the positive predecessor.

### 10.2. A genuinely fractional cover

Take three directed stems \(A_{i,0}\to\cdots\to A_{i,L-1}=B_i\), \(i\bmod3,\ L=q+3\). Give \(B_i\) precisely the exits \(A_{i,0},A_{i+1,0}\). All cycles traverse at least one whole stem, and switching stems proves strength. An exterior predecessor of a proper nonsingleton module would have to be a \(B_i\). Its two targets have different, external, unique successors. Thus the graph is prime. Degrees vary on both sides and each \(B_i\) has imbalance one.

We have \(r=3L-1-q,\ z=\mathbf1_{\{B_i\}}\). Half a unit at each stem head covers and half a unit at each \(B_i\) packs, so \(\tau=3/2\). No head meets all three demands, and any two stem heads suffice integrally. For a stem head use the two special predecessors in §8.1 and as fillers all positions \(1,\ldots,L-3\) of every stem. For any other target take its sole unit predecessor. The hypotheses follow from the consecutive positions and the terminal rows, and (8.4) is strict at every root. These are graph-forced actions without an LP choice. The uniform dual passes here too. Both optima are below \(r\) here.

### 10.3. A nontrivial repair with no overloaded singleton anywhere

Put \(L=q+5\). Use cyclic phases of sizes
\[
  16,\ 32,\ 12,\ \underbrace{16,\ldots,16}_{L-4},\ 120,
       \qquad n=16q+196.
\]
Each phase has consecutive groups of size two except the last, whose eight groups have size fifteen. Number vertices within a phase from zero, and groups likewise. A row sends to all members of the listed groups of the next phase only. A mask means the set of indices of its one bits, least significant first.

| Phase | Groups targeted by its vertex \(j\) |
|---|---|
| 0 | \(\{0,j\}\), a singleton at zero |
| 1 | mask \(j+1\) |
| 2 | \(\{j\}\) if \(j<8\), otherwise \(\{2(j-8),2(j-8)+1\}\) |
| \(3,\ldots,L-2\) | with \(a=\lfloor j/2\rfloor\), \(\{a,(a+(j\bmod2))\bmod8\}\) |
| \(L-1\) | mask \(1+2j\) |

Every cycle needs at least \(L\) steps. Every row reaches the last phase after some number of steps, hence can reach group zero of phase zero. To verify strength more explicitly, from that group its two members reach groups 0 and 1 of phase one. These include labels 0 through 3, hence reach at least group zero of phase two. From its two members we reach groups 0 and 1 of phase three. Through the ordinary phases any reached group reproduces its own index and the following one, so group zero persists into the last phase. That group's fifteen rows include masks with bits 0 through 4 in their union, hence reach groups 0 through 4 of phase zero. From their ten members we reach groups 0 through 9 of phase one, hence at least groups 0 through 4 of phase two, and then every group of phase three using its first eight rows. Full phases propagate because every group has a predecessor. This proves strength.

The rows within each phase are distinct. Any proper module has an outside predecessor, putting it in one phase, where different rows are externally distinguished. Both degree sequences vary, and a phase-zero vertex of group zero has indegree 120 and outdegree at most four. Thus the graph is prime and nonnormal. The inequality \(1+120q>n\) defeats the uniform dual. Each target has an incoming twin in its group. A deletion law overloading that target has predecessor contribution alone greater than one, so its twin would overload too. No genuine singleton overload exists for any choice of law.

Contract \(S=P_0\cup P_2\), where \(P_j\) denotes phase \(j\), keeping other vertices separate. This independent contraction creates digons through phase one. Erase all arcs incident with the contracted point. The remainder is acyclic. Work in units of total \(L\), so use \(L\) in place of one in (9.1). Give the contracted point mass \(s=7\) for \(q\ge3\) and \(s=13/2\) for \(q=2\). Give the last phase total \(\min(1,L-s)\), phases 4 through \(L-2\) each \(\max(0,(q-3)/q)\), and phases 1 and 3 zero. Distribute each exterior mass uniformly within its phase. The \(q\) intermediate phases give total \(L-s\) together with the last. Every retained vertex receives at most one unit of predecessor mass and has diagonal at most one, so these prices pass on the repair. On the unrepaired quotient the point sends its entire mass to phase one, overloading it.

The flexible incidences in phase one form one full class of the phase-zero tails and the disjoint singleton sets of its nonzero labels. Put the full class on the left and those singletons on the right. The phase-three incidences split by parity of the group number because each paired exit hits one of each parity. These are disjoint from the first two families in their tails. Thus Theorem 9.1 applies. A flow of value \(s\) is
\[
          x_i=1/16\quad(i\in P_0),\qquad
          x_i=(s-1)/12\quad(i\in P_2).                           \tag{10.1}
\]
The point capacities are at least \(L-q=5\). A phase-one column receives at most one unit and a phase-three column at most \(2(s-1)/12\le1\). Every load is strictly less than \(L\), since no vertex has diagonal more than one. This proves strict passage. In contrast, a uniform lift inside \(S\) gives its phase-zero part \(4s/7>L/q\), overloading group zero of phase one. This is a repair where freedom to split the contracted mass changes the answer.

Here are the precise comparisons.

* Theorem 7.1 of Pillar 74 has no overloaded singleton inputs. Every available nonoverloaded deletion law passes immediately. Such laws exist at every root here, for instance by choosing one representative per phase other than the root, uniformly over the \(L\) representatives. Each load is at most \((q+1)/L\).
* For the optimized Theorem 8.1 of Pillar 74 use the two proper-shore laws uniform on \(S\) and proportional to the given exterior profile on its support. These are internal duals since \(S\) is independent, and for the exterior profile the internal loads require a separate check. For \(q\ge3\), in its original units the exterior mass is \(q-2\). On a target of positive exterior mass the preceding phase contributes at most \((q-3)/q\), and the diagonal is at most one. This gives the internal bound, including \(q=3\) when only the last phase is used. For \(q=2\) only the last phase is used as well. For \(q\ge3\) a passing mixture would have to put at most \((q-2)/q\) weight on the exterior law by phase-zero group zero, and at most \(7/(4q)\) on the \(S\)-law by phase-one group zero. These bounds sum to less than one. Even adding the all-vertex uniform law cannot help for \(q\ge5\), as its last-phase mass is \(120/n\ge1/(q-2)\), so the first bound applies to its coefficient combined with the exterior coefficient. At \(q=2\) the menu passes by taking exterior coefficient \(1/3\) and \(S\)-coefficient \(2/3\). The phase-zero loads are at most \(2/3+2/(3\cdot28)\), phase-one loads at most \(2(2/3)(4/7)\), phase-three loads at most \(2(2/3)(2/28)\), and the remaining loads are only diagonals or zero.
* With the flexible distribution (10.1) substituted for the uniform \(S\)-law the new menu passes at every cutoff. This is required by the exact convex-hull characterization. The displayed lifted law cannot satisfy Theorem C because a positive phase-two vertex has an exit to phase three but has no positive predecessor in phase one, and there is no \(g\)-cycle. **Unrestricted C succeeds.** Choose the first vertex of each phase uniformly. Consecutive representatives are adjacent, every positive predecessor demand is unique, and the preceding representatives pay in exact ranks 2 through \(q\) by phase advance.

The folded example rules out every overloaded singleton choice, while the other comparisons use specific inputs. Neither example establishes failure of unrestricted C or an unrestricted search for a dual.

## 11. Verification protocol

The [standalone verifier](verify_astra_datg83.py) imports only `fractions.Fraction` and `itertools.combinations`. All graph tests and numerical comparisons use integers or rational numbers. The bit-mask closure and fraction-free solve are adapted from the local Pillar 74 verifier. No program, table or solver from another directory is loaded.

| Calculation | Reproduced scope |
|---|---|
| §5 | All twelve selector domains, then the nine completion batches. The 1,022 distinct labeled outputs across the batches include 330 prime irregular graphs. Every output is free, strongly connected by the retained cycle, and saturated. All nine positive pairs have equal laws and are decomposable. The verifier checks the minimum-leaf deletion laws in both directions on each starting substitution. |
| \4 and 7 | Determinant congruence on every equalizer solve. Integer checks of the size inequalities through cutoff 32 and the terminal congruence in Theorem 7.4. |
| \8–10 | Cutoffs 2 through 10. The \(g\)-cycle tests equality. The shortcut cycle tests the active spectral block and an independent affine solve for the signed comparison. Three stems test both sides of the fractional optimum and every root of (8.3). The folded graphs have orders 228 through 356. The verifier constructs their arcs, checks the hypotheses of the module proof, the unsafe quotient and repair, all flow bounds, the fixed-menu comparisons and exact reverse ranks. The two-point independent equality test uses \(q\ge3\). |
| Controls | For the padding lemma use the \(g\)-cycle, \(L=qg+1\), and its uniform old law. The old rows bind and all new rows beat one, so this checks the extension with a free equality input. Separately the directed cycle of length \(q\) is a deliberately **nonfree** algebra check. Its centered matrix has row and column sums one. The code inverts it exactly, checks nonnegativity and (6.4), and tests (6.6) with \(B=q,r=-1,z=0\). |

For clarity, nonnegativity in the last control can also be seen without inversion. Write \(P\) for the cyclic shift and \(H=(I+qP)^{-1}\). Then \(T=H+J/(q+1)\) by multiplication. The entries of \(H\) are the coefficients of \(\sum_{k=0}^{q-1}(-q)^kP^k/(1-(-q)^q)\). The largest magnitude of a negative coefficient is at most \(q^{q-2}/(q^q-1)\le1/(q+1)\) for even \(q\), and at most \(q^{q-2}/(q^q+1)\le1/(q+1)\) for odd \(q\). Thus \(T\ge0\). This input makes no assertion about realizability at a free failure.

Run from the repository root.

~~~bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg83_prime_discrepant_tight_and_cover_bottleneck_strike7_allq/verify_astra_datg83.py
~~~

The final timed run with warnings promoted to errors exited **0**, with zero warnings, **37.23 seconds** wall time and **13,200 KiB** peak resident memory. A scan of the deliverable directory found no `__pycache__` or bytecode files. The time and memory measurements are external to the exact arithmetic.

## 12. Remaining obstruction and a next test

The following are necessary conditions. No lower bound in the table asserts existence at its endpoint.

| Question for \(q\ge3\) | What survives |
|---|---|
| Strong prime discrepancy | \(n=qd+1\ge2q+1\), at least two stable colors and at least three at prime order or at either of the first two candidate orders. Each varying degree sequence has spread at least two. Equations (2.1) and (4.1)–(4.3) apply. Normality would imply equal laws by Pillar 74, Theorem 4.2. |
| \(n=2q+1\) | Both minima one, both maxima at least three, and at least three primitive levels of range at least \(3q\) on each side. Discrepancy is necessary for a prime irregular example. |
| Common irregular law on a strong prime graph | \(n\ge3q+1\), minimum semidegree at least two, every mass strictly below \(1/g\). At \(3q+1\) both minima equal two and there are at least three levels. |
| Minimum with \(r=0\) in one direction | \(E=1,\ \delta\ge4\). All the legal stars of §7.1 must exist with the prescribed values. Pillar 74, Theorem 4.2 gives a discrepant prime factor of order at most \(n\). The original uniform side need not survive aggregation. |
| \(r=1,2,\ldots\) | No entire positive residue is resolved. Both packings must exceed their respective deficits. The level bound (7.1), the private-arc inequality, the disjointness bound at \(E=r+1\), the rooted bound (6.5), and the repair cuts constrain different aspects of these profiles. |
| \(T_{ii}=0\) everywhere | Both residues are one modulo \(q\), so \(r=0,2,\ldots,q\) are impossible here. Both minima are at least three. With equal minima \(E\ge2q\), in particular if both residues are one. Theorem 7.2 adds (7.3) under the stated test, always for two exceptional vertices at \(q\ge6\). Smaller discrepant prime factors are still required by Pillar 74, Theorem 6.2. |

**A direct test for the next investigation.** Fix \(d\ge4\) and \(qd+1\) vertices. Leave one row \(i\) blank, every other row of size \(d\), and require freeness. Let \(P_i\) consist of the other vertices with no return to \(i\) in at most \(q-1\) steps. Can \(|P_i|\ge d+1\) hold with **all** \(d\)-subsets of \(P_i\) giving strictly positive solutions of \(M^\top p=\mathbf1\)? One can first restrict to the case where the other rows form an antichain, as required at a minimum. This is a simultaneous positivity test on one partially specified graph. It needs neither factor recognition nor construction of a failure inverse.

A negative answer eliminates the whole minimum \(r=0\) branch by §7.1. A positive example would already disprove weighted CH. Indeed any filled \(d\)-row gives a uniform right equalizer, so its positive left solution has mass one. Adding another legal head is safe and strictly increases the value above one. Otherwise a dual for the enlargement would also be a dual for the original, necessarily its unique positive law, which overloads the added column. Thus the test is falsifiable in either direction. Theorem 5.1 resolves it for retained interval rows whenever the filled supergraph retains the whole radius-\((d-1)\) backbone.

**A one-inverse version of the test.** Put \(H_0=(I+qA_0)^{-1}\) for the blank graph and \(b^\top=\mathbf1^\top H_0\). For each \(k\ne i\) sort the following numbers over \(j\in P_i\).
\[
     c_{jk}=q\big((b_k/b_i)(H_0)_{ji}-(H_0)_{jk}\big).
\]
Write \(c_{(\nu)k}\) for the resulting increasing list. All the required solutions are positive if and only if, for every \(k\ne i\),
\[
        b_k/b_i+\sum_{\nu=1}^{d} c_{(\nu)k}>0.       \tag{12.1}
\]
Indeed, filling the row with \(J_0\) gives \((p')^\top=b^\top-qp'_i\mathbf1_{J_0}^\top H_0\) by the new equations. All relevant denominators and coordinates are nonzero by reduction modulo \(q\). The entry at \(i\) gives \(b_i/p'_i=1+q\sum_{j\in J_0}(H_0)_{ji}\). Consequently \(p'_k/p'_i=b_k/b_i+\sum_{j\in J_0}c_{jk}\). Since the coordinates sum to one, positivity of all ratios suffices. Minimizing separately at each coordinate is exact because every subset is being tested. This avoids enumeration of the stars and turns the desired exclusion into one nonpositive sorted sum including its constant term.

For the zero-diagonal branch, a separate test is whether every induced exceptional set below the spread threshold \(q^{q-1}\) can have a nonzero vector carried to a constant by the exterior skew matrix modulo \(q\). Here the quantifier concerns the actual excess support. The first surviving layer of (7.4) prescribes the residue vector, so rank failure alone does not realize a candidate.

Finally the selected-root test uses graph laws where they can be supplied. Outside (8.1) and (8.4) we have no argument forcing a family that violates Pillar 74, (10.1). The cover reduction shows why proving the bare implication on every free graph would itself settle CH. Existence of a strong prime irregular positive tight graph above the tournament endpoint is unresolved. Pillar 60's minimum-loss question at \(q\ge3\) and unrestricted weighted and literal Caccetta–Häggkvist remain open.
