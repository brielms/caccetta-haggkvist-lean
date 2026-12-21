# Turn 55 · Directed cuts, hidden cyclic coordinates and the fifth vertex

**OPEN.** Unrestricted Caccetta–Häggkvist (CH) at three and at general cutoff, and the sharp cubic, remain open here. In particular I do not derive a contradiction from the full cut dual on a negative input.

**PROVED · Main results.**

* The ordinary finite cut game always has \(\Gamma\ge H/n\). The vanishing-gain diagnostic therefore has a universal answer. On negative inputs at the scale \(\Gamma\le D^2\) the sixth-power dual has a quantitative consequence for its *own* probability law \(\pi\). It satisfies \(\pi^TA\pi>1/3+(a-1/3)/7\). Section 2 gives the price bound and the exact simultaneous exchange test behind this conclusion.
* A leading skew eigenvector produces profitable paid cuts on all six specified cyclic graphs. Nevertheless, **if a negative input exists**, there is a negative input defeating every interval in the leading skew phase order, even with arbitrary entrances, arbitrary tie breaking, the tuple condition and the rectangle condition. The obstruction is a cyclic coordinate invisible to the leading eigenvector. It applies separately to the sharp and CH objectives.
* A one-step flow on actual arcs proves the sharp inequality throughout the alternating four-cell family, including subcritical inner intervals. One step fails on a doubly regular interval with two changed rows. At arbitrary path length there is no uniformly bounded reweighting of random-walk destinations that works for these vertex balances.
* The [Turn 53](dag_turn53_global_datg.md) law **extends** to five exchangeable sites with disjoint independence. It **cannot** extend with just the outgoing degree equations on four old sites. A second certificate uses only total adjacency degree. Both contradictions use nonnegativity without any square tests.
* Section 7 gives an all-cutoff cut theorem with a sum of path matrices. It also quantifies the cost of requiring paid exits separated from every copied row.

**PROVED · Conventions.** A status label covers the following statement and argument until the next label. “KILLED” refers to a specified false assertion, “BARRIER” to the scope of an argument. The [standalone lab](dag_turn55_global_datg_lab.py) contains all finite certificates. The proofs for arbitrary parameters are below.

## 1. PROVED · The ordinary game has a diagonal contribution

Let \(A\) be an oriented graph, with tails in rows, zero diagonal and constant outdegree \(d\). Write \(O_j,I_j,F_j\) for the exits, entrances and distinct nonneighbors of \(j\). Set
\[
 a=d/n>1/3,\quad \epsilon=a-1/3,\quad T=\operatorname{tr}(A^3)/n^3,\quad
 D=2T-f(a),\quad H=f'(a)/6.
\]
Use either \(f=\epsilon^6/51200\) or \(f=9\epsilon^2\), extended by zero below threshold. The slopes are \(\epsilon^5/51200\) and \(3\epsilon\), respectively. For disjoint \(R,S\) with \(|R|=d\) put \(c(R,S)=e_A(R,S)/n^2\). We use [Turn 54, (27)–(31)](dag_turn54_global_datg.md) with its **zero diagonal** throughout the cut sections. In particular
\[
 \Gamma=\min_{\pi\in\operatorname{Prob}(V)}\max_{R,S}
       \{H\pi(S)-c(R,S)\}-(aH-T).                              \tag{1}
\]
The primal mixes cuts and replaces \(\pi(S)\) by the least entrance probability. This is finite minimax. A binary \(R\) different from every \(O_j\) lies outside their convex hull, since each binary coordinate forces every positive summand to have that coordinate.

**KILLED · A zero of \(\Gamma\) at positive slope.** For every graph,
\[
                              \Gamma\ \ge\ H/n.                 \tag{2}
\]
Indeed \(S=I_j\cup\{j\}, R=O_j\) costs exactly \(t_j=(A^3)_{jj}/n^2\), as a return in two steps is impossible. Uniform \(j\) gives every vertex entrance probability \((d+1)/n\), with mean cost \(T\). Under the tuple test these cuts all have positive cost. This observation only audits the proposed zero test. The small gains 24 down to 4 in Turn 54 §8 were in units \(8n^2\) for the **half-diagonal** game. They are not values of \(8n^2\Gamma\).

**BARRIER · The scale matters.** The bound tends to zero at fixed density under independent replication. Negative defect would survive that replication. Strict positivity alone gives no uniform descent at a negative infimum. All constructive searches below distinguish paid, genuinely new exits from the benchmark (2).

## 2. PROVED · Simultaneous exchanges and a bound on the dual probability law

Write \(\tau=T/H,\ \delta=\Gamma/H\) and use minimizing prices \(\pi\). The universal dual can equally well be written
\[
 \pi(S)-\frac{C_d(S)}{n^2H}\le a-\tau+\delta,\qquad
 C_d(S)=\sum_{\ell=1}^d b_{(\ell)}(S),\quad |S|\le n-d,           \tag{3}
\]
where the sorted list is the nondecreasing rearrangement of \(b_v(S)=|O_v\cap S|\) over \(v\notin S\). This follows by minimizing the directed cut at fixed entrances. Thus a proposed new set of entrances determines a global optimal exit set by one sort.

### 2.1. PROVED · A joint gap and exchange test

Take \(S=I_j\cup\{j\}\cup B\), \(B\subset F_j\). Sort the \(b_v(S)\) for \(v\in O_j\) downwards as \(h_i\), and those on \(F_j\setminus B\) upwards as \(\ell_i\). Define
\[
 X_j(B)=\sum_{i\le\min(d,|F_j\setminus B|)}(h_i-\ell_i)_+,\quad
 r_j=\pi(I_j)-t_j/H-(a-\tau).
\]
Replace the high rows by the low rows for exactly the positive differences. Since these two lists exhaust \(V\setminus S\), the saving is exactly \(X_j(B)\). Hence
\[
 r_j+\pi_j+\max_{B\subset F_j}
 \left\{\pi(B)+\frac{X_j(B)-e(O_j,B)}{n^2H}\right\}\le\delta.     \tag{4}
\]
In particular \(\sum_j r_j=0,\ r_j\le\delta\), and the average of the maximum in (4) is at most \(\delta-1/n\). The extra saving depends on the *whole* proposed set \(B\). At \(B=\varnothing\) the two lists use \((A^2)_{vj}\), since none of their vertices enters \(j\). This compares whole distributions of forward costs. The copied-entrance estimate, in the other direction, is
\[
 \frac1n\sum_j\left[
 \sum_{i\in I_j}\left(\frac{(A^2)_{ji}}{n^2H}-\pi_i\right)_+
 +\sum_{i\in F_j\cup\{j\}}\left(\pi_i-\frac{(A^2)_{ji}}{n^2H}\right)_+
 \right]\le\delta .                                               \tag{5}
\]
Indeed these are exactly the gains from switching the entrances at fixed \(O_j\). Equations (4) and (5) use **one** price vector. In (4) one may also discard any \(C\subset I_j\), subtract \(\pi(C)\), add \(e(O_j,C)/(n^2H)\), and include \(C\) in the low list, recomputing both lists at the changed \(S\). This is again an identity by sorting. For any candidate one can then take precisely those entrances outside \(R\) with \(n^2H\pi_i>|I_i\cap R|\).

### 2.2. PROVED · A uniform price bound from forced entrance sets

For **every** \(B\subseteq V\) one has
\[
 (1-a)\pi(B)\le \delta+(H^{-1}+4)|B|/n .
 \quad\text{Consequently}\quad
 \sum_i(\pi_i-K/n)_+\le\frac{\delta}{1-a},
 \qquad K=\frac{H^{-1}+4}{1-a}.                                  \tag{6}
\]
It suffices to prove the first bound when \(b=|B|\le n/4\). Start at \(O_j,I_j\). Remove the \(u=|B\cap O_j|\) exits in \(B\). Refill with \(u\) vertices of least price from \(V\setminus(O_j\cup B)\). There are \(n-d-b+u\ge n/4+u\) candidates. Use \(I_j\cup B\) as entrances except for the refills. The lost price is at most \(4b/n\) by averaging. The new cost above the old is at most
\[
 [db+u(n-d)]/n^2\le b/n
\]
by charging all new heads in \(B\) and the new tails against the remaining old heads. Average the resulting dual inequalities. Each member of \(B\) already belonged to \(I_j\) with probability \(a\), proving the first assertion. For larger \(B\) it is automatic. Take \(B=\{i:\pi_i>K/n\}\) to finish.

**PROVED · The dual law is itself supercritical in mean.** At the sixth-power slope, if \(D<0,\ \Gamma\le D^2\), put \(\widehat\pi_j=\min(\pi_j,K/n)\). Then
\[
 \boxed{\quad
 \pi^TA\pi\ \ge\ a-\tau+\sum_j\widehat\pi_j t_j/H
                  -\frac{H^{-1}+5}{1-a}\delta
       \ >\ 1/3+\epsilon/7 .\quad}                                \tag{7}
\]
Indeed \(\frac1n\sum(r_j)_-\le\delta\). Sum the equation defining \(r_j\) against \(\widehat\pi_j\), and use nonnegativity for the missing mass, losing at most \(\delta/(1-a)\) from the constant. In the negative regime \(\tau<\epsilon/2,\ \delta\le\epsilon^2 H\). Since \(a<1/2,\ \epsilon<1/6,\ H<10^{-6}\), the loss is less than \(2.001\epsilon^2\), giving the strict final bound in (7).

**BARRIER.** A large mean for the weighted reverse degrees does not bound their minimum. Neither (4) nor (7) gives the missing contradiction. In particular a triangle trace with three price-weighted vertices cannot simply be bounded by the original uniform trace.

## 3. PROVED · Exact positive-cost cuts

For the tables measure earnings, baselines and gains in units of \(1/n^2\). On a transitive input the uniform dual price \(p=nH\) per vertex is optimal by convex averaging. Translating a maximizing cut gives the corresponding primal, with entrance probability \(|S|/n\) everywhere. Write \(b=dp-n^2T\). At the sharp slope \(p=3d-n\). A maximum at fixed \(R\) collects all outside vertices of fee \(|I_i\cap R|<p\). If positive cost is required and this is free, add one outside vertex of least positive fee. Such a fee exists by orientation and the row sum. This rule applies also at the weak slope.

### 3.1. PROVED · Phase projection and single exchanges

On \(\mathbb Z/n\) with steps \(P\), the character at frequency \(k\) has eigenvalue
\(\sum_{t\in P}\sin(2\pi kt/n)\) for \(-\mathrm i(A-A^T)/2\). Sort by \(kx\bmod n\), breaking ties by the original label. Take an exit interval of length \(d\) and a disjoint entrance interval of arbitrary length and offset. For a nonprimitive frequency the lab tests every start and translates the resulting cuts. Translation need not preserve a numerical tie convention, so the menu includes these translated orders. For primitive frequencies the optimum of this test is the explicit convolution
\[
 \max_{d\le l< l+s\le n}
 \left\{ps-\sum_{t\in P}|([0,d)+kt)\cap[l,l+s)|-b\right\},       \tag{9}
\]
with integer residues, retaining only positive costs and new exits. This is a lower bound on \(n^2\Gamma\). For a general ordering one can rotate the two windows together and average their actual costs. Each vertex then has the same entrance probability. More explicitly, if \(N_z\) counts arcs of order displacement \(z\), replace the sum in (9) by \(\sum_z N_z |([0,d)+z)\cap[l,l+s)|/n\). The formula counts starts for each arc. Restrictions on individual rotated cuts must be checked separately.

The steps in order of increasing \(n\) are the six sets in [Turn 54 §8](dag_turn54_global_datg.md), reproduced in the lab. “Phase” maximizes over the displayed leading frequencies. “Swap” exchanges one element of \(O_0\) for one outside, then optimizes entrances. Both columns require new exits and positive cost. “Full” is the unrestricted sharp optimum. In **every row** it is attained with a new paid cut. The example column gives one such \((R,S)\).

| \(n\) | Leading \(k\) | Phase | Swap | Full | \(R\) / \(S\) | Cost in arcs |
|---:|:---|---:|---:|---:|:---|---:|
|16|1, 7|5|4|5|0 2 4 7 9 11 / 6 8 13 15|3|
|17|2|5|5|5|0 1 2 3 4 9 / 14 15 16|1|
|19|4|6|5|6|0 1 2 5 6 10 15 / 4 13 14 18|3|
|20|2, 8|6|7|7|0 1 2 3 4 9 12 / 16 18 19|1|
|22|3|5|5|5|0 1 2 7 8 9 15 16 / 6 13 14 20 21|4|
|24|3, 9|4|3|4|0 1 2 8 9 10 16 17 18 / 6 7 14 15 22 23|6|

The phase and swap methods together reach the optimum on all six. At 24 the winning exit is the inverse image of three consecutive residues modulo eight. Restricting to an injective character would lose that geometry.

At the sixth-power slope both restricted constructions earn strictly positive gain on every row. The exact unrestricted gains are \(z p-b\) for \(z=(2,2,2,2,2,3)\). The exact **paid** gains, all attained outside the copies, are \(s p-1-b\) for \(s=(2,3,2,3,3,3)\). Here \(np<1\), so a one-arc saving dominates every possible difference of entrance revenue. These positive-defect examples have a very different baseline from a negative input.

**PROVED · Verification method.** The lab fixes one exit at zero by translation and enumerates all remaining \(d-1\) exits. Bit masks track the sets with at least \(h\) incident tails. The sharp earning sums the numbers of outside sites with fewer than \(h\) tails for \(1\le h\le p\). The lab independently evaluates the returned cuts and their translated coverages. For the spectral comparison it divides the sine sums by \(\sin(2\pi/n)>0\), uses the recurrence \(u_{j+1}=x u_j-u_{j-1}\) at \(x=2\cos(2\pi/n)\), reduces modulo the minimal polynomial, and isolates its largest real root by rational intervals. Equal polynomials certify ties. Strictly separated intervals certify the remaining comparisons.

**PROVED · A general noncopied construction on regular tournaments.** On \(n=2d+1,\ d\ge2\), one has \(n^2\Gamma=d\) at the sharp slope. Every \(d\)-set sends \(d(d+1)/2\) arcs to its complement by counting its internal arcs. The rooted return at any vertex in integer units is the same count, and \(p=d-1\). Taking the full complement earns \(p\) above baseline. Only a head of fee \(d\) can improve this by removal. Such a head is unique if it exists, since it has \(I_j=R\) and two such heads would have an arc between them. Use \(R=I_j\) and omit \(j\) from its complement. Uniform \(j\) covers each vertex \(d\) times out of \(n\), attaining the upper bound. For the quadratic-residue tournaments at 7, 11 and 19 the lab verifies the paid new-exit optima \(3,5,9\) by enumeration. The tournament formula itself needs no transitivity.

### 3.2. PROVED · Unequal cells and a graph with sources

Use the alternating graph of §5 with sizes \(L,S,L,S\). Independent cell rotations and a half-turn reduce the dual to two prices \(p_L,p_S\) with \(2Lp_L+2Sp_S=n^2H\). For fixed exit counts \(u_i\) and entrance counts \(v_i\), minimize the internal fees in each interval cell by putting the exits first, the entrances last and the unused positions between. The external fee is \(\sum_i u_{i-1}v_i\).

To justify this compression in a cell of size \(m\) and degree \(r\), delete the \(m-u-v\) unused positions. All forward crossings through step \(z=r+u+v-m>0\) in the shortened circle survive. Here \(2z<u+v\). Their number is minimized by consecutive colors by the reflection argument of Turn 54 §4.3, which maximizes internal pairs at distance at most \(z\) and does not require \(z\le\min(u,v)\). In the stated placement, every exit-to-entrance crossing passes all deleted positions, so the lower bound is attained. For \(z\le0\) that placement costs zero. The lab counts the actual crossings, including when \(z\) exceeds a color size.

Enumerate the exit counts summing to \(d\), then maximize independently over each \(v_i\). This gives an upper envelope of lines in the total price of the large cells. Intersect active lines of opposite slopes until the envelope meets the intersection, with endpoint and zero-slope tests included. Mixing the two active cut orbits to equalize coverage proves the matching lower bound.

| \((L,S,d)\) | \(p_L,p_S\) | \(n^2\Gamma\) sharp | Paid new-exit lower bound |
|:---|:---|---:|---:|
|12, 11, 16|\(298/171,\ 130/57\)|\(1734/437\)|\(1297/437\)|
|16, 13, 20|\(374/265,\ 722/265\)|\(78687/7685\)|\(71002/7685\)|

In the first row the two active cuts cover fractions \((1/8,1/2)\) and \((1/2,5/22)\) in the two classes and cost 1 and 3 arcs. Their mixing weights are \(8/19,11/19\). In the second row these pairs are \((3/32,1/2),(1/2,7/26)\), with weights \(96/265,169/265\) and the same costs. The compressed optimal exits here are copies. For the last column move the last exit of the partially occupied cell one place forward. This breaks consecutiveness, keeps all entrances and adds exactly one arc to each cost. Thus the same mixtures work with new exits. Both graphs have two distinct rooted triangle counts, ruling out vertex transitivity. The lab also solves both full weak games.

For a sparse directed cut take the interval tournament on 11 vertices of degree five and three independent sources each sending to \(0,\dots,4\). At the sharp slope the full gain is \(65/7\), the paid new-exit optimum \(123/14\), in the same \(n^2\) units. The respective minimizing price vectors are
\[
 (4,3,4,3,4,3,2,0,0,2,3,0,0,0)/2,\qquad
 (2,2,2,2,2,1,0,0,2,0,1,0,0,0).
\]
The latter has an attaining uniform mixture of four entrance sets
\(\{5,6,7,8,9\},\{2,4,11\},\{1,3,12,13\},\{0,10\}\)
with new exit costs \(1,2,2,1\). The lab checks all exits for both duals and the primal mixtures, and gives the full weak certificate as well. A uniform price is unnecessary here.

## 4. BARRIER · Why the leading skew phase cannot give universal separation

**KILLED · Unconditional finite control.** On \(\mathbb Z/44\) use all steps \(1\bmod4\) and \(8,16,24,32\). This is a four-cycle with a relabeled 11-site interval in each cell. The leading frequency is 11. Even the best paid new two-window cut among *all* frequencies \(1,\ldots,43\), with the specified numerical tie order and its translates, has sharp gain \(-1\) in \(n^2\) units. In contrast take all vertices \(1\bmod4\) plus \(0,8,16,32\) as exits, and all \(3\bmod4\) plus \(8j\bmod44\) for \(j=7,9,10\) as entrances. This new cut costs one arc and gains \(+1\) under translation. This finite example depends on the tie convention.

### 4.1. PROVED · A conditional obstruction independent of ties

Fix either objective. **If it has any strict negative input**, then for every fixed \(b\ge3,L\ge1\) there is an ordinary negative outregular graph satisfying both restrictions of Turn 54 §7.1 on which the following entire menu loses against the uniform dual price.

* Order by the argument of an eigenvector for the largest eigenvalue of \(-\mathrm i(A-A^T)/2\).
* Use any cyclic interval of \(d\) exits, with any ordering of ties, and use **any** disjoint entrances.

The top eigenvalue can be required simple. The conclusion also covers reversed order. The assertion concerns this spectral rule. It makes no claim about a negative graph *also* near the global infimum.

**Proof.** First obtain a finite \(d_0\)-outregular orientation of density above a third. For the sharp objective take a strict violation by the rounding argument of Turn 52. For the weak objective take a triangle-free strict CH failure by the equivalence in Turn 52, including the strict lift at equality. In the sharp case positive indegrees can be arranged by the approximation with tuple witnesses. In the weak case restrict to a terminal strongly connected component, which preserves the degree and legality.

We can require that no indegree value occurs on more than \(1/24\) of the vertices. Replace each vertex by \(24g\) independent copies, grouped into 24 sets of size \(g\). In each prescribed join, a tail numbered \(u\) omits the heads numbered \(u,\ldots,u+j-1\bmod g\) in target group \(j=0,\ldots,23\). Each row loses \(276\) per join. Each target loses \(24j\) per incoming join. For fixed original vertex the 24 new indegrees are distinct because the old indegree was positive. The multiplicity bound follows by summing over the original vertices. Taking \(g\) large preserves strictness by convergence, and deletions preserve triangle-freeness. Call this graph \(B\), of order \(t\), density \(a_B\).

For \(m=3k+1\) large, form
\[
                  A=C_4\big[C_m^{1,\dots,k}[B]\big].             \tag{8}
\]
The four outer cells each have size \(mt\). Projection of triangles gives
\[
 a=1/3+(a_B-1/3)/(4m),\qquad T=T_B/(4m)^2 .
\]
Thus the sharp sign persists and the weak example has zero trace. In both cases \(H\to0\) and \(a-T/H\to1/3\).

**PROVED · The middle coordinate disappears.** Divide the Hermitian skew matrix by \(mt\). Its outer term is the four-cycle Hermitian skew matrix tensored with the projection onto constants inside a cell. Its inner term is block diagonal with norm at most \(1/2\) by the absolute row sums. The outer term has one eigenvalue 1 and all other eigenvalues at most zero. The top Rayleigh quotient is at least 1 on the outer leading character times the constant vector. The second eigenvalue is at most \(1/2\) by restricting to its orthogonal complement.

The subspace of vectors \(\mathrm i^h z_j\), indexed by outer cell \(h\), middle position and inner label \(j\), is invariant. Its restriction is
\[
               J_t/t+E,\qquad E=-\mathrm i(B-B^T)/(2mt).
\]
The middle interval has equal in- and outdegree, so its skew part kills constants. This subspace contains the test vector of quotient 1 and hence the unique top eigendirection. For the top eigenvalue \(\lambda\in[1,1+1/(2m)]\) normalize the inner vector up to a scalar as
\[
 z=(I-E/\lambda)^{-1}\mathbf1
   =\mathbf1+E\mathbf1/\lambda+u,\qquad
 \|u\|_\infty\le e^2/(1-e),\quad e=1/(2m).
\]
The mean of an eigenvector cannot vanish since \(\|E\|\le e\). The expansion follows from the absolute row bound. The first imaginary correction is \((d_j^--d_B)/(2mt\lambda)\) where \(d_B\) denotes the common outdegree. For distinct indegrees the first-order difference is at least \(1/(2mt\lambda)\). In \(\operatorname{Im}(z_j\overline z_l)\) the remaining error is at most \(2e^2/(1-e)+(e/(1-e))^2\), strictly smaller for sufficiently large \(m\) at fixed \(t\). Thus the four outer cells occur in separate consecutive arcs of phase, each ordered by indegree groups. The relative order within a group is immaterial.

**PROVED · Bounding every interval.** Measure sizes temporarily in outer-cell units. The exit interval has length \(1+(k+a_B)/m>4/3\) and less than two. It has two consecutive cells each occupied to at least \(1/6\). For two cells this follows from the unit capacity, and for three the middle is full and the ends sum to more than \(1/3\). In each of the two heavy cells at most two indegree groups are cut partially. Hence whole groups totaling at least \(1/6-2/24=1/12\) are selected. Every middle position contains that same fraction of selected inner labels. Each head of either heavy cell therefore receives at least \(kt/12\) arcs from the exits, by the \(k\) preceding middle positions. The next cell after the second heavy cell receives at least \(mt/6\) per head. On three cells the fee per head divided by \(n\) is at least \(1/192\) since \(k/m\ge1/4\). Choose \(m\) large enough that \(H<1/1000\) and \(a-T/H>3/10\). At uniform prices only the remaining quarter can contribute positive brackets. Earnings are at most \(H/4\), strictly below baseline.

**PROVED · Stability under the two restrictions.** Fix that finite construction. Independently replicate and use the reservation and trimming lemma of Turn 54 §7.1 with errors tending to zero. The new normalized Hermitian matrices differ from the replicated one by \(o(1)\) in Frobenius norm, since \(o(N^2)\) entries change at order \(N\) and the scale is \(4/N\). Replication adds zero eigenvalues. The fixed spectral gap implies simplicity and convergence of unit top eigenvectors after a scalar phase choice. Indeed their Rayleigh quotients in the unperturbed matrix approach the maximum, and the squared norm orthogonal to the old direction is bounded by the quotient loss divided by the gap. After multiplying by \(\sqrt N\), all but \(o(N)\) coordinates are arbitrarily close to the old scaled coordinates, which have a fixed positive minimum modulus. Consequently the same group order holds after discarding \(o(N)\) vertices, with different indegrees separated by a fixed angle. Any ordering of zero coordinates is harmless.

An interval remains an interval in the surviving order. The preceding occupancy estimates lose only \(o(1)\) in cell units. All but \(o(N)\) heads lose \(o(N)\) arcs by the total edit bound, uniformly for all choices of exits. Thus earnings are at most \(H_{\rm new}(1/4+o(1))\). Since the fixed input has strict negative defect and strict baseline margin, both persist. This proves the conditional obstruction even on the doubly restricted class. \(\square\)

**BARRIER.** This argument excludes a one-mode proof on every negative input unless the negative class is empty. It leaves open combinations of eigenvectors, direct use of the fee lists, and methods exploiting near-minimality. The two cyclic levels in (8) are essential to the argument that the phases miss a coordinate.

## 5. PROVED · Directed transport between gap components

Here use the sharp objective. For a finite probability kernel \(C\) with \(Cx=a\mathbf1,\ C+C^T\le J\), put \(X=\operatorname{diag}x,\ G=J-C-C^T\). Define the signed vertex balance
\[
 b_v=\left(3C^TXGXC-GXGXG\right)_{vv},\qquad
 \sum_v x_v b_v=3y-Z=D.                                         \tag{10}
\]
The equality is Turn 53 (2), equivalently \(2D=3\int G M-2Z+3\operatorname{Var}(Gx)\), with \(M=CXC^T+C^TXC\). This representation spends the variance automatically. For \(C=A+I/2,\ x_v=1/n\), write \(F=J-I-A-A^T\). In integer units use
\[
 B_v=n^2 b_v=2\big(3e_F(I_v)-e_F(F_v)\big),\quad
 \sum B_v=2\operatorname{tr}A^3-n(1+3d-n)(2+3d-n).               \tag{11}
\]
Here \(e_F\) counts unordered gaps. There is no diagonal contribution to the first term at \(v\) because \(F_{iv}=0\) on its incoming arcs.

Pool the balance at each vertex. A positive vertex may pay a negative one along an actual forward arc, or in the radius-two version also along an actual forward two-path. Capacity is its positive balance, used only once. Meeting all deficits proves \(D\ge0\). This transports vertex balances across gap components without an incidence condition on gap pairs.

### 5.1. PROVED · The entire alternating family, including internal gap triples

Take \(L>S>0\), \(n=2(L+S)\), complete joins to the next cell of \(L,S,L,S\), and internal intervals of degrees \(r_L=d-S,\ r_S=d-L\). Require \(0\le2r_m<m\) for each size and \(3d\ge n\). Put
\[
 f=L-1-2r_L,\quad j=S-1-2r_S,\quad u=L-S,\quad
 B=3(Sj-Lf)=3u(2d+1-L-S),\quad z=(j-r_S-1)_+ .
\]
Then the signed balances in (11) are exactly
\[
                 B_L=B,\qquad B_S=-B-z(z+1).                   \tag{12}
\]

**Proof.** The predecessors of a large vertex consist of the preceding small cell and a consecutive internal interval of length \(r_L\). Only the former contains gaps, numbering \(Sj/2\). Its gap set consists of the opposite large cell and \(f\) consecutive internal sites. There are \(Lf/2\) gaps in the opposite cell and \(Lf\) across these two parts. For a consecutive internal block of length \(f=m-1-2r\), the extra gap count is \(\binom{(f-r)_+}{2}\), by counting separations greater than \(r\). The opposite wrap cannot be an edge at these separations since \(f-1<m-r\). On the large side \(f-r_L-1\le S-L-2\), so this term vanishes. On the small side the same count contributes \(z(z+1)/2\). Interchanging sizes gives (12).

Send \((B+z(z+1))/L\) from every large vertex to every vertex of the *following* small cell. Each small vertex receives exactly its deficit. Since \(z\le(u-2)_+\) and \(B\ge u(L+S+3)\), we have
\[
             S z(z+1)\le S u^2 < uB .
\]
This is exactly the slack needed at a large vertex. In particular
\[
 \boxed{\quad n^3 D=2\{uB-Sz(z+1)\}>0\quad}                      \tag{13}
\]
in the half-diagonal convention. For zero diagonal the corresponding \(n^3D\) increases by \(n(3(3d-n)+2)\) by (11). Equal cell sizes give zero half-diagonal balance under the same degree assumptions. This proves both claims through the boundary \(3d=n\). No restriction on independent triples within the small cells was used. \(\square\)

**PROVED · A bounded reweighting on this family.** The payment per used arc is at most \(3B/(2d)\). Indeed \(z(z+1)/B\le u/(L+S)\) and \(2d<L+2S\), so
\[
 \frac{2d}{L}\left(1+\frac{z(z+1)}B\right)
 \le\frac{2(L+2S)}{L+S}\le3 .
\]
Thus one could use a constant times the uniform exit probabilities on this family. This suggests a test on arbitrary graphs.

### 5.2. KILLED · One step, and any bounded distortion of walk probabilities

On \(n=3d-1,\ d\ge18\), begin with steps \(1,\ldots,d\) and make the switch
\[
       0\to1,\ d+2\to d+3
       \quad\longmapsto\quad 0\to d+3,\ d+2\to1 .                \tag{14}
\]
The new pairs were gaps, and both degrees stay \(d\). Both conventions have density strictly between \(1/3\) and \(3/8\). At zero the old predecessor interval is still a clique. Its gap set is now \([d+1,2d-2]\setminus\{d+3\}\) together with 1. Only pairs involving 1 can be gaps within this set. The member \(d+1\) is adjacent to 1 and \(d+2\) now points to 1. There are \(d-5\) remaining gaps. Thus \(B_0=-2(d-5)\).

For \(v\in I_0=[2d-1,3d-2]\), the predecessor interval is unchanged. The only possible new internal gap is \(\{d+2,d+3\}\). Both endpoints occur only for \(v=2d-1,\ldots,2d+2\). Consequently all direct predecessors combined have at most 24 positive units, less than the demand. This proves one-step failure at arbitrarily large orders.

**PROVED · The total budget is positive.** Each deleted arc had zero reverse two-paths in the original interval, since the needed step sum was \(3d-2>2d\). In the graph after deletion the new arc \(0\to d+3\) has reverse step sum \(2d-4\), giving five two-paths. The other new arc \(d+2\to1\) has reverse sum \(d+1\), giving \(d\) two-paths. Neither deleted arc can occur on the enumerated paths, and the two new arcs have disjoint endpoints. Therefore the new rooted trace increases by \(3(d+5)\) and (11) sums to \(6d+30\), using equality for the original interval.

**KILLED · Uniform domination by walks.** Write \(P=A/d\). Suppose each positive vertex \(v\) may choose any probability mixture \(Q_v\) of the rows \(P^l_{v:}\), \(l\ge1\), and its payment to \(w\) is bounded by \(K(B_v)_+ Q_v(w)\). No fixed finite \(K\) works. Each entry of every such row is at most \(1/d\), by conditioning on the last step. The total positive balance is \(O(d)\). To see this without a distributional assumption, the initial balances vanish. Changing four unordered pairs affects \(e_F(I_v)\) by at most four at every vertex other than the two changed heads, and \(e_F(F_v)\) by at most four away from the four endpoints. At exceptional vertices changing a bounded number of set members costs at most a bounded multiple of \(n\). Summing gives \(O(n)=O(d)\). At zero the maximum receipt is therefore \(O(K)\) against demand \(2(d-5)\). This also excludes any bounded reweighting of a common walk-length law. It allows no conclusion about unrestricted routing along two-paths.

For each fixed \(K\) the same bounded-payment obstruction persists under sufficiently small positive soft perturbations. Mix the half-diagonal kernel with \(J/2\), retaining double regularity and a strict density window for small mixing parameter. The entry bound for the normalized transition matrix is \(1/(na)\), which also bounds every positive power. Choose \(d\) first with a strict shortage using this bound, and then use continuity of the signed balances and total positive mass. In particular support alone cannot justify a bounded walk multiplier.

### 5.3. PROVED · Scope of unrestricted routing

The lab constructs integer maximum flows and equal residual cuts. For (14) the one-step shortages at orders \(53,59,74,119,200\) are respectively \(2,6,16,46,100\). All five two-step shortages vanish. The alternating test covers 111 feasible triples with \(L\le21\), including \(3d=n\). These checks supplement the parameter proofs.

**KILLED · Arbitrary directed radii on general soft inputs.** Use 17 equal core masses \(10/230\) and six further masses \((8,9,10,10,11,12)/230\). Use rate \(49/50\) on the interval tournament of degree eight on the core and from every extra vertex to core sites \(0,\ldots,7\), zero elsewhere. The equal score is \(196/575\), strictly in the requested window. In (10) the first extra vertex has balance \(-2414682/8265625\), with no path entering it. Yet \(D=17903122/190109375>0\). The independent integer control in §3.2 also has unreachable deficits. This refutes a forward-only transport theorem for these balances on the whole soft domain.

**BARRIER.** On the tuple class every ordered pair is joined by a two-path. Unlimited two-step eligibility then makes transport feasible exactly when total supply covers total demand. That statement is the original inequality. The bounded-payment counterexample explains why simply distributing along the walk kernel loses information. The signed-balance method leaves the unrestricted sharp sign open.

## 6. PROVED · The fifth vertex distinguishes exchangeability from degree consistency

Use the law in Turn 53 (25) with denominator \(N=47\,625\,000\). Each weight there belongs to **one labeled pattern**. Order pairs lexicographically, with signs \(-1,0,1\) in that order. Keep assignments without directed triangles. In an orbit take the lexicographically least word and sort the representatives, indexing from zero. With permutations and simultaneous reversal there are 23 four-site and 184 five-site orbits. With permutations alone there are 32 and 317. A five-site extension has zero probability on every pattern containing a directed triangle by its four-site marginals.

### 6.1. PROVED · An exact extension even with disjoint products

Use reversal as well as permutations here. The following entries give the weight of **each labeled five-site pattern** in orbit \(i\), with denominator \(8100N\). All omitted weights are zero.

| \(i\) | Weight | \(i\) | Weight | \(i\) | Weight |
|---:|---:|---:|---:|---:|---:|
|0|101388650|1|66274650|2|48729600|
|4|4776450|24|1004400|36|160296000|
|42|337970625|44|193559200|46|66092100|
|62|3156300|78|3013200|99|24105600|
|105|12052800|109|5548500|111|56637900|
|118|67521600|129|190682850|130|34119900|
|131|21594600|132|46830150|133|22761000|
|134|99713450|140|12052800|166|537354000|
|170|125550000|173|30132000| | |

For each labeled four-site word \(w\), sum over the \(3^4\) assignments of signs from those sites to the fifth. The lab checks that this gives \(8100 W(w)\), for all 549 legal words and their original weights \(W\). This implies normalization and all four-site marginals. It also sums by the signs on \(01,02,12\) and \(34\). For every triple word \(u\) and disjoint sign \(s\), the sum is \(162(16+\mathbf1_{s\ne0})W_3(u)\), with \(W_3\) the original three-site marginal numerator. Thus every disjoint product through five sites holds. Symmetry and marginalization give the other placements. These finite integer sums prove existence without imposing any fifth-site conditional degree.

### 6.2. PROVED · One five-site linear inequality using outgoing degree alone

Use permutations **alone** for this certificate. For each four-site representative \(w_i\) and five-site orbit \(g\) define
\[
 M_{i0,g}=\#\{v\in\{-1,0,1\}^4:(w_i,v)\in g\},\qquad
 M_{i,j+1,g}=\#\{v:(w_i,v)\in g,\ v_j=1\}.
\]
Here \((w_i,v)\) interleaves the signs in the full pair order. If \(x_g\) denotes a labeled probability multiplied by \(50N\), an extension with conditional outgoing probability \(17/50\) at every old vertex must satisfy
\[
               x\ge0,\qquad Mx=b,\quad
 b_{i:}=W(w_i)(50,17,17,17,17).                                 \tag{15}
\]
The new condition holds for sampling from any outregular kernel. It follows by conditioning first on the four actual labels, since the fifth label is fresh. Even a conditional **lower** bound \(17/50\) forces equality here by the prescribed one-edge marginal.

Here is a single separating functional \(Y\). Each row lists \(i\) and the five multipliers in the order of (15). Zero rows are omitted.

~~~text
 0     0    0  155 -103    0
 1     0 -127   89    0  -16
 2   147   65 -119    0    0
 3     0    0    0    9    0
 4    -4    0    0    0   14
 6    39   38   -2    0  -55
 7     0    0  -28   42    0
 8   194  -82  -59  -90 -170
 9   -14 -102  185  -81    0
10     0  -24    0    9   22
11    10    0    0    0    0
12   176   21    0 -142  -95
13   -33  122    0   24    0
14     0    0    8    0    0
15     0   -7    0    0    0
16     0   43    0    0  104
17     0    0    0  128   19
18     0    0    8   29    0
19     0    0    0   39    0
20     0    0 -193  105   25
22     0  105  -32   96    0
23    22    0  -21  -17    0
24    13    0    0    0    0
25     0   85   -3    0    0
26   -14    0   32    0    0
27     0    0    0   15    0
28    13    0    0   20    0
29     5    0    0    0    0
30   -21    0    0    0    0
~~~

The exact products are
\[
 \boxed{\quad Y^TM\ge0\quad(317\text{ columns, 13 zeros}),\qquad
                  Y^Tb=-10\,520\,937 .\quad}                     \tag{16}
\]
The reproducible finite proof loops over the 32 representatives and 81 sign choices. For a legal extension add \(Y_{i0}+\sum_{j:v_j=1}Y_{i,j+1}\) to the accumulator of its orbit. The minimum accumulator is zero. The scalar on the right uses only the 32 original labeled weights. Thus (15) is impossible. No reversal symmetry of the proposed extension, indegree equation, disjoint product, PSD condition or price assumption is used.

**PROVED · A second, direction-blind degree test.** Replace the four sign tests by \(v_j\ne0\) and the four 17s by 34. A putative extension can now be averaged with its reversal since the constraint is invariant. Use the 23 and 184 orbits. The lab's integer matrix **ADJ** has nonnegative product on all 184 columns, with 65 zeros, and scalar product \(-29\,030\,784\). This excludes constant conditional gap probability \(16/50\) by itself. Direction-blind here refers to the *degree constraint*. The four-site conditioning patterns still record directions.

### 6.3. PROVED · A robust inequality for the positive-return test class

The same five-site calculation retains information when every arc has a reverse two-path. For a row-equalized kernel of score \(a\), independently sample five labels and orient each distinct pair of positions according to the rates, with independent pair choices conditional on the labels. Let \(p_i\) be the probability of the *particular* labeled legal representative \(w_i\) on the first four positions, using the permutation-only indexing of (15). Then
\[
  \boxed{\quad
  \sum_i p_i\left(Y_{i0}+a\sum_{j=1}^4Y_{ij}\right)+143T\ge0 .
  \quad}                                                        \tag{16a}
\]
Indeed allow all 582 permutation orbits on five sites. Define \(c_g\) by the accumulator in (16), still summing only over legal four-site conditioning words. Write \(m_g\) for the number of labeled patterns in the orbit and \(t_g\) for its number of unordered cyclic triangles. The exact check gives
\[
     20c_g+143m_gt_g\ge0\quad\text{for every }g,\qquad
     \max_{t_g>0}\frac{-c_g}{m_gt_g}=143/20 .
\]
Weight by the probability of one labeled member of each orbit. Conditional outdegree gives the first term in (16a), and the expected number of cyclic triples is \(\binom53 2T=20T\). This proves the bound. At the pseudolaw the first term is \(-10\,520\,937/(50N)\) and the trace is zero. The factor 143 is the cost of this specific orbitwise extension of the certificate. No optimality over other inequalities is asserted.

**BARRIER · Minimality.** For the fixed law, within the hierarchy of nonnegative exchangeable marginals with outgoing degree equations, four sites pass by Turn 53 §6 and five fail by (16). The same is true for the adjacency-degree version. Exchangeability and disjoint products alone still pass at five. This determines the first failing order of these particular tests on these particular data. It does not bound the degree of arbitrary matrix identities on actual kernels, or prove that every law at \(17/50\) fails at five.

## 7. PROVED · An all-cutoff cut problem with separated, paid exits

Let \(q\ge3\) be an integer. In this section the domain has zero diagonal. For an equalized soft kernel on a probability space with masses \(x\) put
\[
 \begin{split}
 T_j&=\operatorname{tr}((CX)^j),\qquad
 r_q=\lceil(5q-3)/2\rceil,\qquad
 f_q(a)=\frac{6}{q5^{q-1}}\left(\frac{(a-1/q)_+}{4}\right)^{r_q},\\
 \mathcal D_q&=\sum_{j=3}^q(6/j)T_j-f_q(a),\qquad H_q=f_q'(a)/6 .
 \end{split}                                                     \tag{17}
\]
These are rational on rational data. Universal nonnegativity is **equivalent to CH at cutoff \(q\)**. Indeed Turn 52 (4) implies it since \(6/j\ge6/q\) and rounding the exponent up weakens the floor. Conversely a strict legal failure after the cycle lift of Turn 52 has every \(T_j=0\). Downward row equalization preserves any strict violation. At three (17) is exactly the sixth-power objective.

For an ordinary outregular graph \(A\) put
\[
 W_q=\sum_{l=1}^{q-2} A^l/n^{l-1},\quad
 c_q(R,S)=\mathbf1_R^TW_q\mathbf1_S/n^2,\quad
 \Gamma_q=\min_\pi\max_{R,S}\{H_q\pi(S)-c_q(R,S)\}
                      -(aH_q-\sum_{j=3}^q T_j).                 \tag{18}
\]
Use the same disjoint pairs with \(|R|=d\). Each entry of \(W_q\) is at most \(\sum_{l\ge1}a^{l-1}\le2\). The baseline follows by averaging \(R=O_i,S=I_i\), since \(\operatorname{tr}(AW_qA)/n^3=\sum_j T_j\). This accounts for repeated labels in longer walks. The coefficient \(6/j\) cancels the \(j\) possible new positions.

### 7.1. PROVED · Uniform improvement across orders

Let \(D_*\) be the infimum of (17) over all finite soft kernels with the actual minimum score. Ordinary outregular orientations have the same infimum. To see this, draw \(N\) independent labels with law \(x\) and use independent orientation choices on unordered pairs conditional on the labels, as in Turn 52. For any fixed \(\eta>0\), all degrees are at least \(N(a-\eta)\) with probability \(1-o(1)\) by the fourth-moment bound and a union bound. In the expected normalized trace, tuples of distinct sites contribute \((N)_j T_j/N^j\), and the rest contribute at most \(\binom j2/N\). Conditional on good degrees, the expected nonnegative weighted trace sum is at most the original sum plus \(o(1)\) by dividing the unconditional upper bound by the success probability. Take a good realization at most that conditional mean, and trim to the common degree \(\lfloor N(a-\eta)\rfloor\) for \(a>\eta\). Then let \(\eta\) tend to zero. The zero-score case poses no obstruction to an infimum since the empty graph has value zero. This proof avoids any assumption of independence on repeated cell pairs. The additional tuple and rectangle conditions can be imposed near a negative infimum, replacing the rectangle tail threshold \(N/3\) by \(N/q\) in Turn 54 §7.1. The reservation union bound becomes \(3^N(1-\rho)^{N^2/(5q)}\), and the edit bound for \(T_j\) is \(j\) times the changed ordered-pair fraction.

Take an optimal primal mixture for (18), write \(\sigma=\min_i\Pr(i\in S)\), and let \(\bar c_j\) be the expected cost from the \(l=j-2\) summand. Add mass \(u\) of the mixture, scale old masses by \(1-u\), put no arcs between new sites, and use exit and entrance profiles
\[
               (1-2u)\mathbf1_R+2u\mathbf1,\qquad
               (1-2u)\mathbf1_S,\quad 0\le u\le1/4 .
\]
Every score is at least \(a+u(\sigma-a)-2u^2\sigma\), as follows directly for old rows and by \((1-u)(a+2u(1-a))\) for new ones. In a \(j\)-walk with exactly one new position the conditional cost is at most \(\bar c_j+2u\) because all entries of the path product with probability weights are bounded by one. The probability of two or more new positions is at most \(\binom j2 u^2\). Consequently
\[
 T_j'\le (1-u)^jT_j+ju(1-u)^{j-1}(\bar c_j+2u)+\binom j2u^2
 \le T_j+ju(\bar c_j-T_j)+j(j+1)u^2.
\]
Use the supporting line of \(f_q\) and \(0\le H_q\le1/2\), immediate from (17). Summing gives
\[
 \mathcal D'_q\le\mathcal D_q-6u\Gamma_q+20q^2u^2,\qquad
 \boxed{\quad \frac{2}{5q^2}\Gamma_q^2\le\mathcal D_q-D_* .\quad} \tag{19}
\]
For the last assertion take \(u=\Gamma_q/(10q^2)\). This is permissible since \(T_j\le a^{j-1}\) by dropping the closing edge and \(\Gamma_q\le H_q+\sum T_j\le1\).

### 7.2. PROVED · Positive cost and distance from every copied exit

Write \(\operatorname{dist}(R,U)=|R\setminus U|\) on the \(d\)-sets. Here is a quantitative replacement result for (18), also valid for (1) at either slope. Suppose
\[
 1\le k\le n/(1024q^2),\qquad n\,2^{-k}<1/2 .
\]
On \(a>1/q\), restrict to \(e_A(R,S)>0\) and
\(\operatorname{dist}(R,O_j)>\lfloor k/2\rfloor\) for every \(j\).
The restricted value is at least the full value minus \((2+5k)/n\).

**Proof.** Fix arbitrary prices, and start with any maximizing cut. If necessary add one head outside \(R\) receiving an arc from \(R\). Such an arc exists since each of the \(d\) tails has \(d\) exits. This costs at most \(2/n\). Protect one such tail and head. Uniformly exchange \(k\) of the remaining tails for \(k\) outside vertices other than the protected head. Remove incoming replacements from the entrance set. The expected lost \(\pi\)-mass is at most \(k/(n-d-1)\le3k/n\). With probability at least half it is at most \(6k/n\). Additional cost is at most \(2k/n\).

There are \(\binom{d-1}k\binom{n-d-1}k\ge(n/(2qk))^{2k}\) equiprobable distinct exit sets. A ball of radius \(\lfloor k/2\rfloor\) has at most
\(\sum_{i\le k/2}\binom ni^2\le(2\mathrm e n/k)^k\) members, by the binomial tail bound (or expand \((1+k/(2n))^n\) and bound the small powers below). The fraction in any one ball is at most \((8\mathrm e q^2k/n)^k<2^{-k}\). Avoiding all \(n\) balls therefore has probability greater than half. Both requirements hold together for some exchange. Since \(H_q\le1/2\), total loss is at most the stated amount. This holds for every price vector, so minimizing proves the claim. \(\square\)

**PROVED · Whole-plane formulation.** On a negative input let \(k=\lfloor n\mathcal D_q^2/(4096q^2)\rfloor\). Test only orders satisfying the two displayed exchange conditions, and use the separated paid menu just defined. Then
\[
 \boxed{\ \mathrm{CH}(q)\ \Longleftrightarrow\
 \Gamma_q^{\rm sep}>\mathcal D_q^2
       \text{ on every such negative input}.\ }                 \tag{20}
\]
The two incidence restrictions of §7.1 may be included. If CH fails, approach \(D_*<0\) at arbitrarily large orders. The exchange conditions eventually hold, and (19) forces even the full gain to tend to zero while \(\mathcal D_q^2\) stays bounded below. The other implication is vacuous. The replacement bound adds substance to this equivalence. On that sequence, requiring positive cost and excluding whole balls about copies loses at most \(2/n+5\mathcal D_q^2/(4096q^2)\) in the dual optimum. There is no assumption that the original counterexample has bounded order. The same argument at three applies to the sharp objective with universal sharp nonnegativity on the left.

**BARRIER.** Neither removing strategies nor the descent estimate constructs a winning distribution at a negative infimum. In particular the one-mode obstruction of §4 concerns all negative inputs, whereas (19) constrains a specific minimizing sequence.

## 8. PROVED · Reproduction and scope

Run from the workspace directory.

~~~sh
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn55_global_datg_lab.py
~~~

The lab uses Python integers, rational numbers and exact symbolic arithmetic. Sparse feasible solutions and separating multipliers are stored as integers. No solver status or floating eigenvalue is a premise. The orbit tests reconstruct all columns from sign tuples. The cut tests check upper bounds against all relevant exits or all compressed exit counts, and evaluate attaining primal mixtures. The flow tests verify conservation, capacity and equality with a residual cut. The additional algebra checks include the two-price sums, the two cyclic levels in (8), (10) at unequal weights, and the actual enlarged matrices and insertion coefficients of (17)–(19) for \(q=3,\ldots,7\). Finite checks do not extrapolate a sign to untested graphs.

**OPEN · Remaining obligation.** For the weak objective at three, (3)–(7) give simultaneous price restrictions at the scale required by Turn 54. A global contradiction would have to exclude such a price law on negative near-minimizers, or construct the common paid distribution by another argument. The fifth-site obstruction removes one specific relaxation witness. The transport argument handles a family on which all component-local accounting failed. Neither establishes the general inequality. No unrestricted CH proof or counterexample is claimed.

