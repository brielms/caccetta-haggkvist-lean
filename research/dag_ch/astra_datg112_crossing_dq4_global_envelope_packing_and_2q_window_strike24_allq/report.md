# DATG 112 · Crossing the fourth degree by packing record witnesses

**Direct all-cutoff CH, strike 24.** All graphs in this chapter are finite, nonempty, simple and directed. There are no restrictions on indegrees. We write \(q\ge2,\ g=q+1\). Freeness means that no positive closed walk has length at most \(q\), equivalently that there is no cycle that short. A floor \(d\) means minimum outdegree at least the positive integer \(d\).

## 1. Results and method

**Theorem A (order).** Every free graph of floor \(d\) has \(n\ge qd+1\) in the union
\[
 \boxed{6d\le5q,\qquad (q\ge42,\ d\le q),\qquad
 (q\ge60,\ d\le q+3),\qquad
 (d=q+\Delta,\ \Delta\ge4,\ q\ge\max\{256,9\Delta(\Delta-2)\}).}
\]
The first two ranges give pointwise growth \(|H_j(x)|\ge jd\) through \(j=\lceil q/2\rceil\) at every order. The last range includes \(q+4,q+5,q+6\) from 256 on, and extends through \(q+1+\lfloor\sqrt{1+q/9}\rfloor\). All conclusions here have paper proofs, including a finite integer certificate in the companion program. Earlier independent degree strips can of course still be used.

**Theorem B (boundary).** For \(q\ge60,\ d=q+2\), at order \(n\le qd+1\) one has \(n=qd+1\), double \(d\)-regularity, saturation and \(|H_j(x)|=jd\) for every \(1\le j\le q\). In the trap-bearing case the graph is uniquely \(C_g[C_g]\). Gate 17's one-arc configuration is impossible through \(D=q+2\) for \(q\ge60\), and through **\(D=q+3\) for \(q\ge256\)**, without a weighted minimality or connectivity assumption.

**Other conclusions.** For \(q\ge256\) the record lemma reaches \(2q-1\), the envelope size assertion reaches \(2q-20\), and pairwise disjointness holds through \(\lfloor3q/2\rfloor\), all unconditionally. Section 8 proves an intrinsic multi-rank trap-free theorem through \(q^2/200\) from \(q=480\), including an integer mass version. Section 9 proves the sharp arc excess \(r(r+3)/2\) on strong sets of order \(g+r\), even for arbitrary \(r\ge0\).

The starting points are [DATG 107 §§B–B′](../astra_datg107_single_coord_q1_order_2q2_and_shen_subquadratic_window_strike19_allq/report.md), [Carbon 1 §§1–4](../carbon1_linear_window_beyond_q_and_multilayer_repairs_allq/report.md), [Carbon 4 §§2–4](../carbon4_gate17_onearc_and_atom_peeling_beyond_2q2_allq/report.md) and [Carbon 2 §I.1](../carbon2_post102_cross_pillar_fusion_and_new_datg_frontiers/report.md). We give the arguments needed here independently. In particular we replace the cascade of prefix cuts in the finite bridge by a stronger sampling estimate and a backwards induction on retained rows.

The distinction between an arc of the graph and a transition between traps matters. A transition may consume several steps. Section 10 gives a charging cycle with at most \(q\) cells. The proof uses two other facts. A record restarts the process for the remaining half-radius. A vertex travelling through an envelope either catches the forward process, or exposes a trap for which a whole set of possible charges was unused. Traps with few subsequent records can occupy only a bounded number of final positions in any list of charges.

### Notation and elementary tools

Write \(O_x,I_x\) for the successor and predecessor sets, \(O(S)=\bigcup_{x\in S}O_x\), \(\Gamma S=S\cup O(S)\), \(\partial S=O(S)\setminus S\), and \(F_t(S)=\Gamma^t S\). The positive ball \(H_j(x)\) uses lengths \(1,\ldots,j\), with \(H_0=\varnothing\). Set \(i=\lfloor q/2\rfloor,\ l=\lceil q/2\rceil\). The horizons \(i,l\) always count with multiplicity. For distinct ordered pairs the two tests \(y\in H_i(x), x\in H_l(y)\) are disjoint. If \(G_*\) counts pairs passing neither test, then
\[
 \sum_x(|H_i(x)|+|H_l(x)|)+G_*=n(n-1).                         \tag{1}
\]
Deleting arcs down to exactly \(d\) per row preserves freeness and can only shrink balls. Replacing any retained vertex by an independent fiber of positive integer size and lifting arcs to complete joins also preserves freeness, by projection. The outdegree of a copy is the sum of the fiber sizes of its retained successors. A nontrivial fiber creates at least two gaps in (1), since a walk between its labels projects to a closed walk.

Use \(W_0=\varnothing,\ W_1=S,\ W_{t+1}=\Gamma W_t,\ L_t=W_t\setminus W_{t-1}\). Ordinary starts are \(S=O_x\), so \(W_t=H_t(x)\). Other starts are called seeds. Put \(D_t=td-|W_t|\). A mark is a strict record of \(D_t\) at \(t\ge2\), above all earlier values including zero. If every mark has last layer \(d-1\), each raises the previous maximum by one and \(D_{t-1}\) equals that previous maximum. With \(N_j(S)\) marks through \(j\), for \(1\le |S|\le d\),
\[
 |W_j|\ge (j-1)d+|S|-N_j(S).                                   \tag{2}
\]

## 2. Record extraction and the finite bridge

Induct on the degree for fixed \(q\), assuming order \(qa+1\) at every smaller positive degree \(a\). When only this assumption is made, the assertions are conditional record lemmas. Theorem A will discharge the assumptions in its order ranges.

At a mark \(j\), put \(b=|L_j|,\ v=d-b\ge1,\ X=W_{j-1},\ a=|X|,\ A=L_{j-1},\ C=L_{j-2}\). Write \(c,e,f\) for the last three layer sizes before \(j\) in descending time order, using zero for missing layers. Every row before \(A\) keeps \(d\) exits in \(X\), and each row of \(A\) keeps at least \(v\). Subtraction gives
\[
 a\le (j-1)d+v-1,\quad c\le d+v-1,\quad c+e\le 2d+v-1,\quad
 c+e+f\le3d+v-1.                                               \tag{3}
\]
For seeds of size at most \(d-1\) the bound on \(a\) improves by one, because \(D_1\ge1\). If \(j=2\) the first layer has internal floor \(v\). If \(j\ge3\) let \(U\) be those members of \(A\) unable to reach \(W_{j-2}\) inside \(X\). Then \(O(U)\subseteq U\cup L_j\). A nonempty \(U\) has internal floor \(v\), hence size at least \(qv+1\) when \(v<d\). The case \(v=d\) is excluded below by order at floor \(d-1\). At \(j=2\) use \(U=W_1\), with the same order argument. In particular
\[
 (q-1)v\le d-2.                                                \tag{4}
\]
For \(d\le q\) this is impossible. Through \(2q-1\) it forces \(v=1\). A terminal strongly connected component \(T\) of \(U\) then has size \(g\le w\le d\). Some row in it has internal degree one by order at degree two. Consequently \(B_T=\partial T=L_j\) has size \(d-1\). We call any such strong set of size \(g,\ldots,d\) with boundary \(d-1\) a trap. The degree-two input follows already from the elementary base below. Through \(2q-1\) there is only one terminal component since two would need \(2g\) points.

### 2.1. Completion estimates

Here are details for excluding \(U=\varnothing\). Write \(D=d-1,\ N=qD+1\). If balls through \(l\) have already been proved at degree \(D\) and \(a<qD+1\), we can use \(N=qD+2\) for completed graphs over subsets of \(X\). Equality at \(qD+1\) would require clones and also zero gaps by (1). Without deleting any vertices the upper cost is \(a+c(D-v)_+\), by giving each deficient row copies of a retained successor. Also \(a\le qv,\ v<d\) is impossible by restriction.

For a sampling layer \(Y\) of size at most \((r+1)q\), with order known at degree \(r+1\), repeatedly remove a vertex with at most \(r\) exits among those remaining. Such a vertex exists by that order bound. Number removals earliest first. Retain a fixed set outside \(Y\). Suppose each \(Y\)-row has at least \(r+E\) exits in this set together with \(Y\), \(E\ge1\). Independently sample each site of \(Y\) with probability \(1/t\), \(u=1-1/t\). Start a chain at each sample. Each visited site is retained at fiber size \(D\). At a row with \(k\) fixed exits test \((E-k)_+\) predetermined earlier exits for a sample. On a hit the row is paid. On a miss with \(k>0\), pay at most \((D-k)_+\) extra copies at a fixed exit and stop. If \(k=0\) on a miss, continue to the earliest tested exit. All subsequent tests lie strictly before the entire current test. Thus tests on the deterministic miss path are independent even conditional on sampling the start, or missing any set whose minimum is the start.

An upper bound \(B\) for the expected cost of one chain, including its start, is
\[
 B=\max\{T_0,D/(1-u^E)\},\qquad
 T_0=\begin{cases}2D-E&D\ge t+E-1,\\2D&\text{otherwise}.\end{cases}       \tag{5}
\]
Indeed \(D+u^{(E-k)_+}(D-k)_+\le T_0\) at a fixed exit, using successive ratios up to \(k=E\). A continuation costs at most \(D+u^E B\le B\), by backwards induction. Overlapping chains can be paid by addition. If \(c=q+1,\ v\ge2\) in direct sampling one can take \(r=0,\ E\le v\) and increase the improved \(T_0\) by one. The only cyclic case is a chordless spanning cycle and all rows then have at least \(v-1\) fixed exits, requiring no earlier tests.

A preceding row with \(k<d\) of its \(d\) heads in \(Y\) pays at most \((k-1)_+u^k\) in expectation at a fixed exit. With \(k=d\) start at the earliest head on a miss. Thus put
\[
 K=\max\{\max_{1\le k<d}(k-1)u^k,\ Bu^d\}.
\]
When a row has more than \(d\) available heads, select any \(d\) for this bill. The two upper bounds on completed order are
\[
 \begin{array}{ll}
 Y=A:& a-c+cB/t+eK,\quad E\le v-r_A,\\
 Y=C:& a-c-e+m(1+J)+eB/t+fK,\quad E\le s-r_C,\\
 & m=(c-d+s)_+,\quad J=\max(D-1,u^h B),\quad
 h=\max(1,v-\lfloor(c-1)/q\rfloor).
 \end{array}                                                    \tag{6}
\]
Here \(r_Y=\lfloor(|Y|-1)/q\rfloor\) except for the indicated cycle optimization. For the second bound retain \(m\) members of \(A\). If \(v>r_A\) in the ordinary peeling order, keep the first \(m\) removals. Each retained row keeps \(h\) exits into this prefix and \(W_{j-2}\). Otherwise, when \(U=\varnothing\), use increasing distance to \(W_{j-2}\) and \(h=1\). At most \(d-s\) deletions were made. Each retained front row with a fixed successor can pay there at cost \(D-1\). Otherwise it has \(h\) candidates in \(C\) and starts a chain at their minimum only on a miss, giving \(J\). Only \(L_{j-3}\) farther back can lose exits. At \(j=3\), if \(m=0\), the whole first layer would already have internal floor \(s\), impossible for the parameters here (\(s\ge3,\ |W_1|\le d\le2q\)). More generally the same conclusion holds when \(|C|\le qs\). All tests use strict inequality against \(N\), hence some realization contradicts order.

### 2.2. Scalar certificate and backwards induction

For \(q\ge2d-2\) ordinary growth follows directly. Degree one follows a walk. At a first failure through \(j\le l\), for \(b>0\) the single-layer cost is at most
\(jd-2d+b(2d-1-b)\le jd+d^2-3d\).
For \(j\le d-1\) this is at most \((2d-2)(d-1)\), and for \(j\ge d\) at most \((2j-1)(d-1)\) (difference \( (d-2)(j-d)+1\)). For \(b=0\) use \(jd-1\le(2j-1)(d-1)\) for \(j\ge2\). Both contradict order at \(D\). Summing complementary growth proves order at each induction step.

For \(q<2d-2\), the finite part of the proof uses the following completely specified integer test, implemented by **bridge**. At parameters \((a,v,x)\) use the given upper bound \(a\) and \(c\le C_*=d+v+x-1,\ e\le d+C_*-c,\ f\le2d+C_*-c-e\). The bounds on \(a\) used below are strictly below \(qD+1\). Use the increased \(N\) just for \(d\le q\).

* Reject \(v=d\), \(a\le qv\), or \(a+C_*(D-v)<N\). Otherwise take \(\lceil(N-a)/(D-v)\rceil\le c\le C_*\).
* Split \(c\) at \(q,q+1,2q,3q,4q\). Try the first line of (6) at both endpoints with one period and \(E=\min(v-r_A,20)>0\). If needed test each integer \(c\) separately. A direct-only call stops here.
* For each remaining \(c\), split \(1\le e\le d+C_*-c\) at multiples of \(q\). Use the second line at both endpoints of each slab with one choice \(3\le s\le15,\ r_C<s<d,\ E=s-r_C\). Both lines are affine on their respective intervals. Periods from 3 through 20 suffice. The program tries specified subsets of these periods and stops on a strict certificate.

For \(2\le q\le101\) take upper degree \( \lfloor5q/6\rfloor\) below 42, \(q\) from 42 through 59 and \(q+3\) thereafter. At every degree above the elementary base test \(v=1,\ldots,d\) with \(x=0\), and \(a=(l-1)d-1+v\) for \(d\le q\), \(a=ld-2+v\) otherwise. The latter covers ordinary starts through \(l\) and seeds of size at most \(d-1\) through \(l+1\). The only 20 calls needing a further argument have \(v=1,\ d\le q\).

Here take the **first** failure and write \(z_t=|W_t|-td\ge0\) before it. At \(t=j-1\), \(z_t=0\). Maintain \(W_t\) plus \(x-z_t\ge0\) retained later vertices, each of these later rows having one retained successor and each row of \(L_t\) having at least \(s\) retained successors. Start at \(x=0,s=1\). We maintain \(d+sx\le qs+[s\ge2]\) and \(d+x\le qs\). No subset of this last layer and the retained later rows can be trapped away from \(W_{t-1}\). Otherwise give each later row in the trapped subset up to \(s-1\) copies of one successor, obtaining floor \(s\) on at most
\[
 d+z_t+s(x-z_t)\le d+sx.
\]
If the extra one is used, the uncompleted order is at most \(d+x\le qs\), and a clone contradicts zero gaps at degree \(s<d\). At \(t=1\) the entire nonempty retained set is trapped since \(W_0=\varnothing\), giving the desired contradiction.

For the backwards step take the least \(1\le s'<d\) with \(d+s'(x+s')\le qs'+[s'\ge2]\) and put \(x'=x+s'\). If \(z_{t-1}>x'\) then \(u=d-|L_t|=z_{t-1}-z_t>s'\). The direct-only test with \(a=(t-1)d+x+u,\ v=u,\ x_{\rm test}=x+1\) excludes this, by subtracting earlier ball floors. The verifier uses \(t-1=l-2,l-3,\ldots,1\) in order, which upper bounds the needed indices for any smaller starting \(j\). Thus one can keep precisely \(x'-z_{t-1}\) vertices of the combined last layer and later rows by increasing distance to \(W_{t-1}\), deleting exactly \(d-s'\) vertices. This proves the invariant at the next step. The 108 tested steps verify existence, the crossing tests and both maintained inequalities. This finishes the finite argument.


### 2.3. Infinite arithmetic

The next table covers the remaining \(q\), and also gives the conditional doubled-window record lemma. We relax to
\[
 a\le (q+1)d/2+v,\quad c\le d+v,\quad c+e\le2d+v,\quad c+e+f\le3d+v .
                                                                    \tag{7}
\]
This even allows descent at a tie with intact earlier ordinary ball floors. In the narrow range \(q\ge102\) use \(q/2\le d\le q+3\), in the wide range \(q\ge256\) use \(q/2\le d\le2q-1\). Smaller degrees in Theorem A use the elementary base.

| Range | \(v\) | layer | \(t\) | \(E\) | \(s\) |
|---|---|---|---:|---:|---:|
| narrow | 1–3 | \(C\) | 12 | 10 | 12 |
| narrow | 4–11 | \(A\) | 14 | 3 | |
| narrow | 12–\(d-1\) | \(A\) | 16 | 10 | |
| wide | 1–14 | \(C\) | 20 | 14 | 18 |
| wide | 15–28 | \(A\) | 22 | 12 | |
| wide | 29–\(d-1\) | \(A\) | 24 | 26 | |

Indeed the sampled layer sizes in these rows are at most \(3q,2q,3q,5q,4q,4q\), respectively. Use
\[
 M=\max(2,(1-u^E)^{-1}),\quad
 K_*=\max((t-1)u^t,M(d_0-1)u^{d_0}),\qquad B=J=MD
\]
as upper bounds with \(d_0=51,128\) respectively. The maximum and the tail bound follow by taking successive ratios of \((k-1)u^k\) with \(d_0\ge t+1\). Take \(v\) at its upper endpoint in (7), which only relaxes the domain. For direct sampling take \(e=2d+v-c\). For a step back put \(f=3d+v-c-e\), \(e=0,2d+v-c\). In both cases take \(c=0,d+v\). Indeed the positive part defining \(m\) makes each resulting cost convex in \(c\). At those corners the costs are affine or convex quadratic in \(d\) (the \(m\) values are zero or constant), so use both degree endpoints. The check **margins** subtracts the cost from \(qD\). Each resulting polynomial has degree at most two in \(q\). At the lower cutoff its value is positive and its first and second forward differences are nonnegative. This certifies every larger integer by the basis \(1,z,\binom z2\) with \(z\) distance from the cutoff. The check includes the extreme prefix bound \(qD-a>0\) even at \(v=d\).

Hence a mark requires nonempty \(U\) and (4). The narrow range gives all ball and order assertions up through \(d=q\) in Theorem A. Above \(q\) the induction will use §§4–6. In the wide range the proof covers all starts of size at most \(d\) through \(l+1\).

**Removing the smaller-degree assumption in the wide range.** At fixed \(q\ge256\) induct from the exact result through degree \(q\), proving the weaker order \(q(d-1)+1\) and the unit record conclusion at every degree up to \(2q-1\). For the step at \(d>q\) it suffices to compare the completed order against \(qD-q+1\). The verifier subtracts the additional \(q\) from every wide margin, including the envelope margins of §3. Peeling uses only degrees at most five. To exclude trapped sets for \(v\ge2\), use exact order for \(v\le q\), and for \(q<v<d\) use \(q(v-1)+1>2d\) by the weaker induction. The case \(v=d\) is already excluded by the prefix bound. Hence the unit records hold. Ordinary starts now give \(|H_j|\ge j(d-1)+1\) for \(1\le j\le l\), proving the weak induction by (1). This proves the wide assertions without a conditional appeal to CH.

## 3. The envelope lemma

**Lemma 3.1.** Suppose \(q\ge256,\ q+1\le d\le2q-20\), with the unconditional weak order just proved. Every mark at \(j\ge3\) through \(l+1\) has \(|U|\in\{d-1,d\}\). At \(j=2\) the same holds for starts of size \(d-1\) or \(d\). The set \(U\) has unique terminal component \(T\), internal floor one and \(\partial U=\partial T=B_T\).

**Proof.** Only the lower size bound needs proof. Here \(c\le d,\ c+e\le2d,\ c+e+f\le3d\), and the analogous four-layer sum is at most \(4d\). If \(c\le d-14\), discard all \(A\), sample \(C\) with \(s=14,\ t=20,\ E=12\). Indeed \(e\le2d-g<3q\). At \(j=3\) the first layer alone would have floor 14. Otherwise the cost is bounded above by
\[
 a+eMD/20+(3d-q-e)K_* .
\]
Here and below use \(d_0=257,\ a\le(q+1)d/2+1\).

Now \(c\ge d-13\). If \(|U|\le d-2\), keep \(m_1=(c-d+2)_+\le2\) members of \(A\setminus U\) nearest \(W_{j-2}\) and delete the rest of \(A\). These rows have one successor each, and \(C\) has floor two in the retained set. A subset of the combined front unable to reach \(W_{j-3}\) would, after adding at most \(m_1\) copies of successors, have floor two on at most \(e+2m_1\le d+17\le2q\) vertices. This rules out \(j=3\) as well. For \(j\ge4\) retain the first \(m_2=(e+m_1-d+19)_+\) of that combined front in increasing distance to \(W_{j-3}\). At most \(d-19\) sites of \(C\) are deleted. The rows of \(L_{j-3}\) never entered \(A\), so they retain 19 exits. Sample this third layer with \(t=22,E=15\), since \(f\le2d+13-e\le5q\). If the fixed set is empty, this layer would already contradict order at degree 19. The upper cost is
\[
 a+(e+2-d+19)_+(1+MD)+fMD/22+(3d+13-e-f)K_* .
\]
In the first display check \(e=0,2d-q\). In the second check \(e=0,d+13,\ f=0,2d+13-e\). As in §2.3 these endpoint upper bounds are convex in \(d\), and **envelopes** verifies the positive margins at both degree endpoints for all \(q\ge256\). This proves the lemma. \(\square\)

Call any set of the kind in Lemma 3.1 an envelope. We may shrink a size-\(d\) envelope with \(w<d\) to size \(d-1\) by deleting a source among its extras. Indeed outside \(T\) the remaining induced graph is acyclic (fewer than \(g\) vertices), and \(T\) sends nothing to it. The terminal component and boundary are unchanged.

**Lemma 3.2 (short access and disjointness).** For \(d=q+\Delta,\ 1\le\Delta\le\lfloor q/2\rfloor\), every site of an envelope reaches each point of its boundary in at most \(\Delta\) steps. The same holds for a trap alone. Any choices for distinct traps are disjoint, allowing either object for either trap.

**Proof.** Write \(w=g+r\). Call a row of \(T\) full if it has only one internal exit, hence hits every member of \(B_T\). In \(T\), copy one internal successor of each full row. The degree-two order bound gives at least \(2q+1-w\) full rows, or at most \(2r+1\) others. In fact the latter bound is \(2r\), since there is a full row and equality at order \(2q+1\) would have a clone gap, impossible by degree-two growth and (1).

From any point of \(T\) a full row lies within \(r\) internal steps. Otherwise all points through distance \(r\) are nonfull. Rows at distance less than \(r\) have two internal exits, so the closed ball contains at least \(1+2r\) points by the degree-two half-radius bound. To apply that bound when more distant rows are deficient, add exits from deficient rows into a disjoint directed circulant of steps 1 and 2 on \(2q+1\) points. There are no arcs back, and the specified ball does not change. This is a contradiction, also for \(r=0\). The extras reach \(T\) in at most \(d-w\) steps. Thus access costs at most \(d-w+r+1=\Delta\). In particular \(F_s(B_T)\) avoids every such envelope for \(s+\Delta\le q\).

If two traps are nested properly, an arc leaving the smaller inside the larger has a head returning to the smaller within the size difference, and the smaller can reach this head in at most \(\Delta\) steps. This closes a short walk. For incomparable overlapping traps there is an exit from the intersection into each difference by strength. The two heads are in opposite boundaries and reach one another within \(\Delta\) steps each. Hence the traps are disjoint. If envelopes overlap, take a terminal component of their intersection. It cannot be either terminal trap since the other envelope cannot hold both. Thus in each envelope an arc from this component leaves the intersection. The two heads again lie in opposite boundaries, giving the same contradiction. This also covers an envelope against a bare trap. Every envelope is understood to have internal floor one and a unique terminal trap, as in Lemma 3.1. \(\square\)

At \(n\le qd,\ \Delta\ge2\), there are consequently at most \(K\le\lfloor qd/(d-1)\rfloor=q\) distinct traps with envelopes. At \(qd+1\) the same cap holds for \(\Delta\ge3\). The qualification on \(\Delta\) matters for the floor.

## 4. Charging, including the old boundary

For each horizon \(h=i,l\) use (2) at ordinary roots. At \(x\in T\) instead use \(S=O_x\cap B_T\) and write \(k=|O_x\cap T|\). A shortest cycle through \(x\) has no extra exit of \(x\) on the cycle, giving \(k\le w-q\). In particular \(S\ne\varnothing\). The internal positive ball starts at \(k\) and grows by at least one per step until all other points have been reached, by strength and absence of returns. For \(h\le q\), \(k+h-1\le w-1\). Adding (2) for this disjoint exterior seed therefore gives
\[
 |H_h(x)|\ge hd+(h-1)-N_h(S).                                  \tag{8}
\]
This cancels the missing boundary exits exactly. Full rows use the common process \(W_t(T)=F_{t-1}(B_T)\). Denote its mark count by \(p_t(T)\).

Assign each counted mark to the terminal trap of its preceding layer. At a fixed root and horizon targets are distinct. A charge to \(T\) implies the root reaches all of \(B_T\) by time \(h\) and lies outside \(T\). Thus it lies outside \(F_{q-h}(B_T)\). These exclusions are disjoint by Lemma 3.2. The number of charges to \(T\) is at most
\[
 n-w-(q-h+1)(d-1)-\gamma_{q-h}(T),\qquad
 \gamma_a(T)=a-p_{a+1}(T)\ge0,                                  \tag{9}
\]
by (2). At \(n\le qd+\epsilon\), ignoring \(\gamma\), the gain minus the two charge caps is at least
\[
 (w-d)q+2d-q-2-2\epsilon.                                       \tag{10}
\]
For \(q\ge60,\ \Delta=1,2,3,\ \epsilon=0\), adding \(w\) to (10) gives at least \((3-\Delta)q+2\Delta-1>0\). Summing over disjoint traps contradicts (1) when \(n\le qd\), including the empty family. This completes the earlier degree steps of Theorem A. At \(\epsilon=1,\ \Delta=1,2\) all balances are nonnegative and positive except for \(w=g,\ \Delta=2\). Thus there are zero gaps in each trimming at the boundary in this range. At \(\Delta=1\) there are no traps.

For \(\Delta=2\) equality in the presence of a trap forces \(w=g,\ \gamma_l=0\) there and at every other trap. Every such trap is a directed \(g\)-cycle completely joined to its boundary. The mark at step two from that boundary makes the boundary itself another such cycle, since its size is \(g\). Iteration gives \(g\) disjoint cells before any possible repeat, by freeness and complete joins. These exhaust \(g^2\) vertices, and the next cell must be the first. The product \(C_g[C_g]\) is saturated. A missing internal arc shortens the internal cycle, and any missing cross arc closes a cycle of length at most \(q\) around the cells. Hence the original graph equals this trimming. Its degrees are \(g+1\) in each direction and the positive ball contains \(j\) internal points and \(j\) whole cells through \(j\le q\).


## 5. Global accounting above the third degree

Throughout §§5–6 let \(q\ge256\), and either \(\Delta=3\) or \(\Delta\ge4,\ 9\Delta(\Delta-2)\le q\). In particular \(\Delta\le q/32\) (separate \(\Delta\le8\) and \(\Delta\ge9\)). We work at \(n\le qd+1\) with exactly \(d\) exits. For the new exact order steps we also have smaller-degree order by induction. Call a trap packed if it has an envelope, and choose one envelope \(U_T\) for each, of size \(u_T=d-1\) if possible and \(d\) otherwise. In the latter case \(T=U_T\). Throughout, envelopes used to witness individual marks may differ from the chosen ones.

Start with (8) on **all** strong traps and ordinary processes elsewhere. We will sometimes replace the process on an extra \(x\in U_T\setminus T\) by the common mark list of \(T\), proving (8) with \(p_h(T)\) for that vertex. Each such new charge reaches the entire target boundary by \(h\) and is outside the target envelope, as will be checked below. In every case (9) holds with \(w\) replaced by \(u_T\) at a packed target. Indeed a root of \(T\) using its exterior seed cannot charge \(T\). An ordinary extra cannot charge its own trap either. The witnessing envelope for such a charge lies in a positive layer reached from \(x\). Paths leaving \(U_T\) go through \(B_T\), from which no envelope of \(T\) is reached in this time. Inside \(U_T\) there are only \(d-2\) other vertices and the root cannot return. All other roots are outside this envelope. In particular two different origin rows or two different targets refer to different slots in the sum of the caps.

An unpacked target is possible only at step two of a smaller seed, by Lemma 3.1. Only nonfull strong rows use such seeds. If there are any unpacked traps, their gains cover **all** charges to them. Indeed the latter total at most \(4(\Delta-1)n/g\) across both horizons, by the nonfull count and disjointness. One unpacked trap alone earns \(g(q-2)\), more than this bound since \(n/g\le d,\ \Delta\le q/32,\ d\le33q/32\). We can discard their net contribution. In particular the following estimates can use just the packed targets.

When \(d-1\) rows earn \(h-1\) on each horizon, the two-horizon gain minus the caps ignoring \(\gamma\) at a packed trap is
\[
 (d-1)(q-2)-2n+2u_T+(q+2)(d-1)\ \ge\ 2(u_T-q-\epsilon)          \tag{11}
\]
for \(n\le qd+\epsilon\). This is nonnegative even at \(\epsilon=1\). We now account for the rows which might fall short of this benchmark.

### 5.1. Exact restart after a mark

Suppose a mark at \(t+1\le h\) has witnessing trapped set \(U\) of size at least \(d-1\), with terminal \(T\). Write \(W_t\) for its prefix. Then
\[
 W_{t+a}=W_t\ \sqcup\ F_{a-1}(B_T)\qquad(1\le a\le h-t).         \tag{12}
\]
The union identity follows from the recurrence. For disjointness, at most one point of \(L_t\) is outside \(U\). If present this point reaches \(W_{t-1}\) in one step, by the definition of \(U\) (at \(t=1\) there is no such point). Each row of \(W_{t-1}\) keeps at least \(d-1\) exits in \(W_{t-1}\cup U\). Every vertex of \(W_{t-1}\) reaches \(U\) within \(t\) steps. Otherwise complete the rows of \(U\) to floor \(d-1\) by exits into a disjoint circulant of steps \(1,\ldots,d-1\) on \(q(d-1)+1\) points. A short walk cannot return from the addition and the first \(t\) steps from this vertex remain in \(W_{t-1}\). At degree \(d-1\) the ordinary record lemma after trimming gives at least \(t(d-2)+1\) positive endpoints. Yet \(|W_{t-1}|\le(t-1)d\) by (3) and the unit record, and \(d+1>2t\). This is impossible. Thus all of \(W_t\) reaches each boundary point within \(t+1+\Delta\) steps, so a return from that boundary in \(h-t-1\) steps would contradict \(h+\Delta\le q\).

Since \(D_t\) was the previous maximum, subtracting it from later deficits identifies the subsequent marks exactly with the marks after step one of \(W_a(T)\). In particular the remaining list has length \(p_{h-t}(T)\). This is a statement about actual distances. It makes no acyclicity assumption on the transition graph.

### 5.2. Following the common forward process from an extra vertex

Fix a packed \(T\) with extras and a horizon \(h\). Abbreviate \(W_b=W_b(T)\). For a chosen cutoff \(m\le h\) call a trap **missed** if it is packed, is wholly in \(W_{m-1}\), and is not a mark target of this common process through \(h\). Write \(H\) for their number. Each missed trap \(R\) has at least
\[
 f_T\ge 2q+2-w\ge q+2-\Delta                                   \tag{13}
\]
unused slots in its charge cap at \(h\). Indeed all full rows of \(T\) reach \(R\) by \(m-1\), hence every member of \(B_R\) by \(m\). They are outside \(U_R\) and \(F_{q-h}(B_R)\), but none charges \(R\). The slots are indexed by origin row, target and horizon, so omissions from distinct \(T\)'s or different targets add.

Take an extra \(x\) and a subset \(S\subseteq O_x\cap B_T\) of size \(s\le q\) with \(s>H\). Denote \(R_b=F_{b-1}(S)\subseteq W_b\). Consider the \(a\)-th mark through \(m\), at step \(t+1\), with trapped set \(U'\), terminal \(T'\), and suppose no earlier such mark has had a full row of its terminal reached by \(R\) by the preceding time. Then
\[
 |W_t|=td-a,\qquad |R_t|\ge(t-1)d+s-H,\qquad
 |R_t\cap U'|\ge |U'|-d+a+s-H.                                  \tag{14}
\]
Here is the induction proving the middle inequality. There is no step-two mark of the packet \(S\) since \(s\le q\). Any of its marks through \(t\) has an envelope and a target contained in \(W_{t-1}\). It cannot be a later common mark, by layer disjointness. For an earlier common mark at \(b+1\) with no full row hit at time \(b\), the packet could not charge its trap earlier or at \(b+1\). Nor can it do so later through \(h\). A witnessing envelope for a later charge must lie in \(W_b\), because the rest of \(W_h\) comes from that trap's boundary, which cannot reach any of its envelopes in the available time. It would have to lie outside \(R_b\), whereas by (14) at that earlier mark
\[
 |W_b\setminus R_b|\le d-a_{\rm earlier}-s+H<d-1 .
\]
Thus all packet targets through \(t\) are missed traps, and (2) proves (14). In particular the induction does not identify two different witnesses for the same trap.

There are at most \(|U'|-g-r'+2r'\le2\Delta-2\) points of \(U'\) other than full rows, where \(|T'|=g+r'\). So by the \(2\Delta\)-th mark the packet must hit a full row at its preceding time. On the first such hit at \(t\), \(x\) reaches \(B_{T'}\) by \(t+1\). If \(x\) reaches all \(B_T\) in at most \(b_0\) steps and \(t+b_0-1\le h\), it reaches all of \(W_t\) by \(h\). The union in (12) therefore gives **all of \(W_h\)** by \(h\) from \(x\). It also has \(h\) distinct positive endpoints inside \(U_T\) by walking internally. These are disjoint from \(W_h\). Consequently
\[
 |H_h(x)|\ge hd+h-1-p_h(T).                                     \tag{15}
\]
The common marks through step \(t\) have their boundaries inside \(W_t\). At \(t+1\) the full hit suffices, and later marked boundaries are reached from \(B_{T'}\) on time. Hence every assigned charge is legitimate. There is no charge to the originating \(T\), and different chosen envelopes are disjoint.

### 5.3. Many marks and few marks

Call a packed trap rich if \(p_{i-\Delta}(T)\ge2\Delta\), and poor otherwise. At a rich trap apply §5.2 with \(m=i-\Delta\) and \(b_0=\Delta\). Write \(Z=U_T\setminus T\). Its topological order shows that the \(a\)-th extra has at least \(a+1\) boundary exits, since it can hit at most \(|U_T|-a\) internal points. If \(H<|Z|\), use packets of size \(H+1\) wherever possible. At most \(H\) extras fail this size test. If \(H\ge |Z|\), simply use ordinary processes for all extras. Thus the missing gain is at most \(H(h-1)\), covered by (13). Full rows never change process. Adding the two horizons and using the distinct unused slots proves the rich estimates simultaneously, even when the savings occur at other traps.

Let \(P\) count the poor traps. When \(P<9\Delta\), keep ordinary processes on their extras. By (11) the total shortfall below \(nqd\) in the sum in (1) is at most
\[
 P(\Delta-2)(q-2)<9\Delta(\Delta-2)(q-2)<n
\]
for \(\Delta\ge4,\ q\ge9\Delta(\Delta-2)\), since smaller-degree order gives \(n\ge q(d-1)+1\). This contradicts \(n\le qd\).

When \(P\ge9\Delta\), start the count afresh, with no gains assigned to **any** extras and no missed-slot savings. A poor trap has \(p_l(T)\le3\Delta\). By (12), in each list any charge to a poor trap with an envelope witness lies among the last \(3\Delta+1\) charges. A smaller seed may have one additional step-two charge. Thus total charges to poor traps are at most \(2(3\Delta+2)n\). Each poor trap earns at least \(g(q-2)\) by (8). At all other packed traps the loss against (11) is at most \(K(\Delta-2)(q-2)\le\Delta n\), by the global packing bound \(K(d-1)\le n\). Unpacked traps pay for their own charges as before. Finally
\[
 9\Delta(q+1)(q-2)>(7\Delta+4)qd\ge(7\Delta+4)n ,
\]
since \(9(254/256)>8(33/32)\). This contradicts (1). The two cases finish the induction for Theorem A. In particular the proof does not spend unused slots at a poor trap twice.

## 6. Gate 17 at the next degree

Let \(\Delta=3,\ n=qd+1\). Keep (8) at all strong vertices. Only \(w=g\) can need an extra row in (11), and in that case the chosen envelope has a single extra \(x\) which reaches \(T\) in one step, so \(b_0=2\). Use §5.2 with \(m=h\). If \(H>0\), (13) pays for the missing \(h-1\) without changing the row. Otherwise take \(s=\min(3,|O_x\cap B_T|)\ge2\). At a mark with terminal \(g+r'\) the number of points other than full rows is at most \(|U'|-g+r'\), with \(r'\le2\). The strict comparison in (14) is
\[
 |U'|-d+a+s>|U'|-g+r'\quad\Longleftrightarrow\quad a+s>2+r',
\]
since \(d-g=2\). This gives success at the second mark for \(s=3\) and the third for \(s=2\). The timing condition holds since \(t\le h-1\).

If \(p_h\le1\), keep the ordinary process on \(x\). The unused term \(\gamma_h\) in the **complementary** cap is at least \(h-p_h-1\), leaving at most one unit unpaid. The only case still requiring a bound is \(p_h=2,\ s=2\) with a possible missed full hit at the second mark. Here \(x\) sends to all \(g\) points of \(T\). At the second mark \(t+1\), (14) gives at least \(|U'|-d+4\) hits, hence a point \(y\in T'\), since there are at most \(|U'|-g\) extras. The row of \(y\) hits at least \(d-1-r'\) points of \(B_{T'}\). The seed of these points grows by at least \(d-1\) per step in the cumulative sense of (2). Its evolution through \(h-t-1\) is disjoint from \(W_t\) by (12). All these points are reached by \(x\), as is \(W_t\) via the initial cycle. They avoid \(U_T\). Thus
\[
 |H_h(x)|\ge g+td-2+(h-t)(d-1)-r'\ge hd+1
\]
because \(q\ge256,\ h\le l,\ r'\le2\). Assign this row gain one and no charges. Together with \(\gamma_h\ge h-3\) at most one unit is still unpaid. The two units in (11) cover the two horizons. Hence (1) forces zero gaps.

For completeness, the Gate 17 data are
\[
 I_x=P,\quad I_y=P\sqcup\{x\},\quad O_x=R\sqcup\{y\},\quad O_y=R\sqcup\{z\}
\]
for distinct \(x,y,z\) in a free \(D\)-outregular graph on \(qD+1\) points. Replace \(x\to y\) by \(x\to z\). This duplicates \(y\) independently over the graph with \(x\) deleted. The new graph has the same floor, projects to a free graph, and has both ordered twin gaps. This contradicts the zero-gap conclusions above, in §4 or directly from (1) in the ball ranges. No minimum-order assumption is involved.

## 7. Boundary rigidity without traps

Take \(d=q+2,\ q\ge60\) and \(n=qd+1\). By §4 we need only consider graphs with no trap in any \(d\)-trimming. In every trimming, ordinary balls through \(l\) satisfy the floors, and so do all seeded processes through \(l+1\) in the sense of (2) with **zero** marks. Equality for ordinary radii \(i,l\) holds at every root by (1), also in the original graph by monotonicity and (1).

**Lemma 7.1.** In a trimming there is no nontrivial strong set \(A\) of size at most \(d+2\) with \(|\partial A|\le d\).

**Proof.** Put \(B=\partial A,\ k_a=|O_a\cap A|\). A shortest cycle through \(a\) gives \(1\le k_a\le |A|-q<d\). Take \(S_a=O_a\cap B\). Its seeded ball through \(i-1\) steps has at least \(id-k_a\) points. Inside \(A\) the two-step positive ball has at least \(k_a+1\) by strength and freeness. Both fit in \(H_i(a)\) of size \(id\), so they intersect. For each \(a\) choose an internal walk of length one or two ending at such a point \(a'\), and a label \(b\in S_a\) reaching \(a'\) in at most \(i-1\) steps. Every row at internal distance at most \(q-i=l\) from \(a'\) misses \(b\), by freeness.

Iterate the choices on a periodic orbit of the finite map \(a\mapsto a'\) and concatenate the walks periodically in both directions. Its support \(P_0\) has at least \(q+1\) points. Let \(P_h=\Gamma_A^h P_0\). For a position on the periodic walk, in the last \(l+1-h\) positions ending there are at least \(\lfloor(l+1-h)/2\rfloor\) chosen endpoints. Their labels are distinct, since each later jump starts within \(l\) steps after the earlier endpoint and cannot use its label. Each of those labels is missed at every point within \(h\) further internal steps from the given position. Thus every row in \(P_h\) has at least \(\lfloor(l+1-h)/2\rfloor\) internal exits in \(A\). Some row has at most two exits in \(P_h\) by degree-three order, since \(|A|\le3q\). Counting the consecutive expansions gives
\[
 |A|\ge q+1+\sum_{h=0}^{l-1}(\lfloor(l+1-h)/2\rfloor-2)_+
 =q+1+\lfloor(l-3)^2/4\rfloor>2q+1 ,
\]
a contradiction. The last inequality holds from 60 by \(l\ge q/2\). \(\square\)

We descend in the original graph, allowing degrees above \(d\). If equality at \(i\) does not descend to every earlier radius, some \(2\le j\le i\) has \(|H_j|=jd,\ |H_{j-1}|>(j-1)d\). With \(v=d-|L_j|>0\) the bounds are \(a\le(i-1)d+v,\ c\le d+v,\ c+e\le2d+v,\ c+e+f\le3d+v\). A closed prefix \(v=d\) contradicts order. A trapped part would have size at least \(qv+1\), forcing \(v=1\) since \(q\ge60\). In any trimming it still has internal floor one and exterior boundary at most \(d-1\). A terminal component thereof contradicts Lemma 7.1. This includes \(j=2\), where the whole first layer is trapped. For \(j\ge3\) with no trapped part apply (7) or the finite **bridge** with \(x=1,\ a=(i-1)d+v\), checked for \(60\le q\le101\). All completion estimates need only lower bounds on retained degrees. This proves equality down to radius one, hence exact outdegree. If adding an arc preserved freeness, the resulting graph would either equal the saturated product by §4 or again satisfy the trap-free argument. Both alternatives force exact outdegree, contradicting the new arc. Therefore the graph is saturated.

Each first layer has a sink in its induced graph. Otherwise a terminal component has at least \(g\) points and boundary contained in the second layer of size \(d\), contradicting Lemma 7.1. Select a sink \(f(x)\in O_x\). Its \(d\) exits are exactly \(H_2(x)\setminus O_x\), so iteration gives \(H_j(x)=\bigcup_{a=0}^{j-1}O_{f^a(x)}\). Indeed expanding the union adds only the next row by the radius-two identity. Saturation forces every other point to be reachable by \(q\) steps, since an absent reverse arc must close a short cycle if inserted. Hence at \(j=q\) the union has size \(qd\), forcing disjointness and all asserted ball equalities. Each \(I_x\) avoids \(H_{q-1}(x)\) and \(x\), so has size at most \(d\), with equality everywhere by summing degrees. This proves Theorem B.


## 8. A quadratic window with intrinsic traps, and weights

Here the graph need not be trimmed. A rank-\(v\) obstruction means a nontrivial strong induced set \(T\) with
\[
 qv+1\le |T|\le d+v-1,\qquad |\partial T|\le d-v .
\]
Put \(R_d=\max(0,\lfloor(d-2)/(q-1)\rfloor)\).

**Theorem C.** If \(q\ge480,\ d\le q^2/200\), at every root through \(l\) one has \(|H_j|\ge j(d-R_d)\), and \(n\ge q(d-R_d)+1\). If there is no rank-\(v\) obstruction for \(1\le v\le R_d\), one has \(|H_j|\ge jd\) and \(n\ge qd+1\). In fact every ordinary strict record yields such an obstruction at its own \(v\).

**Proof.** Use induction on \(d\) for the weaker unconditional conclusion. Degrees through \(q\) already have the ball floor, so suppose \(d>q\). A completion to degree \(D=d-1\) need only have order at least \(q(D-R_D)+1\). In (3) we have \(a\le ld\), so the available additional order divided by \(D\) exceeds
\[
 q/2-q/190-3,                                                   \tag{16}
\]
since \(R_D\le q/190,\ D\ge q\). This also rules out \(v=d\). For \(j=2\) the first layer itself has floor \(v\), and for \(j\ge3\) it remains to force \(U\ne\varnothing\).

Set
\[
 t=\lceil q/12\rceil,\quad r=\lfloor3d/q\rfloor,\quad
 v_0=r+\lceil t/2\rceil,\qquad s=r+\lceil3t/4\rceil .
\]
The degrees used for peeling are at most \(r+1\le q\), so have exact order. Both sampling layers have size at most \(3d\). Write \(p=3/8\). The first four terms in \((1+1/(t-1))^t\) exceed \(8/3\), the difference multiplied by \(6(t-1)^2\) being \(9(t-1)-1\). Hence \(u^t<p\). In (5) use \(B=3D\) at \(E=\lceil t/2\rceil\), and \(B=2D\) at \(E=\lceil3t/4\rceil\), since \(p<(2/3)^2,\ p^3<(1/2)^4\). Both allow \(K\le pt\), as \(d\ge11t,\ 33p^{11}<p\) and the large-degree tail decreases.

For \(v\ge v_0\) use direct sampling. For smaller \(v\) with no trapped part use the second line of (6), with \(J\le2D\). In the latter bound replace \(v\) by \(v_0\), and \(e,f\) separately by \(2d+v_0-c,\ 3d+v_0-c\). Convexity again permits \(c=0,d+v_0\). At zero, \(m=0,\ e\le3d,\ f\le3d+v_0\). At the other endpoint \(m=v_0+s,\ e\le d,\ f\le2d\). The two normalized upper bounds, including direct sampling, are
\[
 6d/t+(3+v_0/d)(d/D)pt,\qquad
 (2+1/D)(v_0+s)+2d/t+2(d/D)pt .                                \tag{17}
\]
Use \(d/t\le12q/200,\ d/D\le480/479,\ t\le q/12+1,\ r\le3q/200,\ v_0/d\le1/12\). The two resulting affine bounds are strictly below (16) at 480 and have smaller slopes, as verified in **quadratic**. If the fixed set is empty at \(j=3\), then \(C\) already has floor \(s\) and size at most \(3d\le qs\), impossible.

We have forced a terminal strong component of internal floor \(v\) in the trapped part. For \(v>q\), the weaker induction at \(v\) would already give more than \(2d\) vertices since \(q(v-R_v)\ge q(q+1-q/190)>2d\). Hence \(v\le q\) and exact order at \(v\) gives \(qv+1\) points. This proves (4) and the stated intrinsic obstruction, without trimming away exterior heads. The running maximum increases by at most \(R_d\) per mark, so (1) proves the weak induction step. Without obstructions there are no marks. \(\square\)

**Integer masses.** Give the vertices positive integer weights \(a_x\), total \(N\), with \(a(O_x)\ge d\) everywhere. Exclude strong sets of weight between \(qv+1\) and \(d+v-1\) with exterior weight at most \(d-v\) for the same ranks. Independent fibers of these sizes give Theorem C with \(|H_j(x)|\) replaced by \(a(H_j(x))\). Fix a root copy. At every positive radius its ball is a union of whole fibers, by complete joins. The trapped part of the penultimate layer is a union of whole fibers as well, since membership in that layer and reachability to the earlier prefix are constant on fibers. Its terminal component found in Theorem C has an internal predecessor for every member. Every other label of that member can be substituted on the incoming arc and has the same exits back into the component, so lies in the same component. Thus the **extracted** obstruction does take whole fibers and has exactly the stated projected sizes. Counting the ordered same-fiber gaps gives the strengthened order inequality
\[
 N\ \ge\ qd+\frac{\sum_x a_x^2}{N}.
\]
In particular with \(d=\min_x a(O_x)\) this proves the weighted inequality \(\min_x(a_x+q\,a(O_x))\le N\) whenever some row minimizing \(a(O_x)\) has \(a_x\le\lceil\sum a_y^2/N\rceil\). In particular this condition is automatic for masses in \(\{1,2\}\), since any 2 makes the ratio strictly larger than one. The conclusions also apply in common rational units satisfying the indicated integer bound after rescaling. Arbitrary real diagonal weights with no such condition remain outside this argument. Section 10 gives a separating example for the minimizing-row condition.

## 9. Sharp internal arc excess

**Theorem D.** For every \(q\ge2\) and every \(r\ge0\), the maximum number of arcs of a strong free graph of order \(g+r\) is
\[
                         g+r+\frac{r(r+3)}2 .
\]

**Proof.** Take a shortest cycle \(C\) of length \(a\). It has no chords. Let \(s=g+r-a\) and let \(M\) count unordered nonadjacent pairs among the \(s\) outside points. There are \(\binom{s}{2}-M\) outside arcs. We show there are at most \(3s+M\) arcs between \(C\) and its complement.

Write \(p_x,b_x\) for the numbers of incoming and outgoing arcs at \(x\) from and to \(C\). When both are positive, each entering site lies one or two steps before every exiting site, since a shorter return around \(C\) would contradict minimality of \(a\). Thus \(p_x+b_x\le3\). We pay for the excess at sites with \(p_x>3\) or \(b_x>3\) by missing pairs.

For \(p_x>3\) choose a shortest path
\(x=x_0,x_1,\ldots,x_{m-1}=y,x_m\in C\)
to the cycle, breaking ties by minimizing the last outside point \(y\) in a fixed total order. Then \(p_x\le\min(a,m+1)\). Indeed if \(m+1<a\), the entrance must be one of the \(m+1\) predecessors of the endpoint cyclically. Otherwise the trivial bound suffices. Charge the \(p_x-3\) pairs
\[
                   \{x,x_j\},\qquad 2\le j\le p_x-2 .
\]
They are missing, since a forward chord shortens the path and a reverse one closes a cycle of length \(j+1<a\). Also \(j\le m-1\). No two such charges coincide since distance to \(C\) strictly decreases on the path, specifying the charging endpoint. Use the reversed construction for \(b_x>3\), with the same uniqueness within that direction.

For a double charge the forward path must end its outside part at the other charging vertex \(y\), since all earlier points have zero exits into \(C\). Thus \(m=p_x-1\). If \(m+1<a\), two distinct exits of \(y\) give two distinct intervals of \(m+1\) possible entrances, with intersection of size at most \(m\), impossible. Hence \(p_x=a,\ m=a-1\). Symmetrically \(b_y=a\) and the distance from \(C\) to \(y\) is \(a-1\). Here \(a\ge4\). The first interior point \(x_1\) of the outside path has no contact with \(C\). An exit would shorten the forward distance, and an entrance would shorten the distance to \(y\). Charge the duplicate to one unit of its unused allowance of three. Different double charges use different such points. If the first interior point is shared, swapping the remaining paths is possible at the same shortest length, so the tie rule gives the same \(y\). Its single reverse path can have only one double charge, at its last outside site in reverse order. This proves the required accounting, including when the outside graph itself has cycles.

Therefore the excess over order is at most \(3s+\binom{s}{2}-s=s(s+3)/2\le r(r+3)/2\). Equality is attained by \(C_g\) labelled cyclically from 0, a transitive tournament of \(r\) additional sites, all arcs from 0 and 1 to them and from them to 2. Every cycle through these sites must return from 2 around the rim to 0, and the detour back to 2 uses at least two arcs. The graph is strong and has \(g+3r+\binom r2\) arcs. In particular the next maxima after \(0,2,5\) are \(9,14,20,27\). \(\square\)


## 10. Exact controls and limits

The following graphs test the limits of individual proof steps. In a cyclic list of cells below every cross arc goes to the next cell. A cycle using such an arc must go all the way around. A circulant of steps \(1,\ldots,k\) on \(qk+1\) points is free because \(q\) steps advance by at most \(qk\). Its \(j\)-ball consists of the next \(jk\) points for \(j\le q\), and each missing arc is blocked by a reverse path of length at most \(q-1\).

1. **Pointwise and rank obstructions.** For \(k=1,2\), put \(d=qk+1\). An outside source points to every vertex of that circulant. The circulant points completely to an independent cell of size \(d-k\). Follow this by \(q-1\) independent cells of size \(d\) and return to the circulant, with complete joins. The graph is free and \(d\)-outregular. At the source \(|H_2|=2d-k\). Thus pointwise growth can fail at \(q+1\) and unit records can fail at \(2q+1\). This does not decide the transitional degree \(2q\).
2. **Tight hosts.** On \(g\) cyclic cells take the same circulant internally at every site and use complete forward joins. Then \(d=k(q+1)+1,\ n=qd+1\), and \(j\) whole following cells plus \(jk\) internal points give \(|H_j|=jd\). These are saturated and doubly regular, with sinkless rows. The ordinary circulant of steps \(1,\ldots,q+2\) on \(q(q+2)+1\) points has a sink in each row and the same ball equalities, illustrating the other boundary behavior.
3. **Local loss.** For \(\Delta\ge3\), take \(g\) cells of size \(d-1\). Each contains \(T=C_g\) and a transitive list \(Z\) of \(\Delta-2\) extras. The cycle points to the whole next cell, each extra points to the entire cycle and all later extras, and receives enough forward exits to make outdegree \(d\), taking an initial segment of the next cell in cycle-first order. This is the envelope family at \(n=(q+1)(d-1)=qd+\Delta-1\). In (10) with the order-test cap \(n\le qd\), the cycle alone, even credited its own size, gives \((3-\Delta)q+2\Delta-1=7-q\) at \(\Delta=4\). The graph illustrates the local geometry. It is above the order-test cap.
4. **Why the charging graph can cycle.** Alternate \(k=\lceil(q+1)/2\rceil\) cells of size \(d\) with \(k\) independent gaps of size \(d-1\). A large cell has the cycle and transitive extras as in item 3, with exits completed into its gap. Each gap sends completely to the next large cell. From \(B_T\) the first three layer sizes are \(d-1,d,d-1\). The third layer is a mark charging the next cycle. Thus the transition digraph has a \(k\)-cycle with \(k\le q\) while the host needs \(2k>q\) cross steps for a return. Here \(q\ge4\) suffices for the third step to lie in the extended half horizon.
5. **Few marks are possible locally.** Use just one size-\(d\) cycle-and-extras cell as in item 4, then its gap, then \(q-1\) independent cells of size \(d\), returning by complete joins. Its order is \((q+1)d-1\). From the gap there are no marks through \(l+1\). The envelope can be shrunk by a source as in §3. Hence freeness and the envelope alone impose no positive lower bound on the early mark count. At \(\Delta=4\) the estimate (11) with only the cycle paid and even the full \(q\) nonrecord credits at the boundary test gives \(4-2(q-2)+q=8-q\). This explains why §6 does not by itself exclude Gate 17 one degree farther. No construction here shows that the square-root scale of the global order argument is optimal.
6. **Weights.** On the directed \(g\)-cycle take weights \(1,2,\ldots,2,4\) in order. The unique row minimizing successor weight has mass 4, whereas \(\lceil(4g+9)/(2g+1)\rceil\le3\). The weighted inequality itself holds, since that row scores \(4+q\le2g+1\). Only the sufficient row condition fails.

## 11. Closure scorecard and replay

| Question | Conclusion | Scope left open by this chapter |
|---|---|---|
| Literal order past the fourth degree | \(q\ge256,\ 9\Delta(\Delta-2)\le q\), including \(\Delta=4,5,6\) | A fixed positive linear margin and the full doubled order window |
| Global packing | Unit records to \(2q-1\), envelope size to \(2q-20\), disjointness to \(3q/2\) from 256 | The last part of the disjointness range |
| All cutoffs | \(6d\le5q\), balls to \(q\) from 42, order to \(q+3\) from 60 | Optimal cutoffs |
| Counting boundary and Gate 17 | Full rigidity at \(q+2\) from 60, unconditional one-arc exclusion at \(q+3\) from 256 | Rigidity at \(q+3\) and the next Gate degree |
| Multi-rank and weights | Intrinsic trap-free balls through \(q^2/200\) from 480, integer mass and second-moment bound | Unrestricted real weighted CH |
| Strong internal arcs | Exact \(r(r+3)/2\) excess for every \(r\ge0\) | No gap in the extremal value |

The certificate uses only integers and rational arithmetic. Run from the project root with

~~~bash
OMP_NUM_THREADS=1 /usr/bin/time -v /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg112_crossing_dq4_global_envelope_packing_and_2q_window_strike24_allq/verify_astra_datg112.py
~~~

The finite bridge checks the entire indicated degree and last-layer ranges, certifying affine slabs by endpoints or refining them to single integers. The infinite windows use forward differences, with the extra \(q\) deducted in the wide range. The arc, charge, parity and seed tests audit the scalar identities and inequalities. The explicit graph tests construct adjacency sets and traverse positive layers, including collision paths, both rank examples, the tight hosts and each envelope variant. These are finite controls on the general construction proofs. The verifier is an arithmetic replay of the paper argument, not a formal verification of the graph-theoretic implications.

The specified timed run finished with exit status 0, no warnings, wall time 3.17 seconds and peak RSS 17,416 KiB. No Python cache was created. It checked 137,569 bridge calls (including the backwards tests), 119,414 direct slabs, 17,738 direct singletons, 79,183 step-back intervals and 56 infinite-window margin polynomials, followed by the separate tie, multi-rank, packing and graph suites.
