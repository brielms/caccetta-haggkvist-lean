# Short returns in orbit games and equitable partitions

**Pure DATG · Pillar 84 · Integer cutoffs \(q\ge2\)**

## Abstract

Weighted Caccetta–Häggkvist holds at every integer cutoff for actions of **prime order on at most four orbits**. The three-orbit proof completes the small cutoffs of P79. The four-orbit proof combines interval rigidity with finite integer dual certificates. In arbitrary dimension the complete heavy graph has an exact residue threshold. A single directed heavy cycle also admits a dimension-dependent cutoff and an exact equality theorem.

For three orbits of a **finite Abelian group**, the entire mutual-heavy or nonpositive-pair regime passes at every cutoff. A critical sum with a pause forces cyclic quotient layers, and eliminating the center at the last layer leaves a genuine two-orbit game. At cutoff three we prove passage with **arbitrary** masks. For \(q\ge6\) we also prove it for a directed heavy triangle without heavy reverses. The mixed-sign problem at higher cutoffs is only partially settled.

For general equitable partitions we derive a joint projection using both margins and a tensor inequality for several unknown arcs. Each admits an exact positive equality test. Two families with two or three stable colors distinguish successive bounds even on strong prime graphs with symmetric quotients.

| Scope | Conclusion | Location |
|---|---|---|
| Prime order, at most four orbits | All \(q\), including fixed points | Theorems 2.1 and 3.5 |
| Prime order, complete heavy graph, \(k\ge4\) | Exact feasibility and equality | Theorem 3.2 |
| Prime order, single heavy \(k\)-cycle, \(k\ge4\) | Passage for \(q\ge k\lceil\sqrt{k}\rceil\) | Theorem 3.6 |
| Prime order, unrestricted number of orbits | Triangle-free bidirected case and equivalence with general weighted CH for unrestricted support | §3.11 |
| Abelian, three orbits | All \(q\) under the pair sign condition, all masks at \(q=2,3\) | §§4.1–4.9 |
| Abelian, heavy triangle | Capped game for \(q\ge6\), further tests with a reverse | §5 |
| Equitable cells with no symmetry required | Two certificates, sharp boundaries and strict separations | §§6–7 |
| Proof by finite calculation | Enumeration rules, scope and reproduction | §§3 and 8 |

## 1. The game and the additive inputs

We use [Pillar 71](../astra_datg71_two_cell_bipartite_and_low_color_quotient_ch_allq/report.md) (P71) and [Pillar 79](../astra_datg79_nonbipartite_twocolor_mixed_walks_and_three_orbit_ch_allq/report.md) (P79) as prior theorems. We distinguish a sufficient test on a quotient, an obstruction to realizing a quotient, and passage of every realization in a class.

A nonempty finite simple digraph with tail-row adjacency \(A\) is in \(\mathrm{QFree}(q)\) when it has no positive closed walk through length \(q\). For a real matrix \(W\) let \(v(W)=\max_{z\in\Delta}\min_i(Wz)_i\), with \(\Delta\) the probability simplex. Passage means \(v_q=v(I+qA)\le1\), tightness means equality. Uniform column play then gives \(1+q\delta^+\le |V|\). For \(q=2\) orientation gives \(w^\top(I+2A)w\le1\) for every law.

A module is a set of vertices having identical incidences, in both directions, to each vertex outside the set. A prime graph has no proper module of size at least two. Stable colors are obtained from one class by repeatedly refining each class by the lists of in- and out-neighbor counts in all current classes. Nonnormality means \(AA^\top\ne A^\top A\).

In a two-sided equitable partition with cell sizes \(m_i\), each block has constant row sum \(B_{ij}\) and constant column sum \(m_i B_{ij}/m_j\). By P71 §1,
\[
 Q_{ij}=([i=j]+qB_{ij})/m_j,\qquad H=Q-J,\qquad D_i=-H_{ii},
 \qquad v_q-1=v(H).                                             \tag{1.1}
\]
Here \(J\) is all ones. A nonzero \(p\ge0\) with \(p^\top H\le0\) certifies passage, a nonzero \(z\ge0\) with \(Hz>0\) certifies failure, and exactly one alternative holds by finite minimax. Upper games are entrywise upper bounds for \(H\). Off-diagonal positive entries give the heavy digraph. A passing terminal heavy component supplies a dual by extension by zero. In particular, after all smaller principal games pass, failure requires strong heavy support. For a mutual heavy pair with excesses \(a,b\), nonnegative deficits \(d,e\), passage is equivalent to \(ab\le de\), by comparing the two strict inequalities. We freely scale the entire signed game by the same positive number.

For an automorphism group of order \(n\), choose orbit origins \(o_i\), stabilizers \(L_i\) of sizes \(\ell_i\) and masks \(S_{ij}=\{g:o_i\to go_j\}\). Write \(A_i=S_{ii}\). P79 (2.1) gives
\[
 nH_{ij}=q|S_{ij}|+[i=j]\ell_i-n,\qquad \delta_i=nD_i .
 \tag{1.2}
\]
In additive notation the sum along each positive closed color word of length at most \(q\) misses zero. Stabilizer pauses are free. We use the following results with their original hypotheses.

* P71 Theorem 4.1 gives passage of all games on at most two orbits. For mutual heavy pairs in an Abelian action, P79 (4.2) bounds **each** excess by **each** endpoint deficit.
* At a root let \(T_j\) be the union of the products of all positive closed color words of length at most \(j\). By P79 Theorem 2.1, \(\sum b_j|T_j|+(q-\sum jb_j)|A_i|\le n-\ell_i\) for nonnegative integer multiplicities of total cost at most \(q\). We also use the unique-representation growth inequality P79 (2.2) and the aperiodic sum bound P79 (4.1), i.e. Kneser's theorem in the quotient by the full period.
* P79 Theorem 4.4 closes three cyclic orbits when a center of two mutual heavy pairs has internal mask \([1,\lfloor n/q\rfloor]\) in some cyclic coordinate and \(n\ge q\). P79 Theorem 4.5 closes all prime-order three-orbit actions for \(q\ge6\). No new proof of either is needed.

For clarity, in additive notation P79 (2.2) gives \(|X+Y|\ge |X|+|Y|-|L|\) if \(X,Y\) contain a subgroup \(L\) and \(X\cap(-Y)=L\). For nonempty \(X_1,\ldots,X_b\) let \(K=\{g:g+\sum X_i=\sum X_i\}\) be the full period. P79 (4.1) gives \(|\sum X_i|\ge\sum|X_i+K|-(b-1)|K|\). The image of the sum in the quotient by \(K\) has trivial period, also called aperiodicity. A sum containing a full \(K\)-fiber fills the fiber of the resulting residue. Two partial fibers also suffice when their sizes add to more than \(|K|\), by intersecting one with a reflected translate of the other.

For \(q\ge5\) we use the small-defect lemma of P79 §4.2. In an Abelian group of order \(qb+c\), \(1\le c\le(q-1)/2\), a mask of size \(b\) with no positive return through \(q\) has the following description. At each tight layer there is a cyclic quotient of order \(qu+1\), \(u>0\), with full fibers over \([1,u]\) and no other occupied nonzero fibers. Continue inside the kernel. The bottom is either the empty mask on \(c\) points or the full preimage of \([1,u]\) in a cyclic quotient of order \(qu+c_0\), with kernel order \(z\) and \(zc_0=c\).

We use P79 (2.4) in the following form. For a nonempty periodic subset of \(T_j\), of size \(bs\) with period order \(s\), \(N=n/s\), and \(j<q\), the gain \(|T_j|-j|A_i|\) is at least \(s(b-j\lfloor(N-1-b)/(q-j)\rfloor)\). In the increment version P79 (2.5), if \(P\subseteq T_j\), \(P\subseteq J_0\), \(F_i=L_i\cup A_i\) and \((F_i+J_0)\cap L_i=\varnothing\), this gain is at least \(|P|-j(|F_i+J_0|-|J_0|)\). These imported bounds and the prior passage theorems above will be used without re-proving them.

### 1.1. Prime order

For prime order \(p=qm+t\), \(0\le t<q\), any orbit has size one or \(p\). A singleton cannot lie on a directed color cycle of length at most \(q\), since nonempty blocks permit following that cycle back to the singleton. Thus in strong heavy support on \(k\le q\) colors, \(k\ge2\), all orbits are regular. Put
\[
 l_i=m-|A_i|,\quad d_i=\delta_i=t-1+ql_i,\quad x=q-t,
 \quad e_{ij}=|S_{ij}|-m-1\quad(i\to j\text{ heavy}).            \tag{1.3}
\]
Here \(l_i\ge0\) by single-orbit passage. Heavy entries of \(pH\) are \(x+qe_{ij}\), all other off-diagonal entries are at most \(-t\). For a simple heavy cycle \(C\) of length \(g\le q\) put \(b_C=1+\sum_{ij\in C} e_{ij}\). The sumset along it has size at least \(gm+b_C\) by P79 (4.1), since the only proper-sum period in prime order is trivial. At every common root of a list of such cycles, with repetitions,
\[
 \sum_C b_C\le t-1+(q-\textstyle\sum_C |C|)l_i
       \qquad (\textstyle\sum_C |C|\le q).                     \tag{1.4}
\]
This is exactly P79 Theorem 2.1 with the indicated lower bounds. One may replace a charge by \(|T_g|-gm\) there.

**Lemma 1.1 (Vosper in the form used here).** If \(|X|,|Y|\ge2\) in the prime group and \(|X+Y|=|X|+|Y|-1\le p-2\), the two sets are arithmetic progressions with a common difference.

**Proof.** For fixed \(Y\) choose a smallest \(K\) of size \(k\ge2\) with the same equality and at least two points exterior, and put \(s=|Y|\). The negative exterior \(Z=-(G\setminus(K+Y))\) has \(Z+Y\) disjoint from \(-K\). The prime sum bound forces equality for \(Z\) too, so \(p\ge 2k+s-1\). Two distinct translates of \(K\) intersect in at most one point. Indeed, if the intersection has size \(j\ge2\), its expansion by \(Y\) has size at least \(j+s-1\), leaving the expanded union of size at most \(2k+s-1-j\le p-2\). Applying the lower bound to the union forces equality for the intersection, contradicting minimality. Distinct shifts give distinct translates by primality. Counting the union over \(Y\) by the first two inclusion-exclusion terms gives
\[
 k+s-1\ge sk-\binom{s}{2},\qquad k\le 1+s/2 .                    \tag{1.5}
\]
When \(s>2\), induction on the fixed summand's size, applied with \(K\) fixed, shows \(Y\) is a progression. When \(s=2\) it already is. In its step coordinate, adding \(Y\) to \(X\) consists of \(s-1\) unit expansions, each gaining at least one point before fullness. Equality forces just one gain on the first expansion, hence a single run of \(X\). \(\square\)

For background on the general critical-pair theorem see [Lev](https://arxiv.org/abs/math/0508179) and [Boothby, DeVos and Montejano](https://arxiv.org/abs/1301.0095). The arguments below specify the inverse conclusions actually needed.

## 2. All prime-order actions on three orbits

**Theorem 2.1.** Every \(\mathrm{QFree}(q)\) digraph with at most three orbits under a group of prime order passes, for every \(q\ge2\). Internal and cross masks are arbitrary.

**Proof.** By §1 only \(3\le q\le5\) with strong heavy support on three regular orbits requires work. Every heavy arc lies on a mutual pair or a directed triangle. For an unordered pair let \(W_{ij}=(pH_{ij}+pH_{ji})_+\). We frequently use
\[
             2d_i\ge\sum_{j\ne i} W_{ij}                         \tag{2.1}
\]
at all vertices, sufficient by \(2z_i z_j\le z_i^2+z_j^2\) and pairing with a strict witness. A lone mutual pair at a vertex satisfies this by §1. Without a heavy triangle strong support must consist of two mutual pairs.

**A common dense case.** Suppose \((q,t)=(3,2)\) or \((5,3)\), all six entries heavy with every \(e=0\), and \(l_i=0\) somewhere. At this center a spoke sum \(P\) has size at least \(2m+1\). For \(q=3\), \(P+F\) misses zero with \(F=\{0\}\cup A_i\), so \(|P|=2m+1\) and \(P+F\) is the full complement of zero. For \(q=5\), (1.4) at costs two and three gives \(|T_2|=2m+1, |T_3|=3m+1\), and \(P+F\subseteq T_3\) has size exactly \(3m+1\). If \(m>0\), the two summands of \(P\) have size \(m+1\) and \(|P|\le p-2\). Lemma 1.1 makes \(P\) an interval. Since \(|P+F|=|P|+|F|-1<p\), successive unit expansions make \(F\) an interval as well. Zero must be an endpoint by exclusion of opposite steps. P79 Theorem 4.4 applies. If \(m=0\) the spoke and triangle products at this root are the same singleton for their respective lengths (for \(q=3\) the only possible nonzero label is 1). Since \(F=\{0\}\), these two singletons coincide. Adding the two triangle labels and cancelling the two spoke sums forces zero on the remaining pair, as in P79 (4.54).

### 2.1. Cutoff three

A heavy triangle requires \(t=2\) and zero extras on all its edges by (1.4). Without a mutual pair the row sums are negative. If exactly one pair is mutual, order the triangle \(1\to2\to3\to1\) with the mutual edge between 1 and 3. Adding row 1 to \(d_1\) times row 3 gives a dual. The three entries are zero, at most \(1-2d_1\), and at most zero by pair passage. With two mutual pairs, write the center first and let \(2\to3\) be heavy. Adding row 1 to \(d_1\) times row 3 again works, since \(1\to2\) and \(3\to1\) are both triangle edges. With all six heavy use the dense case, or (2.1) if all \(l_i\ge1\).

In the absence of a heavy triangle let \(E\) be the sum of the two extras on a spoke. At both ends (1.4) gives \(l_i\ge E+2-t\). At \(t=0\) the prime is 3 and \(m=1\), impossible. Otherwise put \(d_*(E)=3E+5-2t\). This lower bound on either deficit satisfies
\[
  2(x+3E/2)^2\le d_*(E)^2
   \quad(t=1,\ E\ge0\text{ or }t=2,\ E\ge1).                  \tag{2.2}
\]
Indeed at \(t=1\) the difference is \(1+6E+9E^2/2\), and at \(t=2\) it is \(9E^2/2-1\). The two positive entries have product at most \((x+3E/2)^2\). Thus their product divided by the leaf deficit costs at most half the center deficit. For \(t=2,E=0\) the cost is at most one, also sufficient if the center deficit is at least four. The sum of the two costs must strictly exceed the center deficit in a failure, by dropping the nonpositive leaf interaction and substituting the leaf inequalities. In the remaining case the center deficit and all spokes are one. Adding the center and one leaf row certifies passage since the leaf interaction is at most \(-2\).

### 2.2. Cutoff four

For \(p=2\) there are no mutual pairs by (1.4), and the heavy triangle has independent cells with no other arcs. Apply P71 Theorem 2.2. Otherwise \(t=1,3\). At \(t=1\) no mutual pair is possible. The heavy triangle has total extras \(E\le l_i-1\) at each root, so each forward entry is at most \(4l_i-1\le d_i\). At \(t=3\) every mutual pair has zero extras, costing two in (2.1). Each singly heavy edge lies on a triangle of total extras at most \(1+l_i\) at either endpoint. Its pair costs \((4e-2)_+\). Two such edges at a vertex share the same triangle, so together cost at most \(4(1+l_i)-2\). One such edge and one mutual pair cost at most \(4+4l_i\), and two mutual pairs cost four. All bounds are at most \(2d_i\).

### 2.3. Cutoff five

For a mutual pair of total extras \(E\) one has \(l_i\ge 3+2E-t\) at either end. Its total \(2x+5E\) is at most \(t-1+5\max(0,3+2E-t)\) except at \(t=3,E=0\), by substitution. With only mutual heavy edges this proves (2.1) unless the center has \(t=3,l_i=0\). Then all spokes are two, the center deficit is two and a leaf interaction at most \(-3\) makes the sum of center and leaf rows a dual.

If a heavy triangle and a mutual pair coexist, they intersect. Their combined cost five gives
\[
                   E_{\rm triangle}+E_{\rm pair}\le t-3 .       \tag{2.3}
\]
At \(t=3\) every heavy entry is two. A single direction costs zero in (2.1), so the only issue is a center of two mutual pairs with deficit two. Use the same leaf dual if a leaf direction is nonheavy and the dense case otherwise. At \(t=4\) a single direction costs at most two, while each mutual pair costs at most its endpoint deficit by the preceding calculation. This proves (2.1).

Finally suppose just a heavy triangle. Put \(L=\min_i l_i\), \(d=t-1+5L\). Its total extras satisfy \(E\le t-2+2L\). At \(t=0\), \(p=5\), \(L=1\), \(E=0\). The triangle sum has size at least four. Any nonempty reverse mask gives a pair sum of size at least two. Their sum would be full, impossible at cost five. The graph therefore has three independent cyclic layers and passes by P71 Theorem 2.2.

At \(t\ge1\) write \(a,b,c\) for the forward entries. The upper game with all reverse entries \(-t\) and all diagonals \(-d\) passes if
\[
 abc\le d^3+t^3+dt(a+b+c).                                    \tag{2.4}
\]
Indeed the strict triangle test P71 (27) would require \((ac-dt)(bc-dt)>(d^2+tc)(t^2+dc)\), the reverse inequality after cancellation. When \(5L+t\ge8\), the mean of the three entries is at most \((5+2t+10L)/3\le d\), sufficient by arithmetic-geometric means. All remaining feasible rows are listed below. At fixed total extras the product is largest when extras differ by at most one, since a transfer from the larger to the smaller increases the product. For the lower bound in the last column we use \(a+b+c\ge3x\).

| \(t\) | \(L\) | maximum \(E\) | maximum product | \(d^3+t^3+3dtx\) |
|---:|---:|---:|---:|---:|
|1|1|1|144|186|
|2|0|0|27|27|
|2|1|2|192|332|
|3|0|1|28|71|
|4|0|2|36|127|

This proves (2.4) and completes the proof. \(\square\)

## 3. Four orbits and the complete heavy graph in arbitrary dimension

### 3.1. Two short sums with a common root

Continue with prime order \(p=qm+t\), using (1.3)–(1.4). Put \(c_{ij}=1+e_{ij}\) on heavy arrows, zero elsewhere, including the diagonal. Write \(P_{ij}=S_{ij}+S_{ji}\) for a mutual pair. By a *triangle sum* we mean the sum on a directed triangle. Cyclic order of the factors does not affect the set.

Here are conventions for the interval arguments. A step coordinate identifies the prime group with the residues modulo \(p\). A translation of the origins changes the masks by differences of vertex potentials, so we may independently set the starts of the intervals on the outgoing spokes of a star to zero. Proper intervals of a given step have unique starts. For a length \(2\le L\le p-2\), the interval determines its step up to sign. Indeed in a unit coordinate the loss on translating it by \(d\in[1,p-1]\) is \(\min(d,p-d,L,p-L)\) by overlap, and a second step gives loss one. Two translates of such an interval whose union gains just one point therefore have neighboring starts. We write \([a,a+m]\) for the image of this integer interval, including a singleton when \(m=0\).

The following argument will rule out several equality patterns. If at a common root a mutual pair and a triangle have sums
\[
 P=[a,a+2m],\qquad T=[b,b+3m],\qquad 2b=3a,                    \tag{3.1}
\]
then for \(X=[b-a,b-a+m]\) we have \(2X=P,\ 3X=T\). Every integer from two through \(q\) is a nonnegative combination of two and three. Thus all those multiples of \(X\) miss zero by splicing at the root, and \(X\) misses zero too by \(2X\). Single-orbit growth would imply \(1+q(m+1)\le p\), impossible.

**Lemma 3.1.** Suppose a center has mutual pairs to a set of leaves, with all spoke counts \(c=1\), and its \(T_2\) has size \(2m+1\). Suppose all the following triangle masks on edges also have \(c=1\). Either configuration below is impossible.

* Two leaves are mutual, the center's \(T_3\) has size \(3m+1\), and either \(l_{\rm center}=0\) or at least one of the leaves has \(|T_2|=2m+1\).
* Three leaves form a directed triangle, and the center and the leaves all have \(|T_3|=3m+1\).

**Proof.** All the spoke sums equal the center's \(T_2=P\) by (1.4) and the prime sum bound. For \(m>0\) they are critical sums of size \(2m+1\le p-2\), since a triangle needs \(p\ge3m+2\). Lemma 1.1 and the step observation give a common coordinate. For \(m=0\) choose any coordinate. Normalize the outward and inward spokes to \([0,m]\) and \([a,a+m]\). Every triangle at the center has sum the same set \(T\) by size, with \(T=[b,b+3m]\). Indeed adding \([a,a+2m]\) to the intervening leaf mask gains just \(2m\) before fullness, so successive unit expansions make it an interval for \(m>0\). That leaf mask must be \([b-a,b-a+m]\). In the first case, if \(l_{\rm center}=0\), then \(P+(\{0\}\cup A_{\rm center})\subseteq T\). The \(m+1\) translates of \(P\) fitting inside \(T\) have shifts exactly \([b-a,b-a+m]\), by cutting at the start of \(T\). Thus both opposite leaf masks contain zero. Otherwise the small \(T_2\) at a leaf forces the leaf pair sum to equal \(P\), giving \(2(b-a)=a\) and (3.1). In the second case the leaf triangle has the same sum \(T\) by the common-root size at any leaf. Hence \(3(b-a)=b\), contradicting (3.1). \(\square\)

### 3.2. A sharp complete-heavy theorem

**Theorem 3.2.** For prime order and \(k\ge4\), complete heavy support on \(k\) orbits is realizable in \(\mathrm{QFree}(q)\) exactly when
\[
                 t\ge q-\lfloor(q-1)/k\rfloor .                 \tag{3.2}
\]
In particular \(k\le q-1\). Every such graph passes. All orbits are regular and every cross mask has size \(m+1\). Tightness is equivalent to
\[
          kt=(k-1)q+1,\qquad |A_i|=m\quad\text{for all }i.       \tag{3.3}
\]
In this case both optimal cell laws are uniquely uniform.

**Proof.** No orbit is a singleton by the pairs, and \(q=2\) excludes mutual heaviness. For even \(q\), a pair charge at least two is impossible by repetition. For odd \(q\), an extra on an arrow also raises the charge of a triangle through that arrow to at least two. A triangle and \((q-3)/2\) pairs then charge at least \(q-1\), impossible. Hence all counts are as stated.

We detail a fact about a root 0 where every triangle through it has the same sum of size \(3m+1\). At \(m>0\) each partial pair on one of these triangles has size \(2m+1\le p-2\) by the prime sum bound on the partial and final sum. Lemma 1.1 puts all three masks in a common step by applying it to all partial pairs. These steps agree up to sign between triangles sharing an arrow. The bipartite graph joining the outgoing spokes \(0j\) to the incoming spokes \(h0\) for \(j\ne h\) is connected since there are at least three leaves. Thus all masks have one step. At \(m=0\) choose any step. Normalization now gives starts
\[
        0j:0,\qquad j0:a_j,\qquad jh:b-a_h\quad (j,h\ne0,\ j\ne h),       \tag{3.4}
\]
where \(b\) starts the common triangle sum. At \(q=3\) we must have \(t=2\), and *every* triangle fills the complement of zero, so \(b=1\). For any three distinct leaves the sum on their triangle forces \(a_j+a_h+a_l=2\) modulo \(p\). Each pair through 0 avoids zero, so \(1\le a_j\le p-2m-1=m+1\). The sum lies between 3 and \(p+1\), impossible.

Suppose \(q\ge4\). If some \(T_2\) has at least \(2m+2\) points, exact filling forces \(q\) odd, \(t=q-1\) and \(|T_3|=3m+1\) there, by taking \((q-3)/2\) two-step factors and one three-step factor. For \(k<q\) this already gives (3.2). For \(k\ge q\ge5\), use (3.4) at this root. Call a vertex large when its \(T_2\) has at least \(2m+2\) points. At a large leaf \(j\) its triangles all have the same sum as those through 0 by intersection, so
\[
               a_j+a_h+a_l=2b\quad(h,l\ne j\text{ distinct leaves}).       \tag{3.5}
\]
If no leaf is large, all pair sums coincide, since the sums at any two leaves agree on their common pair. This contradicts (3.1) using opposite triangles at 0, whose starts obey \(2b=3a\) by (3.4) with all \(a_j=a\) and leaf pair start \(a\). If \(j\) is large, (3.5) gives a common \(a_h=c\) for all other leaves by comparing triples, since at least three other leaves exist. If \(a_j\ne c\), every other leaf \(h\) is large, since its pair with a further such leaf has start \(2b-2c=a_j\), whereas its pair with 0 starts at \(c\). Applying the same argument at \(h\) forces \(a_j=c\) after all. Now (3.5) contradicts (3.1).

We may therefore assume all pair sums coincide with a common \(P\) of size \(2m+1\). As in Lemma 3.1 all masks have a common step. Put the outward starts at zero, the inward starts at \(a\), and the leaf starts at \(u_{jh}\), so \(u_{jh}+u_{hj}=a\). Every triangle has a reverse. Their starts sum to \(3a\), so are distinct by (3.1).

If any \(T_3\) has size at least \(3m+3\), repeat three-step factors with one two-step filler for \(q\equiv2\pmod3\), no filler for \(q\equiv0\pmod3\). The charge is at least \(q-1\), impossible. For \(q\equiv1\pmod3\), use this vertex as 0 and take \((q-4)/3\) such factors with a four-step factor. Thus \(|T_4|\le4m+2\). It contains \(2P\). Every four-cycle through 0 and its reverse have starts of sum \(4a\). Unless both start at \(2a\), they and \(2P\) give three distinct shifts of \([0,4m]\), since \(p\ge3\) by the pair charges. Their union would have size at least \(4m+3\) by the prime sum bound and properness. Consequently \(u_{jh}+u_{hl}=a\) for all distinct leaves \(j,h,l\). Comparing with the pair condition gives \(u_{jh}=u_{lh}\). Each column is constant off the diagonal, and the pair condition with three leaves makes these constants identical. This gives equal opposite triangle starts, a contradiction.

Hence at 0 the triangle starts take exactly two neighboring values by the interval observation. For \(m=0\) choose the difference of these two labels as step. Write the two leaf starts as \(u,u+1\), so \(a=2u+1\). Direct each leaf pair in the direction with start \(u+1\). A directed triangle would start at \(3u+3\), while at one of its leaves the triangles passing through 0 already start at \(3u+1,3u+2\). This contradicts the size of \(T_3\) as before. Thus the tournament is transitive, since a failure of transitivity is a triangle.

For each \(2\le g\le\min(k,q)\), order \(g-1\) leaves between the departure from and return to 0. The number of increasing consecutive steps can be any integer from 0 through \(g-2\), by taking an increasing initial run of the largest elements and appending the remaining elements in decreasing order. Thus the starts cover \(g-1\) consecutive labels. Properness yields \(|T_g|\ge gm+g-1\). For \(q\le k\) use \(g=q\) to obtain a contradiction. Otherwise express \(q\) as a sum of \(\lceil q/k\rceil\) integers in \([2,k]\), possible since \(2\lceil q/k\rceil\le q\) for \(q>k\ge4\). Charging them gives \(t\ge1+q-\lceil q/k\rceil\), which is (3.2).

The uniform row law now certifies passage since \(t-1\ge(k-1)(q-t)\). Any weak column witness must have full support, since every proper principal game has strict negative column sums. Thus all full column sums must vanish, exactly (3.3). There the signed matrix is proportional to \(J-kI\), proving uniqueness.

For attainment use \(k\) regular copies, internal steps \([1,m]\), cross masks \([0,m]\) to higher colors and \([1,m+1]\) to lower colors. A positive closed color word of length \(s\le q\) has strictly positive sum and at most \(s-\lceil s/k\rceil\) descents, by partitioning its cyclic list into decreasing runs of at most \(k\) vertices. Its sum is at most \(sm+s-\lceil s/k\rceil<p\). This proves sufficiency, also when \(m=0\). \(\square\)

### 3.3. The primitive four-color case and its finite certificate

**Theorem 3.3.** For a prime-order action with four orbits, suppose the heavy graph is strong and the greatest common divisor of its directed cycle lengths is one. The graph passes for every \(q\ge2\).

**Proof, setup.** Orientation settles \(q=2\). The hypothesis on four vertices requires a triangle and at least one pair or four-cycle. For \(q\ge4\) all orbits are regular. Write \(G\) for the heavy arrows and \(\mathcal C\) for the simple directed cycles in them. At each present length \(g\) put \(L_g=\max_{|C|=g} b_C\). Maximizing cycles of different lengths have a common root, since a triangle and pair intersect and a four-cycle covers everything. Consequently
\[
 K_s(L)=\max_{\sum g n_g=s}\sum n_g L_g,\qquad K_q(L)\le t-1.      \tag{3.6}
\]
The coefficients are nonnegative integers. An impossible fill has value \(-\infty\). For a cycle of length \(g\), let \(q=rg+h\), \(0\le h<g\). At every vertex on it we also have
\[
                   h l_i\ge r b_C+1-t .                       \tag{3.7}
\]
These facts use (1.4). For lower bounds \(a_i\le l_i\) use the signed upper matrix with the counts \(c\) from §3.1,
\[
              M(q,t,c,a)=q c-tJ+I-q\operatorname{diag}(a).     \tag{3.8}
\]
Arbitrarily large extra counts will need only a finite check. The following part is computer-assisted. The function **check3** in the [verifier](verify_astra_datg84.py) carries out the integer arithmetic. Here are the complete enumeration rules.

1. On vertices \(0,1,2,3\) list all subsets of the twelve ordered distinct pairs. Use increasing binary mask order with bit 0 for the lexicographically first pair. Keep the least representative under simultaneous permutations. Require positive in- and outdegrees, each arrow on a simple cycle, and the stated length condition. These tests imply strength, since the triangle uses three vertices and the last lies on a cycle meeting it. They leave 74 types. The two without a pair have respective cycle length lists \((3,4)\) and \((3,3,4)\).
2. For a bound \(R\) enumerate integers \(1\le c_e\le R\) on the heavy arrows, zero elsewhere. Apply the indicated cycle inequalities. Equivalently assign in lexicographic order, leave unassigned entries at one, and abandon a branch as soon as it violates an upper bound. Evaluate (3.6) by \(K_0=0\) and \(K_s=\max_{g\le s}(K_{s-g}+L_g)\), never extending an impossible fill.
3. For a list of columns \(v\), seek a nonzero \(w\ge0\) with \(w^\top v\le0\) throughout. First try the fifteen nonzero binary vectors. Failing this, adjoin the four coordinate vectors as potential boundaries. For each triple of boundaries form the four signed minors of their three-by-four matrix, deleting one column with alternating signs. Test the two signs of this vector against the original conditions. This is exhaustive. A nonempty feasible section \(\sum w_i=1\) has a vertex, and the active homogeneous equations there have rank three. Otherwise there is a feasible segment through the vertex. The signed minors span their null line. Every certificate is checked by the scalar products themselves.

### 3.4. Twelve families of cutoffs

Take \(s=6,\ldots,17\). For each type set \(u=s\), except when the type has no pair and \(s\in\{6,8,9\}\), in which case set \(u=s+12\). Treat
\[
               q=u+12j,\qquad j\ge0,\qquad
               A=\max_g 12 L_g/g.                              \tag{3.9}
\]
Every present length occurs in some exact fill of \(u\). The recurrence verifies this by putting weight \(u\) on that length and one on all others and requiring \(K_u\ge u\). Appending copies of the maximizing cycle gives \(K_q\ge K_u+jA\). Necessarily \(K_u\le u-2\). Otherwise either \(A\ge12\), contradicting \(K_q\le q-2\), or every \(L_g<g\), giving \(K_u\le3u/4<u-1\). Thus every count is at most \(u-2\), since it is bounded by the charge of any cycle containing it.

Use rule 2 with \(R=u-2\), retaining \(K_u\le u-2\), and rule 3 on all eight columns of
\[
                  M(u,1+K_u,c,0),\qquad 12c-AJ .               \tag{3.10}
\]
A common dual works for the sum of the first matrix and \(j\) copies of the second. This dominates \(pH\) by (3.6). The exact counts include the delayed initial indices specified above.

| \(s\) | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Retained |550|1363|600|1138|906|1186|526|1497|668|1012|869|1189|
| No common dual |8|8|8|8|8|8|8|8|8|8|8|8|

All eight exceptions at each index have every heavy \(c_e=1\). Each contains a complete mutual triple or a center with three mutual leaves forming a directed triangle. Every vertex lies on a triangle. These assertions are checked on the retained exceptions. We finish them here for every \(q\ge4\).

Complete support is settled by Theorem 3.2. Otherwise choose a missing arrow \(i\to j\). If \(3t\ge2q+1\), uniform dual mass on the three colors other than \(j\) works. Each of their columns receives at most \(2q+1\) in the sum of their three rows of \(qc+I\), and column \(j\) receives at most \(2q\). Suppose then \(3t<2q+1\). At any vertex in a mutual pair, \(|T_2|=2m+1\) by repetition, adding one triangle for odd \(q\). Indeed a gain of two would force \(t\ge q+1\) for even \(q\) or \(t\ge q-1\) for odd \(q\), both impossible. At each such vertex also \(|T_3|=3m+1\). A gain of two, using two-step factors of gain one to fill, gives \(t\ge1+\lfloor2q/3\rfloor\), by taking the maximum number of threes leaving an even remainder. This contradicts \(3t<2q+1\). Lemma 3.1 now applies to the indicated triple or star.

### 3.5. Exceptional cutoffs and unbounded counts

This leaves \(q=4,5\), and the two types without pairs at \(q=6,8,9\), before treating cutoff three. Take \(1\le t<q\). The omitted residue zero is excluded by (3.6) when an exact fill exists. At cutoff five without pairs it would require \(p=5,m=1\), but the four-cycle sum needs at least five elements and misses zero.

First take \(q=5\) without pairs when \(L_4\ge t+3\). By (3.7) all \(l_i\ge4\). Write \(D'_i=l_i+(t-1)/5\), \(x_e=c_e-t/5\), and let \(d\) be the minimum of \(D'_i\) on a given cycle. By (3.7) the sum of the \(x_e\) on a triangle is at most \(2d+7/5\), and on a four-cycle at most \(d+11/5\). For a strict witness \(z\) we could assume positivity by perturbation. At each vertex independently choose one heavy exit with probabilities proportional to \(x_{ij} z_j\). The normalizer exceeds \(D'_i z_i\) by the strict inequalities after discarding nonpositive entries. A particular cycle is chosen with probability less than \(\prod_{ij\in C}(x_{ij}/D'_i)\) by cancellation. The choices must contain a cycle. But by arithmetic-geometric means and \(d\ge4\), the sum of all cycle probability bounds is at most
\[
                    2(47/60)^3+(31/80)^4<1.                    \tag{3.11}
\]
This contradiction permits the additional bound \(L_4\le t+2\) at cutoff five without pairs.

For the remaining computation truncate each positive count to \(R=4\), or to \(R=7\) at cutoff five without pairs. Denote the truncated array by \(c\) and its omitted nonnegative increments by \(f_e\). Form all charges on \(c\). Retain (3.6) and the additional bound above when applicable. Start \(a_i\) at the maximum of zero and all the ceilings of \((r b_C+1-t)/h\) from (3.7) with \(h>0\) and \(i\in C\).

An arrow can have \(f_e>0\) only when its count is \(R\) and increasing it alone by one would still pass the retained bounds. Mark precisely these candidate arrows. For each marked \(e=i\to j\), take the lexicographically least pair \((h_e,r_e)=(q\bmod g,\lfloor q/g\rfloor)\) among cycles containing it. Here \(h_e>0\), as verified in the enumeration. Put
\[
 B_e=\max_C\left\lfloor\frac{r_e b_C+1-t}{h_e}\right\rfloor,
 \qquad
 a_j\leftarrow\min(a_j,B_e),                                  \tag{3.12}
\]
using precisely the cycles through the arrow with this pair of parameters. By (3.7) applied to the true counts,
\(l_j-a_j\ge r_e f_e/h_e\) simultaneously for all marked incoming arrows. Augment the columns of (3.8) by the inequalities
\[
                 \sum_{e=i\to j\ {\rm marked}} (h_e/r_e) w_i
                       \le w_j .                              \tag{3.13}
\]
Indeed, multiplying by \(l_j-a_j\) pays \(\sum_i w_i f_{ij}\), so the dual carries over to the true columns. The script doubles (3.13) to use integers in these cases.

| Cutoff | Has pair | \(R\) | Retained over residues | No dual |
|---:|:---:|---:|---:|---:|
|4|yes|4|1980|1|
|4|no|4|120|0|
|5|yes|4|1328|8|
|5|no|7|13776|0|
|6|no|4|144|0|
|8|no|4|540|0|
|9|no|4|268|0|

The exceptions have \(t=3\), all positive counts one, and the configurations treated at the end of §3.4. Since one is below the cap these counts are exact.

### 3.6. Cutoff three for primitive heavy support

The triangle forces \(t=2\), with every triangle arrow having \(c_e=1\). A vertex outside all triangles and mutual pairs may be a singleton. Every outgoing heavy arrow there lies solely on four-cycles. Require zero dual weight on the tail of every arrow lying solely on four-cycles. Such arrows can then be assigned count one regardless of their true size, and the diagonal at any singleton can be replaced arbitrarily.

For a mutual pair use \(l_i,l_j\ge c_{ij}+c_{ji}-2\) from (3.7). We also have \(l_i\ge1\) at any vertex of a complete mutual triple and at the center of any three mutual leaves with a directed leaf triangle. In fact, if \(l_i=0\), the pair bound gives all incident mutual counts one, and (1.4) gives \(|T_2|=2m+1\). All relevant triangle sums fill the complement of zero. Lemma 3.1 contradicts this.

There is one direct dual useful for truncation. In the representative with mutual pairs \(01,02,03\) and sole further arrow \(12\), if \(c_{03}\ge2\), use \(w=(1,0,1,1)\). The triangle fixes \(c_{01}=c_{12}=c_{20}=1\). The first column has load at most \(1+3(c_{30}-1-l_0)\le-2\), the second at most \(-3\), the third at most \(-2+3(c_{02}-1-l_2)\le-2\), and the fourth at most \(-2+3(c_{03}-1-l_3)\le-2\).

For clarity the entire remaining enumeration is as follows. Vary only mutual arrows on no triangle, truncating independently to one or two. Take \(a_j\) to be the maximum of zero, the incident pair lower bounds above and the extra lower bound one where applicable. On columns with incoming truncated twos replace it by the minimum of \(c_{ij}+c_{ji}-2\) over those incoming arrows. Each such two has \(l_j-a_j\ge f_{ij}\) as before. Use rule 3 with the columns of (3.8), the stipulated zero coordinates and (3.13) with coefficient one for each incoming two. Of 347 assignments, eight use the direct dual and all 339 others admit the required weights. This proves Theorem 3.3. \(\square\)

### 3.7. Periodic heavy support without mutual pairs

**Theorem 3.4.** For prime order on four orbits, every strong heavy graph whose cycle lengths have gcd greater than one passes for \(q\ge4\).

We prove the theorem here and in §3.8. If only triangles occur, a fourth vertex must be reached from and return to a given triangle. These two arcs and the path on the triangle completing them must give length three. Thus their endpoints on the triangle are consecutive in the prescribed order, uniquely determining one another. The graph consists of the cycles \(012,013\) up to relabeling. If only length four occurs, a chord would give a shorter cycle, so this is just \(0123\). These are exactly the cases without mutual pairs.

Write \(g=3,4\) respectively, \(q=gr+h'\), \(0\le h'<g\). At \(t=0\) we have \(p=q,m=1,l_i=1\), so \(r b_C\le h'-1\). This leaves only \((q,g)=(5,3),(7,4),(11,4)\). Indeed \(r\le g-2\) suffices to make this a finite list. At five all triangle arrows have size two. No reverse can be present since a pair sum of size at least two and a triangle sum of size at least four would fill the group. A dual gives equal masses to one heavy triangle. On its own columns the signed sums over those rows are at most \(-4+5-5\), on the fourth at most \(-5+5+0\). At seven the four-cycle has charge at most two, so its sum has size at least five. No diagonal chord can be present since it gives a triangle sum of size at least three. At charge two no reverse is present either since the four-cycle sum has size at least six. Thus uniform play works, with column sums at most \(-6+7-7\) at charge one and \(-6+14-14\) at charge two. At eleven the charge is one. If \(W\) is the four-cycle sum, \(|W|\ge5\) and \(W+(\{0\}\cup W)\) has size at least ten by the prime sum bound. A reverse would give a pair sum of size at least two, a chord a triangle sum of size at least three. Either fills the group on addition, impossible at cost at most eleven. The first four-cycle is compulsory, so all selected words can be spliced. Thus the graph has only cyclic joins and passes by P71 Theorem 2.2.

Assume \(t\ge1\). For a charge \(u\) put
\[
 L(u)=\max(0,\lceil(ru+1-t)/h'\rceil),\quad d(u)=t-1+qL(u),
 \qquad M(u)=q(u+g-1)/g-t .                                    \tag{3.14}
\]
When \(h'=0\) require \(ru<t\) and put \(L=0\). By (1.4), \(l_i\ge L(u)\) on that cycle, so \(d_i\ge d(u)>0\). The mean heavy excess on it is \(M(u)\). Write \(b\) for the largest charge, \(c\le b\) for the other at \(g=3\). Passage follows from
\[
 \left(\frac{M(b)}{d(b)}\right)^g
 +[g=3]\frac{M(c)^3}{d(b)^2d(c)}\le1 .                         \tag{3.15}
\]
Indeed drop the nonpositive interactions in strict inequalities. On a cycle multiplying forces the normalized product above one. For the two triangles substitute the inequalities at 2 and 3 into that at 1, then into that at 0. The sum of their normalized products must exceed one, with shared deficits bounded below by \(d(b)\). Apply arithmetic-geometric means on each product.

For \(q\ge30\), if \(L(u)\ge1\), then
\[
 M(u)\le q(g-1)/g+q h'L(u)/(gr)
                 +(q/(gr)-1)(t-1)-1 .
\]
For \(g=4\), \(r\ge7\), this is at most \(d(u)\). For \(g=3\), \(r\ge10\), it is at most \(3d(u)/4\). If \(L(b)>0=L(c)\), then \(c\le3\), \(d(b)\ge q+cr,\ d(c)\ge cr\). For \(c=1\), \(M(c)\le2q/3\). For \(c=2,3\), \(M(c)\le2q/3+1\). Since \(r/q\ge14/45\), the second term of (3.15) is at most
\[
 \max\left\{\frac{(2/3)^3}{(1+14/45)^2(14/45)},
 \frac{(7/10)^3}{(1+28/45)^2(28/45)}\right\}<9/16 .
\]
Together with \((3/4)^3\) this suffices.

If \(L(b)=0\) in this large-cutoff argument, choose one cycle as dual support. At each of its tails let \(a_i\) be the largest outgoing heavy count \(c_{ij}\) (include both exits at 1). Each column has just one heavy predecessor in the support. For \(b=1\) uniform masses work by \(gt\ge q+1\). Otherwise choose masses proportional to \(1/a_i\). The column loads are at most
\[
       q/\sum_i(1/a_i)+1-t\le q\sum_i a_i/g^2+1-t .
\]
Here \(\sum_i a_i\le b+3\) for the cycle and \(\le 2b+1\) for the two triangles. Since \(t\ge rb+1\), \(q\ge30\), \(b\ge2\), both bounds suffice by substitution.

For \(4\le q<30\) it suffices to check \(b<50\). Indeed for a four-cycle with \(b\ge50\), \(d(b)\ge q(b-5)/3\) directly from (3.14), enough for (3.15). For triangles \(d(u)\ge q(u-3)/2\) and \(d(u)\ge qu/5\). For the latter use the former at \(u\ge5\), and at smaller charges use either \(L\ge1\) or \(t-1\ge ru\) with \(r/q\ge1/5\). For \(u\ge30\) the ratio \(M(u)/d(u)\le 2(u+2)/(3(u-3))\) has cube below \(1/2\). For \(c\le30, b\ge50\) the second term of (3.15) is at most
\(5(c+2)^3/(27c(47/2)^2)<1/2\), increasing for \(c\ge1\).

For every \(1\le t<q\) and every allowed charge tuple through 49, first try (3.15). Otherwise enumerate positive compositions of \(b+3\) on the four-cycle, or choose the shared count \(a=1,\ldots,c\) and compose \(b+2-a,c+2-a\) into two parts each. Test the columns of (3.8) with shortfalls \((L(b),L(b),L(b),L(c))\), taking \(c=b\) for the four-cycle. Use the integer dual enumeration of §3.3.

| Heavy cycles | Charge tuples including \(q,t\) | Composition tests | First-pass exceptions |
|---|---:|---:|---:|
| \(012,013\) |341927|1933|1|
| \(0123\) |14749|1458|0|

The sole exception has \(q=5,t=1,b=c=2\), shared count two and all other forward counts one. Both triangle sums have at least \(3m+2\) elements. A reverse mask of size \(m\) would give a pair sum of size at least \(2m\), filling the group on addition to a triangle at cost five. Thus every reverse entry is at most \(-6\), since \(m\ge1\). With this correction the signed upper matrix has nonpositive column sums (in column 1 the bound is \(9-5-6-6\), in column 0 it is \(-5-6+4+4\)). This completes the cases without mutual pairs.

### 3.8. Periodic heavy support with a mutual pair

The even-cycle case is bipartite on colors. Indeed paths from a fixed point have well-defined parity by appending a path back. With no four-cycle all edges are mutual by strong connectivity, and the underlying graph is a star or a path. Otherwise start with \(0123\). Only reverses may be added. Up to rotation, nonempty subsets of reverses are represented by binary masks \(1,3,5,7,15\) on the four successive edges. These seven topologies are the entire list. There is no \(t=0\) by (1.4) on a pair, since then \(p=q,l_i=1\).

We record a form of simultaneous charging valid for **any number of regular prime-order orbits**. Take a list of simple heavy cycles, one of which meets every other, with total cost \(s\le q\). For every vertex \(i\) on that distinguished cycle,
\[
                     \sum b_C\le t-1+(q-s)l_i .                 \tag{3.16}
\]
Use the entire distinguished sum, every other sum with zero adjoined and \(q-s\) factors \(\{0\}\cup A_i\). Each choice has a connected traversal since the distinguished cycle is compulsory. Hence the sum misses zero. Successive prime sum bounds give at least \(qm+\sum b_C-(q-s)l_i\) points, proving (3.16). This permits using a pair disjoint from the root and retaining the entire charge.

For \(4\le q\le16\) let \(D=\lfloor q/2\rfloor,R=\lfloor q/4\rfloor\). Write \(z,y\) for the largest pair and four-cycle charges respectively, using zero for an absent length. For even \(q\) the necessary conditions are
\[
       Dz<t,\qquad Ry+[q\equiv2\pmod4]z<t\quad(y>0).           \tag{3.17}
\]
Thus enumerate every mutual arrow count through \(\lfloor(t-1)/D\rfloor\), every single through \(\lfloor(t-1-[q\equiv2\pmod4])/R\rfloor\), keep (3.17) and test (3.8) with zero shortfalls.

For odd \(q\) truncate mutual counts at 2, singles at \(\max(2,\lceil(t-1)/R\rceil)\), marking every count equal to its cap. All charges henceforth use truncated counts. For vertex \(j\) take \(a_j\) equal to the maximum of
\[
 0,\quad D z_j+1-t,\quad Ry+1-t,\quad
          Ry+z+1-t\quad\text{(last only for }q\equiv3\pmod4,\ y>0\text{)}, \tag{3.18}
\]
where \(z_j\) is the largest incident pair charge or zero. These are lower bounds on \(l_j\) by (1.4) and (3.16). For each marked incoming edge choose its shortest cycle of length \(g\) and charge \(u\), and reduce \(a_j\) to the minimum of its previous value and \(\lfloor q/g\rfloor u+1-t\). The latter is nonnegative by the cap. The same bound with the real count shows \(l_j-a_j\ge\lfloor q/g\rfloor f_{ij}\) for omitted amount \(f_{ij}\), using a pair filler in (3.16) if the remainder is three. Thus impose (3.13) with coefficients \(1/\lfloor q/g\rfloor\) on these edges. The counts of successful tests over all \(1\le t<q\), with zero unresolved, are

| \(q\) |4|5|6|7|8|9|10|11|12|13|14|15|16|
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Dual systems |15|2988|43|6400|58|6712|86|10124|101|10436|129|13848|144|

For **all** \(q\ge17\), put \(Q_0=17, S=8, v=\lfloor S(t-1/2)/q\rfloor\). Cap mutual counts at 2, single counts at 5. For each incident cycle of length \(g\) and truncated charge \(u\), set
\[
 b=\frac{(Q_0-g+1)u/g-Q_0(v+1)/S}{g-1},\qquad
 B=[g=2\text{ and }(u\ge2\text{ or }v<4)] .                    \tag{3.19}
\]
Then \(l_j\ge\max(B,\lceil b\rceil)\). In fact \((g-1)l_j\ge\lfloor q/g\rfloor u-(t-1)\), and in replacing \(Q_0\) by \(q\) on the right of (3.19) the expression only increases when positive. For the extra unit on a pair use \(2\lfloor q/2\rfloor\ge q-1\) or \(t<(q+1)/2\).

Start \(a_j\) at the maximum of these bounds. For each marked incoming arrow use its shortest cycle and reduce \(a_j\) to the minimum with \(\max(B,\lfloor b\rfloor)\). Then
\[
             l_j-a_j\ge\frac{\lfloor Q_0/g\rfloor}{g-1} f_{ij}.
\]
For a marked single, \(u\ge5\) gives \(b\ge0\) and the same estimate with the omitted count added proves this. A marked mutual edge requires odd \(q\), and \(\lfloor q/2\rfloor u+1-t\ge1\) already before the addition. Use (3.13) with the reciprocal slopes. Impose \(2w_j\le\sum_i w_i\) for every \(j\) and test the columns of
\[
                   S c-vJ-S\operatorname{diag}(a).              \tag{3.20}
\]
Indeed \(w^\top(I-J/2)\le0\), so this test after division by \(S\) dominates the true loads divided by \(q\), with the omitted counts paid by (3.13). Enumerating \(v=0,\ldots,7\) and all counts from one through the indicated caps gives 16032 systems, all with a nonzero nonnegative integer dual. This completes the finite proof of Theorem 3.4. \(\square\)

For \(q=3\) the graph of just the two triangles \(012,013\) has \(t=2\) and every count one by (1.4), with no possible singleton. The uniform law on \(012\) works by the same one-predecessor argument. The other periodic cases follow next.

#### 3.8.1. Cutoff three on a mutual tree

Suppose the heavy graph is strong on four vertices without a directed triangle or directed four-cycle. Every heavy arrow belongs to a simple cycle and is therefore mutual. The underlying graph is a tree, hence a star or path. No singleton orbit can occur. For each edge set \(E=c_{ij}+c_{ji}-2\), and write \(b_{ij}=3c_{ij}-t\). By (3.7),
\[
          l_i,l_j\ge E+2-t,\qquad d_i,d_j\ge3E+5-2t .
\]
This excludes \(t=0\), which would give \(p=3,m=1\). For an edge with \(E\ge1\) one has
\[
            R_{ij}^2:=\frac{b_{ij}b_{ji}}{d_i d_j}\le (4/7)^2 .
\]
For \(E=1\) the numerator is \((3-t)(6-t)\). For \(E\ge2\) the ratio \(R_{ij}\) is at most \((3E+6-2t)/(2(3E+5-2t))\) by arithmetic-geometric means, largest at \(t=2,E=2\). For \(E=0\) adjacent to an edge with positive \(E\), the squared ratio is at most \((3-t)^2/((5-2t)(8-2t))\), again at most \((4/7)^2\).

If these bounds cover every edge, discard nonpositive off-tree entries, divide each row by its deficit, and conjugate by a positive diagonal to equalize opposite entries to \(R_{ij}\). The required ratios of successive diagonal factors can be assigned from a root because the graph is a tree. These operations preserve existence of a positive strict witness, to which any strict witness can be perturbed. For the resulting matrix with diagonal \(-1\), separate the two shores of the tree. The rectangular block of cross coefficients has squared Frobenius norm at most \(3(4/7)^2<1\). The two strict inequalities between shore vectors are impossible in Euclidean norm by Cauchy–Schwarz.

If all \(E=0\) and \(t=1\), use dual weights two at the star center and one on every leaf, or use all ones on the path. Indeed at a star the loads are at most \(-6+6=0\) and \(4-3-2=-1\). On the path each column receives at most \(-3+4-1=0\). For \(t=2\) and all \(E=0\), sum the rows of the center and a leaf, or the first two rows on the path. The same path dual works with two successive zero edges, starting the path on that side, since the first two column loads are at most zero and the others at most \(1-2\).

The remaining path at \(t=1\) has two successive zero edges and positive \(E\) on the last. In path order the squared coefficients after the same diagonal conjugation are at most \(4/9,2/9,16/49\). Eliminating the two endpoint coordinates in the strict inequalities leaves positive middle coordinates \(x,y\) with \((1-R_{01}^2)x<R_{12}y\) and \((1-R_{23}^2)y<R_{12}x\). Their product contradicts \((1-4/9)(1-16/49)>2/9\). This closes both trees.

### 3.9. A directed heavy four-cycle at cutoff three

**Proposition.** Suppose \(q=3\) and a prime-order action on four orbits has a directed heavy four-cycle and no heavy triangle. Then the game passes, allowing fixed points.

**Proof.** Number the orbits modulo four in forward order. In \(pH\) write the entries on the two orientations of edge \(i,i+1\) as \(f_i>0,g_i\), respectively. Write \(-v_i\) for the chord from \(i\) to \(i+2\), necessarily nonpositive, and \(-d_i\) for the diagonal. We have
\[
 \begin{aligned}
 f_i+g_i&\le 1+\min(d_i,d_{i+1}) &&\text{if the reverse mask is nonempty},\\
 v_i&\ge\min(p,f_{i+2}+f_{i+3}-3).
 \end{aligned}                                                  \tag{3.21}
\]
Indeed the pair sum misses the negative of the internal mask with a pause at either endpoint. Both orbits are regular when both directions occur. The prime sum bound gives the first comparison. If the chord is nonempty the three masks around the corresponding triangle have sizes totaling at most \(p+1\), giving the second. Empty chords have \(v_i=p\).

For \(p=3\) every internal block is empty, \(v_i=3\), and each edge can be bounded above by \((6,-3)\) or \((3,0)\) according as the forward mask has size three or two. Any endpoint of the latter is regular, so use \(d_i=2\) there, and zero elsewhere. All sixteen upper games have nonzero nonnegative row combinations with nonpositive loads, verified by direct integer multiplication in `checkq3`.

Henceforth \(p\ne3\). We have
\[
 v_i\ge1,\qquad 2v_i\ge\max(f_{i+2},f_{i+3}).                  \tag{3.22}
\]
Indeed both forward entries are at most \(2p\). At residue one they are at least two. At residue two each is one or at least four and \(v_i\ge2\). Apply (3.21). Let \(M\) consist of edge indices with \(g_i>0\).

**Adjacent mutual edges.** If \(M\) contains two consecutive edges, rotate to make it \(\{0,1\},\{0,1,2\}\) or the full set. Should the first bound of (3.21) fail on any edge, that edge is 2 or 3 with empty reverse and \(f_i\ge p+2\). Thus \(v_0=p\). Adding rows 0 and 1 works. Their loads on their own columns are nonpositive by P79 (4.2), on column 2 by \(f_1\le p\) from orientation, and on column 3 by \(g_3<0\).

Otherwise if all \(d_i\ge1\), increase every pair total to \(W_i=\max(2,f_i+g_i)\), still at most \(1+\min(d_i,d_{i+1})\). For every \(z\ge0\), expanding the cross terms as differences of squares gives
\[
 z^\top(pH)z\le \sum_i z_i^2-\sum_i(z_i-z_{i+1})^2
                 -2(z_0z_2+z_1z_3)=-(z_0+z_2-z_3-z_1)^2 .
 \tag{3.23}
\]
The remaining possibility has \(M=\{0,1\}\) and \(d_3=0\), since each mutual endpoint has positive deficit. It also has \(p\equiv1\pmod3\). Indeed a regular orbit of zero deficit forces this residue. If 3 is fixed, its incident forward masks are full and reverses empty, contradicting \(f_i+g_i\le d_3+1\).

**Level decomposition.** We now treat this last case and \(M=\varnothing,\{0\},\{0,2\}\) up to rotation. We dominate \(pH\) by a sum of matrices from a fixed finite list. The same row combination will work on the entire list for each given column law.

For an elementary matrix choose a symbol on each edge using the table. It gives forward and reverse entries and a charge to both endpoints. Each diagonal is minus the **maximum** of the two incident charges. The chord in row \(i\) is \(-1/2\) if either edge \(i+2,i+3\) has forward entry one, and zero otherwise.

| Symbol | Forward | Reverse | Charge |
|---:|---:|---:|---:|
|0|0|0|0|
|1|1|\(-1/2\)|0|
|2|1|0|1|
|3|0|1|1|
|4|1|1|1|

For \(M=\varnothing,\{0\},\{0,2\}\), use levels numbered from 1 upward. At a mutual edge put symbol 4 first, then \(f_i-1\) copies of 2, then \(g_i-1\) copies of 3. For every other edge put \(u_i=-g_i\ge1\) and \(a_i=(f_i-2u_i)_+\). Use \(a_i\) copies of 2 and then \(f_i-a_i\) copies of 1. Pad with zeros. In fact \(a_i\le\min(d_i,d_{i+1})\) by (3.21) and \(u_i\ge1\), or by \(f_i\le2p\) for empty reverse. Thus each edge charges an initial segment no longer than either endpoint deficit. At each vertex the total diagonal cost fits by nesting, and likewise the forward entries occur on initial segments, giving the chord bounds by (3.22). Reverse entries on single edges total at least \(-u_i\). This proves entrywise domination.

For \(M=\{0,1\},d_3=0\) first use the one matrix
\[
 \begin{pmatrix}
 -3&2&-1&-1\\ 2&-3&2&-1\\ -1&2&-3&2\\ 2&-1&-1&0
 \end{pmatrix}.                                                \tag{3.24}
\]
All forward entries and both heavy reverses are at least two. On mutual edges continue with \(f_i-2\) copies of 2 and \(g_i-2\) of 3. Their additional cost is at most either endpoint deficit minus three. On single edges continue with \(f_i-2\) copies of 1, since \(u_i\ge f_i-1\) by \(d_3=0\). Thus the reverse total \(-f_i/2\) dominates \(-u_i\). Again (3.22) pays for the chords as before.

**Finite certificate verification.** For each ordering of the four coordinates of \(z\) from largest to smallest let \(w_a\) be the indicator of its first \(a\) coordinates, \(1\le a\le4\). Find four nonnegative integer columns \(u_a\), not all zero, such that for every matrix \(T\) on the appropriate list
\[
       u_a^\top T w_b+u_b^\top T w_a\le0\qquad(1\le a\le b\le4).
 \tag{3.25}
\]
The table gives the exhaustive checks by `checkq3`. On ordinary levels the symbols are independently chosen from \(0,2,3\) at mutual edges and \(0,1,2\) at single edges, reduced to \(0,1\) at single edges in the last row. The extra matrices use 4 on all mutual edges and either 1 or 2 on each single edge, except for (3.24) in the last case.

| \(M\) | Ordinary matrices | Extra matrices | Orders modulo rotations preserving \(M\) | Orders with (3.25) |
|---|---:|---:|---:|---:|
| empty | 81 | 0 | 6 | 6 |
| \(\{0\}\) | 81 | 8 | 24 | 24 |
| \(\{0,2\}\) | 81 | 4 | 12 | 12 |
| \(\{0,1\}\) | 36 | 1 | 24 | 24 |

For reproducibility, double the elementary matrices. For each comparison build a length-16 row by adding \(Tw_b\) to block \(a\) and \(Tw_a\) to block \(b\), starting at zero. The verifier uses integer simplex pivots to propose a vector, maximizing the sum of the 16 variables with that sum bounded by one, and clears the denominator. It directly checks nonnegativity, positive total and **every** dot product against the original rows. The sixteen small games above use the same check on the four transposed columns. No correctness property of the proposal algorithm is required.

Finally a strict witness can be perturbed to have full support and distinct coordinates. Write \(z=\sum_a c_aw_a\) with \(c_a>0\) the successive gaps, including the gap to zero. Now \(\sum_a c_a u_a\ne0\), and (3.25) gives nonpositive pairing with \(Tz\) for every summand by expansion. This contradicts strict positivity, proving the proposition. \(\square\)

**Theorem 3.5 (four orbits).** For every \(q\ge2\), every graph in \(\mathrm{QFree}(q)\) with at most four orbits under a group of prime order passes.

**Proof.** Apply Theorem 2.1 to any proper terminal heavy component on four colors, or to the entire graph in lower dimension. For strong heavy support, orientation covers cutoff two. Theorem 3.3 covers gcd one. At larger gcd use Theorem 3.4 for \(q\ge4\). At three the two-triangle case, the mutual trees and the directed four-cycle cases of §§3.8–3.9 are exhaustive. \(\square\)

In any dimension it therefore suffices that **one** terminal heavy component have at most four colors. The action restricts to that union with the same orbits and the dual extends by zero. This also applies to the larger terminal components covered by Theorems 3.2 and 3.6.

### 3.10. A single directed heavy cycle in any dimension

**Theorem 3.6.** Let the entire heavy graph on \(k\ge4\) orbits of a prime-order action be a directed \(k\)-cycle. Suppose \(q\ge k\lceil\sqrt{k}\rceil\). Then the graph passes. Equality occurs exactly when
\[
 kt=q+1,\quad |S_{i,i+1}|=m+1,\qquad |S_{ij}|=m\quad(j\ne i+1), \tag{3.30}
\]
with cyclic indices including the diagonal among the latter counts. Both optimal cell laws are then uniquely uniform. The cutoff assumption is sufficient and we make no optimality claim about it.

**Proof.** All orbits are regular. Write \(q=kr+h\), \(0\le h<k\), \(L=\min l_i\), \(c_i=c_{i,i+1}\), \(B=1+\sum_i(c_i-1)\). By (1.4),
\[
                   rB\le t-1+hL .                           \tag{3.31}
\]
First let \(L=0\). A dual proportional to \(1/c_i\) has normalized column loads at most
\[
                q/\sum_i(1/c_i)+1-t\le q(B+k-1)/k^2+1-t .
\]
When \(B\ge2\) this is negative by \(q<k(r+1)\), \((r+1)(k+1)\le2kr\) and \(t-1\ge rB\). When \(B=1\) uniform weights give loads at most \((q+1)/k-t\le0\) since \(t\ge r+1\). Every weak witness is positive, since a zero coordinate forces the previous one zero by the positive diagonal deficit. Thus equality forces equality in every column, precisely (3.30). Conversely the matrix \(pH\) there is \(I+qP-tJ\) with \(P\) the cycle permutation. The uniform laws witness equality and force every optimal law to equalize. Invertibility of \(I+qP\) gives uniqueness.

Now \(L\ge1\). Every nonzero weak witness \(z\) is again positive. With \(\sum z_i=1\), divide each row inequality by \(z_{i+1}\), sum and use arithmetic-geometric means on \(z_i/z_{i+1}\) and Cauchy–Schwarz on the reciprocal sum. This gives
\[
          q(B+k-1)\ \ge\ k(qL-1)+tk^2.                      \tag{3.32}
\]
Indeed the row inequality requires \(qc_i z_{i+1}\ge (qL-1)z_i+t\). At \(t\ge1\), substitute (3.31) for \(B\). The right side of (3.32) minus the resulting upper bound increases in \(L,t\) since \(k>h/r,\ k^2>q/r\). Its minimum at \(L=t=1\) is
\[
 k(k-1)+q(1-h/r)\ \ge\ kr+(k-1)-(k-1)^2/r>0 ,
\]
using \(r^2\ge k\). This is impossible.

Finally \(t=0\) means \(p=q,\ m=L=1\). If no reverse of a heavy arrow is present, each row also loses \(q z_{i-1}\) in the derivation of (3.32). The right side increases by at least \(qk\), impossible since \(B\le(h-1)/r< k-1\). Otherwise fix a heavy arrow with nonempty reverse and let \(P_2\) be the pair sum. The heavy cycle sum \(W\) has size at least \(k+1\), and \(|P_2|\ge2\). If \(k\) is odd, filling \(q\) by this cycle and pairs violates the growth bound at their common root. Let \(k\) be even. Any nonempty cross block of even cyclic advance, or any internal block, gives an odd closed color word of length \(a\le k\) by returning along the heavy cycle. Its sum \(T\) has size at least \(a\), by the prime sum bound since all but the one block have size at least two. Write \(q=k+a+2b\) with \(b\ge0\). The set
\[
          W+(\{0\}\cup T)+b(\{0\}\cup P_2)
\]
misses zero, since the heavy cycle visits all colors and the selected words can be spliced into it. But \(b(\{0\}\cup P_2)\) has size at least \(1+2b\) by P79 (2.2) with a pause. The prime sum bound makes the displayed set full, a contradiction. Thus all arcs switch parity. P71 Theorem 2.2 gives strict passage, since each vertex has at least two exits, excluding the terminal cycle required for equality.

For realization at (3.30), number colors from 0 to \(k-1\). Use internal masks \([1,m]\), cycle masks \([0,m]\) except \([1,m+1]\) on the wrap, and other cross masks \([0,m-1]\) forward and \([1,m]\) backward in the linear order. Each label on \(i\to j\) is at most \(m+(1+i-j)/k\). A positive closed color word has positive sum by a descent or an internal step, and the telescoping upper bound through the cutoff is \(qm+q/k<p\). This proves attainment. \(\square\)

### 3.11. Triangle-free support and the unrestricted orbit count

**Proposition 3.7.** Suppose heavy support on a connected component is obtained by replacing the edges of a triangle-free undirected graph by both orientations, and the component is terminal with at least two vertices. For even \(q\) the full game passes strictly. For odd \(q\) it passes if on this component every heavy count is one and \(2t\ge q+1\). In this latter case the full game also passes strictly if \(2t>q+1\).

**Proof.** Work first on the component. Pairs exclude singletons. At even cutoff, (1.4) with \(q/2\) copies gives every heavy count one and \(t\ge q/2+1\). Use the two rows at the ends of any edge, with equal unnormalized weights. In \(pH\) their combined loads in the two endpoint columns are at most \(q+1-2t\). At every other column of the component at most one of the rows has a heavy arrow, so the bound there is \(q-2t\). Outside columns receive at most \(-2t\) by terminality. This proves the assertions. \(\square\)

There is a precise limitation on extending the orbit result by dropping the dimension bound altogether.

**Theorem 3.8.** Fix \(q\ge2\) and **any one prime** \(p\). Weighted CH at this cutoff on all finite digraphs is equivalent to weighted CH on digraphs admitting a free action of the cyclic group of order \(p\), with unrestricted orbit count.

**Proof.** One direction is restriction. For the other, let \(A\) be any \(\mathrm{QFree}(q)\) digraph on \(k\) vertices. Replace each vertex by a cyclic group of size \(M=p^a\), \(a\ge1\), with steps \([1,b]\), \(b=\lfloor(M-1)/q\rfloor\). Replace each original arc by all arcs between its two cells in that direction. A return using a cross arc would project, after removing internal steps, to a positive return in the original graph. A purely internal return is impossible by \(qb<M\). Simultaneous shift by \(M/p\) acts freely with \(kM/p\) orbits. The coarser partition into the original \(k\) cells is equitable with
\[
 Q_M=I+qA-\frac{(M-1)\bmod q}{M}I .                         \tag{3.33}
\]
For any strict failure witness with minimum score \(1+\eta\) in the original game, the same cell masses give minimum score at least \(1+\eta-(q-1)/M\). Choosing \(M>(q-1)/\eta\) preserves the failure. This proves the equivalence. \(\square\)

If the prime may vary, taking \(a=1\) preserves the **number** of vertices as the number of orbits, by choosing an arbitrarily large prime. Such primes exist since any prime divisor of \(N!+1\) exceeds \(N\). The fixed-prime argument needs no prime-distribution result. Neither reduction rules out a theorem for \(q\) large in terms of the orbit count.

## 4. Closing the Abelian residue window

### 4.1. The theorem and the charged pair

Use an arbitrary finite Abelian action, allowing stabilizers. In this section entries are scaled by \(n=|\mathcal G|\). Write
\[
 E_{ij}=nH_{ij}=q|S_{ij}|-n\quad(i\ne j),\qquad
 d_i=nD_i=n-\ell_i-q|A_i|,\qquad F_i=L_i\cup A_i .             \tag{4.1}
\]
Call a mutual heavy pair \(i,j\) *deficient at \(i\)* if \(d_i<E_{ij}+E_{ji}\).

**Theorem 4.1.** For \(q\ge5\) a three-orbit Abelian action passes if a center with two mutual heavy spokes has a deficient spoke at that center. The other two entries can have either sign. Consequently, for **every \(q\ge4\)** there is passage if each unordered pair is mutual heavy or has \(E_{ij}+E_{ji}\le0\). This includes complete heavy support.

Indeed, if the signed quadratic test of P79 (3.5) in its row-dominance form fails, some \(2d_i\) is less than the sum of the positive incident pair totals. Under the sign hypothesis a single such total is at most \(2d_i\) by P79 Lemma 2.2. Thus both pairs are mutual and at least one is deficient at this center. At \(q=4\), P79 Lemma 2.2 and Theorem 4.2 give \(p=2m+1,\ t=3\) in the notation immediately below, hence \(d_i\ge2s\) against a total at most \(2s\). So it remains to prove the first assertion.

Take center 1 and deficient pair \(1,2\). Put
\[
 P=S_{12}+S_{21},\quad H_0=\operatorname{Stab}P,\quad
 s=|H_0|,\quad G=\mathcal G/H_0,\quad N=|G|=qm+t,\quad 0\le t<q.
\]
Bars denote images in \(G\). By the **individual pair comparisons** in the proof of P79 Corollary 4.6, deficiency forces
\[
 \begin{gathered}
 r=\lfloor q/2\rfloor,\qquad q=2r+\epsilon,\qquad
 r+1\le t,\qquad 3t\le2q,\qquad x=q-t,\\
 R=\bar P,\quad |R|=p=2m+1,\quad
 |\bar S_{12}|=|\bar S_{21}|=m+1,\qquad d_1<2xs.               \tag{4.2}
 \end{gathered}
\]
Here \(R\) is aperiodic. Its full inverse image is \(P\), so a projected zero sum involving a \(P\)-letter is forbidden within the cost budget. Also \(L_1,L_2\le H_0\). Internal growth in \(H_0\) gives \(\ell_1+q|A_1\cap H_0|\le s\), whence
\[
 |A_1\setminus H_0|>
 \left(m-\frac{2q-3t+1}{q}\right)s,\qquad
 B=\bar F_1,\qquad |B|\ge m+1 .                                \tag{4.3}
\]
Indeed \(0<2q-3t+1<q\). Define \(U=\{0\}\cup R\). Zero has only the all-zero representation in \(rU+\epsilon B\), using no \(B\) when \(\epsilon=0\). The slack above the unique-representation lower bound \(1+rp+\epsilon m\) is \(t-1-r\). This is the useful small defect, even when the internal mask itself has a larger defect.

### 4.2. A critical sum with a pause

We give the elementary inverse argument needed here. It classifies the sum with a pause before classifying the two summands. This avoids a general critical-pair classification.

**Boundary observation.** In a finite Abelian group of order \(M\) let \(F=\{0\}\cup C\), \(0\notin C\), \(|C|=b>0\), with no positive return through three \(C\)-steps. Assume every nonempty \(Z\) with \(Z+F\) proper has boundary \(|Z+F|-|Z|\ge b\). Suppose \(W=F\) or \(W=2F\) has boundary \(b\), exterior of size at least two, and
\[
                         2|W|+b-2<M .
\]
If \(C\) is aperiodic and \(M>2b\), then the group is cyclic and \(C=[1,b]\) in some generator coordinate. Without aperiodicity the only additional alternative needed is a nontrivial period of \(C\).

*Proof.* Choose a smallest \(Z\) of size at least two with boundary \(b\) and exterior of size at least two. Then \(|Z|\le|W|\). If \(|Z|\ge3\), deleting any point must preserve \(Z+F\), by the lower bound and minimality. Every point therefore has a predecessor in \(Z\) by a \(C\)-step. Take \(y\to z\) in \(Z\). The intersection of \(Z\) and \(y+W\) contains both points, so its expansion by \(F\) has at least \(b+2\) elements. The union expands to at most \(2|W|+b-2<M\). Submodularity of boundary forces the intersection to have boundary \(b\). By minimality, \(Z\subseteq y+W\). But a predecessor of \(y\) in this translate gives a return of length at most three, a contradiction.

Thus a pair \(\{0,a\}\) has boundary \(b\) after translation. If \(a,-a\notin C\), the union of \(F,a+F\) has size \(b+2\) only if \(a+C=C\). Otherwise choose the sign with \(a\in C\). Along the \(a\)-cycles there is a single start of a run in \(F\), namely zero, since \(|F\setminus(a+F)|=1\). All other cycles are full or empty. If \(\langle a\rangle\) is proper its boundary is at most \(b-1\) and its expansion is proper by \(M>2b\), a contradiction. This gives the claimed prefix. \(\square\)

**Lemma 4.2 (outer layer).** In the setting of (4.2)–(4.3) one of the following holds.

* The group \(G\) is cyclic of order \(qm+t\) and \(R=[1,2m+1]\).
* There is a cyclic quotient of \(G\) of order \(qu+1\), \(u\ge1\), with kernel \(K\) of order \(z>1\). Over this quotient \(R\) fills every fiber over \(1,\ldots,2u\), with no other points except a nonempty aperiodic part in \(K\). In fact
\[
 z=qm'+t,\qquad m=uz+m',\qquad |R\cap K|=2m'+1.               \tag{4.4}
\]

*Proof for \(q\ge6\).* We have \(r\ge3\) and \(t-1-r<\lfloor r/2\rfloor\) by \(3t\le4r+2\). Apply P79 (2.2) to \(\lfloor r/2\rfloor\) copies of \(2U\), a remaining \(U\) if necessary and \(\epsilon B\). The slack in §4.1 forces
\[
                             |2U|=2p+1 .                       \tag{4.5}
\]
The set \(R\) generates \(G\), since \(rp+1>N/2\) by (4.2), and \(rU\) has at least \(rp+1\) points. In particular if \(p=1\) we are done.

If all proper expansions by \(U\) have boundary at least \(p\), use the observation with \(W=U,\ M=N\ge3p+1\). Otherwise Kneser gives a subgroup \(K\) with \(K+U\) proper and \(|K+U|-|K|<p\), by taking the period of a violating expansion. Choose such a subgroup maximal by inclusion. Put \(z=|K|\), let \(v\) be the number of occupied nonzero fibers, \(a=|R\cap K|\), and let \(f=vz-(p-a)\) count all holes in them. Then \(v\ge1,\ 0\le f<a,\ ra+1\le z\). Every occupied nonzero fiber is more than half full. Hence the projected nonzero set \(C\) is free through \(r\), since two such fibers add onto their entire sum fiber. With \(F=\{0\}\cup C\), the nonzero fibers of \(2U\) over \(2F\) are full. For a sum of a zero and a nonzero fiber this uses \(a+1>f\). The zero fiber has at least \(2a+1\) points by unique representation. Therefore
\[
 2p+1=|2U|\ \ge\ (|2F|-1)z+2a+1
                    \ \ge\ 2vz+2a+1=2p+2f+1 .
\]
Thus \(f=0,\ |2F|=2v+1\). The set \(C\) generates the quotient, is aperiodic and has no expansion with boundary below \(v\) and nonempty exterior. Indeed a period of \(C\) would lift to a larger subgroup with the same boundary as \(K\) since \(0\notin C\). A smaller boundary would again give a larger subgroup by Kneser. For \(v=1\) generation gives the prefix, and otherwise the observation applies with \(W=F,\ M=N/z\ge3v+1\). Thus \(R\) projects to \([0,v]\), full away from zero.

We now use the **original** critical summands \(X=\bar S_{12},Y=\bar S_{21}\). Their images in the cyclic quotient have integer spans with sum \(v\) after opposite shifts. In detail, choose representatives of one translate of the first image in \([0,v]\). All allowed translates preserve every linear difference since \(2v<M\). The two extreme sums are then the ends of \([0,v]\). Write the two spans as \(v_1,v_2\) with minima shifted to zero. Each zero fiber has size at most \(a\), by summing with a point of the other zero fiber. From \(2m+1=vz+a\),
\[
             v_jz+a\ge m+1=(vz+a+1)/2,\quad j=1,2.
\]
Since \(a<z\), both \(v_j\ge\lceil v/2\rceil\). Hence \(v=2u,\ v_1=v_2=u\). Now
\[
                  M-qu=\frac{q(a-1)/2+t}{z}\in(0,2)
\]
by \(z\ge ra+1,\ t\le2q/3,\ r\ge3\). This integer is one. Taking \(m'=(a-1)/2\) gives (4.4). A period of the residual part would fix all of \(R\), proving aperiodicity.

*Proof for \(q=5\).* Now \(t=3,\ r=2\) and the slack vanishes. Hence \(|B|=m+1\). By (4.3) each nonzero occupied \(B\)-fiber has more than \(3s/5\) points of \(A_1\). Thus \(B\setminus\{0\}\) is free through five by lifting any two nonzero terms. Zero has unique representation in
\(2(U\cup2B)+B\), since an \(R\)-letter lifts onto the whole fiber and otherwise the nonzero terms are internal. By the same zero slack, \(2B\subseteq U\) and
\[
                  |2B|\le2m+2,\qquad |3B|\le|U+B|\le3m+2 .
\]
The last inequality follows by adding the remaining \(U\). For \(m=0\), \(R\) is a nonzero singleton in a group of order three, so assume \(m>0\).

If some proper expansion by \(B\) has boundary less than \(m\), take its period of order \(z_0\). Write \(v,a,f\) as before for \(B\setminus\{0\}\) in place of \(R\), so \(0\le f<a,\ 5a+1\le z_0\) and all nonzero occupied fibers are more than half full. The projected nonzero mask is free through five. Writing \(N/z_0=5v+c\), we have
\[
           1\le c,\qquad cz_0=3+5(a-f)\le z_0+2<2z_0 .
\]
Thus \(c=1\), \(f=0\) and \(v>0\). The small-defect lemma of P79 §4.2 on this quotient gives a tight outer cyclic prefix. If every proper expansion has boundary at least \(m\), take \(W=B\) when \(|2B|=2m+1\), and \(W=2B\) otherwise. In the latter case \(|3B|=3m+2\) by the boundary bound. In both cases \(2|W|+m-2\le5m+2<N\), with exterior at least two. Use the boundary observation. In its periodic alternative the order of the period divides \(N-5m=3\), hence equals three. Projecting the full fibers and applying P79's small-defect lemma at remainder one again gives a tight outer prefix.

If \(B=[0,m]\) in \(G\), the inclusions \(2B\subseteq U,\ R\cap(-3B)=\varnothing\) force \(R=[1,2m+1]\) by its size. In the other alternatives \(B\) fills the nonzero prefix \(1,\ldots,u\) at a tight quotient of order \(5u+1\), with no other nonzero fibers. The same inclusions force \(R\) full over \(1,\ldots,2u\) and absent beyond. Since \(m\ge uz\) for the kernel order \(z\), counting yields (4.4), and aperiodicity descends as before. \(\square\)


### 4.3. Removing a tight layer

Suppose Lemma 4.2 gives a proper quotient of order \(M=qu+1\). Write \(K^*\) for its kernel in \(\mathcal G\), of size \(Z=zs\), and use cyclic residues in this quotient. The letter \(P\) is full over \([1,2u]\). Thus at a cost of at most \(2a\), \(a\ge1\), positive numbers of such letters cover **all** fibers over \([1,2au]\). This uses the overlapping integer intervals of sums for one through \(a\) terms. Any tested word below meeting a common orbit of these letters may be completed with this full reach. Write \(P_3=S_{13}+S_{31}\).

Every internal mask of type 1 or 2 projects into \([0,u]\). For odd \(q\) use \(r\) pair letters to exclude residues greater than \(u\). For even \(q\) use \(r-1\) to bound each residue by \(2u\), then use two copies of it with the same \(r-1\) letters to bound it by \(u\), since \(4u<M\). In fact \(F_1\) occupies all of \([0,u]\), since (4.3) gives \(|B|\ge uz+1\) and \(L_1\le K^*\).

The same completion with \(r-1\) letters and \(\epsilon\) factors \(F_1\) puts \(P_3\) in \([0,2u]\). Both masks forming each spoke project onto at least \(u+1\) residues by heaviness. Each spoke sum therefore projects onto **all** of \([0,2u]\), with summands opposite shifts of \([0,u]\). Indeed as in Lemma 4.2 differences are preserved since \(4u<M\), and the two spans are at least \(u\) each. Choosing new orbit basepoints removes both shifts. The endpoint stabilizers project trivially by invariance of these proper intervals.

For type 3 repeat the internal argument using one \(P_3\) and one fewer \(P\). In each completion there is still at least one full \(P\) available. Thus every needed positive residue is reached with full fibers since \([0,2u]+[1,2au]=[1,2(a+1)u]\). This shows \(A_3\) also projects into \([0,u]\). Either triangle can be completed with \(\lfloor(q-3)/2\rfloor\) pair letters and a factor \(F_1\) when \(q\) is even. Hence its residues lie in \([0,3u]\). A leaf label plus **every** element of \([0,2u]\) must lie there by the spoke intervals. The leaf masks therefore project into \([0,u]\) as well.

Restrict every shifted mask to \(K^*\), retaining the stabilizers. The induced graph on the three \(K^*\)-orbits of the chosen points still belongs to \(\mathrm{QFree}(q)\), with the indicated three-orbit action. If \(H'\) is its signed game, then
\[
                              nH\le ZH'                         \tag{4.6}
\]
entrywise, since \(n=(qu+1)Z\) and at most \(uZ\) labels per mask were lost. Both mutual spokes survive, and so does deficiency at the center. Induction on group order now proves passage whenever a tight layer occurs. The argument also describes the tower. At each removal the new \(1,2\) pair sum is exactly \(P\cap K^*\), because only the two zero residues can sum to zero. Its period is \(H_0\) by (4.4) and aperiodicity there. Thus the same \(t\) persists to the bottom.

### 4.4. The bottom, including incomplete fibers

We now have \(G=C_{qm+t}\), with \(P\) the full inverse image of \([1,b]\), \(b=2m+1\). The bottom may have \(m=0\). Write \(e=t-r\). In this range
\[
           1\le e,\qquad 2e\le r,\qquad 3e\le r+2\epsilon .     \tag{4.7}
\]
Indeed the third comparison follows from (4.2), and implies the second for \(r\ge4\). For \(r=2,3\) it gives \(e=1\). As above, at most \(j\) positive pair letters, \(j\ge1\), cover all fibers over \([1,jb]\).

**Internal residues.** Any single projected internal residue \(c\) at 1 or 2 obeys \(c\le 2m+e\) for even \(q\), and \(c\le m+e-1\) for odd \(q\), by using \(\lfloor(q-1)/2\rfloor\) pair letters. Put \(a=2e-\epsilon,\ j=r-e+\epsilon\). Then \(a+2j=q,\ j\ge e,\ c\le jb\). Every multiple \(kc\) for \(1\le k\le a\) must avoid the last \(jb\) residues before zero by completion. Therefore as an integer \(ac\le N-1-jb\). Indeed, starting at zero, each further step has size at most \(jb\), so cannot wrap from the previously allowed interval. But \(a(m+1)+jb=N\). This proves \(c\le m\). By (4.3) the projected \(F_1\) is now the entire \([0,m]\).

**Second spoke.** For any \(c\in\bar P_3\), using \(r-1\) pair letters and \(\epsilon\) factors \(F_1\) gives \(c\le2m+e\). Take \(j=r-e\ge e\). Each of the first \(e\) multiples of \(c\) avoids the final \(jb+\epsilon m\) residues by completion with \(P\) and \(F_1\). Again \(c\le jb\) prevents a wrap. Since \(e(2m+2)+jb+\epsilon m=N\), we obtain
\[
                            \bar P_3\subseteq[0,2m+1].
\]
The two summands each have at least \(m+1\) residues. The interval has span \(2m+1<N/2\), so at least one summand has at most \(m+1\) residues by preservation of linear differences. In this summand every occupied fiber has more than \(ts/q>s/2\) representatives by heaviness. If the zero residue occurred in \(\bar P_3\), the part of \(P_3\) in \(H_0\) would consequently have more than half the subgroup. Two copies would return in four steps. Thus \(\bar P_3\subseteq[1,2m+1]\). Both spokes now have the same forced shape by the span argument. Choose shifts so that
\[
 \bar S_{12}=\bar S_{13}=[0,m],\qquad
 \bar S_{21}=\bar S_{31}=[1,m+1] .                              \tag{4.8}
\]
Every occupied fiber on these four masks is more than half full. In particular \(P_3\) too fills \([1,2m+1]\), and the internal argument gives \(\bar A_3\subseteq[0,m]\). All three stabilizers are contained in \(H_0\) by the intervals in (4.8).

**Triangles.** Every occupied triangle fiber is full by the two dense spokes. In particular it cannot be the zero fiber. Adding \(q-3\) factors \(F_1\) puts the triangle residues in \([1,3m+t-1]\). If \(3m+\delta\) occurred with \(2\le\delta\le t-1\), write \(t=j\delta+f\), \(0\le f<\delta\). P79 (4.42) gives \(3j+2f\le q\). Take \(j\) such triangles, \(f\) pairs of residue \(2m+1\) and complete the budget with \(F_1\)-residues \(m\). The total is exactly \(N\), impossible since \(j\ge1\) and the triangle fiber is full. Hence both triangle sums lie in \([1,3m+1]\). Adding \([1,2m+1]\) to either shifted leaf label must stay in that interval. Thus
\[
                  \bar S_{23},\bar S_{32}\subseteq[0,m].       \tag{4.9}
\]

**Residual two-orbit game.** The leaf labels over zero in (4.9) can occur in both directions. Dropping both would be unjustified. Let \(H^0\) be the signed game of the two leaf orbits restricted to \(H_0\) at the shifted basepoints. For \(a,b'\in\{2,3\}\), including diagonal entries, the bounds on nonzero fibers give
\[
 (nH)_{ab'}\le(sH^0)_{ab'}-(t-1)s,\qquad
 d_1\ge(t-1)s,\qquad
 0<E_{1a},E_{a1}\le xs .                                      \tag{4.10}
\]
The center inequality uses internal growth in \(H_0\). A nonnegative play with all signed scores positive would induce strictly positive scores on the leaf masses for the matrix
\[
 \left((nH)_{ab'}+\frac{E_{a1}E_{1b'}}{d_1}\right)_{a,b'=2,3}
             \ \le\ sH^0 ,                                    \tag{4.11}
\]
since the center row bounds the center mass from above and \(x\le t-1\). The leaf masses are not both zero. This contradicts P71 Theorem 4.1, finishing the induction and Theorem 4.1. \(\square\)

The bottom inequality is strict in every entry if \(x<t-1\). In that case even weak feasibility is impossible. At game equality with a positive column law and a positive dual for the residual game, every bound binds by pairing. In particular \(q\) is odd, \(t=(q+1)/2\), all spoke fibers are full and all nonzero leaf and internal prefix fibers are full, the center internal game over \(H_0\) is tight, and the residual leaf game is tight. Conversely under these conditions a positive equalizing column of the residual game extends by taking center mass equal to the sum of the two leaf masses before normalizing. The extended scores vanish by (4.10)–(4.11). This describes the stated positive boundary at the bottom. In a removed layer, equality with positive play and a positive dual of the smaller game likewise forces every deleted allowance \(uZ\) in (4.6) to be attained, and this clearly suffices to preserve equality.


### 4.5. Sharp examples at every depth

For every \(q,t\) in (4.2) with \(q\ge5\), and \(m\ge0\), put \(s=r+1,\ N=qm+t\). In the cyclic group of order \(Ns\), take the subgroup of order \(s\) as center stabilizer and the trivial stabilizers at the leaves. Use full fibers in (4.8), and full fibers over \([1,m]\) in every other block. Add just the labels \(0\) to \(S_{23}\) and \(N\) to \(S_{32}\). The masks absorb the required stabilizers.

In a closed color walk, the numbers of crossings out of and into the center agree. The sum of the nonnegative residues is at most \(qm+r<N\), since each extra unit on a return to the center uses at least two steps. A zero-residue return must therefore stay on the leaves and alternate the two residual labels. It needs \(2s>q\) steps. This proves freeness. The full period of the first pair is exactly the subgroup of order \(s\), since a proper nonempty consecutive interval has only one starting point. The signed matrix in group units is
\[
 \begin{pmatrix}
 -(t-1)s&xs&xs\\
 xs&1-ts&q-ts\\
 xs&q-ts&1-ts
 \end{pmatrix}.                                                \tag{4.12}
\]
The first pair is deficient at the center. The law proportional to \((2,1,1)\) on either side gives all loads zero for \(2t=q+1\) and all loads negative otherwise, directly from \(x\le t-1\) and \(q+1\le2s\).

One can place any number of tight layers above this example. Multiply the cyclic order by \(q+1\), embed all old sets and stabilizers by multiplication by \(q+1\), and add the entire fiber of residue one modulo \(q+1\) to each mask. Any walk using such an arc advances positively by at most \(q\) in the new quotient. Hence freeness persists, and (4.6) is equality entrywise. The new pair sum fills the fibers of residues one and two, with precisely the old pair sum embedded at zero. Its projected support \([0,2]\) has trivial period, so the full period is again the embedded old one. This proves the depth and boundary claims.

### 4.6. Cutoff three and nonpositive leaf interaction

**Theorem 4.3.** At \(q=3\) every Abelian three-orbit game with a mutual heavy star and both leaf entries nonpositive passes. In fact, given the star, the matrix obtained by capping both leaf entries at zero always passes. In particular all three-orbit Abelian actions **without a heavy triangle** pass at this cutoff, by the terminal component test.

*Proof.* We prove the capped assertion by induction on group order. Suppose the capped game fails. The center has positive mass in any strict witness. Dropping the leaf interaction and substituting the leaf inequalities shows that
\[
          \frac{E_{12}E_{21}}{d_2}+\frac{E_{13}E_{31}}{d_3}>d_1.
                                                                   \tag{4.13}
\]
The denominators are positive by P79 (4.2). Let the first term exceed \(d_1/2\), exchanging the leaves if necessary. Use \(P,H_0,s,G,N,R,B\) as in §4.1 for this pair, now with \(N=3m+t\), \(p=|R|=2m+1+v\), \(v\ge0\) by Kneser. Since \(R\) misses the negatives of the projected closed internal masks at both endpoints, those masks have at most \(m+t-1-v\) points each. Internal growth within \(H_0\) as in (4.3) and Kneser on \(R\) give
\[
 \min(d_1,d_2)/s\ge L=5-2t+3v,\qquad
                 (E_{12}+E_{21})/s\le L+1 .
\]
For \(L\ge3\), \((L+1)^2\le2L^2\) contradicts our choice by arithmetic-geometric means. Thus \(t=2,\ v=0\). In units of \(s\), put
\[
 a=E_{12}/s,\quad b=E_{21}/s,\quad c=E_{13}/s,\quad f=E_{31}/s,
 \qquad D_i=d_i/s .
\]
Both \(X=\bar S_{12},Y=\bar S_{21}\) have size \(m+1\) by Kneser. Thus \(0<a,b\le1,\ D_2\ge1,\ 1\le D_1<2\). It follows that \(|B|=m+1\), since a smaller size would give \(D_1\ge4\). The total number of holes of \(A_1\) over \(B\setminus\{0\}\), divided by \(s\), is \(\alpha\le(D_1-1)/3<1/3\). All those fibers are more than two-thirds full. The projected nonzero internal mask is free through three, by lifting two nonzero terms. We have
\[
  R=X+Y=G\setminus(-B),\qquad
  \min(c,f)>D_1-ab/D_2\ge 3\alpha+1-\min(a,b),                \tag{4.14}
\]
using (4.13) and \(D_3\ge\max(c,f)\).

**The inverse step at three.** We show that either \(G\) is cyclic with \(B=[0,m]\), or there is a cyclic quotient of order \(3u+1\), \(u\ge1\), in which \(B\) fills the nonzero fibers over \([1,u]\) and meets no other nonzero fiber. Its kernel then has size \(z=3m'+2\) with \(m=uz+m'\), by counting. For \(m=0\) the first case holds.

First record the tight case on a group of order \(3w+1\) with a three-free mask of size \(w\ge1\). Its closed mask \(F\) has \(|2F|=2w+1\) by disjointness from the negatives of the open mask and unique representation at zero. If every proper expansion has boundary at least \(w\), use the boundary observation in §4.2 with \(W=F\) for \(w\ge2\). The period alternative is impossible since a period order divides \(w\) and \(3w+1\). For \(w=1\) the step must generate. Otherwise the deficient subgroup calculation below gives a smaller tight quotient, so induction gives the claimed outer prefix.

Here is that calculation, valid at order \(3w+\eta\) for \(\eta=1,2\). If a proper expansion by \(F\) has boundary below \(w\), let its period have order \(h_0\). Write \(a_0\) for the open count there, \(v_0\) for the number of nonzero occupied fibers, and \(f_0\) for their total holes. As in §4.2, \(0\le f_0<a_0,\ 3a_0+1\le h_0\) and the nonzero image is three-free. Thus the quotient order is \(3v_0+\eta'\), \(\eta'\ge1\), with
\[
 \eta'h_0=\eta+3(a_0-f_0)\le h_0+1<2h_0 .
\]
Consequently \(\eta'=1,\ f_0=0,\ v_0>0\). This finishes the tight induction and handles any such boundary for \(B\).

Assume now that all proper expansions by \(B\) have boundary at least \(m\). The set \(X+B\) misses \(-Y\), so \(X\) has boundary \(m\) and exterior \(m+1\). Choose a smallest set \(U_0\) with this boundary and both size and exterior at least two. Translate to contain zero and put \(l=|U_0|\le m+1\). As in Lemma 1.1, translates intersecting in at least two points coincide, since their expanded union then has size at most \(2l+m-2\le N-2\). If \(l=2\), the pair argument of §4.2 gives a prefix or a nontrivial period of the open mask. The latter period must have order two since it divides \(m\) and \(3m+2\), giving a tight quotient as above. If \(U_0\) has a nontrivial period, intersecting translates always coincide, so \(U_0\) is a subgroup. Its order divides the boundary \(m\), hence divides two. Thus only the following possibility needs exclusion.

Suppose \(l\ge3\) and \(U_0\) has trivial period. It is Sidon in the sense that every nonzero difference occurs at most once. In \(J=\langle U_0\rangle\), every nonempty proper expansion by \(U_0\) has boundary at least \(l-1\). Indeed for a period of order \(k\) Kneser gives at least \((j-1)k\), with \(j\) cosets of that period meeting \(U_0\). Here \(j\ge2\) by generation. If \(k\ge l-1\) this suffices. Otherwise \(2(l-j)\le k-1\) by counting nonzero within-coset differences, so \((j-1)k\ge l-1\).

If \(J\) is proper, the total growth of \(B\) by \(U_0\) is \(l-1\). If all occupied \(J\)-cosets expand to full, then \(J+B=U_0+B\) is proper and \(J\) has boundary \(m+l-|J|<m\), since \(|J|\ge l(l-1)+1\). Otherwise exactly one occupied fiber expands to a proper subset, using all the growth. The others are full by generation. Then \(J+B\ne G\), since otherwise \(|B|>N/2\) from those full fibers and the one remaining nonempty fiber. The boundary of \(J\) forces that remaining fiber to be a singleton. Thus \(|J|\mid m\), impossible as \(|J|>2\).

If \(J=G\), take a smallest set \(V\) of boundary \(l-1\) for \(U_0\), with size and exterior at least two. The witness \(B\) gives \(v'=|V|\le m+1\). Distinct translates of \(V\) intersect in at most one point by the same argument, since \(2v'+l-1\le N\). Thus \(V\) is a subgroup up to translation or Sidon. If \(v'\le l\), the union of \(v'\) translates of \(U_0\) has size at least \(lv'-\binom{v'}2>l+v'-1\), impossible. If \(v'>l\), a subgroup would have boundary at least \(v'\) by generation. For a Sidon \(V\) use the reversed union bound \(lv'-\binom l2>l+v'-1\). This finishes the inverse step.

**Two useful interval facts.** In a cyclic group of order \(M\), if two nonempty sets sum into an interval of length \(L<M\), their sizes total at most \(L+1\). Indeed adding the complementary interval of length \(M-L\) to the negative of either summand misses the other, and successive unit expansions give the bound. If equality holds and \(M-L\ge2\), each summand is an interval by equality at the first expansion.

Write \(C=S_{13},T=S_{31}\). For any quotient in use call a fiber of either mask large if it contains more than \(\alpha s\) elements. A small occupied fiber is an occupied one which is not large. When a nonzero internal residue is full up to \(\alpha s\) holes, its negative cannot belong to the sum of a large fiber and any occupied opposite fiber, by intersection and the forbidden three-step return.

**Tight quotient.** Let \(Z=zs\) be the kernel order in \(\mathcal G\), and \(\lambda=\alpha/z<1/6\). The complement formula in (4.14) puts \(R\) over \([0,2u]\), full off zero. Thus \(X,Y\) project to intervals of size \(u+1\) by the interval facts and heaviness. For \(u=1\), two two-point sets in \(C_4\) summing to \([0,2]\) must be consecutive, since an opposite pair would make the sum periodic. Shift the two starts to zero. Both nonzero prefixes of \(X,Y\) are full. Indeed the sum of their zero fibers is the aperiodic residual part of \(R\), of size \(2m'+1\), and each such fiber has size at least \(m'+1\). Kneser forces equality. Hence every positive prefix fiber of each original mask has fewer than \(s/3\) holes.

By (4.14) both \(C,T\) have size greater than \((u+1/3+\lambda)Z\), so each has a large fiber. The large support of either plus the whole support of the other is in \([0,2u]\). If the support sizes are \(u+1+i,u+1+j\), with \(i,j\ge0\), the interval facts give at least \(i+j\) small occupied fibers in each. Thus
\[
 (i+j)(1-\lambda)<\min(i,j)+2/3-\lambda .
\]
This forces \(i=j=0\), since if \(i\ge1\) is the larger then \(i(1-\lambda)-j\lambda\ge1-2\lambda>2/3-\lambda\). There are no small occupied fibers. When \(u=1\) the possible opposite pairs must be identical parity to avoid residue three. Then orientation bounds the total size by \(2Z\), impossible. Thus both projected masks are intervals, again shifted to \([0,u]\).

Their pair sum is full over \([1,2u]\). Indeed each interior sum has two representations with distinct summands, and the total holes in both masks are less than \(4Z/3\). At the upper endpoint the two top fibers have combined size greater than \(Z\) because the zero fibers together have size at most \(Z\) by orientation. As in §4.3 all internal masks therefore lie over \([0,u]\). The two-spoke portions of either triangle fill \([1,2u]\) since a positive first-spoke fiber misses less than \(s/3\) and any other spoke fiber contains more than \(Z/3\). Thus the leaf masks lie over \([0,u]\) too. All stabilizers project trivially. Compress by (4.6), which remains valid with the two caps by monotonicity, contradicting induction.

**Cyclic bottom.** We have \(X+Y=[1,2m+1]\). Normalize \(X=[0,m],Y=[1,m+1]\) by the interval facts, or directly if \(m=0\). Suppose first \(m\ge1\). The large supports of \(C,T\) are nonempty since their sizes exceed \((m+2/3+\alpha)s\) by (4.14). Either large support plus the other full support lies in \([0,2m+1]\). With support sizes \(m+1+i,m+1+j\), the numbers of small occupied fibers are each at least \(i+j-1\), so
\[
              (i+j-1)(1-\alpha)<\min(i,j)+1/3-\alpha .
\]
If \(i\ge j\) and \(i\ge2\), the left side minus \(\min(i,j)\) is at least \(i(1-2\alpha)-(1-\alpha)\ge1-3\alpha>1/3-\alpha\). Hence \(i,j\le1\). In a support of size \(m+1+i\) the number of small fibers is at most \(i\), since \((i+1)(1-\alpha)>i+1/3-\alpha\). Each mask now has at least \(m+1\) large fibers.

Retain the fibers larger than \(s/3\) in each mask. At least \(m+1\) survive, since if a support of size \(m+2\) lost two, the total size would be at most \((m+2/3)s\). In a support of size \(m+1\), every fiber is more than two-thirds full. When both supports have size \(m+2\), each has a small fiber by the lower bound \(i+j-1\), so after its removal all remaining fibers are more than two-thirds full by (4.14). Thus in all cases any two retained fibers from opposite masks sum onto their full sum fiber. In particular the retained sum avoids zero, and lies in \([1,2m+1]\). By the interval facts both retained supports have exactly \(m+1\) residues, shifted to \([0,m],[1,m+1]\) respectively. Any exceptional fiber is immediately before its interval, since adding the opposite retained support stays in \([0,2m+1]\). A triangle using a retained fiber and a first-spoke fiber also fills the corresponding sum fiber, since the latter misses less than \(s/3\).

For \(m=0\), put \(\beta=(1-\min(a,b))/3<1/3\). If \(C\) has both parity fibers larger than \(\beta s\), the mask \(S_{32}\) is empty by the triangle using \(S_{21}\). Then the \(3,2\) entry after center elimination in units of \(s\) is at most \(-2+af/D_1<0\), since \(c+f\le2\) by orientation. The diagonal is nonpositive by pair passage, precluding strict failure. Exchange the roles for \(T\). Otherwise by (4.14) each has one fiber larger than \(2s/3\). These must be opposite by orientation, giving the same retained intervals and possible exceptions.

We now have (4.8) for the retained parts, so all internal and leaf masks project into \([0,m]\) by completing with the retained sums. In particular \(L_3\le H_0\), since its period fixes the retained interval distinguished by the fiber size threshold \(s/3\). If \(bc>D_1\), the exceptional fiber of \(C\) over \(-1\) has size at least \((c-1)s/3>(1-b)s/3\). Its sum with the residue-one fiber of \(S_{21}\) fills the zero fiber. Hence \(S_{32}\) has no zero residue. Also \(c+f\le2\) by pairing each exceptional fiber with the opposite endpoint fiber via orientation, so \(f<1\). The eliminated \(3,2\) entry is at most \(-2+af/D_1<0\), impossible. The case \(af>D_1\) is symmetric. Otherwise both off-diagonal corrections are at most one in units of \(s\), as are the diagonal corrections since \(ab,cf\le1\). Thus (4.11) applies with \(t=2\) even with the caps, giving the final contradiction. \(\square\)

The examples of §4.5 also work for \(q=3,t=2\), unchanged. In particular both residual leaf masks can be nonempty at equality.

### 4.7. Heavy triangles at three with progression images

**Theorem 4.4.** At \(q=3\), take a heavy triangle and the full period of its sum, of order \(s\). If both orientations are heavy take the orientation of larger period order, either at a tie. Suppose the three masks project to intervals in one cyclic coordinate of the quotient by this period. Then the game passes, allowing arbitrary fiber contents and arbitrary reverse masks.

*Proof.* The three heavy images and Kneser force quotient order \(N=3m+2\), all three image sizes \(m+1\), and triangle sum the complement of zero in the quotient. Indeed if \(N=3m+t,\ 0\le t\le2\), the projected sum has size at least \(3m+1\) and at most \(N-1\). In units of \(s\) write the game as
\[
 \begin{pmatrix}
 -d&a&C\\ A&-e&b\\ c&B&-f
 \end{pmatrix},\qquad 0<a,b,c\le1.                              \tag{4.15}
\]
If both orientations are heavy, applying the same calculation to the other one gives \(A,B,C\le1\) by the choice of \(s\). A forward mask of excess \(a\) has total holes \(\lambda s\) over its interval, where \(\lambda=(1-a)/3<1/3\). Every endpoint stabilizer lies in the period by invariance of the triangle sum. Use normalized fiber sizes, dividing by \(s\).

**Local bound.** Consider the reverse mask of excess \(A\) and an internal mask at either endpoint of \(a\), writing \(d'\) for its normalized deficit. If \(d'<1\), then \(A\le-2a\). If \(A>0\) and \(d'<2\), the projected closed internal mask must be a prefix \([0,m]\) or its negative. The same prefix conclusion holds if \(A>0,\ a>1/2,\ d'<3\).

To see this let \(J\) be the support of the nonzero internal fibers and \(T\) the support of the reverse mask. The total internal mass on \(J\) exceeds \(m-\delta\) when \(d'<1+3\delta\), by internal growth in the period. Use \(\delta=0,1/3,2/3\) for the three assertions respectively. Star a support to retain fibers of mass greater than \(\lambda\). Then \(T^*+(J\cup\{0\})\) and \(T+J^*\) lie in the interval of length \(2m+1\) complementary to the negative forward mask. This follows by lifting, using the opposite-pair exclusion for the adjoined zero.

Suppose \(|J|=m+1+i,\ i\ge0\). We may suppose \(|T|=m+1+j,\ j\ge0\), as otherwise \(A\le-2\). If \(T^*\) is empty, the reverse mass is at most \(N\lambda\le m+2\lambda\), giving \(A\le-2a\). Otherwise the interval facts give \(|J|\le2m\) and at least \(i+j+1\) small occupied fibers in \(T\). Also \(J^*\ne\varnothing\). Indeed \(m\ge1\), and \(2m\lambda\le m-\delta\) in each of the cases (in the third use \(\lambda<1/6\)). Thus at least \(i+j\) fibers in \(J\) are small. Consequently
\[
 j<\frac{1+\delta+i\lambda}{1-\lambda},\qquad
     \frac{|\text{reverse mask}|}{s}\le m-i+(1+i+j)\lambda .   \tag{4.16}
\]
For \(\delta\le1/3\) the first bound gives \(j<2+i/2\), hence the second is at most \(m+2\lambda\), as required. For \(\delta=2/3,\ \lambda<1/6\) we have \(j<2+i/5\), again giving a reverse mass below \(m+2/3\).

For the two prefix conclusions this leaves \(|J|=m\). Every fiber there has mass greater than \(1-\delta>\lambda\). If \(m>0\), the interval facts applied to \(T+J\) give \(|T|\le m+2\), also true for \(m=0\). Thus \(|T^*|\ge m+1\), since \(m+2\lambda<m+2/3\). Equality follows from \(T^*+(J\cup\{0\})\). For \(m\ge1\) both summands are intervals by §4.6, and zero is an endpoint of the second as the total holes on \(J\) are less than one, excluding opposite nonzero residues. For \(m=0\) the conclusion is immediate.

When the prefix is positive and the forward interval starts at \(w\), \(T\) lies in \(-w+[0,m+1]\) by \(T+J\), including trivially \(m=0\). Its first fiber has mass at most \(\lambda\) by orientation. The other \(m+1\) fibers therefore each have mass at least
\[
                              (1+a+A)/3 .                      \tag{4.17}
\]
These last two facts also hold for a nonheavy reverse whenever the nonzero internal prefix fibers each exceed \(\lambda\). A heavy reverse makes the pair sum full over \([1,2m+1]\), since (4.17) exceeds \(\lambda\). We can choose the sign of the coordinate to make a given prefix positive. The three forward starts then sum to one modulo \(N\) since the triangle sum is the complement of zero.

**Game argument.** Suppose there is a positive strict witness \(z\), perturbing if necessary. If two deficits are below one, all three reverse entries are at most minus twice their corresponding forward entries. Multiplying the three strict row inequalities after dropping diagonal losses is impossible. If just \(d<1\), we have \(az_2>2cz_3\), \(bz_3>2az_1+ez_2\), and \(fz_3<cz_1+Bz_2\). Since \(B\le e\) by P79 (4.2) and \(b\le f\), the last two require \(c>2a\), contradicting the first two. Thus all deficits are at least one, and some reverse must be heavy by the row sums.

If only \(A>0\), dropping \(B,C\) gives \(de<a(A+bc/f)\le\min(d,e)+1\), forcing \(d,e<2\). The two endpoints therefore have prefixes. Make the first positive. The second is positive too by the full pair sum, and at both endpoints the nonzero internal fibers are more than two-thirds full. Thus (4.17) applies on every reverse. We need \(B>-ac/d\) by combining rows 1 and 3 with coefficients \(c,d\), and \(C>-ab/e\) by combining rows 1 and 2 with coefficients \(e,a\). In particular \(B,C>-1\), so every final fiber in (4.17) is present. Their residues sum to \(3(m+1)-1=N\) modulo \(N\). The first two fiber masses must sum to at most one to avoid a return. Thus \(a+A+b+B\le1\), whence \(A+b<1\) since \(B>-ac/d\ge-a\), contradicting the bound on \(de\).

If exactly two reverses are heavy take \(A,C>0\). Dropping \(B\) gives
\[
 d<aA/e+Cc/f+abc/(ef)\le a+c+ac .
\]
Thus either \(d<2\), or \(d<3\) with \(a,c>1/2\). In either case the center has a prefix by the local bound. Moreover \(a+A+c+C>1\) by \(d\ge1\) and the displayed inequality. If all reverses are heavy, some deficit is below two by the row sums. Take that vertex as center. If every vertex below two has incident total \(a+A+c+C\le1\) in its own ordering, all row sums are nonpositive. So we can again take a center with a prefix and incident total greater than one.

Make its prefix positive and shift the starts for \(a,c\) to \(0,1\), respectively. The forward start for \(b\) is then zero. The reverse masks of excess \(A,C\) fill their sum over \([1,2m+1]\) by (4.17), since the lower bounds on the main fibers sum to more than one. Hence the mask of excess \(B\) is confined to \([0,m]\). Orientation against the forward mask of excess \(b\) gives \(B\le-1-b\). This already contradicts three heavy reverses. For exactly two, the entry after eliminating the center is \(B+ca/d<0\), and the corresponding diagonal is nonpositive by pair passage. This excludes strict failure. \(\square\)

### 4.8. Inverse theorem for the remaining heavy triangle

**Lemma 4.5.** Let \(X,Y,Z\) be the forward images in the triangle-period quotient in §4.7, a group \(G\) of order \(3m+2\). They have size \(m+1\) each and \(X+Y+Z=G\setminus\{0\}\). Either the progression hypothesis of Theorem 4.4 holds, or there is a cyclic quotient of order \(3u+1\), \(u\ge1\), with kernel order \(z=3m'+2>1\), where \(m=uz+m'\). After shifts with zero total, all three images have support \([0,u]\), fill every nonzero occupied fiber and have \(m'+1\) points in the zero fiber. The three residual sets sum to the kernel minus zero.

*Proof.* For \(m=0\) the assertion is immediate. Choose a subgroup \(K\) maximal by inclusion among those satisfying
\[
                  X+K\ne G,\qquad |X+K|-|K|\le m .
\]
The trivial subgroup is allowed. Write \(z=|K|,\ M=|G/K|=3u+t\) with \(t=1,2\), and \(X',Y',Z'\) for the projected sets. Counting gives \(|X'|=u+1\). Every nonempty set with proper expansion by \(X'\) has boundary at least \(u\), and every nontrivial subgroup with proper expansion has boundary strictly larger. Indeed a subgroup violating the latter claim would lift to a larger admissible subgroup, and a smaller boundary gives one by Kneser.

We record the consequence of the atom argument in §4.6 used twice below. If \(X'\) has an expansion witness of boundary \(u\) with size and exterior at least two, then \(X'\) is an interval in a cyclic generator coordinate. Choose a smallest such witness of size \(l\). Negating the exterior gives another witness, since its expansion misses the negatives of the original set and the boundary lower bound binds. Thus \(2l+u\le M\). For \(l\ge3\) the Sidon argument of §4.6 applies with \(X'\) in place of \(B\). Indeed intersecting translates with at least two common points coincide, the subgroup option is excluded by maximality, and in the proper generated subgroup case the conclusion of that argument is a subgroup with boundary at most \(u\), also excluded. In the generating case the second minimal witness has size at most \(u+1\), since \(X'\) itself is eligible. Its intersection estimate still holds as \(2(u+1)+l-1\le M\) (use \(l\le u\) for \(t=1\), \(l\le u+1\) for \(t=2\)). The two union counts give the same contradiction. For \(l=2\) a nonzero shift gains one point on \(X'\). There is one partial run along the shift cycles, all other cycles full or empty. A proper shift subgroup would have boundary at most \(u\) with proper expansion, since its order is at most \(M/2\) and \(u<M/2\). This proves the observation. For \(u=1\) even without a witness the two points of \(X'\) differ by a generator, by the same subgroup test.

If \(z=1\), use \(Y\) as witness since \(X+Y\) misses \(-Z\). The interval facts of §4.6 finish the claim. Suppose \(z>1\). Put
\[
 |Y'|=u+1+i,\quad |Z'|=u+1+j,\qquad
 \lambda=\frac{(3-t)z-1}{3z},\qquad i,j\ge0 .
\]
Measure fiber sizes in units of \(z\). The total holes on the three supports are respectively \(\lambda,\lambda+i,\lambda+j\).

Join \(y\in Y'\) to \(w\in Z'\) if \(x=-y-w\in X'\). This bipartite graph is nonempty since the projection of \(G\setminus\{0\}\) contains zero. On any edge, the two fiber masses sum to at most one and each is at most the holes at \(x\), by exclusion of a zero sum. Both supports have size at most \(2u+t\). Indeed if the first were larger, each vertex of the second would have two neighbors by intersection with \(-w-X'\). They give different \(x\)'s, so its fiber mass would be at most \(\lambda/2<1/3\), although the average over the entire quotient exceeds \(1/3\). Exchange sides as needed.

An independent set therefore has size at most \(2u+t\), also when meeting both sides by expanding its first side by \(X'\) and using the boundary lower bound. Hence there is a matching of size at least
\[
                         L=2-t+i+j .
\]
Indeed in a maximum matching start from unmatched left vertices and follow alternating paths, using unmatched edges forward and matched ones backward. No unmatched right vertex is reached. The unreached left and reached right vertices cover all edges with one vertex per matching edge, so their complement gives the assertion.


For \(t=2\), \(\lambda<1/3\). Every matched edge uses at least \(2-2\lambda\) holes against a total \(L+2\lambda\), so \(L<2\). Then at least one side has no extra support points and every fiber there has mass at least \(1-\lambda>\lambda\), impossible on any edge.

Thus \(t=1\) and \(u\ge1\). A matching of size \(L\) uses at least \(L\) holes against \(L+2\lambda-1\). Every unmatched fiber has mass at least \(2-2\lambda>\lambda\), so it is isolated. The masses on each matched edge sum to at least \(2-2\lambda>\lambda\). Its corresponding \(x\) has more than \(\lambda/2\) holes, hence is the same \(x_*\) on all matched edges. An additional edge from a matched left vertex would require another \(x\), with holes at least that left mass, while \(x_*\) has holes at least its original partner's mass. This exceeds the available \(\lambda\). The graph is exactly the matching.

Consequently \(Y'+Z'\) misses all negatives of \(X'\) except \(-x_*\), so \(|Y'|+|Z'|\le M\), giving \(i+j\le u-1\). Counting inside and outside \(-Z'\) gives
\[
 |X'+Y'|=M-|Z'|+L=|Y'|+u
\]
since the matched right vertices are exactly the hits there, and the expression already equals the boundary lower bound for this proper expansion. Likewise \(|X'+Z'|=|Z'|+u\). For \(u\ge2\) at least one exterior has size at least two, since \(\min(i,j)\le u-2\). Thus the observation gives an interval \(X'\), also for \(u=1\). Both proper expansions force intervals \(Y',Z'\) by successive unit growth. A sum of two intervals of sizes at least two with proper sum has unique representations only at its ends, which use different points of \(X'\). All hits in \(-Z'\) have unique representations with the same \(x_*\), since the graph is a matching. Thus \(L=1,\ i=j=0\).

Reverse the coordinate if necessary to make the unique hit the initial endpoint. Shifting the three exceptional residues to zero gives supports \([0,u]\) throughout, since \(-Z'\) consists of that endpoint and the entire exterior of \(X'+Y'\). Such shifts have zero total and lift by changing origins. Only the three zero residues contribute to the sum in \(K\). Their sets sum to \(K\setminus\{0\}\), an aperiodic set. Each has at least \((z+1)/3=m'+1\) points. Kneser forces equality throughout, proving fullness of all the other fibers. In the original group, restricting to the preimage of \(K\) consequently gives triangle sum equal to that preimage minus the original period subgroup. Indeed the original full triangle sum omitted exactly the period subgroup and only the three zero residues can contribute here. The restricted sum thus has the same full period, of order \(s\). \(\square\)

### 4.9. Descending at a heavy triangle

**Theorem 4.6.** At cutoff three every three-orbit action of a finite Abelian group passes.

**Proof.** By §4.6 and the terminal component test we need only a heavy triangle. Use (4.15) and the notation of §4.7. All entries and deficits here are in units of the period order \(s\) of the forward triangle sum. Initially make no comparison with the period of the reverse orientation. We first prove the local implication
\[
    d'<1\quad\Longrightarrow\quad A\le-2a                      \tag{4.20a}
\]
at either endpoint of a forward edge of excess \(a\) and reverse excess \(A\), for **every** such triangle. We argue by induction on group order. The progression case is the local bound of §4.7, which uses only that forward edge, its reverse and the internal mask there.

By §4.8 we can otherwise take a cyclic quotient of order \(3u+1\), \(u\ge1\), with kernel of size \(Z=zs\), \(z\ge2\). In this coordinate each forward support is \([0,u]\). Before the holes in the original masks, the nonzero prefix fibers are full and the zero fiber has size \((z+1)s/3\). Measure fiber masses in units of \(Z\). The total holes for the edge of excess \(a\) are \(\lambda=(1-a)/(3z)<1/6\), so each nonzero fiber has mass at least \(1-\lambda\) and the zero fiber at least \((z+a)/(3z)\).

**Local calculation at the quotient.** Assume
\[
   d'<3,\qquad d'<z+a,\qquad A>-2a.                            \tag{4.20b}
\]
In particular these hypotheses hold at a violation of (4.20a). Put \(\delta=d'/(3z)<1/2\). The internal mask at the endpoint has mass at least \(u-\delta\) outside the kernel by internal growth in the kernel. The reverse mask has total mass \(u+1/3+A/(3z)>u+2\lambda\), since \(z\ge2\). Let \(J\) be the support of the nonzero internal fibers, \(T\) the support of the reverse fibers, and use a star for fibers of mass greater than \(\lambda\). From the nonzero forward fibers, orientation and the forbidden three-step return give
\[
       T^*+(J\cup\{0\})\subseteq[0,2u],\qquad
                   T+J^*\subseteq[0,2u].                       \tag{4.20c}
\]
Indeed a starred fiber and a nonzero forward fiber already fill their sum fiber. Both starred supports are nonempty, since \(3u\lambda<u-\delta\) and \((3u+1)\lambda<u+2\lambda\).

Write \(|J|=u+j,\ |T|=u+1+k\) with \(j,k\ge0\). If \(j\ge1\), (4.20c) and the interval size bound of §4.6 force at least \(j+k\) unstarred fibers in \(T\) and \(j+k-1\) in \(J\). Thus
\[
 u-\delta\le u+1-k+(j+k-1)\lambda,\qquad
 u+2\lambda<u+1-j+(j+k)\lambda .
\]
The first implies \(k\le j\), because \(k\ge j+1\) would give \(1-k+(j+k-1)\lambda\le-j+2j\lambda<-1/2\). The second is now impossible by \(\lambda<1/6\). Consequently \(|J|=u\), all its fibers have mass at least \(1-\delta>1/2\), and \(J^*=J\). We obtain \(|T|\le u+2\) and \(|T^*|=u+1\), using the total mass bound and (4.20c).

Equality in the first interval comparison forces \(J\cup\{0\}\) to be \([0,u]\) or \([-u,0]\). Indeed for \(u\ge2\) use the interval equality of §4.6. Opposite nonzero internal residues are forbidden by the fiber masses, so zero is an endpoint. For \(u=1\) the order-two residue is similarly impossible. The negative prefix would give \(T^*=[u,2u]\) by (4.20c). But the zero forward fiber and the internal fiber at \(-u\) have masses totaling more than one by \(d'<z+a\), forbidding the reverse residue \(u\). Hence \(J=[1,u]\). The forward and internal masks together then fill all fibers over \([1,2u]\), using the same mass comparison at residue one. In particular \(T\subseteq[0,u]\). This last confinement holds for **every** reverse incident with this endpoint whose corresponding forward excess \(a'\) has \(d'<z+a'\), without a lower bound on that reverse.

Restricting to the kernel orbits of the shifted basepoints preserves freeness. All stabilizers lie in the kernel by invariance of the original triangle sum. The forward triangle sum in the restriction is exactly the old sum intersected with the kernel, because three residues in \([0,u]\) can sum to zero only when all are zero. It is the kernel minus the original period subgroup, so its period still has order \(s\). In the same units, any mask confined to \([0,u]\) has restricted signed entry **at least** its old one by (4.6), since at most \(uZ\) elements are lost. Thus a violation of (4.20a) would persist, with the forward triangle still heavy, the deficit no larger and both entries no smaller. This contradicts induction and proves the local implication.

**Game descent.** Now induct on group order for passage, choosing the orientation of larger period if both are heavy, as in §4.7. The progression case is settled there. For the other case suppose there is a positive strict witness. The game argument of §4.7 using (4.20a) gives all three deficits at least one and some heavy reverse.

With just one heavy reverse, say \(A\), both its endpoint deficits are below two by the same inequality \(de<\min(d,e)+1\). The local calculation therefore gives the positive internal prefix at both ends and confines all reverse masks. Also \(B,C>-1\) by the row combinations of §4.7. Thus each confined reverse has mass greater than \(u+1/3-1/(3z)\ge u+1/6\), so each of its \(u+1\) fibers exceeds \(1/6\). Adding the nonzero forward fibers of mass greater than \(5/6\) fills \([1,2u]\) on each pair. Hence every internal mask is also confined to \([0,u]\).

With exactly two heavy reverses, label them \(A,C\). As in §4.7,
\[
                    d<a+c+ac\le\min(3,z+a,z+c).
\]
With three heavy reverses, all six entries are at most one, so at a largest coordinate of the strict witness the corresponding deficit is below two. Take this as the center. In either case (4.20b) gives the positive internal prefix there and confines both incident reverses.

For a confined heavy reverse of excess \(A\), orientation limits its zero fiber to mass at most \((2z-a)/(3z)<2/3\). Its total mass exceeds \(u+1/3\), so its zero fiber exceeds \(1/3\) and each positive prefix fiber exceeds \(2/3\). Therefore the mutual pair sum fills \([1,2u]\), forcing both endpoint internal masks into \([0,u]\). Likewise the two confined heavy reverses fill this interval on addition, forcing the remaining reverse into \([0,u]\) by the reverse triangle.

Thus in all cases every mask is confined. Applying (4.6) to the entire game preserves strict failure on a smaller group, a contradiction. The induction for passage allows the chosen orientation to change at the next step. \(\square\)

## 5. A directed heavy triangle in an Abelian action

**Theorem 5.1.** For \(q\ge6\), on three orbits of any finite Abelian group, choose a heavy directed triangle. Keep the three forward entries and replace each reverse entry by its minimum with zero. This signed game passes. In particular all actions **without a mutual heavy pair** pass in this range.

Here we need the capped version because a nonheavy direction can become heavy after passing to a kernel. No conclusion about the uncapped game follows by monotonicity in the opposite direction.

**Proof.** Induct on group order. A nonstrong heavy graph is handled by the terminal test and P71. Use group units as in (4.1). Let \(T\) be the forward triangle sum, \(H_0\) its full period, \(s=|H_0|\) and
\[
       N=n/s=qm+t,\qquad |T|/s=3m+c,\qquad q=3r+e,
       \qquad 0\le e\le2 .                                    \tag{5.1}
\]
All stabilizers lie in \(H_0\). Kneser gives \(c\ge1\), and the forward masks meet \(m+1+v_j\) fibers each with \(\sum v_j\le c-1\). Their excesses divided by \(s\) are at most \(x+qv_j\), \(x=q-t\). Multiplying the strict inequalities after dropping reverse terms shows that it suffices to bound their product by \(\prod_i(d_i/s)\).

### 5.1. Counting the last internal steps

The union of one through \(r\) copies of \(T\) has size at least \(rs(3m+c)\) by P79 (2.2) on the set with a pause. Its first \(e\) expansions by \(F_i\) still miss the zero fiber. If \(rc>t-1\), we must have \(e>0\), and some increment is at most \((m-J)s\), where \(J=\lceil(rc+1-t)/e\rceil\). By P79 (2.5) for cost three and Theorem 2.1 there,
\[
                        d_i/s\ge r(c+3J).                       \tag{5.2}
\]
This is at least the mean upper bound \(q(c+2)/3-t\). Indeed subtract it and use \(t\ge rc+1-eJ\) to get at least \((r-e/3)c+1-2q/3+(3r-e)J\ge 2r+1-2e\).

If \(rc\le t-1\), then \(c\le3\). P79 (2.4) gives \(d_i/s\ge rc\) unless \(c=1,t=q-1\), since \(t-1-c<q-3\) otherwise. At \(c=1\) this suffices if \(q-r\le t<q-1\).

At \(c=2\), the forward product in these units is at most
\[
              x^2(x+q)\le (r+1)^2(4r+3).
\]
For \(r\ge4\) this is less than \((2r)^3\), by division by \(r^3\) and testing at four. When \(x\le r\) even \(r^2(4r+2)\) suffices. Thus the only outstanding cases have \((q,t)=(8,5),(11,7)\) and forward image sizes \(m+2,m+1,m+1\), since without the extra point the product is at most \((r+1)^3\). At \(c=3\), necessarily \(e=2,t=q-1\), and the product is at most \((q+1)^2\le(3r)^3\) for \(r\ge2\), since \(q+1=3r+3\).

**Excluding a large reverse in the two outstanding cases.** In each case \(q=3r+2,\ t=rc+1\). Work in \(G=\mathcal G/H_0\). Write \(X,Y,Z\) for the three forward images in any order with \(|X|=m+2,\ |Y|=m+1\). Put \(R=X+Y+Z\). The aperiodicity of \(R\) and its exact size give \(|X+Y|=2m+2\), by Kneser on both additions. Let \(D\) be the reverse image opposite \(X\). We claim \(|D|\le m\).

Assume \(|D|\ge m+1\), put \(P=X+D\) and \(W=\bigcup_{j=1}^r jR\). Then \(|W|\ge r(3m+c)\), and \(P\) misses \(-W\) since a triangle is compulsory and fills its \(H_0\)-fibers. Choose a subgroup \(K\) maximal by inclusion with \((P+K)\cap(-W)=\varnothing\). Use primes for images modulo \(K\). Both \(P'\) and \(W'\) are aperiodic, since a period of either could be pulled back to enlarge \(K\). In particular \(R'\) is aperiodic. Write
\[
 k=|K|,\qquad m=kv+u,\quad 0\le u<k,\qquad M=N/k .
\]
By Kneser and disjointness,
\[
          (2v+1)k\le (|X'|+|D'|-1)k\le |P+K|\le 2m+1 .
\]
Thus \(|X'|=|D'|=v+1\), \(2u+1\ge k\) and \(u\le k-2\) by \(|X|=m+2\). In particular \(K\) is nontrivial. Every occupied \(X\)-fiber has at least \(u+2>k/2\) points. Thus so does every occupied \(R\)-fiber. The set \(R'\) is free through \(r\), since a projected return of length at least two lifts, and a zero residue could be used twice as \(r\ge2\). Also \(|Y'|,|Z'|\ge v+2\). Otherwise the smaller support has all its fibers of size at least \(u+1\), so addition with \(X\) makes \(R\) periodic.

It follows that
\[
 qv+q-1\ \ge\ M\ \ge\ |W'|+|P'|\ \ge\ r|R'|+2v+1
                \ \ge\ r(3v+3)+2v+1=qv+q-1 .
\]
The first inequality uses \(qu+t<qk\), and the last uses aperiodicity of \(R'\). Thus \(|Y'|=v+2,\ |X'+Y'|=2v+2\) by equality in Kneser. Put \(a=k-u\ge2\). The equality for \(M\) gives \(k=qa-t\ge q(a-1)+1\). Over their supports the total numbers of holes in \(X,Y,X+Y\) are respectively
\[
                          a-2,\qquad k+a-1,\qquad 2a-2 .
\]
At most one occupied \(Y\)-fiber can have size at most \(a-2\), since \(2(k-a+2)>k+a-1\). All other fibers add onto whole fibers with any occupied \(X\)-fiber. A single small fiber can leave at most \(a-2\) holes in total, by taking one translate of \(X\) and observing that distinct sum residues using this fiber use distinct \(X\)-residues. This contradicts the last hole count, proving the claim.

Thus the reverse excess in units of \(s\) is at most \(-t\). Write the forward cycle as \(0\to1\to2\to0\), starting with \(X\), and the last two excesses as \(b,b'\). The last two strict row inequalities of the capped game would imply \(bb'>t rc\) by substitution, taking a positive witness. Yet \(bb'\le (r+1)^2<t rc\) in both cases. This finishes the cases \(c\ge2\).

It remains to consider \(c=1\) with
\[
      r+1\le t\le q-r-1\quad\text{or}\quad t=q-1 .
\]
Assume some \(d_i<xs\), as otherwise the forward product test applies. In particular each forward mask meets exactly \(m+1\) fibers in (5.1).

### 5.2. A second period

Let \(K\) be the period of \(T+(q-3)F_i\), \(k=|K|/s\), \(n/|K|=qm'+t'\) with the usual remainder. In the quotient by \(K\), write \(C\) for the image of \(T\) and \(B\) for the nonzero part of the image of \(F_i\). The full sum is aperiodic in this quotient and misses zero. Therefore by Kneser
\[
           qm'+t'-1\ge |C|+(q-3)|B|,\qquad |C|\ge3m'+1.       \tag{5.3}
\]
In particular \(|B|\le m'+1\), with equality possible only at \(t'=q-1\). Call the number of missing elements of \(A_i\) over the nonzero occupied fibers \(f\). Internal growth in \(K\) gives
\[
              d_i\ge (q(m'-|B|)+t'-1)ks+qf.                   \tag{5.4}
\]
If \(|B|=m'+1\), some occupied fiber has at most half its points. Otherwise \(B\) would be free through \(q\) by lifting two terms, contradicting single-orbit growth. Hence \(d_i\ge(q/2-2)ks\). This suffices if \(t=q-1\) or \(k\ge3\), since \(3(q/2-2)\ge q-r-1\) for \(q\ge6\). At \(k=2\) the remainder is \(t=q-2\), outside the range under consideration. With \(k=1\) this branch already has \(t=q-1\).

Thus \(|B|=m'\) by (5.4), \(t'\ge2\) by (5.3), and
\[
      k(t'-1)<q-t,\qquad kt'=qu+t,\qquad m=km'+u .             \tag{5.5}
\]
Here \(u\ge0\). If \(u\ge1\) then \(k>2t\), whereas \(k<q-t\le2t\). Thus \(u=0\), and the case \(t=q-1\) is impossible. Also \(f<s\). Each occupied nonzero fiber misses fewer than half its points. For \(k=1\) use \(f<(q-2t+1)s/q\), and otherwise use \(f<s\). The set \(B\) is free through \(q\), and a mixed return with a \(C\)-letter and a nonzero \(B\)-letter is impossible through cost \(q\), since each occupied \(C\)-fiber contains at least \(s\) representatives and \(f<s\).

We claim \(A_i\cap K\subseteq H_0\). Otherwise \(k\ge2\), so \(t'\le r\), and the images of these internal labels in \(K/H_0\) generate a subgroup of order \(d\ge2\). A point of \(C\) in a subgroup of order \(z\) with \(kz\le t\) is impossible. Indeed in the lift of order \(w=kz\) modulo \(H_0\), some positive multiple of a representative of the point, with multiplier at most \(w/d\), belongs to the generated subgroup. Complete it using at most \(d-1\) internal steps by a shortest path. The cost is at most \(3w/d+d-1\), which by convexity is at most \(\max(3w/2+1,w+2)\). If \(w\) is odd take \(d\ge3\) and use just \(w+2\). For even \(w\) use \(w\le2r-2\) if \(e=0\), \(w\le2r\) otherwise. In all cases the cost is at most \(q\). The return lifts because of the full \(H_0\)-fibers of \(T\).

But the small-defect lemma of P79 §4.2 applied to \(B\) forces such a point. At a tight prefix quotient of order \(qv+1\), completing with one through \(q-3\) prefix steps confines \(C\) to \([0,3v]\). In the kernel at least three times the remaining degree plus one points remain by (5.3). Iterate. At an empty bottom the subgroup order is \(t'\). At a nonempty bottom of cyclic order \(qv+c_0\) with kernel order \(z\), \(zc_0=t'\), completion gives the range \([0,3v+c_0-1]\). For a residue \(3v+a\), \(1\le a<c_0\), take \(j=\lceil c_0/a\rceil\). Then
\[
              1\le qv+c_0-j(3v+a)\le(q-3j)v .
\]
Indeed \(q\ge3c_0+1\) since \(kt'=t\le q-r-1\) and \(k\ge2\), and \(j\le c_0-a+1\). The resulting forbidden mixed return uses a positive number of prefix steps. Thus the required count forces a point in the kernel with \(kz\le t\), proving the claim.

It follows that the nonzero image \(B_0\) of \(F_i\) modulo \(H_0\) has exactly \(m=km'\) points. All nonzero occupied \(K\)-fibers meet every constituent \(H_0\)-fiber since \(f<s\). Now
\[
 d_i\ge(t-1)s+qf,\qquad r+1\le t\le\lfloor q/2\rfloor .         \tag{5.6}
\]
The upper bound follows from \(d_i<xs\). All occupied nonzero \(H_0\)-fibers are more than half full since \(f<(q-2t+1)s/q\), so \(B_0\) is free through \(q\).

### 5.3. The triangle forces the reverse directions

Use the P79 small-defect lemma on \(B_0\). It also holds at even \(q\) and remainder \(q/2\). In its proof the doubling argument needs only remainder minus one strictly below \(\lfloor q/2\rfloor\). The deficient-subgroup step uses remainder smaller than the subgroup order (at least \(q+1\)) and remainder minus one below \(q\). The two-point and exterior arguments are unchanged, and every induction remainder is either one or at most the original remainder.

At any tight outer quotient of order \(qu+1\), the projected triangle sum lies in \([0,3u]\) by completion with \(F_i\). Each forward image has at least \(u+1\) points by heaviness. They are intervals of length \(u+1\), with starts summing to zero, by taking linear spans as in §4.2 (\(6u<qu+1\)). Shift origins to set all starts to zero. Every projected triangle residue is now available. To test an internal letter at any color, use a triangle and up to \(q-4\) internal steps at \(i\). Their residues cover \([0,(q-1)u]\), and every positive residue lifts to a full fiber. Indeed it can use at least one positive prefix step, whose fiber is full modulo \(H_0\) in this layer, and \(T\) fills each occupied \(H_0\)-fiber. Thus internal labels project into \([0,u]\). Replacing the letter by a pair and using \(q-5\) internal steps gives pair residues in \([0,2u]\), hence every reverse mask lies over \([0,u]\). Stabilizers project trivially by the forward intervals. Restrict to the kernel as in (4.6). The forward triangle remains heavy, and the domination persists after capping reverse entries at zero. Induction proves the result in this case.

If the small-defect bottom has nonempty prefix and kernel order \(z>1\) with \(zc_0=t\), the case \(c_0=1\) was just treated. Otherwise \(c_0\le q/4\) and the bottom completion calculation of §5.2 applies. It forces a triangle point in the kernel, impossible by repeating it at cost at most \(3z\le3t/2\le q\).

At a cyclic bottom of order \(N=qm+t\), \(m>0\), we have \(B_0=[1,m]\). Denote the triangle image by \(R\). Then \(R\subseteq[1,3m+t-1]\). For \(3m+a\) with \(2\le a<t\) take \(j=\lceil t/a\rceil\). Except when \((q,t,a)=(6,3,2)\), one has \(3j+a-1\le q\). Indeed \(a+2+3(t-1)/a\) bounds the left side, is convex in \(a\), and at the endpoints is at most \(2t\) for \(t\ge5\). At \(t=3,4\) the respective maxima are seven and eight. Hence \(0\le N-j(3m+a)\le(q-3j)m\), impossible by completion.

At \(q=6,t=3\) the enclosing interval \([1,3m+2]\) has span strictly less than \(N/2\). Thus the three summands can be read in integer coordinates with additive spans. To see this, fix one tuple and lift its sum to the interval. Changes of each coordinate have unique signed differences of magnitude less than \(N/2\), independent of the other entries. Add those differences successively. The integer sumset has the minimum size \(3m+1\) for three sets of size \(m+1\). Hence the summands are progressions of common step. Indeed, for each pair there is equality in the integer sum bound, since increasing paths across a rectangular array of sums already attain that bound, including for the final addition. Two paths interchanging adjacent horizontal and vertical moves must list the same ordered values. This equates every consecutive difference of one summand with every consecutive difference of the other. The step must be one since the available span is \(3m+1\). The initial point of the sum cannot be two since that would include both \(3m+1\) and its negative \(3m+2\), contrary to two triangle steps.

Thus in all cases \(R=[1,3m+1]\) by size. The forward images are intervals of length \(m+1\) by the same span argument.

Each pair residue is in \([0,2m+t-2]\) by completing with \(R\) and \(q-5\) internal steps. Suppose it is \(2m+a\), \(1\le a\le t-2\). For \(j=\lceil(t-1)/a\rceil\) we have
\[
        1\le N-j(2m+a)\le(q-2j)m+1
        \quad\text{if}\quad q-2j\ge3,\quad q-2j\ge a-1 .       \tag{5.7}
\]
These are all reachable with one triangle and internal steps. For \(a\ge2\) both conditions hold by \(j\le(t-2)/a+1\) and \(2j+a-1\le2t\) (convexity as above). At \(a=1\) the only exception is \(q=2t\). In this case every occupied forward fiber is more than half full by heaviness. The pair fiber over \(2m+1\), if present, is likewise more than half full. Taking \(t\) copies returns in \(q\) steps. Thus every pair image is contained in \([0,2m]\).

At the empty bottom \(m=0\), the single triangle point has order greater than \(q/3\), hence generates the group of order \(t\le q/2\). Take it as one. If a pair residue \(a\in[1,t-1]\) occurs, write \(j=\lfloor(t-1)/a\rfloor\), \(f'=t-ja\in[1,a]\). Using \(j\) pairs and \(f'\) triangles costs at most \(2t+1\) since \(2t+1-2j-3f'=2j(a-1)+1-f'\ge0\). Equality needs \(a=1\), and when \(q=2t\) this is excluded by the same half-full argument. Thus all pair residues are zero.

Finally an interval of length \(m+1\) with start \(w\) on a forward arrow confines the opposite image to \(-w+[0,m]\) by the pair bound. Orientation on the two start fibers saves one entire fiber in the sum of the two sizes. Thus **each** unordered pair total in group units is at most \((q-2t)s\le rs\), even before capping. Every deficit is at least \(rs\) by §5.1. Apply (2.1) in group units. This proves Theorem 5.1. \(\square\)

### 5.4. Using the result when a reverse is heavy

In a three-orbit action with exactly one mutual pair on a heavy triangle write its forward entries in units of \(s\) as \(a,b,c'\), with reverse of \(a\) equal to \(A>0\), and deficits \(d,e',f\) in the same units. When these deficits are positive it suffices that
\[
             \frac{aA}{de'}+\frac{abc'}{de'f}\le1.             \tag{5.8}
\]
Indeed substitution after discarding the other two reverse entries gives the strict opposite inequality in any failure. If those two entries are zero, this comparison is exact by taking the two substituted masses just below their upper limits. With both laws positive on the boundary, equality in (5.8) forces both discarded entries to vanish by strictness of the substitutions otherwise. Conversely at equality with those entries zero, the substitutions at equality give positive null masses and hence tightness. The same argument with transposed rows gives positive dual masses.

The proof of Theorem 5.1 supplies alternatives to (5.8). In particular the cyclic and empty bottom calculations pay for all pair totals **without** capping. Along tight layers the uncapped game is dominated by the kernel game too. In branches using only the product test one must pay separately for the reverse term. For example at \(q\ge12,c=2,2r\le t-1\) in (5.1), (5.8) applies whenever
\[
            \frac{aA}{de'}\le1-\frac{(r+1)^2(4r+3)}{8r^3}.
\]
This is a strict positive allowance. With two mutual spokes, Theorem 4.1 already handles a deficient spoke at the center. These arguments leave mixed sign patterns, including a single reverse exceeding the allowance, without a universal conclusion.

### 5.5. Examples with a nontrivial triangle period

For \(q\ge6\), \(\lfloor q/3\rfloor<t\le\lfloor q/2\rfloor\) and \(m\ge0\), set \(N=qm+t\). Use three regular copies of the cyclic group of order \(2N\). Take the full inverse images modulo \(N\) of the construction at the end of §3.10 with \(k=3\). Namely use internal steps \([1,m]\), forward steps \([0,m],[0,m],[1,m+1]\) on \(01,12,20\), and steps \([0,m-1]\) on the remaining increasing edge and \([1,m]\) on the remaining decreasing edges. Empty intervals are allowed. Projected positive closed words through the cutoff have integer sums between one and \(qm+q/3<N\), using the same telescoping inequality. The triangle fills the inverse image of \([1,3m+1]\), of period order two. Every row load of the unscaled game \(I+qA\) against the uniform law is \((1+q(6m+2))/(6N)\le1\). The forward masks are heavy, the reverses nonheavy.

The construction of §4.5 adds any number of outer layers. The new triangle fills residues one, two and three of the outer quotient and has only the embedded old triangle over zero. Thus its period is unchanged, as is the signed game in group units. Freeness follows at each layer as in §4.5. The finite examples in the verifier use \(q=6,7,8,9,10,11,12,13,14,17\), both \(m=0,1\) and depths zero and one.

## 6. Projecting with margins and with several unknown arcs

The question in this section is what **upper bounds** on cross densities follow from selected short walks and equitability. If all block counts are supplied, the game is already known. Throughout, \(\gamma_{ij}=B_{ij}/m_j\) for \(i\ne j\), and \(R_{ij}(t)\) denotes the relation of positive walks through length \(t\). Set \(R_{ij}(0)=\varnothing\). There are no group hypotheses.

### 6.1. A joint projection using the two margins

Choose a nonempty collection \(E\) of ordered cross blocks, weights \(\lambda_e>0\) summing to one and a probability array \(w\) on the disjoint union of the blocks. On block \(e=(i,j)\) let
\[
 w_{xy}=a_{ex}+b_{ey}\ge0,\qquad \sum_{x,y} w_{xy}=\lambda_e .
 \tag{6.1}
\]
Write \(X=\bigoplus_{e\in E} A_e\) for the list of actual blocks and \(J\) for ones on this domain. Use the weighted inner product \(\langle U,V\rangle_w=\sum w_{xy} U_{xy} V_{xy}\), dropping coordinates with zero weight. Let \(\mathcal L\) be the linear space of lists of real matrices with constant row sum and constant column sum on each block. One may impose known homogeneous relations between their densities, for instance equality on opposite blocks for symmetric \(Q\). Always require \(X\in\mathcal L\). Restrict the space to retained coordinates before taking its orthogonal complement.

Choose any word space \(\mathcal W\) whose part on block \((i,j)\) is supported on \(R_{ji}(q-1)^\top\). Spans of transposed products with restrictions at any walk positions are allowed. Put
\[
 \mathcal Z=\mathcal W+\mathcal L^\perp,\qquad
 U=1-\|\Pi_{\mathcal Z}J\|_w^2 .
 \tag{6.2}
\]
Here \(\Pi\) is orthogonal projection. The second summand can have entries of either sign outside the reach. For uniform positive weights within each block it includes all differences between rows or between columns of ones placed in that block.

**Theorem 6.1.** The following joint bound and equality condition hold.
\[
 \sum_{e\in E}\lambda_e\gamma_e\le U,\qquad
 \text{equality}\ \Longleftrightarrow\ J-X\in\mathcal Z .
 \tag{6.3}
\]
For a basis \(V_a\) of \(\mathcal Z\), set \(G_{ab}=\langle V_a,V_b\rangle_w,\ f_a=\langle J,V_a\rangle_w\). Then \(U=1-f^\top G^{-1}f\), interpreted as one for an empty basis. In particular if new columns of a basis are collected in \(V\), first project them off the old space, forming columns \(V'\). The exact decrease in \(U\) is \((V'^*J)^\top(V'^*V')^{-1}(V'^*J)\), where the star denotes weighted adjoint. It is positive exactly when the residual columns do not all have mean zero.

**Proof.** By equitability and (6.1), \(\langle J,X\rangle_w=\sum_e\lambda_e\gamma_e\). Binarity makes this \(\|X\|_w^2\) as well. Every word coordinate used forbids the corresponding arc, so \(X\perp\mathcal Z\). Thus
\[
 U-\sum_e\lambda_e\gamma_e
   =\|(I-\Pi_{\mathcal Z})(J-X)\|_w^2 .
\]
This proves both assertions. The projection coefficients solve \(Gc=f\) by orthogonality to the basis. Residualizing the extra basis vectors gives an orthogonal direct sum and proves the increment formula. \(\square\)

For example, concentrating on one row of a single block bounds its density by the fraction of columns left available in **that row**. The same works with a column. Conversely a reach complement which is itself biregular on each block and satisfies all imposed linear relations gives a simultaneous binary candidate for \(X\). No combination of (6.3) with these relations alone can exclude its densities, even using all reachable coordinates. This observation will separate the next test from the whole family (6.3).

### 6.2. A product bound with several unknown arcs

Take a list of cells \(i_0,\ldots,i_a\), \(2\le a\le q\), consecutive cells different. Repeated blocks are allowed. For step \(b\) let \(E_b\) contain every possible arc in its block, for instance the complement of the transposed reverse reach through \(q-1\). Split \(E_b\) into ordinary slots \(C_b\) and exceptional slots \(G_b\). Suppose each row has at most \(c_b m_{i_b}\) ordinary slots, \(0\le c_b\le1\). On the product of the \(a+1\) cells with independent uniform coordinates put
\[
 T(x_0,\ldots,x_a)=\prod_{b=1}^a
   [x_{b-1}\to x_b]\,[ (x_{b-1},x_b)\in G_b ] .
 \tag{6.4}
\]
One can project on any span \(\mathcal Y\) supported on tuples having a step outside its \(G_b\), or admitting a walk from \(x_a\) to \(x_0\) of length **zero** through \(q-a\). These include products of slot indicators with restricted walk counts on the closing part. Use the product probability for norms, and set \(V=1-\|\Pi_{\mathcal Y}J\|^2\).

**Theorem 6.2.** Write \(g_b=(\gamma_{i_{b-1}i_b}-c_b)_+\). Then
\[
              \prod_{b=1}^a g_b\le \mathbb E T\le V .
 \tag{6.5}
\]
If all densities on the list are a common \(\gamma\), an upper bound is the largest \(u\in[0,1]\) with \(\prod_b(u-c_b)_+\le V\). For \(V=0\) it is \(\max_b c_b\). For unequal densities and \(V=0\), some step must have density at most its cap.

Equality between the two ends of (6.5) requires and suffices that \(J-T\in\mathcal Y\) and the following additional condition holds. If some \(g_b=0\), one needs \(T=0\). Otherwise, at every prefix of actual exceptional steps, including the empty path from **each** possible start, the next row must use exactly \(c_b m_{i_b}\) ordinary slots. For a common density at a bound strictly below one these are precisely the conditions for equality in the bound, with \(\gamma=\max c_b\) required additionally when \(V=0\).

**Proof.** Each prefix has an exceptional continuation fraction at least \(g_b\) by subtraction from the fixed row sum. Multiplying these lower estimates proves the first inequality, with each strict slack surviving if all later factors are positive. This also proves the stated lower equality tests. A tuple supporting \(T\) cannot close within the remaining budget. Hence \(T\perp\mathcal Y\) and \(V-\mathbb E T=\|(I-\Pi_{\mathcal Y})(J-T)\|^2\) by binarity. The common-density assertion follows by strict increase above the largest cap. \(\square\)

### 6.3. Weighted passage and rigidity

Here are explicit ways of using both bounds. For a positive row law \(p\) on at least two cells, apply (6.3) to column \(j\) with weights \(p_i/(1-p_j)\), \(i\ne j\). Alternatively use separate entry bounds, including those from (6.5), and take their weighted mean. Either way the resulting \(U_j\) gives passage if
\[
       (1-p_j)(qU_j-1)\le p_jD_j\qquad\text{for every }j .
 \tag{6.6}
\]
One may choose a different method in each column. With the disjunction in Theorem 6.2, it suffices to certify every branch, possibly with different row laws. Indeed the actual branch always occurs. The proof of (6.6) is \(p^\top H\le0\).

For the fixed positive certificate, tightness with a positive optimal column law holds exactly when all comparisons (6.6) bind, all the active upper bounds equal the corresponding densities or averages, and \(Hz=0\) for some positive probability \(z\). These are explicit rigidity tests by (6.3) and (6.5), using \(\gamma=1\) for a clipped individual bound of one. Necessity follows by pairing \(p\) with a positive weak witness, since no column can lose anything and no row score can be positive. Sufficiency follows by the same pairing. Both laws are unique in this case because \(Q\) is invertible by \(I+qB\equiv I\pmod q\), and the positive laws force every optimal law on the other side to equalize. In a branch proof these conclusions apply on every branch consistent with the actual data.

**A sharp common boundary.** For odd \(q\ge3\), \(j\ge1\), split the cyclic interval of width \(d=2j+1\) on \(2M=qd+1\) points by parity. All short step sums are positive and less than \(2M\). Both cross densities are \((j+1)/M\) and the internal degree is \(j\). The two uniform color laws equalize at one. Every opposite pair except the actual reverse arcs is reachable within \(q-1\) steps, since each positive difference at most \((q-1)d\) is a sum of at most \(q-1\) steps between one and \(d\). Hence (6.3) is exact with full reachable coordinates. For (6.5) take two alternating steps, ordinary slots the first \(j\) odd advances and exceptional slots the single advance \(d\). Take the full space on the forbidden tuples above. The two exceptional steps cannot close within \(q-2\) steps by the sum bound. Thus \(V=1/M^2\), \(c_1=c_2=j/M\), giving the same sharp density. This attains positive equality including both nonzero factors in (6.5).

## 7. Separations on strong prime graphs

**Theorem 7.1.** For each \(k=2,3\) there are two infinite families of strong prime graphs in \(\mathrm{QFree}(q)\), with exactly \(k\) stable colors, irregular in both directions, nonnormal, with symmetric \(Q\) and every cross direction heavy. Both uniform vertex and uniform color duals fail. Both families pass strictly. The first is certified by (6.3) where even the full reachable-coordinate upper game of P79 Theorem 6.2 fails. On the second, (6.5) succeeds where **all** the linear bounds (6.3) together, with the symmetric density relations, still permit a strictly failing game. For two colors neither family satisfies the hypotheses of P79 Theorems 5.1 or 5.2, and even the exact mixed enlargement at every length in P79 (6.4) is insufficient.

The comparisons concern what the stated upper tests can certify while treating cross densities as unknown. They do not assert that another graph with the permitted larger densities actually exists.

### 7.1. The graphs

Adapt the outer interval construction of P79 §7.2. Use a cyclic word of length \(p\) on \(k\) types, the last type denoted by \(Z\). Write \(\ell_i\) for its multiplicities and \(s=q-p\). Juxtaposition denotes concatenation.

| Family | Word | Parameters | \(s\) |
|---|---|---|---|
| I | for each \(i<k\) in order append \(iiZiZiZ\), then fill with \(Z\) | \(p\ge14\) | 3 |
| II | repeat \(1\,2\cdots(k-1)\,Z\,Z\) | \(p\ge15\) divisible by \(k+1\), odd when \(k=2\) | \(k+2\) |

Put
\[
 r=q-1,\qquad d=p-1,\qquad M=pr=qd+s,\qquad
 C=8qL+1\quad(L\ge1),\qquad b_i=2^{i-1}.
 \tag{7.1}
\]
Take \(M\) cyclic positions, types read modulo \(p\). A position of type \(i\) contains the cyclic interval of order \(b_i C\) and width \(8Lb_i\). At local index \(b_i x+t\), \(0\le t<b_i\), assign outgoing and incoming labels \(x,x+t\pmod C\). Join each position to the next \(d\) positions completely, except that between different types delete pairs of equal outgoing and incoming label. There are no other arcs.

Every positive advance is at most \(d\), so no positive sum through \(q\) steps wraps. The same argument inside one position proves freeness. Two successive joins connect arbitrary endpoints since at most two fractions \(1/C\) of the intermediate position are deleted. This proves strength by unit advances, using an extra lap if needed.

For primality, a module meeting several positions projects to a module of the outer interval. An exterior position distinguishing two occupied positions supplies a vertex incident to a chosen member in the given direction, with the other incidence impossible. The outer interval is prime. Of two positions at smaller circular distance at least two, the successor of the first in this ordering receives from just the first. Thus a nonsingleton module contains consecutive positions \(x,x+1\). They force \(x-d\) by its forward incidences, then all positions strictly between \(x-d\) and \(x\) by opposite directions to these two. Iterate around the circle. For a module of full projection, any exterior vertex must miss every member by comparison with a distant position. In each position at most a fraction \(1/C\) could miss a fixed member of the next, so the module occupies at least a fraction \(1-1/C\) everywhere. An exterior vertex cannot miss that many vertices in its next position. Finally two vertices in one position differ in at least one label and have a distinguishing vertex at a different-type next or previous position within width \(d\). This proves primality.

At local indices zero and one in one last-type position, outgoing labels agree and incoming labels differ. The difference between common successor and common predecessor counts from all other types is \(\sum_{i<k}\ell_i b_i>0\), since each relevant position contributes one deleted fiber more for the predecessors. Same-type contributions agree by the circulant within the position and equal numbers of complete joins in both directions. This proves nonnormality.

### 7.2. The game

Each position sees every other residue once in each direction. Thus the cells are equitable with identical reversed counts. In scaled units write
\[
 \begin{aligned}
 m_i&=r\ell_i b_i C,& B_{ii}&=(\ell_i-1)b_i C+8Lb_i,&
 B_{ij}&=\ell_j b_j(C-1)\quad(i\ne j),\\
 rD_i&=d_i=\frac{r+\delta_i}{\ell_i}-1,&
 \delta_i&=\frac{b_i-1}{b_i C},&
 rH_{ij}&=e=1-q/C>7/8\quad(i\ne j).
 \end{aligned}                                                   \tag{7.2}
\]
The total degrees differ as \(b_i(\ell_i-C+8L)\) differ, strictly decreasing because \(C-8L>2p\) and multiplicities \(b_i\) double. This proves both irregularities and exact stable colors. For uniform color play the last column overloads, since \(d_k<(k-1)7/8\). In I use
\[
 d_k=\frac{4(k-1)+2+\delta_k}{p-4(k-1)},
\]
and in II use \(d_k=(k-1)/2+(k+1)(k+1+\delta_k)/(2p)\). These give the stated strict inequalities even at the smallest parameters. For uniform vertex play the first column overloads, since
\[
 e\sum_{i>1}\ell_i b_i\ \ge\ 2e(p-\ell_1)>r-\ell_1=\ell_1d_1
\]
by \(p-\ell_1\ge10\) and \(s\le5\).

It suffices to certify the common upper bound \(\gamma_{ij}\le1/r\). Indeed then
\[
              rH\le J-\operatorname{diag}(r/\ell_i).
 \tag{7.3}
\]
The positive dual proportional to \((\ell_i)\) gives every scaled unnormalized load at most \(p-r=1-s<0\).

### 7.3. How much a projection can see

For distinct types, reach through \(q-1\) includes **all** endpoints at forward position differences \(1,\ldots,(q-1)d\), and no others. For differences at least two take between two and \(q-1\) positive increments at most \(d\) and compose the dense joins. At difference one a preliminary within-position step provides more choices than any one outgoing label has representatives. Thus the complement of the transposed reach consists precisely of forward slots at differences \(1,\ldots,d+s-1\). The first \(d\) give fraction \(1/r\) in each row and column of every cross block. Difference \(p\) stays in the same type.

In I the only additional cross slots are at \(p+1\). Each nonfinal type occurs twice in succession. The last type either does too or precedes both nonfinal types somewhere. Thus in each ordered cross block some row has no extra slots. Concentrating (6.3) on that row proves (7.3). By contrast, P79's full coordinate test averages the extra slots. For each \(i<k\) there are three cyclic adjacencies each way between \(i,Z\) and none between different nonfinal types. The averaged bound in scaled off-diagonal units is therefore
\[
    r\widehat H_{iZ}=r\widehat H_{Zi}=1+\frac{3q}{\ell_i\ell_k},
    \qquad r\widehat H_{ij}=1\quad(i\ne j<k).
 \tag{7.4}
\]
At the unnormalized column law \((\ell_i)\), each scaled score starts at \(-2-\delta_i\) and gains \(3q/4\) at a nonfinal type and \(3q(k-1)/\ell_k\) at the last type. All are positive. Thus even the strongest reachable-coordinate version of that upper game fails, including symmetrization.

In II let \(l=k+1\). The extra offsets are \(p+1,\ldots,p+l-1\). Together with \(p\) they see one entire period of the short word. Hence the whole candidate complement is biregular in every block, of common density
\[
                      \frac{1+l/p}{r}.
 \tag{7.5}
\]
As observed after (6.3), the binary candidate taking every available cross slot satisfies every bound of Theorem 6.1 using these reaches, margins and symmetry. Its scaled off-diagonal entries are \(1+ql/p\). On \((\ell_i)\) the scaled score is \(1-s-\delta_i+(ql/p)(p-\ell_i)>0\), since \(p-\ell_i\ge p/l\). This is a failure of the upper tests.

For (6.5), alternate any two types for \(a=\lceil s/2\rceil\) steps, ordinary slots at differences \(1,\ldots,d\), hence \(c_b=1/r\). Each exceptional slot advances at least \(d+2\). The total advance \(D\) along any exceptional tuple satisfies
\[
              q-a\le M-a(d+s-1)\le M-D
                  \le M-a(d+2)\le(q-a)d .
 \tag{7.6}
\]
The first inequality follows from \((q-a)(d-1)\ge a(s-1)-s\), using \(a\le3\). Thus the endpoints can be closed by exactly \(q-a\) joins, which connect arbitrary vertices. The full forbidden space gives \(V=0\). By symmetry the two densities coincide, so Theorem 6.2 proves (7.3). This argument needs only two exceptional steps for two types and three for three types.

### 7.4. Two-color comparisons

P79 Theorem 5.1 would force \(d_2\ge e\), already contradicted. For Theorem 5.2, each vertex would need to reach a fraction at least
\[
             \frac{2j+1}{qj+\lfloor q/2\rfloor+1}
 \tag{7.7}
\]
of its own shore by precisely two crossings, for some \(j\ge1\). This is at least \(2/(q+2/3)\), improved to \(2/(q+1/3)\) for odd \(q\). In I start at residue 6 counting from zero. The first-type residues available in the next \(d\) positions lie between positions \(p\) and \(p+5\). Hence second-type targets lie between \(p+1\) and \(2p+4\), at most \(\ell_2+4\) such positions. Their fraction is at most \((1+4/(p-4))/r<2/(q+2/3)\) for \(p\ge14\). In II start at residue one. First advances are \(2,5,\ldots,p-1\), then second advances are \(1,2,4,5,\ldots,p-2,p-1\). There are \(2(2p/3-1)\) possible sums. The fraction is at most \((2-3/p)/r<2/(q+1/3)\) since \(q=p+4\) is odd. Both position hypotheses are therefore impossible.

Finally let \(\alpha=(1-1/C)/r\), let \(\Delta_t\) be the mean of the two opposite unreachable fractions through length \(t\), and let \(b=\lfloor(q-1-t)/2\rfloor\). The best choice using the actual enlargement at this length in P79 (6.3)–(6.4) is
\[
 c_t=\frac{\Delta_t+\alpha}{b+2},\qquad
 r\Delta_{q-1}=1+u,\qquad
 u=\begin{cases}3/[4(p-4)]&\text{I},\\3/p&\text{II}.\end{cases}
 \tag{7.8}
\]
Each lost length removes a strip of \(d=p-1\) attainable position differences from the possible range. Each strip contains at least \(\ell_j-1\ge3\ell_j/4\) occurrences of target type \(j\). Thus \(r\Delta_t\ge1+u+3b/2\), also valid for \(t=1\) by the upper bound on advances. It follows that
\[
 r(qc_t-1)\ge1+\frac{qu+bq/2-q/C}{b+2}
                 \ge1+\frac{qu-q/C}{2}.
 \tag{7.9}
\]
In I this exceeds \(21/16+21/[8(p-4)]\), whereas
\[
 \sqrt{d_1d_2}
 =\sqrt{(1+2/(p-4))(6+\delta_2)/4}
 <\tfrac54(1+1/(p-4)).
\]
In II the right side of (7.9) exceeds \(39/16\), whereas \(d_1<3,\ d_2<1\). Thus no length satisfies that product comparison. This completes the separations. \(\square\)

## 8. Verification and scope

### 8.1. Exact computation

The [standalone verifier](verify_astra_datg84.py) takes no inputs. Run from the repository root with assertions enabled.

```bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg84_prime_order_k_orbit_and_abelian_three_orbit_strike8_allq/verify_astra_datg84.py
```

The timed run used GNU time around this invocation. It returned **exit 0** with **zero warnings**, **17.29 seconds** elapsed and **32,456 KiB** peak resident memory. No bytecode file or `__pycache__` directory was present in the deliverable directory after the run. The only imports are from the standard library. Matrix and support checks use integers, with rational comparisons and projections using `fractions.Fraction`.

The four-orbit proof is computer-assisted. Its finite steps are the exhaustive systems in §§3.3–3.9. Bounds for unenumerated charges, slopes, large cutoffs and the exceptional systems are proved there. Any successful dual has its inequalities checked directly. A missing dual in an intermediate table calls for the further argument in that section. It gives no graph counterexample. The other checks test constructions, exact identities and bounded samples of the structural arguments. Their ranges do not limit the quantified proofs.

| Part | Checks in the timed run |
|---|---|
| §§1–2 | 487 progression pairs and 2,001 small-cutoff games, with the two dense parameter exceptions isolated |
| §§3.2–3.6 | 484 complete-support constructions, 50 free and 13 tight. The primitive enumeration has 74 types and 347 assignments at cutoff three. Tables in §§3.4–3.5 give every other finite count |
| §§3.7–3.9 | 341,927 two-triangle and 14,749 four-cycle charge tuples. The large-cutoff mutual case uses 16,032 systems. At three, the ordering certificates cover 6, 24, 12 and 24 orders after symmetry |
| §§3.10–3.11 | 25 tight cycles, 1,792 bipartite support tests and 72 lifts for prescribed prime order |
| §§4.1–4.5 | 5,995 residue rows, 364,030 completions, 75,976 mask candidates, 488 critical cases, 32 proper layers and 56 tower examples, 23 tight |
| §§4.6–4.9 | 32,382 internal candidates, 9,075 support checks, 12 tight examples, 20,579 threshold comparisons and 345 cyclic shifts. Of 526,524 normalized pairs, 386 give critical triples, including 204 proper layers. Descent uses 58,752 threshold checks, 10 interval cases and 218 lifted edges |
| §5 | 452,702 charge rows, both exceptional reverse bounds, 3,388 bottom rows, 88,608 pair completions and 76 examples with nontrivial period |
| §§6–7 | 81 Gram checks, 2,304 tensor checks, 18 positive equality cycles and eight separating graphs of orders 52,608, 104,832, 78,912, 157,248, 68,850, 137,250, 148,720 and 296,560 |

For the last eight graphs the code works on the cyclic positions and local label fibers. It checks the distinguishing incidences, local degrees, commutator imbalance, exact position reaches, omitted slots, dual failures and successful bounds. The complete joins with at most one label class deleted make the position computation exact for walks with at least two joins, as proved in §7.1. The reported checks are executable exact arithmetic. The proofs have not been formalized in Lean.

### 8.2. What remains

**Prime order.** Theorems 2.1 and 3.5 give unconditional passage at every cutoff through four orbits. In higher dimension the complete heavy threshold is exact, and the directed-cycle cutoff is sufficient. The arguments give no general function of the dimension covering every heavy support. By Theorem 3.8, even one fixed prime and free actions already entail the full weighted problem if the orbit count is unrestricted.

**Three Abelian orbits.** The sign regime of P79 Corollary 4.6 is closed, including the entire residue window, with no bound on the depth of its subgroup tower. Cutoffs two and three allow arbitrary signs. Every remaining possible failure at \(q\ge4\) has the following properties.

1. The heavy digraph is strong and contains a directed triangle. Some pair is heavy in just one direction and has positive signed total. Indeed the sign regime otherwise applies, and a singly heavy arrow in a strong three-vertex graph lies on a directed triangle.
2. There are at most two mutual pairs. At \(q\ge6\) there must be at least one by Theorem 5.1. At four and five a triangle with no mutual pair is still outside the general conclusion here.
3. With two mutual pairs and \(q\ge5\), both incident pair totals at their common center must be at most its deficit by Theorem 4.1. With one mutual pair and positive deficits the left side of (5.8) must exceed one. These are necessary conditions, with no assertion of simultaneous realizability.

A specific remaining difficulty is to charge a positive reverse entry in the product estimates of §5.1 while retaining the negative reverse entries in the other rows. The tight layers of §5.3 preserve the uncapped comparison, so the issue already appears before a cyclic bottom is forced. The exact game test of P79 Theorem 3.1 and the mask-realization criterion of P79 Theorem 4.3 still apply to proposed data.

**Other actions and equitable cells.** There is no general non-Abelian three-orbit theorem here. The projection certificates impose necessary constraints on potential densities and give sufficient tests for passage. Their strict separations concern the stated tests. In particular they leave open unrestricted symmetric two- and three-cell realizability. By P71 Theorem 7.4 universal passage for symmetric equitable quotients at a fixed cutoff is equivalent to passage for graphs with equal constant indegree and outdegree. Its restricted equivalence for exactly \(k\) stable colors applies for \(2\le k\le q-1\). No counterexample to weighted CH is exhibited.
