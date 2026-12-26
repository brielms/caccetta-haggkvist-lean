# Two boundary regions at the directed circle and an extended tower of return cuts

**DATG 98 · All-cutoff investigation 11 · Integers \(q\ge2\)**

## Abstract

Let \(a=1/q\). We prove two local rigidity theorems. In the first, every walk of at most \(q-1\) edges advances less than one turn in a common circular order. Arbitrary holes are allowed. In the second, the old band just below \(a\) has more than half its support in every terminal subinterval in every typical row and column. Here the perturbation need only be small in total area. For \(q>2\), equality in either theorem forces the forward circle in the given coordinate at the given law.

We obtain two weighted certificates. The first transports the diagonal masses along farthest successors and pays a sum of squares. The second strengthens the two-sided minimum cuts by excluding longer backward balls after removing collisions with the forward pins. Its exact worst prices count additional positions on returns of length \(q+2\). We give equality rules, examples separating the tests in both directions, and the unavoidable exception to one comparison at \(q=2\). We also give a signed polynomial restriction on the mixing of a hypothetical regular maximizer and a sharp floor theorem at row VC dimension one.

Arbitrarily thin regions at the diagonal and at \(a\) still suffice to encode the entire conjecture. Their cycle constraints separate exactly. Their row budgets remain coupled. **Unrestricted Caccetta–Häggkvist is open in this report.**

## 1. Models and dependencies

We build on [Pillar 26, §§2, 4, 7–9](../astra_datg26_continuum_extremizer_u0_and_variational_allq_strike/report.md), [Pillar 31, §§2, 3, 6](../astra_datg31_directed_stability_supersaturation_flag_limits_allq/report.md) and [Pillar 38, §§2, 6–8](../astra_datg38_continuum_descent_poset_and_bilateral_moser_allq/report.md). The disjoint-window tests of [Pillar 15, §5](../astra_datg15_operadic_substitution_and_grand_allq_unification/report.md) use \(q\) outgoing rows. Here we use \(q-1\) outgoing rows, one incoming row and a quadratic correction. [Pillar 10, §5](../astra_datg10_directed_quantum_walks_and_nonhermitian_topology_allq/report.md) bounds winding over cycles. Our condition is on **open walks** and allows a farthest cycle of mean advance greater than \(1/q\). Novelty claims concern these differences within the cited corpus.

Use finite spaces of positive reference masses or standard atomless probability spaces. Balls and pins use that reference support throughout, including when evaluating a point price. All set statements on measured spaces hold up to the indicated null sets. Write \(S=1_{W>0}\) for \(0\le W\le1\), with no loops at atoms. The product integral around an ordered \(k\)-cycle is \(t_k(W)\). Freeness means that these integrals vanish for \(2\le k\le q\). Nonnegativity gives the same tests on \(S\), including orientation \(S+S^\top\le1\). In a finite graph this excludes every positive closed walk of length at most \(q\), by taking a shortest closed subwalk. For a support write \(O_x,I_x\) for the open rows and columns, \(d_x=\mu O_x, d_x^-=\mu I_x, e=\int d\), and \(a_x=\mu\{x\}\). A superscript on a kernel in square brackets denotes path composition by integration. Put
\[
 B_j(x)=\bigcup_{i=1}^j\{y:S^{[i]}(x,y)>0\},\qquad B_0=\varnothing .
 \tag{1}
\]
A minus superscript denotes use of the transpose. Tonelli applied to the two paths gives \(B_j\cap B_s^-=\varnothing\) if \(j+s\le q\). A root atom is outside \(B_q\). The finite matrix \(A\) has tails in rows. Our targets are
\[
 v_q(A)=\max_{w\in\Delta}\min_x [(I+qA)w]_x\le1,\qquad
 \delta_\mu(W)=\operatorname {ess\,inf}_x\int W(x,y)d\mu(y)\le a .
 \tag{2}
\]
A weighted atomless certificate works for every equivalent probability law, hence also for densities with zeros when the infimum uses the original rows, by mixing in a small positive density. All upper bounds on support apply to the original kernel. In finite order positive laws suffice by continuity. We call a law a **positive equality law** when it is equivalent to the reference law and its minimum score is one, using \(q d\) in the atomless model.

We use elementary finite minimax. If the convex hull of the columns of a matrix misses \(t\mathbf1+\mathbb R_+^n\), the shortest segment between these two sets separates them by differentiating squared distance along each set. The normal towards the orthant is nonnegative and nonzero. Normalizing gives a row law bounding all columns by \(t\). Take \(t\) down to the maximum minimum and use compactness. The reverse bound follows by pairing. In particular a row law \(p\) with \(p_y+qp(I_y)\le1\) is a dual certificate.

Here is the transfer argument used below. Sample \(n\) independent points from a free atomless support. The finite sample is free almost surely by the finitely many tests on distinct indices. Given the tail, a degree is a sum of \(n-1\) independent indicators. For \(m\) independent centered summands bounded by one the fourth moment of the sum is at most \(m+6\binom m2\), by expansion. Markov's inequality followed by a union bound thus gives a sample with normalized minimum degree arbitrarily close to the floor from below. Conversely replace weighted vertices by cells of masses \(w_i\) and put the relative forward circle of width \(a\) inside each, completing all prescribed joins. A crossing cycle compresses to a closed walk, and the inner circle is free since at most \(q\) positive steps of size less than \(a\) cannot make a turn. The cell scores are \(w_i+q(Aw)_i\). Thus \(\alpha=\sup_W\delta(W)=a\) is equivalent to universal (2) and to \(q\delta^+(A)\le n-1\). Indeed a violation of the last inequality gives a strict shifted violation at uniform weights. This explains the diagonal term.

## 2. Exact deletion constraints

Use Lebesgue probability on the circle and write \(B=W_q=1_{0<r<a}\), \(r=(y-x)\bmod1\). Put \(W=B+P-N\), where \(P\) and \(N\) are the positive and negative edits on their respective sides. Write \(H=B1_{W=0}\). Then \(0\le H\le N\le B\). Only a complete deletion breaks a positive product.

### Theorem 1. The two variations and the forced deletions

For an ordered cyclic word write \(\operatorname{tr}\) for its product integral. In the following sums an exponent zero omits that factor. Set \(E=P-N\). For \(2\le k\le q\) the coefficients of \(t,t^2\) in \(t_k(B+tE)\) are respectively
\[
 k\operatorname{tr}(P B^{k-1}),\qquad
 \frac{k}{2}\sum_{i=0}^{k-2}\operatorname{tr}(E B^i E B^{k-2-i})
 =\frac{k}{2}\sum_{i=0}^{k-2}\operatorname{tr}((P B^i P-2P B^i N) B^{k-2-i}).
 \tag{3}
\]
Here powers in a word mean consecutive factors. For an addition \(x\to y\) put \(s=1-r\). The old return volume at length \(j=k-1\) is
\[
 h_1(s)=1_{0<s<a},\qquad
 h_j(s)=\frac{1}{(j-1)!}\sum_{i=0}^j(-1)^i\binom ji(s-ia)_+^{j-1}
 \quad(j\ge2).                                                     \tag{4}
\]
In particular \(\operatorname{tr}(P B^j)=\int P(x,y)h_j(1-r)\,dx\,dy\).

Fix almost any such addition. On the old return paths of length \(j\), integrate in the \(j-1\) intermediate coordinates, with the direct edge convention for \(j=1\). For \(Z=H\) or \(N\) let \(L_i(Z)\) be the integral of the elementary symmetric polynomial of degree \(i\) in the \(j\) values of \(Z\) on the path. Thus \(L_0=h_j\). If \(W\) is free then
\[
 \boxed{\quad\sum_{i=0}^j(-1)^iL_i(Z)=0,\qquad
 \frac2j L_2(Z)\le L_1(Z)-h_j\le L_2(Z).\quad}                    \tag{5}
\]
Missing terms are zero. In particular \(L_1=\sum_{i=0}^{j-1}(B^i Z B^{j-1-i})(y,x)\), again with factors omitted at the endpoints. Multiplying by \(P\) and integrating gives the exact linear deletion charge against the mixed quadratic coefficient in (3). The same bounds hold on every measurable subfamily of these paths, with its own volume.

For almost every pair of prescribed additions on a cyclic word with respect to its distinct endpoint variables, integrate on the two intervening old paths, allowing empty paths with the adjacent vertex identified. The product volume of these paths is bounded by the sum of all single-deletion integrals there. Formula (5) holds with \(j\) equal to the total number of old positions if positive. With no old positions the pattern itself is forbidden. More generally this prescription for every nonempty set of added positions, with zero surviving volume, is **necessary and sufficient** for freeness.

**Proof.** Expand the polynomial and rotate the distinguished positions. There are \(k\) choices of the first position and two orderings of a pair. Pure old words with any factors dominated by \(B\) integrate to zero. For (4) the sum of the positive increments is below one. The volume under sum \(s\) for unrestricted positive increments is \(s^j/j!\) by repeated integration. Subtract the translates where specified increments exceed \(a\) by inclusion and exclusion, then differentiate. For \(j\ge2\) this is the convolution density, positive on \((0,ja)\) by small perturbations of equal parts.

The surviving product vanishes almost everywhere by Tonelli. Thus at least one old edge has \(Z=1\). The integral of \(\prod(1-Z)\) gives the alternating identity. Independently flag each edge with probability its value of \(Z\) on a fixed path. The count \(b\) of flags satisfies \(1\le b\le j\) almost surely. Use \(2\binom b2/j\le b-1\le\binom b2\) and take expectations. The constants are attained pointwise by all positions flagged and by two positions flagged when available. This argument also proves the assertions with several added positions, using the product measure on the distinct cyclic vertices. Expanding \(W=(B-N)+P\) into nonnegative words proves sufficiency. \(\square\)

**What linearization controls.** Put \(h=\sum_{j=1}^{q-1}h_j\). For \(0<\eta<a\) and \(q>2\), \(h(1-r)\ge c=\min(1,\min_{[a,(q-1)a-\eta]}h_{q-1})>0\) when \(r\ge a+\eta\), ignoring endpoints. For \(q=2\) use \(c=1\). If \(p_o,p_i\) are the essential suprema of the outgoing and incoming masses of \(P\), (5) gives
\[
 c\int_{r\ge a+\eta}P\le
 \sum_{j=1}^{q-1}\sum_{i=0}^{j-1}\operatorname{tr}(P B^i N B^{j-1-i})
 \le\|N\|_1\left(1+\sum_{j=2}^{q-1} j a^{j-2}\max(p_o,p_i)\right).
 \tag{6}
\]
Indeed the direct reversal term is bounded by \(\|N\|_1\). For the other terms fix the deleted edge. Integrate one neighbor of \(P\) using a row or column bound, discarding one incident old factor, and integrate the remaining two chains from the fixed endpoints. This leaves \(j-2\) factors of \(a\). In particular for a nonreciprocal addition and \(j\ge2\), each term of \(L_1(H)\) is at most the larger of the maximal row and column losses, by integrating a free endpoint. Small two-sided losses therefore exclude these additions away from the jump. At the jump itself
\[
 h(1-a-u)=u^{q-2}/(q-2)!\qquad(0<u<a),                            \tag{7}
\]
by taking deficits from the maximal steps. The derivative has no uniform positive lower bound there for \(q>2\). At every fixed nonzero addition of positive integral the sum of first derivatives is strictly positive. Indeed for \(0<t<1\) all old edges survive and the old return test alone forbids the straight interpolation. A free endpoint need not have a free interpolation. Powers above two also matter at that endpoint.

## 3. An intact or perforated band, without bounds on exceptional rows

### Theorem 2. Local rigidity in area

Let \(q>2\), \(0<\eta\le a/5\). Suppose either

* there are no additions with \(a<r<a+\eta\), and almost every row and column has support of measure at least \(b>0\) in \(a-\eta/q<r<a\), or
* for almost every row and column and every \(0<s\le\eta\), its support in \(a-s<r<a\) has measure strictly greater than \(s/2\). In this case take \(b=\eta/(2q)\).

Set \(c=b/2\). If the total area \(\gamma=\int H<c^2/1024\), then \(\delta(W)\le a\), with equality only for \(W=B\) a.e. If the full strip \((a-\eta,a)\) is present in support, one can instead use \(c=\eta\). In particular the theorem applies to **all** sufficiently small \(L^1\) perturbations supported outside a fixed strip around \(a\). The smallness condition charges no partial thinning.

**Proof.** In the second case an addition of length \(a+h\), \(0<h<\eta\), would close with \(q-1\) old support steps whose deficits from \(a\) sum to \(h\). Choose the first \(q-3\) deficits in the support with total below \(h/2\), using positive-measure choices at every step. For the residual \(s\) the sets of available last two deficits in \((0,s)\), one from the current row and one from the final column reflected about \(s/2\), intersect in positive measure. This gives a positive return integral. The exceptional sets in successive choices are null by absolute continuity of the transitions. This proves the first hypothesis.

Call an addition **long** if its reverse is outside the old band. We first show that each such \(x\to y\) forces at least \(c\) old holes in row \(y\) and column \(x\), a.e. Write
\[
 s=(x-y)\bmod1=ma+u,\qquad 1\le m\le q-2,\quad 0\le u<a,
 \qquad s\le(q-1)a-\eta .                                          \tag{8}
\]
From \(x\) sample \(m\) backward steps in the specified terminal window, uniformly in the available support. The remaining displacement from \(y\) is \(u+D\), where \(D\) is the sum of the deficits. If this is at least \(a\), take one more backward step. This branch cannot occur for \(m=q-2\) by (8). On that branch the residual becomes \(u+D-a\) plus the last deficit, strictly between zero and \(a\). Each stopped endpoint law is dominated by \(2/b\) times Lebesgue measure, by conditioning just before each of the two possible last steps. The residual edge must be missing by freeness. This proves the row bound. Starting instead from \(y\) and stepping forward proves the column bound. With a complete strip, if \((m+1)a-s<(m+1)\eta\), the whole return can use that strip. Otherwise every residual in \((u,u+m\eta)\) has positive volume of completions by \(m\) strip steps, so the row and column each lose at least \(\eta\).

It remains to handle concentrated losses and reversals. Work on \(S\) and assume its floor is at least \(a\). Split the old holes into \(F\), whose reverse is present, and \(J\), whose reverse is absent. Denote their outgoing masses by \(f,h\), incoming masses by \(g,k\), respectively. Let \(U=\{f+h\ge c\}, V=\{g+k\ge c\}\). The long additions lie in \(V\times U\). Integrating the floor and using the row inequality gives
\[
 |U|,|V|\le\gamma/c<c/1024,\qquad
 |J|\le |U||V|,\qquad f+h\le g+|U| .                              \tag{9}
\]
Here and below vertical bars on relations denote product measure.

For a typical \(x\in U\) suppose \(h(x)+k(x)\le c/16\). Both \(f(x),g(x)\) exceed \(c/2\). In the interval \(0<u<c/8\), a retained \(x\to x+u\) and a flipped \(x+t\to x\) with \(t\ge c/8\) force the old \(x+u\to x+t\) missing by triangle exclusion. The possible \(t\)'s have measure at least \(3c/8\), so the retained \(u\)'s have measure at most \(4\gamma/c\). Likewise for retained \(x-u\to x\), using \(x\to x-t\). After subtracting the unpaired holes, each short side has more than \(c/32\) flipped mass. Every pair of these flips forces a missing old edge \(x-u\to x+v\), since \(u+v<a\). This costs more than \(c^2/1024\), impossible. All the product estimates apply to almost every root by Fubini.

Thus \(2|J|\ge c|U|/16\). By (9), \(U\) is null. There are no long additions, \(J\) is null and \(f=g<c\) a.e. For \((x,y)\in F\) every intermediate point on its old arc must lose either the first or the second old edge, by the reversed edge and triangle exclusion. Consequently its displacement is at most \(f(x)+g(y)<2c\). Two successive \(F\)-edges now span less than \(4c<a\), so their old shortcut must also be flipped. Hence
\[
 \int f^2=\int F(x,y)F(y,z)\,d\mu^3
 =\int F(x,y)F(x,z)F(y,z)\,d\mu^3\le\tfrac12\int f^2 ,
 \tag{10}
\]
by exchanging \(y,z\) and using orientation. This forces \(F=0\). Finally \(W\le B\) and the floor give \(W=B\). \(\square\)

For \(q=2\), orientation always gives the bound. Equality is exactly a binary tournament kernel with constant outgoing mass \(1/2\), by integrating both inequalities. Replacing a small interval of allowed displacements far below \(a\) by its negative preserves equality.

**A limit on the radius.** For \(0<z<a/2\) let \(\theta(s)=s/z\) on \([0,z]\) and \(1+a(s-z)/(a-z)\) on \([z,a]\), extended by \(\theta(x+a)=\theta(x)+1+a\). Modulo one this preserves uniform measure. The fast pieces contribute constant density \(qz\) and the slow pieces tile the circle with density \((a-z)/a\). The pullback of \(B\) is free and regular. It retains the full strip of width \(az\) since the lift increases at speed at most \(1/z\). Its old loss is
\[
 \gamma=2z(1-a)-qz^2(1-a^2).                                       \tag{11}
\]
Indeed for two offsets \(s<t\) in a sector of length \(a\), each direction has one old target label per source label. Both survive exactly when \((\theta(t)-\theta(s))\bmod1\in(0,a)\). Slow pairs survive. Fast pairs lose area \(z^2(1-a)^2/2\) in the ordered triangle. Mixed pairs lose \(z(a-z)(1-a)\) by uniformity of the fast image. Multiply by \(2q\). This leaves a gap between a quadratic sufficient radius and a linear obstruction to **fixed-coordinate uniqueness**.

## 4. Certificate A. Transport to the end of a circular row

In a circular order assign to each edge its strictly positive forward displacement in turns. Require that along every path of lengths \(1,\ldots,q-1\) the sum is strictly below one. In the continuum require this off a null set of path tuples with positive product. A sufficient test is a common upper bound \(1/(q-1)\) in the atomless model, since equality on a path would tie the endpoints. For a finite graph use a strict upper bound. The order may be chosen independently of the law.

### Theorem 3. Circular transport and equality

* In the atomless case the walk condition alone proves (2) for every equivalent cost law. Use an atomless circular coordinate of uniform distribution at the reference law. At \(q>2\) equality means exactly the forward circle in the coordinate rescaled to be uniform under the cost law.
* In finite order, assume that the map \(f\) sending a vertex to its farthest successor is a permutation. The walk condition then proves \(v_q\le1\). At \(q>2\) positive equality means exactly a tight interval \(I(qd+1,d)\) in that order with uniform law. At \(q=2\) in either model the rule is precisely a binary tournament with balanced scores. For finite weights this is \(w_x+2w(O_x)=1\) at every vertex.

The test allows a jump past \(a\). In particular **arbitrary** deletions and additions confined to positive steps below \(1/(q-1)\) require no area estimate in the atomless problem.

**Proof in the atomless model.** Rescaling the coordinate by its cumulative distribution preserves cyclic order, including the number of turns relative to the starting point of each walk. Work at uniform coordinate mass. Write \(d_*\) for the support floor. For a typical root \(x\), lift its forward ball into the interval of length one starting there. Let \(b_j\) be the essential supremum of its displacements. For a.e. \(u\in B_j(x)\), almost all its successors lie in \(B_{j+1}\), and all lie strictly after \(u\) in this lift when \(j\le q-2\). This follows by integrating the path to \(u\) followed by its last edge. Choose such a row within \(\epsilon\) of the supremum. At most \(\epsilon\) of its mass can lie below the supremum. Taking \(\epsilon\downarrow0\) proves
\[
 \mu(B_{j+1}\setminus B_j)\ge
 \mu(B_{j+1}\cap\{r>b_j\})\ge d_*.
 \tag{12}
\]
The zero-floor case is immediate. Since \(I_x\) misses \(B_{q-1}\),
\[
 1\ge d_x^-+d_x+(q-2)d_*,\qquad 1\ge 2e+(q-2)d_*\ge qd_* .       \tag{13}
\]
At equality all degrees in both directions equal \(a\) a.e., all inequalities bind, and no later shell fills a hole below \(b_1\). Nor can any point there belong to \(I_x\) on a set of positive mass when \(q>2\). Prepending that edge to a farther edge out of \(x\) would make a two-step path pass one turn. As \(I_x\cup B_{q-1}\) has full mass, the first row fills its initial arc and has length \(a\). The original kernel must equal its support since its floor binds. The converse is immediate.

**Proof in finite order.** Put \(s_x=w_x+q w(O_x)\). For each \(x\) the \(q-1\) rows at \(x,f x,\ldots,f^{q-2}x\) lie in disjoint successive half-open intervals in the lift, and all miss \(x\) and \(I_x\) by freeness. Write \(H_x\) for the leftover mass after removing these rows, \(x\), and \(I_x\). The identity paying for the atoms is
\[
 \boxed{\quad q=\sum_x w_x\left(qH_x+s_x+\sum_{j=0}^{q-2}s_{f^jx}\right)
       +\frac12\sum_{j=1}^{q-2}\sum_x(w_x-w_{f^jx})^2 .\quad}       \tag{14}
\]
Indeed expand the partition at every root, multiply by \(q w_x\), and use \(\sum w_x w(I_x)=\sum w_x w(O_x)\). The diagonal remainder is \(\sum_{j=1}^{q-2}\sum_x(w_x^2-w_xw_{f^jx})\), giving (14) by permutation. Thus even a given nonnegative input comes with an explicit averaging law, \((2w+\sum_{j=1}^{q-2}f^j_* w)/q\), producing a score at most one. Formula (14) is homogeneous with left side \(q(\sum w)^2\) for raw masses.

At positive equality all scores are one and every leftover is empty. As above when \(q>2\), no point strictly between \(x\) and \(f x\) can belong to \(I_x\). It must be in \(O_x\). In the cumulative order of cells of lengths \(w_i\), starting at \(t_i\), the end of the last target cell is
\[
 t_i+w_i+(1-w_i)/q=t_i+a+(1-a)w_i .                                \tag{15}
\]
These ends increase strictly, since successive differences are \(aw_i+(1-a)w_{i+1}\). They are a permutation of the cell ends, so the last index is a constant positive rotation \(d\). Summing the scores gives \(n=1+qd\). The integer matrix \(I+qA\) is invertible since its determinant is \(1\bmod q\), so the uniform solution is unique. Conversely the tight interval passes both tests. At \(q=2\), averaging the scores under \(w\) counts all unordered pairs at most once with coefficient two and adds the diagonal. Equality for positive weights forces a tournament and every score equal. \(\square\)

**Quantitative deletion inequality.** For \(q>2\) let \(\ell(x)=b_1(x)\) be the forward extent of the support, set to zero for a null row. Even at a fractional input the walk condition implies
\[
 \begin{split}
 \int(\ell-a)+\int(P-N)+(q-2)\operatorname {ess\,inf}_x
          \int(P-N)(x,y)\,dy &\le0,\\
 \delta(W)\ge a-\epsilon\quad&\Longrightarrow\quad
             \|W-W_q\|_1\le(2q+1)\epsilon .
 \end{split}                                                       \tag{15a}
\]
In fact none of \((0,\ell(x))\) in the root lift can be in \(I_x\), by the two-step argument. This whole interval, \(I_x\), and the parts of the next \(q-2\) shells beyond the preceding suprema are disjoint. Those parts have mass at least \(\delta(W)\) by (12). Thus \(1\ge\int\ell+e(W)+(q-2)\delta(W)\), the first assertion. It gives \(\int(\ell-a)\le(q-1)\epsilon\). Since \(\ell\ge a-\epsilon\), the added mass is bounded by \(\int(\ell-a)_+\le q\epsilon\), and the deleted mass exceeds the added mass by at most \(\epsilon\). In (14) every hole before the first farthest successor likewise belongs to the leftover. This is the geometric cost of sending mass beyond the jump, even when no particular old path is singled out.

One can relax the permutation hypothesis when the leftover pays for collisions. For any farthest map the last term of (14) must be supplemented by \(\frac12\sum_{j,x}(1-|f^{-j}\{x\}|)w_x^2\), with \(1\le j\le q-2\). Thus nonnegativity on the positive orthant of this corrected quadratic remainder **plus** \(q\sum w_xH_x\) suffices. This follows directly by expanding the squares. Our separations below concern the stated permutation test.

### A signed extension

Take steps in \([-b,D]\) in a fixed lift, with \(b+D>0\) and \((q-1)(b+D)\le1\). Work first at one atomless law, lifting balls into \([-jb,jD]\). For \(1\le j\le q-2\) let \(R_j\) be the limit, as \(\epsilon\downarrow0\), of the essential supremum of positive-step row mass within \(\epsilon\) of the right end of \(B_j\) **among points of the ball**. Let \(L_j\) be the corresponding negative-step quantity at the left end. Let \(h_j^*\) be the essential infimum of internal outgoing mass on \(B_j\). Assume \(d_*>0\). These functions are measurable by taking rational neighborhoods and testing positive section mass. Then
\[
 b_{j+1}^{\rm sh}:=\mu(B_{j+1}\setminus B_j)\ \ge \max\{R_j+L_j,\ d_*-h_j^*\}.                                     \tag{16}
\]
For the first bound use rows approaching the two exposed suprema. Their contributions beyond the ends are disjoint in the enlarged lift, apart from null endpoints. The mass of each discarded interval tends to zero by atomlessness of the coordinate, also after equivalent reweighting. For the second, almost every row in the ball sends outside it only into the next shell. Take the internal infimum.

Consequently either of the following hypotheses gives (2) at this law.

1. The positive and negative proportions of each row are fixed across the space, or more generally \(\int\sum_j(R_j+L_j)\ge(q-2)d_*\).
2. Every indicated ball has zero internal floor. It suffices that zero-winding cycles have zero product integral at all lengths.

Indeed sum (16) and use the incoming exclusion as in (13). In the second assertion, an internal edge between two lifted points has signed step equal to their difference, because the sum of the span and maximal step is at most one, with ties null. An internal cycle would have winding zero. An internal positive floor would give a finite sample without sinks by the sampling proof of §1, which contains a cycle. This contradiction applies at every equivalent law. Thus a signed-band counterexample must support short-range regions with genuinely cyclic internal behavior. The first test still allows such behavior.

## 5. Exact separation of the two boundary regions

Fix \(0<b<a/q\). Allow arbitrary edits only for signed displacements in \([-b,b]\) and positive displacements in \([a-b,a+b]\). Write the resulting profiles \(Z(x,u)=W(x,x+u)\) and \(J(x,u)=W(x,x+a+u)\) for \(|u|\le b\). Extend \(Z\) up to \((q-1)b\) by one on the positive side and \(J\) down to \(-(q-1)b\) by one on the negative side. These extensions are in the undisturbed band. Define the following two separate admissibility conditions.

* For each \(2\le k\le q\), use increments \(u_i\in[-b,(q-1)b]\), \(\sum u_i=0\). The integral of \(\prod_i Z(x+\sum_{l<i}u_l,u_i)\) vanishes.
* Use \(q\) offsets \(u_i\in[-(q-1)b,b]\), \(\sum u_i=0\). The integral of \(\prod_i J(x+(i-1)a+\sum_{l<i}u_l,u_i)\) vanishes.

Integrate in \(x\) and the first \(k-1\) independent offsets in each case, restricting the last to its indicated interval. Denote the admissible sets by \(\mathcal Z_b,\mathcal J_b\). Put
\[
 z(x)=\int_{-b}^b Z(x,u)\,du-b,\qquad
 j(x)=\int_{-b}^b J(x,u)\,du-b .
\]
### Theorem 4. A two-function variational problem

Freeness is exactly the two independent conditions above. The supremum of the excess floor in this neighborhood is
\[
 \mathcal E_q(b)=\sup_{J\in\mathcal J_b}\sup_{Z\in\mathcal Z_b}
                   \operatorname {ess\,inf}_x\{j(x)+z(x)\}.          \tag{17}
\]
For each such \(b\), \(\mathcal E_q(b)=0\) is equivalent to global CH at this cutoff. Separately \(\int z\le0\) and \(\operatorname {ess\,inf}j\le0\). In particular \(\int j\le0\) suffices, as does \(z\le0\) a.e. A sharper sufficient condition, allowing positive mean jump gain, is
\[
 \inf_{E:\,|E|>0}
 \frac{\int_E j+\int_{E\times E^c}1_{0<(x-y)\bmod1<b}\,dx\,dy}{|E|}\le0.
 \tag{18}
\]
For example an interval of length between \(b\) and \(1-b\) with \(\int_E j\le-b^2/2\) suffices.

**Proof.** A closed walk of at most \(q\) steps in \([-b,a+b]\) can have total only zero or one. In the first case no step exceeds \((q-1)b\). In the second case \((q-1)(a+b)<1\), so there are exactly \(q\) steps and each is at least \(a-(q-1)b\). These tests involve disjoint **variable** parts even if their constant extensions overlap. Changing from vertices to successive displacements preserves Lebesgue measure on each branch, which proves the equivalence. Integrating the edits in the two regions gives the row formula exactly. Keeping the old diagonal region gives the second separate bound by Theorem 3 since \(a+b<1/(q-1)\). For \(z\), orientation on internal pairs of any measurable \(E\) gives no positive net internal gain. External gain is bounded by the indicated backward area, proving (18) and the mean bound. For an interval the backward area is a triangle of area \(b^2/2\).

For the reverse reduction take any free atomless child \(F\) of floor \(c\). Split the circle into \(m=qd+1\) consecutive equal slots. Use full joins of steps \(1,\ldots,d\) and a rescaled copy of \(F\) in every slot. Crossing walks compress as in §1. All changes lie within distance \(1/m\) of the two jumps, by comparing the two slot offsets. If the source's within-slot coordinate is \(u\in[0,1)\), the exact two gains for \(1/m<b\) are
\[
 z=\frac{d_F(u)-(1-u)}m,\qquad j=\frac{1-u-a}m,
 \qquad \delta(W)-a=\frac{c-a}m .                                \tag{19}
\]
The old row spends \((1-u)/m\) within its own slot, and the new exterior spends \(d/m\). This proves (19), hence (17) detects every strict violation. The old circle attains zero. In fact \((\alpha-a)/m\le\mathcal E_q(b)\le2b\). Arbitrarily small \(L^1\) balls suffice since the two strips have combined area at most \(4b\). \(\square\)

This shows why a uniform bound on **absolute** row and column edit masses, a fixed small area, or a fixed positive upper bound on the width of both regions does not evade the localization argument. Even finite step kernels suffice as possible witnesses by §1. For a fixed finite child the number of intervals per row of this presentation is bounded independently of \(m\), since there is one exterior arc and a fixed number of interior pieces. Allowing that bound to depend on the child is important.

## 6. Minimum boundaries and the exact cost of D93

For a fixed support and law write
\[
 N(F)=\{v:\int_F S(u,v)d\mu(u)>0\},\quad G_x(F)=F\cup O_x\cup N(F),
 \quad c_x(F)=\mu(G_x(F)\setminus F).
\]
The letter \(N\) here denotes a set image. Minimize over \(F\cap I_x=\varnothing\), with minimum \(\kappa_x\) and least minimizer \(K_x\). Write \(\partial_x=G_x(K_x)\setminus K_x\) and define
\[
 M(x,y)=1_{O_x\cap K_x}(y),\quad
 D(x,y)=M(x,y)1_{x\notin N(K_y)},\quad R=M-D,\quad
 L_x=\mu\big(\partial_x\setminus((O_x\setminus K_x)\cup R^x)\big),
 \tag{20}
\]
where \(R^x=\{u:R(u,x)=1\}\). Put \(g_x=d_x-\kappa_x\), \(C_x=1-d_x-(q-1)\kappa_x\), \(C_x^0=C_x-a_x\). Bars denote integration.

**Existence and measurability used in this and the next section.** The same construction works for measurable lower and forbidden pins \(P,Q\) with \(P\cap Q=\varnothing\) and any bounded nonnegative cost density \(w_x(y)\). Work in two weak \(L^2\) unit balls. Impose
\[
 0\le u\le v\le1,\quad u(z)\le v(y)\text{ on a.e. edge }(z,y),
 \quad u|_P=1,\quad u|_Q=0,\quad v|_{O_x}=1 .
\]
These are closed convex constraints, using a pointwise convergent subsequence for strong closure. The balls are weakly compact metrizable by separability and reflexivity. Minimize \(\int w_x(v-u)\), then \(\int u\). For common levels \(F_t=\{u>t\}\), \(G_x(F_t)\subseteq\{v>t\}\) a.e. by Fubini. Integration over \(t\) and the feasible indicator pairs show that almost all levels solve both set minimizations. The cost is submodular because expansion preserves unions and maps intersections into intersections. Intersecting two minimizers therefore shows that a minimum-mass optimizer is contained in every optimizer. Consequently \(u\) is unique, even with vanishing prices, and is its indicator.

For detail on selection, regard the pin indicators and price as strong \(L^2\) parameters. The feasibility graph is closed by strong-weak pairing. On any fixed weakly closed restriction on \(u\), the minimum of primary cost plus \(t\int u\) is lower semicontinuous by compact projection, taking \(+\infty\) for infeasibility. On feasible parameters the right derivative at zero gives the smallest secondary value on the primary face. Testing a secondary minimizer gives the upper bound, and compactness of perturbed minimizers gives the reverse. Thus both values are Borel. Comparing the two restricted values with the unrestricted ones tests membership of the unique \(u\) in every closed set, proving Borel dependence. Weak and norm Borel structures agree here, since norms are weakly lower semicontinuous and the space is separable. Simple-function approximation in \(L^2\) and a subsequence converging on the product give a joint version. Images and balls are measurable by integration. Integrable prices independent of the root before discounting follow for values by truncation, with uniform error bounded by the \(L^1\) tail.

**Accounting.** The empty cut gives \(g\ge0\). Each incoming marked edge of \(R\) lies in the boundary and is disjoint from \(O_x\) by orientation. Thus
\[
 g_x+L_x=M1(x)-R^*1(x),\qquad
 |D|-\bar L=\bar g,\qquad qe-1=(q-1)(|D|-\bar L)-\bar C .          \tag{21}
\]
The ball increments after the first cost at least \(\kappa_x\), since \(B_j\) misses \(I_x\) for \(j<q\) and expands to \(B_{j+1}\). This proves \(C^0\ge0\). The cut \(X\setminus I_x\) gives \(\kappa_x\le d_x^-\). In particular any positive mass of rows with \(d>d^-\) defeats the uncompensated test. More fundamentally that test asks for \(g=0\) a.e.

### Proposition 5. D93 and its high-density substitutions

Use \(m\ge2\) blocks, each obtained by splitting zero in \(I(2q+1,2)\) into a source \(z_i\) and a sink \(z_{i+1}\) shared with the next block cyclically. In particular \(2q\to1\) stays inside. Set \(N=m(2q+1)\). For uniform counting probability or the corresponding equal-cell step support the following entries have common denominator \(N^2\).

| Quantity | Numerator |
|---|---:|
| \(\lvert D\rvert\) | \(2m\) |
| \(\bar L\) | \(m\) |
| \((q-1)(\lvert D\rvert-\bar L)\) | \((q-1)m\) |
| \(\bar C\) | \(N(N-2q)+(q-1)m\) |
| \(\bar C-(q-1)(\lvert D\rvert-\bar L)\) | \(N(N-2q)\) |

Both degrees are \(2/N\), and the finite shifted value is \(1/m\). For any positive integer \(d\) and free child \(F\) in equal slots of \(I(t,d)\), \(t=qd+1\), the support \(X=I(t,d)[F]\) satisfies
\[
 d_X(x)=\frac{d+d_F(x)}t,\quad \kappa_X(x)=\frac{d+\kappa_F(x)}t,
 \quad (|D_X|,\bar L_X,\bar C_X,qe_X-1)
      =\frac1t(|D_F|,\bar L_F,\bar C_F,qe_F-1).                      \tag{22}
\]
Thus all entries in the table scale by \(1/t\). This gives doubly regular examples arbitrarily close to \(a\) from below with strictly positive uncompensated excess. For the atomless step child the substituted supports also approach the circle in \(L^1\) by (19).

**Proof.** In the split ring step one spans a directed cycle, both degrees are two in counting units, and projection to the unsplit interval proves freeness. At a connector the entire next interior has boundary the next connector, of size one. Zero is impossible by strong connectivity and the forbidden predecessor. The odd and even paths to the next connector have disjoint interiors covering the block. If the connector is excluded, a unit boundary must hit both paths at their common endpoint, so both interiors are included. If included, continuing from it to a forbidden predecessor already forces a boundary outside this interior. Again the paths force the whole interior. At an interior root, use in the unsplit circle the two returns with offset lists \(1,3,\ldots,2q-1\) and \(2,4,\ldots,2q\) from that root. Exactly one uses zero. Route that occurrence around the other blocks from the sink back to the source. The resulting disjoint interiors force two boundary vertices since each last predecessor is forbidden. Thus the empty cut minimizes there. Only connectors mark, both marks belong to \(D\), and one unit of \(L\) remains at each connector. Summing the defining \(C\) proves the table. Equal row and column strategies give the value. On an independent-cell step support a cut touching a cell can fill it without increasing cost, since the images are unchanged and the cell is already in the expansion. With positive prices an optimal cut cannot leave a positively touched cell partially empty. This proves the same computation there.

For (22) take the root slot as zero. The preceding \(d\) slots are forbidden, so no external cut member can expand into slot zero. For each \(r=1,\ldots,d\), consider the slots \(r,r+d,\ldots,r+(q-1)d\). The first wholly missed slot costs its entire mass, since it is pinned in the expansion or has a positively touched predecessor. These \(d\) lists are disjoint and end in forbidden slots. Using no external cut members attains the lower bound, independently of the internal minimum. Hence the least cut stays inside, all external pins are unmarked, and all marked relations and leftovers scale as stated. Direct substitution gives the last two entries. \(\square\)

## 7. Certificate B. Extending the backward pins past collisions

Fix an integer horizon \(H\ge q+1\), write \(K=H-1\), and reserve \(I_x\) in full. For \(0\le j\le q-1,\ s\ge1,\ j+s\le K\), set
\[
 Y_s=I_x\cup(B_s^-(x)\setminus B_{K-s}(x)),\qquad
 \Lambda_{j,s}=\min_{B_j\subseteq F\subseteq X\setminus Y_s}
       \mu\big((G_x(F)\setminus F)\setminus I_x\big),\qquad
 A_H=d^-+\sum_{j=1}^{q-1}\Lambda_{j,K-j}.                            \tag{23}
\]
Subtracting the common \(B_{K-s}\), rather than the row-dependent lower pin at each entry, keeps the forbidden sets nested. The root and law are suppressed. For distance use the least **positive** path length in (1), infinity if absent. Define
\[
 V_H(x,y)=1_{y\in I_x}+
 1_{\{2\le i=\mathrm{dist}(x,y)\le q,\ 2\le l=\mathrm{dist}(y,x),\ i+l\le H\}} .
 \tag{24}
\]
The first alternative is disjoint from the second. Write \(V_H^*\nu(y)=\int V_H(x,y)\,d\nu(x)\).

### Theorem 6. Supermodularity, compensation and exact worst prices

The array is nondecreasing in each index and supermodular on its domain. Its diagonal values are nondecreasing as the horizon increases. With \(A_{q+1}\) equal to the second diagonal bound of Pillar 38,
\[
 (q-1)\kappa\le A_{q+1}\le A_H\le1-a_x-d_x,\qquad
 C_x^0=\underbrace{A_H-(q-1)\kappa_x}_{P_H}
       +\underbrace{1-a_x-d_x-A_H}_{Z_H}.                            \tag{25}
\]
For any probability row law \(\nu\ll\mu\), with column prices \(w>0\), \(\int w=1\), all pins retained from the given support,
\[
 \boxed{\quad
 \inf_w\int [A_H^w-(q-1)d^w]d\nu
 =\operatorname {ess\,inf}_{y\sim\mu}
       [V_H^*\nu(y)-(q-1)S^*\nu(y)] .\quad}                          \tag{26}
\]
**Certificate B** uses \(H=q+2\) and an equivalent row probability \(\nu\) with the columns in (26) nonnegative. It proves weighted (2). At \(H=q+1\) the columns are precisely Pillar 38's \(V_2\) test. The first version there is no stronger, since its last return position is contained in \(I_x\).

For a single cost law and any regular support, the following is a sufficient repaired excess inequality.
\[
 \int P_H\,d\nu\ \ge\ (q-1)\int g\,d\nu
 \quad\Longrightarrow\quad (q-1)(|D|-\bar L)\le\bar C .            \tag{27}
\]
In the finite uniform regular case it even yields \(1/n+qe\le1\). A nonnegative right-hand test in (26) supplies the premise for every price. Without regularity it supplies the minimum-score inequality.

**Proof.** The pins in (23) are compatible by \(B_j\cap I_x=\varnothing\) and \(B_j\subseteq B_{K-s}\). The sets \(Y_s\) increase with \(s\). Monotonicity follows. For \(j\le j',s\le s'\) with the upper corner feasible, intersect and unite optimizers at \((j,s),(j',s')\). The intersection is feasible at \((j,s')\), the union at \((j',s)\). Submodularity of the discounted cost gives
\[
 \Lambda_{j,s}+\Lambda_{j',s'}\ge\Lambda_{j,s'}+\Lambda_{j',s}.
\]
For fixed \(j\) on the diagonal the forbidden pin grows with \(H\). At \(H=q+1\) it is \(B^-_{q-j}\) by freeness. When \(j\le q-2\) the expansion misses \(I_x\), since \(F\) avoids \(B^-_2\) and \(O_x\) misses \(I_x\). Thus the discount has no effect. At the last pin the exterior of \(I_x\) costs zero after discounting. Together with \(d^-\ge\kappa\) this proves the lower bound and the old diagonal identification. Using \(F=B_j\) charges at most \((B_{j+1}\setminus B_j)\setminus I_x\), disjoint from the reserve, first row and root atom. This proves (25).

In more detail, put \(U=B_{j+1}\setminus I_x,\ T=Y_{K-j}\setminus I_x\). Every expansion contains \(B_{j+1}\). Using \(B_j\) and the complement of the forbidden set as competitors gives
\[
 w(U\cap T)\le\Lambda_{j,K-j}^w\le\min(w(U),w(T)).                 \tag{28}
\]
The intersection is precisely the position \(i=j+1\) in (24), since it omits \(B_j\) and \(l\le H-i\). The lower bound summed with the reserve proves one direction of (26). At point prices both bounds coincide. For atomless prices use refining finite partitions generating the column sigma field. On each cell take its normalized restriction. The averages of each indicator in (28) converge in \(L^1(\nu\otimes\mu)\) to that indicator. Indeed finite sums of rectangle indicators with a column set from the partition algebra are dense by the monotone class argument, and averaging contracts \(L^1\). The same argument applies to the two oriented incidences. Choose a common subsequence with summable errors, giving convergence for almost every column after integrating absolute errors in the rows. The minimum of two indicators is their product. Mixing in a vanishing amount of the original law makes prices positive and changes each bound by at most the mixture weight. This proves the other direction.

Finally the root excess satisfies
\[
 a_x+qd_x-1=(q-1)g_x-P_H(x)-Z_H(x).
 \tag{29}
\]
The premise in (27) is exactly \(\int(A_H-(q-1)d)d\nu\ge0\). Integrating (29) gives a nonpositive average. For constant \(d\) this implies \(qe\le1\), and (21) gives (27). In general the minimum is at most the average. This proves all assertions. \(\square\)

### Equality and use of the extra positions

For a binary support and a passing equivalent \(\nu\), positive equality at law \(w\mu\) is equivalent to all three of the following conditions.

1. Almost every distinct pair is covered by the outgoing row or by (24).
2. Every column inequality is tight a.e., equivalently under condition 1, \(\nu\{y\}+q\nu(I_y)=1\).
3. The positive law equalizes every row, \(w\mu\{x\}+q\int_{O_x} w\,d\mu=1\) a.e., where \(w\mu\{x\}\) means the atom mass of that law.

Indeed the score average is bounded by integrating \(S+V_H\le1-1_{x=y}\) and the column inequalities. With positive weights equality leaves no nonnegative slack in either, and equivalence of the row law forces equality on rows. Conversely the listed conditions suffice. At the cut level all the bounds between the forced positions and the available shells must bind, with \(Z_H=0\). For a fractional original kernel the positive equality also forces \(W=S\), by integrating the nonnegative discrepancy against the two equivalent laws. In finite order this is a structural and algebraic decision rule. First check the return cover, then compute the unique candidates \((I+qA)^{-1}\mathbf1\) and \((I+qA^\top)^{-1}\mathbf1\) and check positivity and unit sums. Invertibility follows from the determinant congruence in §4. Under the first two conditions the first candidate automatically sums to one by pairing. The same proof gives a sufficient certificate with a non-equivalent row law, but only its tested rows must bind.

The new positions are not merely bookkeeping. For example a directed cycle of length \(q+2\) has no old middle positions. The enlarged test sees the entire complement of the root and successor. Under uniform probabilities its column slack is \(1/(q+2)\), whereas the old second slack is \((2-q)/(q+2)\). The next section retains the gain under simultaneous irregularity, primality and failure of uniform averaging.

## 8. Strict comparisons on strong prime graphs

A module is a set whose members have identical incidences in both directions with every outsider. Prime means that only singletons, the empty set and the whole set qualify. A normal adjacency matrix would have equal in- and outdegrees at each vertex by comparing the diagonals of \(AA^\top\) and \(A^\top A\).

**The unavoidable endpoint.** At \(q=2\) the second column test in Pillar 38 allows arbitrary row probabilities and has matrix \(A^\top-A\). A skew matrix has value zero by finite minimax, since pairing a law with itself gives zero. Thus every finite digraph passes that test. A separation from both original tests at this endpoint is impossible. This observation does not guarantee an everywhere positive row law. Our two stated certificates separate in finite order even at this endpoint.

### Theorem 7. Two separating families

| Family | A, Theorem 3 | B, Theorem 6 | Uniform dual | \(\lvert D\rvert\le\bar L\) at uniform law | Pillar 38 (27), first / second |
|---|---|---|---|---|---|
| Forward steps with one extra target | yes | no | fails | fails | fails / fails for \(q>2\) |
| Unequal layers with an internal cycle | no | yes | fails | fails | fails / fails for \(q>2\) |

Each row is an infinite family at every cutoff. The graphs are strong, prime, irregular on both sides and nonnormal. For the first family the farthest successor permutation has mean advance **greater** than \(1/q\) on every cycle, so the natural farthest-cycle winding bound alone does not explain the certificate.

**First construction.** Let
\[
 L=3q,\quad K\ge24q+10,\quad b=KL,\quad c=4L,\quad n=(q-1)b+c .
\]
Use integer parameters and \(\mathbb Z/n\). Start with steps \(1,\ldots,L,b\), remove the arc \(1\to5\), and add
\[
 -h\to0\qquad (12L<h<b,\quad -h\not\equiv1\pmod L).                \tag{30}
\]
Unit steps ensure strength. The last map is \(i\mapsto i+b\), with \((q-1)b<n<qb\), proving the walk condition and the claim about mean advance.

In fact the girth exceeds \(q+2\). A shortest offending cycle would use at most one extra arc since all enter zero. Its advance is \(rn\) with \(1\le r\le3\), since \((q+2)b/n<4\). Write \(k\) for the number of \(b\)-steps. Since \(rc\le12L<b\), \(k\le r(q-1)\). If \(k\le r(q-1)-2\), the remaining steps supply less than \(b+(q+2)L<2b\). If \(k=r(q-1)-1\), one extra arc and at most three other small steps supply less than \(b+4L\), also impossible without an extra arc since then at most four small steps remain. Finally if \(k=r(q-1)\), at most three small steps supply less than \(rc\), while an extra arc alone exceeds it.

For primality choose a pair \(i,i+j\) of a module in the direction with \(1\le j\le n/2\). When \(2\le j\le3\), the intermediate successor of \(i\) is forced by opposite incidences. For \(j\ge4\) consider \(i+1,i+2,i+3\). The other endpoint can send to at most two of these, by step \(b\) and the extra target zero. An unmatched successor must be in the module, giving a pair at distance at most three. Thus any nonsingleton module contains consecutive points. From \(i,i+1\) force \(i-L\), which sees just the first, since step \(L+1\) is absent. Then force \(i-1\) by the opposite incidences from \(i-L\) and to \(i\), using \(L-1>4\). This propagates all around the circle.

There are \(b-12L-K+11\) extra arcs, by counting the one excluded residue per period. At zero the indegree is \(b-11L-K+12\), and
\[
 1+q(b-11L-K+12)-n=1+(L-q)K-11qL-4L+12q>0 .
\]
Its outdegree is \(L+1\). At any extra tail the outdegree exceeds the indegree, using the fact that the only changed indegrees occur at zero and five. This proves irregularity and both elementary failures by (21).

No positions of total length at most \(q+2\) occur, so \(V_{q+2}=V_{q+1}=A^\top\), while the old first version is zero. Put \(u_i=1_{i\equiv1\pmod L}\). Then
\[
 (Au)_i=1+u_i,\qquad (A^\top u)_i=1+u_i-1_{i=5}.                    \tag{31}
\]
The short steps hit each residue once, \(b\) preserves residues, and the extra arcs meet zero prices at both ends. The removed edge is from a priced tail to an unpriced head. Pair the required columns with \(u\). The resulting row vector of payoffs has entries \((2-q)(1+u_i)-1_{i=5}\). They are all strictly negative for \(q>2\). At \(q=2\) they have strictly negative mean under every positive row law. This proves failure of B and the asserted comparisons, allowing zero row weights in the original tests where claimed. The first version fails at every cutoff by positive outdegree.

**Second construction.** Put \(h=q+2,\ k\ge\max(9,h+1)\). There are \(h\) cyclic layers. Ordinary layers are copies of \(\mathbb Z/k\), and layer zero consists of \((a,s)\), \(a\in\mathbb Z/k,\ 0\le s<4\). Use all arrows to the next layer with these omissions.

| Type | Omitted pairs |
|---|---|
| ordinary to ordinary | equal labels |
| last to zero | \(a\to(a,s)\) |
| zero to first | \((a,s)\to a+s\) modulo \(k\) |

Inside zero add a directed cycle in increasing cyclic order on \((1,0),\ldots,(k-1,0)\). Its length is at least \(h\). Any other cycle takes at least \(h\) crossing steps. Every two consecutive cross joins compose to the full relation. In an ordinary intermediate layer at most two labels are excluded, and in the large layer at most eight. Thus every distance between layers of forward separation \(2,\ldots,h-1\) is exactly that separation, and the graph is strong with girth \(h\).

A module in one layer has size at most one since the omitted predecessor and successor labels distinguish the elements, including the pair \((a,a+s)\) at zero. For a mixed module consider any member in a layer other than the last. All its cross successors are forced inside, since a member of another layer cannot send to any of them, the target layer being ordinary. Starting from a non-last member this propagates through to the last. To force cross successors of a last-layer member we need a comparison member outside both the last and zero. If the starting pair was confined to these two layers, the zero member already forced members of the first. Otherwise such a comparison member is present. Now every cross successor is forced throughout, hence the full graph by connectivity of the cross joins.

The total order is \((q+5)k\). At the first layer indegree is \(4(k-1)\), exceeding \(((q+5)k-1)/q\), and outdegree is \(k-1\). The last layer reverses these counts. This proves the elementary failures and irregularity. A successor permutation is impossible because all \(4k\) members of layer zero together have at most \(k+(k-1)\) distinct successors. There is also a geometric obstruction at \(q>2\). Label zero of the last layer sends to every vertex of the added cycle. With that label as origin, the two-step walk condition would force strictly increasing positions around the cycle.

Take \(\nu\) uniform on layers and conditionally uniform within each. Every vertex has equal incoming and outgoing \(\nu\)-mass
\[
 d_x^\nu=d_x^{-,\nu}=\frac{k-1}{kh}+\frac{1_{x\text{ on the added cycle}}}{4kh}<1/h.    \tag{32}
\]
There are no \(q+1\) returns. Thus (32) as a column price defeats both old tests for \(q>2\) and the first for all \(q\). But each column now has all \(q-1\) layers at separations \(2,\ldots,h-2\) in its middle positions, with reverse distances completing \(h\). Their total \(\nu\)-mass is \((q-1)/h\), strictly more than the required \((q-1)d_x^{-,\nu}\). This proves B. \(\square\)

For equal-cell atomless step kernels the two positive tests on their respective families persist. In the first example crossing lifts change the total displacement by less than one label unit by telescoping, so the walk condition holds. In the second, lift the positive layer law by uniform conditional measures. The column obstructions transfer by cell averaging. For \(q>2\) the dominated-cycle obstruction transfers by independent sampling of representatives in the indicated cells. The finite primeness claim applies to the unsplit graphs.

## 9. Restrictions on regular maximizers

### What the earlier mixing statement says

Here is the precise scope of the input in [Pillar 26, Theorem 3 and its uniformity paragraph](../astra_datg26_continuum_extremizer_u0_and_variational_allq_strike/report.md). For an out-regular maximizer \(U\) of degree \(\alpha\), let \(P=T_U/\alpha\). That report gives an invariant probability density \(\pi>0\) a.e. and constants \(C_q<\infty,\rho_q<1\) uniform at fixed cutoff with
\[
 \operatorname {ess\,sup}_{x,y}|P^{[n]}(x,y)-\pi(y)|\le C_q\rho_q^n,
 \qquad n\ge2 .                                                     \tag{33}
\]
Its general exclusion of cyclic gradings invokes an external bipartite theorem. We record (33) to locate the spectral question. **None of the proofs here uses (33) or that external result.** The natural spaces for exponential decay are the quotient by constants and the invariant hyperplane \(\int f\pi=0\). Indeed (33) bounds the operator difference in \(L^2\) by its kernel bound and hence bounds powers there. The usual \(\mu\)-mean-zero subspace is invariant exactly when \(P^*1=1\), as follows by pairing with every mean-zero function. A one-step singular norm bound below one does not follow from an exponential bound with a prefactor.

For clarity, the variational dual has a different equation. Reweighting a maximizer by any positive probability density preserves freeness. On a regular maximizer, testing \(1\pm th\) for bounded mean-zero \(h\) therefore gives \(\operatorname {ess\,inf}T_U h\le0\le\operatorname {ess\,sup}T_U h\). Subtracting the mean gives the corresponding comparison to \(\alpha\int h\) for arbitrary bounded \(h\). By separation in \(L^1\), \(\alpha1\) belongs to the norm closure of \(\{T_U^*p:p\ge0,\int p=1\}\). Otherwise a bounded separating function would contradict that comparison. This proves the approximate dual assertion. Stationarity is \(T_U^*\pi=\alpha\pi\), and the same density solves the exact constant-output dual equation only if \(\pi=1\). No exact density or double regularity is assumed.

For any positive-measure restriction \(E\) in an atomless space, normalization gives
\[
 \operatorname {ess\,inf}_{x\in E}\int_E U(x,y)d\mu(y)\le\alpha\mu(E).\tag{34}
\]
A maximizer thus has no nontrivial absorbing set. For a binary regular maximizer with \(\alpha>a\), (29) gives the pointwise restriction
\[
 (q-1)g_x=q\alpha-1+P_H(x)+Z_H(x),\qquad
 (q-1)\alpha-A_H(x)\ge q\alpha-1.                                 \tag{35}
\]
Consequently every row probability sees a deficit at **every** horizon. The mean of its column expression in (26) is at most \(1-q\alpha\), by the lower bound of (28). At a general binary law with \(e=a-\epsilon\), (21) gives the exact identity \(\bar C=(q-1)\bar g+q\epsilon\). In (25) the observable part \(P_H\) increases with the horizon. The slack \(Z_H\) cannot be credited a second time.

### Theorem 8. A lower bound for every signed polynomial of short powers

Let \(P\) be any bounded Markov density supported on \(S\), with tail integrals one. For \(1\le m<q\) put \(K_i=P^{[i]},\ h_i(y)=\int K_i(x,y)d\mu(x)\), \(1\le i\le m\). Let \(G\) be the Gram matrix in \(L^2(\mu^2)\) of \(K_i(x,y)-h_i(y)\). Write \(b(y)=\mu B_{q-m}(y)\). Then
\[
 G\succeq\int\frac{b(y)}{1-b(y)}h(y)h(y)^\top d\mu(y).             \tag{36}
\]
Use zero on \(b=1\). A computable minorant for \(b\) is \(d+\sum_{j=1}^{q-m-1}\Lambda_{j,H-1-j}\). For a regular atomless maximizer one further has \(b\ge1-(1-\alpha)^{q-m}\). Thus every real polynomial \(p(z)=\sum_{i=1}^m c_i z^i,\ p(1)=1\), satisfies, with \(J\) the averaging projection,
\[
 \|(I-J)p(P)\|_{\rm HS}^2
 \ge\big((1-\alpha)^{m-q}-1\big)
       \big(1+\|p(P)^*1-1\|_2^2\big).                               \tag{37}
\]
In a supercritical model the factor on the right is strictly greater than \((q/(q-1))^{q-m}-1\). This restriction survives minimization over signed coefficients. Even without maximality, finding such a polynomial with left side at most \((1+\|p(P)^*1-1\|_2^2)/(q-1)\) proves the unshifted floor bound at that law.

**Proof.** For a.e. column \(y\), every \(K_i(\cdot,y)\) vanishes on \(B_{q-m}(y)\) by the cycle tests. On its complement split it into its mean \(h_i/(1-b)\) there and a residual with integral zero there. If the complement is null all \(h_i\) vanish. After subtracting the full mean the constant-piece Gram matrix is \(b h h^\top/(1-b)\). The remainder is exactly the Gram matrix of the residuals extended by zero, proving (36) with equality precisely on combinations with vanishing residual. The shell bound follows by the individual shell comparison in (25). On \(B_j\) every outgoing edge lands in \(B_{j+1}\) at a typical root. Thus (34) gives \(\mu B_{j+1}-\mu B_j\ge\alpha(1-\mu B_j)\) using the regular row mass, also for fractional \(U\) with balls of its support. Start at \(\mu B_1\ge\alpha\) and iterate. Pair (36) with \(c\), using \(\int p(P)^*1=1\). This proves (37). At any law with floor above \(a\), \(b\) is uniformly above \(a\), proving the last assertion. \(\square\)

For example take \(P=U/\alpha\), \(\sigma=\|(I-J)P\|_{2\to2}\). Since \(PJ=J\), \((I-J)P^m=((I-J)P)^m\). Its squared Hilbert–Schmidt norm is at most \(\sigma^{2m-2}(1/\alpha-1)\), using \(U^2\le U\) pointwise and \(\|P^*1\|_2\ge1\). Hence supercriticality requires
\[
 (q-1)\sigma^{2m-2}>(q/(q-1))^{q-m}-1\qquad(1\le m<q).            \tag{38}
\]
The short-time lower bounds and the long-time conclusion (33) refer to different ranges of powers.

### Theorem 9. Quantitative finite-rank exclusion, including fractional kernels

Let \(W\) be free and atomless with floor \(d\), and \(T\) a real kernel of operator rank at most \(r\) with \(\|T-W\|_\infty\le\epsilon\). Then
\[
 \boxed{\quad \alpha-d+2\epsilon\ge
       \frac{1}{\sum_{j=1}^{r+1}\alpha^{-j}}
       \ge\frac{1}{\sum_{j=1}^{r+1}q^j}.\quad}                      \tag{39}
\]
Thus even an arbitrary fractional maximizer, without choosing the special lift of Pillar 26, has a uniform approximation gap at each fixed rank.

**Proof.** Factor \(T(x,y)=u(x)\cdot v(y)\) with bounded real features in dimension at most \(r\). For example choose an orthonormal basis of its operator range. Each basis member is a bounded image of an \(L^2\) function, and the coefficient functions come by applying the adjoint to those members, hence are bounded too. The expansion agrees as a kernel by testing on a countable dense set. Take the compact support of the joint feature law. On it every feature row paired with the mean column has value at least \(d-\epsilon\), by continuity. The dot product is at most \(1+\epsilon\) everywhere on the support square. The relation \(u\cdot v'>\epsilon\) on these types admits no closed walks of lengths up to \(q\), loops included. Otherwise choose open neighborhoods preserving the strict inequalities and sample independently in them, using two occurrences for a loop. This contradicts the cycle integrals.

The mean column is a convex combination of \(n\le r+1\) actual support columns. Indeed any finite combination of more points reduces by an affine dependence, moving coefficients to the first zero. Compactness of the resulting bounded-size combination space then includes the mean by approximation. Select the corresponding joint types and form their threshold graph \(A\). Order the positive coefficients \(w_1\ge\cdots\ge w_n\). Since \(u_i\cdot v_j\le A_{ij}+\epsilon\), every row has \((Aw)_i\ge d-2\epsilon\).

Set \(T_k=\sum_{i>k}w_i\). Restrict to the first \(k\) vertices and fill their cells with kernels of floor approaching \(\alpha\). By the proof in §1 and the definition of \(\alpha\),
\[
 \alpha(1-T_k)\ge d-2\epsilon-T_k+\alpha w_k .
\]
With \(E=\alpha-d+2\epsilon\) this gives \(T_{k-1}\le(E+T_k)/\alpha\). Iterate from \(T_n=0\) to \(T_0=1\) to obtain (39). \(\square\)

### Theorem 10. Full oscillation among the nearly binding rows

For any maximizer, even fractional, let \(S\) be its support. For every \(\eta>0\) and every finite measurable partition of \(\{x:d_S(x)<\alpha+\eta\}\), some positive part \(E\) satisfies
\[
 \operatorname {ess\,sup}_{x,x'\in E,\ y\in X}|W(x,y)-W(x',y)|=1.     \tag{40}
\]
Indeed for every \(0<\tau<1\) some part has positive triple mass with \(W(x,y)>1-\tau\) and \(W(x',y)=0\). Thus the row family cannot be relatively compact in essential sup norm. This excludes continuous kernels on compact metric probability supports and kernels extending continuously to the closures of the rectangles of a finite product partition. A jump along a moving curve need not meet this hypothesis.

**Proof.** For bounded mean-zero \(h\), testing the equivalent laws \((1+th)\mu\) gives \(\operatorname {ess\,inf}T_S h\le0\), since \(d_S\ge\alpha\) a.e. Test also \(-h\). The separation argument above supplies densities \(p_n\) with \(T_S^*p_n\to\alpha1\) in \(L^1\). Thus \(\int p_n(d_S-\alpha)\to0\).

Suppose the triple mass vanishes on every part \(E_i\) for some \(\tau>0\). Write \(C_i\) for the set of columns where a positive measure of \(E_i\) has entry above \(1-\tau\). By Fubini almost every support row in \(E_i\) contains \(C_i\), and its support outside \(C_i\) has mass at most \((d_S(x)-\alpha)/\tau\), since each such entry loses at least \(\tau\) relative to one. The \(p_n\)-mass outside the partition tends to zero. Passing to limits of its part masses gives a probability vector \(p\) with \(\sum p_i1_{C_i}=\alpha1\) a.e., by the integrated error bound. Discard zero entries.

Sample a representative \(x_i\) independently in each remaining \(E_i\). The matrix \(A_{ij}=1_{C_i}(x_j)\) is a.s. free on distinct vertices. Its diagonal vanishes too, since any positive part of \(E_i\cap C_i\) would give reciprocal edges throughout its square. Every column receives exactly \(\alpha\) under \(p\). Thus the transpose has floor \(\alpha\) at positive weights in finite order. Filling every cell by the circle increases that floor by at least \(a\min p_i>0\), a contradiction. Letting \(\tau\downarrow0\) and using finiteness gives (40). A finite essential sup net of radius less than half would give a forbidden measurable partition by assigning each row to the first covering ball. Membership is measurable by integrating the sets where the pointwise distance exceeds a rational threshold. The continuity examples have such nets by uniform continuity on finitely many compact rectangles. \(\square\)

### Theorem 11. Sharp exclusion at row VC dimension one

Say the row system has essential VC dimension at most one if for almost every pair of columns at least one of the four patterns \(00,01,10,11\) has zero row mass. In finite order no pair may exhibit all four patterns. Then
\[
 \delta(S)\le\frac1{q+1}                                             \tag{41}
\]
at every law, sharply even in the atomless model. In finite order also \(v_q\le1\). A positive shifted equality law occurs exactly on a singleton or a directed \((q+1)\)-cycle with uniform weights.

**Proof of (41).** Suppose a finite counterexample, and among induced counterexamples take a smallest one. The four-pattern condition is hereditary. For \(N=A-J/(q+1)\), with \(J\) the all-ones matrix, there is a positive probability \(w\) with \(Nw>0\). Any zero coordinate would allow restriction. If \(Nz\ge0\) and \(z\) had a negative coordinate, move from \(w\) along \(z\) to the first zero coordinate. The image is still strictly positive, so normalization gives a smaller witness. Applying this to both signs of a kernel vector proves invertibility and then \(N^{-1}\ge0\). Normalizing \(N^{-1}1\) and \(N^{-\top}1\) gives strictly positive laws \(w,p\) with \(Aw=A^\top p=c1\) for a common \(c>1/(q+1)\). By orientation \(c=w^\top Aw\le(1-\sum w_i^2)/2<1/2\).

Thus any two incoming sets of \(p\)-mass \(c\) have a common outside row. If they intersect they must be nested by the forbidden four patterns, hence identical by equal positive mass. The distinct outgoing rows are consequently disjoint. There are \(r\le1/c<q+1\) of them. Group vertices by identical row and send each class to the classes its row meets. Every class has an exit. A class cycle lifts by choosing each vertex in the preceding row's intersection with its class. This contradicts freeness.

For an atomless sample a missing pattern cannot appear on an independent third row, but the two diagonal rows require care. They cannot supply \(11\). A new \(10\) at row \(z\) on columns \(y,z\) would require \(z\in I_y\) and \(I_y\subseteq I_z\) modulo null sets. For fixed \(y\) the set of such \(z\) is null, since otherwise each such \(I_z\) contains that set modulo null sets, contradicting orientation on its square. Interchange the roles for \(01\). A new \(00\) at row \(y\) requires \(y\notin I_z\) and \(I_y\cup I_z\) conull. For fixed \(z\) this set of \(y\)'s again lies in each such \(I_y\) modulo null sets, impossible on positive mass. The other case is symmetric. Thus finite samples a.s. preserve the condition. Apply §1. Balanced independent-cell blow-ups of the directed \((q+1)\)-cycle attain the bound, since incoming sets are disjoint or identical.

**Shifted proof.** If a strict failure exists pass to a minimal induced one, so an optimal column law \(w\) is positive. In the equality problem use the given positive law. Suppose the order is at least two and \(v\ge1\) is the value. There are no sinks. Minimax and positivity of \(w\) give a row law \(p\) with
\[
 p(I_y)=(v-p_y)/q,\qquad
 v\le w^\top(I+qA)w\le q/2-(q/2-1)\sum w_i^2 .                     \tag{42}
\]
Every \(p_i\le v/q\) since it sends to some vertex. When \(q=2\), equality in (42) forces a tournament and every row binds, so \(p=w\) works by transposition. In that case the order is at least three and \(p_i+p_j<1\) for distinct indices. Therefore in all cases two incoming sets have total price strictly below one, and \(p_i+p_j<v\) for distinct indices. The sets are nonempty and laminar. Two disjoint sets \(I_i,I_j\) cannot be contained in a third \(I_k\), since \(2v-p_i-p_j>v-p_k\).

It follows that intersection of incoming sets is an equivalence relation and each class is a chain. Every outgoing row lies in one column class, as a final segment of that chain. Group the rows by this class. In each nonempty group choose a smallest row \(C_i=O_{x_i}\). These cores are disjoint, nonempty and reached by every vertex of the corresponding group. The class graph defined by the cores again has a cycle lifting to the original graph, so the number \(r\) of groups is at least \(q+1\). Now
\[
 q\ge q\sum_i w(C_i)\ge rv-\sum_i w_{x_i}\ge rv-1 .
\]
This rules out strict failure. At positive equality it forces \(r=q+1\) and all vertices selected, so the disjoint nonempty rows are singletons. Freeness forces a single cycle. The equations \(w_i+q w_{i+1}=1\) give the uniform law by going around the cycle. Both converses and the singleton follow directly. \(\square\)

## 10. A quantitative bound on the remaining two-strip problem

### Theorem 12. Internal growth near the right endpoint

In §5 take \(0<b<a/(2q)\) and Lebesgue law. Write
\[
 \beta_q=\frac{\alpha}{1-(1-\alpha)^{q-1}}.
\]
Then for every \(m=qd+1\) with \(1/m<b\),
\[
 \boxed{\qquad \frac{\alpha-a}{m}\le\mathcal E_q(b)
 \le \frac{q-2}{q}\,\beta_q b
 \le\frac{q-2}{2q(1-2^{1-q})}\,b .\qquad}                          \tag{43}
\]
The estimate uses only the diagonal region for controlling internal losses. In particular it does not require translation invariance, row smoothness or a small exceptional set of roots.

**Proof.** Use \(S\) and the signed lift of §4 with \(D=a+b\). Let \(E\) be any of the positive balls \(B_j(x)\), \(1\le j\le q-2\), in that lift. Its span is at most \(j(a+2b)\), so every internal edge has literal displacement equal to its signed step, since \((q-1)(a+2b)<1\). Write \(t\) for the right essential endpoint and \(h\) for the internal floor on \(E\) in **ambient** units.

Start at a typical point \(u\in E\cap(t-\epsilon,t]\). Any internal path of at most \(q-1\) steps ending below \(u-b\) has a compulsory closing edge. Indeed the return distance then lies between \(b\) and \((q-1)b<a-b\), where every old edge is present. The cycle tests imply that such paths have zero mass for almost every start. All assertions can be made after fixing a typical root and restricting the original integrals to \(E\). Thus the internal forward balls through order \(q-1\) have mass at most \(b+\epsilon\). Denote their masses by \(v_l\). If \(h>0\) they satisfy
\[
 v_1\ge h,\qquad v_{l+1}\ge h+(1-\alpha)v_l\quad(1\le l<q-1).
 \tag{44}
\]
Indeed every exit within \(E\) from the current ball lies in its next shell, and (34) applied to the binary support bounds the internal floor of the current ball by \(\alpha v_l\). Here (34) holds for any free atomless kernel by the definition of \(\alpha\). Iteration and \(\epsilon\downarrow0\) give \(h\le\beta_q b\), also valid at zero. Formula (16) therefore gives each intermediate increment at least \(d_*-\beta_q b\). Add the first row and the incoming exclusion, average and use \(e\ge d_*\). This proves the middle inequality of (43). The last follows from \(\alpha\le1/2\) by orientation and \(\beta_q^{-1}=\sum_{i=0}^{q-2}(1-\alpha)^i\). The lower bound is (19). \(\square\)

**An obstruction to a smaller coefficient.** Put \(c=b/(q-1)\). In a linear interval of length \(b+c\) use all backward steps of magnitude less than \(c\) and all forward steps longer than \(b\). Every row has ambient mass
\[
 \min(x,c)+(b+c-x-b)_+=c .
 \tag{45}
\]
A closed walk needs a positive step, and the other at most \(q-1\) steps cannot retreat more than \(b\). The interval is a copy of the reverse circle at its own scale. It shows why the bound \(h\le b/q\) is false for general lifted regions. It can occur as an induced region in the two-strip model. Use those same signed rules in the diagonal region on the whole circle and the old rule near \(a\). Zero turns are excluded by the same retreat bound and one turn by the strict upper step \(a\). This example asserts a bound for regions, without asserting that the displayed interval is a ball.

**A small edit exercising Theorem 2.** For comparison, take \(s=(a/5)/128\) and reverse precisely the rectangle from \([0,s)\) to \([s,2s)\) in the old circle. The loss is \(s^2\), with a full terminal strip of width \(a/5\), and the two affected row masses are \(a-s,a+s\). In the line lift exchange the two adjacent intervals in every period, preserving internal order. Every signed edge goes forward in the new order. Thus zero turns are impossible. At most \(q\) steps of size strictly below \(a\) cannot give a positive turn, and the negative steps cannot make a negative turn since \(2qs<1\). This is a free perturbation with unchanged mean and strictly smaller floor.

## 11. Reproducible exact checks

Run [verify_astra_datg98.py](verify_astra_datg98.py) from the repository root.

```bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg98_continuum_digraphon_extremizer_u0_and_circular_rigidity_strike11_allq/verify_astra_datg98.py
```

**Verification passed.** The requested command and a second run under GNU time both returned exit code **0** with **0 warnings**. The final timed run took **23.31 seconds** wall time with **21,900 KiB** peak RSS. A recursive scan found **0** bytecode files and **0** `__pycache__` directories.

The program uses standard-library integers and rational numbers. It writes no files. The tests run over \(2\le q\le8\), with symbolic proofs above covering the full range. No finite run verifies a compactness, selection or limiting argument.

### How the integrals and combinatorial checks are computed

**Circle integrals.** On \(n\) equal cells let \(G_j\) be the matrix on cell-constant functions of the old \(j\)-step operator averaged at its source, with \(G_0=I\). It is circulant. For \(1\le j\le q-1\) its entry at offset \(d\) is
\[
 \frac{n}{(j+1)!(qn)^{j+1}}
 \sum_{v\in\{d,d+n\}}\sum_{t=0}^j(-1)^t\binom jt
 \sum_{i=-1}^1 c_i\,[q(v+i)-nt]_+^{j+1},\quad
 (c_{-1},c_0,c_1)=(1,-2,1).                                      \tag{46}
\]
Indeed integrate (4) over the two unit phase variables after scaling by \(n\). Two successive primitives give the second difference, and the two lifts account for wrap. Each row sums to \(a^j\). For the step kernel \(K\) of the directed \((q+1)\)-cycle the matrix is a single shift divided by \(n=q+1\). It factors through the cell projection on both sides. Thus a mixed word with old runs of lengths \(j_i\) between step factors has trace \(\operatorname{tr}\prod_i(K G_{j_i})\) on cells. With \(r\) step factors one may fix a marked one first and multiply the word sum by \(k/r\), by counting marked cyclic positions. The verifier expands the resulting polynomial in \(t\) for \((1-t)B+tK\) and checks the two derivatives in coefficient convention, both endpoints, and direct interpolation at \(2/5\). These integrals use the continuous circle and the step kernel on the same space.

For independent unit phases the distribution function of their difference is
\(F(z)=((z+1)_+^2-2z_+^2+(z-1)_+^2)/2\), by cutting the unit square with a diagonal line. In \(m=qd+1\) slots the old occupancy at offsets \(0,d,d+1\) is respectively \(1/2,F(a),F(a-1)\), with all other cells agreeing with the empty-child interval. Its exact edit distance is therefore \((1-a+a^2)/m\). The same integration checks (15a) on the irregular step examples. In a finite interval a length-\(j\) return of total \(s\) has count \(\sum_i(-1)^i\binom ji\binom{s-id-1}{j-1}\), dropping inadmissible terms. This follows by subtracting one from each part and excluding parts at least \(d\) in the resulting weak composition. The checks compare these counts to matrix powers, track each number of deleted positions by a polynomial recurrence, and enumerate several-addition words separately.

**Cuts and graphs.** On finite integer prices use two nodes \(F_i,G_i\) for each vertex. Source-side membership encodes inclusion. An arc \(G_i\to F_i\) costs its price, and each implication \(F_i\to G_i\), \(F_i\to G_j\) for \(i\to j\), and each pin violation costs more than total price. Hence feasible cuts pay for the expansion outside the set, with zero price on the reserved cells in (23). Integer augmentations terminate. Once the sink is unreachable the source-reachable set has all outward capacities saturated and zero flow entering, so its capacity equals the flow. Every minimum cut is closed under residual successors by the same equality, giving the least source side. On small inputs the verifier independently intersects all minimizing subsets. At point prices the support stays fixed.

For family A the script uses both \(K=24q+10\) and \(24q+13\). It tracks all reachable advances from zero before a first extra return using the undeleted base, checks every incident weight, every shorter-gap class and the propagation witnesses, and evaluates (14) on nonuniform integer weights. For family B it uses \(k=q+9,q+12\) and closes every pair under outside distinguishers. Such a closure is contained in every module containing the pair, so reaching the full set proves primality. The ring tests use \(m=2,3\) and both orientations, with a complete slot of substitution cuts at every cutoff and full substituted excess audits through cutoff five. The VC checks enumerate labeled oriented graphs through order four and solve the candidate equalizer systems by exact elimination. Spectral checks evaluate the residual of (36) on signed combinations in irregular columns. The tail recurrence in (39) is tested on geometric weights, for which all \(\alpha w_k-(1-\alpha)T_k\) agree when the common ratio is \(\alpha\). The numerical controls for (40) concern finite support cores only.

| Audit | Recorded count |
|---|---:|
| Mixed continuum cycle polynomials | 28 |
| Single-addition path audits / several-addition closed words | 84 / 669 |
| Split-network optima / independent exhaustive comparisons | 46,704 / 1,079 |
| Adjacent supermodularity inequalities / point-price identities | 22,932 / 1,127 |
| Integrated excess audits / individual root identities | 53 / 1,225 |
| Family A vertices / longer gap classes | 169,680 / 84,798 |
| Family B pairs closed / additional middle-layer tests | 195,783 / 10,332 |
| Gram residuals / VC equalizer inputs | 420 / 3,638 |

## Final. What closes and what survives

| Regime | Conclusion |
|---|---|
| Fixed protected jump strip, or the perforated conditions of Theorem 2 | Local CH and fixed-coordinate rigidity above the orientation endpoint, with an explicit area radius |
| Every path through \(q-1\) steps advances less than one turn | All equivalent atomless laws, quantitative stability (15a), and the finite shifted result with the permutation test |
| Signed steps of the indicated width | CH under the exposed-end or internal-floor tests of (16) |
| Longer backward pins with nonnegative columns | All positive prices, including an exact repair of the averaged excess on regular inputs |
| Row VC dimension at most one | Sharp unshifted bound \(1/(q+1)\) and a shifted equality classification |
| Finite rank, or compact rows in essential sup norm | Exclusion from attaining the optimum, even for fractional kernels. This does not bound every such floor by \(1/q\) |
| Unrestricted edits in both shrinking regions | Exactly (17), equivalent to the original problem. The bound (43) is positive for \(q>2\) |

The actual regular-maximum obstruction combines (35), the finite-time polynomial lower bound (37), full oscillation (40), and the absence of every order satisfying Theorem 3. Long-time mixing (33) supplies no sign for (35). D93 persists with arbitrarily high density approaching the threshold, so retaining its compensating terms is essential. The two tests are sufficient criteria. The claims of strict separation from the older second tower are limited by skew-symmetry at \(q=2\).

**Next falsifiable test.** On a bounded measurable subset of the line with ambient Lebesgue mass, allow arbitrary edges at distances at most \(b\), require every longer pair to point forward, and impose the same cycle exclusions. Must its internal essential floor be at most \(b/(q-1)\)? The proof of (44) gives \(\beta_q b\) verbatim, and (45) attains the proposed smaller bound. For a finite first test, order labels on the line, give each a disjoint interval of rational length, require all pairs of cells with any distance greater than \(b\) to be joined fully forward, and allow arbitrary free joins only between cells whose entire product lies within distance \(b\). Keep cells independent with lengths at most \(b\). A raw minimum outgoing mass above \(b/(q-1)\) would disprove this test by the step construction. Even a proof would still leave the task of coupling the resulting shell losses to the upper jump gains. The exact global question remains whether the supremum in (17) vanishes.
