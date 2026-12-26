# Short directed cycles at the interval threshold

**Directed Algebraic and Topological Graph Theory · Pillar 31 · All integer cutoffs \(q\ge2\)**

## Abstract

An arc added to a tight interval can close just one cycle. We determine the last budget for which one short cycle per added arc is attainable, give the corresponding minimum trace sum, and compute the joint counting polynomial at every budget. Every reversal budget admits zero short cycles, even in interval substitution trees. Under a degree increase in every row, the answer changes. We prove sharp small-excess bounds for arbitrary monotone extensions of the circle and a discrete analogue. A rearrangement argument gives a different sharp constant for the single \(q\)-th trace on connected Abelian groups.

We construct strong prime examples at weighted equality separated from the entire class of interval substitution trees. A second prime family approaches the counting threshold while staying separated from cyclic products with a common continuation, even with unequal digit weights. The supremum of the finite game in every neighborhood of the circle equals the global supremum. Local CH is consequently equivalent to unrestricted CH at the same cutoff. For deletions we obtain an exact deficit formula at a common head and a quantitative bound for general damage.

At fixed flag order the dependence on the forbidden horizon eventually stops. We give symbolic bounds from three and four vertices, solve the order-three relaxation, and give positive rational four-vertex laws above the conjectured threshold with all the corresponding square constraints. Finally we prove an explicit regularity and removal estimate retaining both orientations as separate densities.

## 1. Questions and conventions

Put \(a=1/q\). A digraph is finite, nonempty and loopless, with at most one arc in each direction. Opposite arcs are allowed when counting defects. A graph is \(q\)-free if it has no directed cycle of length \(2,\ldots,q\). Write \(A\) in tail rows and set
\[
 v_q(D)=\max_{w\ge0,\ \sum w_i=1}\min_i((I+qA)w)_i .
\]
Thus \(v_q\le1\) is the finite diagonal-credit game inequality. We distinguish this from a bound on \(\delta^+/n\). Even the support of an optimal probability can be proper.

Let \(I(n,d)\) have steps \(1,\ldots,d\) on \(\mathbb Z_n\). The tight order is \(n=qd+1\), with \(d\ge1\). A substitution \(G[H_i]\) puts all arcs of each indicated join between the children. A simple cycle is counted up to rotation. Write \(C_k\) for its count at length \(k\), \(T_k=\operatorname{tr} A^k\) for rooted closed walks, \(C=\sum_{k=2}^q C_k\) and \(T=\sum_{k=2}^q T_k\). A shortest return is simple, so \(T_g=gC_g\) at girth \(g\). The equality need not extend to later lengths.

For measurable \(0\le W\le1\) on a standard atomless probability square, put
\[
 d_W(x)=\int W(x,y)\,dy,\quad \delta(W)=\mathop{\rm ess\,inf}d_W,\qquad
 t_k(W)=\int\prod_{i=1}^k W(x_i,x_{i+1})\,d\mathbf x,\quad x_{k+1}=x_1 .
\]
The circle \(W_q\) uses \(0<y-x<a\bmod 1\), with differences represented in \([0,1)\). We call \(W\) oriented in support if \(W(x,y)W(y,x)=0\) almost everywhere. The weaker marginal convention \(W+W^\top\le1\) represents mutually exclusive outcomes on a sampled pair. It permits two positive marginal densities. When all \(t_2,\ldots,t_q\) vanish we write \(W\in\mathcal Q_q\).

Distances use ordered pairs. On a common space use \(\|U-V\|_1\) and
\(\|U-V\|_\square=\sup_{S,T}|\int_{S\times T}(U-V)|\).
Minimizing over couplings of the two vertex laws gives the edit and cut distances used below. For equal finite orders one can also minimize over vertex bijections, giving at least the corresponding coupled distance. On binary graphs reversing one arc costs two changes. We specify the alignment when reporting a norm.

**Inputs.** We use [Pillar 11, Theorems 3–4 and §7](../astra_datg11_directed_flag_algebras_limits_and_digraphons_allq/report.md) for the fixed-\(q\) equivalences, the marginal cut closure and the natural interval approximation. In particular `LiteralAllQCH q`, the universal game bound, the soft predicate `WeightedAllQCH q` and \(\sup_{\mathcal Q_q}\delta=a\) are equivalent. We use [Pillar 15, Theorem 1 and (2)](../astra_datg15_operadic_substitution_and_grand_allq_unification/report.md) for substitution freeness and the exact game action. [Pillar 22, Theorem 7.2](../astra_datg22_multicover_trace_hypergraphs_and_minimal_rigidity_allq/report.md) describes return **distances** in a minimum failure. Our multiplicity questions concern tight models, with no minimum-failure hypothesis. The main additional analytic input is specified in §4.

## 2. The insertion spectrum and reversal budgets

### Theorem 1. Exact counting and the linear range

In \(I(qd+1,d)\), insertion of one missing arc of forward step \(h\) gives, for \(1\le j\le q-1\), with \(r=n-h\),
\[
 C_{j+1}=[z^r]\, (z+\cdots+z^d)^j
 =\sum_{i=0}^{\lfloor(r-j)/d\rfloor}(-1)^i{j\choose i}{r-id-1\choose j-1}.
 \tag{1}
\]
Use zero outside \(j\le r\le jd\). Its shortest length is \(1+\lceil r/d\rceil\). Reversing a step \(r\le d\) removes just the \(j=1\) contribution in (1). In either case the trace series through degree \(q\) is
\[
 \sum_{k=2}^q T_k z^k \equiv \frac{zP'(z)}{1-P(z)}\pmod {z^{q+1}},
 \qquad P(z)=\sum_{k=2}^q C_k z^k .
 \tag{2}
\]

For \(q>2,\ d\ge2\), put
\[
 A_*=\lfloor n/2\rfloor,\qquad
 B_*=2\lfloor n/(q+1)\rfloor+\mathbf1_{\{n\bmod(q+1)=q\}} .
\]
For the version requiring an oriented result, set \(A_*=0\). For every feasible insertion budget \(e\),
\[
 C\ge e+(e-A_*-B_*)_+ .
\]
In particular **the minimum is \(e\) exactly up to \(A_*+B_*\)**. Throughout that range the simultaneous minimum of the trace sum is
\[
                 q e-(q\bmod 2)\min(e,A_*).                       \tag{3}
\]
At cutoff two every inserted arc gives precisely a digon, hence \(C=e,\ T=2e\). The polynomial below also covers \(d=1\) and all larger budgets.

*Proof.* Any old walk of at most \(q-1\) steps has total advance less than \(n\). A return from the new head to its tail has advance \(r\), hence is simple. Coefficient extraction gives (1). The removed forward edge in a reversal occurs only on the direct return. To see (2), for walks with \(b\) uses of the new arc, count pairs of a rooted walk and a marked use. Rotate to start at the marked arc, then remember the old root position in \(k\) ways. This gives \(k[z^k]P^b/b\) walks, including periodic ones with the correct multiplicity.

Every insertion has a private cycle using no other insertion. For the rest of this proof assume \(q>2,\ d\ge2\). Exactly two steps yield just one such cycle, namely \(-1\) and \(d+1\). Indeed \(2\le r\le d\) allows a split and a direct return. For \(r>d\) at minimum length \(j=\lceil r/d\rceil\) a nonmultiple of \(d\) has distinct permutations of a composition with one smaller part. A multiple below \((q-1)d\) permits splitting one part. At the two endpoints there is one composition.

Write \(B\) for tails of step \(-1\), \(P_+\) for tails of step \(d+1\). Two consecutive members of \(B\) give a triangle using step two. On \(P_+\) use coordinates \(x=ud\bmod n\), possible since \(qd\equiv-1\). The forbidden differences of \(u\) are
\[
                          \pm2,\ldots,\pm(q-1).
\]
Indeed a displacement \(jd+1\), \(1\le j\le q-2\), can be covered in \(j\) steps starting with a new step and followed by maximal old steps. In the complementary \(q-j\) steps use the other new step and reduce one old step by one. The sum is \(n\). The coordinate displacement is \(j-q\).

Conversely suppose both conflicts are absent and these are the only insertion types. On a short closed walk use signed steps, including \(-1\). A negative step must be followed by a positive one, so zero advance forces an alternating digon repeated. Positive advance is less than \(2n\). If the length is \(k\), there are \(t\) long new steps, \(b\) negative steps and total deficit \(Z\) of old steps from \(d\), one turn requires
\[
                   t-1=(q-k)d+(d+1)b+Z .
\]
For \(t\ge2\), some gap from a long step's tail up to the next long step has only maximal old steps after its first step. Otherwise there are at least \(t\) units of deficit. Its length \(j\) is at most \(q-2\), since \(j=q-1\) would leave just one further long step and nowhere to place the required deficit. This is a forbidden difference. For \(t=1\) the equation forces the unique private \(q\)-cycle.

The negative tails have capacity \(A_*\). The positive tails occur in runs of at most two consecutive coordinates, with at least \(q-1\) empty positions between runs. Thus \(b'\) tails cost at least \(b'+(q-1)\lceil b'/2\rceil\) positions. Packing pairs and a possible last singleton gives \(B_*\). The two choices coexist. The long steps do not form reciprocal pairs since \(2(d+1)<n\). For the excess bound remove one insertion per nonprivate cycle and one for each insertion having multiple private cycles, charging to cycles beyond the initial \(e\). The survivors have no conflicts and size at most \(A_*+B_*\).

A primitive simple cycle of length \(k\) pays \(k\lfloor q/k\rfloor>q/2\) rooted walks through repetitions. Distinct simple cycles pay disjoint sets. Multiple private cycles therefore pay at least \(q+1\). A private digon saves at most \(q\bmod 2\) relative to \(q\). If there are \(u>A_*\) negative tails, at least \(u-A_*\) consecutive pairs occur, since deleting one endpoint per pair restores independence. Their distinct triangles more than pay for the excess. The conflict-free packing, using as many digons as possible, attains (3). \(\square\)

### All budgets and arbitrary children

Here is a finite coefficient formula for the sharp answer even where the linear law ends. It can be exponential. For any \(q\)-free base, including any tight tower, let \(M\) be the set of eligible insertions. In the host containing all of them, group the simple cycles and rooted walks of each length through \(q\) by their nonempty **set** \(S\subseteq M\) of required insertions. Let \(X_S=\prod_k x_k^{c_{Sk}}y_k^{t_{Sk}}\) record the counts in the group, and let \(\mathcal S\) be the family of nonempty groups. Then
\[
 \mathcal P=\sum_{J\subseteq\mathcal S}
 z^{|U_J|}(1+z)^{|M|-|U_J|}\prod_{S\in J}(X_S-1),
 \qquad U_J=\bigcup_{S\in J}S .                                    \tag{4}
\]
The least \(x\)-exponent of \([z^e]\mathcal P(z,x,\ldots,x,1,\ldots,1)\) is the exact minimum \(C\), and likewise for \(T\). Retaining the variables gives the joint spectrum, including shortest lengths and multiplicities. For orientation disallow old reciprocals, discard inconsistent unions and replace the completion factor \((1+z)^{|M|-|U_J|}\) by \(\prod_P(1+|M_P|z)\) over unordered pairs still untouched, with \(M_P\) their eligible directions. Indeed expand \(\prod_S(1+\mathbf1_{S\subseteq E}(X_S-1))\) and sum over allowed \(E\) with weight \(z^{|E|}\). This proves the formula without inclusion assumptions on the children.

For one insertion in any free tower, \(C_k=(A^{k-1})_{yx}\) for the inserted \(x\to y\). A repeated vertex on an old path would give a forbidden old cycle. At the first differing slot one may compute by summing over base return paths and distributing the remaining steps as internal walks among the visited children. At the initial slot sum over walks starting at \(y\), at the final slot over walks ending at \(x\), and elsewhere over all internal walks. Multiply these counts, since joins are complete. A short path with endpoints in one slot cannot exit and reenter. The reversal rule subtracts the direct path.

There is also an exact reversal version of (4) for arbitrary free children. Use a host with both orientations of every reversible pair. Group each pattern by two sets of original arcs, \(S\) required to flip and \(F\) required to stay. Discard inconsistent groups. A selected family of groups has unions \(U,V\) of the two requirements. Give it completion factor zero if they intersect, otherwise \(z^{|U|}(1+z)^{|M|-|U|-|V|}\) for reversible set \(M\). The same expansion now uses \(\mathbf1_{S\subseteq E,\ F\cap E=\varnothing}\).

For example, in \(C_{q+1}[T_d]\) with \(T_d\) a transitive tournament, a cross insertion advancing two slots gives exactly \(d^{q-2}\) cycles, all of length \(q\), by choosing one point in each intermediate return slot. An internal backward arc across consecutive ranks gives just a digon. The tower is arc-maximal by the base returns and internal tournaments, and \(v_q=1\) by substitution (a unit mass on the last vertex of a tournament attains one, and that vertex as a row caps the value at one). Its minimum outdegree is only \(d\) on \((q+1)d\) vertices. In the regular tight interval **step \(d+1\) itself closes just one cycle**, without a digon for \(q>2\). This disproves the proposed growth at every cutoff with positive exponent. For comparison a reversal of step \(r\) gives \(\sum_{j=2}^{q-1}\binom{r-1}{j-1}\) cycles, with leading term \(r^{q-2}/(q-2)!\) for fixed \(q>2\).

### Theorem 2. Reversals have zero minimum at every budget

In any finite tree of tight interval substitutions, every integer from zero to the number of arcs occurs as the number of reversals in a \(q\)-free reorientation. The same holds with transitive tournament leaves. Consequently both minima are zero.

*Proof.* Induct up the tree. A linear order realizes every inversion count at a transitive leaf by adjacent swaps. At a node write \(E\) for the internal arc count and \(J\) for the cross count. All budgets through \(E\) are attainable by independent child choices. Choose a cut of the outer circle where the wrapping joins carry \(W\le dJ/n<J/2\) arcs, by averaging cuts. Order each child so orienting its edges along that order reverses at least half of them, using the order or its reverse. Concatenate children in cut order, at cost \(c\in[E/2,E]\). Keep wrapping joins unchanged and orient all other pairs of the underlying graph by this linear order. Shuffle to reversed block order, preserving internal orders, by adjacent swaps. Costs change by at most one and end at \(c+J-W\ge(E+J)/2\).

Every intermediate orientation is safe. Lift the slots to successive periods on the integer line. A wrapping arc increases the period, and all other arcs increase the chosen order within a period. A closed walk downstairs of length at most \(q\) has signed slot displacement a multiple of \(n\) of absolute value at most \(qd<n\). It would close upstairs, which is impossible. Taking converses fills the remaining budgets. \(\square\)


## 3. Sharp supersaturation under a row floor

Total edits do not distribute themselves evenly among rows. We now prescribe the increase at each tail. No translation invariance of the new arcs is required.

### Theorem 3. Monotone extensions

Suppose \(q>2\), put \(p=q-2,\ R=4q\,2^q p!,\ K_i=qR^i\). The following smallness assumptions are sufficient, with no claim of an optimal range.

* On the circle take \(W\ge W_q\), \(0\le W\le1\), \(\delta(W)\ge a+\eta\) and \(0<\eta\le a/(8q^2 K_{q-1})\). Then
\[
 \sum_{k=2}^q t_k(W)/k\ \ge\ \frac{(q\eta)^{q-1}}{q!},
 \qquad
 \sum_{k=2}^q t_k(W)\ \ge\ \frac{(q\eta)^{q-1}}{(q-1)!}.            \tag{5}
\]
If no new step is reciprocal to an old step, \(t_q\) alone satisfies the second bound.
* On \(n=qd+1\) retain the interval and add at least \(s\ge1\) arcs per row, none reciprocal to old arcs. For \(d\ge8q^2 K_{q-1}s\),
\[
              T_q\ \ge\ qC_q\ \ge\ n{qs+q-2\choose q-1}.           \tag{6}
\]
Both estimates are attained by extending every interval on the right by \(\eta\) or \(s\). Thus (6) also determines the minimum total \(C,T\) under these hypotheses. In particular the discrete minimum trace has leading term \(n(qs)^{q-1}/(q-1)!\) as \(s\to\infty,\ s=o(d)\) at fixed cutoff.

There is a larger **one-turn range**. If all steps are at most \(D\), with \((q-1)D<1\) on the circle or \((q-1)D<n\) in the discrete problem, the same bounds for \(t_q,T_q,qC_q\) hold without the smallness assumptions. At \(q=2\) every addition is reciprocal to an old arc. The exact minima of \(t_2,T_2\) are \(2\eta,2ns\) whenever feasible, by counting both orientations.

*Proof.* Use length unit \(L=a\) or \(d\), excess \(t=\eta\) or \(s\), circumference \(N=qL+\sigma\) with \(\sigma=0\) or \(1\). Use Lebesgue or counting measure for steps and uniform **probability** for the starting point. Thus discrete rooted counts in this proof are divided by \(n\). Ignore null endpoints in the continuous version.

For the uniform extension, shorter lengths cannot wind once and length \(q\) cannot wind twice. The \(q\) deficits from \(L+t\) sum to \(qt-\sigma\). Their upper bounds are redundant since \((q-1)t\le L\) in the stated ranges. The volume in the first \(q-1\) steps is \((qt)^{q-1}/(q-1)!\) or the number of weak compositions is \(\binom{qt+q-2}{q-1}\). All these walks are simple.

In each row retain only the earliest \(t\) units of new mass. Transport \(u\in(0,t)\), or \(u=1,\ldots,t\), by the increasing quantile map to excess \(h_x(u)\) above \(L\). This map is measurable by the cumulative integrals. Its pushforward is bounded by step measure, and \(h_x(u)\ge u\) since no density exceeds one. Old steps are unchanged. For a specified pattern of old and new arcs on a \(q\)-cycle, rotate to end with an old arc. There is such an arc on every baseline return, since all-new steps overshoot one turn. Rotation preserves the integrals. Choose the first \(q-1\) steps sequentially using the same old increments and new parameters in the baseline and the actual rows. The actual partial sum dominates the baseline sum. If the latter closes by an old step and the former is less than \(N\), it too closes by an old step. The last factor is one. In particular this proves the full one-turn assertion. The comparison uses the row at the **actual** current position, so it remains valid for arbitrary measurable row dependence.

We give the loss estimate needed when steps can be much longer. In the continuum compare separately the three objectives \(\sum t_k/k,\ \sum t_k/q,\ t_q/q\), the last only with old reciprocals excluded. In the discrete case compare \(C_q/n\). A single new arc of excess \(h\) needs old return length in space
\[
                         r=(q-1)L+\sigma-h .
\]
In unrooted units a length \(k\) pays its old return volume multiplied by \(1,k/q\), or \(\mathbf1_{k=q}\), respectively. This follows by rotating the unique new edge to the start. Denote the resulting total payment by \(H(h)\). For \(0<h\le L\) only \(q-1\) old steps are possible up to null boundaries, giving
\[
 H(h)=h^p/p!\quad\text{or}\quad {h+p-1\choose p}.
\]
In particular \(H(u)\le(qt)^p/p!\). For \(h>L\) and \(r>L\), choose \(q-1\) old steps about \(r/(q-1)\). This center is at distance at least \(L/(2q)\) from both endpoints since \(r\le(q-2)L\). Let the first \(p\) vary independently within \(L/(4q^2)\) of the center. The last remains admissible, and \(H(h)\ge(L/(4q^2))^p\), also for integers by the assumed size of \(L\). If \(r\le L\) the allowed continuum total objectives receive at least \(2/q\) from the direct return. These estimates and the assumed smallness yield
\[
 H(h_x(u))-H(u)\ge0,\qquad
 H(h_x(u))-H(u)\ge (K_i t)^p/(2p!)\quad\text{if } h_x(u)>K_i t,\
 1\le i<q .                                                       \tag{7}
\]
Here the direct return was used only for totals. A single discrete digon would not pay the same growing cost.

Let \(E\) be the integral of the first difference in (7) over starting point and new parameter. In patterns with at least two new arcs and a final old one, stop at the first new position \(i<q\) with \(h_x(u)>K_i t\). Without a stop the sum of the first \(q-1\) steps is at most \((q-1)(L+K_{q-1}t)<N\), so every baseline contribution survives, with a simple return in the finite case. On a closing baseline path, each old step is within the top \(qt\) units of its range by the deficit equation. Before a stop all actual increments therefore lie in prescribed windows each of measure at most \(K_{i-1}t\), depending on the pattern. At every previous step the transition is dominated by ordinary translation in its window. Integrating from the uniform initial point gives a density at the current tail bounded by \((K_{i-1}t)^{i-1}\) relative to uniform measure. This follows inductively by integrating the incoming window, even after dropping all future restrictions. Remaining baseline parameters have measure at most \((qt)^{q-1-i}\). Hence the loss for this stop in one pattern, even before division by \(q\), is at most
\[
 (K_{i-1}t)^p\int\mathbf1_{\{h_x(u)>K_i t\}}\,dx\,du
 \ \le\ (2p!/R^p)E .
\]
Fewer than \(q2^q\) such charges total at most \(E\). The single-new contribution pays for every lost pattern. All unused contributions are nonnegative. This proves (5) and (6). \(\square\)

## 4. A sharp Haar trace bound

### Theorem 4. Connected Abelian convolution

Let \(G\) be a nontrivial compact connected Abelian group with Haar probability and let \(W(x,y)=f(y-x)\), \(0\le f\le1\), \(\int f=b=a+\eta\). For \(0<\eta<1/(q(q-1))\),
\[
                  t_q(W)\ \ge\
            \frac{2^{\,2-q}(q\eta)^{q-1}}{(q-1)!}.                \tag{8}
\]
This is sharp for the single trace over this class, allowing reciprocal support. In fact the minimum for any \(0<b<1\) is \(1_{J_b}^{*q}(1/2)\) on the circle, where \(J_b\) is the centered interval of length \(b\). The equality example can have shorter returns. Thus (8) is also a lower bound for the total trace sum, without a claim of sharpness for that sum.

*Proof.* We use the [Christ–Iliopoulou rearrangement theorem, Theorem 1.1](https://arxiv.org/pdf/1808.08368). For measurable \(A,B,C\) it bounds \(\int_C 1_A*1_B\) above by the corresponding integral for centered intervals of equal measures on the circle. We detail the iteration since the quantity in (8) requires a **lower** bound.

Say \(u\preceq U\) if their masses agree and \(\int_E u\le\int_{J_{|E|}}U\) for every measurable \(E\), where \(U\) is symmetric decreasing on the circle. Then \(f\preceq 1_{J_b}\). If \(u\preceq U,\ v\preceq V\), then \(u*v\preceq U*V\). Indeed layer cake and the cited inequality first replace \(u,v\) by their symmetric decreasing rearrangements \(u^*,v^*\). Against a symmetric decreasing test function, domination on centered intervals suffices by layer cake, with \(\int_{J_s}u^*=\sup_{|E|=s}\int_Eu\) by taking largest values. Apply this first against \(1_{J_s}*v^*\), then against \(1_{J_s}*U\). These are symmetric decreasing because the overlap of two centered arcs decreases with the distance of their centers, as is also seen by taking complements for arcs of total length above one.

Now \(t_q=\int f^{*(q-1)}(z)f(-z)\,dz\). The complementary test \(1-f(-z)\) has mass \(1-b\) and values in \([0,1]\). It integrates at most the top \(1-b\) mass of the convolution, bounded by the centered integral for \(1_{J_b}^{*(q-1)}\) just proved. Subtracting from \(b^{q-1}\) leaves the integral on an arc of length \(b\) about \(1/2\), exactly \(1_{J_b}^{*q}(1/2)\). Translating \(J_b\) by \(1/(2q)\) attains this value on the circle. Pullback by a nontrivial character gives the same on \(G\), since characters separate points and a nontrivial connected compact subgroup of the circle is the circle.

In the range stated, the real \(q\)-fold convolution on \([-b/2,b/2]\) contributes at \(1/2\) and \(-1/2\) only. Each slice is a simplex at distance \((qb-1)/2<b\) from the end, giving (8). \(\square\)

The connectedness condition matters for a single trace. For instance a uniform cyclic grading can prevent returns in lengths not divisible by the number of classes. [Pillar 11, Theorem 11](../astra_datg11_directed_flag_algebras_limits_and_digraphons_allq/report.md) treats simultaneous vanishing on compact Abelian groups. [Pillar 26, §§2–3](../astra_datg26_continuum_extremizer_u0_and_variational_allq_strike/report.md) gives wider symmetry criteria. Neither a floor nor a proof of CH on a class alone specifies a sharp multiplicity law after leaving that class.


## 5. Two failures of stability

A module is a set on which every outside point has constant incidence in each direction. Prime means that there are no proper modules of size at least two. To avoid ambiguity about periodicity we distinguish arbitrary trees of forward intervals from products using the **same** continuation in each slot of a given level. The latter include infinite periodic lists of cyclic digits. Forward interval digits here have \(2d<n\), and in the \(q\)-free products \(qd<n\). Infinite products are evaluated at the first differing digit, with null individual rays. A homogeneous kernel here means one for which each rooted simple directed pattern has a constant rooted density, as happens for transitive or Haar models.

We repeatedly use the following estimate. The density of a pattern with \(l\) directed edges on distinct unordered pairs changes by at most \(l\varepsilon\) in an alignment of cut cost \(\varepsilon\). Telescope over the edges and freeze all variables except the active pair. The other factors separate into two functions in \([0,1]\) and a scalar. Integrate indicator level sets to apply the cut norm. A prescribed gap \(1-W-W^\top\) costs two edges when working with marginally oriented kernels. A restriction on a chosen root by an indicator costs nothing extra. Taking positive and negative sets separately gives a bound \(2l\varepsilon\) on the \(L^1\) change of a rooted density.

### Theorem 5. Strong prime graphs at exact game equality

For each \(q\) there is a sequence of strong prime, noncirculant \(q\)-free graphs of value one at a positive uniform cut and edit distance from every forward interval substitution tree, of arbitrary arity, unequal weights and depth, and from its cut closure. This includes independent or transitive blowups of cycles, and periodic products of tight intervals.

*Construction and proof.* Take \(d\ge2,\ h=qd+1,\ t=\lfloor d/2\rfloor\). Keep a core \(I(h,d)\) and add four independent classes of size \(t\), with complete arcs on the pattern
\[
                       1\longrightarrow2\longleftarrow3\longrightarrow4
                       \qquad (F).
\]
Write \(S\) for their union. Only core vertex 0 sends into \(S\), and it sends to all of \(S\). Every \(s\in S\) sends to \(\{1,\ldots,2d\}\) in the core except for one distinct omitted vertex. This is possible since \(4t\le2d\). The graph is strong. A cycle meeting both sides needs the entrance, an exit and a core return of length at least \(\lceil(h-2d)/d\rceil=q-1\). The two sides separately are free.

Use uniform mass on the core for both players. Core rows and columns score one, new rows score \(q(2d-1)/h\ge1\), new columns \(q/h\le1\). Degrees vary, so a circulant presentation is impossible. For primality the core itself is prime. In a nonsingleton module choose a closest clockwise pair at distance at most \(h/2\). At distance greater than one, the next point after the first is outside and distinguishes their outgoing incidences. For consecutive members \(i,i+1\), the point \(i+d+1\) is forced, and then \(i+2\) is forced since \(i+1\) reaches it and \(i+d+1\) does not. Iterate. This is the interval argument of [Pillar 24, Proposition 4.2](../astra_datg24_directed_discrete_morse_and_nonarchimedean_allq/report.md). A module of the enlarged graph intersects the core in a module. Two new vertices alone are distinguished by their omissions. With just one core point present, a core predecessor of that point other than 0 distinguishes it from any new member. A module containing the whole core must include every new vertex by its nonconstant outgoing incidence.

The pattern \(F\) is prime since its underlying four-point path has no nontrivial module (each pair is distinguished outside and each triple has a nonconstant outside neighbor). It cannot be induced in a forward interval with \(2d<n\), since any two outneighbors are adjacent. At the first branching node of a purported copy, intersections with children are modules of \(F\), hence each must be a singleton. This is again impossible. The argument includes independent and transitive leaves and passes to limits by the density estimate. In the constructed graph the induced density of the specified labeled pattern is at least \((t/(h+4t))^4\). Its three arcs and three gaps give
\[
                  \delta_\square\ \ge\ \frac19
                    \left(\frac{t}{h+4t}\right)^4
                    \ \ge\ \frac{1}{9[3(q+3)]^4}.                 \tag{9}
\]
The same bound holds for edit distance. \(\square\)

The optimizer in this construction is supported on the core. A different construction is needed to control the minimum outdegree on the whole vertex set.

### Theorem 6. Prime graphs approaching the counting threshold

There are strong prime noncirculant \(D_j\in\mathrm{QFree}(q)\) on \(N\) vertices with
\[
 \delta^+(D_j)=(N-1)/q-1,\qquad 1-q/N\le v_q(D_j)<1 ,
\]
whose cut and edit distances stay uniformly positive from all homogeneous kernels, all independent blowups of forward intervals and all periodic products of \(q\)-free interval digits with arbitrary positive digit probabilities. In the product assertion the same continuation is used in every slot at each level. Arbitrary trees with different continuations are excluded from this last assertion.

*Proof.* Write \(m=q+1,\ b=qj+1,\ s=mb,\ N=ms\) with \(j\to\infty\). Substitute into \(C_m\) the child \(Y=C_m[I(b,j)]\) at 0 and the child \(Z=I(s,mj+1)\) elsewhere. Both have internal in- and outdegree \((s-1)/q\). Index each child's vertices by \(0,\ldots,s-1\). Delete on each outer join the matching between identical indices other than 0. The undamaged representatives of index 0 give strength. Freeness follows by substitution. The two degrees are as asserted. Uniform probabilities give the game lower bound. The uniform row dual of the intact graph gives the upper bound. If equality held, a maximizing column law would attain at least one in every intact row and hence exactly one by averaging. The intact score matrix is invertible modulo \(q\), so this law would be uniform and would lose at a damaged row.

Two points in one slot are distinguished outside by a missing match. A module meeting more than one slot projects to a module of the outer cycle, since representatives of untouched slots see every other slot uniformly. The directed cycle is prime by following a touched slot to an untouched successor. Thus every slot is met. Every index-zero representative must then belong, since it receives from the preceding slot and not from the following one. With those representatives present the same test forces every other point. Unequal degrees exclude circulants.

The limit \(L\) has outer \(C_m\), special child \(C_m[W_q]\) and other children \(W_q\), all partitions equal. Convergence in aligned \(L^1\) follows from [Pillar 11, (18)](../astra_datg11_directed_flag_algebras_limits_and_digraphons_allq/report.md) and deletion cost \(m(s-1)/N^2\). Use the rooted four-edge statistic
\[
 R_U(x)=\int\left(\int U(x,y)U(z,y)\,dy\right)^2dz .
\]
For a circle, integration of the squared overlap of two arcs gives \(R_W=2a^3/3\). For equal cycle slots with doubly regular children of degree \(a\), the value over a child \(V\) is \((1+4a^2+R_V(x))/m^3\). Indeed in its own slot the unscaled common-neighbor mass is one plus the internal overlap, of mean \(1+a^2\). The adjacent slots each contribute squared overlap \(a^2\) and the others zero. Hence on \(L\) the two values differ by
\[
             \Delta=\frac{1+4a^2+R_W-m^3R_W}{m^6}
                    =\frac{q^2-6q+6}{3q^2m^6}\ne0 .                \tag{10}
\]
The smaller slot mass is \(1/m\). The \(L^1\) distance of this function to any constant is at least \(|\Delta|/m\). Thus every homogeneous kernel is at cut distance at least \(|\Delta|/(8m)\) from \(L\). This includes every tight interval and all balanced periodic products.

For independent blowups and also acyclic internal fibers use the pattern consisting of a source sending to all points of a directed \(m\)-cycle. It is absent because outneighbors are acyclic in these blowups. In \(L\) take the source in the last slot and the cycle in successive subslots of the special child. This gives distance at least \(m^{-1-2m}/(2m)\).

**Unequal digit weights.** Here are details ensuring uniformity even when the period, the arities and the probabilities all vary. Allow finite sequences ending in an independent digit or infinite ones with null rays. Suppose products \(U_j\) converge in cut distance to \(L\). Then \(d_{U_j}\to a\) in \(L^1\) in common alignments. Follow a child of absolute mass greater than \(1-a/2\) while one exists. At the stopping parent its exterior has mass \(o(1)\). Indeed every exterior point sees all or none of the parent, giving degree error at least \(a/2\). The process terminates by the ray convention, and a terminal independent parent of such mass contradicts degree convergence. Discard the exterior and normalize, changing cut distance by \(o(1)\) by coupling the retained mass. Largest child mass is now bounded away from one.

Root the source-and-cycle pattern at a **cycle** point, and call its density \(G(x)\). In \(L\) it is bounded below by a fixed positive constant. Use a source in the preceding slot. Inside an ordinary child, relative to the root, choose the remaining positions in intervals of length \(1/(2qm)\) starting at \(i/m,\ 1\le i<m\). Every resulting increment is less than \(a\). Inside the special child use consecutive subslots. In a product, for a root in child \(i\) of mass \(p_i\), we have \(G(x)\le p_i^{m-1}\). Indeed the source's outslots, including its own slot if needed, are forward ordered, so a cycle among its targets cannot change slots. Rooted continuity therefore makes the total mass of children below a sufficiently small fixed cutoff tend to zero.

Discard these children as well. Pass to a subsequence on which the number \(r\ge2\) of remaining slots and the induced quotient \(H\) are fixed, their normalized masses tend to positive \(p_i\), and the common tail has mean density tending to \(\beta\in[0,1/2]\). The slots retain their circular order and each row of \(H\) is an initial forward interval of some length \(k_i\). Taking average degrees within slots gives
\[
                    \sum_{j=1}^{k_i}p_{i+j}+\beta p_i=a .
\]
The lifted right endpoints \(i+k_i\) are nondecreasing by restriction of an interval. Consecutive equal endpoints would decrease the left side by \(\beta p_i+(1-\beta)p_{i+1}>0\). Hence they increase by exactly one and \(k_i=k\). Freeness gives \(r\ge qk+1\) (if \(k>0\), compose \(r\) into \(\lceil r/k\rceil\) steps). Summing gives \(\beta=(r-qk)/q\in(0,1)\). The matrix \(A_H+\beta I\) is invertible since a rational eigenvalue of an integer matrix must be an integer. Thus all \(p_i=1/r\). We can replace the varying masses by uniform ones at \(o(1)\) cost, preserving the common tail.

In the balanced products the mean of \(R\) is identical on every slot by cyclic symmetry. In the alignment let \(S\) denote the special slot of \(L\). By (10) and rooted convergence, the fraction of \(S\) in each product slot tends to \(1/m\). Yet
\[
 J(U)=\int_{x,x'\in S,\ y\notin S} U(y,x)(1-U(y,x'))\,dx\,dx'\,dy
\]
vanishes for \(L\) by the module property, and changes by at most twice the aligned cut error. For \(k>0\) take \(y\) in one slot, \(x\) in the next and \(x'\) in the preceding one. This gives a positive lower limit. For \(k=0\) all slots are disconnected. To rule this out directly, the mass of arcs across any cut in \(L\) with both sides of mass bounded below is bounded below. If the fractions of the cut in the outer slots are \(z_i\), the outgoing contribution alone is at least \(m^{-2}\sum z_i(1-z_{i+1})\), whose only zeros on the cube are the two constant endpoints. Compactness gives the claim. A product slot would violate it. This contradiction proves positive separation, which transfers to the prime sequence by convergence. \(\square\)

The last distinction is material. The limit \(L\) itself is a tree with two different continuations. The stronger exclusion of **all** such trees in (9) uses the weighted equality construction.


## 6. What a local maximum would imply

### Theorem 7. Localization and exact damage laws

Fix the cutoff. Each of the following statements is equivalent to universal CH at that cutoff.

1. Some positive edit radius about the family of tight intervals forces \(v_q\le1\) on \(q\)-free graphs of the corresponding orders.
2. Some positive cut radius about \(W_q\) forces \(v_q\le1\) on finite \(q\)-free graphs represented by their step kernels.
3. Some positive cut radius about \(W_q\) forces \(\delta(U)\le a\) on \(\mathcal Q_q\).

The same holds with either of the two metrics in each statement. In the first statement one can require ordinary vertex bijections. Even on the equality side there is no strictly positive loss at every nonzero distance from the interval.

*Proof.* One implication is [Pillar 11, Theorem 3](../astra_datg11_directed_flag_algebras_limits_and_digraphons_allq/report.md). Conversely, given a failure choose by its supremum identity a finite free \(F\) with \(\delta^+(F)/h>a,\ h=|F|\). We can arrange \(h\equiv1\bmod q\). First blow up independently by a large common factor, then add at most \(q-1\) independent sources reaching the old graph. The strict margin absorbs the extra order and the new rows meet the floor. In particular \(v_q(F)>1\).

For \(m=qd+1\) substitute \(F\) into all slots of \(I(m,d)\), obtaining \(X_m\) of order \(mh\). The game action of Pillar 15 gives a constant diagonal \(v_q(F)\) at the base. Uniform row and column strategies there show exactly
\[
 v_q(X_m)=1+\frac{v_q(F)-1}{m},\qquad
 \frac{\delta^+(X_m)}{mh}=a+\frac{\delta^+(F)/h-a}{m}.             \tag{11}
\]
In consecutive slot order the equal-cell step kernel changes from the base only within diagonal blocks of total area \(1/m\). Its distance to the circle is at most \((2-a+a^2)/m\) by Pillar 11, (18). Comparing with the naturally ordered interval on \(mh\) points adds at most \((1-a+a^2)/(mh)\). These alignments give every claimed implication. There is a stronger assertion for the game. **In every positive radius the supremum of the finite game is exactly the global supremum \(q\alpha_q\)**, with \(\alpha_q=\sup_{\mathcal Q_q}\delta\). Take any fixed free graph \(H\) of order \(l\). In a tight interval of arbitrarily large order \(M\), replace the subgraph on \(l\) selected vertices by \(H\), keep the exterior induced graph and orient the whole join from the exterior into \(H\). No cycle crosses. An optimal column law on \(H\) scores \(q\ge v_q(H)\) outside. A minimizing row law on \(H\) gives zero on exterior columns. Thus the new game value is exactly \(v_q(H)\), at edit cost at most \(2l/M\). Take the supremum and use Pillar 11, (1). This argument works at either center and explains why edit closeness need not control a reoptimized game with concentrated weights. The terminal block can have small counting degree, which is why (11) is needed as well.

For comparison, a kernel at cut distance \(\varepsilon\) from the circle always has \(\delta\le a+\varepsilon\) by testing the whole square. Thus a failure would give excess of linear order in the distance.

Replace \(F\) by \(C_{q+1}\) in (11) for examples of game equality. A point of a preceding slot dominates a whole child cycle. This pattern has positive density and is absent in every ordinary interval and the circle, so the distances are positive while tending to zero. For continuum equality fill all slots instead with \(W_q\) and use a dominated cycle inside one slot. \(\square\)

### Deletions without a global conjecture

Write \(M=I+qA\) for the tight interval on \(n\) vertices, \(R=M^{-1}\), \(u=\mathbf1/n\). The inverse exists by the determinant congruence modulo \(q\) and is circulant. Let \(B=M-qF\) where \(F\) is a zero-one matrix of deleted arcs. Write \(f^\top=\mathbf1^\top F,\ e=\sum f_j,\ \lambda=v(B)\). A useful exact formula, also when the optimal support changes, is
\[
 \begin{split}
 z&=\min\{\mathbf1^\top h:\ h\ge0,\ u+Rh\ge0,\ h\ge qF(u+Rh)\},\\
 1-\lambda&=\frac{z}{n+z},\qquad
 z\ \ge\ \frac{qe}{n\max_j(1-q(f^\top R)_j)} .                   \tag{12}
 \end{split}
\]
Indeed minimizing \(\mathbf1^\top w\) subject to \(w\ge0,\ Bw\ge\mathbf1\) gives \(1/\lambda\) by scaling. Set \(h=Mw-\mathbf1\), so \(w=u+Rh\) has mass \(1+\mathbf1^\top h/n\). Summing the required inequality gives the bound. Its denominator is positive since the mean of the displayed coefficients is \(1-qe/n^2>0\). Thus every actual deletion has a strict cost. Deleting \(b\) arcs in every row and every column costs exactly \(qb/n\) in value by uniform strategies.

For an arbitrary nonempty set \(S\) of \(k\) deleted arcs' tails at one common head \(y\), put
\[
 D=1-q\sum_{i\in S}R_{yi},\qquad
 K=\max\{D/(qk),-\min_j R_{yj}\}.
\]
Then the **exact optimized deficit** is
\[
                         1-\lambda=\frac1{1+n^2 K}.                \tag{13}
\]
In particular this evaluates any single deletion using one row of the undamaged inverse. The entries of that row can be obtained by reducing \((1+q(z+\cdots+z^d))^{-1}\) modulo \(z^n-1\) over \(\mathbb Q\), since the forward shift has order \(n\).

*Proof.* The row has a negative entry, for a nonnegative circulant inverse would have a nonempty support translated by the nonnegative row of \(M\) to a set of size at least \(d+1\) in \(MR=I\). For feasible \(w\) write \(r=Bw-\mathbf1\ge0\). Then \(h=q w_y\mathbf1_S+r\) and
\[
 1/n=D w_y-R_{y\cdot}r\le K(qk w_y+\mathbf1^\top r)=K\mathbf1^\top h .
\]
If \(K=D/(qk)\), set \(h=\mathbf1_S/(nKk)\). All rows of \(R\) have the same minimum, so \(w=u+Rh\ge0\), and substitution gives \(w_y=1/(nD)\), as required. If \(K=-\min_j R_{yj}\), take \(h=e_j/(nK)\) at a minimum. Then \(w\ge0,\ w_y=0\). Both choices attain the bound. A covering dual of the same mass has coordinates \((1+R_{yj}/K)/n\), since multiplying by \(B^\top\) gives a vector at most \(\mathbf1\). This proves (13). \(\square\)

### A two-sided local restriction

There is extra geometric information when the deleted arcs per row **and** column are bounded by \(b\). Let \(\ell=q-1\ge2,\ H=\ell(\ell-1)b\). If an added step has old return displacement \(r\), then in a free result it cannot satisfy
\[
                        \ell(1+H)\le r\le\ell(d-H).                \tag{14}
\]
Indeed choose \(\ell\) integral parts summing to \(r\), each a floor or ceiling of \(r/\ell\). Perturb the first \(\ell-1\) independently and uniformly by integers in \([-\ell b,\ell b]\), compensating in the last. Every step remains in the old band. Each of the first steps, conditional on the past, is missing with probability at most \(b/(2\ell b+1)\). For the last one, condition on all perturbations except the last independent one and use the column at the fixed endpoint. The union bound is strictly less than one. A surviving return contradicts freeness.

This restricts where new arcs can occur, while (12)–(13) allow reoptimization after pure deletions. The [cross-join proposition of Pillar 23, §4](../astra_datg23_one_protected_maximum_and_bilateral_coupling_allq/report.md) measures lost mass in units of a slot. Its \(\min(1/2,(q-2)/q)\) threshold for iterated tight children at \(q>2\) requires generation by short walks from every pair and a nonsingleton slot. Its additional rigidity below half a slot uses a surviving **old** one-sided equalization. Neither condition follows from small normalized edit distance. Formula (11) explains the difficulty of dropping the local hypotheses. For a complementary winding criterion on rows with holes see [Pillar 10, following (12)](../astra_datg10_directed_quantum_walks_and_nonhermitian_topology_allq/report.md).


## 7. Finite flag horizons

We use the flag formalism of [Razborov](https://www.ias.edu/sites/default/files/math/csdm/05-06/arazborov_flag_algebras.pdf). [Hladký, Král’ and Norin](https://arxiv.org/abs/0908.2791) give a directed application with additional tools. We specify the relaxation exactly because an obstruction to one list of tests need not survive extra constraints.

### The algebra and the optimization

Use labeled oriented patterns, with three states on a pair, an arrow either way or a gap. Restrict to \(q\)-free patterns. A type \(\sigma\) specifies all states on its ordered roots. A flag is an extension by private vertices, up to permutations of the private positions. We retain ordered private labels when computing probabilities and average over their permutations in the algebra. Take the real span modulo the relation identifying a pattern with the sum of its labeled extensions over fresh positions, averaging over positions when unlabeled. Multiply two flags by assigning disjoint fresh positions over the same roots and summing over all admissible fillings of their intervening pairs. These rules commute with extension and give the same three-factor product in either bracketing by enumerating the same fillings. The resulting direct limit is \(\mathcal A_q^\sigma\), with \(\mathcal A_q\) the empty type. At horizon \(k\) use only operations whose union has at most \(k\) vertices. This truncation has a partially defined product.

For \(k\ge2\), a feasible law of density \(b\) consists of an exchangeable probability on the allowed labeled \(k\)-point patterns, with the following tests on its marginals.

* Given any exact pattern on \(h<k\) labels and a root among them, the probability of that pattern and an arc from the root to a fresh point equals \(b\) times the pattern probability. In the double version impose the reverse equation as well.
* For every root type of size \(h\), with \(t=\lfloor(k-h)/2\rfloor\), form the matrix of joint probabilities of two flags using disjoint \(t\)-sets over the roots, including the probability of the root event. Require positive semidefiniteness. Smaller sizes follow by marginalization. Unused type events give zero matrices.

Write \(\Lambda_{q,k}\) and \(\Lambda^{\rm bi}_{q,k}\) for the maxima in the two versions. At fixed \(b\) these are SDP feasibility tests. Multiplicativity of all disjoint observables is not imposed. The four-point witnesses below also factor on disjoint pairs.

These tests bound the general minimum floor. Thin an actual kernel row by row to degree \(b=\delta(W)\), multiplying the row by \(b/d_W(x)\) where positive and leaving zero rows zero. This preserves the forbidden tests. Sampling independently conditional on latent points gives the extension equations. Conditional on the roots and their states the two private samples are independent, proving the square tests. For doubly regular input use both equations directly. Eulerian input with nonconstant common degree is covered by the general bound. Row thinning alone need not preserve balance.

### Theorem 8. Symbolic bounds and the horizon obstruction

Put \(r=\min(k,q)\). For either version one has
\[
 \boxed{\qquad
 \Lambda_{q,k}=\Lambda_{r,k},\qquad
 \Lambda_{q,k}\le (r!)^{-1/(r-1)} .\qquad}                       \tag{15}
\]
For \(q\ge k\) both optima lie between \(1/k\) and \((k!)^{-1/(k-1)}=(\mathrm e+o(1))/k\). Thus the order of the wall is exactly \(1/k\) there. At any fixed \(k\) the optimum is constant in \(q\) once \(q\ge k\), precluding an upper bound \(O(1/q)\) from those tests. At \(k<q\) the lower witness is strictly supercritical.

At order three the exact answer in both versions is \(1/2\) if only orientation is visible and \(2/5\) as soon as triangles are excluded. At order four with triangles excluded let \(c=5\) for the general bound and \(c=4\) for the double bound. Set
\[
       X_c=\sqrt{c^2+4c}-c .
\]
Then
\[
     b\le\frac{X_c}{1+2X_c},\qquad
     b\le\frac13\quad\text{if the four-cycle test is visible}.     \tag{16}
\]
Orientation alone has optimum \(1/2\) at every horizon. At both orders three and four there are fully feasible laws with \(b>1/q\) for **every** \(q\ge3\).

*Proof of (15).* A pattern on \(k\) points cannot contain a longer simple cycle. On \(r\) points it is acyclic and admits at most one directed Hamilton path, since such a path forces the entire topological order. The extension equations give probability \(b^{r-1}\) to each specified path by removing the last vertex successively. Summing gives (15). For \(q\ge k\) use independent samples of the circle \(W_k\). Its forbidden returns through \(k\) vanish, and it has both degrees \(1/k\). Stirling's formula gives the stated upper asymptotic. The fair random tournament proves the orientation-only assertion, with the reverse inequality from the two-point marginal.

*Three labels.* In what follows all probabilities are unconditional, with variables on distinct labels. Write \(x\sim z\) for a gap. Let \(g=1-2b\), and put
\[
 P=\Pr(x\to y\to z,\ x\sim z),\quad
 T=\Pr(x\to y\to z,\ x\to z),\quad
 S=\Pr(x\to y,x\to z,\ y\sim z).
\]
A path and an out-star each have mass \(b^2\). Thus \(P+T=b^2,\ S+2T=b^2\) and \(2P=b^2+S\). On a gap, a fresh outneighbor of \(x\) contributes either to the forward path, to a common successor, or to neither. The common-successor mass \(U\) on a gap is \(\mathbb E (d^-)^2-2T\), where the first term denotes the incoming two-star moment. The one-root square makes it at least \(b^2-2T=S\). Consequently
\[
               P+S\le P+U\le bg,\qquad 0\le S\le 2H/3,\quad
               H=bg-b^2/2 .                                       \tag{17}
\]
This gives \(b\le2/5\). Attain it by giving each labeled transitive triple and each labeled induced directed two-edge path mass \(2/25\), and the empty triple \(1/25\). There are six of each nonempty kind. Summing extensions of an arc or a gap gives both fresh degrees \(2/5\). The one-root matrix is the outer square of the vector of pair probabilities, as the incoming and outgoing two-stars and directed path all have mass \(4/25\). This proves exactness.

*Four labels.* Denote by \(B\) the probability of gap endpoints \(x,z\) and two distinct labeled middles \(y,w\) both forming forward paths from \(x\) to \(z\). The gap-root square gives \(P^2\le gB\). If four-cycles are excluded the product of forward and backward path flags vanishes. Squaring their sum then gives \(2P^2\le gB\). Since \(B\le bP\) by extending \(x\) once more, the latter gives \(b\le1/3\).

We give the other bound using squares and nonnegative pattern terms. Let \(Q\) be the probability of a specified transitive four-point order. Then \(6Q\le b^3\) by ordering the three targets of an out-star. For an arc \(y\to w\) let \(L,R\) be the probabilities including this arc that two further labels are nonadjacent common predecessors or nonadjacent common successors, respectively. Let \(D\) be the contribution to \(B\) with \(y\to w\). Squaring the difference of the common-predecessor and common-successor flags over the arc gives
\[
              2(D+Q)\le (2Q+L)+(2Q+R).
\]
Indeed the mixed product has one common predecessor and one common successor. The endpoints are either a gap or joined forward, since a reverse arc closes a triangle. If the middles in \(B\) are nonadjacent, extend their out-star from \(x\) by one arc from \(y\), giving mass at most \(bS\). Thus
\[
               B\le b^3/3+L+R+bS .
\]
On a gap with one common successor, a second common successor costs at most a factor \(b\) by a row extension. The two possible arcs between the successors have equal mass and are disjoint, giving \(2L\le bU\le b(bg-P)\). Similarly \(R\le bS\) by first fixing the earlier tail and its two nonadjacent targets and then requiring the arc to the second tail. With both extension equations, \(U=S\) and \(2R\le bS\) by the reversed common-neighbor argument.

For \(b>0\) put \(x=b/g\le2\) by (17). From \(P^2/g\ge b^4/(4g)+b^2S/(2g)\), in the general version
\[
 \frac{b^4}{4g}\le b^3/3+bH/2+b(7/4-x/2)S ,
\]
and in the double version the last two terms are replaced by \(b(2-x/2)S\). Use (17) and divide by \(b^2g\). Both give
\[
          x^2/4\le x/3+(1-x/2)(c-x)/3,
          \qquad x^2+2cx-4c\le0 .
\]
This proves (16), including the trivial zero case. These are explicit certificates, with no assertion of optimality at order four.

### A rational four-point witness

Here is a single finite construction indexed by the visible length \(r=\min(q,4)\ge3\). Put
\[
  m=2r+1,\quad l=6r-1,\quad
  B_0=I(m,2)[I(l,6)],\quad
  b_0=\frac1r+\frac1{rml},\qquad b=\frac1r+\frac1{2rml}.
\]
Draw four vertices independently and uniformly with replacement from \(B_0\). Coinciding samples give a gap. For a partial arrow prescription \(E\), let \(M(E)\) be the probability that it holds, leaving all other pairs unspecified. Replace these moments by
\[
     M'(E)=\mathbf1_{\{E\text{ has no cycle of length }\le r\}}
                     (b/b_0)^{|E|} M(E).                           \tag{18}
\]
Use inclusion-exclusion on each unspecified pair to recover the exact-pattern law, replacing a gap by the wildcard minus its two arrow extensions. Nonnegativity and square positivity require verification after this operation. The operation preserves the two degree equations because adjoining an edge to a new leaf never creates a cycle. It preserves disjoint pair products for the same reason.

For reproducibility the following is a finite arithmetic certificate. The matrix ranks are ordered by empty root, one root, and the three states of two roots (backward, gap, forward). All omitted rows for impossible flags are zero.

| Visible length | \(b\) | Positive words | Negative words | Ranks | Negative pivots |
|---|---:|---:|---:|---|---:|
| 3 | \(239/714\) | 549 | 0 | \(1,1,3,4,3\) | 0 |
| 4 | \(415/1656\) | 543 | 0 | \(1,1,3,4,3\) | 0 |

We specify the whole rational calculation so the certificate can be checked independently of a solver.

1. Use the six unordered pairs in lexicographic order and words over \(-1,0,1\). For the inner digit on \(h\le4\) labels fix the first residue to zero, enumerate the \(l^{h-1}\) remaining assignments and divide each word count by \(l^{h-1}\). Do the same for the outer digit with modulus \(m\), filling each equal-residue block independently by the inner table of its size. This computes the sampled probabilities by translation invariance.
2. For each position add the two arrow entries into the zero entry with other coordinates fixed. After all six passes the table is \(M\). Apply (18), then repeat the six passes with subtraction. This is the inverse on each three-entry fiber. The resulting \(3^6\) entries sum to one. Count their signs as in the table.
3. For each type, sum entries with the two indicated private restrictions, leaving intervening pairs free. Order the flags lexicographically. At a pivot \(p>0\) replace the trailing block by \(A_{ij}-A_{i1}A_{1j}/p\). At zero check that the remaining row is zero before skipping it. The table records the numbers of positive and negative pivots. This test is exact by completing the square.

The routines `digit_laws`, `transform`, `phantom`, `flag_check` and `psd_rank` in the [verifier](verify_astra_datg31.py) implement these finite sums and also directly check relabelings, forbidden patterns and every extension identity. Thus these are truncated probability laws with all stated square tests. They need not have consistent extensions to arbitrary horizons. \(\square\)

### What persists when the horizon grows

There is a further distributional obstruction at horizon \(k=q\) for every \(q>2\). If one omits only the square tests using **all** \(q\) labels and at least two roots, there are exchangeable \(q\)-point laws of density strictly greater than \(a\) with both extension equations and all remaining tests.

To see this use equal slots of \(I(2q+1,2)\) filled by circles of width \(a+\epsilon<1/(q-1)\). The common degree is \(a+\epsilon/(2q+1)\). In the sampled moments on \(q\) labels simply zero every prescription containing a \(q\)-cycle. No shorter cycle was possible. A sampled \(q\)-cycle must be chordless since a chord closes a shorter cycle, and it must lie inside a single slot. Its mass tends to zero by the simplex formula. For each cyclic ordering the change to the induced table is minus its mass times the product of (arrow minus gap) on the cycle edges and fixed gaps elsewhere. This follows by applying the inverse fiber transform to that one moment. All proper restrictions of the labels are unchanged. The two extension equations survive by the fresh-leaf argument.

Here is an explicit rational choice. Set \(m=2q+1,\ u=1/(16q^2),\ \epsilon=u/(8mq)\). Every proper subpattern obtained by deleting cycle edges with all other pairs gaps has probability at least \(m^{-q}(u/4)^{q-1}\) before correction. If \(1\le z<q\) edges are missing, put all points in one specified child and prescribe spacings \(a+(q-z)u\) for missing edges and \(a-zu\) for retained ones. They sum to one. Relative to the first point, vary each subsequent position independently forward by up to \(u/4\). Missing spacings exceed the new width, retained spacings lie inside it, and any two successive spacings sum to more than the width. For the all-gap word put \(q-1\) points equally spaced in one specified child with the same relative variations, and the last point in a specified nonadjacent outer slot. Here \(1/(q-1)-u/4>a+\epsilon\). The total absolute correction to any one such word is at most
\[
 (q-1)!\,m^{1-q}\frac{(q\epsilon)^{q-1}}{(q-1)!}
   <m^{-q}(u/4)^{q-1},
\]
by counting cyclic orders. Thus all probabilities remain nonnegative. For an empty or singleton root with two nonempty private sets covering the labels, the cycle has an edge between private sets, since deleting at most one vertex leaves it connected. Summing over that edge annihilates the correction. This proves the stated scope. Comparisons with rational endpoints reduce to finite cell assignments and relative orders of the within-cell coordinates.

This last argument alone does **not** certify the omitted matrices. The exact obstruction for arbitrary fixed \(k\) and sufficiently large \(q\) is (15). The two small orders additionally work across the entire range \(q\ge3\). We do not infer a strict gap for every pair \(k>4,\ 3\le q\le k\) in the full relaxation.


## 8. Removal, regular pairs and the reduced degree floor

[Pillar 11, §2.1](../astra_datg11_directed_flag_algebras_limits_and_digraphons_allq/report.md) gives the qualitative bridge using [Fox's directed removal lemma](https://annals.math.princeton.edu/wp-content/uploads/annals-v174-n1-p17-p.pdf#page=16). We give a separate elementary bound with an explicit quotient and loss accounting. It has the large parameter growth of an energy-increment proof.

### Theorem 9. Quantitative reduction

Take \(0<\varepsilon<1/4\). Define
\[
 t=\varepsilon/8,\quad \rho=\varepsilon/4,\quad
 \gamma=\min\{t,(\rho/2)^q/(2q)\},\qquad
 K_0=\lceil 2/t\rceil+1,\quad K_{i+1}=K_i 2^{2K_i},
 \quad K=K_{\lceil\gamma^{-5}\rceil},\quad \tau=t/K,\quad
 \xi=(\rho/2)^q/2 .
\]
If a kernel or a finite graph satisfies
\[
       t_2<4t^2,\qquad t_j<(\tau\xi)^j\quad(3\le j\le q),            \tag{19}
\]
one can delete mass at most \(\varepsilon\) to obtain a \(q\)-free kernel or graph. For finite graphs \(t_j=T_j/n^j\). In (19) one may instead use \(jC_j/n^j\) for \(j\ge3\). The construction gives a reduced matrix \(P\) on at most \(K\) cells, with zero diagonal, \(P+P^\top\le J\) and no directed closed walks of lengths \(3,\ldots,q\) on its positive entries. Its support is oriented when \(q\ge4\). In the absence of a four-cycle test, reciprocal **cell densities** may remain.

Let \(b\) be the original degree floor. For every \(0<\lambda<1\) with \(\varepsilon/\lambda<1\), there is a subcollection of mass \(s\ge1-\varepsilon/\lambda\) on which the conditional cell law \(p\) satisfies
\[
           s\min_i(Pp)_i\ge b-\lambda-(1-s).                       \tag{20}
\]
Here \(P\) is restricted to that subcollection. If the reduced instance has the soft CH bound \(\min_i(Pp)_i\le a\), then
\[
              b\le a+\lambda+(1-a)\varepsilon/\lambda .
 \tag{21}
\]
In particular at \(\lambda=\sqrt{(1-a)\varepsilon}\) the error is \(2\sqrt{(1-a)\varepsilon}\). Conversely, a larger floor under (19) forces an explicit finite soft violation. The same statements hold for a free input with (19) automatic.

*Proof.* On each unordered pair erase the smaller of the two opposite entries, breaking ties measurably by an order. The loss is at most \(\frac12\int\sqrt{W(x,y)W(y,x)}\le\sqrt{t_2}/2<t\). The result has oriented support. Use this kernel for the partition. In the finite setting apply every operation to whole vertices.

For distinct parts \(V_i,V_j\) of masses \(p_i,p_j\), call the ordered pair regular if all subrectangles of relative side masses at least \(\gamma\) have density within \(\gamma\) of its mean \(d_{ij}\). Start with \(\lceil1/t\rceil\) equal parts in the atomless case. In the finite case use parts of mass at most \(t\), or singletons if \(tn<1\). Grouping by \(\lfloor tn\rfloor\) in the other finite cases gives at most \(K_0\) parts. Internal squares have total arc mass at most \(t\), including the singleton convention. If irregular ordered pairs have total weight \(\sum p_i p_j>\gamma\), refine each part by all incoming and outgoing witness subsets. With \(k\) parts there are at most \(2k\) cuts per part. The energy \(\sum p_i p_j d_{ij}^2\), including diagonal pairs, lies in \([0,1]\). Its increment is the weighted sum of squared differences of new means from old means, by expanding the square. On a witnessing rectangle of relative area at least \(\gamma^2\) the mean changes by more than \(\gamma\). Jensen's inequality gives increment greater than \(\gamma^4 p_i p_j\) on this pair. Total increment exceeds \(\gamma^5\). Thus the stated bound on the number of parts suffices.

Erase all arcs meeting cells of mass below \(\tau\), all internal arcs, all irregular pairs, and all remaining ordered pairs of density below \(\rho\). The four costs are at most \(2t,t,\gamma,\rho\), respectively. Including the initial orientation cost gives at most \(4t+\gamma+\rho\le\varepsilon\). Keep erased cells as zero rows and columns. Define \(P_{ij}\) to be the retained pair density, zero elsewhere. The marginal inequality holds by orientation of the underlying support.

For clarity, any cyclic list of \(j\in[3,q]\) retained ordered pairs, including repeated cells, has return integral at least \((\tau\xi)^j\). Use a separate variable per occurrence, with its prescribed cell. Expose variables one at a time. At an unexposed occurrence keep the product \(f\in[0,1]\) of factors to already chosen neighbors. Its normalized integral on its cell is initially one and will be maintained at least \((\rho/2)^u\) after \(u\) such neighbors. For a regular pair and any future weight \(f\) of mean \(M\ge(\rho/2)^q\), fewer than a \(\gamma\) fraction of current choices give new mean below \((\rho/2)M\). Indeed, on any set of current choices of fraction at least \(\gamma\), integration over the level sets of \(f\) gives average at least
\[
                     (\rho-\gamma)(M-\gamma)\ge(\rho/2)M .
\]
The last inequality follows from \(\gamma\le\rho/4,\ \gamma\le M/4\). This applies also with the pair transposed in the calculation. Removing all bad choices costs at most \(q\gamma\) of the current normalized integral. The remaining integral is at least \((\rho/2)^q-q\gamma\ge\xi\). Iterated integration gives the claim. In a finite graph a repeated vertex would create a shorter closed subwalk. If using simple counts, first take a shortest reduced cycle of length at least three when the support is oriented, so its cells are distinct. If a reciprocal pair occurs and \(q\ge4\), use the alternating four-list first. Repeating a vertex there would require opposite arcs on the same vertex pair, already erased. With only the triangle test its cells are necessarily distinct.

These counts contradict (19) whenever a relevant list exists. A reciprocal pair in the quotient would give a four-list, explaining exactly where it is excluded. A surviving short return upstairs projects to such a list unless it is a digon, already impossible. For kernels the same conclusion follows by decomposing the nonnegative cycle integral over cell assignments. This proves removal.

Finally let \(l_i\) be the mean loss of outgoing mass on cell \(i\) measured from the original kernel, so \(\sum p_i l_i\le\varepsilon\). Discard cells with \(l_i>\lambda\). Every retained row originally averaged at least \(b\), lost at most \(\lambda\), and can lose at most \(1-s\) more on restriction. This gives (20) and hence (21). \(\square\)

**When can CH be used downstairs?** If the retained support is oriented and has a certificate of game value at most one, then for any cell law \(p\) a row has \(p_i+q(Pp)_i\le1\), by domination by the support matrix. In particular a certified interval substitution quotient works. Without an oriented support use a soft certificate, or verify the weighted inequality directly. More generally any class with a justified certificate on the resulting restricted quotient gives an explicit supersaturation alternative by choosing \(2\sqrt{(1-a)\varepsilon}<\eta\) and applying (19)–(21). Mere membership of the original graph in a special class need not survive partition and restriction. One cannot infer the unrestricted game conjecture from this reduction.

**Where cycles can be lost.** In \(q\) equal independent layers of size \(s\) put complete forward joins between successive layers and just one closing arc from the last layer to the first. There are \(s^{q-2}\) simple short cycles and exactly \(q s^{q-2}\) rooted short returns. All disappear on deleting a pair of density \(s^{-2}\), at cost \(1/(qs)^2\) in the full graph. At a scale with \(1/s\ge\gamma\) and \(1-s^{-2}>\gamma\) the endpoint rectangle witnesses irregularity. When \(s^{-2}<\rho\), even a pair passing the regularity test loses this closing arc to the sparse-pair deletion. Conversely two large parts with a dense orientation of every cross pair and no internal edges cannot support a triangle. Both directions can have positive cell density without a single digon. These facts explain the two distinct roles of regularity and marginal orientation.

## 9. Scope and reproducibility

The sparse breakpoint, the zero reversal minimum, the monotone bounds, the Haar single-trace minimum and the common-head game loss are exact in their stated regimes. Formula (4) determines larger budgets by coefficient extraction. It does not give a short closed form for their minima. The radius equivalence leaves unrestricted local CH open to exactly the same extent as global CH. The small flag laws certify a limitation of the specified truncation. They do not forbid stronger arguments using additional global information.

The standalone [Python verifier](verify_astra_datg31.py) uses integer counts and rational arithmetic. It checks compositions against paths, joint polynomials against subset enumeration, conflict packings, reversals, interval and nonuniform band traces, the two game strategies, module closures and return tests in both prime constructions, the rooted calculation, flag laws and Schur complements, periodized Haar slices and the exceptional-layer example. The finite loops are checks of the arguments, except for the explicitly finite four-point certificate in §7. They are not used to extrapolate theorems in \(q\).

For the cut calculation enumerate source sets by Gray code. For a fixed set, summing positive column sums or the negatives of negative column sums optimizes over the target set. This is exact even for aligned step kernels, by separate linearity in the fractions taken from each cell. For the interval and the two-level cycle of the same order the computed values are

| Order | Aligned edit | Aligned cut | Minimum edit over bijections | Minimum cut over bijections |
|---:|---:|---:|---:|---:|
| 9 | \(4/27\) | \(2/81\) | \(4/27\) | \(2/81\) |
| 16 | \(1/8\) | \(1/32\) | — | — |

At order nine the rotations of the three blocks and of each internal cycle reduce the exhaustive bijection test to \(9!/3^4\) representatives. The table does not identify an optimum over fractional couplings. For a monotone deletion of \(e\) arcs on \(n\) vertices, both coupled distances are exactly \(e/n^2\), since the whole square witnesses the mass difference and the original alignment attains it. For two specified reversals the verifier also checks the signed aligned rectangle optimization.

From the repository root run

```bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg31_directed_stability_supersaturation_flag_limits_allq/verify_astra_datg31.py
```

