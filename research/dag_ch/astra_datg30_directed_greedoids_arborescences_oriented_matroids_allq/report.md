# Branchings with a deadline, pooled root sets and signed circuits

*Directed Algebraic & Topological Graph Theory, Pillar 30*

## Abstract

A deadline of \(q\) leaves only one unit of fractional out-tree packing at a specified root of \(I(qd+1,d)\). One more level restores \(d\) arc-disjoint trees. With simultaneous roots the entire deadline-\(q\) demand region is given by cyclic window inequalities. We obtain these results alongside a substitution calculus for rooted rank polynomials, cut profiles and modular flow and tension enumerators.

For the weighted Caccetta–Häggkvist inequality we distribute \(q\) marks per root on short out-trees and pool the capacities at their heads. On \(I(qe+1,e)[I(qd+1,d)]\) the least integral group size is \(qe+1\), independently of \(d\). At this minimum the roots form a transversal and the selected stars partition into spanning trees of depth \(q\). On the square of a directed \(m\)-cycle, \(m=q+1\), the least fractional group size is exactly \(\lceil 2(m+1)/3\rceil\). These thresholds persist on irregular strong extensions. In particular the method strictly extends two earlier sufficient conditions.

We also determine where a vertex-marked oriented-matroid version ceases to be graphic. One extra rank suffices for failure, and there are both regular and uniform realizable counterexamples. Finally, even the signed graphic matroid together with the multiset of all rooted branching greedoids can lose the game value. A common identification of the arcs restores reconstruction. The general graph conjecture remains open in this work.

## 1. Conventions and the score

Throughout, \(q\ge2\) is an integer. A digraph \(D=(V,E)\) is finite, simple, loopless, of positive order \(n\), with adjacency matrix \(A\) indexed tail first. Opposite arcs are distinct. Write \(O(x),I(x)\) for open successor and predecessor sets. A graph is \(q\)-free if it has no positive closed walk of length at most \(q\), equivalently no directed cycle that short. We use
\[
 M=I+qA,\qquad
 v_q(D)=\max_{w\in\Delta_V}\min_x(Mw)_x
       =\min_{p\in\Delta_V}\max_y(M^\top p)_y.                    \tag{1}
\]
Here \(\Delta_V\) is the probability simplex. Finite minimax gives the second expression. A **certificate** is a probability \(p\) with \(p_y+q p(I(y))\le1\) for all \(y\). Thus \(v_q\le1\) says that every nonnegative weight has some score \(w_x+q w(O(x))\le w(V)\). Uniform weight gives \(n\ge1+q\delta^+\). The converse at a single graph is not used.

The tight interval \(I(n,d)\) has vertices \(\mathbb Z/n\), arcs of steps \(1,\dots,d\), and here \(n=qd+1\) unless stated otherwise. In a substitution \(B[H_i]\) each vertex \(i\) is replaced by a nonempty fiber \(V_i\) of size \(n_i\), with all forward joins prescribed by \(B\). The girth and substitution facts used below are [Pillar 12, §§3–4](../astra_datg12_tropical_geometry_chip_firing_and_directed_sandpiles_allq/report.md). In particular freeness holds exactly when all ingredients are free. A doubly regular graph of degree \(d\) at order \(qd+1\) has value one and uniform optimal laws. These are unique since \(M\equiv I\bmod q\) is nonsingular and uniform averaging forces all constraints tight.

We use **out**-arborescences, including the empty tree on its root. For a vertex set \(U\), \(\delta^-(U)\) consists of arcs entering from outside, and \(\delta^+(U)\) leaves it. The depth of a tree is the greatest distance from the root in that tree. Every arc returning from a descendant to an ancestor at tree distance \(j\) requires \(j+1>q\). More generally any return path of length \(b\) requires \(j+b>q\). Forward shortcuts are allowed.

The paper distinguishes three kinds of data. An arc in a packing of spanning trees is charged once to the tree using it. A marked tail in the score problem charges **every** outgoing arc. A signed circuit records the incidences up to the information retained by the oriented matroid. The distinctions account for the different min–max and reconstruction statements below.

## 2. Rooted rank and a finite substitution calculus

For \(F\subseteq E\) let \(R_h(F,r)\) be the vertices at distance at most \(h\) from \(r\) in \(F\), including \(r\). Put \(\rho_h(F)=|R_h(F,r)|-1\) and \(b_h=\rho_h(E)\). Use \(h=n-1\) for unrestricted reachability. Define
\[
 G_{r,h}(t,z)=\sum_{F\subseteq E}t^{b_h-\rho_h(F)}z^{|F|-\rho_h(F)}.       \tag{2}
\]
At unrestricted depth this is the [Gordon–McMahon polynomial](https://webbox.lafayette.edu/~gordong/pubs/greedoid.pdf) of the directed branching greedoid. The full two-variable polynomial matters here. For example, at a root reaching all vertices its constant term counts spanning out-trees.

**Theorem 1 (rank, deadline and substitution).** The function \(\rho_h\) is the maximum size of a depth-\(\le h\) out-tree in \(F\). At \(h=q\) the feasible system can fail greedoid exchange even on strong \(q\)-free graphs. The following min-plus and polynomial laws compute respectively every individual rank and all of (2), with arbitrary nesting of substitutions.

*Proof.* A shortest-path tree attains the stated size and no tree can reach any further vertex. At unrestricted depth one deletes a leaf for accessibility. In a larger tree take the first arc along a root path leaving the vertex set of the smaller one to augment it. For the deadline obstruction take a path of length \(q\) from \(r\) to \(x\), add \(r\to x\), and give \(x\) exactly \(q\) new leaf children. Return from each leaf to \(r\) by a path of length \(q+1\), sharing the same \(q\) intermediate vertices. Every cycle uses a return path. The long path is feasible of size \(q\), the shortcut and leaf star are feasible of size \(q+1\), and no arc of the latter augments the former. We therefore call (2) at a deadline a rank enumerator.

For individual ranks let \(D_0\) be block diagonal with shortest-distance matrices in the selected internal arcs, zero diagonal and infinity between fibers. Let \(X\) have cost one on selected cross arcs and infinity elsewhere. With min-plus multiplication and entrywise minimum \(\oplus\), the distance matrix through the deadline is obtained by truncating entries above \(h\) in
\[
                 D_0\left(\bigoplus_{j=0}^{h}(X D_0)^j\right) .                 \tag{3}
\]
Here the leading \(D_0\) multiplies the entire sum, including its identity term. Split a walk at its cross arcs to obtain one inequality, and concatenate minimizing pieces for the other. This works for arbitrary partial joins. In the full graph the distance between distinct fibers is the base distance. Within \(V_i\) it is the minimum of the internal distance and the length of a shortest positive base return at \(i\), with infinity allowed. Distances at most \(q\) within a free fiber thus use only internal paths.

For the polynomial law take a finite alphabet \(\mathcal L\), vertex weights \(u_v(a)\) and directed interaction \(K(a,b)\) in a commutative ring. Retain the table
\[
 Z_D(c)=\sum_{\sigma:\operatorname{hist}(\sigma)=c}
        \prod_v u_v(\sigma_v)\prod_{xy\in E}K(\sigma_x,\sigma_y).
\]
Here \(c_a\) counts vertices of color \(a\). Then
\[
 Z_{B[H_i]}(c)=
 \sum_{\sum c_i=c}\prod_i Z_{H_i}(c_i)
       \prod_{ij\in E(B)}\prod_{a,b}K(a,b)^{c_{ia}c_{jb}}.          \tag{4}
\]
Every cross pair is counted once. Bilinearity of the exponents in the histograms implies associativity under nesting. The one-vertex table is the unit for substitution. This is an enriched law. An unmarked scalar polynomial of a fiber need not contain the boundary information used in (4).

On \(I(qd+1,d)\) a second evaluation needs only a shift register. Index a matrix \(P_i\) by words of length \(d\). From \(a_1\cdots a_d\) append \(b\), dropping \(a_1\), with weight
\[
        u_i(b) X_b\prod_{j=1}^d K(a_j,b).
\]
All other entries vanish. Then \(\sum_c Z_D(c)X^c=\operatorname{tr}(P_0\cdots P_{n-1})\). A cyclic word with labeled positions has exactly one consistent initial register, the last \(d\) letters. All arcs are charged at their heads.

To specialize to (2) take letters \(0,\infty,1,\bar1,\ldots,h,\bar h\). Denote their unsigned levels by \(\ell\). Force \(0\) at \(r\) and forbid it elsewhere. Give \(0,\infty\) weight one and the two versions of a finite positive level weights \(s,-s\). Set \(K(a,b)=1\) in either of the following circumstances, and \(1+z\) otherwise.

* \(\ell(a)<h\) and \(\ell(b)>\ell(a)+1\).
* \(b\) is barred and \(\ell(a)=\ell(b)-1\).

In the expansion a factor one forbids selection of that arc. For a prescribed unsigned labeling, summing the bar choices enforces at least one selected parent in the previous level for every finite nonroot. The first rule prevents shorter paths, including any path to infinity within the deadline. Induction on levels in both directions gives the unique truncated distance labeling of each \(F\). Consequently
\[
 \sum_c Z_D(c)=\sum_F s^{\rho_h(F)}z^{|F|},\qquad
 G_{r,h}(t,z)=t^{b_h}\left.\sum_c Z_D(c)\right|_{s=(tz)^{-1}}.       \tag{5}
\]
The resulting exponents are nonnegative. Replacing \(z\) on individual arcs by separate variables gives the labeled version before collecting histograms, with (4) valid for a common interaction per ordered pair of fibers. This proves the theorem. \(\square\)

**Tree counts.** For spanning trees of depth at most \(h\) one can avoid cancellation entirely. Sum over \(\ell(r)=0\) and \(\ell(v)\in[1,h]\) elsewhere, taking
\[
     \kappa_{r,h}=\sum_\ell\prod_{v\ne r}
                     |\{u\in I(v):\ell(u)=\ell(v)-1\}|.             \tag{6}
\]
Parents are independent choices and levels decrease to the root. The interval recurrence uses the preceding \(d\) letters in this product. For unrestricted counts we invoke [Pillar 12, Theorems 3.1 and 4.1](../astra_datg12_tropical_geometry_chip_firing_and_directed_sandpiles_allq/report.md) on the **reversed graph**, since its convention counts toward the root. In our notation
\[
 \kappa_r(I(n,d))=n^{-1}\prod_{\zeta^n=1,\ \zeta\ne1}
                         (d-\zeta-\cdots-\zeta^d).
\]
For \(r\in V_k\) let \(L_i=\operatorname{diag}(d^-_{H_i})-A_{H_i}^{\top}\),
\(c_i=\sum_{j\to i}n_j\), \(C=\operatorname{diag}(c)-A_B^\top\operatorname{diag}(n_i)\),
\(D_i=L_i+c_i I\), \(R_i(z)=\det(L_i+zI)/z\) after polynomial division. With a hat denoting principal deletion,
\[
 \kappa_r(B[H_i])=\det C_{\widehat k}\,
       \frac{(\mathbf1^\top\operatorname{adj}D_k)_r}{n_k}
       \prod_{i\ne k} R_i(c_i).                                    \tag{7}
\]
This includes zero external indegrees and unreachable roots. In (2), \([t^0z^0]\) counts maximum feasible sets. It equals (6) when \(b_h=n-1\), while (6) is zero if \(b_h<n-1\).


## 3. Cuts, dijoins and modular enumerators

**Theorem 2 (profiles and dual enumerators).** The following evaluations use the same histogram composition and circular transfer as Theorem 1. They compute the cut minima including prescribed roots, the entire dicut family and its covering and packing enumerators, and the flow and tension support polynomials. They apply to every free substitution, with no connectivity hypothesis.

**Entering cuts.** For one root \(r\) let \(g_i(s)\) be the minimum internal entering cut of an \(s\)-set in fiber \(i\), requiring it to miss \(r\) if present. Use infinity for an impossible choice. For \(n>1\) the maximum number of arc-disjoint spanning out-trees rooted at \(r\) is
\[
 \lambda_r=\min_{\sum s_i>0}
 \left[\sum_i g_i(s_i)+\sum_{i\to j}(n_i-s_i)s_j\right].            \tag{8}
\]
For recursive use retain the minimum separately at each total size. In the prescribed-root version give vertex \(x\) multiplicity \(b_x\in\mathbb N\), remove the exclusion of \(r\), and add \(b(U)\) to each local entering cost. Then all \(\sum b_x\) requested spanning trees exist disjointly iff the minimum in (8) is at least \(\sum b_x\).

*Proof.* For fixed sizes the internal choices separate and the cross summands count arcs exactly. Apply [Edmonds' disjoint branchings theorem, prescribed root sets](https://arxiv.org/abs/1705.00471) with singleton root sets. The condition on each nonempty \(U\) is \(d^-(U)\ge\sum b_x-b(U)\). For common root, cuts containing it are automatic. Nonnegative integer capacities are parallel copies. At one vertex the empty spanning tree may be requested any number of times, with the minimum over an empty family taken as infinity. \(\square\)

**Which cut convention?** The following explicit generating functions also resolve several uses of “directed \(k\)-cut.” On binary colors with \(U\) the ones, set \(K(0,1)=X,\ K(1,0)=Y\), the other entries one. Keep the sizes. The coefficient of \(X^kY^j\) counts shores with \(k\) entering and \(j\) leaving arcs. For an ordered partition into \(k\) nonempty classes use colors \(1,\ldots,k\), \(K(a,b)=X_{ab}\) for \(a\ne b\) and \(K(a,a)=1\), retaining only positive histogram entries. Least total cross degree gives the minimum all-crossing cost, and least degree in variables with \(a<b\) gives the forward cost. The latter is also the fewest deletions leaving at least \(k\) strong components. Indeed reversing a topological order of surviving components and grouping consecutive classes forces all such forward arcs deleted. Conversely after their deletion distinct classes cannot be mutually reachable. These are exact finite transfer formulas on the intervals even when \(k\) varies.

A **dicut** here is a nonempty entering cut with no leaving arcs. A dijoin meets every dicut. Keep the binary terms of \(Y\)-degree zero and positive \(X\)-degree, retaining vertex labels by the factors \(u_v(1)=Z_v\). Equivalently list successor-closed shores. In a substitution each chosen nonempty fiber part forces the entire next fiber along every base arc, and each part is internally successor-closed. Deduplicate equal cut sets to obtain \(\mathcal D\). The following polynomials require only this family and \(E\), writing \(m_E=|E|\).
\[
\begin{aligned}
 J(X)&=\sum_{\mathcal S\subseteq\mathcal D}(-1)^{|\mathcal S|}
                   (1+X)^{m_E-|\bigcup\mathcal S|},\\
 P(Y)&=\operatorname{sf}\prod_{C\in\mathcal D}(1+Y\,x^C)
                  \big|_{x=1},\\
 W_k&=\sum_{\mathcal S\subseteq \mathcal D\times[k]}(-1)^{|\mathcal S|}
          \prod_{a\in E}\left(1+k-
           |\{j:\exists C\ni a,\ (C,j)\in\mathcal S\}|\right).
\end{aligned}                                                       \tag{9}
\]
Here \(x^C=\prod_{a\in C}x_a\), and \(\operatorname{sf}\) drops nonsquarefree monomials in the \(x\)'s before evaluation. Inclusion–exclusion on missed cuts proves that \(J\) enumerates dijoins by size. The squarefree condition counts disjoint dicut subfamilies. The [Lucchesi–Younger theorem](https://doi.org/10.1112/jlms/s2-17.3.369) identifies \(\min\deg J=\deg P\), where the minimum is over nonzero terms. One may work separately in weak components since every dicut contains a nonempty component cut. For \(W_k\), color an arc unused or by one of \(k\) labels and exclude each event that a label misses a cut. Thus \(W_k>0\) tests \(k\) pairwise disjoint dijoins. This last optimization is distinct from Lucchesi–Younger. No Woodall equality is assumed. A required \(k\)-fold hit by a single set is enumerated by
\[
  \prod_{a\in E}\left(1+X\prod_{C\ni a}u_C\right)
\]
by retaining terms with every \(u_C\)-exponent at least \(k\), then setting all \(u_C=1\).

For \(I(qd+1,d)\) and every strong substitution there are no dicuts. Hence \(J=(1+X)^{m_E}, P=1, W_k=(1+k)^{m_E}\). The minimum dijoin and maximum dicut packing have size zero. With empty dijoins permitted the labeled feasibility test passes for all \(k\). The nonempty entering-cut minimum on the interval is \(d\) by §4. A one-sided dicut and a rooted entering cut cannot be interchanged here.

**Flows and tensions.** Fix any modulus \(b\ge2\), in particular \(b=q\). Use incidence columns \(e_x-e_y\) for \(x\to y\). Flows are in the modular kernel and tensions are potential differences, with either common sign convention. For \(S\subseteq E\) write \(c(S)\) for the number of weak components including isolates. With a variable \(z\) recording support size, the two exact polynomials are
\[
\begin{aligned}
 \Phi_b(z)&=\sum_S b^{|S|-n+c(S)} z^{|S|}(1-z)^{m_E-|S|},\\
 \Theta_b(z)&=\sum_S b^{c(S)-c(E)} (1-z)^{|S|} z^{m_E-|S|}.       \tag{10}
\end{aligned}
\]
Indeed an arbitrary assignment on the cotree arcs of \(S\) extends uniquely by leaf elimination to a flow on \(S\). A tension vanishing on \(S\) comes from a potential constant on its components, modulo constants on components of \(E\). Expand the conditions of containment of a support, respectively a zero set, to get (10). This proves the formulas over composite moduli too. Highest coefficients count nowhere-zero objects and are the ordinary Tutte evaluations
\[
 (-1)^{m_E-n+c(E)}T(0,1-b),\qquad (-1)^{n-c(E)}T(1-b,0)
\]
in that order, by the subset expansion of \(T\).

Here are directed refinements and direct transfers for (10). With colors \(\mathbb Z/b\), sum (4) for \(K(i,j)=u_{j-i}\) and divide by \(b^{c(E)}\) to obtain the complete residue enumerator of tensions. Setting \(u_0=1\) and all other \(u_j=z\) gives \(\Theta_b\). For odd \(b\), assigning distinct weights to the two halves of the nonzero residues gives the [Awan–Bernardi \(A\)-polynomial specialization](https://arxiv.org/abs/2204.00162). For flows work in \(x_v^b=1\) at each vertex, retaining the constant residue in
\[
       \prod_{uv\in E}\sum_{j=0}^{b-1} u_j(x_u/x_v)^j.               \tag{11}
\]
The exponent at a vertex is its divergence. Internal factors multiply with the rectangular products over each base arc, before taking constant residues. On the interval a \(d\)-place register of pending incoming residues suffices. If its state is \(h_1,\ldots,h_d\), choose outgoing residues \(a_1,\ldots,a_d\) summing to \(h_1\) modulo \(b\), pay \(\prod_j u_{a_j}\) and shift to \(h_2+a_1,\ldots,h_d+a_{d-1},a_d\). The trace of the \(n\)-th power counts each flow once since the previous \(d\) steps determine all pending residues. Alternatively (4) with \(K(i,j)=1+z[b\mid i-j]\) sums to \(\sum_S b^{c(S)}z^{|S|}\) by expanding the monochromatic edges. This one table suffices for both support polynomials by (10), and interpolation in the number of colors recovers the full rank-size distribution. \(\square\)


## 4. The deadline changes the packing problem

Let \(\mathcal A_h(r)\) be the depth-\(\le h\) spanning out-trees and give arcs nonnegative capacities \(c_a\). For a price \(p\ge0\) put
\[
 L_h(r,p)=\min_{\ell}\sum_{v\ne r}
          \min_{u\to v,\ \ell(u)=\ell(v)-1}p_{uv},                   \tag{12}
\]
with the levels of (6) and empty minimum infinity. We take \(n>1\).

**Theorem 3 (prices and a sharp deadline).** Fractional demands \(b_r\ge0\) are achievable simultaneously iff
\[
             \sum_r b_r L_h(r,p)\le\sum_a c_a p_a
                    \qquad\text{for every }p\ge0,                   \tag{13}
\]
omitting zero-demand terms. The one-root maximum is \(\min\{c\cdot p:p\ge0,\ L_h(r,p)\ge1\}\). On \(I(qd+1,d)\) with unit capacities the one-root optima, integral and fractional, are respectively \(0,1,d\) for \(h<q,\ h=q,\ h\ge q+1\). More generally at height \(q\), for capacities \(c_{xy}=c_x\) common to all arcs from a tail, the exact simultaneous region is
\[
                       \sum_{j=0}^{q-1} b_{x-jd}\le c_x
                             \qquad(x\in V).                       \tag{14}
\]
For integer requests and capacities (14) also suffices integrally. With unit capacities the maximum total is \(d+1/q\) fractionally and \(d\) integrally. At the integral maximum the roots are consecutive in unit-step order.

*Proof.* Choose nonnegative masses on trees with the specified sums and aggregate arc usage at most \(c\). Minimum tree price is (12) by independent parent choice. Separate the capacity vector from the sum of the scaled convex hulls of tree incidence vectors plus the nonnegative orthant. The normal is nonnegative and the minimum separates by root, giving (13). For an empty tree family a positive request fails outright. The one-root form follows also by linear programming duality. Without a deadline the prescribed-root cuts of §3 suffice by clearing denominators, then taking limits.

From \(r\) the vertex \(r+qd\) needs at least \(q\) steps. At exactly \(q\) all increments are \(d\), since the total is at most \(qd<n\). Thus every tree uses the \(q\) step-\(d\) arcs with tails \(r+jd,\ 0\le j<q\). This proves necessity in (14). Take **all** \(d\) arcs from each such tail. Their head intervals partition \(V\setminus\{r\}\), and the step-\(d\) chain connects them. Call the resulting tree \(F_r\). These trees attain (14) with the prescribed masses. For the fixed root a price one on any forced arc proves the fractional upper bound one.

Sum (14) and use the constant request \(1/q\). For an integral optimum, multiplication by \(d\) orders the vertices in one cycle since \(\gcd(n,d)=1\). Each chosen root occupies \(q\) consecutive positions of this order. At \(d\) choices only one gap of one position is left. The next start across each gapless join is \(qd\equiv-1\bmod n\) from the previous start in the original coordinates. This proves the consecutive-root classification and its converse.

It remains to restore the fixed-root packing. Put \(r=0\). For \(a=1,\dots,d\) start a tree with \(0\to a\) and the chain
\[
                  a,\ a+d,\ldots,a+(q-1)d.
\]
Give each \(y\ne0,a\) the greatest chain member strictly below \(y\) as parent, using the last member if \(y<a\). In the latter case the cyclic step is \(d+1+y-a\in[1,d]\). Every depth is at most \(q+1\). For a fixed head the nonzero parents are distinct by residue modulo \(d\), and only one tree can use parent zero there. The \(d\) trees are disjoint and exhaust every arc whose head differs from zero. A singleton head cut gives the upper bound \(d\). \(\square\)

In particular a cut-only extension of Edmonds with the original shores and capacities is false by an unbounded factor even at tight order. General tree prices in (13) can carry information that an entering cut misses. There is also no necessity of a depth-\(q\) spanning tree for (1). At common order \(n=2(q+1)\) take the bare cycle and the directed cycle of \(q+1\) independent pairs with all consecutive joins. Both are strong and free. The former misses distant vertices by the deadline and the latter misses the partner of the root. Thus the fixed-root deadline optima vanish everywhere in both graphs, yet the values in (1) are \((1+q)/n\) and \((1+2q)/n\) by uniform averaging. The score consequence below uses a different feature of \(F_r\), namely that its selected tails use whole stars.

## 5. Pooling head capacities on short out-trees

Let \(C_r=R_{q-1}(E,r)\). One shortest-path tree of depth at most \(q-1\) spans \(C_r\). A mark placed at \(x\in C_r\) charges one unit on each outgoing arc from \(x\). Such an arc cannot return to \(r\). Marks may be fractional. We first allow the marks of a root to occupy any vertices of its tree, with repetition. The extremal integral constructions will use paths of distinct vertices.

Fix \(t\ge1\) and a nonempty family \(\mathcal R\) of \(t\)-subsets of \(V\). A **pooled certificate** consists, at every \(R\in\mathcal R\), of numbers \(z^R_{rx}\ge0\) for \(r\in R,\ x\in C_r\). Extend by zero and require
\[
 \sum_x z^R_{rx}=q,\qquad
 l^R_x=\sum_{r\in R}z^R_{rx},\qquad
 A^\top l^R\le t\mathbf1-\mathbf1_R,\qquad
 l^R/q\in K_{\mathcal R}:=\operatorname{conv}\{\mathbf1_S:S\in\mathcal R\}.
                                                                    \tag{15}
\]
The last condition permits a transition to another set of roots. Only the **aggregate** head bound is imposed. Integral means that the \(z\)'s are integers. Write \(t_{\mathbb R},t_{\mathbb Z}\) for the least feasible group sizes, infinity if absent.

**Theorem 4 (a weighted branching criterion and its dual).** Either version of (15) implies weighted CH. At a fixed \(R\), a prescribed aggregate \(l\ge0\) of mass \(qt\) admits the root allocation exactly when
\[
      l\left(\bigcup_{r\in X}C_r\right)\ge q|X|\qquad (X\subseteq R).    \tag{16}
\]
The allocation can be integral for integral \(l\). Without prescribing \(l\), fractional feasibility at \(R\) is equivalent to
\[
 q\sum_{r\in R}\min_{x\in C_r}\big((Aw)_x+f_x\big)
       \le t\,w(V)-w(R)+q\max_{S\in\mathcal R} f(S)
       \quad(w\ge0,\ f\in\mathbb R^V).                              \tag{17}
\]
For a matroid base family of rank \(t\), the final constraint in (15) becomes \(l(U)\le q\,\operatorname{rk}(U)\) for all \(U\), with total \(qt\). Thus the sets in (16) govern placement, while the head inequalities govern collisions. These are separate tests.

*Proof.* Decompose \(l^R/q\) into incidences with probabilities \(P_{RS}\). Let \(\pi\) be any stationary probability of \(P\) and \(p=t^{-1}\sum_R\pi_R\mathbf1_R\). Then \(\sum_R\pi_R l^R=qt p\). Average the head bounds and divide by \(t\) to get \(M^\top p\le\mathbf1\). Even a single placement gives the literal estimate
\[
           qt\delta^+\le\sum_x l_x d^+(x)\le t(n-1).               \tag{18}
\]
For (16) use a source supplying \(q\) at each root, unrestricted edges to its allowed centers and capacities \(l_x\) to the sink. The minimum cut and integral flow theorems give the assertion.

For (17) let \(L=\sum_{r\in R}q\Delta_{C_r}\) with each simplex extended by zeros. Intersect
\[
 \{(A^\top l,l):l\in L\}
 \quad\text{with}\quad
 \{(y,k):y\le t\mathbf1-\mathbf1_R,\ k\in qK_{\mathcal R}\}.
\]
The first set is compact. A strict separation with smaller values on the second requires \(w\ge0\) on the first coordinate. Its two support values are exactly the two sides of (17). For the matroid assertion, indicators of bases satisfy the inequalities. Sort any linear objective in decreasing order. The greedy basis attains the upper bound on every prefix at once, by extension of independent sets. Telescoping adjacent objective differences and using the total proves equality of the support functions. \(\square\)

**Relation to earlier criteria.** At \(t=1\) this is precisely the closed-support fractional test of [Pillar 4, Theorem 4](../astra_datg4_beyond_hamidoune_submodular_isoperimetry_allq/report.md). In particular [Pillar 9, §9](../astra_datg9_directed_sheaves_and_gammoids_allq/report.md) supplies it when each center belongs to at most two maximal traces at each root. The bound \(\tau_2\ge2q\) there is unconditional for sinkless free digraphs. Its conversion to the desired fractional optimum uses additional structure. The reachable full-exponent forests of [Pillar 19, Theorem 19](../astra_datg19_polyhedral_tropical_ehrhart_lorentzian_allq/report.md) give integral placements at \(t=1\), since paths among \(q\) tails use at most \(q-1\) steps. A sink itself gives a trivial certificate. Theorems 5 and 6 show strict extension even when one allows all singleton fractional placements.

The family of **sets** matters. Allowing multisets of arbitrary size with multiplicity in the reserved capacity would recover (1) immediately. Clear a rational certificate to multiplicities \(b\), take the sole multiset \(b\), and put \(q\) marks per copy on itself. Conversely stationary averaging still works. Thus a claim for that relaxed model alone would merely encode the original problem.

**When the marks actually pack trees.** For integral \(l\) take \(l_x\) copies of each arc out of \(x\). At equality in the head bounds these copies decompose into \(t\) spanning out-trees with the specified roots exactly when every nonempty \(U\) has at most \(t(|U|-1)\) internal copies. Indeed summing entering degrees gives \(t|U|-|U\cap R|\), so subtraction gives precisely the prescribed-root criterion of §3. For slack bounds the same internal inequalities characterize decomposition into \(t\) spanning forests, each with its designated root of indegree zero and possibly other roots. Necessity follows by summing forest inequalities. For sufficiency adjoin a vertex \(o\), put \(t\) copies of each \(r\to o\) for \(r\in R\), and add \(t-[v\in R]-(A^\top l)_v\) copies of \(o\to v\). A shore containing \(o\) either contains all designated roots or receives at least \(t\) arcs. Other shores satisfy the preceding subtraction argument. Delete \(o\) from the resulting trees. Unused surplus arcs into \(o\) cause no loss since all available incoming arcs at each old vertex must be used. The deadline is a further condition. We next attain it by explicit constructions.


## 6. A hierarchy of exact integral thresholds

Write \(L=qe+1,\ N=qd+1\) with \(e,d\ge1\). In this section \(P_a\) denotes the indicator of the \(q\) tails \(a+jd,\ 0\le j<q\) in \(H=I(N,d)\). By the construction in Theorem 3,
\[
                    A_H^\top P_a=\mathbf1-e_a.                      \tag{19}
\]
The matrix \(A_H^\top\) is invertible. Subtracting consecutive zero window sums gives equality of entries at displacement \(d\), which generates the circle. A zero constant window sum then forces zero. Use \(P^B_i\) for the corresponding columns on \(B=I(L,e)\).

**Theorem 5 (transversal rigidity and packing).** For \(D=B[H]\),
\[
                  t_{\mathbb Z}(D)=L,\qquad
                  t_{\mathbb R}(D)=L\quad\text{if }d\ge L-1.        \tag{20}
\]
Every feasible integral placement of size \(L\) uses exactly one root \(a_i\) in each fiber, and its aggregate there is \(P_{a_i}\). The same rigidity holds fractionally when \(d\ge L\). For every transversal, all arcs from the selected tails partition into \(L\) arc-disjoint spanning out-trees of depth \(q\), one per prescribed root. The lower bounds already hold without the transition condition or the ball restrictions. Moreover, on the \(k\)-fold lexicographic power of \(C_{q+1}\),
\[
                       t_{\mathbb Z}=(q+1)^{k-1}.                   \tag{21}
\]

*Proof of the lower bounds.* The common degree \(Ne+d\) satisfies \(1+q(Ne+d)=LN\). Hence (18) forces equality at **every** head. Let \(R_i\) denote the set of local root coordinates in fiber \(i\), \(b_i=|R_i|\), \(l_i\) the internal vector and \(S_i=l_i(V_i)\). The residual capacities \(U_i=t-\sum_{j\to i}S_j\) satisfy
\[
 A_H^\top l_i=U_i\mathbf1-\mathbf1_{R_i},\quad
 d S_i=N U_i-b_i,\quad U\ge0,\quad \sum_i U_i=t.                    \tag{22}
\]
The last identity uses \(\sum S_i=qt\). Since \(A_B^\top S=t\mathbf1-U\), the outer analogue of (19) and invertibility give \(S=\sum_i U_i P^B_i\). If \(U_i=0\), (22) forces \(S_i=0\). The summand at \(i-e\) contributes \(U_{i-e}\) to \(S_i\) because \(q\ge2\). This propagates a zero around the entire circle, impossible. Thus all \(U_i>0\). For integral marks \(U_i\) are integers, so \(t\ge L\). At equality \(U=\mathbf1,\ S=q\mathbf1,\ b=\mathbf1\), and (19) gives the claimed unique aggregate. More generally if \(a l\) is integral then \(at\ge L\).

For the fractional bound the inner equations give
\[
             l_i=\sum_{a\in R_i}P_a+\lambda_i\mathbf1,\qquad
             \lambda_i=(U_i-b_i)/d,\qquad \sum_i\lambda_i=0.        \tag{23}
\]
If \(t\le d\), the \(q b_i\) selected positions counted with repetition cannot cover \(N=qd+1\). A vacant coordinate shows \(\lambda_i\ge0\) for each \(i\), so all vanish. Now \(S=q b,\ U=b\), whence \(M_B^\top b=t\mathbf1\). Its unique solution is \(b_i=t/L\). Since the root counts are integral this excludes \(0<t<L\) when \(d\ge L-1\), and forces transversals also at \(t=L\) when \(d\ge L\).

*Construction and closure.* For any transversal \(R=\{(i,a_i)\}\), at the root \((i,a_i)\) mark the \(q\) vertices
\[
             (i+je,\ a_{i+je}+jd),\qquad 0\le j<q.                 \tag{24}
\]
These are mutually vertex-disjoint paths as the starts vary. Indeed the local increment determines \(j\) and then the block determines \(i\). Each fiber receives \(P_{a_i}\). External incoming load is \(qe=L-1\), and (19) pays exactly the residual. For each \(j\) the vertices in position \(j\) form another transversal. Averaging their incidences gives \(l/q\), establishing (15) with the family of all transversals. This proves (20).

*Decomposing the selected arcs.* The tree rooted at \((i,a_i)\) takes the full internal star tree \(F_{a_i}\) of its own fiber. From the \(j\)-th vertex of (24) it takes every arc to each of the \(e\) fibers at offsets \(je+1,\ldots,je+e\) from \(i\). These target intervals partition all other fibers, and the sending vertex for \(j>0\) is at depth \(j\). The tree has depth \(q\), which is necessary since any predecessor of its root must be that far away. Internal arcs are partitioned by the root fiber. Each selected tail appears exactly once in (24), partitioning its cross arcs as well. No integrality theorem for the deadline LP was needed.

*Outer graphs and iteration.* The upper bound by transversals holds for any \(q\)-free doubly regular outer graph of order \(L=qe+1\) and degree \(e>0\). Its arc bipartite graph admits a perfect matching by degree counting and Hall. Use powers of the resulting permutation in place of \(i+je\) in (24). The paths, loads and closure still work. If every proper nonempty outer shore has at least \(e\) entering arcs, the marks again decompose into spanning trees without a deadline assumption. In the outer graph with \(q\) copies of each arc, prescribe one root at each vertex. Each proper nonempty shore \(X\) has \(q d^-(X)+|X|\ge L\). Thus Edmonds supplies \(L\) trees using all \(L(L-1)\) copies. Index the copies of each arc by the \(q\) selected tails of its source fiber. Lift each tree by taking the internal tree of its root fiber and the entire corresponding star into a child fiber for each tree arc. Each child is thus reached in full. This partitions the selected arcs.

For (21) write \(m=q+1\). The upper bound for \(k>1\) follows by treating the first \(k-1\) factors as the outer graph and the last as a cycle. At \(k=1\) use (19) with \(d=1\). For the lower bound induct on \(k\) for the stronger problem with only nonnegative integral aggregate, mass \(qt\), \(t\) distinct roots and the head bounds. Split off the first cycle. Its fibers have size \(N=m^{k-1}\) and degree \(d=(N-1)/q\). Equations (22) still hold by summing, without inverting the inner matrix. If \(t<N\), each \(S_i\le t\) since all its marks charge the next fiber. Hence
\[
                   S_i\equiv q b_i\pmod N,\qquad 0\le S_i<N.
\]
Indeed multiply \(dS_i=NU_i-b_i\) by \(q\). Thus \(S_i\le q b_i\), and equality of totals forces equality termwise. Once again \(U=b,\ b_i=t/m\). Each inner aggregate solves the stronger problem of size \(t/m<m^{k-2}\), contradicting induction. \(\square\)

In particular the group size needed by this test can grow without bound at fixed \(q\), even for fractional marks by increasing \(e\) and taking \(d\ge L-1\). At \(t=1\) the square of cycles already excludes arbitrary fractional placements, by (23). This is a strict comparison of certificates, independent of the elementary uniform proof of (1) on a doubly regular graph.

**Corollary 5.1 (all roots on interval towers).** Let \(B\) be an iterated lexicographic product of tight intervals, of total order \(L\), and let \(D=B[I(N,d)]\). At depth \(q\), unit arc capacities and freely chosen simultaneous roots, the maximum total is
\[
                      Ld\ \text{ integrally},\qquad LN/q\
                         \text{ fractionally}.
\]
An optimal integral root set consists of \(d\) cyclically consecutive vertices in each last fiber, with offsets chosen independently. The optimal fractional root masses are uniquely \(1/q\) everywhere. These conclusions include a single interval by taking a one-vertex base.

*Proof.* Every path of length at most \(q\) from a root to its own last fiber stays inside that fiber. Otherwise the projection would give a short closed walk in \(B\). Each tree therefore restricts to a spanning tree in its root fiber. Apply (14) independently to get the two upper bounds and the necessity of consecutive starts. At fractional equality all window sums in each fiber are one. Subtracting successive windows in the step-\(d\) order identifies masses separated by \(qd\equiv-1\bmod N\), proving uniqueness.

For sufficiency we prove by induction the auxiliary property that one tree per vertex of the base, of height at most \(q\), can use every base arc exactly \(q\) times in total. This is vacuous for a one-vertex base and follows from the \(F_r\) on one interval. Given this property and any transversal of the new product, lift the base trees as above, using one of the \(q\) marked tails for each occurrence of a given base arc \(i\to j\). If the tree rooted at \(i\) uses this arc, assign that occurrence to the **actual root** of its fiber. Assign the remaining occurrences bijectively to remaining tails for that arc. Every vertex in a nonroot fiber arrives at its base depth, inductively, because its parent sends a complete star. The internal tree in the root fiber has height \(q\). Thus all \(L\) lifts meet the deadline and partition the arcs of the selected stars.

Run this construction for the \(N\) constant transversals. Each vertex is a root once and a marked tail exactly \(q\) times, proving the auxiliary property for the enlarged product. Scaling by \(1/q\) proves fractional attainment. For arbitrary \(d\) consecutive starts in each fiber, group them into \(d\) transversals by their offsets from their respective first starts. The \(q\)-tail sets for the \(d\) starts are disjoint within each fiber by Theorem 3. The corresponding lifted packs are therefore disjoint across transversals. \(\square\)

**Arbitrary demands and unequal last fibers.** In fact substitute \(I(N_i,d_i)\), \(N_i=qd_i+1\), at each base vertex. Give all arcs from \((i,x)\) capacity \(c_{i,x}\), with the same total \(C=\sum_x c_{i,x}\) in each fiber. Then the entire simultaneous demand region at the deadline is
\[
         \sum_{j=0}^{q-1} b_{i,x-jd_i}\le c_{i,x}
                         \quad\text{for every }(i,x).
\]
The region is exact both for fractional packing and for integral packing with integer data. This asserts feasibility at integer points, without any assertion of polyhedral integrality.

Necessity again follows by restriction to the root fiber. For sufficiency start each request with its internal fan and the base tree of its fiber from the auxiliary property. The total demand in each fiber is at most \(C/q\). For a base arc \(i\to j\), precisely \(q\) base trees use it, so the total mass of requests using it is at most \(C\). Allocate each such occurrence to a tail in fiber \(i\) that will send a star to all of fiber \(j\). Requests rooted in \(i\) must use their actual root, possible since \(b_{i,x}\le c_{i,x}\). For the others the whole source fiber has already arrived at its base depth. Distribute these occurrences arbitrarily over the remaining capacity. Each ordered pair of fibers has its own arc capacities, so the allocations are independent across base arcs. With integers assign individual copies. With fractions use the product of the per-arc conditional distributions for each positive request, multiplied by its mass. The resulting trees have the required arc marginals and height at most \(q\). This proves the claim. \(\square\)

## 7. Fractional groups on the cycle square

Locality now matters. Let \(D=C_m[C_m]\), \(m=q+1\). Index coordinates cyclically, first block then position. Set
\[
                         t_*=\left\lceil\frac{2(m+1)}3\right\rceil.
\]

**Theorem 6 (exact fractional threshold and irregular extensions).** On \(D\), \(t_{\mathbb R}=t_*\) and \(t_{\mathbb Z}=m\). Both thresholds, and more generally both thresholds on every interval product of Theorem 5, persist under the exterior extensions described below. The extended graphs are strong and have value one with a unique dual certificate supported on the original product.

*Necessity on the square.* Theorem 5 handles integral marks. In (22) the square satisfies
\[
          S_i=t-U_{i+1},\qquad m U_i+U_{i+1}=t+b_i,\qquad
          l_{i,k}=U_i-[k+1\in R_i].                                \tag{25}
\]
As above every \(U_i>0\), so each \(S_i>0\) by the outer expansion. If all roots were in one block, none could reach the preceding block within \(q-1=m-2\) steps. Thus at least two blocks are occupied. Each occupied block requires \(U_i\ge1\) and hence \(b_i\ge m-t+1\) by strict positivity of \(U_{i+1}\) and integrality of \(b_i\). Summing gives \(3t\ge2(m+1)\).

*Sufficiency, placement.* If \(t_*=m\) use (24). Otherwise set \(t=t_*<m\). Then \(m\ge5,\ t\ge4\). Take as states all \(t\)-sets using two distinct nonconsecutive blocks with sizes \(\lfloor t/2\rfloor,\lceil t/2\rceil\), in either order. Each size is at least \(m-t+1\). Solve (25) by the contraction
\[
                U_i\longleftarrow(t+b_i-U_{i+1})/m
\]
simultaneously on \([0,2]^m\). Its image lies in this cube and the contraction factor is \(1/m\). The solution is positive, with \(U_i<1\) in unoccupied blocks. An occupied block has an unoccupied successor, so \(t+b_i-U_{i+1}>m\) there. Consequently the prescribed \(l\) is nonnegative, has the exact head loads by (25), and has mass \(qt\) since summation gives \(\sum U_i=t\).

To check (16), one root sees every block except its predecessor, missing also just its own previous coordinate in its own block. Two roots in the same block cover the latter omission, while roots in both occupied blocks together see everything. A subset of at least two roots in a single block therefore misses mass at most \(t\), and the opposite block has \(q\lfloor t/2\rfloor\ge t\) units of supply. A singleton misses at most \(t+2\le q(t-1)\). This proves all the required cuts.

*Sufficiency, closure.* Here a transition must stay among two-block states. Set \(\eta_i=S_i/(qt)\), a probability with \(\eta_i\le1/q\). Couple \(\eta\) to itself on ordered pairs of distinct nonconsecutive blocks. For completeness consider the symmetric adjacency relation joining such indices and write \(\Gamma X\) for its neighborhood. Weighted Hall requires \(\eta(X)\le\eta(\Gamma X)\). It suffices to test independent sets. Indeed if a set violates it, \(Y=X\setminus\Gamma X\) is independent with \(\Gamma Y\subseteq\Gamma X\setminus X\), so it too violates it. An independent nonempty set is a singleton or a consecutive pair. A singleton has neighborhood mass at least \(1-3/q\ge1/q\). A consecutive pair has the entire complement as neighborhood and mass at most \(2/q\le1/2\). The coupling follows by flow.

Forget the order, so block \(i\) appears with probability \(2\eta_i\). Conditional on inclusion prescribe the local inclusion probabilities
\[
                       u_{i,k}=\frac{t\,l_{i,k}}{2 S_i}.             \tag{26}
\]
They sum to \(t/2\). In an unoccupied block each is \(t/(2m)\). In an occupied block \(S_i>t-1\), and
\[
              l_{i,k}\le U_i\le (2t-2)/m\le 2(t-1)/t.
\]
Thus every entry is in \([0,1]\). The cube slice of sum \(t/2\) has vertices with at most one fractional entry, by opposite perturbation of any two. Decomposing into vertices, then rounding a possible half entry fairly, realizes these marginals with exactly the two allowed sizes, equally likely for odd \(t\). For a chosen pair of blocks coordinate their sizes oppositely with a fair coin in the odd case, and sample the local subsets conditionally on their sizes. The unconditional vertex marginals are \(2\eta_i u_{i,k}=l_{i,k}/q\). This is the required convex decomposition. Thus the apparent local optimum in (25) is compatible with stationarity.

*Irregular extensions.* Start with any interval product \(D_0\) in Theorem 5, of degree \(D_*\) and order \(n_0=qD_*+1\). Choose \(x\in V(D_0)\) and a vertex \(y\) at distance two from \(x\), which exists for instance two outer steps of size \(e\) away. Adjoin any nonempty \(q\)-free digraph \(K\). Send \(x\) to all of \(K\), admit no other entrances, and send every vertex of \(K\) to all of \(O_{D_0}(x)\cup\{y\}\) and no other old vertices. The result is strong. Every exterior excursion between old vertices compresses to an old path of length at most two without increasing length. Thus old distances are unchanged and any short mixed cycle would contradict old freeness.

Uniform weight on the core gives score one there and \(q(D_*+1)/n_0>1\) off it. Uniform row law on the core is a certificate since each new head receives just \(q/n_0\). Hence the value is one. Pairing any optimal row law with the displayed weight forces it onto the core, where it is unique. Every old pooled certificate extends, since the new head load is just \(l_x\le t\), using any old successor of \(x\) in (15). Conversely take a closed recurrent class of a transition in (15) and a stationary law positive there. Its averaged certificate is supported on the core. Hence every root in the class is old, and closure forces every mark there to be old. Since old distances are unchanged we obtain a certificate of the same size and integrality on the core. This proves persistence in both directions. \(\square\)

These examples can have arbitrarily large outdegree at \(x\), while every individual-root test still fails to close. Here the uniform law on the entire graph need not certify the weighted bound. For example, an old successor of \(x\) receives incoming arcs from all new vertices, giving strict column overload for that uniform law.


**A sharp graph with no pooled certificate.** The requirement of distinct roots gives a genuine limitation even after allowing arbitrary group sizes. In \(C_m\) replace block zero by \(H=C_m[C_m]\) and leave the other \(m-1\) blocks singleton. The resulting strong free graph has
\[
                   v_q=1,\qquad t_{\mathbb R}=t_{\mathbb Z}=\infty.
\]
Give each block mass \(1/m\), uniformly inside. This positive vector \(p\) solves both \(Mp=\mathbf1\) and \(M^\top p=\mathbf1\), as the internal game in each block has constant unit payoff and the next or previous block contributes \(q/m\). Hence it is the unique optimal law in either role by invertibility.

Suppose a pooled certificate exists. Restrict to a recurrent class as above. Under its stationary distribution each vertex \(v\) belongs to the root set with probability \(t p_v\), and the head inequalities bind in every state since the average slack is zero. The singleton inclusion probabilities imply \(t\le m\). In a state put \(b=|R\cap H|\), let \(c\) indicate inclusion of the singleton immediately after \(H\), and write \(S=l(H)\). The equation at that singleton gives \(S=t-c\). With \(U=t-l(\text{preceding singleton})\), summing the internal equations in \(H\) gives
\[
            m^2 U=(m+1)(t-c)+b,\qquad
            A_H^\top l_H=U\mathbf1-\mathbf1_{R\cap H}.
\]
In particular \(b>0\) requires \(U\ge1\). Such a state exists since \(\mathbb E b=t/m\).

If \(t\le m-2\), the right side is at most \((m+2)(m-2)<m^2\), impossible. If \(t=m\), all singleton vertices are always included, so \(b=c=1,\ U=1\), and \(S=q\). This is an impossible single-root aggregate on \(H\) by (23), even without any locality constraint. Finally let \(t=m-1\). Now \(b>0\) requires \(c=0\), since otherwise the right side is at most \((m+1)(m-2)+m-1<m^2\). The event \(c=0\) has probability \(1/m\). Because \(b\le t\) and \(\mathbb E b=t/m\), every such state has all its roots in \(H\). They cannot reach the preceding singleton within \(q-1\) steps, so \(U=t\). The displayed equation instead gives \(U=(m+2)t/m^2<t\). This exhausts the possibilities. The obstruction uses both closure and locality, and concerns the proposed certificate alone. \(\square\)

## 8. Signed circuits, paintings and vertex markings

Orient the graphic matroid by the incidence columns \(e_x-e_y\). A signed circuit is the sign of a minimal nonzero dependence. In a graph it is a simple undirected cycle signed by traversal, with a pair of parallel underlying edges allowed as a cycle. A covector is the sign of a row-space vector, here a potential difference. Its support-minimal nonzero members, the cocircuits, are signed bonds. In an abstract oriented matroid we use the same terms with circuit–covector orthogonality. On an intersecting support the coordinatewise products must include both signs. These conventions imply
\[
          D\text{ is }q\text{-free}\quad\Longleftrightarrow\quad
          g^+(\mathcal M(D))\ge q+1,                                \tag{27}
\]
where \(g^+\) is the minimum positive circuit size, infinity if none. Indeed a coherently traversed simple cycle is exactly a positive circuit. Positive cocircuits are directed bonds. Thus a strong graph has no positive cocircuit, although it has many signed cuts.

**The painting alternative.** Choose a pivot arc \(a=u\to v\). Outside it allow each edge one of the palettes \(+\) only, \(-\) only, zero only, or unrestricted, where either one-sign palette also allows zero. In the dual keep the one-sign palettes and exchange zero only with unrestricted. Exactly one of a permitted signed circuit positive at \(a\) and a dual-permitted cocircuit positive at \(a\) exists. This is the graphic Minty painting rule. Orthogonality proves exclusion. For existence search from \(v\) without the pivot, traversing in allowed directions. Reaching \(u\) gives the circuit. Otherwise the potential zero on the reached set and one on its complement gives a dual-permitted covector positive at the pivot. To extract a bond, work in its weak component, take the connected component of the complement containing \(u\), and put all remaining vertices on the zero side. This side stays connected since the reached set is connected and every other complementary component touches it. No new crossing sign occurs. This proves the alternative. In particular a strong graph has a positive circuit through each arc. Imposing a bound on the number of edges of that circuit is additional information.

**A precise lift of the game.** A bare oriented matroid has no distinguished vertices. Mark it by a family of covectors \(X_v\), indexed by a finite nonempty set \(V\), such that each element \(a\) has one positive occurrence \(x(a)\), one negative occurrence \(y(a)\), and all other entries zero. Require the ordered pairs \((x(a),y(a))\) distinct. In a graph take the vertex stars, which may be covectors without being bonds. Let \(D_X\) have these ordered pairs as arcs. Define the literal marked inequality by
\[
                 |V|\ge 1+q\min_v |X_v^+|.
\]
The weighted version asks for a probability \(p\) satisfying the signed incidence packing
\[
                p_v+q\sum_{a\in X_v^-} p_{x(a)}\le1
                         \quad(v\in V).                            \tag{28}
\]
Equivalently use (1) with \(w_v+q\sum_{a\in X_v^+}w_{y(a)}\). The hypothesis under test is \(g^+(\mathcal M)\ge q+1\) on the **ambient** matroid. Imposing it also on \(D_X\) would simply reinstate the graph problem. The constructions below even have cocircuit marks.

**Theorem 7 (rank boundary and counterexamples).** If \(D_X\) has \(c\) weak components, \(\operatorname{rk}\mathcal M\ge |V|-c\), with equality precisely for the signed graphic matroid of this incidence system. Both marked inequalities under the ambient girth hypothesis fail for every \(q\), already at rank \(|V|\) on connected examples. They also fail on simple cosimple regular non-graphic examples and on uniform realizable examples. All these examples are totally cyclic, meaning that every element belongs to a positive circuit.

*The boundary.* A forest of the projected graph is independent, since any nonempty subforest has a leaf and the leaf mark would meet a supported circuit just once. At equality every spanning forest is a basis. Complete all but one edge of a projected simple cycle to such a forest and restore that edge. The fundamental circuit is confined to the cycle by pruning leaves, and must use the whole cycle. Orthogonality at each vertex fixes the traversal signs up to common reversal. Conversely a dependent set contains a projected cycle and a minimal one must equal it. This proves the exact signed assertion.

*One extra rank.* Let \(n=q+2\), take every ordered pair of distinct vertices, and choose a directed Hamilton cycle \(H\). Append to the incidence matrix one row which is \(-1\) on \(H\) and \(n\) elsewhere. The new rank is \(n\) since the row has nonzero sum on \(H\). Deleting the support of a vertex star leaves rank \(n-1\), since the remaining incidence rank is \(n-2\) and a digon still has nonzero added sum. Thus every star is a cocircuit. No two columns are proportional, as even opposite arcs have strictly positive added sum. A simple graphic matroid of rank \(n\) has at most \(\binom{n+1}{2}\) elements by bounding the edges of each component. Here \(n(n-1)\) exceeds this.

A nonnegative dependence projects to a nonnegative circulation. Subtracting successive minimum positive cycle flows decomposes it into directed cycles. Every simple cycle except \(H\) has positive added sum, and \(H\) has sum \(-n\). Thus a nonzero positive dependence contains all of \(H\) and at least one further element. Conversely for any extra arc \(a\) follow it by the path of length \(j\) on \(H\) back to its tail. Add \(n\) copies of this cycle to \(n-j\) copies of \(H\). The added coordinate vanishes. Since the \(n\) columns on \(H\) are independent in the lift, this is a circuit of size \(n+1\). Consequently \(g^+=n+1\), the maximum finite value at that rank. The projected graph has degree \(n-1\) and value \((1+q(n-1))/n>1\).

*Regular examples.* Choose any odd \(\ell\ge3\) with \(d=2\ell\ge q+1\). The projected graph is the bidirected complete bipartite graph with \(d\) vertices per side. Write its left and right vertices as \(x=(i,u),\ y=(j,v)\), with bits \(i,j\) and \(u,v\in\mathbb Z/\ell\). For the ambient matroid take the dual of the graphic oriented matroid of
\[
          H=K_{2d,d},\qquad A_a\longrightarrow B_b
\]
with every arc from left to right. Index the left side by triples of two bits and a residue modulo \(\ell\), the right by \(\mathbb Z/d\). Put
\[
           a=(i,j,u+v),\qquad
           b=2((u-v)\bmod\ell)+((i+j)\bmod 2).
\]
Label the projected arc \(x\to y\) by \(A_aB_b\), and \(y\to x\) by \(A_aB_{b+1}\), reducing modulo \(d\). At fixed \(a\) the differences \(u-v\) run over all residues since two is invertible. Together the two parities fill the right side exactly once. This is a bijection.

At fixed \(x\), or fixed \(y\), the index \(a\) runs over \(d\) distinct values and \(b\) over all \(d\) values. The two matchings on these vertices differ by a cyclic shift at the right, so their union is one cycle of length \(2d\). The signs of the mark alternate between the matchings, giving a signed graphic circuit of \(H\), hence a cocircuit of its dual. Circuits of the dual are bonds. A shore with \(s\) left and \(t\) right vertices has cut size \(s(d-t)+(2d-s)t\). For \(0<t<d\) its minimum over \(s\) is at an endpoint and at least \(2d\). At \(t=0,d\) a nontrivial shore costs at least \(d\). A single left vertex gives a positive bond of size \(d\) through each of its edges. Thus \(g^+=d\).

The matroid is regular by graphic duality, simple and cosimple by the cut bound and simplicity of \(H\). It is non-graphic by [Whitney's planar duality criterion](https://academic.oup.com/book/34846/chapter-abstract/297840199), since \(H\) contains \(K_{3,3}\). Equivalently regularity follows by pivoting a reduced incidence matrix on a tree basis to \([I\mid C]\) and taking \([-C^\top\mid I]\) in the dual. The tree determinant is a unit by leaf elimination, and all minors of the incidence matrix are \(0,\pm1\) by column expansion or row dependence. The basis exchange determinant formula therefore gives the same minor property for \(C\). The projected degree is \(d\), and
\[
                        v_q(D_X)=\frac{1+qd}{2d}>1.                \tag{29}
\]

*Uniform examples.* Retain the same projected graph. Order the \(N=2d^2\) elements in consecutive opposite pairs with the left-to-right member first. Take the dual of the real column configuration
\[
                (1,t,\ldots,t^{2d-2})^\top,\qquad 1\le t\le N.
\]
Every \(2d-1\) columns are independent by Vandermonde. In an ordered \(2d\)-subset the dependence coefficients are proportional to \(\big(\prod_{j\ne i}(t_i-t_j)\big)^{-1}\) by taking the leading term in Lagrange interpolation. They alternate. Each marked star consists of whole pairs and thus has the required signs of a cocircuit in the dual. The dual is uniform of rank \(N-2d+1\) and every circuit has size \(N-2d+2\). A polynomial with roots \(1,\ldots,2d-2\) and positive leading coefficient gives a positive circuit by evaluation. The all-positive constant row guarantees total cyclicity. Explicitly, for each desired coordinate one can choose \(d-1\) disjoint consecutive pairs of other indices as roots of a monic polynomial. Each paired factor is positive at every other integer, giving a positive circuit through that coordinate. Equation (29) applies unchanged. This matroid is non-graphic too, since contracting down to rank two and restricting to four elements gives \(U_{2,4}\), impossible for a binary graphic matroid. \(\square\)

**If opposite projected arcs are excluded.** The regular failure is not confined to projections containing digons. Here is a uniform-in-\(q\) formula displaying the precise endpoint. Choose a prime \(p\ge\max(5,q+2)\), a generator \(c\) of \(\mathbb F_p^\times\), and use the cographic matroid of the transitively directed complete graph on ordered residues. For a projected unordered pair \(\{x,y\}\) put
\[
       a=(x+cy)/(1+c),\qquad b=(cx+y)/(1+c).
\]
The transformation is invertible and respects swapping. Orient the projected pair \(x\to y\) if \(a<b\), with the smaller-to-larger dual edge as its label. At fixed \(x\), the relation \(b=x+c^{-1}(a-x)\) traverses one cycle on the other \(p-1\) residues. Its traversal signs agree with the mark, since the edge is traversed forward precisely when the projection leaves the fixed vertex. The nonzero differences \(b-a\bmod p\) run once over \(1,\ldots,p-1\). The ordinary integer differences sum to zero by permutation, so exactly \((p-1)/2\) wrap, and the projected tournament is regular. The ambient positive girth is \(p-1\) by the cut sizes \(s(p-s)\) and the extreme singleton cut. Every edge lies in a positive bond, by cutting an initial segment between its ends. Nonplanarity again gives non-graphicity. The projected excess is
\[
                  v_q(D_X)-1=\frac{(q-2)(p-1)}{2p}.
\]
The vanishing at the lower endpoint is necessary for an oriented projection, since \(w^\top(I+2A)w\le(\sum w_i)^2\) for all nonnegative \(w\) in that class.

The failure mechanism is specific. Projected cycles can be independent in the larger matroid, so the ambient positive girth need not bound even the shortest projected circulation. This differs from applying sign orthogonality to a fixed graph as in [Pillar 9, §4.3](../astra_datg9_directed_sheaves_and_gammoids_allq/report.md). It also explains why omitting the marking altogether cannot be repaired by a choice of polynomial specialization, as the next examples show.


## 9. What the invariants forget

A **rooted deck** here is the multiset of rooted branching systems over all roots, each considered up to its own bijection of arcs. We may keep all deadlines on the same ground set for each root. For a game as in (1) write \(\beta=1/v_q\). To certify \(\beta\) it suffices to give nonnegative vectors \(x,y\) with
\[
               Mx\ge\mathbf1,\quad M^\top y\le\mathbf1,\quad
                       \mathbf1^\top x=\mathbf1^\top y=\beta.       \tag{30}
\]
Normalize both vectors in (1). This is the covering convention of [Pillar 19, §6.2](../astra_datg19_polyhedral_tropical_ehrhart_lorentzian_allq/report.md).

**Theorem 8 (separations and reconstruction).** At every cutoff there are strong \(q\)-free graphs with the same signed graphic matroid and the same rooted deck including all deadlines, but different \(v_q\). A single rooted system or a signed graphic matroid separately can even miss equality versus strict slack. Neither determines the minimum outdegree. Conversely the full rooted greedoid and signed matroid with **one common arc identification** reconstruct a root-reachable digraph.

### 9.1. Equality versus strict slack

Start with the directed cycle on \(0,\ldots,h-1\), \(h=q+1\), indices modulo \(h\). Add vertices \(a,b,c\) and the arcs
\[
      0\to a,b,\qquad a\to c,1,\qquad b\to1,2,\qquad c\to1,3 .
\]
Add \(a\to2\) for \(D\) and \(c\to2\) for \(D'\). Every new excursion from zero to a displayed index \(j\in\{1,2,3\}\) uses at least \(j\) steps. This includes \(j=h\) when it represents zero. The graphs are strong and free. The changed arc enters root \(2\), so after matching these two arcs it is invisible to every feasible set and every deadline there. Meanwhile \(D\) and its reversal have the very same signed graphic matroid on corresponding arcs, since global negation of the incidence matrix changes neither signed space. The three costs, with \(J=1-(-q)^{-h}\), are
\[
 \beta(D)=1,\qquad \beta(D')=1+\frac{J}{h^2},\qquad
 \beta(D^{\rm rev})=1+\frac1{2q}-\frac{(q-1)J}{2h^2}.             \tag{31}
\]
The last exceeds the middle by \((1+q(-q)^{-h})/(2qh)>0\).

*Proof.* For \(D\) take both vectors in (30) uniform on the cycle, zero outside. Each added tail sees two cycle vertices and each added head receives at most one cycle contribution. For the others put \(T(t)=(1-t)/q\). All unspecified entries are zero. Repeated applications below are taken along the indicated lists.

* For \(D'\) start \(x_1=1/q\), then apply \(T\) successively at \(2,3,\ldots,h-1,0\). Start \(y_{h-1}=1/q\), then apply \(T\) at \(h-2,\ldots,1,a\).
* For \(D^{\rm rev}\) start \(y_2=y_c=1/(2q)\), and from \(y_2\) apply \(T\) at the residues of \(3,\ldots,h\) and then \(b\). Start \(x_0=1/q\), apply \(T\) in descending order at \(h-1,\ldots,3\) if present, put \(x_2=x_c=T(x_{3\bmod h})/2\) and \(x_a=T(x_c)\).

The interval \([0,1/q]\) is invariant under \(T\). For \(D'\) the primal cycle rows are equalities except at zero, and all exterior rows see \(x_1\). The dual cycle columns bind including column one by \(y_a=T(y_1)\). The other loads are \(y_a,0,q y_a\) at \(a,b,c\). For the reverse graph check \(M_D^\top x\ge\mathbf1\) and \(M_Dy\le\mathbf1\). In the first expression the cycle coordinates bind except at one, which receives at least \(q x_0=1\). Coordinate \(3\bmod h\) uses \(x_2+x_c\). Coordinates \(a,b,c\) have values \(x_a+1,1,x_c+q x_a=1\), respectively. In the second expression the cycle binds except at one with value \(1/2\). The other values are \(1,y_b+1/2,1\). In both cases the slack coordinates have zero opposite variable, so the totals coincide by pairing. Summing the iterates using
\[
                T^j(t)=1/h+(-1/q)^j(t-1/h)
\]
gives (31). For the reverse graph the sum is \(1/(2q)+\sum_{j=0}^{h-1}T^j(1/(2q))\). This proves the sharp comparisons. \(\square\)

For minimum outdegree, in \(I(qd+1,d)\), \(d\ge3\), delete \((-2)\to1\) in both graphs. Also delete \((-2)\to0\) in the first and \((-3)\to0\) in the second. The unit cycle survives and the missing arcs enter the same root zero in the comparison. The full rooted greedoids agree, while the minima are \(d-2,d-1\). For the signed matroid apply global reversal to the example of [Pillar 19, §8A](../astra_datg19_polyhedral_tropical_ehrhart_lorentzian_allq/report.md), deleting all arcs into zero except its unit predecessor in the original interval. Its two minima are \(d-1,1\).

### 9.2. Agreement at all roots and on the signed cycle space

Put \(s=2q-1,\ n=2s+6=4q+4\). For \(b=s+3\) and \(b=s+5\) take the unit directed \(n\)-cycle and the two backward chords
\[
                       s\to0,\qquad b+s\to b.
\]
The two forward segments of length \(s\) closed by the chords are disjoint. The only simple directed cycles are the rim and those two short cycles of length \(s+1\). Indeed a traversal using a backward chord must run through its segment to reach the tail again, with no exit except at the end. Thus both graphs are strong and free.

The rim and the two short circulations form a basis of the ordinary real cycle space, by their private edges and nullity three. Match the two segments, the two chords and the six remaining rim edges separately. In this order the three basis vectors coincide. So do the signed circuits, cocircuits, underlying Tutte polynomial and the complete modular enumerators in §3. The modular assertion follows directly too, since the two chords and any remaining rim edge provide unit private coordinates and deleting them leaves a spanning tree.

For a chord \(a+s\to a\), a root outside \(\{a+1,\ldots,a+s\}\) can only reach its tail by first passing through \(a\). Such a chord can belong to no out-tree. The two exceptional sets of roots are disjoint. Match roots in corresponding segments by offset, rotating the rim to match the one potentially useful chord. The other chord is a greedoid loop. At the six remaining roots both chords are loops, so rotate the rim and match the loops arbitrarily. These maps preserve every feasible tree with all its depths. This proves agreement of the rooted decks, hence of every rooted polynomial in the deck.

*Exact score computation.* Let \(P\) be the rim successor matrix and put
\[
 h_0=1/(q+1),\quad R=q^n-1,\quad K=q^{s+1},\quad
 U=(I+qP)^{-1},\qquad U_{ij}=-(-q)^{(j-i)\bmod n}/R .
\]
The last formula is the finite geometric series, as \(n\) is even. Use the lists \(H=(0,b),\,T=(s,b+s)\) for heads and tails. Both spacings are even. With coordinate embeddings \(E_T,E_H\) the score matrix is \(U^{-1}+qE_TE_H^\top\). Put
\[
 B=I+qU[H,T]=R^{-1}
  \begin{pmatrix} R+K& Kq^b\\ Kq^{n-b}&R+K\end{pmatrix},
 \qquad u=B^{-1}\mathbf1,\quad z=B^{-\top}\mathbf1 .
\]
The two off-diagonal numerators are at most \(q^n<R+K\), so the determinant is positive and the inverse times ones is positive in both cases. Each coordinate is below one by the diagonal entries of \(B\). Set
\[
      x=h_0(\mathbf1-qU E_T u),\qquad
      y=h_0(\mathbf1-qU^\top E_H z).                                \tag{32}
\]
Multiplication gives both equalities of (30) since \(Bu=B^\top z=\mathbf1\).

Here positivity is essential. Except at the successors of the two tails, a positive entry in the selected columns of \(U\) is at most \(q^{n-3}/R\). Then \(2q^{n-2}<R\) suffices. At \(s+1\), substitute the first equation of \(Bu=\mathbf1\) to get
\[
            x_{s+1}/h_0=(K-1)(u_1+q^b u_2)/R>0.
\]
At \(b+s+1\) modulo \(n\) interchange \(u_1,u_2\) and replace \(b\) by \(n-b\). For \(y\), the exceptional positions are the predecessors of the heads. At \(-1\) the expression is \((K-1)(z_1+q^{n-b}z_2)/R\) by the first equation of \(B^\top z=\mathbf1\), and the other follows by interchange. Thus (32) is a genuine positive saddle after normalization. Summing gives
\[
 \beta_b=nh_0-q h_0^2\,
        \frac{R\big(2(R+K)-K(q^b+q^{n-b})\big)}
             {(R+K)^2-K^2q^n}.                                    \tag{33}
\]
Both costs exceed one since \(nh_0=4\) and \(u_1+u_2<2\). The denominator does not depend on spacing. Moving \(b\) from \(n/2\) to \(n/2+2\) strictly increases \(q^b+q^{n-b}\), hence increases \(\beta_b\). The deck and the oriented matroid together therefore miss the numerical value.

### 9.3. Why a common identification changes the answer

Choose a feasible spanning tree \(T\) in the common rooted greedoid. Label each nonroot vertex by its entering tree arc. For \(a\in T\) the intersection of all feasible subsets of \(T\) containing \(a\) is its entire root path. Indeed the path itself is feasible and every such subset contains it. These paths recover the parent relation and hence the oriented tree. For each arc outside \(T\), its signed fundamental circuit determines the tree path between its endpoints, and traversal signs relative to the oriented tree determine its direction. Thus all incidences are recovered. This proves the final assertion of Theorem 8. It uses the full feasible family and one consistent arc identification. The separate isomorphisms in §9.2 do not provide this information.


## 10. Verification and scope

The accompanying [standalone verifier](verify_astra_datg30.py) uses only the standard library. All mathematical comparisons are on integers, signs, finite sets or exact rational numbers. It rejects disabled assertions. From the project root run

~~~bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg30_directed_greedoids_arborescences_oriented_matroids_allq/verify_astra_datg30.py
~~~

The checks are finite and independent of the proofs. In particular they do not use numerical LP tolerances, and they distinguish full enumerations from tests of explicit witnesses.

| Result | Independent finite comparisons |
|---|---|
| Rooted ranks and counts | Subset reachability against the cyclic transfer and the histogram formula, blockwise shortest distances on every subgraph of six small substitutions, parent enumeration against level costs and cofactors, and a companion determinant against the interval minor |
| Cut and modular formulas | Direct entering cuts against fiber profiles and disjoint tree search, direct hitting sets and labeled disjoint dijoins against inclusion–exclusion, flow and tension supports against component counts, and a residue register against free cotree assignments |
| Deadlines and substitution | Explicit packs on 48 intervals, exhaustive cut minima at orders through 13 in that grid, 36 transversal lifts, three three-factor towers, and unequal last fibers with repeated requests |
| Pooled capacities | Integral block totals on small products and powers, all prescribed-root cuts on the 27 transversals of the smallest cycle square, and all smaller root sets for the fractional threshold through \(m=5\). For \(5\le m\le8\) every nonconsecutive block spacing is tested by exact allocation and coupling cuts and the marginal identities. The extension and impossibility tests also check both sides of (1) |
| Oriented matroids | Full sign systems, composition, elimination, orthogonality, minimal supports and every pivot painting on two small incidence configurations. For \(2\le q\le11\) the larger examples use rank and dependence certificates, connected signed cycles, cut sizes and cleared Vandermonde identities |
| Separations | For \(2\le q\le10\) check the three costs in (31), both saddles in (32)–(33), rooted systems after removing dominated arcs, aligned signed cycle bases and both degree comparisons. Small instances also use complete rank polynomials |

The tests do not certify a literature priority claim or a formal Lean proof. The root allocations of §5 give a sufficient condition for the original inequality. The unequal substitution in §7 rules out their necessity for distinct roots. The counterexamples in §8 concern the stated marked lift, whose ambient girth can be strictly greater than projected girth. No graph in these constructions violates the \(q\)-free Caccetta–Häggkvist conjecture.

