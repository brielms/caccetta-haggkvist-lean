# Directed kernels, quasi-kernels and winning strategies

**Directed Algebraic and Topological Graph Theory · Pillar 55 · All integer cutoffs \(q\ge2\)**

## Abstract

A kernel gives a possible reply to each outside move. Its size says little about how often the same reply is needed. We study the distribution of those replies, the cost of choosing an independent target, and the role of infinite play.

On a family of strong kernel-perfect graphs of arbitrarily large directed girth, the optimal worst-case weight of a radius-\(k\) quasi-kernel is
\(\max\{1/(k+1),(s-1)/(sk-1)\}\) for \(k\ge2\), where \(s\) is the size of a transitive clique. The minimum cardinality depends on a further multiplicity which disappears from this formula. Both normalized suprema are \(1/k\) on the strong kernel-perfect class with a cycle of length divisible by \(k\). At radius two this covers every nontrivial strong kernel-perfect graph.

We give substitution rules for the full families of targets, their marginal probabilities, fractional kernels, generalized Grundy values and one-cop pursuit. Three ways to prove weighted Caccetta–Häggkvist inequalities use short returns to an independent set, a kernel paired with losing positions in its complement, and short returns to a shortest cycle. In the other direction, restricting the conjecture to strong prime graphs with arbitrarily many disjoint small kernels still gives the full problem. One arc deletion can preserve the unique kernel, all minimum cardinalities through radius \(q\), all generalized Grundy labels and the minimum fractional kernel mass while changing equality to strict inequality.

## Conventions and scope

All graphs are finite, simple and loopless. The graph \(D=(V,A)\) is nonempty unless an induced graph is explicitly allowed to be empty. We use \(A\) also for the adjacency matrix, with rows indexed by tails. Write \(O(x),I(x)\) for the open out- and in-neighborhoods, \(O[x]=O(x)\cup\{x\}\), \(d(x,y)\) for directed distance, and \(g(D)\) for directed girth. Unattained distances and girths are infinite. A positive closed walk contains a directed cycle. Thus \(D\in\mathrm{QFree}(q)\) means \(g(D)>q\), and implies that \(D\) is oriented. Unless indicated otherwise the input graphs, including substitution bases and children, belong to \(\mathrm{QFree}(q)\). Throughout, strong graphs in extremal statements have at least two vertices.

For probability vectors on \(V\), put
\[
 M=I+qA,\qquad v_q(D)=\max_w\min_x(Mw)_x
                =\min_p\max_y\{p_y+q p(I(y))\}.                  \tag{1}
\]
Here \(\Delta\) is the simplex of probability vectors and \(p(S)=\sum_{x\in S}p_x\). For completeness, the convex hull of the rows of \(M\) either meets the box \(\{z:z\le t\mathbf1\}\) or has positive distance from it. In the latter case take a closest pair \(a,b\), with \(a\) in the hull. The vector \(a-b\) is nonnegative by coordinatewise projection. Differentiating squared distance along segments in either convex set gives a strict separating functional \(a-b\). Normalize it to a probability to obtain \(Mw>t\mathbf1\). The reverse inequality follows by averaging. This also proves the finite minimax identities used below, with transposition or a change of sign as needed. In particular a row probability with loads at most one proves weighted CH. When the value is one, every optimal column law lives on load-one columns and every positive row of the certificate scores exactly one.

Assuming \(v_q\le1\), the uniform column law gives \(n\ge q\delta^++1\), the contrapositive of [LiteralAllQCH](../../../LeanCH/DATG/Core.lean#L318) on oriented graphs. Conversely, **as universal assertions at a fixed cutoff**, the two conjectures are equivalent. Perturb a strict weighted failure to a positive rational one and clear denominators to get integers \(a_i>0\) with \((Ma)_i\ge\sum_j a_j+1\). Replace \(i\) by the cyclic interval of order \(qLa_i+1\) with steps \(1,\ldots,La_i\), making all joins prescribed by the old arcs. A short cycle cannot be internal by step sums, and a mixed one projects after dropping internal steps. The new minimum outdegree is at least \(L(\sum a_j+1)\), whereas the order is \(qL\sum a_j+n\). Take \(qL>n\). This familiar substitution argument changes the graph. The separate [soft-matrix assertion](../../../LeanCH/DATG/Core.lean#L401) has different hypotheses.

Our kernels absorb **towards** the chosen set. Statements formulated with paths leaving that set in the literature require reversal. We reserve “fractional kernel” for the clique version of [Aharoni and Holzman](https://holzman.technion.ac.il/files/2012/09/jctbker.pdf), with the same reversal. The order of a fractional kernel means its total mass. A distribution on integral kernels is a different object.

## 1. Exact tests on arbitrary graphs

For \(r\ge2,\ s\ge1\), an \((r,s)\)-kernel has all ordered distances between distinct members at least \(r\), and every vertex reaches a member within \(s\) moves. Write \(\mathcal Q_k=\mathcal Q_{2,k}\), so \(\mathcal Q_1\) is the family of von Neumann–Morgenstern kernels. For \(w\ge0\) put
\[
 q_k(D;w)=\min_{Q\in\mathcal Q_k} w(Q),\quad
 q_k(D)=q_k(D;\mathbf1),\quad
 \tau_k(D)=\max_{w\in\Delta}q_k(D;w)
           =\min_{\lambda\in\Delta(\mathcal Q_k)}\max_x\Pr_\lambda(x\in Q).
                                                                    \tag{2}
\]
An empty family costs infinity. For a nonempty family the last identity follows by applying (1) to its incidence matrix. In particular \(q_k/n\le\tau_k\). We will use the same conventions for other radii and separation parameters.

**Theorem 1 (family, hereditary and fractional tests).** Let \(F_r\) be the undirected conflict graph joining two vertices if either directed distance is below \(r\), and \(B_s(x)=\{y:d(x,y)\le s\}\). Write \(P_F(z)=\sum_{S\ {\rm independent}}\prod_{x\in S}z_x\). Then the following polynomial has exactly the \((r,s)\)-kernels as its squarefree monomials, each with coefficient one.
\[
 Z_{r,s}(D;z)=
 \sum_{U\subseteq V}(-1)^{|U|}
 P_{F_r[V\setminus\bigcup_{x\in U} B_s(x)]}(z).                   \tag{3}
\]
All \(Z_{2,k}\) with \(k\ge2\) are nonzero. If \(s+1\le q\) and \(r>s+1\), every member of an \((r,s)\)-kernel must be a sink. When \(r=s+1\le q\), an exit from any member has distance exactly \(s\) to the set.

The graph is kernel-perfect precisely when \(Z_{2,1}(D[U];\mathbf1)>0\) for every nonempty \(U\). It is critical kernel-imperfect precisely when just the full set fails this test. Every critical obstruction is strong, prime and has an odd cycle. Here a module has uniform incoming and outgoing relations with each outside vertex, and prime means that no proper module has at least two members.

Let \(B\) have rows \(\mathbf1_{O[x]}\) and \(C\) the incidence rows of the maximal undirected cliques. Existence of a fractional kernel is equivalent to the following implication for all nonnegative \(a,b\).
\[
 \begin{split}
 &f\ge0,\quad Bf\ge\mathbf1,\quad Cf\le\mathbf1
       \quad\text{is feasible}\\
 &\hspace{8mm}\Longleftrightarrow\quad
  \left(B^\top a\le C^\top b\ \Longrightarrow\
                  \mathbf1^\top a\le\mathbf1^\top b\right).
 \end{split}                                                       \tag{4}
\]
If every clique is acyclic there is even a **strong fractional kernel**, having a clique of mass one in every \(O[x]\). In particular this holds whenever \(q\ge3\). The relaxation using only edges and singletons always has a solution.

**Proof.** An independent set contributes a signed sum over subsets of the vertices whose balls it misses. This is one if it misses none and zero otherwise. Minimum degree in (3) gives the order, and minimizing the sum of the variable costs on its monomials gives arbitrary weighted minima. Equivalently substitute \(z_x=t^{w_x}\) and take the smallest exponent after collection. The independent-set polynomial itself satisfies deletion plus \(z_v\) times deletion of the closed neighborhood, by splitting on \(v\). Thus (3) is a finite, generally exponential, determination on arbitrary input.

For existence at radius two, remove \(v\) and its in-neighbors and take a quasi-kernel of the remainder by induction, starting with the empty graph. If \(v\) points into it, every removed vertex reaches it in two steps. Otherwise add \(v\), which is independent of the remainder's chosen set. This is the Chvátal–Lovász argument. For the distance obstruction, follow an exit from a member and then a shortest absorption path. The resulting positive walk of length at most \(s+1\) cannot close, so its length is at least \(r\). In particular, demanding a \((q,1)\)-kernel in a sinkless graph for \(q>2\) would give an empty hypothesis.

The two hereditary tests follow directly, recomputing distances inside the induced graph. A kernel of a terminal strong component combines with a kernel of what remains after deleting that component and every vertex pointing into its kernel. There are no arcs back out, and the deleted outside vertices are absorbed. Thus a critical obstruction is strong. A nontrivial proper module could be contracted by keeping one representative. Both that smaller graph and the module have kernels. If the representative was used, replace it by the internal kernel, otherwise keep the selected vertices. Uniform external arcs prove both requirements, a contradiction. Finally a strong graph without odd directed cycles is bipartite. Two paths from a fixed root to the same vertex have the same parity by appending a common return path and decomposing closed walks into cycles. Every arc flips parity. In a nontrivial strong component either part absorbs the other. This proves Richardson's implication for every induced graph by the terminal-component argument, including singleton components.

For (4), multiply the inequalities by their nonnegative prices. Conversely consider the cone generated by columns of \(\begin{pmatrix}B\\-C\end{pmatrix}\) together with the negatives of the coordinate vectors. It is closed. Indeed a conic combination can be reduced to linearly independent generators by subtracting a multiple of a dependence until one positive coefficient vanishes. There are finitely many such independent subsets and each gives a closed cone. If \((\mathbf1,-\mathbf1)\) is outside, subtract its closest point in the cone. The resulting functional is nonpositive on the cone and strictly positive on the target, by the segment argument and scaling. Its coordinates give \(a,b\ge0\) violating (4).

Here is a direct fixed point proof for clique-acyclic orientations. On the unit cube set
\[
 T_x(f)=\max\left(0,1-\max_{J\subseteq O(x),\ J\ {\rm clique}} f(J)\right),
                                                                    \tag{5}
\]
including the empty clique. This continuous cube map has a fixed point. To recall why, embed the cube in a simplex and first clamp coordinates to the cube to extend the map. In iterated barycentric subdivisions label each vertex by a barycentric coordinate strictly larger than its image coordinate, stopping if fixed. A zero coordinate is never a label. The number of fully labelled top simplices is odd. Induct on dimension, starting with a point, and count facets carrying every label except the last. Interior facets count twice, boundary ones occur only on the face opposite the last label and give odd parity by induction. Each top simplex contributes one for full labels, two when just the last label is missing and all others occur, and zero otherwise. The meshes tend to zero since barycenters of nested nonempty faces in dimension \(l\) are at distance at most \(l/(l+1)\) times the diameter, by averaging. A convergent subsequence of fully labelled simplices gives a limit where each coordinate dominates its image, hence all agree. The image lies in the cube.

At a fixed point prove the clique bounds by induction on order. In any nonempty acyclic clique choose its source. The rest is a clique of its successors, of mass at most one by induction, and (5) gives the claimed bound including the source. Now every maximum in (5) is at most one. A maximizing clique together with \(x\) has mass one. In an orientation a cyclic clique contains a directed triangle by shortening a shortest cycle along a chord. For just edges and singletons, replace the inner maximum by the largest successor coordinate or zero. Each edge satisfies its upper bound and every closed out-neighborhood contains a singleton or edge of mass one. \(\square\)

The distinction in (4) is real. A directed triangle has no clique-fractional kernel by summing its three absorption inequalities. A directed odd cycle of length greater than \(\max(q+1,3)\) has the strong fractional kernel \(1/2\) everywhere and no integral kernel. Such a cycle is critical, since every proper induced graph is acyclic. Its game value is \((q+1)/g<1\) by both uniform strategies. Kernel-perfectness is therefore unnecessary for weighted CH.

## 2. Tight intervals

Write \(I(n,d)\) on \(\mathbb Z/n\) with steps \(1,\ldots,d\), where \(n=qd+1\) and \(d\ge1\). The distance of offset \(j\in[0,n-1]\) is \(\lceil j/d\rceil\) by summing positive steps and splitting \(j\) into that many pieces. Thus \(g=q+1\), the diameter is \(q\) and both uniform strategies give \(v_q=1\). Every matrix \(I+qA\) here has determinant congruent to one modulo \(q\). The strict positivity of the two uniform strategies forces any optimal opposite strategy to equalize, so invertibility gives uniqueness.

**Theorem 2 (interval spectrum and criticality).** Put \(a=(r-1)d+1,\ b=sd+1\). For \(m\ge2\) the exact number of sets of size \(m\) is
\[
 N_m=\frac n m [z^n]\,(z^a+\cdots+z^b)^m,\qquad
 N_1=n[\,b\ge n\,].                                                \tag{6}
\]
An empty step range gives zero. For \(m\ge2\) feasibility is exactly \(ma\le n\le mb\). In particular
\[
 \begin{array}{ll}
 q_1=n/(d+1),\ \#\mathcal Q_1=d+1 &\text{if }d+1\mid q-1,\\
 q_1=\infty,\ \#\mathcal Q_1=0 &\text{otherwise},\\
 q_k=\lceil n/(kd+1)\rceil & (2\le k\le q).
 \end{array}                                                       \tag{7}
\]
The worst-case weight equals the minimum cardinality divided by \(n\) whenever finite. For individual weights, for each starting label \(i\) set \(F_i(0)=w_i\) and compute
\[
 F_i(j)=[j<n]\,w_{i+j}+
       \min_{\substack{a\le h\le b\\h\le j}} F_i(j-h),
       \qquad 1\le j\le n.                                         \tag{8}
\]
Take \(\min_i F_i(n)\), also allowing the least singleton cost if \(b\ge n\).

For \(n>3d\) the **entire** fractional kernel polytope is a simplex. With \(e=\gcd(n,d+1)\) it is
\[
 f_i=u_{i\bmod e},\quad u_j\ge0,\quad \sum_{j<e}u_j=e/(d+1).
 \qquad
 \min_f w^\top f=\frac e{d+1}\min_{j<e}\sum_{i\equiv j\pmod e} w_i.  \tag{9}
\]
Every point is strong and has mass \(n/(d+1)\). At the complete-graph boundary \(n=2d+1\) the clique version is infeasible. For every cutoff the edge relaxation has minimum mass \(n/(d+1)\), and its minimizers are (9) intersected with the edge and singleton bounds.

The interval is kernel-perfect exactly for \(d=1\) and \(n\) even. It is critical kernel-imperfect exactly for an odd directed cycle or for \(d>1,\ q\) odd and \(n=2d+3\).

**Proof.** Consecutive clockwise gaps must be at least \(a\) by separation. The vertex immediately after a mark is the hardest one to absorb before the next mark, so all gaps must be at most \(b\). These tests suffice. Marking a starting member counts each set \(m\) times and yields (6). Every intermediate sum occurs by distributing unit increments. At \(r=2,s=1\) the gaps must all equal \(d+1\). At \(k\ge2\), if \(m=\lceil n/b\rceil\ge2\), then \(n\ge(m-1)(2d+1)+1\ge m(d+1)\). This proves (7). Rotations of a smallest set have constant marginal, and uniform cost gives the converse. Recurrence (8) enumerates the gap compositions while charging the initial vertex only once.

Each closed out-neighborhood is a clique, so its mass must be exactly one. Subtract neighboring equations to obtain period \(d+1\) on the ring, giving (9). For \(n>3d\), fix a clique member at zero. Others have offsets in \([-d,d]\). The difference of the extreme offsets cannot exceed \(d\), since it is at most \(2d<n-d\) and the extremes are adjacent. Thus all clique inequalities follow. At the complete boundary the total would exceed one. Summing absorption gives the same lower bound for the edge relaxation and the constant \(1/(d+1)\) attains it. Equality forces all window sums to be one.

For criticality it remains to treat \(d>1\). Let \(l\) be the least odd integer at least \(q+1\). If \(2n\ge l(d+1)\), draw \(l\) cyclic steps in \([1,d]\) with consecutive sums at least \(d+1\) and total \(n\). To do so alternate the floor and ceiling of \((d+1)/2\), using the ceiling once more. The sum starts at \(\lceil l(d+1)/2\rceil\) and can be raised to \(n\le ld\) by unit increments. These vertices induce an odd directed cycle because any two steps already exceed \(d\). It is proper since \(n>l\). The inequality holds automatically for even \(q\). For odd \(q\) its failure is equivalent to \((q-2)(d-1)<2\), hence both positive factors equal one and \(n=2d+3\). Conversely the latter order with odd \(q\) and \(d>1\) gives this failure.

At this residual order a nonadjacent pair has the form \(u,u+d+2\). In an induced subset containing this pair it absorbs everything if \(u+1\) is absent. Otherwise the next pair \(u+d+2,u+1\) is present. Repeating in a subset without a kernel forces every vertex, since \(\gcd(d+2,2d+3)=1\). A subset without a nonadjacent pair is a transitive clique by triangle exclusion, and has a sink if nonempty. The full graph has no kernel by (7). The claims for \(d=1\) follow by alternation. \(\square\)

## 3. Substitution and the cost of choosing a fibre

In \(X=B[H_1,\ldots,H_m]\) the nonempty fibres retain their internal arcs and \(i\to j\) gives every arc from \(H_i\) to \(H_j\). The graph belongs to \(\mathrm{QFree}(q)\) precisely when all children and the base do, by induced representatives and projection of a closed walk. A second substitution simply refines the same blocks. Thus these rules may be iterated in the substitution operad \(\mathcal O_q\).

**Theorem 3 (substitution with active and passive fibres).** Suppose \(2\le r\le q+1\) and \(1\le k\le q\). For each \(S\in\mathcal Q_{r,k}(B)\) put
\[
 T(S)=\{i\in S:d_B(i,S\setminus\{i\})>k\}.                        \tag{10}
\]
A target in \(X\) is obtained uniquely by choosing such \(S\), an internal \((r,k)\)-kernel in each active fibre \(i\in T(S)\), and any nonempty internally \(r\)-separated set in each passive fibre \(i\in S\setminus T(S)\). In particular the weighted minimum is
\[
 \min_S\left(\sum_{i\in T(S)} q_{r,k}(H_i;w_i)
          +\sum_{i\in S\setminus T(S)}\min_{u\in H_i}w_u\right),     \tag{11}
\]
where the double subscript denotes the corresponding \((r,k)\) minimum and \(w_i\) is the restriction of \(w\) to \(H_i\). For kernels every chosen fibre is active. Thus kernel counts are obtained by summing products of the selected children's counts over base kernels. Kernel-perfectness holds exactly when it holds on the base and each child.

There is an exact formula for (2) even if cost and maximum marginal require different internal laws. Discard projections with an impossible active choice. For a law on the remaining \(S\), let \(\alpha_i,\beta_i\) be probabilities of active and passive selection. For each \(i\) choose a law on its active sets, with marginal vector \(m_i\). The answer is the minimum over these choices and the projection law of
\[
 \max_i\max\left\{\alpha_i\|m_i\|_\infty,\ 
         \frac{\alpha_i\|m_i\|_1+\beta_i}{|H_i|}\right\}.           \tag{12}
\]
When \(\alpha_i=0\) its products vanish and no law is required.

For nonnegative fibre vectors \(f_i\), let \(t_i=\sum f_i\), \(c_i\) be maximum clique mass, \(b_i\) minimum closed out-neighborhood mass, and \(e_i\) the minimum over \(x\in H_i\) of the maximum clique mass in \(O_{H_i}[x]\). The exact fractional conditions are
\[
 \sum_{i\in C}c_i\le1\quad(C\text{ a base clique}),\qquad
 b_i+\sum_{i\to j}t_j\ge1\quad(\text{all }i).                       \tag{13}
\]
For strong fractional kernels replace the second expression by
\(e_i+\max_{J\subseteq O_B(i),\ J\ {\rm clique}}\sum_{j\in J}c_j\ge1\).
For the edge relaxation keep internal edge and singleton bounds and impose
\(\max f_i+\max f_j\le1\) on base edges, with absorption as in (13). Any additive objective can be minimized subject to the indicated conditions. Finally
\[
 v_q(X)=\max_{t\in\Delta_m}\min_i
        \left(v_q(H_i)t_i+q\sum_{i\to j}t_j\right).                \tag{14}
\]

**Proof.** Between different fibres distance is base distance. Inside a fibre the only additional possibility is a walk leaving and returning, costing at least \(q+1\). Hence the two relevant distance comparisons are exact internally. Projection gives the required base conditions. If a selected fibre can reach another selected fibre within \(k\), every point in it can, independently of its internal choice. All other selected fibres must absorb internally. This proves the description, including the necessity of the second term in (11). Every induced graph is a substitution on the nonempty retained fibres, which proves the hereditary assertion in both directions.

A passive set can be shrunk to a singleton for (12). Active probabilities contribute \(\alpha_i m_i\) after averaging over the other selections. With vertex capacity \(t\), the passive mass \(\beta_i\) fits exactly when no active load exceeds \(t\) and the sum of spare capacities is at least \(\beta_i\). Distribute it successively into those capacities and normalize conditionally upon passive selection. These conditional choices can be made independently. This proves (12), including attainment by finite probability laws.

A clique projects to a clique and uses an arbitrary clique in each selected child. Closed out-neighborhoods consist of the internal one and every point of each outgoing fibre. Maximizing clique mass there can use the internal piece together with a best external clique, proving the strong version as well. These facts give (13). At fixed column masses in (14), the external contribution is constant within a fibre. Each internal optimum can be attained simultaneously, also at a zero-mass fibre by multiplying by zero. This proves (14), the scalar game law also used in [Pillar 15](../astra_datg15_operadic_substitution_and_grand_allq_unification/report.md). \(\square\)

## 4. The small quasi-kernel problem

The Erdős–Székely conjecture asks for \(q_2(D)\le n/2\) when \(D\) has no sink. The distinction matters. With sinks allowed the exact supremum of \(q_k/n\) and of \(\tau_k\) is one for \(k\ge2\), by the empty arc set. At radius one absence of a kernel gives infinity, already on strong odd cycles. See [Spiro, §§1–2](https://arxiv.org/pdf/2404.07305) for the general problem, [Penev, Stein and Trujillo-Negrete, Theorems 1.2–1.3](https://arxiv.org/pdf/2608.00825) for strong large-girth lower bounds, and [recent general estimates](https://arxiv.org/abs/2612.16059). We refine the private-path construction by computing both optima and imposing kernel-perfectness.

**Theorem 4 (rotations and a sharp family).** Let \(D\) be strong and \(1\le k\le q\). For \(h\le k\) take \(h=2\) in general, \(h=1\) for kernel-perfect graphs, or \(h=0\) when the marked preimages below are independent. For each directed cycle of length \(l\), put \(b=k-h+1\). Then
\[
 \tau_k(D)\le\frac{\lceil l/b\rceil}{l}.
                                                                    \tag{15}
\]
For \(h=1,2\) one also has \(q_k\le1+\lfloor(n-1)/b\rfloor\) and
\(\tau_k\le 1/b+(1-1/b)/n\). For \(k\ge3\), \(\tau_k\le1/2\) on every sinkless graph. On the strong kernel-perfect subclass with a cycle length divisible by \(k\),
\[
 \sup_D q_k(D)/n=\sup_D\tau_k(D)=1/k.                              \tag{16}
\]
This includes all strong kernel-perfect graphs for \(k=1,2\). In fact the weighted half bound holds for every sinkless kernel-perfect graph.

For explicit extremizers take \(g=L(k+1)>q\) even, \(s\ge2,\ t\ge1\). On a cycle \(c_0=a,\ldots,c_{g-1}=y\) add a transitive clique \(b_1,\ldots,b_s\) in increasing order, all \(b_i\to a\), and \(t\) internally disjoint paths
\[
 y\to p_{ij1}\to\cdots\to p_{ijk}\to b_i
              \qquad (1\le i\le s,\ 1\le j\le t).                 \tag{17}
\]
There are no other arcs. The graph is strong, kernel-perfect, of girth \(g\) and order \(g+s+kst\). Its exact invariants are
\[
 \begin{array}{c|cc}
 & q_k & \tau_k\\ \hline
 k=1 &g/2+st&1\\
 k\ge2 &(s-1)t+1+L&
        \displaystyle\max\left\{\frac1{k+1},\frac{s-1}{sk-1}\right\}.
 \end{array}                                                       \tag{18}
\]

**Proof of the upper bounds.** Choose one outgoing step at each vertex, following the given cycle on it and a shortest route to it elsewhere. Assign phases modulo \(l\) increasing by one on each chosen step, first on the cycle and then by backward extension. Place \(\lceil l/b\rceil\) marks with cyclic gaps at most \(b\), and rotate uniformly. Every vertex reaches the preimage \(R\) of the marks in at most \(b-1\) moves. Take an internal radius-\(h\) quasi-kernel there, or all of \(R\) when \(h=0\). Membership probabilities are bounded by the marking probability. For the separate order bound take a root, label by distance to the root modulo \(b\), choose one residue uniformly, and always include the root in \(R\). The same distance argument applies. Use a least-weight root, or choose a smallest residue outside the root for cardinality.

Every sinkless graph has a radius-two set \(S\). Another such set in \(D-S\) absorbs the whole graph within three moves since every member of \(S\) has an exit and all its exits leave \(S\). The equal mixture proves the half bound, as in [Spiro, Proposition 2.1](https://arxiv.org/pdf/2404.07305). For a kernel-perfect graph take an actual kernel and then a kernel of its complement to obtain two disjoint radius-two sets by the same argument. Also a shortest cycle is induced, so in a kernel-perfect graph it must be even. With \(h=1\), (15) proves the upper bound in (16).

**Proof for the family.** All vertices lie on walks through \(a\). Every cycle contains the entire rim, with the option of a longer route from \(y\) to \(a\). Any induced graph omitting a rim vertex is acyclic and has a kernel by reverse topological selection. When the rim is present, choose its even indices. Then \(y\) is excluded and absorbed by \(a\). Solve the remaining acyclic portion in reverse order with \(a\) already chosen. The only connections to the rim are through \(y\) and \(a\), proving kernel-perfectness.

At \(k=1\) a kernel containing \(y\) would exclude all internal path vertices and force all clique vertices, impossible. Hence \(y\) is out, alternation forces \(a\) in, all \(b_i\) are out and every internal vertex is in. This unique kernel proves the first line of (18).

For \(k\ge2\), at most one \(b_i\) can be used. For each unused head every path to it needs an internal mark by the \(k\)-ball of its first vertex. Counting the head if chosen gives at least \((s-1)t+1\) marks off the rim, since \(st\ge(s-1)t+1\). The \(g-k\) vertices \(c_0,\ldots,c_{g-k-1}\) see only rim vertices in \(k\) moves, and any mark serves at most \(k+1\) of them. This requires at least \(L\) more. Choose \(b_s\), the last internal point on each path to another head, and rim indices \(k\bmod(k+1)\). Independence uses \(k\ge2\) at \(y\), and all unchosen heads point to \(b_s\). These choices achieve the bound.

For the weighted lower bounds put uniform mass first on \(c_0,\ldots,c_k\), which must be hit. For a second law use one path per head. Give uniform mass to all its internal vertices for \(i<s\), and to internal positions \(2,\ldots,k\) for \(i=s\). These \(s\) blocks have total size \(sk-1\). The first \(s-1\) can be missed only by choosing their own head. The last can be missed only by choosing \(b_s\) or \(a\), by the \(k\)-ball of its second vertex. The exceptions are mutually exclusive, proving the second lower bound.

We describe matching random targets. A residue \(r\) means all rim indices \(r\bmod(k+1)\). On paths to a chosen head use no internal mark. All other paths receive one mark each.

* If \(s\le k\), use \(k+1\) equiprobable residues \(0,\ldots,k\). At zero choose no head and use internal position one. For \(1\le r<k\), choose \(b_r\) if \(r<s\), otherwise no head, and use position \(r+1\). At \(r=k\) choose \(b_s\) and use position \(i+1\) on paths to \(b_i\) with \(i<s\).
* If \(s>k\), put \(x=(s-1)/(sk-1),\ z=(k-1)/(sk-1)\), so \(x+sz=1\). With probability \(x\) use the zero choice above. Give each head probability \(z\). Conditional on \(b_i\) for \(i<s\), choose \(r\) uniformly from \(1,\ldots,k-1\) and use position \(r+1\). Conditional on \(b_s\), take residue \(k\) and a common uniform position in \(2,\ldots,k\).

For a path marked at \(j\), a point strictly after that mark reaches the head in at most \(k-j\) moves. In the zero state each head reaches \(a\) in one move. In a middle state it reaches \(c_r\) through \(a\) in \(r+1\) moves. In the last state every unchosen head points to \(b_s\). These observations prove coverage of the tails and heads. Prefixes reach their mark, paths to a chosen head reach it directly within budget, and the rim gaps are \(k+1\). The only rim conflicts possible are \(a\) with a head or \(y\) with a first path vertex, both excluded by construction.

In the first law every vertex occurs once. For a path to \(i<s\), its missing position \(i+1\) is supplied at residue \(k\). In the second law each middle residue has probability \((s-1)z/(k-1)=x\), the last has probability \(z\le x\), each first internal position has probability \(x\), and every later one has probability \((s-1)z/(k-1)=x\). This proves (18). Take \(g\) divisible by \(2k(k+1)\) and let \(s,t\) tend to infinity for (16). \(\square\)

**Bounds without the extra cycle hypothesis.** For \(k\ge2\) define
\[
 R_q(b)=\max_{l\ge q+1}\frac{\lceil l/b\rceil}{l}
 =\max\left\{\frac{\lceil(q+1)/b\rceil}{q+1},
        \frac{j+1}{jb+1}\right\},\qquad j=\lceil(q+1)/b\rceil.      \tag{19}
\]
The ratio decreases within each constant-numerator interval and the subsequent first terms decrease. On strong graphs mapping to a directed \(l\)-cycle with \(l>q\) by advancing one on every arc, use its labels and gaps \(2,\ldots,k+1\) as in (7). This proves the exact supremum \(R_q(k+1)\) for the union of these classes, attained by cycles. For all strong \(q\)-free graphs the two suprema in increasing order lie between \(\max\{1/k,R_q(k+1)\}\) and \(R_q(k-1)\), with the additional upper bound \(1/2\) for \(k\ge3\). For kernel-perfect graphs (15) improves the upper bound to \(R_q(k)\). A cycle of length \(k+2>q\), when allowed, explains why \(1/k\) cannot simply replace all upper bounds at \(k>2\). These are bounds on larger classes, with equality asserted only where proved.

## 5. Impartial games and substitution of moves

Play a single token along an arc. The first player unable to move loses and infinite play is a draw. A losing position is denoted \(\mathcal P\), a winning one \(\mathcal N\), and a draw \(\mathcal D\). Mark a vertex P as soon as all its options are N and mark a vertex N as soon as some option is P. Take the least closure, starting empty. Marks are sound by induction on the round, since the winning player can decrease the round on each pair of moves. In the unmarked part there is no P option and at least one unmarked option. Staying there against a nonlosing opponent gives the draw rule.

**Theorem 5 (draw sets and substitution of generalized nimbers).** For every \(q\)-free graph one has
\[
 \mathcal Q_1(D)=
 \{\,\mathcal P\cup K:K\in\mathcal Q_1(D[\mathcal D])\,\},\qquad
 \mathcal D\ne\varnothing\ \Longrightarrow\ |\mathcal D|\ge q+1.     \tag{20}
\]
Equality in the size bound forces an induced directed \((q+1)\)-cycle on the draws. Every sinkless graph has only the generalized value \(\infty(\varnothing)\). In particular this gives exactly \(qd+1\) copies of that value on \(I(qd+1,d)\), even when it has many kernels.

For a general graph test a vertex \(x\) in the disjunctive sum with a Nim heap of size \(t\). On a move one may instead reduce the heap to any smaller nonnegative integer. Give \(x\) its unique losing index if it has one. Otherwise give it \(\infty(K_x)\), where \(K_x\) is the set of finite values of its successors. These Smith–Fraenkel values for \(B[H_i]\) can be computed from just the base and the intrinsic labels of each child by the following rule.

1. At global heap \(t=0,1,\ldots\), omit fibres in which all vertices have already received finite labels. A fibre has a list of consumed local classes \(0,\ldots,r_i-1\) with strictly increasing global labels \(\phi_i(0),\ldots,\phi_i(r_i-1)\). Initially these lists are empty and all fibres are live.
2. Start anew with no marks on the remaining base. Mark a live fibre **open** when it has a next intrinsic finite class and every remaining successor is marked **won**. Mark a fibre won when it has an open successor. Iterate to the least closure. An open fibre assigns global label \(t\) to its local class \(r_i\) and advances its list by one. Won fibres do not advance. Every unmarked fibre ceases to be live permanently, though it can still be won in later rounds.
3. Stop at the first round without an open fibre. Any vertex still unlabelled has value \(\infty(K)\). For \(x\) in fibre \(i\), the set \(K\) is
\[
 \bigcup_{i\to j}\operatorname{im}\phi_j\quad\cup\quad
 \begin{cases}
 \{\phi_i(u):u\in K_x^{\rm loc}\cap\operatorname{dom}\phi_i\},
                 &x\text{ intrinsically infinite},\\
 \operatorname{im}\phi_i,&x\text{ intrinsically finite}.
 \end{cases}                                                       \tag{21}
\]

**Proof.** For every kernel the retrograde rules force P vertices in and N vertices out, by induction on the rounds. There are no arcs between P and D in either direction. Draw vertices must be absorbed internally if not selected. This gives (20), including its converse. Every draw has a draw successor, so the draw subgraph contains a cycle. At the minimum order no chord is possible. In a sinkless graph a token can always move, even in the sum with a heap, and neither player can force termination.

We justify the heap test and its connection with the generalized mex and counter rules of [Fraenkel](https://library2.msri.org/books/Book42/files/fraenkel.pdf) and [Fraenkel–Rahat](https://arxiv.org/abs/math/9809077). An earlier P gives a winning heap move at every larger index. An earlier draw prevents P at every larger index. For a vertex with losing index \(r\), every lower test is N and must have won by a graph move to P at that index. No successor has index \(r\). Hence \(r\) is the least excluded finite successor value and \(r\le |O(x)|\). At heap \(r\) a higher or infinite successor must have won by a graph move to a P of index \(r\) already discovered before \(x\). Its discovery round is a strictly decreasing counter. For an infinite vertex, test \(t\) is N precisely for \(t\in K_x\), since no heap move reaches P. At \(m=\operatorname{mex}K_x\) every heap move is to N, so there is a draw successor at heap \(m\), necessarily infinite with \(m\) missing from its set. These are the generalized Grundy rules. They also suffice for the outcomes. From equal finite value and heap, reply to a smaller move by matching at the smaller index and to a higher or infinite graph move by decreasing the counter at the same index. Unequal finite values can be matched in one move. An infinite position with \(t\notin K_x\) cannot move to P and can maintain a draw by reducing to \(m\le t\) or taking the stated draw successor if \(m=t\). This proves the strategy interpretation without assuming termination of arbitrary play.

At a fixed heap, previously consumed vertices are all N. On the others, earlier draws prevent P, and earlier N heap options have no effect on the retrograde rules. Inductively, in a live fibre whose external options are now all N, the internal test is exactly its local heap test at \(r_i\). Indeed each earlier open round copied one entire intrinsic test, and every other earlier round was uniformly N. This proves the open rule. A P in a successor is available to every vertex of a predecessor, proving the won rule.

For completeness consider the fibres still unmarked at closure. A previously frozen fibre has an earlier draw at every unconsumed vertex. A live fibre with no remaining intrinsic class cannot furnish P even with all external options N. To see the latter comparison, replace all outside moves by moves to N and induct on the internal discovery rounds up to a proposed first P in the unmarked region. Before that P, no N can have used an external P there, and there is no arrow to an open fibre. Thus the proposed P would survive the replacement. In every other unmarked fibre there is an unmarked successor with an unconsumed vertex. Such a vertex cannot be N before the first P in the region, since it has no earlier P and sees no open fibre. This forbids that first P. Consequently all unconsumed vertices of unmarked fibres draw at this test. This proves the induction and permanent freezing. If an entire round has no P, all residual vertices draw and no future P can occur. Finally every unconsumed intrinsic finite value sees all lower consumed classes by mex, while an intrinsic infinite vertex sees exactly its recorded finite options. All external options are available. This proves (21). \(\square\)

A useful distinction follows already at heap zero. The directed even cycle has two alternating kernels and no forced win. A cycle with an additional common exit to a new sink has the sink of value zero and every cycle vertex of value \(\infty(\{0\})\). Indeed every cycle vertex can win immediately without a heap, and at heap one the cycle is a draw after the sink becomes N. This also explains why deleting lower finite labels without remembering draws is unsafe.

## 6. Pursuit, cycle returns and weighted CH

In the visible pursuit game cops place first, the robber chooses a vertex, and the cops move first. Each player may wait or take one outgoing arc, with capture on contact. This game differs from the single-token impartial game.

**Theorem 6 (pursuit quotient and cycle bound).** For a substitution, initialize a relation \(W\) on base pairs with all arcs \((i,j)\), and the diagonals \((i,i)\) for which \(H_i\) is one-cop winning. Close under
\[
 (i,j)\in W\quad\text{if some }a\in O_B(i)
        \text{ has }(a,b)\in W\text{ for all }b\in O_B[j].          \tag{22}
\]
One cop wins exactly when some row is full. Every substitution over \(I(qd+1,d)\), including the interval itself, has cop number exactly two.

For weighted CH let \(C=(c_0,\ldots,c_{g-1})\) be a shortest cycle. Suppose that after any move from the cycle to an outside vertex, a return to the cycle can be made in at most \(s\) further moves, where \(s\ge1\). Then
\[
 v_q(D)\le \frac{\max(q+1,q(s+1))}{g}.
 \qquad g\ge q(s+1)\quad\Longrightarrow\quad v_q(D)<1.             \tag{23}
\]
The strict conclusion includes the endpoint. More generally if each outside vertex has at most one attacker on \(C\), then \(v_q\le(q+1)/g\), with equality precisely when every outside vertex has at least two exits to \(C\).

**Proof of pursuit.** For distinct fibres a true pair means success from all positions at the start of a cop turn. On the diagonal it means that there exists a placement winning against every robber position in that fibre. A base arc captures immediately. A winning intrinsic placement wins internally since a robber exiting the fibre can be caught at once on the next move. In (22) enter \(H_a\), choosing the winning placement there if a reply in \(a\) is possible. All distinct-fibre replies are covered independently of the choice. This gives a finite strategy by the round of entry into \(W\).

For a false distinct pair the robber waits if the cop stays in the same fibre. A cop exit to \(a\) leaves a false reply \((a,b)\), by closure. If \(a=b\) choose an intrinsic evasion position against that cop placement. This is possible on entry, since \(a=j\) would have been a direct capture pair. On a false diagonal start with such an intrinsic evasion position, maintain it internally and use the same reply rule on a cop exit. The finite intrinsic evasion assertion follows by the ordinary pair closure with actual vertices, putting the equality diagonal and direct captures in initially. The complement admits a reply forever, and cop waiting cannot add a new win since the robber can wait. This proves the quotient rule.

In fact on any oriented graph with no source, one robber can always start at an in-neighbor of the cop. When the cop moves, the robber moves to the previous cop position, restoring the same relation. Waiting is answered by waiting. Orientation prevents capture. For the interval quotient there is also a direct distance strategy. The robber may start \(d+1\) indices ahead of a single cop and copy the projected increment, waiting for increment zero. The cop never bridges the gap. For two cops keep one at index zero. A robber ending a turn in indices \(1,\ldots,d\) can be caught on the next move. Every wrap to a nonzero index lands there. At zero the robber cannot safely leave. Advance the other cop one index cyclically at every turn, choosing the robber's vertex on entry into its fibre. Apart from at most one wrap to zero the robber can only increase its index or stay there, so ultimately the moving cop catches it. This proof also covers internal robber moves.

**Proof of the weighted bounds.** A shortest cycle is chordless. The uniform row law on \(C\) has load \((q+1)/g\) on it and \(q/g\) times the number of cycle attackers elsewhere. For an attacked vertex \(y\) choose a return of length \(t\le s\) to \(c_j\). An attack from \(c_i\) implies that the positive cyclic displacement from \(i\) to \(j\), taking \(g\) for coincidence, is at most \(t+1\). Otherwise closing along the rim gives a shorter positive walk. This proves the bound.

Suppose \(g=q(s+1)\) and equality one holds. Now \(g>q+1\), so the column law is supported on outside vertices having exactly \(s+1\) attackers. Each such vertex is of type \(i\) if its attackers are \(c_i,\ldots,c_{i+s}\). Its chosen return has length \(s\) and ends at \(c_{i+s+1}\). Write \(u_i\) for the mass of that type. Tightness of all cycle rows gives
\[
                     \sum_{j=0}^s u_{i-j}=1/q\quad\text{for every }i. \tag{24}
\]
If a type \(i\) vertex points to type \(j\), all \(s+1\) attackers of the first can reach \(c_{j+s+1}\) in \(s+2\) steps. They lie in the cyclic window \(j-1,\ldots,j+s\). Since \(s+2<g\), inclusion forces \(j=i\) or \(i+1\). For a positive-mass vertex \(x\) of type \(i\), looplessness now bounds its score by \(q(u_i+u_{i+1})-(q-1)w_x<1\), by (24). This contradiction proves strictness.

With at most one attacker per outside vertex, all outside loads are strictly below \((q+1)/g\). Equality forces support on the cycle and all cycle rows equal. The recurrence \(w_i+qw_{i+1}=(q+1)/g\) has just the uniform periodic solution, since differences from it are multiplied by \(-1/q\) at each step. Its outside scores suffice exactly for at least two exits per outside vertex. \(\square\)

In (17) every outside vertex has at most one cycle attacker, and the first vertex of a path has no exit to the cycle. Thus the sharp small-set examples have strict weighted CH, even when \(g=q+1\).

## 7. From independent sets to row strategies

### 7.1. Absorption and short returns

**Theorem 7 (fractional and distance certificates).** The following sufficient conditions for weighted CH apply at every cutoff.

**Clique covers.** Let \(f\) be a fractional kernel of mass \(T\). For each \(y\), cover \(I(y)\) fractionally by cliques in \(I(y)\), with total price \(b_y\). This means nonnegative clique coefficients summing to \(b_y\) and giving each point coverage at least one. Then
\[
 v_q(D)\le\frac{1}{T}\max_y\big\{ f_y+q b_y(1-f_y)\big\}.           \tag{25}
\]
In particular \(T\ge q\max_y b_y\) suffices if the graph has an arc. With that hypothesis and strictly positive \(f\) the conclusion is strict. With zeros and \(T=q\max b_y\), equality requires the column law to live on zero coordinates with maximum price and saturated incoming mass \(b_y\).

**Returns.** Suppose \(D\) is sinkless and \(K\) is a radius-\(k\) quasi-kernel. Choose \(h\ge1\) with \(h+k<g(D)\). For \(h\ge2\) require separation at least \(h\) on \(K\) and acyclicity of each \(D[B_{h-1}(a)]\) for \(a\in K\). Assign masses \(\alpha_a\ge0\) of positive sum \(T\) to \(K\), and put
\[
 R_b=\{a\in K\setminus\{b\}:d(a,b)\le h+k\},\qquad
 B_*=\max_{b\in K}\sum_{a\in R_b}\alpha_a,\qquad
 A_*=\max_{a\in K}\alpha_a.
                                                                    \tag{26}
\]
Then
\[
 v_q(D)\le
 \begin{cases}
 \max(A_*,q B_*)/T,&h=1,\\
 \max((q+1)B_*,q B_*+A_*)/(hT),&h\ge2 .
 \end{cases}                                                       \tag{27}
\]
A distribution on targets can be used before taking the maximum over columns, by averaging the constructed row laws. In particular losses at different columns need not be paid at their separate maxima.

**Proof.** Adjoining \(y\) to any incoming clique gives a clique. Multiplying the inequalities \(f(C)\le1-f_y\) by the cover coefficients gives \(f(I(y))\le b_y(1-f_y)\). Use \(p=f/T\) in (1). The maximum price is at least one if an arc exists, so \(q\max b_y>1\). The strictness and support statements follow by comparing with that maximum, including at an empty incoming set. For example, on an odd cycle of length \(2q+1\) every fractional kernel has coordinates \(1/2\), by the edge and absorption equations. It proves strictness despite the absence of an integral kernel.

For (27) and each \(a\), choose \(x_{a,j}\) a sink of the induced graph on \(B_j(a)\) for \(0\le j<h\). At \(j=0\) take \(a\). Such a point has global exits and every exit lies at distance \(j+1\) from \(a\). Indeed an exit is within \(j+1\) and cannot remain in the ball. This forces \(x_{a,j}\) itself to have distance \(j\). Give each of these \(h\) rows unnormalized mass \(\alpha_a\), adding contributions from different roots.

For a fixed root, each column receives at most one open contribution and at most one diagonal contribution, by the distances just proved. For \(y\notin K\) choose \(b\in K\) reached within \(k\) steps. Every contributing root has a positive walk via \(y\) to \(b\) of length at most \(h+k\). It differs from \(b\) by the girth assumption. Thus the open and diagonal contributions together are at most \((q+1)B_*\), or \(qB_*\) for \(h=1\) since then diagonals are confined to \(K\). For \(y=b\in K\) separation forbids any other root's diagonal and its own root cannot attack it. The load is at most \(\alpha_b+q\sum_{a\in R_b}\alpha_a\). For \(h=1\) independence removes that open term completely. Divide by \(hT\). Finally column loads depend linearly on the row law, proving the averaging assertion. \(\square\)

At \(h=1\) one can use for \(R_b\) just the roots that attack a vertex actually assigned to \(b\). The coarser distance test needs no choice of assignments. The proof extends the topological-order construction with a single feedback vertex in [Pillar 43, §8](../astra_datg43_total_positivity_talaska_immanants_quiver_mutation_allq/report.md) to many independently chosen starting vertices and short internal games.

### 7.2. Two independent classes

**Theorem 8 (two classes and exact equality).** Let \(K,L\) be disjoint nonempty independent sets. For example take a kernel of \(D\) and the zero Grundy class, or a nonempty subset of it, in \(D-K\). Write \(a=|K|,\ b=|L|\), \(e_y=|I(y)\cap K|,\ f_y=|I(y)\cap L|\), and take positive bounds \(E\ge\max_{y\in L}e_y,\ F\ge\max_{y\in K}f_y\) with \(E,F\ge1\). Put \(u=qF-1,\ z=qE-1,\ H=q^2EF-1,\ T=au+bz\). If \(q(ue_y+zf_y)\le H\) for all \(y\notin K\cup L\), then
\[
                      v_q(D)\le H/T.                              \tag{28}
\]
Thus \(T\ge H\) suffices for weighted CH. An exact equality test for (28) is as follows. Keep only columns in \(K\) with \(f_y=F\), in \(L\) with \(e_y=E\), and outside with equality in the external condition. A probability on these columns must score \(H/T\) on every row of \(K\cup L\) and at least that much elsewhere. This feasibility condition is necessary and sufficient. When \(E=F=1\) and the external condition is strict, equality holds precisely if the two sets together induce a disjoint union of directed cycles covering them and every outside vertex has at least two exits to their union.

**Proof.** Give rows in \(K,L\) respective masses \(u,z\) before normalization. Independence gives bounds \(u+qFz=z+qEu=H\) inside and the hypothesis gives the rest. The equality test follows by (1), and feasibility proves sufficiency directly. In the last case write \(m=a+b\). The score threshold is \((q+1)/m\). At equality the column law lives inside. Every positive column has exactly one incoming row inside, by saturation. The row equations on the union are therefore a square system \((I+qA_U)w=((q+1)/m)\mathbf1\), where \(U=K\cup L\). The solution has no zero coordinate. Indeed the determinant and every numerator of \((I+qA_U)^{-1}\mathbf1\) are one modulo \(q\), by reduction of the adjugate. Thus all columns have indegree one in \(U\).

If some vertex there had outdegree zero, its mass would be \((q+1)/m\), and its predecessor would already score at least \(q(q+1)/m\), impossible. Consequently every outdegree is one as well. The union consists of cycles and its equalizing law is uniform by the cyclic recurrence. The outside condition is precisely the requirement of two exits. Conversely that law gives all required scores. \(\square\)

These results concern the geometry of replies. An integral kernel regarded as a fractional kernel satisfies (4) regardless of how frequently one head is attacked. Likewise, small maximum membership in (2) and small aggregate attack probabilities in (1) constrain different sums. Section 9 quantifies this distinction.

### 7.3. Strong prime witnesses

Here are explicit tests against simpler hypotheses. In both families the uniform row law on the whole graph fails, the graph has an odd cycle and its cycle lengths have greatest common divisor one. Thus no cyclic partition of period greater than one with all arcs going to the next class is possible. The graphs are irregular and nonnormal, since the diagonal entries of \(AA^\top\) and \(A^\top A\) are out- and indegrees.

**A shortest cycle and a returning kernel.** Start with \(C_{2q}\). Add \(x_1\to x_2\to x_3\to x_4\), all \(x_j\to c_2\), all \(c_1\to x_j\) and \(c_0\to x_1\). All walks through the new path replace a segment to \(c_2\) by one at least as long. The graph is strong of girth \(2q\) and also has a cycle of length \(2q+1\). Column \(c_2\) has indegree five, so its uniform load \((1+5q)/(2q+4)\) exceeds one. At \(c_1\) the degrees differ. Equation (23) applies at its strict endpoint \(s=1\). Alternatively let \(K\) be the even rim vertices. They form a kernel. With \(h=2,k=1\) each radius-one ball from \(K\) is acyclic, and in at most three steps each root can reach only the next distinct even root. Thus unit masses in (27) give \(v_q\le(q+1)/(2q)<1\). At \(h=1\) the same masses give only one.

**A kernel and a losing class.** Put \(m=2(\lfloor q/2\rfloor+1)\). Start with \(C_m\) and a fresh path \(x_1\to x_2\to x_3\to x_4\), adding only \(c_0\to x_1\) and all \(x_j\to c_1\). This time the girth is \(m\) and a cycle has length \(m+1\). Column \(c_1\) has indegree five and outdegree one, and \(1+5q>m+4\). The odd rim vertices form a kernel \(K\), and the even ones form a radius-two set \(L\). In \(D-K\) the even vertices other than \(c_0\) are sinks and \(c_0\) starts a four-move path to a sink, so all belong to the zero class. Each internal column has just one attacker in the other class. Each outside column has at most one attacker from the union. Equation (28) gives \((q+1)/m\), with strict inequality by the last vertex of the path. When \(m/2<q\), neither class can certify one by itself under any row law. A largest atom is at least \(2/m\) and has an exit.

**Primality of both examples.** A directed cycle of length at least three is prime. A proper module with two members would have an incoming arc from outside and the tail has only one exit. Intersect a putative module with the rim. If it contains the rim it must include the path, since every path vertex points to just one rim vertex. If it contains only path vertices, the earliest one's path predecessor distinguishes it from every later member, using \(c_0\) when the earliest is \(x_1\). Hence it suffices to consider a single rim member \(c_i\) with some path vertices. If their common rim target is \(c_j\), then \(i=j\) or \(i=j-1\), by comparing exits to \(c_j\). The former is excluded by the next rim vertex. In the first example \(i=1\) forces \(x_1\) as the only possible path member by the incoming relation from \(c_0\), and \(x_3\) distinguishes the pair. In the second \(i=0\) is distinguished by its rim predecessor. This proves the claim.

All three sufficient conditions allow odd cycles. We do not assert that they subsume every bipartite graph. In particular Richardson's kernel theorem alone is not a proof of a game bound.

### 7.4. What an independent blow-up estimate supplies

**Transfer lemma.** Suppose \(D\) is strong of girth \(g\) and every replacement of its vertices by nonempty independent sets with the prescribed complete joins has order at least \(g\) times its minimum outdegree. Then \(v_q(D)\le(q+1)/g\). Equality holds precisely when some directed \(g\)-cycle receives at least two exits from each outside vertex. In the bipartite case only the cycle itself can give equality.

**Proof.** Use positive integer multiplicities and then rational approximation to get \(\min_x w(O(x))\le1/g\) for every probability. By the argument for (1) there is a probability \(p\) with \(p(I(y))\le1/g\) everywhere. Each \(x\) has an exit, so \(p_x\le1/g\) as well. This proves the bound. At equality, each positive column \(y\) has \(p_y=p(I(y))=1/g\). Hence the support has size at most \(g\). If \(y\) had no exit to that support then its mass would be at least \((q+1)/g\). Some predecessor with positive row mass would score strictly above the optimum, impossible. The support therefore contains a cycle, necessarily a full \(g\)-cycle. Its equalities give uniform mass, and the remaining scores give exactly the two-exit condition. Conversely these scores attain the bound. In a strong proper extension of the cycle there is an arc \(c_i\to x\) leaving it. By girth the only possible exits of \(x\) back to the cycle are \(c_{i+1},c_{i+2}\), of opposite parities. They cannot both be used in a bipartite graph. \(\square\)

The hypothesis itself is a separate extremal inequality. The preprint [Ai, Gutin, Hao and Liu, *Directed girth in bipartite digraphs*](https://arxiv.org/abs/2612.37087) states that inequality for bipartite graphs. Independent blow-ups preserve bipartiteness and the girth, by projection and lifting one cycle. Taking their result as an external input gives the bipartite application, and hence a bound for each nontrivial terminal strong component in Richardson's setting. A row law on a terminal component extends by zero with no new loads. Singleton terminal components give a sink row. The transfer lemma and the preceding certificates have self-contained proofs independent of the preprint.

## 8. One arc and identical kernel data

**Theorem 9 (prime pairs with a common kernel).** For every \(q\ge2\) and every integer \(L\ge3\) put
\[
 d=L(q-1)-1,\qquad n=qd+1=(q-1)(qL-1),\qquad e=q-1.
                                                                    \tag{29}
\]
Use the interval \(C=I(n,d)\) on \(c_i\) and an independent set \(X=\{x_i:i\in\mathbb Z/n\}\). Form \(D^+\) by adding
\[
 c_i\to x_{i+j},\quad x_i\to c_{i+j}\quad(1\le j\le d),
 \qquad x_i\to c_i .
 \qquad D^-=D^+-(x_1,c_1).                                       \tag{30}
\]
Both graphs are strong, prime, irregular, nonnormal and \(q\)-free. On the same labelled vertices they have the following common data.
\[
 \begin{aligned}
 &\mathcal Q_1=\{X\},\quad q_1=n,\quad
       q_k=\lceil n/(kd+1)\rceil\quad(2\le k\le q),\\
 &\mathcal P=\mathcal N=\varnothing,\qquad
       \mathcal D=V,\qquad \gamma\equiv\infty(\varnothing),\\
 &\min_{f\ {\rm fractional\ kernel}}\mathbf1^\top f=
 \begin{cases}
 n/(d+1),& n>3d,\\
 n,&n=2d+1 .
 \end{cases}
 \end{aligned}                                                     \tag{31}
\]
Nevertheless \(v_q(D^+)=1>v_q(D^-)\). More precisely, a spanning subgraph of \(D^+\) has value one **if and only if it retains every arrow ending in the core**. The equality law on the column side is unique.

**Proof.** All arcs advance by between zero and \(d\) on the projected ring, with zero steps possible only from a shadow \(x_i\) to its core vertex. They cannot occur consecutively. A positive closed walk must advance at least \(n\), and the core realizes girth \(q+1\). Each shadow has both an entrance and an exit on the strong core. A core vertex has outdegree \(2d\) and \(x_0\) has outdegree \(d+1\) and indegree \(d\), proving both degree assertions.

The core is prime. A nonsingleton proper module there has an outside incoming arc, so is contained in a window of \(d\) consecutive points. Unwrap that window and let \(a,b\) be its first and last module points. Then \(c_{a-d}\) is outside and sees \(a\) but not \(b\), since \(d<b-a+d<n\). In the full graph a module meets the core in a core module. Distinct shadows have distinct core predecessor windows, and a module containing the whole core cannot omit a shadow because its relations to the core are not uniform. If there is just \(c_i\) with a shadow \(x_j\), matching incoming core sets outside \(c_i\) forces \(c_i\) not to be a predecessor of \(x_j\), by the common size \(d\) before restriction. The windows are then equal, so \(j=i\). The outside vertex \(x_{i-1}\) distinguishes \(c_i,x_i\). This proves primality.

The set \(X\) is a kernel. If a kernel contained \(c_h\), it would exclude \(x_{h+1}\). That vertex would have to point to a chosen core vertex. Independence excludes the next \(d\) core positions after \(h\), leaving only \(c_{h+d+1}\). Iteration forces the whole residue class modulo \(\gcd(n,d+1)=e\), impossible since \(e\le d\). With no core point all shadows are required. For radius \(k\ge2\), one chosen vertex can serve at most \(kd+1\) core starting indices by total displacement. Conversely rotate a minimum core target from (7) to avoid \(c_1\). Every shadow can copy a positive first step to a core target, or use \(x_i\to c_i\) when its own index is chosen. This proves all radii. The game labels follow from sinklessness.

Summing just the core absorption inequalities gives
\((d+1)f(C)+d f(X)\ge n\). For \(n>3d\) put \(1/L\) on the core indices divisible by \(e\), zero elsewhere. Every window of \(d+1=Le\) points has mass one. The deleted target \(c_1\) has mass zero since here \(e>1\). All rows absorb and the core clique argument of (9) proves feasibility. At \(n=2d+1\) the core is complete. For every \(c_j\) choose \(i\ne1\) with \(j\) outside the cyclic window \([i,i+d]\). There are \(d\ge2\) choices before the exclusion. The vertex \(x_i\) is adjacent to the entire core, so \(O[x_i]\cup\{c_j\}\) is a clique. Absorption at \(x_i\) forces \(f_{c_j}=0\). All shadow masses must therefore equal one, and these masses work. In particular the common fractional value is finite even at this boundary.

Give the core rows weight \(1/n\) each. Core columns have load one and shadows load \(qd/n<1\). For \(D^+\) the same law on columns scores one on the core and \(q(d+1)/n=1+(q-1)/n\) on shadows. Equality forces core support and every core equation tight. The matrix \(B=I+qA_C\) is invertible by the determinant congruence in §2, so the only such law is uniform on the core. A law attaining one after deletions must still attain one before them, by monotonicity. Losing even one core target costs \(q/n\) in its row, more than the available slack there. Losing only shadow targets leaves the uniform core law unchanged. This proves the deletion classification. \(\square\)

A quantitative rational certificate is useful for this strict gap. With row vectors let \(u=\mathbf e_1^\top B^{-1}\),
\[
 \epsilon=\frac1{n(4+\|u\|_\infty)},\qquad
 a=1-\epsilon/n,\qquad
 p_C=\frac a n\mathbf1^\top+\epsilon(u-\mathbf e_1^\top),\qquad
 p_X=\epsilon\mathbf e_1^\top .                                    \tag{32}
\]
Here \(\mathbf e_1\) is the coordinate at cyclic index one. We have \(u\mathbf1=1/n\), so total mass is one, and each core entry is at least \(\epsilon\) since \(a(4+\|u\|_\infty)=4+\|u\|_\infty-1/n^2\). In \(D^-\) the shadow row at index one restricted to core columns is \(\mathbf e_1^\top(B-I)\). All core loads are \(a\). The shadow loads are \(a\mathbf1^\top-p_C-\epsilon q\mathbf e_1^\top A_C+\epsilon\mathbf e_1^\top\le a\mathbf1^\top\). This gives \(v_q(D^-)\le a<1\) without solving its full game.

## 9. Why plentiful kernels alone leave the full conjecture

There is a stronger obstruction than the equality distinction. It concerns the logical force of a hypothesis, and does not presume a counterexample.

**Proposition (reduction to disjoint small kernels).** Fix any \(q\ge2\) and integer \(s\ge2\). Universal weighted CH at \(q\) is equivalent to weighted CH on strong prime irregular nonnormal \(q\)-free graphs having \(s\) pairwise disjoint kernels, each of size \(|V|/(s+1)\). It remains equivalent if one also demands \(\tau_k\le1/s\) for every \(1\le k\le q\). In the reduction all these kernels have zero weight for the putative violating law.

**Proof.** Suppose a strict weighted failure exists. Restrict to a terminal strong component and normalize. Its mass is positive because each of its rows scores more than one using only that component. The strict inequalities survive, and it cannot be a singleton. Call the resulting graph \(D\), law \(w\), and minimum excess \(\eta>0\).

Substitute the same interval \(I(qd+1,d)\) at every vertex, \(d\ge3\), to get \(H\). Divide \(w_i\) uniformly among its \(m=qd+1\) copies, giving law \(z\). For each copy \(x\) of \(i\) we have
\[
 qz(O_H(x))=q w(O_D(i))+(1-1/m)w_i
           \ge1+\eta-1/m>1                                        \tag{33}
\]
for sufficiently large \(d\). The omission of the diagonal here is essential.

Keep \(H\) on main vertices \(m_x\). Add vertices \(k_{x,i}\) of colours \(1\le i\le s\), joining \(m_x\to k_{x,i}\) for all \(i\). For every \(x\to y\) of \(H\) add
\[
 k_{x,i}\to m_y,\qquad k_{x,i}\to k_{y,j}\quad(j\ne i).             \tag{34}
\]
Every positive closed walk projects to a positive closed walk of no greater length because only the main-to-colour steps collapse, and these cannot be consecutive. Strength follows from the main graph and entrances and exits at every new vertex. Each colour is independent. A main vertex sees its own copy, and every other colour sees a copy along an exit of \(H\). Thus each colour is a kernel. Their uniform mixture has maximum marginal \(1/s\) and works at every radius. Put mass \(z\) on the main vertices only. Main scores keep their strict excess and every coloured score exceeds one by (33). A uniform mixture of these kernels also gives a fractional kernel by linearity.

For primality consider a module containing two vertices. Two distinct main vertices force all colours at either one by their different exits. Two coloured vertices at different underlying vertices force a main vertex by its unique local entrances to those colours. Two colours at the same \(x\) force a coloured vertex over an exit \(y\) by the missing same-colour arc. A mixed pair \(m_x,k_{y,i}\) with \(x\ne y\) forces \(k_{x,i}\) since equal colours are independent. Thus some local pair \(m_x,k_{x,i}\) belongs. For every \(x\to y\) and \(j\ne i\), \(k_{y,j}\) distinguishes that pair. Then \(m_y\) distinguishes \(m_x,k_{y,j}\) by opposite directions. Propagation through the strong graph includes every main vertex and hence every colour. The two outdegrees at \(x\) are \(d_H^+(x)+s\) and \(s d_H^+(x)\), different because \(d_H^+(x)\ge3\). If all main vertices were balanced, summing their in- and outdegrees would give \(|A(H)|=|V(H)|\), impossible. Hence the adjacency matrix is nonnormal. This completes the reduction. \(\square\)

In particular, restricting to graphs with a fractional kernel, with some small quasi-kernel, or even with arbitrarily small prescribed positive upper bounds on every \(\tau_k\), still entails the universal problem. Choose \(s\) large enough for any fixed positive bounds. Neither (31) nor (34) disproves an implication to \(v_q\le1\). Equation (31) disproves determination of **equality** by the indicated data, while (34) proves equivalence of universal assertions. The same reasoning does not give a reduction to kernel-perfect graphs, since the main graph remains induced.

## 10. Finite verification

The arguments above quantify over all \(q\ge2\). The following computations check finite instances independently of the proofs. They use integers and rational numbers throughout. The two-phase simplex checks both original primal and dual inequalities and equality of objectives, or checks a separating vector for infeasibility. Graph distances are computed by breadth-first search. The direct family search branches on independent sets in the distance conflict graph.

| Objects | Exact comparisons |
|---|---|
| All 729 labelled orientations with possible missing edges on four vertices | Draw kernels, the predecessor evasion strategy and 1,821 admissible graph and cutoff combinations for cancellation in (3), existence and distance obstructions |
| \(2\le q\le7,\ 1\le d\le3\) | 417 interval parameter combinations with \(2\le r\le q+1,\ 1\le k\le q\). Histograms, minima and nonconstant rational costs against gap recurrences. Game and fractional optima, weighted clique objectives when feasible, hereditary tests through order ten |
| \(2\le q\le6\) | 80 family substitutions, including passive choices. Direct versus reduced marginal programs through order ten when feasible at \(r=2\), fractional constraint sets, strong and edge profiles, and scalar game substitution |
| \(2\le q\le7\) | Thirty heap and pursuit products, thirty tests of (20), twelve intervals and six expanded cycles with the two-cop attractor. Intrinsic and global labels include finite, infinite winning and draw positions |
| Every \(1\le k\le q\le7,\ q\ge2\) | Rotation bounds, multistep returns and 69 instances of (17). Explicit optimum sets, forced blocks, exact probability laws, six induced subsets per example, full family enumeration through order 16 and marginal LP comparisons through order 12 |
| \(2\le q\le8\) | Both strong prime families of §7.3, failed uniform bounds, computed losing classes, fractional cycle laws and the saturated columns of (23). Through \(q=7\) also the transfer estimate, equality examples and return lengths two and three |
| \(2\le q\le6\) | The lift for two and three colours, including the exact loss in (33). Five prime pairs with \(L=3\), full distance matrices, forced kernel implications, fractional witnesses and lower bounds, equalizing and strict rational laws. Direct fractional and game LPs and kernel enumeration for pairs with \(n\le16\) in (29) |

Primality tests close vertex pairs under all outside distinguishers until stable. Large examples use constructive lower and upper bounds. In particular, verifying (33) checks a score identity on specified laws. No violating law is assumed to have been found.

The standalone [verification script](verify_astra_datg55.py) was run from the repository root with

~~~bash
/usr/bin/time -v env OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg55_directed_kernels_quasikernels_grundy_games_allq/verify_astra_datg55.py
~~~

All exact checks passed. The measured elapsed time was **9.87 seconds** and peak resident memory was **25,872 KiB**. The exit status was **0** with warnings treated as errors. There were zero warnings and no Python bytecode or cache artifacts in the study directory.

## 11. Open problems

1. **Sharp size and weight.** Determine the two strong suprema between the bounds of (19). Do they coincide for each \((q,k)\)? At radius two, can the weighted half bound be proved without the hereditary kernel hypothesis, or can a distributional obstruction be separated from ordinary counting?
2. **Returns without acyclicity.** Can the sinks of nested balls in (27) be replaced by distributions from their terminal strong components while charging each short return only once? The diagonal contribution on the selected set must still be paid.
3. **Hereditary kernels.** Does every kernel-perfect \(q\)-free graph satisfy weighted CH? The disjoint-kernel reduction keeps an unrestricted induced graph and therefore does not address this question. A useful intermediate case would permit a cyclic complement with no losing positions after deleting one kernel.
4. **Equality data.** Which information about the incidence of attackers and the chosen replies must be added to (31) to decide equality? The exact deletion criterion shows that changes to a single core target can matter even when all the listed data agree.

**Unrestricted all-\(q\) Caccetta–Häggkvist and the unrestricted Small Quasi-Kernel Conjecture remain open.** The sharp suprema proved here concern the specified subclasses. The finite computations do not resolve either conjecture.
