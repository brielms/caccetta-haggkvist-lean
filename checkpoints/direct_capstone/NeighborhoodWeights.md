# A degree window for the vertex sum and a substitution law for the quadratic potential

## Which weights can witness a failure of the out-regular vertex sum?

Fix $q\ge3$ and a $q$-free digraph. Write $d_i=(Aw)_i$ and $M_q=B_2+\dots+B_{q-1}+A^\top-(q-1)A$. Consider the following condition on positive weights.

$$
q\max_i d_i<\min_j(w_j+q d_j). \tag{1}
$$

**The vertex-sum conjecture on all out-regular $q$-free graphs is equivalent to the weighted vertex-sum conjecture restricted to (1).** All-ones weights on an out-regular graph satisfy (1). Conversely, a strict failure $M_qw<0$ together with (1) persists under rational approximation and scaling. Take positive integer weights and put $r=\max_i d_i$. Replace vertex $i$ by a cyclic fiber of size $w_i$, with steps $1,\ldots,s_i$ where $s_i=r-d_i$. Between fibers put all arcs prescribed by the base. Condition (1) gives $q s_i<w_i$. A cycle of length at most $q$ can neither stay in a fiber nor project to a nonempty closed walk of length at most $q$ on the base. Every lifted vertex has out-degree $r$.

For each root in fiber $i$, each internal exact layer $1,\ldots,q-1$ has size $s_i$. The internal in-degree is also $s_i$. These contributions to $M_q$ cancel. A short path cannot leave and return to the fiber, and shortest distances between different fibers equal the base distances. The unweighted score at **every** lifted root of type $i$ is exactly $(M_qw)_i$. This includes $s_i=0$.

On a $q$-free support the witness inequality is equivalent to

$$
q d_i\le w\big(B^+_{\le q-1}(i)\cup N^-(i)\big),
$$

where the ball includes only positive distances. Its two sets are disjoint and both omit the root. The Lean theorems `short_cycle_of_degreeWindowNeighborhoodSum` and `literal_CH_of_degreeWindowNeighborhoodSum` give the fixed-cutoff and all-cutoff implications. They trim the original digraph to exactly $r$ successors per vertex. The universal degree-window law is their open premise.

### A finite alternative on prime supports

On a fixed base, failure of the following certificate is equivalent to the existence of a strict vertex-sum failure inside (1). Seek $p,\alpha,\beta\ge0$, with $\sum\alpha=\sum\beta$ and $\sum p+\sum\beta>0$, satisfying

$$
M_q^\top p+qA^\top(\alpha-\beta)\ge\beta. \tag{2}
$$

Indeed, impose $-M_qw>0$ and $w_j+qd_j-qd_i>0$ for all $i,j$, with $w\ge0$. The diagonal comparisons force $w>0$. The theorem of alternatives for strict homogeneous inequalities gives nonnegative multipliers $p$ and $\gamma_{ij}$, not all zero, whose combined row is nonpositive. Taking the row and column sums $\alpha,\beta$ of $\gamma$ gives (2). Conversely every such pair of marginals of equal mass has a nonnegative coupling. Each unit of $\gamma_{ij}$ supplies the column vector $q(A_{i*}-A_{j*})^\top-e_j$. Its scalar product with a weight in (1) is strictly negative. This accounts for the cost at column $j$.

A smallest degree-window failure is **strongly connected and has no proper nontrivial module**. For the first assertion, restrict to a sink component. Its outgoing degrees and forward distances stay the same, and the parent can only add incoming mass. For the second, write the graph as a quotient with fibers that are singletons or the module. In fiber $i$, subtract its common external out-weight $e_i$ from the outgoing loads. The internal weights still satisfy (1), so minimality supplies an internal witness $v_i$. The disjoint-neighborhood bound there gives $w_{v_i}+q d^{\rm int}_{v_i}\le m_i$, where $m_i$ is the fiber mass. Put $R=q\max_v d_v$ on the parent. For all $i$,

$$
q e_i\le R<q e_i+w_{v_i}+q d^{\rm int}_{v_i}\le q e_i+m_i .
$$

Thus the quotient at weights $m_i$ also satisfies (1). At a quotient witness $i$, add the internal score at the chosen witness $v_i$ from that very fiber. The sum is the score in the parent by the same distance argument as in the cyclic lift.

### An example requiring both kinds of multiplier

For CE13 the integer weights in the check script sum to 5388. Its thirteen entries of $M_3w$ are

$$
(-1,-1,-2,-1,-1,-1,-1,-1,-1,-2,-1,-1,-1).
$$

Here $N^+(11)=\{1,7\}$ and $N^+(7)=\{1\}$ in zero-based indices. Hence $d_{11}-d_7=w_7$, and comparison $(11,7)$ rules out (1) for every positive weight. Those two rows survive in CE14–CE16. Lean checks the general argument in `not_degreeWindow_of_absorption`.

**A weighted failure can be transported to an out-regular support for any cutoff.** Start with a strongly connected $q$-free graph of positive out-degrees on which $M_qw<0$. Keep a principal vertex of each type. Every copy of type $i$ points to the principals of all original successors of $i$. Put $r=\max d^+(i)$ and fill the remaining $r-d^+(i)$ slots with extra copies of any one successor. Use the same initial segment of copies for every row requesting that type, creating only copies that receive an arc. The principal vertices span the base, and every extra copy receives an arc from a principal and can reach a principal. Projection proves $q$-freeness.

Initially put the weights on the principals. Distances from a copy of $i$ to a principal of a different type are exactly the base distances, by projection in one direction and lifting along principals in the other. A return to its own type takes more than $q$ steps. The outgoing and exact-layer weights at each copy are therefore the base values, and the incoming weight is at most its base value. All scores are strictly negative. Giving the extra copies sufficiently small positive weights preserves all these strict inequalities. Thus regularizing the graph while allowing arbitrary test weights cannot repair the conjecture; condition (1) links the weights to the graph.

For CE13 this gives a strongly connected 30-vertex, 7-out-regular, 3-free example where the two pure alternatives both fail. Choose the least successor at each type and number vertices by type, principal first. The type sizes are $(3,7,3,7,2,1,1,1,1,1,1,1,1)$.

All-ones weights satisfy (1). Instead give every vertex weight one and add 1000 times its CE13 weight to each principal. Then $\max_i(M_3w)_i=-993$. The first weight rules out using only degree comparisons in (2), and the second rules out using only vertex scores. Together the following multipliers work:

$$
p=e_0+e_3+e_{13}+e_{25},\qquad \alpha=e_{25},\qquad \beta=e_{24}.
$$

The exact slack in (2) is $2e_{11}+2e_{12}+e_{20}+e_{21}+e_{22}+e_{26}+e_{28}$. At least one of those four roots therefore has **positive** score at every weight in the window.

## A translated potential that adds under substitution

Write $S=A-A^\top$, $h=Sw$, $m=\sum w_i$ and $\Delta=w^\top(B_2-A)w$. Normalization is optional. Define

$$
\psi_b(t)=\max_{|u|\le b}(ut-u^2/2),\qquad
R(D,w,t)=\Delta+\sum_i\psi_{w_i}(h_i+t)-\psi_m(t).
$$

The maximizer is $\max(-b,\min(b,t))$. The original absolute-value potential fails to add even on the transitive tournament with three unit weights. Its value is 1. The quotient edge with masses 2 and 1 has value 2, and the internal edge has value 1.

For any oriented quotient $H$ with nonempty oriented fibers $D_i$, let $m_i$ be the fiber masses, $z=(A_H-A_H^\top)m_\bullet$, and $w^i$ the internal weights. At every real offset,

$$
R(H[D_i],w,t)=R(H,m_\bullet,t)+\sum_i R(D_i,w^i,t+z_i). \tag{3}
$$

A two-step walk cannot leave and return to the same fiber because the quotient has no digons. Exact second neighbors in other fibers are precisely the base second neighbors. Thus $\Delta$ adds, and each vertex's skew score is its internal score plus $z_i$. The terms $\psi_{m_i}(t+z_i)$ cancel in (3).

**Universal Target 3 is equivalent to $R(D,w,t)\ge0$ at every offset.** One direction takes $t=0$ and uses $\psi_b(h)\le b|h|$. For the other direction replace vertex $i$ by a transitive tournament of $k$ equal-weight pieces of total mass $w_i$. Its internal quadratic contribution tends to $-w_i^2/2$. The internal skew scores are the midpoints of a uniform division of $[-w_i,w_i]$. The identity

$$
\tfrac12\int_{-b}^{b}|s+x|\,dx=b^2/2+\psi_b(s)
$$

now gives $R(D,w,0)\ge0$ in the limit. For $t>0$ adjoin a single sink of mass $t$, and for $t<0$ adjoin a source of mass $|t|$. Apply the zero-offset conclusion to the enlarged graph. The cross quadratic contribution is $-m|t|$, and $\psi_{|t|}(m)-m|t|=-\psi_m(t)$. This proves the assertion. Both constructions preserve $q$-freeness if it is imposed. By (3), a translated counterexample of least order has no proper nontrivial module.

### A tournament theorem at every weight and offset

Write $i\succ j$ if the tournament arc $i\to j$ belongs to no directed triangle. Equivalently $i\to j$ and $S_{ik}\ge S_{jk}$ for every $k$. This is a strict partial order. Its pair mass $F=\sum_{i\succ j}w_iw_j$ equals $-\Delta$, since precisely the reverse pairs of triangle arcs are exact second neighbors.

**Theorem.** If this order is built from singletons by disjoint unions and ordinal sums (a series-parallel poset), then $R(D,w,t)\ge0$ for every $w\ge0$ and real $t$. This includes disjoint chains and overlapping comparisons such as diamonds. Its poset components need not be tournament modules.

For the induction on a block $C$, allow any external drift $z_i$ with $z_i\ge z_j$ whenever $i\succ j$. Write $b=w(C)$, let $\bar z$ be its weighted mean, and let $S_C$ be the restricted skew matrix. Zero-mass blocks contribute zero. Prove

$$
\sum_{i\in C}\psi_{w_i}((S_Cw)_i+z_i)
\ge \sum_{i,j\in C:\,i\succ j} w_iw_j+\psi_b(\bar z).
$$

It is equality at a singleton. On a disjoint union, the skew contribution from outside each child is monotone along its comparable pairs by row dominance. The weighted mean of the effective child drifts is $\bar z$ by skew symmetry. Pool the child bounds with $\sum_\ell\psi_{b_\ell}(x_\ell)\ge\psi_b(\sum b_\ell x_\ell/b)$. To verify this, use $u_\ell=b_\ell u/b$ in the child maximizations, so $\sum u_\ell^2\le u^2$.

On an ordinal sum, list the children from top to bottom and lay their masses on successive intervals of $[0,b]$. All cross arcs go forward. The mean drift $\zeta(s)$ of the original $z_i$ on these intervals is nonincreasing. The mean of $b-2s$ on each interval is that child's skew from the other children. Apply the integral identity on each interval after using the child bounds. It suffices that

$$
\int_0^b |b-2s+\zeta(s)|\,ds
\ge \int_0^b |b-2s+\bar z|\,ds .
$$

Use the subgradient $\operatorname{sign}(b-2s+\bar z)$ on the right. Its integral against $\zeta(s)-\bar z$ is nonnegative because both the sign and $\zeta$ are nonincreasing (integrate the product of their pairwise differences). The difference of the squared-mass terms from the integral identity is $\sum_{\ell<k}b_\ell b_k$, exactly the mass of the new comparisons. Taking $z_i=t$ finishes the proof.

The tournament with row masks $[18,28,1,21,4]$ is already beyond this induction. Its only comparisons are $1\succ4,\ 3\succ4,\ 3\succ2$, forming an induced four-element $N$. The poset cut theorem of Linial and Shoshani concerns divergence inside the partial order. The scores here include every tournament arc. [Every Poset has a Large Cut](https://arxiv.org/abs/2507.12077)

## Checks and remaining premise

Run `python checkpoints/direct_capstone/check_neighborhood_weights.py`. The LP solutions are checked as integer column inequalities. The controls include tight circulants, regular tournaments, two directed squares sharing a vertex (Eulerian with unequal degrees), and a 28-vertex 3-free 8-out-regular blowup with in-degrees 6, 8 and 10. The offset test minimizes over each quadratic piece, including its interior stationary point. It uses one asymmetric weight on each of the 1,024 labelled five-vertex tournaments. The fractional matrix $A_4$ falls outside the binary exact-distance hypotheses.

For full $\mathrm{CH}(3)$ it suffices to construct (2) on every strongly connected prime 3-free base. The 30-vertex certificate selects four roots and pays for one row comparison. The open step is to select those multipliers on an arbitrary base. The translated quadratic theorem proves a separate case of Target 3 and does not supply this selection.
