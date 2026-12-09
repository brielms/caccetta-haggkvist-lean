# The translated inequality beyond the four-element N

Use $S=A-A^\top$, $h=Sw$, $m=\sum w_i$, $\Delta=w^\top(B_2-A)w$, and $\psi_b(s)=\max_{|u|\le b}(us-u^2/2)$. Write $R=\Delta+\sum_i\psi_{w_i}(h_i+t)-\psi_m(t)$. In a tournament, $\Delta$ is minus the total pair mass of arcs belonging to no directed triangle. Their reverse is precisely the missing exact second-neighbor relation on an adjacent pair.

**Theorem.** If deleting one vertex of a tournament leaves a transitive tournament, then $R(T,w,t)\ge0$ for every nonnegative $w$ and real $t$. The five-vertex tournament with masks $(18,28,1,21,4)$ is included. Delete vertex 0 and take the order $(1,3,4,2)$. The incidences with vertex 0 alternate. The result also holds for iterated substitutions of these tournaments and any other graphs satisfying the translated inequality.

## Proof

Let the deleted vertex (the pivot) have mass $a$. Lay out the remaining vertices as consecutive intervals of their respective weights on $[0,b]$, in forward tournament order. Write $g(s)=+1$ on vertices beating the pivot and $-1$ on those losing to it. Let $P$ be the length of the plus set and

$$
I=\int_{s<u}\mathbf1_{\{g(s)=-1,\ g(u)=+1\}}\,ds\,du.
$$

Temporarily remove the leading plus run and the trailing minus run. They are respectively a transitive source block and a transitive sink block. They can be restored by the [all-offset substitution identity](NeighborhoodWeights.md#a-translated-potential-that-adds-under-substitution), with transitive quotient. The transitive tournament has $R=0$ at every offset by the interval integral below. Empty blocks are omitted. Zero weights may first be removed; restoring them can only add exact second neighbors between positive vertices.

In the remaining word no pivot arc is triangle-free. A forward arc on the line belongs to a triangle exactly when its two types make an inversion counted by $I$. On each line interval use $\frac12\int_{-c}^{c}|z+x|\,dx=\psi_c(z)+c^2/2$. Its squared-mass term cancels the diagonal term in the total mass of forward arcs. Hence the required expression is exactly

$$
E(g)=\int_0^b |b-2s+t+a g(s)|\,ds
+\psi_a(t+b-2P)-\psi_{a+b}(t)-b^2/2+I .
$$

Keep $a,b,P,t$ fixed. Since $I=\int_{\{g=+\}} s\,ds-P^2/2$, minimizing $E$ amounts to assigning the plus set, of prescribed length $P$, to the smallest values of

$$
c(s)=s+2\,\operatorname{clip}(b-2s+t,-a,a).
$$

The successive slopes of $c$ are $1,-3,1$, with empty segments allowed. Its sublevel set is a prefix together with at most one later interval. This rearrangement may split original vertex intervals; the identity applies to intervals of arbitrary mass. The minimizing sign word therefore has the form $+,-,+,-$, allowing empty runs. In its tournament the first and last runs are source and sink blocks. The middle two runs and the pivot are a directed triangle of transitive blocks when all are present; if a run is missing the middle is transitive. A directed triangle has $\Delta=0$, and $\sum_i\psi_{w_i}(h_i+t)\ge\psi_m(t)$ by taking $u_i=w_i u/m$ in the defining maxima. Substitution proves $R\ge0$ for the rearranged tournament.

Rearrangement may create free pivot arcs. Their total mass is *subtracted* in the new $R$, whereas $E$ omits them throughout. Consequently the original $R=E(g)\ge E(g_{\min})\ge R(T_{\min},w_{\min},t)\ge0$. This order of the inequalities is important.

## Oriented graphs

**Every transitively closed poset digraph satisfies the translated inequality.** For unit weights, Linial and Shoshani prove that an ideal/filter cut contains at least half of all poset arcs. It has no backwards arcs. Its size is bounded by the sum of the positive out-minus-in divergences, which is half their absolute sum. This proves Target 3 since $B_2=0$. Replace a vertex by an antichain of twins for integer weights, then use scaling and continuity. Poset digraphs remain transitively closed under substitution by chains and adjoining a source or sink. The [blowup and offset argument](NeighborhoodWeights.md#a-translated-potential-that-adds-under-substitution) therefore proves $R\ge0$ at every offset in this class. [Linial and Shoshani, Every Poset has a Large Cut](https://arxiv.org/abs/2507.12077)

**A deletion criterion extends either theorem to further oriented graphs.** Let $D$ be a spanning subgraph of an oriented graph $T$, and put $F=A_T-A_D$. If every old exact second-neighbor pair stays at distance two and every deleted arc has a surviving two-step path, then $R(D,w,t)\ge R(T,w,t)$ for all $w,t$. Indeed $B_2(D)-B_2(T)\ge F$ entrywise. Thus $\Delta_D-\Delta_T\ge2w^\top Fw$. The change in the sum of the $\psi$ terms costs at most $\sum_i w_i|((F-F^\top)w)_i|\le 2w^\top Fw$, since $\psi_{w_i}$ is $w_i$-Lipschitz. In particular every DAG in which every reachable pair has distance at most two satisfies $R\ge0$, by using its transitive closure as $T$. This includes DAGs with arbitrary branching and with negative $\Delta$.

## More than one pivot can be reduced to a bounded weighted problem

**Theorem.** Suppose deleting $k$ vertices leaves a transitive tournament. At any given weights and offset, there is a graph of the same kind, at the same offset and with the same total mass, having no greater $R$ and at most $k+L(L+2k+1)$ vertices. Use $L=2^k$ in tournaments and $L=3^k$ in oriented graphs allowing missing edges to the pivots. Thus the two-pivot tournament case at all orders reduces to weighted tournaments on at most **38 vertices**. One pivot with arbitrary missing edges to the chain reduces to at most **19 vertices**.

For two pivots the single-pivot inversion argument cannot simply be added twice. An earlier $(-,-)$ and a later $(+,+)$ supply two witnesses for the same second neighbor. Instead keep the union indicator. For chain types $g,h\in\{-1,0,1\}^k$ put $J(g,h)=1$ if some coordinate is negative in $g$ and positive in $h$, and zero otherwise. The reversed ordered pair at $s<u$ is an exact second neighbor precisely when $J(g(s),g(u))=1$. This counts the shared witness correctly for any number of pivots.

As in the one-pivot proof expand the chain vertices to intervals. A vertex of type $g$ contributes the integrand $|b-2s+t+H_g|$ with $H_g=\sum_a g_a w_a$ over the pivot masses. Within-chain contributions outside this integral consist of the constant $-b^2/2$ and the pair integral of $J$. The pivot scores and the pivot-to-pivot distance-two relations are determined by the masses and presence of types, regardless of their order.

Cut the line at the kinks $(b+t+H_g)/2$ that fall inside it. Also cut at the first position of a minus and the end of the last plus interval for each pivot coordinate, whenever these exist. This gives at most $L+2k+1$ cells. In a cell the integrand for each type is affine. Preserve the mass of every type in that cell. Its order-dependent integral is a linear combination of the masses of ordered pairs of types: position is the left endpoint of the cell plus the mass of all earlier points. The same description applies to the integral of $J$. Contributions involving two different cells stay fixed.

Choose one point independently and uniformly from each type present in a cell. Order whole contiguous blocks of those types by the positions of the sampled points. For distinct $g,h$, the expected mass of ordered $(g,h)$ pairs after this replacement equals its original value, since their block masses multiply the probability of sampling the points in that order. Same-type ordered mass is always half the square of that type's mass. Some block order therefore gives no increase in the sum of the affine cost and the union inversion cost.

It remains to check exact second neighbors between chain vertices and pivots. Via a chain intermediary, a pivot can reach a chain vertex in two steps only through an earlier minus of that coordinate; the reverse route needs a later plus. If such a witness was absent for a given type in the cell, the cuts ensure a reordering cannot introduce one. Witnesses via another pivot depend only on type. Thus these contributions can only decrease. Coalesce each resulting contiguous block to one weighted vertex using the zero translated potential of a transitive fiber. This proves the bound, including the ternary case.

For fixed cell masses one can choose the block order by subset dynamic programming. If type $h$ is appended after $g$, its pair cost per unit product of mass is $J(g,h)$ plus the slope of $h$'s affine integrand. The remaining two-pivot problem concerns the continuous weights on the bounded graphs; the reduction does not establish their positivity. Positivity for all tournaments and for general oriented graphs remains open. A proof would imply Target 2 in the corresponding class at balanced weights by setting $t=0$.

## Target 2 on all tournaments and a routing test on oriented graphs

In fact **every tournament satisfies Target 2 with equality for every Fisher lottery**, independently of the translated conjecture. Restrict to positive support and let $w$ be balanced there. For a Fisher lottery this follows from skew symmetry and the coordinatewise Fisher inequality. Both incoming and outgoing weights at $i$ are $(m-w_i)/2$. If $i\to j$ lies in no triangle, then $N^+(i)$ contains $\{j\}\cup N^+(j)$. This would give $(w_j-w_i)/2=d_i-d_j\ge w_j$, impossible. Every reverse arc between positive vertices is already an exact second neighbor, which proves equality. Extra zero-weight vertices cannot create any further weighted second-neighbor pairs in a tournament.

In a general oriented graph, call an arc free if it lies in no directed triangle. Each such $i\to j$ gives a demand $w_iw_j$; each ordered nonadjacent pair $(a,b)$ at distance two supplies capacity $w_a w_b$. The difference of total capacity and total demand is exactly $\Delta$. Allow a demand to use a pair if its arc is a leg of a two-step path from $a$ to $b$. Define

$$
u_{ij}=w(N^+(j)\setminus N^+(i)),\qquad v_{ij}=w(N^-(i)\setminus N^-(j)).
$$

At balanced weights $u_{ij}+v_{ij}\ge w_i+w_j$: compare the two outgoing neighborhoods, then the two incoming neighborhoods and use $d_i=e_i,d_j=e_j$. The differences counted by $u,v$ are precisely the corresponding nonadjacent endpoint choices, since the arc is free. Split each demand proportionally among its choices, in proportion to the weight of the third vertex. This pays Target 2 whenever each distance-two nonedge $(a,b)$ has load ratio at most one, where its ratio is

$$
\sum_{a\to j\to b}\left(
\mathbf1_{a\to j\ {\rm free}}\frac{w_j}{u_{aj}+v_{aj}}
+\mathbf1_{j\to b\ {\rm free}}\frac{w_j}{u_{jb}+v_{jb}}\right).
$$

Omit terms with inactive indicators. For unit weights on Eulerian graphs, at most two free-leg incidences per nonedge pair suffice, because each active denominator is at least two. A more flexible sufficient test is the ordinary capacitated Hall condition on this demand/supply graph.

For example take $a\to x_i\to b\to y_i\to a$ for $i$ modulo $r$, $r\ge2$, with only those arcs and unit weights. Proportional splitting charges $(a,b)$ by $2r/(r+1)>1$. Reassign the four arcs in that displayed order respectively to $(y_i,x_i),(x_i,y_i),(x_{i+1},y_i),(y_i,x_{i+1})$. All $4r$ charges now use distinct pairs. This repairs the failure caused by repeated witnesses for the same nonedge. A general routing theorem on prime balanced supports remains open.
