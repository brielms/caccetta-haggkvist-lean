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

For a feedback set of two pivots, the within-line inversion mass is the union of the two coordinate inversion sets. Their intersection is the mass of pairs with an earlier $(-,-)$ and a later $(+,+)$. That ordering term is the first obstruction to the one-pivot rearrangement with a linear cost. The all-tournament and general oriented-graph inequalities remain open here. A proof of either would imply Target 2 in its respective class at balanced weights by setting $t=0$.
