# Local averages of shifted rows

Let $D$ have adjacency $A$, write $H=I+qA-J$, and allow row $i$ to choose any vertex reachable from $i$ in at most $q-2$ steps, including $i$ itself. The open test in [SelectorRadius.lean](DirectCH/SelectorRadius.lean) is

$$
  \sum_i\min_{j:\,\operatorname{dist}(i,j)\le q-2}(HG)_{ji}\le0
  \quad\text{for every entrywise nonnegative Gram matrix }G.
$$

A proof on all strongly connected maximal $q$-free graphs at $q\ge3$ suffices for literal CH by `literal_CH_of_radius_test`. At a first shifted failure pick $w>0$ with $Hw>0$. For $G=ww^\top$, every allowed entry $(HG)_{ji}=w_i(Hw)_j$ is strictly positive. The closure question for the vector test remains open. It could fail on a graph with no scalar violation.

## One stochastic matrix

[Selector.lean](DirectCH/Selector.lean) calls a row-stochastic $B$ a `SelectorBound` when $\langle BH,G\rangle\le0$ for all these $G$. Equivalently, one seeks a positive semidefinite plus nonnegative decomposition of $-\operatorname{sym}(BH)$, where $\operatorname{sym}(M)=(M+M^\top)/2$. The Lean definition uses the Gram test directly. The support restriction on $B$ is separate. `SelectorRadius` imposes the distance bound above and `SelectorLocal` permits the current vertex or one successor.

[SelectorDual.lean](DirectCH/SelectorDual.lean) proves exact equivalence between the minimum test and existence of one such $B$, for any family of allowed choices containing the diagonal. In Lean, `SelectorTest` is stated with an arbitrary common lower bound for the costs in each row. A finite nonnegative combination of Gram tests is again a Gram test, by concatenating coordinates scaled by the square roots of the coefficients. Choose a minimizing function for that test. Finite minimax and compactness of the simplex on choice functions then give one mixture working on every test. Its one-row marginals form $B$. Conversely, averaging each row against $B$ dominates the minimum.

## Repeated choices at cutoff three

Suppose every nonempty outgoing neighborhood has a sink in its induced subgraph. Choose one such successor $f(i)$, taking $f(i)=i$ at a vertex without exits. Then $O_{f(i)}\subseteq Z_i$, where $O_i,I_i,Z_i$ are successors, predecessors and nonneighbors distinct from $i$. A transitive triple would violate the local sink condition and a return edge would give a short cycle.

[SelectorFibers.lean](DirectCH/SelectorFibers.lean) proves `selector_of_local_sinks`. No bound on the size of a fiber of $f$ is needed. More generally `SelectorFiber.test` uses only $O_{f(i)}\subseteq Z_i$. It permits row $i$ to use $i$, $f(i)$, or a successor choosing the same $f(i)$.

Write $G_{ij}=\langle v_i,v_j\rangle$. For a fixed $i$ put $x_j=G_{ij}$, $h_j=(Hx)_j$, and let $z_i$ be a lower bound for the allowed $h_j$. Put
$$
 P_i=\{j:f(j)=f(i)\},\quad U_i=P_i\cap O_i,\quad e_i=x(Z_i\setminus O_{f(i)}).
$$
If $U_i$ is nonempty, orientation gives a $u\in U_i$ with $x_u+2x(O_u\cap U_i)\le x(U_i)$ by weighted averaging. The portion of $O_u$ outside $O_i$ lies in $Z_i\setminus O_{f(i)}$ by three-freeness and the common choice. Consequently $z_i\le h_i-\tfrac32x(U_i)+3e_i$. This also holds for empty $U_i$.

Take $4/3$ times the self bound, $2/3$ times that last bound and one copy of $z_i\le h_{f(i)}$. Every nonneighbor in $P_i$ is charged by $e_i$. This gives
$$
 6z_i+x_i+x(P_i)+x(U_i)
 \le 2x_{f(i)}+6(x(O_i)-x(I_i))+x(P_i\cap I_i).
$$
Sum in $i$. Symmetry cancels the two directed imbalances. The rest is paid exactly by the sum of squares
$$
 \sum_y\left\|v_y-\sum_{i:f(i)=y}v_i\right\|^2
 =\sum_i G_{ii}+\sum_i\sum_{j\in P_i}G_{ij}-2\sum_iG_{i,f(i)}\ge0.
$$

## All cutoffs

[SelectorPacking.lean](DirectCH/SelectorPacking.lean) proves a matrix construction. On an oriented graph put $E=J-I-A-A^\top$. If $P\ge0$ has every row and column sum $q-2$ and $PA\le E$ entrywise, take
$$
 B=\frac{2I+P}{q},\qquad
 -q\operatorname{sym}(BH)=(q-2)I-\operatorname{sym}P+q\operatorname{sym}(E-PA).
$$
The first difference is positive semidefinite by averaging squared differences and the other term is nonnegative and supported on nonedges. Thus even signs on arcs are unrestricted.

The construction applies whenever $q-2$ permutations give rows with pairwise disjoint target sets inside each pivot's nonneighbors. For every interval circulant $C_n(1,\ldots,r)$ with $n\ge qr+1$, use the translations $i\mapsto i+ar$ for $1\le a\le q-2$. Each is reached in at most $q-2$ steps. This uses only the middle intervals. The separate packing of $q$ outgoing rows in [the scalar argument](NonedgeEnergy.md) is unnecessary here.

[SelectorSix.lean](DirectCH/SelectorSix.lean) proves that the one-step version fails even on the directed six-cycle at five. The exact integral Gram matrix is circulant with first row $(14,6,8,0,8,6)$. At each $i$ the scores for the current vertex and the successor are $2$ and $4$. The permitted three-step selector works on this same graph. This refutes only the one-step restriction.

## Substitution and partial joins

`SelectorBlocks.full_radius` preserves the radius under complete joins between nonempty classes prescribed by a quotient. Use the inner selector in a diagonal block. In a crossing block use a probability on the target class that averages the internal shifted cost to at most zero for every nonnegative scalar price. Such a probability follows by minimax from the inner selector. A positive-length quotient walk lifts without extra steps.

[SelectorBlocks.lean](DirectCH/SelectorBlocks.lean) also proves `partial_targets` for local selectors. Write $A^0$ for the outer selector and $B_i$ for the inner ones. A source $x$ in class $i$ can see a different subset of class $j$ from the other sources in $i$. Only crossing blocks with $A^0_{ij}>0$ require a nonempty target set with its own induced selector. For an omitted target $y$ in such a block it suffices that
$$
 (q-1)A^0_{ij}\le q A^0_{ii}
   \sum_{z\in i:\ z\not\to y} B_i(x,z).
$$
Indeed the missing arcs reduce the costs at those internal choices of $z$. Using the source alone gives the simpler test $(q-1)A^0_{ij}\le q A^0_{ii}B_i(x,x)$. For a common target set per source class one may use $(q-1)A^0_{ij}\le q A^0_{ii}$. The general `combine_bound` counts savings from every class, and the output diagonal in `partial_targets` is exactly $A^0_{ii}B_i(x,x)$.

## An exact test outside the local sink theorem

The only outgoing neighborhood without a sink in the [27-vertex prime example](NonedgeSPN.md) is the one at vertex 23, using zero-based indices. [check_selector27.py](check_selector27.py) gives a local matrix $B$ with denominator $10\,000$ and verifies
$$
 -10\,000(BH+H^\top B^\top)=M+N
$$
by integer arithmetic. The matrix $M$ is positive definite by its leading principal minors, and $N$ is nonnegative and supported on eight unordered nonedges. This calculation is separate from the Lean proofs. It demonstrates that the failure of the local sink hypothesis on this graph can be repaired.
