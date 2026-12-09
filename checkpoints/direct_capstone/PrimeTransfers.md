# What the transfers do

Let $K_i=B^+_{\le q-1}(i)\cup N^-(i)$ on a $q$-free graph, so $M_{ij}=\mathbf1_{j\in K_i}-q A_{ij}$. The degree-window certificate has $p,\alpha,\beta\ge0$, $\sum\alpha=\sum\beta$, $\sum(p+\beta)>0$, and slack $M^\top p+qA^\top(\alpha-\beta)-\beta\ge0$ at each head.

Lean's `MarkedWindowBounds` represents integer root multiplicities by repeated labels and the two transfer marginals by a list of donor/receiver pairs. `neighborhood_row_of_markedWindowBounds` checks the dot-product argument, including the pure-transfer case. `literal_CH_of_markedWindowBounds` connects a universal supply of these certificates to literal CH.

## A cycle with one detour

Take a directed $(q+1)$-cycle $C$, a cycle arc $u\to s$, and a detour $u\to v\to s$. Give unit root mass to $C$, put $\alpha=e_u$, $\beta=e_v$, and form $C'$ by replacing $u$ with $v$. The exact head test is

$$
q\,|N^-(j)\cap C'|+\mathbf1_{j=v}\ \le\ |\{i\in C:j\in K_i\}|.
$$

The roots providing coverage remain on the original cycle. Only their outgoing penalty changes. The right side is at most $q+1$, so for $q\ge2$ the successor sets of the replacement tails must be disjoint. Each head they hit needs coverage from at least $q$ original roots, and the replacement vertex costs one more unit. For a plain cycle use $C'=C$ and omit that unit. Nonnegative combinations of the resulting columns can pass the test even if each marking alone leaves a deficit.

In the 30-vertex regular lift the cycle is $0\to25\to3\to13\to0$ and the detour is $25\to24\to3$. The three deficits at $24,26,28$ are each $-2$. Moving the penalty releases three units at each, spends three at each of $7,8,9$ and spends one at $24$.

Varying the extra successors in the CE13 lift gives 64 labelled, strongly connected, 3-free, 7-out-regular graphs, 57 prime. All 64 pass the single-detour test. All require both a nonzero root vector and a nonzero transfer. For each lift the lifted CE13 prices give $Mw<0$ at every vertex. Equal row degrees make the sum of a transfer-only certificate's column slacks equal to $-\sum\beta$. At seed zero the prime graph has 41 vertices. Its cycle is $0\to31\to3\to15\to0$ and its detour is $31\to29\to3$. The maximum root score at the counterexample prices is $-985$. The script prints every nonzero slack.

On a tight regular circulant $C_{qr+1}(1,\ldots,r)$, each $M$ row sums to zero. Summing the full dual over heads forces $\beta=0$. A single integral cycle with disjoint successor sets would require at least $(q+1)r$ vertices. Averaging all translates of one $(q+1)$-cycle gives constant root mass and zero slack. This explains why the mixtures in the search are needed.

## Exact Hall criterion for all principal lifts

A principal lift has a distinguished copy of every base vertex. Every copy of $i$ points to each principal of type $j\in N^+(i)$; any other arcs must also project to base arcs. Fix a valid base certificate and place its three measures on the principals. Let $t_i=p_i-\alpha_i+\beta_i$. The same measures work on **every** principal lift if and only if, for each type $j$ and each nonempty $S\subseteq N^-(j)$,

$$
q\sum_{i\in S} t_i
\ \le\ p\left(N^+(j)\ \cup\ \bigcup_{i\in S}\{r:\operatorname{dist}(r,i)\le q-2\}\right).
$$

The distance bound includes zero. At principal heads the lifted slack is exactly the base slack, by projection and by following walks through principals. At a new head of type $j$, let $S$ be its set of incoming principal types. Each root on the right contributes coverage, by an incoming arc from the head or by a short walk through the indicated principal. The outgoing penalty is the left side, and the new head has zero $\beta$ cost. An empty $S$ needs no condition. For necessity, add just one extra copy of $j$, give it precisely $S$ as incoming principal types, and point it to the mandated successor principals. On a shortest path to the extra copy all earlier vertices are principal. Its coverage is exactly the displayed union.

It suffices to check subsets of positive $t_i$. Equivalently use one bipartite flow for each type $j$. Predecessor $i$ requires $q(t_i)_+$ units; root $r$ supplies up to $p_r$, and is eligible exactly when $j\to r$ or $\operatorname{dist}(r,i)\le q-2$. Root capacity is renewed at each head type. On any sinkless graph a transfer-only certificate cannot survive all principal lifts: all singleton inequalities would force $t_i\le0$ and $\sum_i t_i=0$, hence $\alpha=\beta$, contradicting the base charge.

For CE13 take $C=(0,8,1,3)$ and the detour $8\to7\to1$. Its positive penalty tails are $0,7,1,3$. Their successor sets partition all 13 types. For every type, the unique such tail is covered by at least three eligible roots in the Hall test. This proves the detour works for **every choice of additional copies and every permitted wiring**, without assumptions on their degrees. At the principal of type 7 the separate base check pays the additional unit. The 64 regular examples above test this theorem. All original 1,440 graphs also admit certificates satisfying all Hall cuts with $\alpha=\beta=0$, verified with integer witnesses.

## Where the square search fails, and a longer marking that works

Keep cutoff **three** and subdivide the CE13 cycle arc $1\to3$ by vertex 13. The resulting CE14 has girth five. Its positive integer prices in the script give $M_3w=-240\,\mathbf1$. Its seed-zero regular lift is prime, has 49 vertices, outdegree seven and no directed cycle of length four or less. At the lifted prices every root row is at most $-239985$; the all-ones price excludes pure transfers by summing columns. Consequently **no combination of the original square markings, nonedge root pairs and single absorptions can work**: squares are absent, absorption contradicts equal outdegrees and all remaining generators are root-only. Nevertheless the five-cycle $(0,31,3,41,15)$ with the detour $31\to29\to3$ has nonnegative slack at every head.

**Subdivision lemma at cutoff three.** Use a simple marked cycle $C$ of length at least four with one detour $u\to v\to s$, $v\notin C$. Suppose the replacement tails $C'$ have disjoint successor sets, every proxy arc $t\to j$ has at least three eligible roots $i\in C$ with $i=t$, $i\to t$ or $j\to i$, and the base certificate pays the extra unit at $v$. Subdivide a cycle edge $x\to y$ with both $x,y\in C\cap C'$ by $z$. Add $z$ as both root and penalty tail. These same hypotheses hold after the subdivision.

Indeed disjointness is preserved: $x$ now hits $z$, and $z$ alone hits $y$. For $x\to z$ the three eligible roots are $x$, its cycle predecessor, and $y$. For $z\to y$ use $z$, $x$, and the cycle successor of $y$. For every other proxy arc $t\to j$, the old eligibility test can lose $x\to y$ only when $t=y$ or $j=x$. In the former case replace eligible root $x$ by $z$; in the latter replace $y$ by $z$. Both cases cannot coincide since $y\to x$ would be a digon. The receiver $v$ is distinct from $x,y,z$. If an old root loses coverage of $v$ through the subdivided edge, it was $x$ reaching $v$ through $y$. The new root $z$ reaches $v$ through $y$ instead. Its extra unit therefore stays paid. The Hall criterion now covers all principal lifts of the new graph.

Iterate along the subdivided edge of CE13. Deleting $1\to3$ entirely leaves the topological order $(3,10,6,2,5,0,12,4,8,9,11,7,1)$, so every cycle used that edge. Each subdivision raises the girth by one and the longer marking survives at cutoff three. The existence of a suitable marking or mixture on an arbitrary prime base remains open.

## Audit of the original seed 2179

Each cutoff has 480 graphs. All **1,440** have root-only certificates. The original LP minimizes root mass whenever the uniform-root shortcut fails, so its returned transfers frequently describe another possible proof. Every positive result below is checked as an integer column inequality, and failed generator families are checked using a strict separating price.

| Cutoff | Prime | LP returned roots only | LP returned transfers only | LP returned both | Absorption alone available | Other transfer-only available |
|---:|---:|---:|---:|---:|---:|---:|
| 3 | 405 | 0 | 470 | 10 | 467 | 3 |
| 4 | 340 | 0 | 474 | 6 | 472 | 2 |
| 5 | 338 | 62 | 415 | 3 | 414 | 1 |

One absorption uses $u\to v$ and $N^+(v)\subseteq N^+(u)$. Its $p=0,\alpha=e_u,\beta=e_v$ works at every cutoff. Nontrivial joint absorptions occur too. At cutoff three, zero-based graph 279 has row masks $(6,20,8,16,32,197,138,3)$. Taking $\alpha=e_5+e_6,\ \beta=e_2+e_7$ gives slack $2e_2+3e_6+5e_7$, although no single absorption exists.

The next table records the **first** successful construction in this order. Mixtures are nonnegative. The diagonal step adds equal-root pairs across nonedges of the enumerated cycles; the last step allows every nonedge. Counts describe labelled instances.

| Cutoff | Plain cycle | One detour | Mix plain cycles | Mix cycles and detours | Add diagonals | Single absorption | Add all nonedges |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 | 394 | 63 | 8 | 7 | 4 | 1 | 3 |
| 4 | 437 | 34 | 1 | 3 | 3 | 1 | 1 |
| 5 | 440 | 31 | 0 | 1 | 8 | 0 | 0 |

The prime eight-vertex 3-free base with masks $(44,1,24,176,130,208,6,66)$ uses a mixture of plain cycles. CE13–CE16 admit absorption directly. The separate triangle-containing A8 and fractional $A_4$ are outside the hypotheses of this dual. Run `python checkpoints/direct_capstone/check_prime_transfers.py --details` for every original LP's labelled $p,\alpha,\beta$.

## Composing actual certificates under substitution

For a $q$-free quotient and $q$-free fibers, the parent neighborhood row is its internal row plus the quotient row at the fiber masses. A short walk cannot leave a fiber and return. Denote the quotient certificate by $(P,U,V)$, and inside each fiber use a certificate $(p^i,\alpha^i,\beta^i)$ normalized by $\sum p^i=1$ where $P_i>0$. A transfer-only certificate in any fiber already extends by zero to the parent, since its equal transfer totals cancel outside that fiber.

Where $V_i>0$ use an ordinary one-sided certificate $b^i$ in that fiber, with $b^i+qA_i^\top b^i\le1$ and $\sum b^i=1$. Take any probability $a^i$ where $U_i>0$. Set

$$
p_{ix}=P_i p^i_x,\quad
\alpha_{ix}=P_i\alpha^i_x+U_i a^i_x,\quad
\beta_{ix}=P_i\beta^i_x+V_i b^i_x.
$$

Omit zero-coefficient terms. At head $x$ in fiber $i$ the parent slack is exactly

$$
L_H(i)+P_iL_i(x)+qU_i(A_i^\top a^i)_x+
V_i(1-b^i_x-q(A_i^\top b^i)_x).
$$

All four terms are nonnegative. This gives the actual multipliers on the substituted graph, including which measure pays the incoming transfer. For Target 2, the quadratic surplus alone adds under substitution and balance descends to the quotient and each positive fiber. For the resulting implication from balanced fibers to a vertex inequality with imbalanced quotient, see [the root-weight identity](SquareRoots.md#from-quadratic-inequalities-in-the-fibers-to-a-vertex-inequality-in-the-parent).
