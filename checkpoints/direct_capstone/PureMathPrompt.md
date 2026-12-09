# Research prompt for the outside mathematician

Prove full $\mathrm{CH}(3)$ for every positive outdegree, then pursue all cutoffs. For cutoff $q$, the statement is that a finite nonempty digraph with no directed cycle of lengths $1,\ldots,q$ and minimum outdegree $r\ge1$ has at least $qr+1$ vertices. Seek the exact bound. Give an unconditional proof or a sharper structural lemma, with its hypotheses, proof, tight cases and a precise surviving obstacle. If a proposed certificate fails, identify the offending heads, change the certificate, and retest it.

The reference commit is **12f39fc** on **verify/direct-ch-capstone**. Its tip already contains the degree-window and translated-potential results introduced earlier. The links below identify the baseline and the subsequent work. Vertices index rows, $A_{ij}=1$ means $i\to j$, $B_k$ indicates shortest distance exactly $k$, and $w\ge0$ denotes vertex mass. A module has identical incidences from all its vertices to each external vertex in both directions.

## Repaired Target 1 and the dual to construct

Put $d=Aw$, $M_q=B_2+\cdots+B_{q-1}+A^\top-(q-1)A$. On $q$-free graphs prove that some vertex has $(M_q w)_i\ge0$ for positive prices **in the degree window**

$$ q\max_i d_i < \min_j(w_j+qd_j). $$

All-ones prices on an out-regular graph lie in this window. Conversely a strict window failure can be rationalized and scaled to positive integers. Use fibers of size $w_i$ with cyclic steps $1,\ldots,r-d_i$, $r=\max d_i$. The window ensures $q(r-d_i)<w_i$. Every fiber root has the same vertex score as its base type, and the lift has degree $r$. Thus this is equivalent to the out-regular vertex-sum target. On a $q$-free graph the positive-distance ball through $q-1$ and the incoming neighborhood are disjoint and omit the root, so the target implies full CH at that cutoff.

Construct on each strongly connected prime $q$-free base

$$
p,\alpha,\beta\ge0,\quad \sum\alpha=\sum\beta,\quad\sum(p+\beta)>0,\qquad
M_q^\top p+qA^\top(\alpha-\beta)\ge\beta .
$$

This is exactly the alternative to a strict window failure. For unrestricted prices the vertex-sum claim is false. CE13 at $q=3$ has row masks $(7056,8,7088,1125,2818,7057,4916,2,2690,2178,4436,130,18)$ and prices $(105,1219,206,1390,370,282,286,137,263,95,454,96,485)$ with all scores negative. It also has directed absorptions ruling out every positive window. Regularizing the support alone still permits failures at other prices. [Baseline proof and counterexamples at 12f39fc](https://github.com/brielms/caccetta-haggkvist-lean/blob/12f39fc/checkpoints/direct_capstone/NeighborhoodWeights.md)

**Use the transfers geometrically.** For a $(q+1)$-cycle $C$ and a detour $u\to v\to s$ across a cycle arc $u\to s$, keep the roots on $C$ and move the outgoing penalty from $u$ to $v$. With $K_i=B^+_{\le q-1}(i)\cup N^-(i)$ and $C'=C-u+v$, test $q|N^-(j)\cap C'|+\mathbf1_{j=v}\le|\{i\in C:j\in K_i\}|$ at every head. The original 1,440 sample graphs all admit root-only proofs. The 41-vertex prime lift of CE13 provably needs roots and transfers simultaneously. Try combining marked cycles, nonedge pairs and the per-head Hall conditions. The Hall conditions characterize stability under all lifts that retain a distinguished copy of each original successor. [Certificate constructions and audit](PrimeTransfers.md)

At cutoff three the 49-vertex prime regular lift of CE14 has no square and requires mixed multipliers. A marked five-cycle pays every head, and the marking survives repeated subdivision of an unmarked cycle edge. Allow longer cycles on the original supports. An alternative literal-CH reduction completes a graph on the same vertices by adding every safe arc. On completed supports $M_q=J-I-qA$; every nonedge at cutoff three is then a square diagonal. Another proven row identity gives some arc $i\to j$ with $e_i d_j\ge d_i^2$, where $e=A^\top w$. To close this route it suffices to get $(d_j-b_i)d_j\le(d_j-d_i)^2$ on the same arc, where $b=B_2w$. [Completed supports and weighted constructions](SquareRoots.md)

## Exact translated Target 3

For an oriented graph with triangles allowed, set $h=(A-A^\top)w$, $m=\sum_iw_i$, $\Delta=w^\top(B_2-A)w$, and

$$
\psi_b(t)=\max_{|u|\le b}(ut-u^2/2),\qquad
R(D,w,t)=\Delta+\sum_i\psi_{w_i}(t+h_i)-\psi_m(t).
$$

Prove $R(D,w,t)\ge0$ at **every real offset**. Universally this is equivalent to the original absolute-value potential, by transitive blowup followed by adjoining a source or sink. For a quotient $H$ with fibers $D_i$ of masses $s_i$, $z=(A_H-A_H^\top)s$, the exact identity is

$$
R(H[D_i],w,t)=R(H,s,t)+\sum_i R(D_i,w^i,t+z_i).
$$

On a tournament $\Delta$ is minus the mass of the triangle-free arcs, whose row-domination relation is a strict poset. The baseline treats series-parallel posets. The five-vertex tournament with masks $(18,28,1,21,4)$ has an induced $N$. The subsequent one-pivot theorem proves this example and every tournament made transitive by deleting one vertex. With two pivots, the display must charge the intersection of their inversion sets: earlier type $(-,-)$ and later type $(+,+)$. Find a term that controls this intersection together with the free arcs meeting the pivots, or another proof for arbitrary tournaments. [Proof and oriented-graph extensions](TranslatedPivot.md)

The joint inversion indicator now gives a bounded reduction: for two pivots, searching all weighted tournaments on at most 38 vertices suffices for that entire class. Representative-point rounding preserves ordered-pair mass in expectation within each cell. Attack the remaining weighted inequality; finite unweighted checks do not settle it.

At balanced weights $Aw=A^\top w$, setting $t=0$ gives Target 2. For a Fisher lottery, balance holds on its positive support. On every tournament Target 2 already holds with equality: balance rules out any free arc between positive vertices. For general oriented graphs the remaining demand is free-arc mass, and the supply is mass of nonadjacent ordered pairs at distance two. Test the capacitated routing formulation in [TranslatedPivot.md](TranslatedPivot.md), which permits shared witnesses to be reassigned. The quadratic surplus adds under substitution, and balance descends to quotient and fibers. For Target 1 the root rows add at each vertex, but actual transfer measures also incur the charge at the replacement head. The certificate composition in [PrimeTransfers.md](PrimeTransfers.md) accounts for this charge.

## Controls and proof status

Test tight circulants $C_{qr+1}(1,\ldots,r)$, regular tournaments, unequal-degree Eulerian examples, CE13–CE16, and the imbalanced cyclic and prime regular lifts. For exact-distance or $q$-free claims, check hypotheses before using either eight-vertex control. The separate fractional $A_4$ is outside binary adjacency. Keep the same root, arc or prices throughout each claimed inequality. Distinguish structural proofs from finite checks. The conjecture remains open on the branch. [Direct Lean capstone](DirectCHCapstone.lean)
