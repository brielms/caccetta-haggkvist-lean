# What the transfers do

Let $K_i=B^+_{\le q-1}(i)\cup N^-(i)$ on a $q$-free graph, so $M_{ij}=\mathbf1_{j\in K_i}-q A_{ij}$. The degree-window certificate has $p,\alpha,\beta\ge0$, $\sum\alpha=\sum\beta$, $\sum(p+\beta)>0$, and slack $M^\top p+qA^\top(\alpha-\beta)-\beta\ge0$ at each head.

## A cycle with one detour

Take a directed $(q+1)$-cycle $C$, a cycle arc $u\to s$, and a detour $u\to v\to s$. Give unit root mass to $C$, put $\alpha=e_u$, $\beta=e_v$, and form $C'$ by replacing $u$ with $v$. The exact head test is

$$
q\,|N^-(j)\cap C'|+\mathbf1_{j=v}\ \le\ |\{i\in C:j\in K_i\}|.
$$

The roots providing coverage remain on the original cycle. Only their outgoing penalty changes. The right side is at most $q+1$, so for $q\ge2$ the successor sets of the replacement tails must be disjoint. Each head they hit needs coverage from at least $q$ original roots, and the replacement vertex costs one more unit. For a plain cycle use $C'=C$ and omit that unit. Nonnegative combinations of the resulting columns can pass the test even if each marking alone leaves a deficit.

In the 30-vertex regular lift the cycle is $0\to25\to3\to13\to0$ and the detour is $25\to24\to3$. The three deficits at $24,26,28$ are each $-2$. Moving the penalty releases three units at each, spends three at each of $7,8,9$ and spends one at $24$.

Varying the extra successors in the CE13 lift gives 64 labelled, strongly connected, 3-free, 7-out-regular graphs, 57 prime. All 64 pass the single-detour test. All require both a nonzero root vector and a nonzero transfer. For each lift the lifted CE13 prices give $Mw<0$ at every vertex. Equal row degrees make the sum of a transfer-only certificate's column slacks equal to $-\sum\beta$. At seed zero the prime graph has 41 vertices. Its cycle is $0\to31\to3\to15\to0$ and its detour is $31\to29\to3$. The maximum root score at the counterexample prices is $-985$. The script prints every nonzero slack.

On a tight regular circulant $C_{qr+1}(1,\ldots,r)$, each $M$ row sums to zero. Summing the full dual over heads forces $\beta=0$. A single integral cycle with disjoint successor sets would require at least $(q+1)r$ vertices. Averaging all translates of one $(q+1)$-cycle gives constant root mass and zero slack. This explains why the mixtures in the search are needed.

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

The prime eight-vertex 3-free base with masks $(44,1,24,176,130,208,6,66)$ uses a mixture of plain cycles. CE13–CE16 admit absorption directly. The separate triangle-containing A8 and fractional $A_4$ are outside the hypotheses of this dual. Run `python checkpoints/direct_capstone/check_prime_transfers.py --details` for every original LP's labelled $p,\alpha,\beta$. The open problem is whether these geometric generators suffice on arbitrary prime bases, or which additional markings are needed.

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
