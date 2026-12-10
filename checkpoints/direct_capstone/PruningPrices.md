# Choosing a Seymour graph and a price for the same roots

Let \(A\) be the adjacency relation of a finite nonempty \(q\)-free digraph. Use \(B_t^A\) for the matrix of endpoints of positive walks of length at most \(t\). Put \(C=qA-B_q^A\) and \(M_E=2E-B_2^E\) for an oriented relation \(E\). The weighted Seymour theorem in Part 9 gives a root \(v\) with \((M_E u)_v\le0\) for every positive integer price \(u\).

For a target price \(w\ge0\), let \(S=\{v:(Cw)_v>0\}\). A sufficient way to get a strong-ball witness at this price is to find \(E,u\) with \((M_Eu)_v>0\) on \(S\). Every Seymour witness for this choice lies outside \(S\). A nonnegative real \(u\) with these strict margins can be perturbed, approximated by rationals and scaled to a positive integer price. Both \(E\) and \(u\) may depend on \(S\).

## How adding an arc changes every price

Choose shortcuts from \(B_2^A\setminus A\), forming a relation \(H\), such that \(E=A\cup H\) is oriented. In a 3-free graph the original arcs never oppose a two-step shortcut. Writing products and unions of relations in their Boolean sense, we have the integer matrix identity
\[
 M_E=M_A+2H-\mathbf1_{(AH\cup HA\cup H^2)\setminus B_2^A}.
\]
Every shortcut endpoint was already in the original two-ball. The three products list precisely the newly available two-step walks. For a single shortcut \(i\to j\), at root \(i\) the change in price margin is
\[
 2u_j-u\bigl(N_A^+(j)\setminus B_2^A(i)\bigr).
\]
Each predecessor \(k\to i\) loses \(u_j\) exactly when \(j\notin B_2^A(k)\). All other margins agree. In particular a blocker \(p\ge0\) with \(M_A^\top p\le0\) can be displaced by this shortcut only in column \(j\), where the gain is
\[
 2p_i-\sum_{k\to i,\ j\notin B_2^A(k)}p_k.
\]

If the shortcuts all cross one cut from \(T\) into \(V\setminus T\), then \(H^2\) is empty. Consequently the sum of the individual margin changes is an entrywise **lower bound** for the joint change. The difference counts repeated charges for the same new head at the same root. This gives a sufficient system of explicit inequalities for a choice of shortcuts and price on any proposed set \(S\).

## A prime support that requires coordinated shortcuts

Use the nine-vertex graph with adjacency bit rows \([26,28,264,48,96,192,132,263,25]\), numbered from zero. At \(q=3\) and
\[
 w=(1,5,94,67,40,49,49,1,13),\quad
 Cw=(18,289,15,15,15,-120,15,21,18).
\]
Thus only vertex 5 can witness the target. For \(A\) and for each of its 26 individual two-step shortcuts, there is an integer \(p\ne0\) with \(p\ge0,\ p_5=0,\ M_E^\top p\le0\). Multiplying by \(p\) rules out any auxiliary price with strictly positive margins on the other eight vertices.

Add \(0\to2\) and \(8\to5\) together and use \(u=(2,1,41,22,1,33,12,1,16)\). The original margins are \((-62,3,2,21,3,-47,1,37,-21)\). The two shortcuts give
\[
 M_Eu=(4,3,2,21,3,-47,1,4,3).
\]
Roots 0 and 8 recover their deficits. Root 7 pays 33 and retains a margin of 4. Here the two single-arc changes add exactly.

On this same graph five relations suffice for **every** real target price. Use \(A\), the three choices of a single arc \(1\to8,\ 4\to2,\ 2\to4\), and the two-arc choice above. The finite proof tests sets of roots. At a set \(S\), a strict price for one \(M_E\) covers all subsets. Otherwise a nonzero \(p\ge0\) supported on \(S\) with \(C^\top p\le0\) shows that every target-positive subset must omit at least one vertex of \(\operatorname{supp}p\). Branch on those omissions. Every leaf in this calculation has a strict-price certificate. The LP solver discovers candidates and the checker verifies each certificate with integer arithmetic. On the circle, substitution, seven-vertex and eleven-vertex controls listed in the checker, the unchanged relation \(A\) alone covers all target prices after allowing the auxiliary price to vary.

## Coupling at radius four

A seeded search also covered every price on 50 maximal 3-free and 50 maximal 4-free completions of orders 7 through 11. The search started with \(A\) and added shortcuts across a cut only when a root set required a repair. At \(q=3\), 40 completions used \(A\) alone, six needed single-arc choices, and four encountered root sets that defeated every single shortcut and admitted a pair. At \(q=4\) the corresponding counts were 42, eight and zero. The checker reproduces these finite cases with `--search`.

Changing the graph while holding the auxiliary prices uniform can fail for **every** intermediate relation \(A\subseteq E\subseteq B_2^A\). Take the blowup of a directed five-cycle with independent blocks of sizes \((1,1,5,4,9)\), in cyclic order. The roots in blocks 1 and 2 violate the unweighted radius-four target. Suppose all these roots have strictly positive Seymour margins in \(E\). Each root of block 2 sends to the four vertices of block 3 and may add shortcuts into the nine-vertex block 4. Without a shortcut its two-ball already contains 13 vertices. With a shortcut it also reaches block 0, giving at least 14. A strictly positive margin therefore requires at least four shortcuts per root of block 2.

A root in block 1 with no shortcut has at least \(5+4+4=13\) vertices in its two-ball, and outdegree 5. If it has a shortcut into block 3 it reaches all of block 4, giving a two-ball of at least \(5+4+9=18\), with outdegree at most 9. Both possibilities preclude a strictly positive margin.

Changing the price repairs the obstruction. In fact on every blowup of a directed cycle longer than \(q\) into nonempty independent blocks, with arbitrary positive target block masses \(a_j\), assign auxiliary block masses
\[
 a'_j=\sum_{k=0}^{q-2}(q-1-k)a_{j+k}.
\]
Keep \(E=A\) and divide each block's mass among its vertices. At every root in block \(i\), subtracting adjacent sums gives the exact identity
\[
 (M_Au)_v=a'_{i+1}-a'_{i+2}
          =q a_{i+1}-\sum_{j=1}^{q}a_{i+j}=(Cw)_v.
\]

There is also a general same-root inequality coupling two radii. For \(1\le a\le b,\ m\ge3\), assume the graph is \((a+b)\)-free. Put \(b_t(v)=w(B_t^A(v))\). For some vertex \(v\),
\[
 2\big[(m-1)b_a(v)+b_b(v)\big]\ \le\ (m-1)b_{a+b}(v)+b_{2b}(v).
\]
To prove it, take \(m\) sheets indexed by the cyclic group. A move with sheet increment 1 may use any walk of lengths 1 through \(b\). Every other increment uses lengths 1 through \(a\). A reverse pair has at most one long move, since \(1\ne-1\). Projecting a loop or a reverse pair would give a closed walk of length at most \(a+b\), so this graph is oriented. Give every sheet the original price. In the two-ball, sheet increment 2 sees exactly \(B_{2b}\) by two long moves. Every other increment sees exactly \(B_{a+b}\) by a long and a short move. One-step moves supply length 1 in each sheet. Weighted Seymour on the lifted graph gives the display. Lean verifies the weighted inequality for positive integer prices in `weighted_mixed_ball_sheets`. For real nonnegative \(w\) use approximation and finiteness of the vertex set. When \(2b>a+b\), positive-walk reachability in \(B_{2b}\) can include the root. At \(a=1,b=2,m=3\) on a 4-free graph, the remaining charge at this witness is \(4b_1-b_4\le2(b_3-b_2)\).

For a general closure using shortcuts, the open step is to choose a cut, shortcuts and a price so that every target-positive root keeps a strictly positive margin. The single-arc formula specifies both the gains and the predecessor charges. The five-relation certificate proves this selection on the nine-vertex support. [Exact certificates and phase checks](check_pruning_prices.py)
