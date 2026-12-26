# Uniform backward packing and cyclic common successors

## Results and scope

For a finite simple oriented graph, \(Q_q\) means that every directed cycle has length greater than \(q\). Unless stated otherwise \(q=3,4\), every out-degree is \(d\ge1\), and in-degrees are unrestricted.

* **Theorem 1.** For every prescribed induced out-neighborhood \(D\), the exact minimum of \(B_x\), even among strongly connected Eulerian realizations, is \(2M(D)/(q-2)-\sum p_v\). The one-vertex minima can all be attained at once. This gives explicit quadratic negative minima for several families.
* **Theorem 2.** There are strongly connected Eulerian graphs with a transitive tournament of arbitrarily many vertices all having \(B_x<0\). Even a positive fraction of the vertices can have negative allocations of order \(d^2\). The construction uses cyclic common exits. Its global \(U_q\) is positive.
* **Theorem 3.** For every \(1\le d\le 2q+1\), \(U_q\ge0\). This reaches **7 at three and 9 at four**. Only the local classification in §4.1 uses finite enumeration. The remainder of the proof includes the case of a mixed extra vertex, nonunique cycles at a charged head and overlap of variance payments.
* **Theorem 6.** If all arc common-successor sets have size at most \(\lfloor d/2\rfloor+1\), then \(dU_q\ge V\). Together with Theorem 3 this gives \(U_q\ge0\) for the uniform bound **\(q+2\)** at every degree.
* **Theorems 4–5.** Two arbitrary-degree classes admit global proofs. One uses locally ordered cycles and a bound on in-degree at a single vertex of each relevant terminal cycle. The other allows irregular circular sequences of expanding blocks, partial last blocks, and transitive triangles in the quotient. Section 1 also gives a two-neighborhood expansion test.
* **Section 7.** The weighted identity has a signed correction even for constant weighted out-degree. For larger cutoffs there is an exact additional reach term. The floor-radius-only version fails at every odd \(q\ge5\).

I found no \(U_3<0\) or \(U_4<0\) example. The unrestricted sign, including the unrestricted Eulerian sign, remains open here. The exact local minimization does not optimize over all shapes \(D\) in closed form. I make no inference from the search to the general sign.

The starting points are [Wave 2, strike 4, §§5–7](../astra_w2_4_quadpe_all_s_and_global_bidir_ch3_ch4/report.md) and [Astra U4, §§1–3](../astra_u4_non_eulerian_ch4_and_doubly_reg_allq/report.md). The proofs below include the counting identities they use.

## 1. Counting and a second test for a bad arc

Write \(O,I\) for successors and predecessors, \(H=H_2\) for positive reach in at most two steps, \(N=H\setminus O\), and \(Q(x)=\{z\in N(x):x\in N(z)\}\). For a set, \(O(S)\) means the union of the successor sets. Let \(T\) consist of the **ordered** distinct pairs incomparable by \(H\) that share a successor or a predecessor. Put
\[
 S_q(x)=(q-2)(|N(x)|-d)+{\bf1}_{q=3}|N(x)\setminus Q(x)|,\qquad
 \Delta_q=\sum_x S_q(x)+|T|,
\]
\[
 dU_q=d\sum_x S_q(x)+\sum_w |T\cap I(w)^2|.
\]
Writing \(n=|G|\), we have
\[
 n^2\ge n(qd+1)+\Delta_q\ge n(qd+1)+U_q.                    \tag{1}
\]
The first right side counts the disjoint diagonal, union of the two reaches, and twins. The only overlap of the reaches is \(Q\), empty at four. Each twin pair has at most \(d\) common successors. Thus the sign implies the order bound. A theorem for all out-regular graphs at a given \(d\) also applies to the order problem with minimum out-degree \(d\) by retaining any \(d\) arcs per row. A structural hypothesis must hold after this pruning if that argument is used.

At \(x\) use \(D=D_x=G[O(x)]\), \(M=\binom d2-|E(D)|\), and for \(w\in D\) put
\[
 C_w=O_D(w),\quad t_w=|C_w|,\quad n_w=|N_2^D(w)|,\quad
 e_w=|N(x)\setminus(O(w)\cup I(w))|,\quad a_w=t_w-e_w.
\]
Here \(N_2^D\) denotes strict seconds. Define \(p_w=\min_{\operatorname{dist}_D(w,u)\le q-2}t_u\), including \(w\). Let \(\lambda=2/(q-2)\), \(B_x=\lambda M-\sum a_w\), \(k_v=|I(v)|\), \(V=\sum_v(k_v-d)^2\). Then
\[
 dU_q=V+(q-2)\sum_x B_x+{\bf1}_{q=3}
 \sum_{x\to w}|N(x)\setminus(Q(x)\cup I(w))|.               \tag{2}
\]
Indeed the center sum starts at \(\sum k_w(k_w-1)\). Subtract \(2(t_w+h_{xw})\) per arc, where \(h_{xw}=|N(x)\cap I(w)|\), restoring \(|Q(x)\cap I(w)|\) for double subtraction. Use
\[
 |N(x)|-d=h_{xw}-a_w,\qquad \sum_{w\in D}t_w=|E(D)|.
\]
In particular \(B_x=\lambda M+d(|N(x)|-d)-\sum_w h_{xw}\).

Every vertex \(u\) in the minimum defining \(p_w\) sends to \(d-t_u\) external vertices in \(N(x)\). None can send to \(w\) by \(Q_q\), and at most \(d-t_w\) are successors of \(w\). Thus \(a_w\le p_w\). Also
\[
 B_x=J_D+\sum_{w\in D}(n_w-a_w),\qquad J_D=\lambda M-\sum n_w\ge0.        \tag{3}
\]
At four each missing pair has at most one strict second direction. At three both directions are budgeted. If \(C_w\) is empty or has a sink then \(p_w\le n_w\), using the sink's successors in \(D\) in the latter case.

There is a useful bound involving **both** \(D_x,D_w\). For \(C=C_w\),
\[
 n_w+e_w\ \ge\ |O(C)\setminus O(w)|.                        \tag{4}
\]
The elements on the right inside \(D_x\) are strict seconds there. Those outside are in \(N(x)\) and cannot point to \(w\) by a triangle. Hence \(dU_q\ge V\) whenever \(|O(C)\setminus O(w)|\ge |C|\) for each arc, even with cyclic \(C\). It suffices that \(O(w)\) admit a matching to \(N(w)\) along arcs for each \(w\). Another sufficient condition on each nonempty \(C\) is
\[
 |C|+\min_{c\in C}|O(w)\cap O(c)|\le d,
\]
by taking the external successors of the minimizing \(c\). In particular common-successor size at most \(d/2\) suffices at every degree. At three one can add \(|(O(w)\setminus O(x))\setminus Q(x)|\) to the right of (4) when testing against \(|C|\), by using the last sum in (2) once per arc.

## 2. The exact local minimum

**Theorem 1.** Let \(D\) be any \(d\)-vertex \(Q_q\) graph. Then
\[
 \min_{G,x:\ D_x\simeq D} B_x=\lambda M(D)-\sum_{v\in D}p_v,             \tag{5}
\]
even if \(G\) must be strongly connected and regular in both directions of degree \(d\).

**Proof.** The lower bound was just proved. Write \(r=\min t_v\). Add a root \(x\) with \(O(x)=V(D)\). Also add exits \(z_1,\ldots,z_{d-r}\). Put
\[
 v\to z_i\ \Longleftrightarrow\ i\le d-t_v,\qquad
 z_i\to v\ \Longleftrightarrow\ i>d-p_v .
\]
There are no other new arcs yet. All exits occur in \(N(x)\) and \(e_v=t_v-p_v\). On a short cycle using exits, every segment \(z_i\to v\leadsto u\to z_j\) between consecutive exits has \(\operatorname{dist}_D(v,u)\le q-2\), so
\(i>d-p_v\ge d-t_u\ge j\). Strict descent around the cycle is impossible.

The in-degree of \(v\) is \(1+d_D^-(v)+p_v-r\le d-r\), and that of each exit is at most \(d\). Only the exits lack outgoing arcs, each lacking at least one since some \(p_v=r\). The number of missing out-slots equals the number of missing in-slots and is \(b=\sum_v(d-p_v)\in[d,d^2]\). Take \(d\) disjoint copies and \(q\) new layers of \(b\) labels each. Label the first layer by the out-slots of one copy and fill each such slot in each copy by an arc to its label. Label the last layer by the in-slots and send each label to its specified vertex in every copy. Fix numberings by \(\mathbb Z_b\) in all layers. Between consecutive layers use \(d\) distinct translation shifts, normally \(0,\ldots,d-1\). On the second link include all multiples of \(d\) in \([0,b-1]\), filling to \(d\) arbitrarily.

All degrees now equal \(d\). The first two links reach every third-layer label from every first-layer label, by division with remainder. Subsequent links preserve full reach. Thus every exit reaches all roots. Each root reaches its copy, and all layer vertices are accessible. A cycle using layers crosses the whole chain and is too long. The new arcs do not change \(D_x\) or any \(e_v\), proving (5). \(\square\)

**Examples.** Use \(h\) transitive heads sending completely to a terminal graph \(K\). In each row below \(p_v=r\) throughout, since even in the transitive blowup every vertex reaches a minimum-degree vertex in at most one step. A tight power \(P_q(r)\) means the circle on \(qr+1\) points with steps \(1,\ldots,r\).

| \(K\) | \(d\) | exact minimum \(B_x\) |
|---|---:|---:|
| \(P_q(r)\) | \(h+qr+1\) | \(-hr\) |
| \(C_{q+1}[TT_r]\) | \(h+(q+1)r\) | \(-hr\) |
| \(C_{q+1}[I_r]\) | \(h+(q+1)r\) | \(-hr+(q+1)r(r-1)/(q-2)\) |

These follow by counting missing pairs in \(K\). For arbitrary \(Q_q\) arcs among the heads add \(\lambda M(\text{heads})\) to each minimum. Over the first family at fixed \(d\), maximize \(r(d-1-qr)\) over feasible positive integers \(r\), i.e. take the feasible integer nearest \((d-1)/(2q)\). This gives magnitude \(d^2/(4q)+O(d)\), of the largest possible **order** since \(B_x\ge-\binom d2\). For \(d=q+1+h,\ 1\le h\le q\), §4 proves the minimum over **all** \(D\) is exactly \(-h\).

## 3. Nested cyclic exits with no variance available

**Theorem 2.** Fix \(1\le r<s\), \(k\ge1\), and set
\[
 c=qr+1,\quad h=qs+1,\quad d=c+kh,\quad L=d-s .
\]
There is a strongly connected Eulerian \(Q_q\) graph of order \(2(1+kh+d+L)+2qL\) in which \(x,w_h,w_{2h},\ldots,w_{kh}\) form a transitive tournament and
\[
 B_x=-khr,\qquad B_{w_{jh}}=cr+jhs-ds<0\quad(1\le j\le k).             \tag{6}
\]
In this family \(\sum_x(|N(x)|-d)>0\), so both \(U_q,\Delta_q>0\).

**Construction.** In one copy use \(x\), \(kh\) ordered heads \(w_1,\ldots,w_{kh}\), a power \(C=P_q(r)\), \(k\) powers \(A_j=P_q(s)\) and an independent set \(Z\) of size \(L\). Prefixes use the indicated natural order.

* \(x\) sends to all heads and \(C\).
* Head \((j-1)h+i\), \(1\le i\le h\), sends to all later heads, all \(C\), every earlier \(A\)-block and \(i\) points of \(A_j\). Read these \(i\) points starting at offset \(i(i-1)/2\) modulo \(h\).
* \(C\) sends to all \(A\)-blocks and the first \(c-r\) of \(Z\). Each \(A_j\) sends to all later \(A\)-blocks and the first \(L-(k-j)h\) of \(Z\).

Only \(Z\) lacks outgoing arcs. In-degree at an \(A\)-vertex is at most \(s+c+(k-1)h+\lceil(h+1)/2\rceil\le d\) by the consecutive chunks. At \(Z\) it is at most \(c+kh=d\). The bounds at the root, heads and \(C\) follow directly from their order and \(kh+1+r\le d\).

Take two copies and pool their \(Z\)'s consecutively. Add \(q\) layers of size \(2L\). From the pool to the first layer and between consecutive layers use shifts \(0,\ldots,d-1\) modulo \(2L\). List the \(2Ld\) unfilled in-slots of the copies in runs by destination. Slot number \(j\), starting at zero, receives an arc from last-layer label \(j\bmod 2L\). Runs have length at most \(d\le2L\), so no arc repeats. All degrees are \(d\). Each pool vertex reaches every second-layer label since \(2d-1\ge2L\), hence both roots. Each root reaches its whole copy. Cycles using layers are long and other cycles are internal to powers, where at most \(q\) steps cannot go around.

**Scores.** At \(x\), the \(d-r\) common exits of \(C\) include every \(A_j\). At \(w_{jh}\), the strict seconds are the later \(A\)-blocks and the specified prefix of \(Z\) for \(A_j\), totaling \(d-s\). In both cases none of these seconds sends into the out-neighborhood. The only internal missing pairs are those of entire power blocks, with \(\lambda M(P_q(a))=(qa+1)a\). This proves (6).

In fact for \(t=h-i\) the head in group \(j\) at position \(i\) has \(|N|-d=t-s\). The selected part of \(A_j\) costs at most the full block's missing pairs. Later heads of its own group miss at most \(t-1,t-2,\ldots,0\) of that part, respectively. Thus
\[
 B_{w_{jh-t}}\le c(r-s)-(k-j)hs+dt+t(t-1).
\]
For \(k\ge2,\ j\le\lfloor k/2\rfloor,\ t\le\lfloor s/4\rfloor\), this is at most \((-k/2+(k+1)/4+1/16)hs\le-khs/16\), using \(d\le(k+1)h\). With fixed \(k\ge2\) and growing \(s\), this gives a positive fraction of all vertices with quadratic negative allocations.

For the global sum per copy the root costs \(r\), and each group of heads contributes \(h((h-1)/2-s)\ge0\). All \(C,A_j\) rows reach at least \(d\) strict seconds via \(Z\). Each \(A_k\) row reaches all \(2L\) first-layer vertices via its consecutive \(L\) pool vertices, and has \(s\) internal seconds, giving surplus at least \(L\). Pool rows have \(2L\) strict seconds. Each layer except the last has at least \(d\) strict seconds per row, including the penultimate layer via any last-layer successor. Allow a loss of \(d\) per last-layer row. The resulting lower bound per copy, splitting the layer totals equally, is
\[
 -r+hL+L(2L-d)-Ld=-r+(h-2s)L>0 .
\]
Thus a rule requiring a positive allocation at the very next head cannot handle even Eulerian graphs.

## 4. Unrestricted in-degrees through \(2q+1\)

**Theorem 3.** If \(1\le d\le2q+1\), then
\[
 V+(q-2)\sum_x B_x\ge0 .
\]
In particular \(U_q\ge0\), and every \(Q_q\) graph of minimum out-degree \(d\) in this range has order at least \(qd+1\).

Write \(m=q+1\). For \(d\le m\) the sink observation after (3) suffices. In the remaining cases put \(h=d-m\), so \(1\le h\le q\). Call \(x\) bad when \(B_x<0\). Some \(C_w\) contains a cycle, by (3), and a shortest one in \(C_w\) is chordless. A **full head** for a cycle means a vertex of \(D_x\) sending to all of it.

### 4.1 Finite lemma on the induced graph alone

Suppose \(D\) has a marked chordless cycle \(C\) with a full head and \(\sum p_v>\lambda M(D)\). Then the following hold for **any** such marking.

1. \(|C|=m\), every \(p_v=1\), and every vertex outside \(C\) sends to at least one member of \(C\).
2. At most one vertex \(v\) outside \(C\) receives any arc from \(C\). When present, this mixed vertex has \(\alpha=|I_D(v)\cap C|,\ \beta=|O_D(v)\cap C|\) both in \(\{1,2\}\), \(\alpha+\beta\le3\), and no other outgoing arcs in \(D\). All other vertices outside \(C\) then send to at least \(q\) members of \(C\).

Here is the exhaustive proof, implemented in the verifier's function **classify**. For each length \(\ell=m,\ldots,d-1\), fix the cycle in cyclic order. For each outside vertex store the masks \((i,o)\) of its incoming and outgoing contacts on the cycle. Let \(R_j(o)\) be the union of its rotations forward by \(0,\ldots,j\). Require \(i\cap R_{q-2}(o)=\varnothing\), excluding a short return through the cycle. Mark one outside vertex with \((0,\text{all})\). Use sorted multisets for the others, retaining those whose first pair, if any, is minimal among its simultaneous rotations. Indeed one can choose the smallest pair obtainable from any of the other vertices by rotation, rotate the entire configuration accordingly, then sort. All outside arcs are still to be enumerated.

An outside arc \(a\to b\) is allowed only if \(i_a\cap R_{q-3}(o_b)=\varnothing\). For each outside pair try absence and each allowed direction. For pruning, use the graph before outside arcs for the reach sets and the degrees after adding **all** allowed directions for the degree upper bounds. Taking the corresponding minima and summing gives an upper bound on \(\sum p_v\) in every completion. The cycle and cross missing pairs alone give a lower bound on \(M\). Prune only when these bounds already fail the strict test, also using the actual number of omitted outside edges once known. Recompute the exact \(p,M\) and reject all short closed walks before checking assertions 1–2. These are the counts after the strict test and girth test, summed over lengths, with the stated reductions and with possible isomorphic repetitions.

| \(q\) | \(h\) in order | retained | with a mixed vertex |
|---|---|---|---|
| 3 | 1, 2, 3 | 1, 2, 40 | 0, 0, 16 |
| 4 | 1, 2, 3, 4 | 1, 5, 104, 2984 | 0, 0, 20, 480 |

This proves the finite lemma. It also proves the promised lower bound \(B_x\ge-h\), since the cycle alone costs \(\lambda M(C)=m\). The first family of §2 attains it.

### 4.2 Exits and eligible heads

Fix a bad root, write \(D=D_x\), and use any marking from the lemma. Let \(b=-B_x\) and \(g=M(D)-M(C)\). Then
\[
 \lambda g+\sum_{u\in D}(1-a_u)=h-b\le h-1 .                \tag{7}
\]
All terms are nonnegative. Each nonfull outside vertex costs at least one missing pair with \(C\), also in the mixed case. Set
\[
 A=O(C)\setminus D .
\]
Some \(c\in C\) has only its cycle successor in \(D\), so \(|A|\ge d-1\). No member of \(A\) points to a full head by triangles. For any full head \(w\),
\[
 a_w\le d-|A|-|O(w)\setminus(D\cup A)| .                    \tag{8}
\]
This counts the members of \(A\) missed by \(w\) in \(e_w\). Equation (7) requires at least \(b\) full heads with \(a_w=1\), since each failure costs at least one. Thus \(|A|=d-1\) and these eligible heads have every external target in \(A\). Every cycle vertex sends to all \(A\), except that each of the \(\alpha\) vertices sending to \(v\), when present, misses one element of \(A\).

In fact **no arc goes from \(A\) to \(D\)**. Without \(v\) this follows from the cycle and triangles. With \(v\), any cycle successor of \(v\) sends to all \(A\), forbidding \(A\to v\). Each other outside vertex hits at least \(q>\alpha\) cycle vertices, again forbidding the reverse link from \(A\). If \(z\in A\) sends to \(c\in C\), then \(c\) and its next \(q-2\) successors must all miss \(z\), by short returns. This requires \(q=3,\alpha=2,\beta=1\). Now \(c\to v\), so \(v\) cannot send to \(z\) by a triangle. Hence \(e_v\ge1,\ t_v=1\). This costs one unit in (7) in addition to the two units for the missing mixed pair, exceeding \(h-1\le2\).

Send one unit from \(x\) to each of any \(b\) distinct eligible heads. All subsequent arguments apply to these actual charges.

### 4.3 A receiving head has positive allocation

For a chosen \(w\), write \(D_w=C\sqcup Y\sqcup Z\), where \(Y\subset D\setminus C\) and \(Z\subseteq A\). Since \(w\) needs an external successor, \(1\le|Z|\le h\le q\). Thus \(Z\) is acyclic and has no arcs to the other parts. In particular **all cycles of \(D_w\) lie in \(D\)**. We prove
\[
 B_w\ge m+\lambda\,{\bf1}_{v\in Y}\,(m-\alpha-\beta),        \tag{9}
\]
with the correction zero when there is no mixed vertex.

It suffices to pay \(\sum p\) in \(D_w\) using missing pairs other than those inside \(C\) and those between \(C\) and \(v\). The missing pairs internal to \(Z\) pay its own \(\sum p\) by (3) and the sink observation applied inside \(Z\), since no path from \(Z\) leaves it.

At four, each \(y\in Y\) reaches a sink of \(Z\) in at most two steps via a cycle target sending to that sink. For the mixed vertex every cycle target works, and for a pure sender use the contact bounds or the absence of a mixed vertex. Thus \(p_y=0\). When \(|Z|\ge2\), if \(Z\) contains an arc, choose a sink with a predecessor in \(Z\) by following a maximal path. Every \(c\) sends to at least one of this pair, so \(p_c=0\). If there is no arc, every \(c\) hits a sink. For \(Z=\{z\}\), positive \(p_c\) requires both \(c\) and its next vertex to miss \(z\). Hence \(\alpha=2,\beta=1\). If \(v\notin Y\) the next vertex has degree one in \(D_w\). If \(v\in Y\) then \(c\to v\) and \(v\) must miss \(z\), so \(v\) has degree one. Either way \(p_c\le1\), paid by the missing pair \(cz\).

At three, each missing pair pays two. For \(Z=\{z\}\), vertices sending to \(z\) have \(p=0\). A cycle vertex missing \(z\) has degree at most two, as does a mixed vertex missing \(z\). A pure sender missing \(z\) reaches a cycle vertex of degree at most two, choosing one not sending to the mixed vertex when present. Thus one missing pair suffices for each. If \(|Z|\ge2\), choose the last two vertices \(z',z\) in a topological order. Their degrees are at most one and zero. Anyone hitting either has \(p=0\) or has \(p\le1\) paid by the missed \(z\). Anyone missing both can spend four. This cannot occur on \(C\). The mixed vertex then has degree at most \(\beta+|Z|-2\le3\), and a pure sender reaches a cycle vertex of degree at most \(1+|Z|+{\bf1}_{v\in Y}\le4\), since \(|Y|+|Z|=h\le3\) and a pure sender is in \(Y\). This proves (9), and in particular no receiving head is bad.

### 4.4 Paying overlaps with the variance

For a receiving head \(w\), let \(R_w\) be its nonempty set of charging roots. Call such a head overloaded if \(|R_w|>B_w\). For each overloaded \(w\), fix **one** marked cycle \(C\) from one charge. It lies in \(D_w\). By §4.3 it lies in \(D_x\) for every \(x\in R_w\), with full head \(w\). The finite lemma and §4.2 therefore apply with this same \(C\) at every such \(x\). Eligibility \(a_w=1\) is independent of the marking.

Write \(|R_w|=m+L\), \(L\ge1\). At \(c\in C\) let \(t(c)\) count overloaded heads whose fixed cycle contains \(c\), and put \(a(c)=(k_c-d)_+\). By \(\sum(k_c-d)=0\) and integrality,
\[
 V\ge\sum_c a(c)(a(c)+1).
\]
Divide this budget at each used \(c\) equally among the \(t(c)\) heads. We will show the share for \(w\) is at least \((q-2)L\), enough even if only \(m\) units of \(B_w\) were used.

First,
\[
 k_c\ge m+L+t(c)+1,\qquad a(c)\ge L+t(c)+1-h.             \tag{10}
\]
All roots in \(R_w\) and the \(t(c)\) heads point to \(c\) and are disjoint by (9). The cycle predecessor is another vertex. It cannot be one of the roots since it does not dominate \(C\). It cannot be a counted head either. Its out-neighborhood lies in \(\{c\}\cup A\cup\{v\}\) for any fixed charging root, omitting \(v\) if absent. No cycle through \(c\) is possible there since \(A\) has no arcs back to \(D_x\) and a digon is forbidden.

For \(L\ge h-1\), (10) implies \(a(c)\ge t(c)\), so each share is at least \(a(c)+1\ge L+3-h\). Then \(m(L+3-h)\ge(q-2)L\) for \(h\le q\). The only remaining possibilities are \(L=1\) or \(q=4,L=2\).

In these cases \(|R_w|\le2q\). Some \(x\in R_w\) sends to at most one vertex of \(R_w\). Otherwise restrict to that set and retain two outgoing arcs per vertex. The already proved degree-two case and (1) would require order at least \(2q+1\). Write \(j=|O(x)\cap R_w|\le1\). If \(j=1\), call that neighbor \(u\). It is a full head of \(C\) at \(x\) and \(O(u)\cap A=\varnothing\), since every vertex of \(D_u\setminus C\) must send to \(C\) by the finite lemma with head \(w\). Hence (8) gives \(a_u\le0\), costing at least one unit in (7).

For \(c\in C\), let \(f_c\) count the vertices of \(D_x\setminus(C\cup R_w)\) failing to send to \(c\). These \(h-j\) outside vertices, the roots and the predecessor give
\[
 a(c)\ge L+1-j-f_c,\qquad
 \sum_{c\in C} f_c\le g+\alpha\le h-1-j+\alpha,               \tag{11}
\]
taking \(\alpha=0\) without a mixed vertex. Indeed each failure is a missing pair or a reverse arc at the mixed vertex. The last inequality uses (7).

* If \(q=4,L=2\), (10) gives \(a(c)\ge t(c)-1\). The share is at least \(a(c)\), and (11) sums to at least \(5(3-j)-(5-j)\ge6>4\).
* If \(L=1,j=0\), at most \(\lfloor(h-1+\alpha)/2\rfloor\) vertices have \(f_c\ge2\). Thus at least three vertices at four and at least two at three have \(a(c)\ge1\).
* If \(L=1,j=1\), a mixed vertex is impossible for an overloaded head. At three its missing pair costs two in addition to the unit at \(u\). At four it costs at least two, leaving no room in (7) for a missing \(wv\). The lemma forbids \(v\to w\), so \(w\to v\), and (9) gives \(B_w\ge m+2\), contrary to overload. With no mixed vertex \(\sum f_c\le h-2\), so at least three vertices have \(a(c)\ge1\).

In both \(L=1\) cases, (10) gives \(t(c)\le a(c)+h-2\). Each vertex with \(a(c)\ge1\) supplies at least \(2/3\) at four and at least one at three. This suffices. Summing the divided shares spends the variance only once. Together with the allocations of all receiving heads this pays every bad root in (2), proving Theorem 3. \(\square\)

## 5. An arbitrary-degree class with several cycles per neighborhood

An ordered sum has every arc from each earlier block to each later block. A cycle block below is a chordless directed cycle, of any length at least \(m=q+1\).

**Theorem 4.** Suppose every \(D_x\) is an ordered sum of singletons and cycle blocks. When the last block is a cycle, require all singleton blocks to precede all cycle blocks. Assume that each terminal cycle of a bad root has some vertex of in-degree at most \(d\) in \(G\). Then \(\sum B_x\ge0\), so \(dU_q\ge V\). In particular this holds under the local ordering assumptions on every Eulerian graph. There is no bound on the number or size of the cycle blocks.

**Proof.** If the last block is a singleton, all \(p\)'s are zero. Such a root can therefore pay
\[
 P(\ell)=\ell(\ell-3)/(q-2)
\]
for each of its cycle blocks of length \(\ell\). Otherwise all \(p\)'s are at most one. Since \(P(\ell)\ge\ell\), only the singleton terms can cause a deficit.

Let \(x\) be bad and \(C\) its last cycle, of length \(\ell\). Its vertices have at least \(d-1\) distinct external successors in union, denoted \(A\). For every earlier vertex (8) holds since it dominates \(C\). Thus \(|A|=d-1\), and \(O(c)=\{\operatorname{next}(c)\}\cup A\) for each \(c\in C\). List the singleton heads \(y_1,\ldots,y_b\) in order. Head \(y_i\) has \(i\) successors outside \(D_x\). Set
\[
 A_i=O(y_i)\cap A,\qquad b_i=i-|A_i|,\qquad a_{y_i}\le1-b_i.
\]
Every directed cycle in an ordered sum as above is a whole cycle block. In \(D_{y_i}\) the block \(C\) is therefore present and the vertices after it are exactly \(A_i\). Since \(y_j\) for \(j>i\) is in that neighborhood before \(C\), we have \(A_i\subseteq A_j\).

For every \(a_{y_i}=1\), charge a unit to \(y_i\) if its neighborhood ends in a singleton. Otherwise \(b_i=0\) and \(A_i\) consists of entire cycles, so \(i\ge m\). Now \(b_{i-1}=0\) is impossible. Deleting one vertex of \(A_i\) would leave a directed path on at least three vertices in one block, with singleton strong components that are not pairwise adjacent, contradicting the ordered decomposition of \(A_{i-1}\). If \(b_{i-1}\ge2\), its term \(a_{y_{i-1}}\le-1\) cancels the unit. If \(b_{i-1}=1\), the nonempty set \(A_{i-1}\) omits just two vertices of \(A_i\). It cannot be a union of cycle blocks, since no whole cycle has been removed and a proper nonempty part of a chordless cycle is acyclic. Hence \(D_{y_{i-1}}\) ends in a singleton and we charge \(y_{i-1}\). These uses are disjoint for fixed \(x\), because the preceding index used this way has nonpositive \(a\).

Fix \(C\) and let \(P_C\) be all vertices sending to the whole of \(C\), \(X_C\) the bad roots ending there. We have \(|P_C|\le d-1\) from the in-degree hypothesis and the cycle predecessor. Each root in \(X_C\subset P_C\) sends to \(d-\ell\) members of \(P_C\), missing at most \(\ell-2\) other roots. Thus \(|X_C|\le2\ell-3\) by orientation. When \(\ell=m\) this improves to \(m\). If acyclic take a sink in \(X_C\). Otherwise a shortest cycle has length at least \(m\) and is chordless. Each of its vertices already misses at least \(m-2\) other cycle vertices, forcing length \(m\) and all arcs to every outsider. Such an outsider would miss \(m\) roots.

Consequently \(|X_C|\le P(\ell)\), since \(P(m)=m\) and \(P(\ell)\ge2\ell-3\) for \(\ell>m\). Each receiving head sees \(C\) as a cycle block and is charged at most once per root for this \(C\). Distinct such cycles in its neighborhood are distinct blocks. The first paragraph pays all charges. \(\square\)

## 6. Circular sequences of blocks with partial links

The next result allows arbitrary in-degrees and needs neither the local ordering of §5 nor a triangle restriction on the quotient.

**Theorem 5.** Order the vertices in consecutive circular blocks \(i\), with sizes \(m_i\), each internally out-regular of degree \(0\le r_i<d\). Suppose

* \(m_i\ge qr_i+1\), every vertex has at least \(r_i\) internal strict seconds, and every nonempty prefix of length \(l\) has at least \(\min(r_i,m_i-l)\) internal successors outside the prefix,
* every vertex of block \(i\) has as its external successors precisely the next \(d-r_i\) points after the end of its block.

Under the standing \(Q_q\) hypothesis, \(U_q\ge0\). If all \(m_i=qr_i+1\) then already \(\sum_x(|N(x)|-d)\ge0\). The internal conditions apply to consecutive-step powers of any allowed size and singletons. The conclusion permits the last block reached by a row to be only partially used.

**Proof.** Lift block ends \(L_i\) to the line with their natural periodicity. The external endpoint is \(F_i=L_i+d-r_i\). Denote the block containing \(F_i\) by \(j=j(i)\), so \(L_{j-1}<F_i\le L_j\), and put
\[
 y_i=(r_j-(L_j-F_i))_+,\quad g_i=m_i-qr_i-1,\quad a_i=(m_i-1)/q.
\]
If \(x\) in block \(i\) has \(r_i+\epsilon_x\) internal strict seconds, then
\[
 |N(x)|-d\ge r_i+\epsilon_x-y_i .                             \tag{12}
\]
Indeed we have the internal seconds, the prefix boundary in \(j\), and the \(d-r_j\) points after \(j\). The latter interval cannot wrap back into \(i\), by a digon with a reached vertex of \(j\). No two-step walk can leave and return to \(i\) since all vertices there have the same external successors.

At three let \(z_x\) count nonreciprocal internal strict seconds, and set \(z_x=0\) at four. Internal reach and reciprocity are unchanged. Counting ordered incomparable pairs within \(i\) gives
\[
 m_i g_i-\sum_{x\in i}((q-2)\epsilon_x+z_x).
\]
Each such pair has the common external successors, so contributes at least \((d-r_i)/d\) to the packing. Adding (12) and dropping nonnegative remainders gives
\[
 U_q/(q-2)\ge\sum_i\left[m_i(r_i-y_i)+\frac{(d-r_i)m_i g_i}{(q-2)d}\right]. \tag{13}
\]

Write \(P(t)=qt^2/2+t\) in this section, and
\[
 C_i=m_i r_i-P(r_i)+\frac{(d-r_i)m_i g_i}{(q-2)d}\ge0 .
\]
We show that the sum of \(m_i y_i-C_i\) over senders to each lifted \(j\) is at most \(P(r_j)\). Terms with \(y_i=0\) can be dropped. If \(r_i>d/2\), a positive \(y_i\) satisfies \(qy_i+1\le d-r_i\) since the prefix in \(j\) has length at most \(d-r_i\) and \(m_j\ge qr_j+1\). Hence
\[
 y_i\le(r_i-1)/q\le r_i-P(r_i)/m_i
\]
by \(m_i\ge qr_i+1\), and this term can also be dropped. For \(r_i\le d/2\),
\[
 C_i\ge q r_i^2/2+g_i r_i+g_i^2/(2q)=qa_i^2/2,
\]
since \((d-r_i)m_i/((q-2)d)\ge g_i/(2q)\). It follows that
\[
 m_i y_i-C_i\le P(y_i)-q(y_i-a_i)^2/2.
\]
Order the retained senders to \(j\) by increasing index. For successive ones \(i'<i\),
\[
 y_i-y_{i'}=F_i-F_{i'}\ge m_i-r_i\ge(q-1)a_i+1.
\]
Thus \(q(y_i-a_i)^2/2\ge q(y_{i'}+1)^2/2\ge P(y_{i'})\). The sum telescopes to at most \(P(r_j)\). Summing over one period of target blocks counts each sender exactly once up to translation, proving (13) is nonnegative. If all \(g_i=0\), the same result applied directly to (12) proves the stronger claim. \(\square\)

## 7. Weighted and longer-radius identities

### 7.1 Masses, including nonconstant outgoing mass

Give vertices positive masses \(\mu_x\), and write \(\mu(S)\) for their sum, \(W=\sum\mu_x\), \(d_x=\mu(O(x)), k_x=\mu(I(x))\). Choose a constant \(\rho>0\) at least \(\max d_x\). Use weighted cardinalities in \(S_q(x)\), with \(d_x\) in place of \(d\). With distinct twin pairs and the constant backward coefficient \(1/\rho\), put
\[
 U=\sum_x\mu_x S_q(x)+\rho^{-1}\sum_{(x,y)\in T}\mu_x\mu_y\,\mu(O(x)\cap O(y)).
\]
This convention gives exactly the original packing at unit mass and \(\rho=d\). Counting products instead of pairs gives
\[
 W^2\ge\sum_x\mu_x(\mu_x+q d_x)+\Delta\ge\sum_x\mu_x(\mu_x+q d_x)+U,   \tag{14}
\]
where \(\Delta\) uses full pair masses. Thus \(U\ge0\) suffices for \(\min_x(\mu_x+q d_x)\le W\).

Let \(M_x\) sum products of masses over unordered missing pairs in \(D_x\). Define \(a_{xw}\) by the same weighted cardinalities as before and
\(B_x=\lambda M_x-\sum_{w\in O(x)}\mu_w a_{xw}\). For \(q=3,4\) the exact identity is
\[
\begin{split}
 \rho U={}&\sum_x\mu_x\big[(k_x-d_x)^2+(\mu_x+qd_x)(k_x-d_x)
                 +(\rho-d_x)S_q(x)+(q-2)B_x\big]\\
 &+{\bf1}_{q=3}\sum_{x\to w}\mu_x\mu_w\,\mu(N(x)\setminus(Q(x)\cup I(w))). \tag{15}
\end{split}
\]
To verify it, allocate \(d_x S_q(x)\) along outgoing arcs, retaining the \(\rho-d_x\) term. The starting distinct-pair mass at all centers is \(\sum_x\mu_x(k_x^2-\mu_x d_x)\). Comparable-pair subtraction is as in (2) with arc multiplier \(\mu_x\mu_w\). Now
\[
 \mu(N(x))-d_x=d_w-d_x+h_{xw}-a_{xw},\qquad
 2M_x=d_x^2-\sum_{w\in O(x)}\mu_w^2-2\sum_{w\in O(x)}\mu_w t_w .
\]
The arc sum of \(d_w-d_x\) with its multipliers is \(\sum_x\mu_x d_x(k_x-d_x)\). Collecting the remaining terms uses
\(k_x^2-d_x^2+(q-2)d_x(k_x-d_x)=(k_x-d_x)^2+qd_x(k_x-d_x)\), giving (15).

For common \(d_x=\rho=d\), the extra signed term beyond variance is \(\sum\mu_x^2(k_x-d)\). It cannot simply be discarded. At four take a directed pentagon of unit masses and one additional vertex of mass 3 pointing to a single pentagon vertex. All out-masses equal one. We have \(B_x=0\) everywhere, weighted variance \(12\), correction \(-6\), and \(U=6\). In contrast for equal scores \(\mu_x+qd_x=\text{constant}\), the linear imbalance term in (15) sums to zero but the row remainder must still be kept.

With common weighted out-mass the proof of \(a\le p\) works unchanged with masses. Identity (3) uses pair products and \(\sum_w\mu_w(n_w-a_w)\). In particular the sink or expansion test gives \(U\ge0\) for weighted balanced regular graphs. For general constant out-mass it gives the variance **plus** the signed correction as a lower bound on \(dU\). For variable out-masses the minimum bounding \(a_{xw}\) instead uses \(t_u+d_w-d_u\).

### 7.2 Higher cutoffs

For \(q\ge5\) fix \(R=\lfloor q/2\rfloor\) or \(\lceil q/2\rceil\). Use \(H_R\) for both directions of comparison, \(Q_R(x)=H_R(x)\cap H_R^-(x)\), \(T_R\) with that incomparability and the same one-step twins, and
\[
 S_{q,R}(x)=2\mu(H_R(x))-\mu(Q_R(x))-q d_x .
\]
This is the union-count convention of (14) and agrees with the original scores for \(q=3,4\) at \(R=2\). Let \(E_x=H_R(x)\setminus H_2(x)\). Then \(Q_R(x)\subseteq E_x\) because \(2+R\le q\). Relative to the right side of (15) at **four**, replace \(S_4\) in the row remainder by \(S_{q,R}\), keep \(B_x\) and the imbalance coefficient at four, and add
\[
 -(q-4)\sum_x\mu_x d_x^2+
 \sum_{x\to w}\mu_x\mu_w
 \big[2\mu(E_x\setminus I(w))-\mu(Q_R(x)\setminus I(w))\big].       \tag{16}
\]
The result equals \(\rho U_{q,R}\). Indeed the allocated row change per arc is \(2\mu(E_x)-\mu(Q_R(x))-(q-4)d_x\), while the center count loses \(2\mu(E_x\cap I(w))-\mu(Q_R(x)\cap I(w))\). This proves the formula and exhibits the additional global cost.

For **odd** \(q\ge5\), floor radius alone gives \(U_{q,R}=\Delta_{q,R}=-nd\) on the unweighted tight power \(P_q(d)\). The two windows of size \(Rd\) are disjoint, and any pair sharing a successor or predecessor is already adjacent in some direction. Thus no twin credit remains. At ceiling radius the windows cover all distinct pairs and the score is zero, as it is at the common radius for even \(q\). The floor-only failure concerns this specific score. It does not disprove a complementary-radius inequality or an order bound.

## 8. One above half the degree

**Theorem 6.** For either cutoff, assume
\[
 |O(x)\cap O(w)|\le K=\lfloor d/2\rfloor+1\quad\text{for every arc }x\to w.
\]
Then every \(B_x\ge0\), so \(dU_q\ge V\). Consequently **a uniform bound \(q+2\) on common successors suffices for \(U_q\ge0\) at every degree**. Indeed \(d\le2q+1\) is covered by Theorem 3, and \(K\ge q+2\) thereafter. This includes arbitrary allowed arcs on the extra vertex of a shortest cycle. For the order problem, a \(Q_q\) graph of minimum out-degree \(d\) with all arc common-successor sizes at most \(\max(q+2,K)\) has \(n\ge qd+1\), since deleting arcs cannot increase a retained arc's common-successor size.

**Proof.** For \(d\le m=q+1\) use the sink test. Otherwise work at \(x\) in \(D=D_x\). Write \(S\) for its sinks, \(z=|S|\), \(b=d-K\), and \(f_w=a_w-n_w\). For every nonsink \(w\), (4) applied to \(C=O_D(w)\) gives
\[
 f_w\le t_w-|O(C)\setminus O(w)|\le t_w-b.                  \tag{17}
\]
Here each \(c\in C\) has at least \(b\) successors outside \(O(w)\) by the bound on the arc \(w\to c\). Sinks satisfy \(f_w\le0\). Therefore, using (3) and dropping \(J_D\),
\[
 B_x\ge (d-z)b-|E(D)|=M+d((d+1)/2-K)-zb.                   \tag{18}
\]
We can assume some \(f_w>0\), else (3) finishes. Fix such a vertex. Then \(C\) is sinkless, \(t=t_w\ge b+1\), and \(t\le K\). In particular \(K-t\le1\). A shortest cycle in \(C\) shows \(M(C)\ge m(m-3)/2\ge2\).

**Missing pairs near \(w\).** Put \(P=I_D(w)\), \(p=|P|\). Each \(u\in P\) has no incoming arc from \(C\) by triangles and sends to at most \(K-1-d_P^+(u)\) vertices of \(C\). Add the missing pairs incident with \(w\), inside \(C\), between \(P,C\), and inside \(P\). The last two counts together are at least \(p(t+1-K)+\binom p2\). Thus
\[
 M\ge d-1-t+M(C)+\binom p2-(K-t)p
    \ \ge\ d-1-K+M(C).                                    \tag{19}
\]
For the second inequality use \(\binom p2\ge0\) or \(\binom p2-p\ge-1\) according as \(K-t=0\) or \(1\). This bound is at least \(d/2\) when \(d\) is even. Hence (18) proves the claim if \(z=0\).

At four, \(p_w>0\) implies that no sink is within two steps of \(w\) in \(D\). Consequently all \(zt\) pairs between \(S\) and \(C\) are missing, disjoint from the counts in (19). This adds at least \(zb\) there, proving the result with sinks too.

At three, let \(z\ge1\). Each positive \(f_w\) costs at most \(2K-d\le2\). For every sink \(s\), the ordered gap \(s\to w\) is in \(J_D\), since \(w\) cannot have a sink successor. This pays everything unless \(z=1\) and some \(f_w=2\). In that case \(d=2K-2,\ t_w=K\), and equality holds in both bounds of (17). In particular
\[
 O(c)\setminus O(w)=Y_w\quad(c\in C),\qquad |Y_w|=K-2,
\]
since the union of sets of size at least \(K-2\) has just that size. If \(w\) does not reach the unique sink \(s\) in two steps, the opposite ordered gap \(w\to s\) pays the second unit as well.

Let \(R\) consist of the vertices still needing a unit. For each \(w\in R\) all \(c\in C_w\) send to \(s\), by the common set \(Y_w\). Thus no vertex of \(R\) is in any such \(C_w\). For distinct \(w,w'\in R\), the sets \(C_w,C_{w'}\) intersect since \(2K>d\). A two-step path \(w\to c\to w'\) in \(D\) would put \(w'\in Y_w\), forcing even a member of \(C_w\cap C_{w'}\) to point to \(w'\), a digon. Therefore \(R\) supplies \(|R|(|R|-1)\) additional ordered gaps, enough if \(|R|\ge2\). For a lone \(w\), take a vertex \(c\) on a shortest cycle of \(C_w\). It sends to \(s\), hence \(a_c\le p_c=0\), and has at least one strict second along that chordless cycle. This spare unit in (3) completes the proof. \(\square\)

## 9. Exact checks and search limits

Run from the repository root.

~~~text
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_w3_2_uniform_backward_packing_eq6_closure/verify_astra_w3_2.py
~~~

The verifier is standalone, using integer bitsets and rational arithmetic. The finite proof is the enumeration in §4.1. The other tests below are reproducible checks of constructions, arithmetic and search outcomes. Only the mathematical arguments justify the infinite families.

For each fully audited unweighted graph, the program checks constant out-degree, absence of closed walks through the cutoff, and full forward and reverse reach from vertex zero. It counts \(T\) directly by the union of the two kinds of shared neighbors, computes the backward score by common-successor multiplicities, and independently reconstructs (2), including the third term. In the following sample of §3, \(R\) denotes that third term including its indicator.

| \(q,r,s,k\) | \(n\) | \(d\) | \(V\) | \(\min B\) | # negative \(B\) | \(\sum B\) | \(R\) | \(dU_q\) | \(\Delta_q\) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 3, 1, 2, 1 | 110 | 11 | 0 | −7 | 4 | 27064 | 20718 | 47782 | 5410 |
| 4, 1, 2, 1 | 168 | 14 | 0 | −9 | 4 | 58214 | 0 | 116428 | 10448 |
| 3, 1, 2, 6 | 530 | 46 | 0 | −74 | 20 | 2650730 | 1775338 | 4426068 | 125006 |
| 4, 1, 2, 6 | 798 | 59 | 0 | −95 | 20 | 5614440 | 0 | 11228880 | 244362 |

The first tests use the cyclic construction for four parameter triples at each cutoff, both balanced and with chunks all starting at zero. In the latter runs the program keeps excess in-degrees and omits enough unfilled in-slots for the same last-layer size. These are individual irregular examples. A second family uses §6 with \(x\), then \(h\) singleton heads, \(P_q(r),P_q(s)\) and \(qd+1\) singleton buffer vertices, \(d=h+qr+1\). For \(q=4,r=s=1,h=9\) it gives \(B_x=-9,B_{w_5}=-4,V=60,dU_4=560,\Delta_4=40\).

**Local changes.** The Eulerian seeds are the first two table rows. The irregular seeds shorten the second family's buffer to the first passing length in the verifier, using \(r=s=1,h=2q+1\). Keep the outgoing rows of \(x\) and every member of \(D_x\) fixed. Replace a single target or exchange two targets in the Eulerian runs. Every new short cycle would contain a new arc, so test the return from each new target through \(q-1\) steps. Check strong connectivity, score each valid proposal and accept exactly the nonincreasing ones. The deterministic sequence uses multiplier 48271 modulo 2147483647, with at most 2400 attempts or 160 valid proposals per run. Counts allow repetitions. The endpoint is a minimum along each run, including rejected valid proposals.

| cutoff | mode | \(n,d\) | valid | accepted | initial \(dU_q\) | final \(dU_q\) | final \(\Delta_q\) | final \(B_x\) |
|---|---|---|---:|---:|---:|---:|---:|---:|
| 3 | irregular | 36, 11 | 108 | 77 | 792 | 762 | 72 | −7 |
| 3 | Eulerian | 110, 11 | 160 | 15 | 47782 | 47364 | 5426 | −7 |
| 4 | irregular | 60, 14 | 93 | 0 | 560 | 560 | 40 | −9 |
| 4 | Eulerian | 168, 14 | 160 | 21 | 116428 | 116156 | 10478 | −9 |

The verifier also checks 54 local formulas from §2, eight full Eulerian realizations including nonconstant \(p\), and six Eulerian tests of §8 with a cyclic common set attaining \(K\) and extra vertices. These last graphs have orders 225 through 1438. They use an out-neighborhood of transitive heads over a shortest cycle, plus isolates, and the slot construction from §2 applied directly to the root and that neighborhood. There are 132 rational identity tests across \(3\le q\le10\), in addition to unit-mass controls and the signed-correction example.

A timed run of the complete verifier exited 0 in 7.10 seconds with peak resident memory 17080 KiB and no warnings. Time depends on machine load. No run uses external input files, floating-point certificates, solvers or generated caches.

The search preserves a particular negative root and its small neighborhood. It cannot exclude an obstruction requiring coordinated changes there. Equations (5)–(6) show the difficulty with an argument based only on improving the universal local minimum or on finding immediate positive heads. Neither the nested constructions nor the tests separate \(U_q\) from \(\Delta_q\) by sign at three or four.
