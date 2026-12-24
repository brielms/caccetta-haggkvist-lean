# [OBSTRUCTION] The exact loss in minimum-cut descent for power balls

## [PROVED] Results and scope

Fix \(k\ge2\). All graphs are finite and oriented. Write \(O(X)\) for the out-image, \(\Gamma X=X\cup O(X)\), \(b_m(X)=|\Gamma^m X|-|X|\), and \(b=b_1\). A set is \(m\)-admissible if it is nonempty and \(\Gamma^m X\ne V\). Let \(\kappa_m\) be the minimum of \(b_m\) there, when defined. A fragment attains the minimum. An atom is a **minimum-cardinality** fragment. Drop the subscript for \(m=1\). Use \(B_i^\pm(u)\) for positive lengths through \(i\). Under QFree\((k)\) there is no return through length \(k\).

| Status | Result |
|---|---|
| [PROVED] | For every minimum fragment \(S\), a root \(u\in S\) with \(e\) arcs leaving \(S\) reaches at least \(e+\min\{(k-1)e,\lvert T\rvert\}\) vertices outside \(S\), where \(T=V\setminus\Gamma S\). Once \((k-1)e\ge \lvert T\rvert\), it reaches **all** of \(T\). |
| [OBSTRUCTION] | The bound is attained on **unique minimum atoms of regular graphs**, with exact internal growth at every radius and no reentry gain. Reducing the sufficient exterior by one can cost exactly one vertex. At fixed \(k\) the loss can grow linearly with \(d\). See §2. |
| [OBSTRUCTION] | Even with ample exterior, actual last small layers inside genuine atoms can give equality in submodularity and leave the union at \(\kappa\). See §3. |
| [OBSTRUCTION] | Overlapping regular atoms can have exterior just \(k+1\) at unbounded degree. The entire power profile can be \(\kappa_m=md-r\). Linear tilting switches to singleton exterior at exactly \(1/(k-1)\). See §4. |
| [OBSTRUCTION] | On irregular graphs, for either chosen direction, every tested normalization has the **same unique minimizer** at a given radius. Simultaneously for all \(1\le m\le k\), it contains no PB or OAI witness and satisfies the strict subset inequality. A different layer violates that inequality. See §5. |

**[OPEN]** Neither Goal 10 nor Goal 4 is closed here. Neither regular nor unrestricted CH is claimed. These are counterexamples to atomic strengthenings. No example below has every root failing PB. No assertion about every possible submodular method follows.

**[PROVED] Baseline and orientation.** The starting arguments are [the cubic proof, §5](../astra_c4_ch3_ch4_pker_pe_allq/report.md) and [the transitive proof, §2.1](../astra_c4_bhall_detuning_ch4/report.md). The latter uses symmetry to balance marked degrees. We assume no such balance. In [AllQPowerBall.lean](../../../LeanCH/DATG/AllQPowerBall.lean), unweighted PB asks for \(|B_k^-(v)|\ge k d^+(v)\). The unweighted OAI test uses \(B_k^+\) against the same outdegree. Reversal interchanges the two tests on doubly regular graphs. In general it changes the degree on the right. The bridges in that file and [AllQOAIAndL02.lean](../../../LeanCH/DATG/AllQOAIAndL02.lean) are used as supplied. The [multi-root bounds](../../../LeanCH/DATG/MultiRootBounds.lean) have additional counterexample or girth hypotheses where indicated there. We do not impose those hypotheses on a lone bad root.

**[PROVED] Prior-work check.** The indexed corpus search for Hamidoune and submodularity returned the directed-boundary and coverage lemmas. The November 2 common-pool uncrossing audit, §§2–4, already cautions that union feasibility can fail and that an induced power relation can use outside intermediates. The results below quantify the missing exterior and realize the losses on actual regular cuts. Section 3 identifies the earlier alternating example it uses.

## 1. [PROVED] A sharp transfer inequality in arbitrary graphs

Let \(S\) be any minimum fragment, \(C=\partial S=O(S)\setminus S\), \(a=|C|=\kappa\), \(T=V\setminus(S\cup C)\), \(t=|T|\). Fix \(u\in S\), writing \(O(u)=O(\{u\})\). For every \(Y\subseteq V\setminus S\),
\[
                 |\Gamma Y\cap T|\ \ge\ \min\{|Y|,t\}.                 \tag{1}
\]
Indeed \(\Gamma(S\cup Y)=\Gamma S\cup\Gamma Y\). If any exterior remains, then
\(a\le b(S\cup Y)=a+|\Gamma Y\cap T|-|Y|\). Otherwise the left side of (1) is \(t\). This also shows that (1) for a fixed cut is equivalent to there being no admissible **superset** with smaller boundary.

Write \(Y_i=\Gamma^i\{u\}\setminus S\), \(y_i=|Y_i|\), \(c_i=|Y_i\cap C|\), and \(e=|O(u)\setminus S|\). There are no arcs from \(S\) to \(T\), so
\[
 y_{i+1}=c_{i+1}+|\Gamma Y_i\cap T|
       \ \ge\ c_{i+1}+\min(y_i,t),\qquad c_{i+1}\ge e .
\]
With \(y_0=0\), induction gives \(y_i\ge e+\min((i-1)e,t)\) for \(i\ge1\). If \((k-1)e\ge t\) then \(y_{k-1}\ge t\), hence (1) puts all of \(T\) in \(Y_k\). In particular
\[
 \boxed{\quad |B_k^+(u)|\ge |B_k^{D[S],+}(u)|+ke-[(k-1)e-t]_+.\quad}       \tag{2}
\]
Here \([z]_+=\max(0,z)\). The internal ball counts only endpoints of walks staying in \(S\). Define the internal surplus and the number gained by leaving and returning by
\[
 \sigma=|B_k^{D[S],+}(u)|-k d^+_S(u),\qquad
 R=|(B_k^+(u)\cap S)\setminus B_k^{D[S],+}(u)|.
\]
In the saturated case \((k-1)e\ge t\) we have the **identity**
\[
 |B_k^+(u)|-k d^+(u)
      =\sigma+R+(c_k-e)-((k-1)e-t).                                    \tag{3}
\]
For an internally good root, the only possible failure is strict saturation with
\[
                 \sigma+R+c_k-e < (k-1)e-t.                             \tag{4}
\]
Thus one needs control of the internal surplus, new boundary contacts and reentries **at the same root**. All three terms can vanish simultaneously in §2. When \(e=a\), no further boundary contacts are possible.

**[PROVED] Consequences for induction.** In a smallest-order unweighted OAI counterexample, every proper induced graph has an internally good root. Thus **every** minimum fragment must have \(t<(k-1)a\), and every internally good root of each such fragment must reach its whole exterior and obey (4). More generally, for any graph satisfying the unamplified `SubsetDeficitK`, one has
\[
 b_k(X)\le b(X)+|H(X)\setminus O(X)|<kb(X),
 \qquad H(X)=\bigcup_{i=2}^k O^i(X)
\]
for every nonempty proper \(X\). Starting at a fragment \(S\), every step whose result is proper adds at least \(a\). Consequently \(\Gamma^k S=V\) and \(a+t<ka\). This uses only the unamplified inequality from the supplied minimal-counterexample reduction.

The exact `StrictSubsetGrowthK` test in Lean is
\[
                   (k-1)|X|+|H(X)|<k|O(X)|                             \tag{5}
\]
for every nonempty proper \(X\). For \(X\subseteq O(X)\) the images are nested, and (5) is precisely \(b_k(X)<kb(X)\). Thus the same saturation conclusion holds for an atom with \(S\subseteq O(S)\) under (5). In particular this applies if \(\kappa<\delta^+\). A proper terminal strong component inside \(S\) would have boundary contained in \(C\) and nonempty exterior, contradicting atom minimality. Since a singleton cannot have boundary below \(\delta^+\), such an atom is nontrivial and has internal predecessors. The full hypothesis of `no_strictSubsetGrowthK_implies_literalAllQCH` also specifies positive indegree.

**[PROVED] Irregular PB accounting.** Apply (2) in the reverse graph to a reverse fragment. Put \(f=|I(u)\setminus S|\), \(e=|O(u)\setminus S|\) and \(\sigma_-=|B_k^{D[S],-}(u)|-k d_S^+(u)\). The PB surplus is at least
\[
                    \sigma_-+k(f-e)-[(k-1)f-t]_+ .                     \tag{6}
\]
In particular a large reverse exterior alone does not pay for outgoing arcs. In the saturated case the exact right side adds the reverse reentry count and \(c_k^- - f\), by the same partition as in (3).

**[PROVED] What the proposed two-sided degree induction would buy.** For a regular cut of boundary \(a<d\), put \(r=d-a\). Then \(\delta^+(D[S]),\delta^-(D[T])\ge r\). If the **minimum-outdegree** CH bound at \(r\) is available at girth parameter \(k\), apply it to \(D[S]\) and \(D[T]^{\rm op}\). This gives
\[
   t\ge kr+1,\qquad n\ge2k(d-a)+a+2 .
\]
The first estimate pays for every exit in (2) when \((2k-1)a\le kd+1\). The second forces \((2k-1)a\ge kd+2\) if \(n\le kd\). Neither induced graph need be regular. An induction hypothesis just on regular graphs does not supply either application, and an order bound does not supply a good ball at a chosen radius.

For the last small layer \(j\), let \(F=B_{j-1}^+(u)\), \(b(F)=b_0\). If the suggested internal estimate holds, direct subtraction gives
\[
 |F\setminus S|\le jd-1-b_0-(j-1)(d-a)=(j-1)a+d-1-b_0 .
\]
For an atom, minimality only guarantees \(b(S\cap F)\ge a+1\) when this intersection is nonempty and proper. To force \(b(S\cup F)<a\) one needs \(b(S\cap F)\) plus the nonnegative submodularity slack to exceed \(b_0\). Even that does not ensure a remaining exterior. The next two constructions separate the failures.

## 2. [OBSTRUCTION] Exact loss on a unique regular atom

For every
\[
 k\ge2,\quad r\ge2k+2,\quad a\ge(k+1)r+1,\quad
 0\le h\le r-k-1,\quad d=a+r
\]
there is a strongly connected \(d\)-in/out-regular QFree\((k)\) graph with a **unique** minimum vertex cut \(C\) of size \(a\) and a **unique** forward atom \(S\). Its exterior has size \(t=(k-1)a-h\). There are \(r\) roots \(u\in S\) with
\[
 e=a,\qquad |B_j^{D[S],+}(u)|=|B_j^+(u)\cap S|=jr\quad(1\le j\le k),
 \qquad |B_k^+(u)|=kd-h .                                               \tag{7}
\]
Thus the sufficient threshold in (2) is sharp to one vertex even for perfect internal growth at **every** prefix. Fixing \(r=2k+2\) and varying \(a\) gives all sufficiently large degrees. With \(a=(k+1)r+1\) and \(h=r-k-1\), the ratio \(h/d\) tends to \(1/(k+2)\) for each fixed \(k\). Reversing the graph gives the corresponding regular PB obstruction on a reverse atom.

### [PROVED] Construction and degree completion

A full link sends all arcs from one block to the other. Internal steps \(1,\ldots,q\) on a block of size \(b\) mean adding those offsets modulo \(b\), using labels starting at zero.

1. Take \(k+1\) independent blocks \(W_0,\ldots,W_k\) of size \(d\) with successive full links. Partition \(W_0=R_0\sqcup D_0\) of sizes \(r,a\). Take independent blocks \(X_0,\ldots,X_{k-1}\) of size \(r\), with successive full links through \(X_k=R_0\). Let \(S\) consist of the \(W\)'s and the \(X\)'s.
2. Add \(Z_0=C,Z_1,\ldots,Z_{k-1}\) of sizes \(a,\underbrace{a+1,\ldots,a+1}_{k-2},a-k+2-h\). Each \(X_i\) for \(i<k\) sends a full link to \(C\). Use full links between successive \(Z\)'s, except between two middle blocks of size \(a+1\), where the equal-label matching is omitted.
3. Use internal steps through \(r-1\) in \(C\), through \(r\) in each middle block, and through \(r-1\) in the last block \(L=Z_{k-1}\) if \(k\ge3\), through \(r\) there if \(k=2\).
4. Put \(P=Z_{k-2}\), so \(P=C\) if \(k=2\). Set \(p=k-2+h\) for \(k\ge3\) and \(p=h+1\) for \(k=2\). Row \(i\) of \(P\) sends to the \(p\) columns \(pi,\ldots,pi+p-1\bmod r\) of \(R_0\). Row \(i\) of \(L\) sends to column \(i\bmod r\) of \(R_0\) and to all of \(D_0\), omitting column \(i\) of \(D_0\) only when \(k=2\).
5. Complete from \(W_k\) to the deficient columns in \(X_0,\ldots,X_{k-1},C,W_0\) as below. There are no other arcs.

All rows except \(W_k\) now have degree \(d\). In particular \(P\) sends \(|L|+p=a\) external arcs when \(k\ge3\), and \(a+1\) when \(k=2\). All \(Z_i\) with \(i\ge1\) already have indegree \(d\). The demands of \(X_0\), the other \(X_i\) and \(C\) are respectively \(d,a,a+1-kr\) per column. Every \(W_0\) column has positive demand. Indeed \(D_0\) receives at most \(a\) per column. A column of \(R_0\) receives \(r\) from \(X_{k-1}\) and at most
\[
 \left\lceil p(a+1)/r\right\rceil+\left\lceil a/r\right\rceil
 \le (r-1)(a+1)/r+2<a
\]
additional arcs, since \(p\le r-2\) and \(a\ge3r+1\). Total arrivals in \(W_0\) are \(r^2+a(a+1)\). For \(k\ge3\) this uses \((a+1)(p+|L|)=a(a+1)\), and for \(k=2\) it uses \(a(p+|L|)=a(a+1)\).

The remaining demands total \(d^2\) by row counting. For each deficient column in turn give it the required number of consecutive sources in the cyclic list \(W_k\), continuing at the next position in that list. No column asks for more than \(d\), so all its sources are distinct. Each source is used exactly \(d\) times. In particular every vertex of \(W_0\) receives an arc from \(W_k\), and every vertex of \(W_k\) sends to all of \(X_0\).

Every cycle using a \(W\) block must traverse the entire chain \(W_0,\ldots,W_k\). Off the chain the only cycles lie within individual \(Z\)'s. All their sizes exceed \(kr\), so at most \(k\) internal steps cannot wrap. This proves QFree\((k)\), including orientation.

### [PROVED] Certification of the atom

Delete at most \(a\) vertices. Fix any surviving vertex of \(W_1\). Full links let it reach every survivor in \(W_2,\ldots,W_k\). It reaches all surviving \(X\)'s in order and then all surviving \(C\), since each has \(d\) predecessors in previously reached blocks.

Suppose some \(C\) survives. All surviving \(Z_i\)'s are reached from it. A middle-to-middle link missing its diagonal can fail to reach a surviving target only if one source survives, consuming all \(a\) deletions in that source block. Then the target block is intact, has other reached vertices and contains a directed cycle through all its vertices. The last link is full, and its source always survives. Now every survivor in \(W_0\) is reached, since its \(d\) original predecessors are in \(W_k,X_{k-1},P,L\). The full next link reaches the whole surviving \(W_1\).

Conversely, every surviving vertex of \(L\) can reach \(W_0\). It has \(a+1\) direct targets for \(k\ge3\). For \(k=2\) losing all \(a\) targets leaves \(L\) intact, and the distinct omitted columns give more than \(a\) targets in union. Follow its cycle. If \(L\) survives, all surviving \(P\) reach it. If all of \(L\) is deleted, at most \(p\) further deletions are possible (\(p-1\) for \(k=2\)). Then \(P\) stays strongly connected because successive survivors in cyclic order have gaps at most the internal step bound. For \(k\ge3\), deletion of fewer than \(p\) vertices of \(R_0\) leaves a target at each surviving row. If exactly \(p\) of \(R_0\) are lost, \(P\) is intact and its targets cover \(R_0\), of size \(r>p\). For \(k=2\) each surviving row retains a target. Earlier blocks return by the successive links. At an omitted diagonal a row could lose all \(a\) targets only by spending the entire deletion budget there, leaving its own block intact and able to reach a different row. Finally all surviving \(X_i\) return via \(C\). Each surviving vertex of \(W_k\) retains a successor among \(W_0\), the \(X\)'s and \(C\), and so also reaches \(W_0\). This returns every survivor to the chosen vertex in \(W_1\).

Deleting exactly \(C\) leaves \(S\) strongly connected. The \(X\) chain still leads from every vertex of \(W_k\) to \(R_0\), and every vertex of \(W_0\) still has a predecessor in \(W_k\). No vertex of \(S\) can reach any remaining \(Z_i\), whereas all remaining \(Z_i\) reach \(S\). Thus \(C\) is the unique separating set of size at most \(a\). Every admissible set of boundary at most \(a\) must have that boundary, since deleting its boundary separates it from its exterior. It must contain \(S\), the unique sink strong component after deleting \(C\). As \(\partial S=C\), this proves the atom claim. Uniqueness of the atom does not require uniqueness of the fragment.

### [PROVED] Exact root and last-layer calculations

For \(u\in X_0\), through radius \(j\le k\) the internal endpoints are \(X_1,\ldots,X_j\). A path through \(C\) can first reach \(S\) again at step \(k\), via \(P\to R_0\), adding nothing new. The outside endpoints are precisely \(Z_0,\ldots,Z_{j-1}\), since every link hits the full next block from the full previous one. Thus the ball has size \(jd+j-1\) for \(1\le j<k\) and \(kd-h\) at \(k\). This proves (7).

For \(h>0\), the last small layer is \(j=k\). With \(F=B_{k-1}^+(u)\) one has
\[
 b(F)=d-k+2-h,\qquad b(S\cap F)=d,\qquad
 b(S\cup F)=a-k+2-h,\qquad \Gamma(S\cup F)=V.
\]
Indeed \(S\cap F=X_1\cup\cdots\cup X_{k-1}\) has boundary \(C\cup R_0\), and the union misses exactly \(L\). Submodularity is an equality. The drop goes **below** \(\kappa\), but there is no exterior. The elementary internal estimate in the question holds with equality. Every vertex of \(W_0\) has ball \(kd\), and every vertex of \(W_k\) has backward ball \(kd\), by the full links along the chain. Thus this example specifically falsifies lifting an arbitrary internally good root.

## 3. [OBSTRUCTION] Failure with an admissible union

Use parameters \(v\ge1,\ r\ge kv+1,\ 2\ell>k\) with \(\ell\ge2\). Form a cyclic sequence of \(2\ell\) blocks alternating independent blocks of size \(r-v\) and blocks of size \(r\) carrying internal steps through \(v\). Link each block fully to the next. The case \(v=1\) uses the [earlier G3-O1 construction](../neon_closure_gate3_allq_pb_gbar/report.md). Each internal graph so obtained is strongly connected, \(r\)-regular and QFree\((k)\) by the cyclic advances. Denote its order by \(a=\ell(2r-v)\).

Take \(M\ge k+1\) outer layers, each containing that graph. Link each layer fully to the next cyclically. Then \(d=a+r\), and the graph is QFree\((k)\) by projection of any cycle using an outer link. For \(1\le m\le k\), an \(m\)-exterior vertex forces the preceding \(m\) whole layers to be unoccupied. At the start of the resulting gap an occupied layer pays \(ma\) in boundary. A single full layer attains this bound. For \(m=1\), equality at the minimum cardinality forces a whole layer. Indeed the occupied layer before the gap must have no internal boundary, by the payment of \(a\) in the empty layer. It is internally strongly connected. Hence each layer \(S\) is a genuine \(\kappa=a\) atom.

Take \(u\) in an independent inner block of \(S\). The first \(i\le k\) inner blocks reached after its block have alternating sizes \(r,r-v,\ldots\), while \(i\) full outer layers are reached. Hence \(|B_i^+(u)|=id-\lfloor i/2\rfloor v\). The last small layer is \(j=2\lfloor k/2\rfloor\), and
\[
\begin{aligned}
 |F\cap S|&=(j-1)r-(j/2-1)v, & |F\setminus S|&=(j-1)a,\\
 b(F)&=b(S\cap F)=a+r-v, & b(S\cup F)&=a .
\end{aligned}
\]
The intersection pays for one whole outer layer and the next inner block. The union is \(j\) consecutive full layers. For \(M=k+2\) it has nonempty exterior. This is exact equality in submodularity with **no drop below** \(\kappa\), even though \(F\) genuinely crosses the cut. The proposed internal prefix estimate fails at these roots when \(j\ge4\). For \(j=2\) it holds with equality and the boundary problem remains. With \(M=k+1\), \(t=(k-1)a\) is exactly the threshold of (2), while \((d-1)k-a=t+k(r-1)\). In these examples the internal shortfall is inherited unchanged. For comparison, a root in a size-\(r\) inner block reaches \(kv\) additional vertices within its own block and loses \(v\) on each of the \(\lceil k/2\rceil\) smaller blocks reached. Its surplus is \(\lfloor k/2\rfloor v\) in either direction.

## 4. [OBSTRUCTION] Tiny exteriors, overlapping atoms and powers

### [PROVED] General facts about the functionals

For each \(m\), the closed image preserves unions and maps intersections into intersections. Subtracting cardinality proves submodularity of \(b_m\). Both \(b_m(X)\) and \(\kappa_m\) are nondecreasing in \(m\) where defined. In fact
\[
 b_{i+j}(X)=b_i(X)+b_j(\Gamma^i X),\qquad
 \kappa_{i+j}\ge \kappa_i+\kappa_j .
\]
The latter follows by applying the two minima to an \((i+j)\)-admissible set and its image. There is no general lower bound \(\kappa_m\ge md\) in regular QFree\((k)\) graphs.

For any nonnegative additive weight \(w\) and \(\lambda\ge0\), the tilt \(b_m-\lambda w\) remains submodular. If \(S\) minimizes it on the \(m\)-admissible domain and \(T_m=V\setminus\Gamma^m S\), the same union calculation as (1) gives
\[
 |\Gamma^m Y\cap T_m|\ge\min\{|Y|+\lambda w(Y),|T_m|\}
 \quad(Y\subseteq V\setminus S).
\]
Tilting strengthens expansion **before** saturation. It can also select an extremely small exterior.

### [PROVED] Construction with arbitrarily many overlapping atoms

Take \(r\ge1,\ d\ge(k+1)r+1,\ a=d-r,\ t=kr+1\le a\). Start with a cycle of \(g(k+2)\) independent blocks \(W_i\) of size \(d\), \(g\ge2\). Every \((k+2)\)-nd link is marked, with all other links full. At each marked transition \(U\to W\), independently do the following.

* Use \(r\) disjoint matchings \(i\mapsto i+j\bmod d\), \(0\le j<r\), for the direct link \(U\to W\).
* Introduce blocks \(A,Z\) of sizes \(a,t\), respectively, with \(U\to A\to Z\) full. Use internal steps \(1,\ldots,r\) in \(Z\), and none in \(A\).
* Send \(A_i\) to every column of \(W\) except \(i+j\bmod d\) for \(0\le j<t\). For every omitted pair send \(Z_j\to W_{i+j\bmod d}\), \(0\le i<a\).

Each \(Z_j\) sends to \(a\) distinct columns, and the last rule replaces the missing incoming arcs column by column. Thus every degree in both directions is \(d\). A cycle leaving a single \(Z\) must traverse the long outer cycle. Internal returns in \(Z\) require more than \(k\) steps. The \(k\) full links immediately preceding any marked tail give that tail a backward ball of size \(kd\).

**[PROVED] All admissible cuts of size below \(d\).** Delete fewer than \(d\) vertices. We first check passage across a marked transition. Every surviving \(Z_j\) can reach some survivor of \(W\). If it has lost all \(a\) of its targets, at most \(r-1\) further deletions have occurred. Its \(Z\) remains strong by the cyclic gap argument. Each column of \(W\) had at least \(t-r\ge r\) predecessors in \(Z\) because for a fixed column at most \(r\) offsets give a missing row label \(i\notin[0,a-1]\). Hence there is a surviving exit. Every surviving \(A_i\) has \(d\) original targets in \(W\cup Z\) and thus reaches \(W\) too.

If some \(A\) survives, every survivor of \(U\) reaches all surviving \(A\) and \(Z\). Each survivor of \(W\) has at least one surviving predecessor in \(U\cup A\cup Z\), hence is reached from some survivor of \(U\). If all of \(A\) was deleted, fewer than \(r\) further deletions are possible. The \(r\) direct matchings leave every surviving row and column incident to a surviving edge. In either case every surviving \(U\) vertex can cross to some \(W\) vertex and every surviving \(W\) vertex can be reached from some \(U\) vertex. The intervening full links now make all surviving core vertices mutually reachable. They reach all surviving \(A\)'s and all surviving \(Z\)'s whose associated \(A\) was not entirely deleted.

Apply this to deletion of \(\partial X\) for a nonempty admissible \(X\) with \(b(X)<d\). The surviving core must be contained in \(X\), since \(X\) has no outgoing edge to any survivor outside \(X\). Exactly one whole \(A\) must have been removed, since \(2a>d-1\). Its surviving \(Z\) is strongly connected, since at most \(r-1\) further deletions occurred. No survivor in this \(Z\) can lie in \(X\), else all survivors would be in \(X\). No member of \(Z\) can be in \(\partial X\) either, since only \(A\cup Z\) sends to \(Z\). Thus the exterior is **exactly \(Z\)** and \(\Gamma^2 X=V\). Conversely \(S=V\setminus(A\cup Z)\) has boundary \(A\). This proves \(\kappa=a\) and identifies all one-step fragments.

In particular for \(r=1\) and every \(d\ge k+2\) these are true atoms with \(|T|=k+1\). This is the smallest possible nonempty exterior for **any** regular cut below \(d\), since the exterior has positive internal indegree and contains a directed cycle. The ratio \(|T|/((d-1)k-\kappa)\) goes to zero at fixed \(k\). With arbitrary \(r\) the example attains \(k(d-\kappa)+1\), the proposed inductive bound itself. No stronger general conclusion than that proposed bound can follow just by declaring the cut an atom.

### [PROVED] Exact minimizers at all powers and the tilt threshold

For \(1\le m\le k\), an \(m\)-admissible \(X\) must pay at least \(d\) at each of the first \(m-1\) steps, because any cheaper step leaves at most one more step until saturation. It must pay at least \(a\) at the last step. Hence
\[
                    \boxed{\ \kappa_m=(m-1)d+a=md-r.\ }                 \tag{8}
\]
To see attainment, at each marked link take \(S\) above and remove the \(m-1\) consecutive core blocks ending at \(U\) (none if \(m=1\)). Call the result \(S_m\). The full preceding links restore one block per step until \(S\) is reached, and the next step adds \(A\). Conversely equality forces \(\Gamma^{m-1} X=S\) at some marked link. Any vertex of one of those \(m-1\) blocks reaches \(A\) in at most \(m-1\) steps, so all those blocks must be absent. Equality in cardinality forces \(X=S_m\). The \(g\) different \(S_m\)'s have common core vertices. They are pairwise overlapping atoms, despite the strict deficit in (8).

Write \(n=|V|\). If \(b_m(X)<md\), the final step must cost less than \(d\), hence the exterior is exactly a \(Z\) of size \(t\). Thus
\[
          |X|\le n-md+r-t=|S_m|.
\]
If \(b_m(X)\ge md\), then \(|X|\le n-md-1\). This bound with \(b_m=md\) is attained by removing one vertex of \(U\) and the \(m\) whole core blocks immediately preceding \(U\) from \(V\). The only remaining exterior vertex after \(m\) steps is that one vertex, since the preceding \(m+1\) links are full and unmarked. Consequently for every \(\lambda\ge0\)
\[
 \min_X(b_m(X)-\lambda|X|)
 =\min\{md-r-\lambda(n-md+r-t),\ md-\lambda(n-md-1)\}.
\]
The switch is at \(\lambda=r/(t-r-1)=1/(k-1)\). Below it the winners are exactly the \(S_m\)'s. Above it every winner has singleton exterior. At equality both types win. For degree mass replace \(\lambda\) by \(d\lambda\). Thus even the entire list of radii and these tilts can alternate between heavily overlapping atoms and exhausted exteriors.

## 5. [OBSTRUCTION] Irregular minimizers can miss every witness

Given \(k\ge2\), choose **either** the forward or the backward boundary for the search. There are strongly connected QFree\((k)\) graphs of unbounded minimum degree in both directions such that, simultaneously for \(1\le m\le k\), the following objectives on the corresponding \(m\)-admissible sets have the same **unique** minimizing set \(X_m^*\) at that radius.
\[
 b_m^\pm(X),\qquad b_m^\pm(X)-\lambda|X|,\qquad
 b_m^\pm(X)-\lambda\sum_{u\in X}d^+(u),\qquad
 \frac{b_m^\pm(X)}{\min_{u\in X}d^+(u)}
 \qquad (\lambda\ge0).                                                   \tag{9}
\]
Every vertex of \(X_m^*\) fails both PB and the forward OAI test. The set itself satisfies (5) strictly. A separate layer consists of good roots for both tests and violates (5). In fact the fraction of vertices good for either test can be made arbitrarily small. The two search directions use two variants of the graph. All outdegrees and (5) always refer to the actual forward graph.

### [PROVED] The layer sizes and the exceptional vertex

Choose a jump bound \(b_*\ge2\), write \(N=kb_*+1\), and let \(P\) be cyclic shift on \(N\) coordinates, \((Px)_i=x_{i+1}\). The matrix
\[
             M=I+k\sum_{j=1}^{b_*}P^j
\]
has integer determinant congruent to 1 modulo \(k\), so is invertible over the rationals. Clear denominators and multiply by two to obtain an integer vector \(x\) and integer \(c\ge2\) with \(Mx=c(\mathbf1-N\mathbf e_0)\). Summing gives \(\sum_i x_i=0\). Put
\[
 D=1+\max_i|x_i|,\quad L=100ND,\quad
 a_i=s(L+x_i),\quad s\ge1\ \text{integral},\quad
 l=s(L-D),\quad H_0=s(L+D).
\]
In particular \(l\le a_i\le H_0\), \(l>k\), and
\[
         a_i+k\sum_{j=1}^{b_*}a_{i+j}=NsL+sc(1-N\mathbf1_{i=0}).        \tag{10}
\]
Take layers \(A_i\) of sizes \(a_i\), each with an internal directed cycle through all its vertices. Link fully from each layer to the next \(b_*\) layers cyclically. Add one vertex \(z\).

| Search boundary | Additional full links |
|---|---|
| \(b_m^-\) | \(A_{-b_*},\ldots,A_{-1}\to z\to A_0\) |
| \(b_m^+\) | \(A_0\to z\to A_1,\ldots,A_{b_*}\) |

A passage through \(z\) can be replaced by a direct old link. A closed walk with a positive jump needs total cyclic advance at least \(N\), impossible in at most \(k\) steps. Walks entirely inside a layer cannot return that soon either. The graph is strong, and its minimum in- and outdegrees are at least \(l\).

For an old vertex in \(A_i\), either \(k\)-ball contains every other old layer, exactly \(k\) vertices in its own layer, and possibly \(z\). This follows by decomposing each advance \(1,\ldots,kb_*\) into at most \(k\) allowed jumps. The internal arc contributes \(k\) to \(kd^+\), cancelling the internal ball. By (10), each deficit \(kd^+-|B_k^\pm|\) lies between
\[
 sc(1-N\mathbf1_{i=0})-1\quad\text{and}\quad sc(1-N\mathbf1_{i=0})+k.
\]
It is strictly positive off \(A_0\) among old vertices and strictly negative on \(A_0\). All possible witnesses lie in \(A_0\cup\{z\}\), of relative size at most \((H_0+1)/(NsL+1)\). Letting \(b_*\) grow gives the density assertion. At fixed \(k,b_*\), varying \(s\) makes the deficits off the exceptional layer grow linearly in the minimum degree.

### [PROVED] Optimization over all vertex sets, including partial layers

Denote the constructed graph by \(\mathcal D\). Use the auxiliary graph \(G=\mathcal D\) for the backward search and \(G=\mathcal D^{\rm op}\) with indices negated for the forward search. In both descriptions the search is a **backward** boundary in \(G\), whose added links are from the last \(b_*\) layers to \(z\) and from \(z\) to layer 0. The size bounds persist after relabeling. Put
\[
 p=(m-1)b_*+1,\quad W=A_0\cup\cdots\cup A_{p-1},\qquad
 X_m^*=\bigcup_{i=p}^{N-1}A_i
\]
in these search indices. The old vertices reachable from \(z\) in at most \(m\) steps are exactly \(W\). Every vertex of \(W\) reaches \(A_p\) in at most \(m\) steps. Hence \(X_m^*\) has exterior \(\{z\}\) and boundary \(W\).

If an old vertex in layer \(i\) is exterior to a competitor \(X\), the next \(mb_*\) **entire** layers are absent from \(X\). If there is an occupied old layer, the first one after this gap has at least \(mb_*\) empty predecessors, all in its backward boundary. This works even when that first occupied layer is \(i\) itself. If \(X=\{z\}\), the last \(mb_*\) layers reach \(z\) within \(m\) steps. Thus at least \(mb_*\ge p+1\) full old layers are in the boundary.

Otherwise \(z\) is exterior and \(X\subseteq X_m^*\). Fill any partially occupied layer. This preserves \(z\) as exterior. No new boundary vertex outside that layer is created, since any first entry from elsewhere uses a full link and could already reach an occupied vertex. At least one boundary vertex disappears, by an edge of the internal directed cycle crossing into the occupied part. The degree minimum is unchanged because every vertex of the filled layer has the same outdegree. Thus **all** objectives in (9) improve strictly on filling. This step is needed because an exterior vertex need not exclude its whole own layer.

Now let \(X\subsetneq X_m^*\) be a nonempty union of whole layers. If the first occupied index is greater than \(p\), at least \(p+1\) empty preceding layers pay boundary. If it equals \(p\), all of \(W\) pays boundary. A missing last layer \(A_{N-1}\) also pays, since its advance to \(A_p\) is \(p+1\le mb_*\). If the last layer is present, some missing layer in the tail immediately precedes an occupied one and pays as well. Thus in every remaining competitor case at least \(p+1\) whole old layers are in the boundary.

To compare objectives, old degrees lie between \(b_*l\) and \(b_*H_0+2\), and the latter upper bound includes \(z\). We have
\[
        (p+1)l\, b_*l > (pH_0+1)(b_*H_0+2).                           \tag{11}
\]
Indeed with \(A=sL\), \(\epsilon=1/(100N)\), divide by \(b_* A^2\). The left is at least \((p+1)(1-2\epsilon)\), the right at most \(p(1+2\epsilon)^2\le p(1+5\epsilon)\), using \(1/A\le\epsilon\) and \(p<N\). This proves (11). The competitor has strictly larger boundary and omits strictly more vertices and degree mass than \(X_m^*\), since \(X_m^*\) omits only \(W\cup\{z\}\). Its ratio is at least \((p+1)l/(b_*H_0+2)>pH_0/(b_*l)\). These strict comparisons and filling prove uniqueness for all of (9).

### [PROVED] Direct evaluation of the Lean strict inequality

Return to the actual forward indices. Any nonempty union \(X\) of old layers avoiding \(A_0\) satisfies \(X\subseteq O(X)\) by the internal cycles. Write \(n=NsL+1\). If \(O(X)\) covers all old layers, its margin in (5) is at least \((k-1)(NsL-|X|)-1>0\). Otherwise, just before a missing old image layer choose the last occupied layer \(A_j\) in cyclic order. The next \(b_*\) layers are disjoint from \(X\) and lie in \(O(X)\). By (10),
\[
 k|O(X)|-(k-1)|X|-|H(X)|
 \ge |X|+k\sum_{\nu=1}^{b_*}a_{j+\nu}-n
 = |X|-a_j+sc-1>0.
\]
This applies to every \(X_m^*\). In contrast \(H(A_0)\) covers all old layers. One-step jumps can be preceded by an internal step, and two internal steps cover \(A_0\) itself. Thus the margin at \(A_0\) is at most \(k-sc(N-1)<0\), allowing even an extra image vertex \(z\). The search rule misses the failing set even though it exists explicitly.

**[OBSTRUCTION] Logical limit.** This disproves the rule that one of these minima must furnish a witness on every QFree graph, even if one tries all radii and all the stated tilts. It does not disprove a rule using additional identities of an arc-minimal hypothetical counterexample.

## 6. [PROVED] Deterministic replay

Run from the repository root.

```bash
python3 -B -W error research/dag_ch/astra_c5_atoms_allq_pb_oai/verify_astra_c5_atoms.py
```

The [standalone verifier](verify_astra_c5_atoms.py) uses Python integers, bitsets and rational Gaussian elimination. The recorded run exited **0 with zero warnings**. Counts are checks or instances as described. Overlapping categories are not added together.

| Status | Check | Exact result |
|---|---|---|
| [PROVED] | All labeled oriented graphs of orders 2 through 4 | 759 graphs, 1,907 QFree graph-radius pairs at radii 2 through 4 |
| [PROVED] | All minimum fragments in that census | 14,504 tests of (1), 15,994 root transfers |
| [PROVED] | Direct regular adjacency matrices | 57 graphs, 33,617 roots, 769 PB-bad and 937 OAI-bad roots |
| [PROVED] | Selected regular fragments, including every marked transition in §4 | 28,404 root transfers, 2,413 saturated identities, 168 failures to lift internally good roots |
| [PROVED] | §2 with \(2\le k\le8\), \(r=2k+2\), \(a=(k+1)r+1\), \(h=0,1,r-k-1\) | 21 structural cut checks, 129 additional nonseparating deletions, 1,428 root-radius equalities and 252 uncrossings |
| [PROVED] | §3 with \(2\le k\le6\), \(v=1,\ r=k+1,\ M=k+1,k+2\) | 40 outer power equalities and 40 roots leaving the union at \(\kappa\) |
| [PROVED] | §4 with two or three marked transitions | 210 power and tilt equalities, 129 overlapping atom pairs |
| [PROVED] | Independent enumeration of all deletions of size at most 3 in the 44-vertex §4 graph at \(k=2,r=1,d=4,g=2\) | 14,235 deletion sets, exactly 2 separating cuts, both predicted |
| [PROVED] | §5, both directions, \(2\le k\le14\) and additional jump bounds through 11 | 64 graphs, 1,246 root types, 460 radius certificates, 64 strict-inequality failures on layer zero |
| [PROVED] | Exhaustive admissible whole-layer comparisons on the smaller §5 quotients | 62,878 strictly dominated competitors and 31,682 strict-inequality checks inside the selected tails |
| [PROVED] | Large-degree PB tests with independent clones | 520 cycle-power and 520 D21 instances, 68,640 root types, 27,238 PB-bad types, maximum order 47,333 and maximum minimum outdegree 2,267 |

**[PROVED] Interpretation of the computation.** All regular examples were checked with explicit arcs, both degree sequences, strong connectivity and positive-length balls without erasing returns. The §2 cut checks inspect the structural hypotheses of the proof and selected deletions. Only the indicated §4 instance exhausts all small deletions. The verifier recomputes the internal balls using restricted adjacency. It does not count walks that exit and return as internal walks.

In §5 the exact quotient on whole layers has a self-image at each old layer because the internal cycle permutes the layer. To test individual roots, remove those self-images, use the old-layer sizes for other layers and add exactly \(k\) same-layer endpoints and one internal successor. This distinction is essential. The exhaustive sets use \(b_*=2\), \(s=1\), \(2\le k\le6\) and the additional pairs \((k,b_*)=(2,3),(2,6),(3,4)\) with \(s=7\), in both directions. Partial layers are disposed of analytically in §5.

The extra PB tests use \(k=2,\ldots,14\), jump bound \(j\in\{1,2,3,5,9\}\), \(kj+1\) cyclic positions and eight deterministic positive multiplicity profiles. The one-type base uses jumps \(1,\ldots,j\). The three-type [D21 base](../neon_ch_closure_allq_l02_pb/verify_allq_l02_pb.py) uses types \(0,1,2\) with within-position arcs \(0\to1\to2\) and all positive-jump pairs except \(0\to2\). The positive jumps cannot wrap within \(k\) steps and the zero-jump arcs are acyclic. Positive walks project to the base and lift with arbitrary clones at either end. Thus sums of clone counts give the exact unweighted degrees and backward balls. The tests include the profiles \((\max(1,5(k-2)),25,6)\) and \((10k,20,9)\).

**[OPEN]** Zero PB counterexamples appeared in the tested families. This is a finite negative search result. The parametric proofs, including uniqueness of the minimizers, do not rely on extrapolation from the verifier.

## 7. [OPEN] Lean formalization notes and remaining target

No Lean files were changed and no Lean, Lake or Colab job was run. The proofs above are mathematical proofs. The following is a proposed formalization order.

1. Use `closedOutBall` and `closedOutBall_step_subset` from [MultiRootBounds.lean](../../../LeanCH/DATG/MultiRootBounds.lean) and the relation-level walk definitions in [AllQOAIAndL02.lean](../../../LeanCH/DATG/AllQOAIAndL02.lean). The cubic `s23_outClos` and `s23_outBdry_submod` are private in [ThreeRegAllKPBAndIntervalPE.lean](../../../LeanCH/DATG/ThreeRegAllKPBAndIntervalPE.lean). Only union preservation and disjoint cardinality sums are needed for (1).
2. State (1) first with the local hypothesis that no admissible superset lowers boundary. Split on whether \(\Gamma(S\cup Y)\) is universal. For (2) iterate closed singletons, intersect with \(C\) and \(T\), and prove the minimum recurrence by induction. In Lean keep the saturated identity subtraction-free as
   \[
   |B_k^+(u)|=|B_k^{D[S],+}(u)|+R+c_k+t.
   \]
   Use an edge relation restricted at both ends to \(S\) for the internal ball. An intersection with the ambient ball would erase \(R\). Reverse the relation before instantiating (6).
3. For §§2–4 use a finite disjoint sum of block indices and local `Fin` labels. Isolate the cyclic-interval filling lemma by partitioning the \(d^2\) slots into intervals of length at most \(d\) and mapping slots to their residues modulo \(d\). Prove no short closed walk by cyclic advance and case separation on block transitions. For cut minimality work with a deleted finset and prove reachability via surviving full links. Then specialize deletion to the boundary of any competing set. The exceptional cases to retain are \(P=C\) at \(k=2\), exhausted last block, and an omitted diagonal with only one survivor. For §4 telescope the closed images and use the two-step saturation lemma before minimizing the tilt.
4. For §5 prove the integer perturbation lemma by reducing the determinant identity modulo \(k\), then use a rational inverse and a common denominator. Work with the support of a finset of clones and prove the filling lemma before reducing to layer unions. Use `kOutShellUnion` for (5), including overlaps of length-one and longer images. Establish the mass ordering by cross-multiplying (11) with positive denominators.

**[OPEN] What would still close the argument.** For the forward induction, (2) solves transfer up to the exact threshold. Beyond it, one must find a fragment and an internally good root whose surplus, reentries and extra boundary contacts together cover \((k-1)e-t\), or use different data. For the backward irregular problem (6) also requires accounting for the difference between incoming and outgoing exposure. The constructions show why neither arbitrary internal witnesses nor the optimizing sets in (9) alone guarantee this. They do not exclude a selection argument that uses several roots together or exploits additional minimal-counterexample structure.

