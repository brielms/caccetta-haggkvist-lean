# Simultaneous representatives for overlapping cyclic children

Let $D$ be $r$-out-regular, $\Gamma(S)=N^+[S]$, and put $h(S)=r-|\Gamma(S)\setminus S|$ for nonempty $S$. The argument applies at any cutoff $q\ge2$. Its only graph-theoretic induction premise is
$$
q h(S)\le |S|-1\qquad(\varnothing\ne S\subsetneq V). \tag{1}
$$
In a least-order literal counterexample each vertex of $S$ has at least $h(S)$ internal successors, so CH on the proper child gives (1). If $h(S)\le0$ it is automatic.

**Simultaneous quota theorem.** When $n=qr$ there is one partition $V=B_1\sqcup\cdots\sqcup B_q$ into sets of size $r$ with
$$
|B_a\cap S|\ge h(S)\quad \text{for every nonempty }S\subseteq V,\ 1\le a\le q. \tag{2}
$$
In fact each class is an endpoint set for $r$ vertex-disjoint directed paths from **any** $r$ prescribed starts, with paths of length zero at common vertices. On a 3-free support, a terminal component $C_i$ of $D[N^+(i)]$ at a high-indegree pivot has exterior successors only in $Z_i$. Thus $h(C_i)\ge e_i-r+1$ at $n=3r$. Equation (2) gives each of the three classes at least this many representatives in **each actual child**, with the same partition for all pivots.

There is a stronger version with distinct representatives for different parents. For any ordered family $S_1,\ldots,S_m$ of nonempty child sets put $U_0=\varnothing$ and $U_j=S_1\cup\cdots\cup S_j$. Define the integer overlap charge
$$
\nu(S)=\max_{\mathcal P\ {\rm partition\ of}\ S}\sum_{T\in\mathcal P}h(T),
\qquad \nu(\varnothing)=0. \tag{3}
$$
Singletons have zero charge. For each class $B_a$ there are **disjoint** allocations to the different $S_j$, lying in $B_a\cap S_j$, of sizes
$$
d_j=\big[\nu(S_j)-\nu(S_j\cap U_{j-1})\big]_+. \tag{4}
$$
In particular if no overlap contains a deficient subset ($h>0$), the full quotas $h(S_j)$ are simultaneously payable in all $q$ classes. An overlap of many vertices can have charge zero. A positive charge identifies an actual deficient subset within that overlap.

For example, any sequence of minimal deficient children in which each introduces a fresh vertex admits $q$ mutually disjoint systems of distinct representatives. The intersection with earlier children is a proper subset of a circuit, so its charge is zero. If the joint union is proper its order is at least $qm+1$ by (1) and (3). In particular two distinct minimal children of order $q+1$ meet in at most one vertex when their union is proper.

## The neighborhood matroid

On the ground set of tail vertices put $f(S)=|\Gamma(S)|-r$ for $S\ne\varnothing$, and $f(\varnothing)=0$. It is nondecreasing, is submodular on intersecting sets, and has $f(\{v\})=1$. Call $I$ independent if $|I\cap S|\le f(S)$ for every nonempty $S$. Equivalently it suffices to check subsets of $I$ by monotonicity of $f$.

These independent sets form a matroid $M$ with rank
$$
\rho(S)=\min_{\mathcal P\ {\rm partition\ of}\ S}\sum_{T\in\mathcal P} f(T).
$$
Here is a proof of both assertions. Choose a maximal independent $I$ in $S$. Every $e\in S\setminus I$ belongs to a subset $T\subseteq S$ tight for $I$, by the failure to add $e$ and integrality. Each member of $I$ is a tight singleton. Intersecting tight sets have tight union, by submodularity on intersecting sets and modularity of $|I\cap T|$. Thus the maximal tight sets partition $S$. On that partition the sum of $f$ is exactly $|I|$. Every independent set in $S$ has size at most the sum for any partition. This gives the rank formula and equal size of all maximal independent sets in every restriction, hence the augmentation axiom. In particular $\nu(S)=|S|-\rho(S)$ is nondecreasing and supermodular.

The minimal deficient sets are exactly the matroid circuits. Each has $h(C)=1$, since deleting a single vertex leaves an independent set of size $|C|-1$ and $f$ is nondecreasing. Each is strongly connected. A terminal component inside it has exterior boundary contained in that of $C$ and so would be a smaller deficient set. A dependent intersection of two actual children thus yields a common cyclic set to which the shared-parent inequality (11) of [ChildSlack](ChildSlack.md) applies. For a larger family, a circuit in $S_j\cap U_{j-1}$ can draw vertices from several earlier children.

## Proper-child induction and the common partition

On a proper nonempty $S$, apply (1) on each part of a partition attaining (3). This gives $q\nu(S)\le |S|-1$. On all of $V$, the one-part partition gives $h(V)=r$. Every partition into $k\ge2$ parts gives at most $(n-k)/q<r$. Thus $\nu(V)=r$ and $\rho(V)=n-r$. The dual matroid $M^*$ has rank $r$ and
$$
\rho^*(X)=r-\nu(V\setminus X),\qquad
q\rho^*(X)\ge |X|+1\quad(\varnothing\ne X\subsetneq V).
$$
Equality $q\rho^*(V)=|V|$ holds on the whole ground set.

For completeness, $|X|\le q\rho^*(X)$ for every $X$ partitions the ground set into $q$ independent sets. Maximize the union of $q$ disjoint independent color classes. If some elements remain uncolored, let $U$ comprise all elements that can be made uncolored by exchanging one uncolored element with a colored one while preserving independence. Allow zero or more exchanges. In any reachable coloring an uncolored $x$ cannot be added to a class $I$ by maximality. The unique circuit in $I\cup\{x\}$ contains only elements of $U$, because exchanging any other member for $x$ makes that member uncolored. Thus $x$ belongs to the span of $I\cap U$ in every class. Along each exchange this span stays fixed, since the exchanged circuit lies in $U$. Every $x\in U$ can be left uncolored in a reachable coloring, so the initial $I\cap U$ spans $U$ for each class. Each contributes exactly $\rho^*(U)$ colored elements; at least one member is uncolored. This contradicts $|U|\le q\rho^*(U)$. The resulting $q$ classes each have size $r$, so they are dual bases.

For each $B_a$, its complement is independent in $M$. Hence $|B_a\cap S|\ge\nu(S)$ for every $S$, proving (2). For a subfamily of (4) taken in its original order, the intersection with the preceding union can only shrink. Supermodularity and monotonicity of $\nu$ show that each new set increases the union nullity by at least $d_j$. Each $B_a$ consequently has at least $\sum d_j$ representatives in the union of any subfamily, summing over that subfamily. Hall's theorem, with $d_j$ copies of each demand, gives (4).

To get the paths, take any $r$ starts $R$. For $I=V\setminus B_a$ each nonempty $T\subseteq I$ has $|\Gamma(T)|\ge |T|+r$. Even after all heads in $R$ are removed, Hall matches $I$ bijectively to $V\setminus R$ on closed outgoing incidences. The nontrivial path components of this bijection go from $R\setminus B_a$ to $B_a\setminus R$. All other components can be discarded, with trivial paths added on the common vertices. Every nontrivial path step is an actual arc.

## Every minimal failure of the rank budget has a single cyclic union

Consider any family of **distinct** minimal deficient sets, retaining each parent label. Repeated uses of an identical set are the shared-child case. The rank test for one distinct representative per member in each class is $|\mathcal F'|\le\nu(\bigcup\mathcal F')$ for all subfamilies $\mathcal F'$. Sufficiency follows from Hall and $|B_a\cap S|\ge\nu(S)$. If this test fails, take an inclusion-minimal failing family of size $m$ and write $U$ for its union. Then
$$
m\ge3,\qquad h(U)=\nu(U)=m-1,\qquad
|\Gamma(U)\setminus U|=r-m+1. \tag{5}
$$
The induced digraph on $U$ is strongly connected. Every $x\in U$ belongs to at least two distinct members. When $U\subsetneq V$,
$$
\sum_{C\in\mathcal F}(|C|-q-1)\ \ge\ (q-1)(m-2). \tag{6}
$$
Indeed two distinct circuits have joint nullity at least two by supermodularity and independence of their proper intersection. Omitting any one of $m$ gives joint nullity at least $m-1$, so $\nu(U)=m-1$. If a removed circuit had a private vertex, adding it back would raise nullity by at least one, which is impossible. To see $h(U)=\nu(U)$, take a partition attaining the rank formula on $U$. Equality forces both $\rho(T)=f(T)$ on every part and $\rho(U)=\sum\rho(T)$. Such a partition cannot split a circuit: independent subsets chosen in each part extend to bases there, whose union spans $U$ and has exactly $\rho(U)$ elements. If the partition had two or more parts, every part would therefore be a union of a proper subfamily. Summing their passing rank tests would give $m\le\nu(U)$. Thus the one-part partition attains the rank, as claimed. The intersection graph of the listed circuits is connected as well: if it split into disjoint unions, supermodularity on these disjoint vertex sets and minimality of the failing family would again give $\nu(U)\ge m$. Strong connectivity follows by joining the strongly connected circuits at their common vertices. Finally $|U|\ge q(m-1)+1$ by (1). Counting the two memberships of every vertex yields (6).

In particular for $q\ge3$ distinct minimal children of order $q+1$, each contained in a pivot's $r$ successors, always have $q$ disjoint systems of distinct representatives at $n=qr$, with arbitrary overlaps. The left side of (6) is zero. If $U=V$, (5) gives $m=r+1$ and counting two memberships instead gives a lower bound of $(q-1)(m-2)-2$, still positive since $r\ge q+1$. For general child orders (5) and (6) retain the cyclic union and quantify the extra order a failure needs. A failure of this sufficient rank test does not itself rule out a particular allocation.

## The parent labels on a minimal failing union

[Localized parents](LocalizedParents.md) extends the matroid to minimum outdegree $r$ and makes the full exterior a common predecessor set after maximal completion.

The following head inequality keeps arbitrary positive integer quotas $k_j\le\nu(S_j)$ on actual children $S_j\subseteq N^+(i_j)$ in a 3-free graph. Take a minimal subfamily whose sum $K=\sum_j k_j$ exceeds $\nu(U)$ on its union $U$. Put $\Delta=K-\nu(U)>0$, $H=\Gamma(U)$, and $U_{-j}=\bigcup_{k\ne j}S_k$. Proper subfamilies pass, so $1\le\Delta\le\min_j k_j$. Supermodularity gives
$$
\nu(S_j\cap U_{-j})\ \ge\ \Delta+\nu(S_j)-k_j \qquad\text{for every }j. \tag{7}
$$
Thus **every parent** of a minimal failure contains a dependent overlap. If the children are strongly connected then so is $U$: separating the family into disjoint vertex unions would make the passing subfamily budgets add by supermodularity.

Choose any dual basis $R$ of the restricted matroid $M|_U$, so $|R|=K-\Delta$. For **every nonnegative head price** $\beta$,
$$
\sum_j k_j\,\beta(N^-[i_j])
+\sum_{x\in R}\beta(\Gamma(\{x\}))
+\Delta\,\beta(H)\ \le\ K\beta(V). \tag{8}
$$
To prove this pointwise, fix $h\in H$, put $F_h=U\cap N^-[h]$, and collect the parent labels $J_h=\{j:h\in N^-[i_j]\}$. Each $S_j$ for $j\in J_h$ misses $F_h$ by the loop, digon and triangle exclusions. At least one child hits $F_h$, so the passing **proper** subfamily condition gives $\sum_{j\in J_h}k_j\le\nu(U\setminus F_h)$. The primal complement $U\setminus R$ is a basis for the restriction. Consequently $|R\setminus F_h|\ge\nu(U\setminus F_h)$, proving the head inequality. Off $H$ only the parent terms can occur, with total at most $K$. This proves (8) including when the children have no common vertex.

If all $S_j$ are connected in the matroid restriction sense, the rank-partition proof of (5) gives $h(U)=\nu(U)=K-\Delta$. Indeed a rank-additive partition cannot split a connected member, and the passing proper subfamilies preclude a split between members. Any original child can first be divided into its matroid components: nullity is additive across them, so its positive quota can be assigned integrally among the positive-nullity components, retaining the parent label. The union of each such component's circuits is strongly connected in the digraph. This subdivision can introduce successors elsewhere in the parent's bank. Their cost can be tracked exactly.

At $n=3r$ let $A_j=N^+(i_j)$, $Z_j$ be the nonneighbors of $i_j$, and $\delta_j=e_{i_j}-r$. For any nonempty marked $S_j\subseteq A_j$ write $t_j=|N^+(S_j)\cap(A_j\setminus S_j)|$. All exterior successors of $S_j$ lie in $A_j\setminus S_j$ or $Z_j$, giving
$$
|Z_j\setminus\Gamma(S_j)|=h(S_j)-\delta_j-1+t_j. \tag{9}
$$
All nonedges from $i_j$ to $V\setminus H$ are included on the left. For a terminal child of $D[A_j]$ one has $t_j=0$. When $h(S_j)=\delta_j+1$ the parent is therefore adjacent to **every other vertex** of $V\setminus H$. For a circuit inside that terminal child $h(S_j)=1$, so each missing exterior adjacency uses a successor in the original terminal child outside the circuit, with a further deduction of $\delta_j$. This places the parental cut and the exterior size from (5) on the same labelled vertices.

## Prescribed labels and the equality controls

At $n=qr$ arbitrary prescribed distinct vertices $v_1,\ldots,v_q$ may be placed in different classes. Give color $j$ the matroid obtained by contracting $v_j$ and restricting to the unmarked vertices. The exchange proof above works for different color matroids whenever $|X|\le\sum_j\rho_j(X)$. For unmarked $X$ put $a=|\{v_j:v_j\in\operatorname{cl}_{M^*}(X)\}|$. Adding these $a$ marked vertices to $X$ preserves its rank, so $|X|+a\le q\rho^*(X)$. This is precisely $|X|\le\sum_j(\rho^*(X\cup\{v_j\})-1)$, as needed. Restore the preassigned vertices after coloring.

At $n=qr+1$ the one-part partition is still the unique maximizer on $V$, and (1) gives $q\rho^*(X)\ge |X|$ for every proper $X$. Delete **any prescribed vertex** before coloring. This gives $q$ disjoint dual bases covering the rest, still with (2), (4) and the directed linkage property on the original graph. On the tight circle every proper union of closed circular $r$-successor intervals either fills $V$ or expands its set of roots by at least $r$. This follows by summing the first $\min(r,\text{gap length})$ missing vertices after each run. Its matroid is uniform of rank $n-r$. On the regular Cantor substitutions take an intact fiber $F$ of size $qd+1$ and internal outdegree $d$. Its members share $r-d$ exterior heads, hence $h(F)=d$. Prescribe the omitted vertex in $F$. All $q$ quotas of $d$ in $F$ are equalities, since exactly $qd$ vertices remain there. This also applies to regular hybrids at each such fiber.

For $n<qr$, (1) gives $q\rho^*(X)\ge |X|+(qr-n)+1$ on every proper nonempty $X$, while $\rho^*(V)=r$. Color the ground set into $q$ independent classes and extend each to a dual base. These bases cover $V$ using exactly $qr-n$ repeated slots in total, and each still has the quota and linkage properties. Applying (1) and (3) to $V\setminus\{v\}$ gives $q(r-1)\le n-2$ because deleting one vertex can decrease nullity by at most one. Thus there are at most $q-2$ repeated slots.

The outstanding case for the full child quotas in (4) requires a circuit inside the intersection with earlier children. The two-parent case provides parents pointing to the entire circuit. For a circuit covered in pieces by several earlier children their parent intersection can be empty. Equations (5)–(9) retain the joint cyclic set, its actual parents and the price of every uncovered exterior adjacency. An additional argument relating this labelled cut or the disjoint directed linkages to a forbidden short cycle is needed for literal CH.

A precise sufficient exit at $q=3$ is one high-indegree pivot $i$ with $\rho(N^+(i))=r$. Independence then gives $|\Gamma(N^+(i))|\ge2r$, while triangle-freeness makes this set disjoint from the at least $r+1$ vertices of $N^-[i]$. A proof using the new partition must therefore exclude the configuration in which every high pivot carries a circuit, or derive the short cycle by another route. The partition and linkage results alone are compatible with short cycles in the incidence control below.

The companion checker verifies all 510 proper nonempty sets and all 252 prescribed-start path matchings on a nine-vertex incidence control with crossing circuits. This control has directed triangles and satisfies (1). Its three circuits with masks $15,120,119$ have union of order seven and nullity two; they attain (5) and (6) with empty common intersection. The equality checks use the circles at $q=3,4,5$ and every choice of omitted vertex in $C_4[C_4]$.
