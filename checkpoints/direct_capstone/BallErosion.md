# Reverse cuts for the all-radius deletion inequality

Let $D$ be finite and strongly connected, with at least two vertices. Write $R=D^{\rm op}$, $O_T(S)=N_T^+(S)$ and $B^T_j(S)$ for the positive walk image of lengths at most $j$. For a proper nonempty $S$ in $D$ put $X=O_D(S)$. The deletion inequality at $S$ says
$$
 |B^D_{q-1}(X)\setminus X| < (q-1)|X\setminus S|. \tag{1}
$$

**Exact cut formulation.** Call $W$ closed if it contains every $x$ with $O_R(x)\subseteq O_R(W)$. Write $k(W)=|O_R(W)\setminus W|$. Define $W_0=W$ and $W_{j+1}=\{x\in W_j:O_R(x)\subseteq W_j\}$. A violation of (1) exists if and only if some nonempty proper closed $W$ with $O_R(W)\ne V$ has
$$
 |W|-|W_{q-1}|\ \ge\ (q-1) k(W).                                      \tag{2}
$$
Indeed $X=V$ has negative score in (1), and $X\ne\varnothing$ by strong connectivity. For all other image sets the complement $W=V\setminus X$ is closed. Holding $W$ fixed, the largest source is $S'=V\setminus O_R(W)$, since these are precisely the sources with all out-neighbors in $X$. This saturation keeps $X$ unchanged and minimizes $|X\setminus S|$. Conversely every admissible closed $W$ gives this $S'$ with image $V\setminus W$. Each erosion discards the vertices with a reverse walk of at most one more step to $V\setminus W$, so $B^D_{q-1}(X)\setminus X=W\setminus W_{q-1}$ and $X\setminus S'=O_R(W)\setminus W$.

**The last interior on a maximal support.** Assume $D$ is maximal $q$-free. For any nonempty $X$ put $P_X=\{h:X\subseteq O_D(h)\}$, $P_X^*=\{h:X\subseteq\{h\}\cup O_D(h)\}$ and $S_X=\{u:O_D(u)\subseteq X\}$. Then
$$
 B^D_{q-1}(X)=V\setminus P_X^*,\qquad B^D_{q-1}(X)\setminus X=V\setminus(X\cup P_X).
$$
In fact a distinct $h$ cannot be reached from $x$ in $1,\ldots,q-1$ steps exactly when $h\to x$, by maximality and $q$-freeness. Also $x$ cannot return to itself in that interval. This gives both identities; $P_X^*\setminus P_X$ is either empty or the unique vertex of $X$ pointing to all other members of $X$. Consequently the final eroded interior of $W=V\setminus X$ equals $P_X$. The capped growth condition $(q-1)|S|+|B^D_{q-1}(X)|<q|X|$ for all $S$ with this image is exactly
$$
 n+(q-1)|S_X| < q|X|+|P_X^*|
$$
when $X$ is a proper nonempty image, and the full image always satisfies growth for a proper source. This formula applies to the completed transitive blowup in the literal reduction. On a completed $r$-out-regular support, $|X|>r$ forces $P_X=\varnothing$. If $|X|=r$ and $X$ is an image then $P_X=S_X$ is exactly the class of vertices with row $X$.

**A minimum-boundary witness.** Let $\kappa$ be the minimum of $k(W)$ over all nonempty $W$ with $O_R(W)\ne V$. An inclusion-maximal minimizer is closed. Adding any vertex whose row is already covered preserves $O_R(W)$ and cannot increase the boundary. If this minimizer has $|W|\ge (q-1)\kappa$, then it witnesses (2). In fact for each nonempty $W_{j+1}$ its external boundary lies in $W_j\setminus W_{j+1}$ and its image is proper, so this layer has at least $\kappa$ vertices. If an erosion empties the set early, the total discarded is $|W|$.

There is also a rooted bound that counts the root. Assume $D$ is $q$-free and put
$$
 \kappa_v=\min\{k(W): v\in W,\ v\notin O_R(W)\}.
$$
The closed radius-$j$ ball in $R$ about $v$ qualifies for $0\le j\le q-2$. Thus each exact reverse distance layer $2,\ldots,q-1$ has at least $\kappa_v$ vertices, and these layers, together with $v,N_R^+(v),N_R^-(v)$, are pairwise disjoint. Consequently
$$
 n\ \ge\ 1+d_D^+(v)+d_D^-(v)+(q-2)\kappa_v.                          \tag{3}
$$
The alternative choice $W=V\setminus N_R^-(v)$ contains $v$ after $q-1$ erosions. Each eroded set has image missing $v$, and each layer is at least $\kappa$. This gives $n\ge 1+d_D^+(v)+(q-1)\kappa$. In particular $\kappa=\delta_D^+$ implies literal $n\ge q\delta_D^++1$. For $q=3$, $n=3r$, and $r$-out-regular $D$, a high-indegree vertex $v$ would therefore satisfy $r-\kappa_v\ge d_D^-(v)-r+1$.

**Where a minimum-fragment argument stops.** Suppose $\delta_D^+\ge r\ge1$ and every proper induced digraph satisfies literal $\mathrm{CH}(q)$. Write $n=qr+\eta$. For any eligible $W$ with $k=k(W)<r$, put $K=O_R(W)\setminus W$ and $J=V\setminus(W\cup K)$. Some vertex is missing from $O_R(W)$. All its at least $r$ predecessors in $R$ lie outside $W$, so $J$ is nonempty. There are no arcs from $J$ to $W$ in $D$. Thus $D[J]$ has minimum outdegree at least $r-k$ and proper-child CH gives
$$
 |J|\ge q(r-k)+1,\qquad |W|\le(q-1)k+\eta-1.                         \tag{4}
$$
At $n=qr$, every fragment of boundary $k<r$ is too small for (2), irrespective of its eroded core. This identifies an exact restriction on any plan using (2): a successful fragment must have boundary at least $r$, even though (3) forces the global minimum boundary below $r$ on a counterexample.

The nine-vertex prime maximal 3-free graph with bit rows $[6,68,72,400,35,199,392,257,17]$ separates the two mechanisms at positive slack. It has $r=2$ and a unique minimum-boundary set $W=\{5\}$ with $\kappa=1$ and score $-1$ in (2). The closed $W=\{1,2,5,6\}$ has external boundary $\{0,4\}$ and successive interiors $\{6\},\varnothing$. It attains equality in (2), with forward source $\{3,6,7,8\}$. The score of this larger cut comes from both erosion layers.

**Sharp cutoff for the forward witnesses.** For $q$-free $D$ under the same hereditary hypothesis, every proper nonempty $S$ has
$$
 |B^D_{q-1}(X)\setminus X|-(q-1)|X\setminus S|\ \le\ n-qr-1.          \tag{5}
$$
To prove this, set $I=S\cap X$, $e=|X\setminus S|$. If $I$ is nonempty then $|I|\ge q(r-e)+1$, by proper-child CH when $e<r$ and by nonemptiness otherwise. Bounding the first term by $n-|X|$ proves (5). Equality requires and suffices that $B^D_{q-1}(X)\setminus X=V\setminus X$ and $|I|=q(r-e)+1$. In this case the minimum outdegree inside $I$ is exactly $r-e$, again by proper-child CH. If $I$ is empty, $e\ge r$. When $e>r$ even the bound $n-qe$ is strictly below (5). When $e=r$ every row of $S$ equals $X$, and $q$-freeness makes all of $S$ unreachable in at most $q-1$ steps from $X$. The score is at most $n-qr-|S|$. Equality in (5) on this branch requires and suffices that $S=\{v\}$ with $d^+(v)=r$ and $B^D_q(v)=V\setminus\{v\}$. In particular, at $n=qr+1$ these two equality conditions describe every violation of (1).

[The exact checker](check_ball_erosion.py) compares the forward and reverse scores, the sharp cutoff, rooted boundaries and successive erosions on the circle and substitution controls and on asymmetric maximal supports.
