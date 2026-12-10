# The exact growth score on transitive fibers

Fix a loopless finite digraph $D$, $q\ge2$, and a transitive blowup $G$ of block size $m\ge2$. Write $B_k$ for the union of the positive walk images of lengths $1,\ldots,k$. For a $q$-free graph these agree with the positive-distance balls. For a nonempty proper base support $S$, put
$$
 N=N_D^+(S),\quad I=S\cap N,\quad H=S\setminus N,\quad E=N\setminus S,\quad
 F=B_{q-1}(N)\setminus N,\quad R=N\setminus B_{q-1}(N).
$$
All neighborhoods and balls in these definitions are in $D$. Define the covering cost
$$
 \tau(S)=\min_{J\subseteq H}\left(|J|+|R\setminus N_D^+(J)|\right).
$$
A selected source costs one and covers its successors in $R$. Each remaining vertex in $R$ costs one. Since every vertex in $N$ receives from $S$, and successors of $I\subseteq N$ lie in $B_{q-1}(N)$, every member of $R$ receives from $H$. Hence $0\le\tau(S)\le\min(|H|,|R|)$.

**Fixed-support theorem.** For $X=N_G^+(U)$ and $Y=B_{q-1}(X)$ in the blowup, the exact maximum over subsets projecting onto $S$ is
$$
 \max_{\pi U=S}\big((q-1)|U|+|Y|-q|X|\big)
 =m\big(|F|-(q-1)|E|\big)+(q-1)|H|-\tau(S).                         \tag{1}
$$

To see this, let $k_h$ be the number of positions at or above the least occupied index in the fiber at $h\in H$, and let $J=\{h:k_h\ge2\}$. The image $X$ contains the entire fiber on $N$, the final $k_h-1$ positions on each $h\in H$, and nothing else. Thus filling $U$ to its complete fiber on $I$ and its final $k_h$ positions on $H$ leaves $X,Y$ fixed. Write $d(U)$ for the number of positions added by this filling operation.

All fibers on $F$ lie in $Y$, because every positive base walk out of $N$ lifts with arbitrary endpoint index. Each fiber on $N$ contributes at least its final $m-1$ positions by internal transitive arcs. The first position is also reached whenever the base vertex lies in $B_{q-1}(N)$ or in $N_D^+(J)$. These alternatives are exhaustive. A walk to the first position must change blocks. If it starts over $J$ and uses two or more inter-block steps, its first such step lands over $N$, leaving at most $q-2$ steps. The only other projections of $Y$ lie in $H\setminus F$, where only internal steps contribute, giving $\max(0,k_h-2)$ positions per fiber. In particular, the exact count missing from the full fibers on $N$ is $|R\setminus N_D^+(J)|$.

Substituting these counts gives the score of each individual $U$,
$$
\begin{aligned}
 (q-1)|U|+|Y|-q|X|
  ={}&m\big(|F|-(q-1)|E|\big)+(q-1)|H|\\
     &-|J|-|R\setminus N_D^+(J)|-(q-1)d(U)
       -\sum_{h\in H\cap F}\max(0,k_h-2).
\end{aligned}
$$
For any minimizing $J$, choose all positions on $I$, the top two on $J$, and only the top position on $H\setminus J$. This attains (1). In general equality holds precisely when $J$ minimizes the covering cost, $d(U)=0$, and $k_h\le2$ for $h\in H\cap F$. Active fibers in $H\setminus F$ may have any occupied suffix of length at least two.

**Consequences for the reduction.** For every $m\ge2$, strict growth at all proper blowup subsets implies the base deletion inequality $|F|<(q-1)|E|$ at each nonempty proper $S$. Indeed the correction $(q-1)|H|-\tau(S)$ is at least $(q-2)|H|\ge0$. Conversely, if the base deletion inequality holds, its integer deficit is at least one. Taking $m>(q-1)|V(D)|$ makes (1) strictly negative at every proper support. If $D$ has positive indegree, a proper $U$ with full projection has $X=V(G)$ and automatically satisfies strict growth. Thus for this choice of $m$ the two universal conditions are equivalent. For an individual support with gap $\delta=(q-1)|E|-|F|>0$, the exact condition is $m\delta>(q-1)|H|-\tau(S)$.

This proof uses no minimum outdegree, so it includes degree-zero controls. In particular if $N=\varnothing$ then $H=S$ and the maximum is $(q-1)|S|$. The formulas include $q=2$, where the lower bound on the correction can be zero. For $m=1$ the top-two construction is unavailable and (1) is not asserted.

[The exact checker](check_ball_blowup_envelope.py) enumerates every blowup subset on every labelled four-vertex oriented graph at $m=2$, $q=2,3,4$, giving 30,618 independent maxima on proper nonempty supports. It also enumerates all lifts on $C_4,C_5,C_7(1,2)$ and the seven-vertex prime control, and verifies the maximizing lift by direct walks on 65,534 supports of $C_4[C_4]$, all proper nonempty supports of the named nine- and eleven-vertex controls, and 756 supports of the 27-vertex three-bank control.
