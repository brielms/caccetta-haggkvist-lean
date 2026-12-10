# Cyclic path pruning and exact transitive-fiber scores

Write $A(S)=N^+(S)$, $Y(S)=\bigcup_{k=2}^q A^k(S)$ and
$$
 f_D(S)=(q-1)|S|+|Y(S)|-q|A(S)|.
$$
A nonempty proper fiber with $f_D(S)\ge0$ refutes the strict subset inequality in the all-$q$ deletion reduction.

## Exact anchored pruning on the cyclic cube

Let $q\ge3$ and index the $q$ coordinates of $V^q$ cyclically. Image operator $T_i$ advances coordinate $i$ through an arc. On axis $i$ use the cylinder whose fixed coordinates form a directed path
$$
 x_{i+1}\longrightarrow x_{i+2}\longrightarrow\cdots\longrightarrow x_{i-1}.
$$
Each cylinder has an obligatory root $p=x_{i-1}$ in the free coordinate. Put $K_y=V\setminus\{p:\exists h,\ p\to h\to y\}$.

**Theorem.** In a $q$-free digraph, the largest simultaneous choice of roots containing the obligatory roots and having pairwise disjoint images consists, on each cylinder, of exactly $K_{x_{i+1}}$. The same statement holds when each candidate fiber has a restricted domain containing its obligatory root, by intersecting with that domain.

**Proof.** For an image tuple write $E_j$ for $x_j\to x_{j+1}$. The obligatory axis-$i$ image occupies every tuple having all cyclic flags except possibly $E_i$. Distinct obligatory images are disjoint, since their intersection would give a closed $q$-walk. If $p\to h\to x_{i+1}$, putting $x_i=h$ produces an obligatory image on axis $i-1$, so $p$ must be removed. The obligatory root itself survives by $q$-freeness. Every image of an allowed root on axis $i$ has $E_i$ false and all $E_j$ true for $j\notin\{i-1,i\}$. A collision with another allowed axis $j$ would give both $j=i-1$ and $i=j-1$, impossible for $q\ge3$. This also proves uniqueness and gives the exact minimum deletion count by summing the forbidden candidates in their individual fibers. $\square$

Every surviving fiber can be optimized independently. If indegrees are positive then $K_y$ is proper. Write $g_D(y,z)=\max_{z\in S\subseteq K_y} f_D(S)$ for a directed path from $y$ to $z$ of length $q-2$. The exact maximum sum of the growth scores of an anchored tuple is
$$
 q\sum_{y=x_0\to\cdots\to x_{q-2}=z}g_D(y,z). \tag{1}
$$
A single nonnegative summand suffices for the deletion contradiction. The coordinatewise pruning theorem alone gives no lower bound on this sum.

The source set on each cylinder can be saturated. If \(X=A(S)\), the condition \(S\subseteq K_y\) is precisely \(X\cap N^-(y)=\varnothing\). The larger set \(S_X=\{v:A(v)\subseteq X\}\) still has image \(X\), contains the obligatory endpoint \(z\), and stays in \(K_y\). Its score is at least the score of \(S\). Equivalently, in the [reverse-cut formulation](BallErosion.md) the closed set \(W=V\setminus X\) must contain \(N^-(y)\), and the anchor path must end at a vertex \(z\) whose whole outgoing neighborhood avoids \(W\). These two conditions exactly express the cylinder restriction on a saturated cut.

## What the three-factor rank counts

For arbitrary candidate sets $R_1,R_2,R_3\subseteq V^3$, a triple collision consists of a center $z=(h_1,h_2,h_3)$ and an opposite corner $p=(p_1,p_2,p_3)$ with $p_i\to h_i$ and $r_i=z[i:=p_i]\in R_i$ for each $i$. Give the arcs on each axis arbitrary nonzero weights $a^i_{p_i h_i}$ over a field. Their products define a conflict tensor on $R_1\times R_2\times R_3$. At a fixed center $z$ its contribution is the outer product of the three weighted incident vectors. At a fixed corner $p$, with incident centers $Z_p$, the same tensor has contribution
$$
 \sum_{z\in Z_p}\left(\prod_i a^i_{p_i h_i}\right)
 e_{(p_1,h_2,h_3)}\otimes e_{(h_1,p_2,h_3)}
                         \otimes e_{(h_1,h_2,p_3)} .
$$
The mode-$i$ matrix flattening of this contribution has rank exactly $|\pi_{-i}Z_p|$. Its nonzero rows are indexed by the two retained head coordinates, and any column, consisting of the other two faces, determines the entire center. Distinct rows have disjoint supports.

At each $p$ choose an axis minimizing $|\pi_{-i}Z_p|$ and delete those faces. The union of deletions breaks every triple collision and has size at most $\sum_p\min_i|\pi_{-i}Z_p|$. Only participating faces are removed. For $q$ axes with $q\ge3$, the same disjoint-support proof gives the rank $|\pi_{-i}Z_p|$ and the corresponding integral cover.

One opposite corner can require arbitrary rank. Take a tail $u$ with $t$ distinct successors $y$ and allow on axis $i$ just the $t$ faces having $u$ in coordinate $i$ and $y$ in the other two. The only triple centers are the $t$ diagonal points $(y,y,y)$, with the same opposite corner $(u,u,u)$. They have disjoint root triples. Deleting $k_y\ge1$ roots at $y$ earns exactly $k_y-1$ vacancies there relative to permission for two images. Thus the net deletion at the original triple centers is exactly $t$, and each flattening has rank $t$. This diagnoses the loss of the two-matrix factorization when an opposite corner is charged only once. The path cylinders above restore ordinary, capacity-one disjointness.

As a control on the cycle hypothesis, the digon-free tournament $C_9(1,2,3,4)$ satisfies the strict $q=3$ inequality in both orientations on every nonempty proper subset. Indeed $A(S)=S+\{1,2,3,4\}$ has at least $\min(9,|S|+3)$ elements, by successively adjoining translates by one to a proper subset of a cycle. Combine this with $|Y(S)|\le9$ for $|S|\le5$, and with $A(S)=V$ for $|S|\ge6$. Its triangles allow the obligatory path images to intersect.

## Exact optimization on the blowups used by deletion

Assume $D$ is maximal $q$-free, has positive indegrees and outdegrees, and has $n$ vertices. Replace each vertex with an $m$-element transitive tournament to obtain $G=D[T_m]$. For a nonempty proper base support $S$ set
$$
 X=A(S),\quad I=S\cap X,\quad L=S\setminus X,\quad E=X\setminus S,
 \qquad c(X)=|\{j:X\subseteq A(j)\}|.
$$
Let $\varepsilon(X)$ be 1 if some vertex of $X$ points to all other vertices of $X$, and 0 otherwise.

**Fiber maximum.** The exact maximum of $f_G(U)$ over all selections projecting onto $S$ is
$$
 m\bigl[n-|I|-q|E|-c(X)\bigr]+(q-1)|L|-\varepsilon(X). \tag{2}
$$
One maximizer consists of full fibers above $I$ and the terminal vertex of each fiber above $L$.

Maximality gives $B_{q-1}(v)=V\setminus N^-[v]$. Thus $V\setminus B_{q-1}(X)$ consists of the $c(X)$ genuine common predecessors of $X$, together with its possible universal source. Both facts hold in $G$, since it is maximal $q$-free. Also $A(i)\subseteq A(j)$ with $i\ne j$ forces $j\to i$. Indeed a path of length at most $q-1$ from $i$ to $j$ is impossible. A one-step path would place $j$ in $A(j)$, and a longer such path has first head in $A(j)$ and gives a forbidden closed walk. Maximality therefore supplies $j\to i$.

Above $I$, all first-image fibers are already full. Above $L$, the first image in a fiber is the suffix strictly beyond its least selected vertex. Filling the selected suffix from that least vertex up, or filling an occupied fiber above $I$, maximizes the root count at fixed first image. Starting at the claimed maximizer, lengthening the source suffixes inserts $t$ roots and $t$ first-image heads, costing $t$ before any change in the holes of $B_{q-1}$ is counted.

Initially every genuine common predecessor projects to a $j$ with $X\subseteq A(j)$. It points to all source fibers except possibly its own, by the row inclusion just proved. If no such $j$ lies in $L$, the number of genuine common predecessors stays fixed and at most the one universal-source hole can disappear when $t>0$. If one lies in $L$, then $L=\{j\}$, since every other member of $S$ receives from $j$. In that case exactly $t$ genuine common predecessors in the $j$-fiber disappear, and the first new head of its suffix is itself a universal source. In either case the number of holes falls by at most $t$. This proves optimality. At the claimed maximizer the first image consists of the $m|X|$ points above $X$, with $m c(X)+\varepsilon(X)$ holes. Substitution gives (2).

The integer coefficient of $m$ in (2) is precisely
$$
 |B_{q-1}(X)\setminus X|-(q-1)|X\setminus S|.
$$
Indeed the possible universal source is inside $X$. When the coefficient vanishes, the right side of (2) is nonnegative. If $L$ is empty then $X\subseteq A(X)$, so $X$ cannot have a universal source. Otherwise $(q-1)|L|\ge1$. For $m>(q-1)n$, a negative coefficient forces a strictly negative maximum. Any proper selection projecting onto all vertices already has first image $V(G)$. This proves the converse as well as the forward implication of the deletion-to-blowup sign test for completed bases.

For computation of (1) on the actual lifts, $K_y$ intersects each fiber in a suffix, possibly empty. Indeed an earlier clone of the same vertex can copy any exact two-step path of a later clone to $y$. Fix its allowed projected support and its obligatory endpoint $z$. The same monotonicity proof takes all allowed points in hit fibers and the shortest eligible suffix in each source fiber, starting at $z$ when it belongs to that source fiber. If a dominant source $j$ exists, any further lengthening loses exactly the number of new heads in genuine predecessors, and preserves a universal source whenever its extra suffix is nonempty. Otherwise at most one universal-source hole is lost. This justifies exact optimization over base subsets while imposing the obligatory endpoint.

One explicit allowed fiber is the suffix starting at the endpoint clone $(j,a)$ in its block. Put $c_j=c(A(j))$. Its score is
$$
 m[n-q d^+(j)-c_j]+q-1-
 {\bf1}\{a<m-1\ \text{or}\ \varepsilon(A(j))=1\}. \tag{3}
$$
In particular $q d^+(j)+c_j\le n$ gives every path ending in that block score at least $q-2$, at all fiber sizes. On any completed out-regular base of order $qr+1$, no two distinct vertices have equal outgoing rows, by row inclusion. Hence $c_j=1$ and this bound holds on every fiber. The next table attains it simultaneously on the circle and iterated four-cycle controls.

## Exact benchmark values

Each total below is the sum in (1) before multiplication by the number of axes. Each lift uses $m=(q-1)n+1$. Higher-$q$ path counts include multiplicity.

| $q$ | Base | Base sum at $q=3$ | Lift paths | Lift sum | Individual lift range |
|---|---|---:|---:|---:|---:|
| 3 | $C_4$ | 8 | 468 | 468 | 1 to 1 |
| 3 | $C_7(1,2)$ | 14 | 3,885 | 3,885 | 1 to 1 |
| 3 | $C_{10}(1,2,3)$ | 30 | 15,330 | 15,330 | 1 to 1 |
| 3 | $C_4[C_4]$ | 160 | 95,568 | 95,568 | 1 to 1 |
| 3 | SEVEN | 33 | 3,885 | 45,333 | $-44$ to $46$ |
| 3 | NINE | 47 | 9,842 | 139,514 | $-75$ to $39$ |
| 3 | PRIME11 | 124 | 22,356 | 821,211 | $-252$ to $162$ |
| 4 | $C_5$ | | 42,480 | 84,960 | 2 to 2 |
| 4 | $C_9(1,2)$ | | 1,200,780 | 2,401,560 | 2 to 2 |
| 5 | $C_6$ | | 7,024,650 | 21,073,950 | 3 to 3 |
| 5 | $C_{11}(1,2)$ | | 676,779,345 | 2,030,338,035 | 3 to 3 |

The accompanying checker tests all cylinder roots on the base controls, verifies the opposite-corner flattenings over $\mathbb F_{101}$, and compares compressed maxima with direct enumeration on smaller lifts. The 27-vertex control has 191 directed triangles, causing collisions at 573 ordered cyclic triples.

For closure, it suffices to prove that on every candidate completed blowup at least one path has $g_G(y,z)\ge0$. Equation (3) disposes of blocks with $q d^+(j)+c_j\le n$. What remains is a joint choice of a path endpoint and several support blocks in (2), with the cell restrictions $z\in S\subseteq K_y$. A universal lower bound for that choice remains to be proved.
