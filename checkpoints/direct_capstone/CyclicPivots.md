# Both sides of the nonneighbors at a pivot

## Three blocks determined by two forward relations

Fix a pivot $i$ in a 3-free oriented graph. Put $A=N^+(i)$, $B=N^-(i)$ and $Z=V\setminus(\{i\}\cup A\cup B)$. No arc goes from $A$ to $B$. Write $D_A,D_Z,D_B$ for the three internal adjacency matrices and $F=A\to Z$, $G=Z\to B$ for the two forward incidence matrices. In this section products and unions are Boolean, and a bar complements the entire rectangular matrix.

**Completion theorem.** The largest permissible reverse blocks are
$$
(Z\to A)^\top=\overline{F\cup D_AF\cup FD_Z},\qquad
(B\to Z)^\top=\overline{G\cup D_ZG\cup GD_B},\qquad
(B\to A)^\top=\overline{FG}. \tag{1}
$$
They can all be filled simultaneously. On a maximal 3-free graph all three are already equalities.

Indeed the paths blocking $z\to a$ are $a\to z$, $a\to a'\to z$ and $a\to z'\to z$. A path through $i$ or $B$ is impossible. The paths blocking $b\to z$ likewise have an intermediate in $Z$ or $B$. The pivot forbids $a\to b$, and every path $a\to v\to b$ has $v\in Z$. A triangle meeting all three banks would use $F,G$ and $B\to A$. A triangle meeting two banks would contain a forward and a reverse arc across that same pair. These observations prove simultaneous sufficiency for arbitrary triangle-free internal matrices and arbitrary $F,G$. In particular the additional exclusion at a cyclic successor $a$ is
$$
N_Z^-(a)\cap N_Z^+[N_Z^+(a)]=\varnothing . \tag{R5}
$$

**Exact literal reduction.** Take $|A|=r$, $|B|\ge r$ and $1+|A|+|Z|+|B|\le3r$. Write $X_z=\{a:F_{az}=1\}$ and $P_b=\{z:G_{zb}=1\}$. Define
$$
K_z=N_A^-[X_z]\ \cup\!\!\bigcup_{u\to z,\ u\in Z}X_u,\qquad
\ell_z=\max(0,|K_z|-d_Z^+(z)).
$$
A counterexample exists if and only if some such three internal graphs and $F,G$ satisfy
$$
\begin{aligned}
d_A^+(a)+|F_a|&=r &&(a\in A),\\
|\{b:z\in P_b\}|&=\ell_z &&(z\in Z),\\
\left|\bigcup_{z\in P_b}X_z\right|
+\left|N_Z^-[P_b]\ \cup\!\!\bigcup_{c\to b,\ c\in B}P_c\right|
&\le 1+|Z|+d_B^+(b) &&(b\in B). \tag{2}
\end{aligned}
$$
For necessity, trim to outdegree $r$ and choose $i$ of indegree at least $r$. Fill (1). The row at $z$ now has $d_Z^+(z)+|G_z|+r-|K_z|$ successors. Delete entries of $G$ until $|G_z|=\ell_z$, refilling the reverse blocks. Deletion only relaxes the last inequality. The converse follows by filling (1) in a solution of (2). Vertices in $A$ and the pivot have exactly $r$ successors and all other rows have at least $r$. This argument keeps out-regular trimming and completion as distinct operations.

## A cut that prices common targets in the incoming bank

For $\varnothing\ne T\subseteq Z$ put
$$
f(T)=\left|\bigcup_{z\in T}X_z\right|+|N_Z^-[T]|,\qquad
k_T=\sum_{z\in T}\ell_z-(|T|-1)|B|.
$$
**Common-target cut.** In a least-order counterexample, whenever $k_T>0$,
$$
 f(T)+k_T-\left\lfloor (k_T-1)/3\right\rfloor\ \le\ n-r. \tag{3}
$$
At least $k_T$ vertices $b$ receive arcs from all of $T$, by counting the complements of the chosen targets in $B$. Write $U$ for these common targets. The last line of (2) gives $f(T)\le1+|Z|+d_B^+(b)$ for every $b\in U$. By CH on the proper induced graph $D[U]$ some such $b$ has $d_B^+(b)\le |B|-|U|+\lfloor(|U|-1)/3\rfloor$. The function $u-\lfloor(u-1)/3\rfloor$ is nondecreasing. Substitution gives (3). The same proof works if only induced subgraphs of the incoming bank are known to satisfy literal CH.

For arbitrary nonnegative prices $v_z$ there is also the necessary inequality
$$
\sum_z v_z\ell_z\ \le \sum_{b\in B}
\max_{T\subseteq Z:\ f(T)\le 1+|Z|+d_B^+(b)}\ \sum_{z\in T}v_z .
$$
It follows by pricing the actual $P_b$. Separation of the convex downsets gives sufficiency for the fractional assignment with independent columns and these per-column limits. The last line of (2) additionally charges the columns belonging to predecessors of $b$.

## An exact prime obstruction to R1–R4 at one high-indegree pivot

For every integer $t\ge1$ the construction below has $n=326t+1$ vertices, constant outdegree $r=109t$, and a pivot with indegree $r$. At $t=1$ this is exactly $n=3r$. At uniform probability prices $w+sAw=\mathbf1$ with **$s=326/109<3$ and $\sum w=1$** for every $t$. Its limiting outdegree density is $109/326>1/3$. It satisfies the rectangle equality $A\setminus N^+(b)=\bigcup_{z\to b}X_z$, the exclusions R2–R4, and the terminal-child bound (9) in [ChildSlack](ChildSlack.md). The three banks and all their induced subgraphs satisfy literal CH(3). Every triangle in the whole graph has **one vertex in $A$ and two in $Z$**. Thus it is a countermodel to the specified local premises. The distinguished pivot has average indegree; the construction does not preclude a selection rule using maximum indegree.

Use seven fibers, indexed $0,\ldots,6$, with outgoing fiber lists
$$
(56,\ 0245,\ 46,\ 12,\ 06,\ 26,\ 3).
$$
Digits here denote individual indices. The skeleton is prime and its unique directed triangle is $2\to6\to3\to2$. Use sizes
$$
(18t+1,\ 78t,\ 20t,\ 82t,\ 25t,\ 20t,\ 83t)
$$
and internal clockwise steps $1,\ldots,k_j$ with
$$
(k_0,\ldots,k_6)=(6t,\ 26t-1,\ t,\ 11t,\ 8t-1,\ 6t,\ 27t).
$$
Use complete joins on the indicated arcs. Fix $i$ at position zero in fiber 0. For each $j=1,\ldots,6$, change one arc out of position zero in fiber $j$ to the internal step $k_j+1$. Its old head was in fiber $4,4,1,0,2,3$, respectively, at position zero except in fiber 0 where it was at its last position. This exchanges one neighbor in each changed row. Summing the original internal and external degrees gives $109t$ in every row. Both exterior degrees of the pivot are $103t$.

The outer $A$ fibers are 5 and 6, the outer $Z$ fibers are 2 and 3, and the outer $B$ fibers are 1 and 4. Each bank also contains the corresponding part of fiber 0. The skeleton has a two-step path in each missing direction. Between the $A,B$ banks, a needed intermediate outer fiber has at least $20t$ choices. The six edge changes remove no $B\to A$ arc. Within fiber 0 the tight circle supplies the two-step witnesses. The rectangle identity follows. Triangles cannot use exactly two fibers because each join has at most one orientation. Within any modified fiber of size $m$ one has $m\ge3k+2$, so even a walk using the exceptional step and two ordinary steps cannot wrap around in three steps. This leaves exactly $20t(82t\cdot83t-1)$ triangles through fibers 2, 6, and 3. This proves the three stated local lockouts.

Internally, every induced set $S$ in a modified fiber has minimum outdegree $d$ satisfying $d\,m\le k|S|+1$: sum the clockwise advances to the $d$-th subsequent member of $S$ over all its vertices. Only one advance can exceed $k$, by at most one. It follows that $3d<|S|$ for every nonempty $S$. In fiber 0 the ordinary bound is $dm\le k|S|$ with $m=3k+1$. Each bank has acyclic joins between its fiber parts, so taking a terminal part proves hereditary CH there. In particular every terminal component of every successor cut satisfies (9) by its exact internal-degree identity.

**Primeness and exterior distinction.** Each fiber is internally prime. A nontrivial proper module in a strong fiber would have an exterior outgoing head, placing it in that head's interval of at most $k+1$ predecessors. If $u,v$ are its first and last members in this interval, the exterior vertices $u-k$ and $v+k$ distinguish them in the ordinary circle. One added arc can erase at most one distinction. A module meeting two fibers must meet every fiber, by primeness of the seven-vertex skeleton: every untouched representative of a distinguishing third fiber distinguishes the first two representatives. All ordinary representatives of the other five fibers must therefore be in the module. For each of the first two fiber labels, the other five labels exhibit at least two different incidence relations to it, by the displayed lists. This forces all their vertices into the module. The ordinary representatives now force every remaining vertex. Finally each whole fiber has a partial exterior join. This proves primeness at every scale.

Every nontrivial cyclic terminal child in $A$ is inside fiber 5 or 6. If it is the whole fiber, its deleted exterior edge gives an outgoing distinguisher. Otherwise some edge leaves the child inside its strongly connected fiber. Its head cannot receive from the entire cyclic child, since the head's preceding interval induces an acyclic graph. Thus the outgoing distinction used in the prime-child argument holds on all these children.

**Repair, allowing the entire incoming bank to change.** Take an ordinary $z$ in fiber 2 and $u$ in fiber 3 away from the edited endpoints. All of fiber 5 reaches $z$, all of fiber 6 reaches $u$, and all of fiber 3 reaches $z$. Formula (1) forbids $z$ from reaching any member of the terminal child $C=$ fiber 6. Before (R5), the degree count required at least $|C|-d_Z^+(z)-|G_z|=57t$ such neighbors at each of the $20t$ vertices in fiber 2.

Even erasing $G$, both return blocks incident to $B$, and the internal orientation of $B$ cannot repair the configuration while keeping hereditary CH in $B$. The fixed $D_A,D_Z,F$ give $K_z=K_u=A$, hence $\ell_z=108t$ and $\ell_u=78t$. For $T=\{z,u\}$ we get $k_T=77t$ and $f(T)\ge103t+82t=185t$. The left side of (3) is at least $262t-\lfloor(77t-1)/3\rfloor$, strictly above $n-r=217t+1$. This is a single-pivot contradiction for the entire class of these proposed repairs.

The three identities in (1) attain their actual row counts on both equality models. Tight finite circles are maximal. Substitution of maximal 3-free fibers into a maximal 3-free skeleton preserves both triangle-freeness and maximality, by lifting a two-step witness inside a fiber or from the skeleton. Thus (1) gives zero row error on finite circles, on every power of $C_4$, and on their regular hybrids. In the circle limit the two-step witnesses occupy intervals of positive length away from the null endpoints. In the Cantor limit the first differing digit supplies the witness cylinder, and the same reasoning works at the first differing level of a hybrid. There is no uniform positive row error available at $s=3$.

Run the companion checker for the two finite obstruction sizes, primeness, the common-target cut and both equality controls.
