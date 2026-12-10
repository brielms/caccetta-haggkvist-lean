# The exact transversal rank on every outgoing row

In an arc-minimal strong-ball counterexample fix a vertex $v$, write $A_v=N^+(v)$ and $K_u=\{u\}\cup B_{q-1}(u)$. Then
$$
 q|T|\le\left|\bigcup_{u\in T}K_u\right|\quad(T\subsetneq A_v),
 \qquad
 \left|\bigcup_{u\in A_v}K_u\right|=|B_q(v)|=q|A_v|-\varepsilon_v .
$$
For the proper-set inequality retain only $T$ among the outgoing heads of $v$. Some vertex of the resulting strict subgraph must satisfy the strong ball inequality. Every other vertex retains all its outgoing arcs and can only lose reachable heads, so this vertex is $v$. Its ball in the edited graph is contained in the displayed union. In fact they are equal because a walk of length at most $q$ starting at $v$ cannot revisit $v$. On the full row the union identity follows by splitting a positive walk at its first step. In particular $1\le\varepsilon_v\le q$, by dropping one head.

Form the single bipartite incidence graph with left slots $V\times[q]$, right heads $V$, and edges $(u,j)\sim h$ if $h\in K_u$. **On each row $A_v\times[q]$ its transversal matroid is uniform of rank $|B_q(v)|$.** For a set of slots $P$ with $|P|\le|B_q(v)|$, test every $Q\subseteq P$ in Hall's theorem. If its projected tails $T$ omit any member of $A_v$, the union above supplies at least $q|T|\ge |Q|$ heads. If $T=A_v$, it supplies exactly $|B_q(v)|\ge |Q|$. More slots cannot match. Thus any prescribed $\varepsilon_v$ slots may be discarded, including as many as desired at one head up to the available $q$. The Lean statement returns an actual injective matching on each surviving slot set.

Over a rational function field, fill the allowed entries of the head-by-slot matrix by distinct algebraically independent indeterminates. A nonzero minor is equivalent to a matching of its rows and columns: a matching gives a determinant monomial that cannot cancel with any other permutation. It follows that the columns on $A_v\times[q]$ span precisely the coordinate space on $B_q(v)$. For every root set $S$, the columns on $N^+(S)\times[q]$ therefore span precisely the coordinate space on $B_q(S)$, by adding these row spaces. This is one simultaneous generic matrix.

One quantitative overlap consequence is available before pruning. Write $\sigma(S)=q|N^+(S)|-|B_q(S)|$. If $v$ introduces a head outside $N^+(S)$, the shared heads $T=A_v\cap N^+(S)$ form a proper subset of $A_v$, and $\bigcup_{u\in T}K_u\subseteq B_q(v)\cap B_q(S)$. Consequently
$$
 \sigma(S\cup\{v\})-\sigma(S)
 =\varepsilon_v+|B_q(v)\cap B_q(S)|-q|T|\ \ge\ \varepsilon_v .
$$
If $v$ introduces no new head, neither union changes. Thus the total credit holds along every order of root insertion. A universal inequality converting this row-rank information into the strict-subset pruning contradiction remains open.

The companion checker compares 5,331 integral slot matchings with ranks over $\mathbb F_{1000000007}$ on circulants, substitutions, asymmetric prime supports and designated failing forests. It enumerates every slot subset when there are at most eight slots, and otherwise samples masks near the predicted rank and includes the full row. All 27 rows of the three-bank control pass the proper-head Hall test, but only three have positive deficit and the graph contains directed triangles. On the 11-vertex prime, proper-head Hall fails at rows 1 and 10. The deletion cover test at $S=\{1,2,3,4,5,10\}$ has budget 8 and compulsory nonnegative row costs 11 and 8 at these two distinct roots. The prime is a control rather than an all-vertex minimal strong-ball failure.

For nonvacuous positive-deficit examples at $q=3,4,5$, use a root with two outgoing heads feeding the same path, giving exactly $q-1$ further steps after either head. Designate all non-sinks as failing vertices. The root has $2q$ slots of rank $q+1$; deleting either first arc makes the root good, and deleting any other arc makes a designated one-outgoing-arc vertex good. The checker tests every strict subgraph. The proof above still applies to each designated vertex when every strict subgraph must have a good designated vertex.
