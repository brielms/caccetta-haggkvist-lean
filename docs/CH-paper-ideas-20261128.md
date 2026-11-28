# Four paper ideas for Caccetta–Häggkvist

28 November 2026. I would start with the arc count in §1. It explains every surviving example in one local family by hand and gives a specific inequality to pursue for arbitrary degree. The public baseline is commit [0a4aa98](https://github.com/brielms/caccetta-haggkvist-lean/tree/0a4aa9840e525ce199d51781c42434f0b49e2420). Its saved replay has eight shared-parent and eight missed-parent contexts. The proposals below are paper arguments and open questions.

## 1. Count the arcs lost between consecutive tight children

In the local case called **K3a**, the first child is the interval circulant $U$ on $3d+1$ vertices with steps $1,\ldots,d$. Two labels $Z=\{b,a\}$, with $b\to a$, lie outside it. The next cycle deletes a pair $H\subset U$ and restores $Z$. The question is whether the resulting child $U'$ can also carry the required positive weights.

The notes already give an arithmetic test for a single tight graph. If $A$ is its adjacency matrix, its row law satisfies $(I+qA)w=\mathbf1$ and $\mathbf1^\top w=1$. Since $I+qA$ is invertible modulo $q^2$, expanding its inverse gives

$$
1\equiv |V|-q|E|\pmod {q^2}.
$$

Apply this to **both** children. Their orders agree, so their arc counts must agree modulo $q$. In particular, at $q=3$, put $W=U\setminus H$, let $e_U(H)$ count arcs internal to $H$, and let $e(Z,W)$ count arcs in both directions between the indicated sets. Each vertex of $U$ has in- and out-degree $d$. Counting exactly what the exchange removes and adds gives

$$
|E(U')|-|E(U)|=1+e_U(H)+e(Z,W)-4d.
$$

**What the examples say.** I recounted the ten saved $d=4$ host configurations. The archived cycle-selection rule gives 63 distinct deleted pairs per host. After its saturation and in-/out-domination tests, exactly two pairs per host survive. **All 20 resulting children have 50 arcs.** Their first child has 52. A tight child on 13 vertices needs $|E|\equiv4\equiv1\pmod3$, whereas $50\equiv2\pmod3$. One count can be checked directly in the host with $N^-(b)\cap U=\{1,2,8,9,10,11\}$, $N^+(b)\cap U=\{3\}$, $N^-(a)\cap U=\{11\}$, and $N^+(a)\cap U=\{0,3,4,5,6,12\}$. Deleting labels 2 and 12 removes $9+9-1=17$ of the host's 67 arcs. The subtraction accounts for $12\to2$ once. Saved host data (local archive, `checkpoints/empty_receiver_20261127/flatk2_scripts/d4.log`) · Cycle selection and structural tests (local archive, `checkpoints/empty_receiver_20261127/flatk2_scripts/k3a_next.py`)

**Paper target.** Use the endpoints of the circular intervals and the induced four-cycles that select $H$ to control $e(Z,W)+e_U(H)$. It suffices to show that the displayed difference is nonzero modulo 3 for at least one transition on each residual orbit of this type. The observed difference is exactly $-2$. If some degrees permit difference zero modulo 3, the next test costs only the two degree lists. Writing $W_2=\sum_v d^-(v)d^+(v)$, the same expansion gives $\Delta |E|\equiv3\Delta W_2\pmod9$. The ten hosts support the first test at $d=4$. The interval argument for general $d$ is open. Earlier single-graph congruence, T1 (local archive, `checkpoints/empty_receiver_20261127/classify_notes.md`) · K3a and its existing controls, §S6 (local archive, `checkpoints/empty_receiver_20261127/flatk2_notes.md`)

## 2. Turn a collection of short returns into a smaller digraph

Let $D$ have no directed cycle of length at most $q$. Suppose $Y$ is a layer and each of a set of sinks in the preceding layer points to all but at most $e$ labels of $Y$. In the degree-ten notes this happens when the sinks have at least $r$ heads, all in a layer of size $r+e$. For each chosen $y\in J\subseteq Y$, exhibit a path of length $\ell_y$ from $y$ to one of these sinks, denoted $s_y$. Record the cost $c_y=\ell_y+1$.

Draw an arc $y\to z$ on the label set $J$ whenever $s_y\to z$ in $D$, allowing a loop in this auxiliary digraph. Each row has at least $|J|-e$ heads. Any auxiliary cycle lifts to a positive closed walk in $D$ of length exactly the sum of its vertex costs. The paths may meet and different labels may choose the same sink. Both features preserve the walk argument.

**An immediate bound.** Take the $e+1$ cheapest distinct labels for which return paths exist. The auxiliary digraph on them has minimum outdegree at least one, hence a cycle. Their costs must sum to **more than $q$**. Thus a layer with omission allowance two at $q=12$ cannot contain three labels each returning to a sink in at most three steps. Unequal return lengths $1,3,5$ are excluded as well. For a larger set of $m$ labels with every cost at most $c$ and $1\le m-e\le9$, the repository's degree-nine theorem on the auxiliary digraph gives the stronger necessary condition $c\lceil m/(m-e)\rceil>q$. A loop gives the same conclusion directly. [Public degree theorem](https://github.com/brielms/caccetta-haggkvist-lean/blob/0a4aa9840e525ce199d51781c42434f0b49e2420/checkpoints/shen_extension/PublicResults.lean)

**Paper target.** In a sequence of breadth-first layers with a wide layer followed later by a narrow one, use the first narrow layer to force $e+1$ distinct labels with a small *total* return length. The existing two-return argument suggests where to find them. Its known obstruction is especially informative here. At $q=r+2$ a layer of width $r+3$ can itself be a chordless $(q+1)$-cycle feeding the narrow layer. A proof has to use the outgoing demand of the following layer to obtain the returns in that example. Two-return argument (local archive, `checkpoints/r10_20261128/DoubleWideDip.lean`) · Wide-layer construction and the role of the next layer (local archive, `checkpoints/r10_20261128/TripleWide.lean`)

## 3. Locate the obstruction to choosing common targets on the actual bank

Fix the public replay's shared-parent bank $p,h$, its common heads $P$, its retained carrier $U$, and a minimal unrepairable set $T$ of short rows. An offer is a pair $(u,z)$ with $u\in T$, $z\in P$, and $u\not\to z$. List the actual possible payers for this offer,

$$
Y(u,z)=\{y\in U:\ y\to u,\ \text{there is a walk in }U\text{ of length }q-2\text{ from }z\text{ to }y\}.
$$

Two offers at distinct rows clash exactly when these lists intersect. Form a zero-one matrix with one column per offer. Put a one on its short-row constraint $u$ and on each payer constraint $y\in Y(u,z)$, using separate indices for the two kinds of constraints. An integral packing $Ax\le\mathbf1$ of size $|T|$ is exactly a fitting assignment. Several rows may select the same target whenever their payers allow it. [Exact definitions of clash, fit and the minimal obstruction](https://github.com/brielms/caccetta-haggkvist-lean/blob/0a4aa9840e525ce199d51781c42434f0b49e2420/checkpoints/shen_extension/CommonHeadCutCore.lean)

**Two possible certificates.** If the fractional packing optimum is below $|T|$, LP duality supplies nonnegative prices on the labelled constraints with total price below $|T|$ that cover every offer to price at least one. If the optimum equals $|T|$, choose an optimal vertex. Among its positive columns and tight constraints there must be an odd square submatrix with two ones in every row and column. Indeed those tight constraints determine the vertex on its support. If their matrix were balanced, its unit-capacity packing polytope would be integral. That would give the forbidden fitting assignment. This localizes the odd cycle to offers in use and constraints at capacity. [Fulkerson, Hoffman and Oppenheim, *On balanced matrices*](https://link.springer.com/chapter/10.1007/BFb0121244)

**Paper target.** Start with a three-offer cycle whose three constraints are actual payers, with distinct short rows and distinct targets. Each payer receives exact-length walks from both adjacent targets and points to both adjacent rows. Girth then forces **all nine** row-to-target arcs to be absent. Any such arc would complete a walk of length $q$ through one of those payers. At $q=3$ those incoming walks are single arcs. The first question is whether these same labelled incidences permit a different bank choice or a paid edit. Cycles using a short-row constraint and longer odd cycles are further cases. The corpus already gives a determinant-two obstruction for the matrix of *path deletions*. Here the columns are whole target offers, so a failed integral packing leaves an explicit price certificate or labelled odd cycle to study. Earlier shared-return obstruction (local archive, `ch-corpus/drive/SharedReturnEconomyExactlyObstructsBalancedPathBudgetMatrices_20261108.md`)

## 4. How close to $n=3r$ can the joint-neighborhood counterexample get?

The public 36-vertex example has outdegree 8. Every vertex fails at least one of two tests, indegree at least $r$ and at least $r$ vertices at directed distance exactly two. Substituting identical copies into an interval circulant gives infinitely many examples at $n-3r=12$. A sharper construction would determine how close to the triangle threshold this obstruction persists. [Public construction and vertex counts](https://github.com/brielms/caccetta-haggkvist-lean/blob/0a4aa9840e525ce199d51781c42434f0b49e2420/docs/gd-counterexample.md)

Use the interval circulant on $k=3a+1$ blocks with forward steps $1,\ldots,a$, $a\ge1$. Give block $i$ a triangle-free oriented graph of size $m_i$ and constant outdegree $d_i$. Use all arcs between consecutive blocks prescribed by the circulant. Write $P_i,I_i,S_i$ for the total sizes of the next $a$ blocks, the previous $a$ blocks, and the blocks at forward offsets $a+1,\ldots,2a$, respectively. Global regularity asks for $r=d_i+P_i$ at every block. Summing once per block gives

$$
n-3r=\frac1k\sum_i(m_i-3d_i).
$$

At a vertex $v$ of block $i$, the margins on the two tests are exactly $d_i^-(v)-d_i+I_i-P_i$ and $|N^+_{2,i}(v)|-d_i+S_i-P_i$. In particular the two exterior shifts sum to $(n-3r)-(m_i-3d_i)$. These identities keep the in-degree and second-neighbor tests on the same vertex.

**An obstruction at outer size 22.** Mix fibres of defect 12 from the public family with interval-circulant fibres of defect 1. For global defect 2, the mean identity requires the set $B$ of defect-12 indices to have size $k/11$. Thus $11\mid k$ and $a\equiv7\pmod{11}$. The first eligible outer size is 22. A single modular calculation rules it out for every placement of its two marked blocks.

Work modulo the prime 683 and put $x=256$. Direct powering gives $x^{11}=1$, $x^7=-2$, and $1+8x=0$. Thus $x$ has order 11 and $1+3(x+\dots+x^7)=0$, as seen by multiplying by $1-x$. The same sum with upper limit $a$ vanishes. Multiply each block equation $m_i+3P_i=3r+1+11[i\in B]$ by $x^{-i}$ and sum cyclically. The entire left side vanishes, as does the constant on the right. Every feasible placement must therefore satisfy

$$
\sum_{i\in B}x^{-i}=0\pmod{683}.
$$

At $k=22$ this asks two powers of an element of odd order to be negatives of one another. That is impossible. **Paper target.** Determine which larger placements survive this congruence together with the two vertex margins above. The next outer size is 55 and has five marked fibres. A surviving construction would push the public obstruction down to additive defect 2. A general exclusion would instead give a limitation on mixing these two families of fibres.
