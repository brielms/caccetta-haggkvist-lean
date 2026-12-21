# Turn 17 · Track A · Where quadratic moments fail and how to handle transitive triangles

**OPEN.** I do not prove CH at three or in general. There is no threshold counterexample here. There **is** an exact counterexample to the proposed unbranched degree-two proof system, even with arbitrary positive semidefinite squares. It occurs both on a tight regular graph and on infinitely many strong saturated primes. All of these examples satisfy the threshold inequality for every weight.

**PROVED.** A recursive argument gives an all-weight threshold theorem at three with arbitrarily large transitive cliques. It applies when each outgoing neighborhood is acyclic, and more generally when each nonempty outgoing neighborhood has a sink and the fibers of a choice of those sinks satisfy the recursive condition in §3. The regular local-sink classification extends to **all degrees at both three and four**. Section 5 gives a version at every cutoff.

Use outgoing adjacency $A$, $F=J-I-A-A^T$, $O_i,I_i,F_i$ the out-, in- and gap sets, $q\ge3$, $h=q-2$. All graphs are finite, nonempty, oriented and $q$-free unless labeled otherwise. The assertion under study is
$$
 V_D(x;b)=\|(b\mathbf1-qAx)_+\|^2+\frac qh x^TFx\ \ge b^2
 \qquad(x\ge0,\ b\ge0).
$$
The implication to CH, the substitution law and monotonicity under deleting arcs are in [Turn 12, §5](dag_turn12_trackA.md). All computational proofs below are replayed by [the Turn 17 lab](dag_turn17_trackA_lab.py).

## 1. BARRIER / KILLED · The full degree-two relaxation

Use $t=qx$, $Z=(b,t,y)$, and the list of linear forms
$$
 \mathcal L=(b,t,y,s,f,c,d),\quad
 s=At+y-b\mathbf1,\quad f=Ft-qh A^Ty,\quad
 c=b\mathbf1-t,\quad d=b-\mathbf1^Ty .
$$
At a global minimum with $V\le b^2$ one may truncate to $t\le b\mathbf1$. Then $\mathcal L Z\ge0$ in matrix notation and $t_i f_i=y_i s_i=0$. Indeed $2f/(qh)$ is the gradient in $t$ on the original orthant. Pairing gives $V=bY$ with $Y=\sum_i y_i$. Thus it suffices to prove $bY-b^2\ge0$ there. Unless explicitly stated, a strict certificate treats $b>0$.

A degree-two moment matrix $M$ evaluates a product of linear forms $u,v$ by $[uv]=u^TMv$, identifying the forms with coefficient columns. The strongest relaxation tested here imposes
$$
 M\succeq0,\quad [b^2]=1,\quad
 \mathcal L M\mathcal L^T\ge0\text{ entrywise},\qquad
 [t_i f_i]=[y_i s_i]=0\quad\text{for all }i .                  \tag{1}
$$
Every square and every product of listed forms has nonnegative evaluation, and each signed complementary product vanishes. Thus a feasible $M$ with $[bY]<1$ rules out a proof using any such linear combination, even with fully graph-dependent coefficients. This covers matrix patterns built from $I,A,A^T,F,J$, the exact graph identities for short paths, and arbitrary squares in $Z$. It does not cover additional inequalities valid only on a minimal positive support, branching, or higher degree.

### PROVED · A tight regular example of order 76

Use $D=C_4[H,H,H,H]$, $H=C_{19}^{1,\ldots,6}$ at three. It has both degrees 25. It satisfies the threshold inequality by interval substitution and $F+3A^TA$ is positive definite by exact leading pivots. Set $r=6$, $k=3r+1=19$, $D_0=2k(r+1)=266$. Let $W$ be the cyclic $k$-by-$k$ matrix of windows with offsets $0,\ldots,r$, $C$ the four-cycle adjacency, and $J_k$ all ones. Put
$$
 K_0=2k I_4\otimes WW^T+(r+1)^2(C+C^T)\otimes J_k .
$$
Use the following **integer** matrix, divided by its top left entry to normalize,
$$
 \widetilde M=
 \begin{pmatrix}
 2rD_0&D_0\mathbf1^T&0\\
 D_0\mathbf1&K_0&0\\
 0&0&0
 \end{pmatrix}.                                                \tag{2}
$$
In particular $[bY]=0$, the smallest possible value under (1). For positivity, with $S=kW-(r+1)J_k$,
$$
 K_0=\frac2k I_4\otimes SS^T+
        (r+1)^2(I+C)(I+C)^T\otimes J_k .
$$
Its constant eigenvalue is $2(r+1)D_0$, so the Schur subtraction $D_0 J_{4k}/(2r)$ is affordable since $2r(r+1)\ge2k$. The gap entries of $K_0$ vanish. This proves $[t_i f_i]=0$ since all $y$ rows vanish. The lab directly tests every entry of $\mathcal L\widetilde M\mathcal L^T$ in integers. In particular $\min K_0A^T=294\ge266$ and $\min AK_0A^T=11172$, while $[s_i s_j]$ before normalization is $(AK_0A^T)_{ij}-(50-12)266$.

The source of the failure is explicit. A positive pair moment can join two adjacent blocks. Test that pair against the requirement to cover an outgoing row in the second block. The possible targets are each forbidden by at least one member of the pair. Pairwise tests alone never require that simultaneous coverage.

### PROVED · A saturated prime example of order 102

Start with the same block construction at $r=8,k=25$ and add labels 100 and 101. For $a=0,1$ put $i=50a$, $j=i+25$, $z=100+a$. Remove $i\to j$, put $j\to z\to i$, send $z$ to $j+1,\ldots,j+16$, and send it to the whole block after the block of $j$, cyclically. Consider missing ordered pairs in lexicographic order, inserting each if there is no reverse walk of length one or two and the endpoints differ. This yields 3,416 arcs. The lab checks short-cycle exclusion, saturation, strong connectivity and primeness by closing every pair under all outside distinguishers.

Let $K$ on the first hundred labels be $4K_0+D_0 I$ with each of the two removed pairs and its transpose set to zero. Append two zero rows and columns. In (2) replace $K_0$ by $K$, $D_0$ by $5D_0$, and $\mathbf1$ by the indicator of the original labels. The new integer top left is $36000$. The correction to $4K_0$ on the original labels is symmetric and strictly diagonally dominant with positive diagonal, since $D_0=450>4(r+1)^2=324$. The constant eigenvalue of $4K_0$ covers the Schur subtraction since $4\cdot2(r+1)\cdot2r\ge5\cdot4k$. Again all of (1) is verified exactly and $[bY]=0$. Moving the weights at 100 and 101 to 33 and 83 proves the actual inequality, as shown next.

### PROVED · An infinite family of prime separations and a weight transfer lemma

For graphs $D,B$ with $B$ indexed by a subset of the labels of $D$, let $P$ have one unit entry per row, fixing the labels of $B$. If
$$
 A_B P^T\ge A_D[V(B),:]\qquad\text{and}\qquad
 P F_B P^T\le F_D,
$$
then $V_D(x;b)\ge V_B(P^Tx;b)$ for every $q,x,b$ in the stated domains. Compare the retained squares and the gap terms separately. This allows more transfers than merging a module. In particular if an arc $z\to u$ has $I_z\subseteq I_u$ and $F_u\subseteq F_z$, the mass at $z$ can be sent to $u$ and $z$ deleted. A smallest failure cannot contain such a pair.

Take any $r\ge8$, $k=3r+1$. Use four consecutive blocks of size $k$, indexed internally from 0. For each even block $L$ write the blocks in cyclic order as $L,R,S,T$. Delete $L_0\to R_0$ and add a label $z_L$ with
$$
 I_{z_L}=L_{r+1,\ldots,3r}\cup\{R_0\},\qquad
 O_{z_L}=\{L_0\}\cup R_{1,\ldots,2r}\cup S .
$$
The two new labels are a gap pair. This gives order $12r+6$ and $4k(4r+1)-2+2(7r+3)$ arcs. Use $B$ equal to the original interval substitution and send $z_L$ to $R_r$. The old incoming neighbors of $z_L$ all send to $R_r$ in $B$. The gaps of $R_r$ there are exactly $R_{2r+1,\ldots,3r}\cup T$, all gaps of $z_L$. The two new labels are sent to opposite blocks. This verifies the transfer lemma, hence the all-weight threshold inequality.

**PROVED · Graph structure.** Strong connectivity follows from the four intact internal intervals and the surviving interblock arcs. There is no arc from $O_{z_L}$ to $I_{z_L}$, so no new short cycle. For saturation, the old interval has reverse paths of length at most two for every missing direction. A two-step path using the deleted arc can be replaced by a direct arc or by changing the middle label in the same block. In detail, for a path ending at $R_0$ the first vertex lies in $T$ or $L\setminus\{L_0\}$, and for a path starting at $L_0$ the last vertex lies in $R\setminus\{R_0\}$ or $S$. The deleted pair has paths both ways via $L_1$ and $z_L$. For a gap of $z_L$ in $L_{1,\ldots,r}$ use $L_0$ on the way out and $R_0$ on the way back. For a gap in $R_{2r+1,\ldots,3r}$ use $R_{2r}$ and $R_0$. For a gap in $T$ use a nonzero label of $S$ and $L_{r+1}$. The two new labels reach one another through the respective $S_{r+1}$. This proves saturation.

An interval block is prime. A module containing two labels can be translated to include $0,t$ with $1\le t\le\lfloor k/2\rfloor$. If $t>1$ then 1 distinguishes the pair. From $0,1$ the module must contain $r+1$, and from $1,r+1$ it must contain 2. Translation gives the entire block. Thus a module meeting a block twice contains it. If it meets two different old blocks, a second member of the first block is forced by comparing the $r$ internal predecessors and $r$ internal successors of its first member with the uniform exterior relation apart from at most one exception. For a pair consisting of $z_L$ and an old label in $L$, choose an internal successor of the old label that $z_L$ does not send to. Such a choice exists since $z_L$ has a single exit in $L$. In $R$ use an internal predecessor that does not enter $z_L$, and in $S,T$ use the uniform relation. The two new labels are distinguished by an old one.

Once a whole $L$ or $R$ is present, the opposite endpoint of the deleted arc distinguishes its members. From a whole $L$ and $R_0$, all of $T$ and $S$ are forced by the exterior relations. From a whole $R$ and $L_0$, the same two blocks are forced. This also forces the remaining old labels and then both new ones. Thus the graph is prime.

**PROVED · Moment signs for every $r\ge8$.** Use the same modified $K$ and put $D_1=5D_0=10k(r+1)$. The Gram and strict diagonal dominance arguments above hold for every such $r$. Each outgoing row on old columns has an internal part of size $p=r$ or $2r$ and a part of size at least $3r$ in the next block. For $z_L$ view $R$ as the internal block, and allow the extra label $L_0$. The row size $d_i$ on old columns lies between $4r$ and $p+3r+2$.

For each old $u$, $(KA^T)_{ui}\ge4(r-1)(r+1)^2\ge D_1$. Indeed a row of $K_0$ sees at least $r$ labels in an adjacent block at value $(r+1)^2$ each, using the internal part or the next block according to parity. At most one entry in that row is erased. This proves the $ts$ signs. The upper bound $(KA^T)_{ui}\le(8r+9)D_0\le(2r+1)D_1$ from the full row sum proves the $cs$ signs.

For $ss$ it suffices that $(AKA^T)_{ij}\ge(d_i+d_j-2r)D_1$. If the two next blocks are equal or adjacent, their large parts alone give at least $4(9r^2-2)(r+1)^2\ge(8r+4)D_1$. In the equal case each retained row before the factor four contributes at least $2k(r+1)^2-D_0\ge3r(r+1)^2$ within that part. In the adjacent case each entry before erasures is $4(r+1)^2$. If the next blocks are opposite, use both internal-to-next cross terms. With $p=p_i+p_j\ge2r$ they give at least
$$
 4(3rp-2)(r+1)^2\ \ge\ (4r+4+p)D_1 .
$$
The lab checks the affine slope and the endpoint $p=2r$ by nonnegative coefficients after $r=8+a$. The remaining signs follow from $0\le K_{uv}\le D_1$, $d_i\ge4r$, zero $y$ rows, and $f=Ft$ in moment evaluations. In particular $tf$ on the diagonal vanishes by the erased pairs and the gap support of $K$. This proves (1) with $[bY]=0$ throughout the family. The lab also replays the full matrices at $r=8,9,12,16$.

### PROVED · A missing cubic constraint

In (2) take $i=0,j=k,\ell=k+r$. In the prime version take $i=1,j=k,\ell=k+r$. On the old labels, $O_\ell\subseteq F_i\cup F_j$. The positive integer $t_i t_j$ entries are respectively 49 and $4(r+1)^2$, the latter 324 at order 102. Suppose these moments extend to degree three with multiplication by $b$ preserving the given second moments, all triple products of the listed nonnegative forms nonnegative, and the complementary equalities multiplied by linear forms. Terms containing $y$ vanish when multiplied by two $t$'s, by $t\le b$ and $[by]=0$. The same holds for either new zero-mass label. Now $[t_i t_j f_i]=[t_i t_j f_j]=0$ forces $[t_i t_j t_v]=0$ throughout $F_i\cup F_j$. Consequently
$$
 0\le [t_i t_j s_\ell]=-[b t_i t_j]<0 .
$$
This proves that the displayed pair moments have **no** such cubic extension. It does not assert sufficiency of degree three. Another way to exclude precisely these moments is to impose $f=0$, legitimate at a smallest failure because $x>0$. Indeed $[bf]=F[bt]$ here is nonzero. Thus §1 leaves open the stronger quadratic problem with the positive-support equations imposed from the start.

### BARRIER / KILLED · A separate obstruction to using only relation sums

On the strong saturated prime with masks $(2,4,8,81,227,199,131,7)$ take $b=1$, $t=(1,1,0,0,1,1,1,1)$, $y=0$. Then $s=(0,-1,-1,2,4,3,2,1)$. The individual signs on $s$ fail. Nevertheless, broadcasting scalars to all eight coordinates, **every** $u^TRv$ with $u,v$ from $\mathcal L$ and $R\in\{I,A,A^T,F,J\}$ is nonnegative. Both complementary products vanish coordinatewise and every square is nonnegative at this real point. Hence even a rank-one test defeats an approach that keeps only nonnegative sums over these relations. The obstruction to (1) above is stronger, since there every individual product sign is retained.

## 2. PROVED · Single quadratic proofs on the eight small controls

The order of the tests mattered. I first tested the enlarged list from [Turn 14, §4](dag_turn14_trackA.md), with products
$$
 bs_i,\ bd,\ t_i d,\ y_i d,\ t_i s_j,\ y_i s_j,\
 c_i s_j,\ y_i f_j,\ s_i d,\ t_i c_i
$$
and the same integer approximations to cosine squares summed over rotations. The two signed complementary products and all nonnegative monomials in $Z$ are allowed. The word “narrow” below refers to this exact list.

**BARRIER / KILLED · The narrow template.** For the first seven rows the lab reconstructs an exact nonnegative functional on the monomials. It has $[b^2]=1$, vanishes on both complementary families and is nonnegative on the narrow list, with the indicated $[bY]<1$. These are feasible witnesses, with no claim of optimality or full moment positivity. On the last row a nonzero functional at $[b^2]=0$ rules out demanding strict negativity on every monomial, but 48 nonzero multipliers give a narrow sum bounded coefficientwise by $-6b^2$. Thus the narrow list does prove strictness there with the appropriate target.

| Input | Narrow obstruction $[bY]$ | Full proof | Nonzero terms | Extra squares | Square-generation rounds |
|---|---:|---|---:|---:|---:|
| Five-label | $4/5$ | weak | 31 | 0 | 0 |
| $D_6$ | $4/5$ | weak | 50 | 0 | 0 |
| Prime10 | $36/53$ | strict | 206 | 35 | 7 |
| base10 | $19/20$ | strict | 163 | 0 | 0 |
| Arc12 | $282362789/331326770$ | strict | 284 | 41 | 5 |
| Mirror14 | $273/395$ | strict | 340 | 62 | 11 |
| Best14 | $11417700399/13295534879$ | strict | 351 | 53 | 6 |
| Turn 14 §3 witness | $[b^2]=0$ only | strict | 194 | 0 | 0 |

**PROVED · Full certificates.** The full test allows all pair products in (1). For a weak proof the signed sum of complementary terms plus nonnegative products is bounded coefficientwise by a positive integer multiple of $b(Y-b)$. For strictness the sum is strictly negative in every coefficient. Both contradict a failure. Five-label and $D_6$ actually attain one at respective weights $(1,3,3,3,2)/12$ and $(1,3,0,3,3,2)/12$, so the distinction is necessary.

The search treats upper triangular monomials as LP variables. Each violated positive semidefinite direction proposes a new square, with its eigenvector multiplied by $10^4$ and rounded to integers. A final proof contains only the selected squares and products. No eigenvalue sign is used to prune or certify. Weak proofs recover an exact rational basic solution and clear denominators. Strict proofs round scaled multipliers and require strictly negative integer coefficients on replay. There is no branching. The same process certified twelve additional saturated primes, two at each order 7 through 12. Four used added squares. The input generator, QR basis recovery, every coefficient check and the counts by term type are in the lab.

### PROVED · What the sparse certificates use

For Binary-15, with $S=\{1,2,4,8\}$ and offsets interpreted modulo 15, the 20 nonzero rotation bins are exactly
$$
 bd,\ t_i d,\ y_i d,\ t_i c_i,\ y_i f_i,\quad
 t_i s_{i+S},\ y_i s_{i+S},\ c_i s_{i-S},\quad
 \text{frequency }5,\quad t_i f_i,\ y_i s_i .
$$
Each of the three four-offset families has one common multiplier. For Z31 the 37 bins include $t_i s_{i+j}$ only at $j=3,4,8,9,17$ with unequal coefficients, $c_i s_{i+29}$, $y_i f_i,y_i f_{i+13}$ and six frequencies $3,5,6,10,12,14$. Thus even these rotational proofs select distinct offsets within the same adjacency relation.

On $D_6$ the 50 terms include eight $y_i f_j$, six $s_i f_j$, seven $s_i c_j$, five $f_i f_j$ and five $f_i c_j$. On base10 there are 28 $s_i c_j$, 12 $s_i f_j$ and eight $f_i f_j$. The linear-relaxation witness uses 47 $s_i c_j$ and 33 $t_i c_j$. Prime10 uses 27 $y_i s_j$, 24 $y_i f_j$ and 27 $s_i c_j$ in addition to 35 squares and other terms. Counts describe the returned proofs, not minimal supports. The constructions in §1 exclude a universal identity even if one allows arbitrary variation of these multipliers.

## 3. PROVED · Transitive triangles via a stronger weighted inequality

For this section $q=3$. For a nonnegative vector $x$ of mass one and an **arbitrary** nonnegative vector $y$, set
$$
 r=3Ax+y,\qquad L_i=\min_{k\in\{i\}\cup O_i} r_k,\qquad
 b=x^TL,\qquad G=x^TFx,\qquad D=3G+\|y\|^2-b^2.                  \tag{3}
$$
Here $b$ denotes a weighted mean of local minima. The assertion $D\ge0$ implies the threshold inequality by taking $y$ to be the actual residual and observing that every $L_i$ is at least the desired threshold. For mass $W>0$ use $(x/W,y/W)$, so the corresponding unnormalized bound is $3x^TFx+\|y\|^2\ge(x^TL/W)^2$. At $x=0$ the threshold inequality is immediate.

**Theorem 1.** In each nonempty $O_i$ choose an internal sink $\sigma(i)$, and put $\sigma(i)=i$ at actual sinks. Suppose (3) holds on the subgraph induced by each nonempty proper fiber $S_j=\sigma^{-1}(j)$. Then (3) holds on the graph itself. Consequently it holds whenever these choices can be made recursively down to singletons. In particular the following are sufficient.

* Every $O_i$ induces a DAG. This is hereditary.
* Every nonempty $O_i$ has a sink and each $I_j$ induces a DAG. A held sink in its own fiber just adds a final sink to a DAG.
* There are local sink choices and every fiber has acyclic outgoing neighborhoods. For example, at a non-held head $j$ it suffices that $|O_i\cap I_j|\le3$ for all $i$ in that fiber. For a held head, an extra terminal sink cannot create a cycle.

This proves the threshold inequality for arbitrary weights on these classes. The conditions allow unbounded transitive cliques. Cyclic intervals have acyclic outgoing neighborhoods. Choosing the least numbered eligible sink in Five-label, $D_6$, base10, Arc12 and Best14 gives largest fiber sizes $2,2,3,2,1$ respectively, so all five pass. No use is made of $4y^TAy\le Y^2$, which would already fail on a uniform tight interval of width greater than one.

### PROVED · Normalization at a hypothetical failure

Fix $x$ and minimize $D$ over $y\ge0$. Write $\pi$ for the distribution obtained by sending mass $x_i$ to a chosen member of $\{i\}\cup O_i$, and allow mixtures. Then $b=\min_\pi\pi^Tr$ and $D$ is the maximum of convex quadratics $3G+\|y\|^2-(\pi^Tr)^2$ over the finitely many deterministic choices. A mixture with $\|\pi\|<1$ also gives a coercive lower bound. Such a mixture exists unless $x$ is supported on a single sink, when (3) follows immediately. At a negative minimum the convex first-order condition gives a mixture of minimizing choices with $y-b\pi\ge0$, equal to zero on the positive $y$ coordinates. At a zero coordinate the same inequality gives $b\pi_i=0$. Therefore
$$
 y=b\pi,\quad \sum y_i=b,\quad \|y\|<b,\qquad
 y_j/b\le x_j+x(I_j).                                          \tag{4}
$$
The strict norm bound is from $D<0$. If some fiber is the whole graph then its common head is a sink and $L_i\le y_j$ everywhere, impossible. We may use the induction hypothesis on all nonempty fibers.

### PROVED · A local inequality that pays for shared heads

Put $v_j=x(S_j)$, $A_0=\|v\|^2$,
$$
 e_i=x(F_i\setminus O_{\sigma(i)}),\quad E=x^Te,\qquad
 K=v^Tr-b\ge0 .
$$
We have $O_{\sigma(i)}\subseteq F_i$ by the sink choice and 3-freeness, including at a held sink. For $i\in S_j$ let $m_i=x(O_i\cap S_j)$, $g_i=x(F_i\cap S_j)$, $W_i=O_i\setminus S_j$, and set
$$
 G_0=\sum_i x_i g_i,\qquad
 w_j^2=\sum_{i\in S_j}(y_i^2+3x_i g_i),\qquad w_j\ge0.
$$
Thus $0\le G_0\le E\le G$ and $\|w\|^2=\|y\|^2+3G_0$.

Here is the fiber step, using the exterior containment behind [Turn 13, Theorem 7](dag_turn13_trackB.md). If $i\to k$ inside $S_j$, an external exit of $k$ missed by $i$ cannot enter $I_i$ or equal $i$. It cannot belong to $O_j$ since $j$ is a sink of $O_k$ when $k\ne j$, and a held $j$ has no exits. Hence
$$
 W_k\subseteq W_i\cup\big(F_i\setminus(O_j\cup S_j)\big).
$$
The minimum in (3) computed internally in $S_j$ at $i$ is at least $L_i-3x(W_i)-3(e_i-g_i)$. Apply the unnormalized fiber inequality and sum, omitting zero-mass fibers. This gives
$$
 R:=\sum_i x_i\big(L_i-3x(W_i)\big)
       \le v^Tw+3(E-G_0).                                       \tag{5}
$$
It is the full internal quadratic inequality in (5) that handles transitive edges in a fiber.

Write $d=1-b$ locally. By $v^TAx=G-E$, $2\sum_i x_i m_i=A_0-\|x\|^2-G_0$ and $2x^TAx=1-\|x\|^2-G$,
$$
 \begin{aligned}
 D&=bd+\|y\|^2-v^Ty+K+3E,\\
 3d&=3A_0-2R-3G_0-v^Ty+K+3E .
 \end{aligned}                                                  \tag{6}
$$
Substituting (5) yields the two estimates
$$
 3D+3d^2\ge\|v-w\|^2+2\|v-y\|^2+6E+4K,                           \tag{7}
$$
$$
 3(b-1)+3A_0\le2v^Tw+v^Ty+3(E-G_0)-K.                          \tag{8}
$$
These retain the two different distributions $v,y$ instead of bounding incoming mass by an undirected edge count.

### PROVED · Closing the scalar cases

If $d\ge0$, the first equation in (6) rules out $y=0$ at a negative value. It forces $\|v\|>\|y\|+(bd+3E)/\|y\|\ge\|w\|+d$ since $\|y\|<b$ and $\|w\|^2-\|y\|^2\le3E$. Both norms on the right in (7) then exceed $d$, a contradiction.

Suppose $a=b-1>0$. First $b<19/10$. To see this, put $m=\max x_i$ and suppose $b\ge19/10$. For any actual sink $j$, a row $i$ with $L_i\ge b$ can neither be a sink nor enter $j$ by (4). Its chosen successor $k$ is distinct from $j$. The disjoint rows $O_i,O_k$ give $2b\le r_i+r_k\le3+b-y_j$, whence $\pi_j\le11/19$. At non-held labels $x_i+v_i\le1$. At held labels an excess is at most $x_i$, and at most one can have an excess since it would have $v_i>1/2$. Thus $(x+v)^Ty\le b(1+11m/19)$. Writing $T=x^TAx$, the bounds $b\le x^Tr,v^Tr$ give
$$
 b(1-m)\le3T,\qquad b(1-11m/19)\le3(T+G)\le3(1-m^2-T).
$$
Adding contradicts $(19/10)(2-30m/19)-3(1-m^2)=3(m-1/2)^2+1/20$.

If $A_0\le2/3$, use Cauchy–Schwarz on $2v^T(w-v)+v^T(y-v)$ in (8) and then (7). This gives
$$
 3a<\tfrac3{\sqrt2}\sqrt{A_0}\sqrt{3a^2-6E}+3E
       \le3\sqrt{a^2-2E}+3E\le3a
$$
by $0<a<1$.

For $A_0>2/3$, first exclude a held sink $j$ with $\alpha=x(I_j)+x_j\ge2/3$. Put $\tau=1-\alpha$ and $\epsilon=b-y_j\ge b\tau$ by (4). On the closed predecessors of $j$, $L_i\le y_j$. Elsewhere $L_i\le(3+\epsilon)/2$ by using the two disjoint outgoing rows as above. At any other sink this also follows from $L_i\le\epsilon<3$. Averaging gives
$$
 (1-3\tau/2)\epsilon\le\tau(3/2-b).
$$
For $0<\tau\le1/3$ this contradicts $b>1$. For $\tau=0$ it contradicts $\epsilon>0$.

Now $M=\max v_i$ satisfies $M\ge A_0$ and $A_0\le M^2+(1-M)^2$, so $M>3/4$. Its index $j$ is non-held. Put $\rho=1-M<1/4$. On each fiber, $v|_{S_i}^Ty|_{S_i}\le\|v|_{S_i}\| w_i$. Summing and using Cauchy–Schwarz gives
$$
 2v^Tw+v^Ty\le
 \sqrt{5A_0+4\sum_i v_i\|v|_{S_i}\|}\,\|w\|
 \le\sqrt{2+3A_0+4\rho^2}\,\|w\|.
$$
Indeed $\sum_i v_i\|v|_{S_i}\|\le\sum_k v_kv_{\sigma(k)}\le(1-A_0)/2+\rho^2$. Non-held arcs count each unordered pair at most once and held coordinates have total mass at most $\rho$.

Set $p_0=3(E-G_0)$. We have $\|w\|^2<b^2-p_0$ by $D<0$. Equation (8) and completing a scalar square give
$$
 3a+3A_0<\sqrt{2+3A_0+4\rho^2}\sqrt{b^2-p_0}+p_0
          \le b^2+(2+3A_0+4\rho^2)/4 .
$$
Hence $a-a^2<\rho^2<1/16$. Since $a<9/10$, necessarily $a<1/10$. But $j\notin S_j$, so (7) gives
$$
 M\le\|v-w\|+w_j
 \le\sqrt3\,a+\rho+\sqrt{3/2}\,a+\sqrt{3E}
 \le\rho+(\sqrt3+2\sqrt{3/2})a<3/4.
$$
This contradiction finishes Theorem 1.

**OPEN · Exact scope of the local-sink hypothesis.** A smallest failure of the stronger inequality (3) must have a sinkless nonempty outgoing neighborhood. Existence of sinks in the original neighborhoods alone does not justify recursively assuming their existence on the fibers. For example take any 3-free $H$, send all its vertices to a fresh $j$, add $j\to k$ for a fresh $k$, and add no further arcs. Every nonempty outgoing neighborhood has a sink, yet $H$ is the entire proper fiber of $j$. This example explains the induction issue, and is itself trivial for the threshold inequality. I do not establish the unrestricted local-sink case by this argument.

### PROVED · Ordinary local sinks at a smallest threshold failure

Suppose a graph of minimum order among threshold failures at three has a sink in each $O_i$. It is strong, so there are no held labels. Every proper induced subgraph satisfies the threshold inequality. Then **every** violating point at threshold one satisfies
$$
 W=\sum x_i<1,\qquad 1-V_D(x;1)\le(1-W)^2.                       \tag{9}
$$

Normalize the mass to one and take $b=1/W$, scaling the residuals accordingly. Use $b$ in place of every $L_i$ in the definitions of $R,K$ and in (6). We still have $K\ge0$. For $i\in S_j$ use just the induced subgraph on $T_i=\{i\}\cup(O_i\cap S_j)$. For $k\in T_i$ the exits outside $T_i$ lie in $W_i\cup(F_i\setminus O_j)$. For $k\ne i$ this follows by the same no-triangle containment, now counting internal gaps as well. It follows that each internal residual at threshold $(b-3x(W_i)-3e_i)_+$ is at most $y_k$. The threshold inequality on $T_i$ therefore gives $b-3x(W_i)\le w_j+3e_i$. Summing gives $R\le v^Tw+3E$. Thus (7) holds with $6(E-G_0)$ in place of $6E$. For $d\ge0$ the same norm contradiction applies, since it used only $\|y\|<b$. For $d<0$ we obtain $-D\le d^2$. Undoing the normalization proves (9).

This accounts for how local sinks beat the failed Mantel test. The remaining obstruction at a first failure is on the side $W<1$. In (7) the difference between the stronger fiber argument and the smaller threshold tests is exactly $6G_0$.

## 4. PROVED · Reversal, the all-active regime and curvature

Return to arbitrary $q$ and threshold one. At a positive stationary point set
$$
 y=(\mathbf1-qAx)_+,\quad s=(qAx-\mathbf1)_+,\quad
 Fx=h A^Ty,\quad W=\sum x_i,\quad Y=V=\sum y_i,\quad \delta=1-Y.
$$
Suppose $\delta>0$. Write
$$
 a=x+h y,\qquad B=qW-1,\qquad u=qx-y+s .
$$
Here $B>0$, since $Y\ge n-q(n-1)W$ and $Y<1$. Direct substitution gives
$$
 B\mathbf1-qA^Ta=u,\qquad Fa-hAu=-h(\delta\mathbf1+s+As).
$$
Use the first identity to expand the ordinary, unclipped square, then subtract $\|u_-\|^2$. In detail the ordinary excess is $B(\sum u-B)+(q/h)a^T(Fa-hAu)$, and $q a^T(s+As)=B\sum s-\|s\|^2$ by $y^Ts=0$. Therefore
$$
 \boxed{\ V_{D^\top}(a;B)-B^2
       =-\delta(1+qhY)+\|s\|^2-\|(y-qx)_+\|^2.\ }             \tag{10}
$$
In particular **an all-active failure reverses to a strict failure** at such a point. This proves the all-active assertion on any graph whose converse is threshold-certified. A reverse-certified graph requires $\|s\|^2\ge\delta(1+qhY)+\|(y-qx)_+\|^2$ at a positive failing stationary point. An alternative ordinary-square estimate gains $(\delta+\sum s)^2/(n-1)$ by optimizing the reversed scalar threshold at $B-(\delta+\sum s)/(n-1)=q(W-\mathbf1^TAx/(n-1))$, positive on a nontrivial strong 3-free graph.

**PROVED · Two-sided local sinks at three.** If both orientations of a smallest threshold failure have a sink in every outgoing neighborhood, (9) applies to both whenever they fail. At a positive failing minimum,
$$
 \sum a_i-B=2(1-W)-\delta>0
$$
by (9). Thus the reverse point cannot violate the threshold inequality, even if the reverse graph has other violations. In particular the all-active case is excluded, and the same lower bound on $\|s\|^2$ from (10) is compulsory. This conclusion requires no recursive local-sink assumption.

### PROVED · The Schur test in both orientations

Let $S=\{i:q(Ax)_i\le1\}$, $H_S=F+qh A_S^TA_S$, $v=A_S^T\mathbf1_S$. At a smallest failure choose a minimizer maximizing $|S|$ as in [Turn 12, §10](dag_turn12_trackA.md). Then $H_S\succ0$ and $H_S x=hv$. In particular
$$
 x^TH_S x=(h/q)(|S|-Y),\quad y^TH_S x=h\sum_{i\in S}(Ay)_i,\quad
 qh\left(\sum_{i\in S}(Ay)_i\right)^2
       \le (|S|-Y)(y^TFy+qh\|A_Sy\|^2).                         \tag{11}
$$
The last inequality follows by Cauchy–Schwarz. It gives a lower bound on $|S|-Y$, whereas exclusion needs an upper bound. The deletion bound of Turn 14 (4), with $M=[(q/h)(F+qh A^TA)]^{-1}$, gives $\delta\operatorname{tr}M\le\|x\|^2$. Under (9) this combines with the independent upper bound $\delta\le(1-W)^2$.

In the all-active case put $H=F+qhA^TA$ and $H'=F+qhAA^T$. Then the proposed expression is exactly $Y=n-qh v^TH^{-1}v$ with $v=A^T\mathbf1$. For an all-active smallest-order failure, $H'\succ0$ by (10) and the active-set definiteness theorem on the reverse. In fact the ordinary reversed quadratic has an interior unconstrained minimizer $x'=hH'^{-1}A\mathbf1>0$. The point $a/B$ has negative ordinary excess by (10) before clipping. A segment to the unconstrained minimum stays at negative excess by convexity, and cannot hit a zero coordinate since clipping and deletion would give a smaller failure.

Write $\delta'=1-n+q\mathbf1^TA^Tx'$ and $B'=q\sum x'_i-1$, using the **signed** reversed residual. Then
$$
 Bx'=a+h\delta H'^{-1}\mathbf1,\qquad
 \delta'B=\delta B',\qquad
 BB'=1+qhY+qh\delta\,\mathbf1^TH'^{-1}\mathbf1.                  \tag{12}
$$
The first follows by multiplying by $H'$. For the second, apply $q\mathbf1^TA^T$ and use $\mathbf1^TA^TH'^{-1}\mathbf1=\sum x'_i/h$. For the third, completing the square in the ordinary reversed quadratic at $a$ gives $\delta'B^2=\delta(1+qhY)+qh\delta^2\mathbf1^TH'^{-1}\mathbf1$. These constraints do not assume that the reversed minimum is itself all-active.

**BARRIER / KILLED · Dropping the signs in the all-active inverse test.** On Best14, $H\succ0$ and $Y=1953905896/2130724337<1$ for the signed full solve. But $\min x=-129469247/2130724337$ and $\min y=-388765375/2130724337$. Prime10 has positive $x$ and $\min y=-61454/1402069$. On Five-label the exact full solve has $\min x=1/12$, $\min y=0$, $Y=1$. The lab tests all eight Hessians, excludes Arc12 for lack of positive definiteness, and checks the reversal and Schur identities on the remaining solves wherever applicable.

**OPEN.** I do not prove the unrestricted inverse inequality with $x>0,y\ge0$, nor exclude all inactive rows at first failure. The positive-mass and reverse arguments do not transform an arbitrary clipped counterexample into an all-active one.

## 5. PROVED · Rigidity at all degrees

**Theorem 2.** Let both degrees equal $d>0$, $n=qd+1$, and $r=\lceil q/2\rceil$. Suppose a successor map $\sigma$ makes
$$
 O_i,\ O_{\sigma(i)},\ldots,O_{\sigma^{r-1}(i)}
$$
pairwise disjoint for every $i$. Then the graph is the tight cyclic interval $C_{qd+1}^{1,\ldots,d}$. In particular **a sink in every outgoing neighborhood suffices at $q=3,4$ with no degree restriction**. Indeed the sink gives disjoint adjacent rows. At any cutoff it suffices that every $O_i$ has a sink reachable from every member inside $O_i$ in at most $\lfloor q/2\rfloor+1$ steps. An overlap at offset $k\le r-1$ would give a path of length $k$ from the sink to a member of $O_i$, closing a walk of length at most $q$.

Let $P$ be the row selector and $S_k$ the indicator of directed distances from 1 through $k$. For $k\le r$,
$$
 S_k\ge\sum_{j=0}^{k-1}P^jA,\qquad S_k+S_{q-k}^T\le J-I.
$$
For $q-r\le k\le r$ all the bounds are equalities by counting the $nqd$ positions off the diagonal. The selector is a permutation. If two labels have the same image, their $S_r$ rows consist of their respective outgoing rows plus the same disjoint remainder. An arc $i\to j$ would give $O_j\subseteq S_r(i)$, hence $O_j=O_i$, impossible. For a gap pair neither reaches the other in $r$ steps, contradicting the partition.

### PROVED · Even cutoff $q=2m$

The matrix $T=(I+P+\cdots+P^{m-1})A$ satisfies $T+T^T=J-I$. Each $P$-orbit length is coprime to $m$. Otherwise a nonconstant Fourier mode on the orbit annihilates the geometric sum on the left, so a nonzero zero-sum vector annihilates $T$ on the left. Its Hermitian quadratic form against $T+T^T$ would be both zero and strictly negative. For distinct orbits of sizes $a,b$, the number of tournament arcs between them is $ab$, a multiple of $m$ by the formula for $T$, impossible since $m\ge2$. Label the single orbit so that $\sigma(i)=i+1$.

Put $a_i(k)=A_{i,i+k}$, $p_k=n^{-1}\sum_i a_i(k)$, $c_k=p_k+p_{1-m-k}$ with indices modulo $n$. Averaging the tournament equation gives
$$
 \sum_{j=0}^{m-1}c_{k-j}=1-[k=0].
$$
Consecutive differences and $\gcd(m,n)=1$ give uniqueness. The solution is 1 on offsets $1,1+m,\ldots,1+(2d-1)m$ and zero elsewhere, by disjoint windows. Thus only these offsets occur in $A$. At offset $1+mk+j$, $0\le k<2d$, $0\le j<m$, the tournament equation reads
$$
 a_{i+j}(1+mk)+a_{i+m(k+1)}(1+m(2d-1-k))=1 .
$$
The second term is independent of $j$. Taking $j=0,1$ shows all rows have the same offsets. Write them $1+mk$ for $k\in B\subset\mathbb Z_{2d}$, $|B|=d$. Any two-step sum belongs to $T$ since $m\ge2$. Its offset is $2+m(k+l)$ for $k+l<2d$, and $1+m(k+l-2d)$ otherwise. Both require $k+l\bmod 2d\in B$. Thus $B$ is a subgroup of size $d$, the even residues. Multiplication of labels by $d$ turns offsets $1+qj$ into the steps $d-j$, as claimed.

### PROVED · Odd cutoff $q=2m+1$

The shell $P^mA=S_{m+1}-S_m$ is symmetric, so $A^T=P^mAP^m$. With $L,R$ denoting left and right multiplication by $P$,
$$
 NA=J-I,\qquad N=\sum_{j=0}^m L^j+L^m\sum_{j=1}^m R^j .
$$
For any orbit $C$, the vector $v=A\mathbf1_C$ satisfies
$$
 (I+\cdots+P^{m-1}+(m+1)P^m)v=|C|\mathbf1-\mathbf1_C .
$$
The operator is invertible by strict dominance of its last term in Euclidean norm. The right side is fixed by $P$, hence so is $v$. Thus $qv=|C|\mathbf1-\mathbf1_C$. Integrality forbids a proper orbit. Again label the orbit consecutively.

Set $D=A-PAP^{-1}$. Then $ND=0$. On a simultaneous Fourier mode $(a,b)$ in $\ker N$, subtracting the conjugate of the scalar equation multiplied by $a^mb^m$ gives
$$
 (a-b)(1+\cdots+a^{m-1})(1+\cdots+b^{m-1})=0.
$$
Modes with $a=b$ vanish in $D$. Otherwise the original equation gives either $a^m=b^{m+1}=1$ or $b^m=a^{m+1}=1$. Put $u=\gcd(n,m)$, $v=\gcd(n,m+1)$. Thus
$$
 D_{ij}=U(i\bmod u,j\bmod v)+V(i\bmod v,j\bmod u).
$$
Since $u,v$ are coprime, the zero diagonal gives $V(b,a)=-U(a,b)$ on every residue pair. The selector arcs give $D_{i,i+1}=0$, hence $U(a,b+1)=U(a+1,b)$. Translation by $(1,-1)$ generates the whole residue product. Thus $U$ is constant and $D=0$. Commutation reduces the partition to $\sum_{j=0}^{q-1}P^jA=J-I$. Its row differences give $O_{i+q}=O_i+e_i-e_{i+1}$ in indicator notation. The offsets $1+qj$, $0\le j<d$, satisfy the same equation, so the difference is constant across rows by $\gcd(q,n)=1$ and zero by the diagonal. This proves Theorem 2.

### PROVED · Cayley graphs with a local sink at any cutoff

The ordinary sink hypothesis alone suffices in this case. Let $S$ be the connection set for right multiplication and $B=\{1\}\cup S$. We use $|UV|\ge |U|+|V|-1$ if $U\cap V^{-1}=\{1\}$. Here is a finite proof. Among counterexamples whose product lies in a fixed initial counterexample's product set maximize $|U|+|V|$, then $|U|$. If $U\cap V=\{1\}$ the union gives the bound. Otherwise take $x\in U\cap V$ nonidentity. The transforms
$$
 (U\cup Ux,\ V\cap x^{-1}V),\qquad
 (U\cap Ux^{-1},\ V\cup xV)
$$
have product inside $UV$ and the identity still has a unique representation since $x^{-1}\notin U\cup V$. Their changes in total cardinality are opposite. Neither can increase the total by maximality. But then the first strictly increases $|U|$, since $Ux\subseteq U$ would put $x^{-1}$ in $U$.

Apply this bound to $B^{j-1},B$ for $j\le q$. Girth gives uniqueness, so $|B^j|\ge |B^{j-1}|+d$. Tight order forces equality throughout. A sink $a\in S$ has $aS\cap S=\varnothing$, whence $B^2=B\cup aB$ by cardinality. Multiplying on the right gives $B^j=B^{j-1}\cup aB^{j-1}$. Thus $B^j$ is the disjoint union of the identity and the $j$ sets $a^iS$, $0\le i<j$, by cardinality. The selector $g\mapsto ga$ satisfies Theorem 2.

**OPEN.** At $q\ge5$ on arbitrary regular tight inputs, local sinks alone do not give the longer disjointness assertion by this proof. All sinkless-neighborhood cases outside the finite results below still need a general argument.


## 6. PROVED · All equality cases when every outgoing neighborhood is acyclic

At $q=3$ and threshold one let every $O_i$ induce a DAG. Restrict first to the positive support of $x$. This preserves the hypothesis. Every omitted vertex must have outgoing mass at least $1/3$, since the support already costs at least one. Subject to that condition, for nonempty support equality occurs exactly in the following cases.

1. The support induces a transitive tournament. For more than one vertex its final sink has mass at least $1/3$.
2. The support is $C_{3k+1}^{1,\ldots,k}$, $k\ge1$, with each label replaced by a nonempty transitive tournament. Each block has total mass $m=1/(3k+1)$, and the final sink in each nonsingleton block has mass at least $m/3$.

With empty support equality requires order one. Positive thresholds other than one rescale the weights.

**Proof.** If the gap cost vanishes, orientation and 3-freeness give the transitive tournament case, where the last residual alone costs one. Otherwise write $W$ for the original mass and normalize $x$ and the residual vector by $W$ as in §3. Then $b\ge1/W$, and (3) forces $b=1/W$, $D=0$. In particular this $y$ minimizes $D$ for fixed mass-one $x$, and $\|y\|<b$ by the positive gap cost. Thus (4) holds.

In the scalar proof, $d>0$ still gives $\|v\|>\|w\|+d$ by the strict norm bound. For $a=b-1>0$ the estimates excluding large $b$ and large held fibers are unchanged. In the case $A_0>2/3$ the inequality $a-a^2<\rho^2$ remains strict because $A_0>2/3$ even if the square completion is exact. In the case $A_0\le2/3$ equality throughout the scalar chain requires $E=0$, since $\sqrt{a^2-2E}+E<a$ for $E>0$. Equality in Cauchy–Schwarz then requires
$$
 w-v=2\lambda v,\qquad y-v=\lambda v/2,\qquad \lambda>0,
$$
inconsistent with $\|w\|=\|y\|$. Hence $b=1$ and $W=1$. Equation (7) now gives
$$
 E=G_0=K=0,\qquad v=w=y .
$$

Every nonempty fiber is a transitive tournament by $G_0=0$. Positive support and $E=0$ give $F_i=O_{\sigma(i)}$ for every $i$. The identities $v_j^2=\sum_{i\in S_j}v_i^2$ make the measure $v^2$ invariant under the finite map $\sigma$. It is supported on the cycles, since iterating the map eventually sends all labels into cycles. Conversely $v_j>0$ exactly at heads with a nonempty fiber. Thus each nonempty fiber contains precisely one cycle vertex, the predecessor of its head on a cycle.

Gap rows are constant on each fiber, so by symmetry gap sets are unions of fibers. For a cycle vertex $c$ its outgoing row is the gap row of its cycle predecessor. Thus it is a union of fibers and misses its own fiber. In particular $c$ is the final sink in its fiber. If $c$ sends to another representative, it sends to that entire fiber. Every other member of the fiber of $c$ sends to $c$ and must also send to the entire target fiber by the uniform gaps and triangle exclusion. This proves the substitution assertion on the representatives.

A held cycle vertex would be a global sink with empty gap set. Every other vertex must then select that sink, since all its other exits point to the sink. This would force $G=0$. Thus the induced selector on representatives is a permutation of actual arcs. On this quotient, $F=PA$ and symmetry gives $A^T=PAP$. Hence $A+PA+PAP=J-I$. The odd-cutoff argument of §5 starting at $NA=J-I$ uses no degree assumption when $m=1$. It gives one orbit, order $3k+1$ and the tight interval. Invariance gives equal $v$ on this orbit, so the block masses are $m$. The effective threshold within each block is $1-3km=m$. Its final sink consumes the whole residual square $m^2$ assigned to that block. All preceding residuals vanish exactly under the stated sink mass test. Conversely these weights give equality by direct substitution. The lab checks explicit nonsingleton examples for $1\le k\le7$.

## 7. PROVED · Complete Cayley searches at the specified orders

For a regular graph at $n=qd+1$, $X=I/n$ and $B=I+qA$ give
$$
 D=n(BXB^T-B^TXB)B^{-1}=q^2(AA^T-A^TA)B^{-1}.
$$
Here $B$ is invertible since its determinant is one modulo $q$. The lab tests the common-neighbor counts with their full multiplicities. In every nonempty row of the following tables the whole matrix $D$ is **zero** for every retained connection set. Thus its diagonal and the maximum over reversed arcs are exactly zero, below $q^2/(q+2)$. Empty rows have no maximum.

Counts are for labeled connection sets in the displayed multiplication table, without quotienting by automorphisms. The sink column counts sets with a sink inside the outgoing neighborhood of the identity. Left translation transports this property to every label.

| Group | $q$ | $d$ | Sets | Sink |
|---|---:|---:|---:|---:|
| $C_{21}$ | 4 | 5 | 12 | 12 |
| $C_7\rtimes C_3$ nonabelian | 4 | 5 | 0 | 0 |
| $C_{21}$ | 5 | 4 | 12 | 12 |
| $C_7\rtimes C_3$ nonabelian | 5 | 4 | 0 | 0 |
| $C_{28}$ | 3 | 9 | 36 | 12 |
| $C_7\rtimes C_4$ inversion, $\mathrm{Dic}_7$ | 3 | 9 | 12 | 0 |
| $C_7\times C_2^2$ | 3 | 9 | 0 | 0 |
| Dihedral of order 28 | 3 | 9 | 0 | 0 |
| $C_{25}$ | 4 | 6 | 36 | 20 |
| $C_5^2$ | 4 | 6 | 96 | 0 |
| $C_{29}$ | 4 | 7 | 28 | 28 |

In the nonabelian group of order 21 the two nontrivial cosets of $C_7$ consist of elements of order three, leaving only three inverse pairs. Thus even before testing longer walks neither requested degree is possible.

At order 40 use $C_5\rtimes H$. Entries $u,v$ give the multipliers modulo five of the indicated generators of $H$. For $C_2^3$ only the first generator acts potentially nontrivially. For $D_8,Q_8$ take the order-four generator first and an inverting generator second. Both cutoffs and degrees in this table are fixed at $q=3,d=13$.

| $H$ | $u$ | $v$ | Sets | Sink |
|---|---:|---:|---:|---:|
| $C_8$ | 1 | | 32 | 16 |
| $C_8$ | 4 | | 8 | 0 |
| $C_8$ | 2 | | 8 | 0 |
| $C_4\times C_2$ | 1 | 1 | 32 | 0 |
| $C_4\times C_2$ | 4 | 1 | 16 | 0 |
| $C_4\times C_2$ | 1 | 4 | 0 | 0 |
| $C_4\times C_2$ | 2 | 1 | 8 | 0 |
| $D_8$ | 1 | 1 | 8 | 0 |
| $D_8$ | 4 | 1 | 0 | 0 |
| $D_8$ | 1 | 4 | 0 | 0 |
| $Q_8$ | 1 | 1 | 24 | 0 |
| $Q_8$ | 4 | 1 | 0 | 0 |
| $C_2^3$ | 1 | | 0 | 0 |
| $C_2^3$ | 4 | | 0 | 0 |

**PROVED · Coverage.** At orders 21, 28 and 40 the Sylow subgroup of order 7, 7 and 5 respectively is normal by the Sylow counts. A complementary Sylow subgroup gives the semidirect product. The actions on $C_7$ reduce to the trivial one or the indicated order-three action up to inversion at order 21, and to the trivial one or inversion at order 28. The prime-square and prime orders above are abelian.

For order eight, a noncyclic group either has exponent two or contains a cyclic subgroup of order four. In the latter case choose an outside generator. It centralizes or inverts the cyclic generator. In the commuting case one can make its square trivial by changing the generator. In the inverting case its square is trivial or the central involution. This gives the five choices of $H$. The target of the action is $C_4$. In the cyclic case replace the generator by its inverse if needed. For $C_4\times C_2$, if the first image has order four, multiply the second generator by its square as needed to trivialize the second image. For sign actions with nontrivial second image one can trivialize the first by multiplying the first generator by the second. For $D_8$ both images are signs and a nontrivial first image allows trivializing the second by changing the reflection. For $Q_8$ the three cyclic subgroups of index two are interchangeable. On $C_2^3$ choose a basis adapted to the kernel. Thus the listed actions cover every group at these orders.

**PROVED · Enumeration.** Right multiplication gives arcs $g\to gs$. A forbidden closed walk is precisely a word in the connection set of length one through $q$ equal to the identity. The recursion adds elements in increasing order. It discards self-inverses, cube roots of the identity and inverse pairs. For two selected elements $i,j$ it excludes $(ij)^{-1},(ji)^{-1}$, including the cases of a repeated letter via the two-letter compatibility mask. Cyclic rotation covers every three-letter identity. For $q>3$ it also computes successive product sets through length $q$ on the partial set. All rejections persist under extension. Every surviving leaf is checked again by its adjacency matrix.


### PROVED · Regular switches and directed square reversals

There is a general obstruction to the indicated double-arc switches. In any saturated 3-free graph, replacing $u\to a,v\to b$ on four distinct labels by absent $u\to b,v\to a$ is illegal. The reverse path of length at most two from $b$ to $u$ exists by saturation, and neither removed arc can lie on it. More generally, the same argument excludes any trade between disjoint sets of tails and heads that introduces a new arc. A reverse path starts in the head set and ends in the tail set, so a removed tail-to-head arc cannot be its first or last step.

The lab checks all such two-arc choices and also reverses every directed four-cycle, once per cycle starting at its least label. The legal column refers to those reversals. Here $I_n$ means the tight interval and $4[7],7[4]$ mean the corresponding uniform substitutions of tight intervals.

| Seed | Two-arc choices | Directed squares | Legal reversals |
|---|---:|---:|---:|
| $I_{25}$ | 10,600 | 750 | 0 |
| $I_{28}$ | 16,926 | 1,155 | 0 |
| $4[7]$ | 16,338 | 2,429 | 0 |
| $7[4]$ | 16,702 | 1,799 | 7 |
| $I_{40}$ | 73,060 | 4,550 | 0 |

The seven internal four-cycle reversals in $7[4]$ are isomorphisms and account for all successes. There is no new nonnormal example in these neighborhoods.

**OPEN.** The calculations leave other regular graphs, including larger trades, unresolved. They do not reduce a general tight balanced graph with unequal masses to a regular one. On the normal examples the substitution formula of [Turn 14, Theorem 3](dag_turn14_trackA.md) keeps every normalized commutator entry zero in arbitrary heterogeneous tight trees. No bound on the unrestricted nonnormal ratio or the third-step bracket follows.

## 8. PROVED · Finite adversarial checks

Use the command below from this directory. No cache or generated certificate files are needed.

~~~sh
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn17_trackA_lab.py
~~~

For each cutoff and each order 15 through 36 the lab starts from an interval, a transitive tournament of order $n-q$ on a return cycle of length $q+1$, and a randomly saturated Hamilton cycle, replacing the third start at $(3,31)$ by Z31. There are 44 proposal steps per start including periodic restarts. It mutates and resaturates the graph, uses dense and sparse weight starts, and makes 24 projected optimization steps with active-set Newton proposals. It scores only strong saturated graphs with positive transitive-triple count $T=\sum_{ij}A_{ij}(A^2)_{ij}$. The annealing score is the rational threshold value converted to floating point, minus $0.28T/\binom n3$ and a bonus of $0.035$ for primeness. Acceptance uses a decreasing temperature. The random seed is 170316.

For testing the sign, write $N=\lfloor 10^8/n\rfloor$ and round the clipped $x$ to $z/N$. The integer comparison is
$$
 h\|(N\mathbf1-qAz)_+\|^2+qz^TFz\ \ge\ hN^2 .
$$
A strict reverse inequality prints the matrix, numerator vector, denominator and exact value and stops the run. The proof of each score uses only this comparison. Counts are by scored proposal, allowing repeated graphs and weights.

| $q$ | Scored | Prime | Positive on all labels | Exactly one | Below one | Largest prime $T$ at order 36 |
|---|---:|---:|---:|---:|---:|---:|
| 3 | 2,225 | 903 | 21 | 10 | 0 | 3,296 |
| 4 | 1,682 | 429 | 21 | 3 | 0 | 2,778 |

There was at least one prime at every order for both cutoffs. Every scored point had at least one zero residual. To probe the two moment obstructions separately, twelve starts per graph with 500 optimizer steps gave smallest sampled scores $1734996230871/1731300692521$ on order 76 and $965067512173/961168473664$ on order 102. These 24 checks are additional to the 3,907 above.

**PROVED · Positive and all-active samples.** Retain the prime with the highest $T$ encountered at each order and cutoff, breaking ties by first occurrence. On each of these 44 inputs run twelve L-BFGS-B starts cycling through coordinate floors $0.01/n,0.1/n,0.4/n$. Check the rounded point $z/N$ exactly and then the point $z/\max(N,q\max_i(Az)_i)$. This second point has every row active, including threshold ties. All 528 points had positive coordinates and required a denominator increase. All 1,056 scores were strictly above one. These rescaled points need not be stationary. The total number of rational point evaluations over the three searches is 4,987.

**OPEN.** The sampled minima give no global lower bound. The universal threshold inequality, CH, the full local-sink threshold case, and the unrestricted positive all-active test remain open here. The failure of (1) identifies a specific missing operation, conditioning a covering row on a pair of positive columns. Its cubic implementation excludes both exhibited moment obstructions. The stronger local theorem and reversal identity use different extra information, namely induction on a chosen fiber and strict positivity at a smallest failure.

