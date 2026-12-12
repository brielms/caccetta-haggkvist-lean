# The Seymour cap at a minimum and two exact obstructions

The bound $x^\top E x\ge q(q-2)$ remains open here. The results below separate three questions.

* The pointwise cap on $\operatorname{supp}\mu$ can fail at a positive KKT pair, even with a slack vertex.
* A single cap averaged against $\mu$ suffices for literal CH, if supplied at every positive global minimum below the target. Its existence in this regime remains unproved.
* Primality alone does not guarantee the degree-two certificates tested below.

[The cap proof](DirectCH/SeymourCap.lean) and [the minimum reduction](DirectCH/SeymourMinimum.lean) use the definitions from [FracDomNonedge](FracDomNonedge.md). The [integer checker](check_seymour_cap.py) includes the larger examples. Run it with assertions enabled from the repository root.

```text
python checkpoints/direct_capstone/check_seymour_cap.py
```

## A single inequality on the actual multiplier

Let $A$ have rows indexed by tails. Minimize $G=x^\top E x$ over $x\ge0$ with $A^\top x\ge\mathbf1$. Capping every coordinate at one preserves feasibility and can only decrease the objective. A minimum therefore exists on a compact box. If a minimizer has a zero coordinate, delete that vertex. The remaining in-loads are unchanged. Induction on the order reduces the proof to a positive global minimum.

At such a minimum, testing the segment towards any feasible $y$ gives $y^\top E x\ge G$. Use the finite game
\[
                 M_{ij}=(Ex)_j-G A_{ji}.
\]
If a probability $z$ has $Mz<0$, set $t=\min_i(A^\top z)_i$. Then $0\le z^\top E x<Gt$, so $t>0$ and $z/t$ contradicts the segment test. Minimax now gives a probability $p$ with $A(Gp)\le Ex$. Taking $\mu=Gp$ gives
\[
             G=\sum_i\mu_i\le x^\top A\mu\le x^\top Ex=G.
\]
Since $x>0$, this yields $A\mu=Ex$ everywhere and $A^\top x=1$ on $\operatorname{supp}\mu$. This is the proof of `fdnMinimum_multiplier`. The game uses all vertices, so it needs no advance choice of the tight set.

For a probability $\sigma$, the two tests in `AveragedSeymourAtMin` are
\[
 E\sigma\ge(q-2)A\sigma,\qquad
 q\,\mu^\top A^\top\sigma\le\sum_i\mu_i.
\]
Indeed $q-2\le(q-2)x^\top A\sigma\le x^\top E\sigma=\mu^\top A^\top\sigma\le G/q$.
The second test puts a single bound on the average. A vertex may exceed the pointwise cap. With zero primal coordinates, the same calculation works if the Seymour inequality holds on $\operatorname{supp}x$ and $Ex=A\mu$ holds on $\operatorname{supp}x\cup\operatorname{supp}\sigma$.

`fracDomNonedge_of_averagedMin` proves the reduction at each fixed $q\ge3$. `literal_CH_of_averagedMin` uses it for every $q\ge3$ and the existing cutoff-two theorem. Both theorems are conditional. The premise asks for the two tests only at positive global minima of value below $q(q-2)$.

For comparison with the pointwise Farkas test, at $q=3$ the averaged version has just one free price $p\ge0$. For $G>0$ its failure is equivalent to
\[
        \exists p\ge0,\quad A\mu + (A^\top-E)p>(G/3)\mathbf1 .
\]
Indeed separate the probability simplex using nonnegative prices on the Seymour rows and on the single cap. A separator with zero cap price also works after adding a sufficiently small positive cap price. Normalize that price to one. Thus the normalized head distribution is fixed to $\mu/G$. The choice $p=x$ would already separate at any KKT value $G<3$. A proof must use graph structure to rule this out.

## An exact failure of the pointwise cap

Number vertices from zero. The ten-vertex graph $B$ has bit rows
\[
                 (520,481,2,516,13,80,144,272,48,484).
\]
Replace vertex 9 by an arc $9\to10$, keeping all exterior incidences. On this eleven-vertex graph the following vectors give a certificate.
\[
\begin{aligned}
36x&=(21,21,36,15,15,9,9,9,9,3,3),\\
36\mu&=(4,57,4,19,73,8,8,8,8,53,0),\\
40p&=(0,4,0,0,8,0,0,0,0,6,0),\\
40r&=(12,0,10,2,0,4,4,4,4,0,0),\\
20s&=(3,3,3,0,4,1,1,1,1,3,0).
\end{aligned}
\]
The graph is 3-free and maximal. The in-loads are one on $0,\ldots,9$ and $39/36$ at 10. We have $Ex=A\mu$ and $G=121/18$. The dual score $Ar+(A^\top-E)p$ has numerator 14 on the first ten coordinates and 20 on the last, over 40. For any probability $\sigma$ with $E\sigma\ge A\sigma$, pairing with this score gives
\[
  7/20\le r^\top A^\top\sigma+p^\top(A-E)\sigma
       \le \max_{i:\mu_i>0}(A^\top\sigma)_i .
\]
The displayed $s$ attains $7/20$ and passes the averaged test. The exact optimum is therefore greater than $1/3$. Lean checks the lower bound, attainment and impossibility of the pointwise third in `SeymourCapExample`.

The checker also verifies the original $B$ by merging the last two coordinates. On both graphs the prices $(0,0,4,4,4,1,1,1,1,3)/4$, extended by zero if needed, are feasible and have cost $23/4<121/18$. Thus global minimality is a genuinely additional condition.

## Failures with energy tending to three

For any integer $k\ge3$, put $n=3k+1$ and $D=950k+1788$. Start with $C_n(1,\ldots,k)$. Substitute $B$ at 0 and $C_{37}(1,\ldots,12)$ at each of $k,2k+1$. A short directed cycle would project to a short closed walk or stay in one block, so this graph is 3-free. The construction gives positive prices with all in-loads one, $Ex=A\mu$ and
\[
  G=3+\frac{902500k+2010584}{D^2},\qquad
  \tau=\frac{20k+7}{20n}=\frac13+\frac1{60n}.
\]
Here $\tau$ is the minimum of the pointwise cap over the Seymour cone intersected with the simplex. These are stationary values. No global optimality is asserted.

The complete integer formulas for $x,\mu,p,r,s$ are in `near_three`. Distribute each 37-block total uniformly. Write $X,U,P,R,S$ for the five integer vectors after expansion. Their denominators are $37D,37\cdot25D^2,37\cdot40n,37\cdot40n,37\cdot20n$, respectively. Direct summation gives
\[
 A^\top X=37D\mathbf1,\quad 25D\,EX=AU,\quad
 AR+(A^\top-E)P=37(40k+14)\mathbf1 .
\]
The last identity gives the lower bound on $\tau$. On $B$, $(E-A)S$ is 37 times $(4,0,4,1,0,2,2,2,2,0)$ and it vanishes outside. The numerator of $A^\top s$ is $37(20k+7)$ at its largest, attained inside $B$. This proves the upper bound. Moreover $s^\top A\mu=1+3885/(20nD)$, which passes the averaged cap since $3\cdot3885D\le20n(902500k+2010584)$.

Here is why the finite arithmetic checks suffice for the identities for all $k$. After aggregating the two uniform blocks, each input outside the fixed ten-vertex block is affine in $k,j$ at index $ak+j$, $a=0,1,2$ and $1\le j\le k$, apart from separate affine values at the endpoints $j=1,k$. Each exterior neighbor sum is a cyclic interval sum of length $k$. For $3\le j\le k-2$ its endpoints, reduced modulo $3k+1$, stay in the same pieces. Summing an affine function on each piece gives a polynomial of degree at most two. Treat $j=1,2,k-1,k$ separately, as well as the fixed block. The factor $D$ in the second identity multiplies a sum of $X$ entries, which are constant on each piece. All row identities and the cleared total-mass identities thus have degree at most two in either variable. The checker compares the full row vectors at $k=7,8,9$, including at least three interior $j$ in each run. Interpolation first in $j$ and then in $k$ proves the identities. Orders $3\le k\le6$ are checked directly. This argument and the subsequent DNN example are outside the Lean proof.

## Two different values on `dan27_rev`

The checker reverses the [27 bit rows](check_sparse_squares.py). For the clipped scalar functional, `dan27_stationary` gives $x$ with denominator 6908239. Its zero set is $\{0,25,26\}$. The zero set of $d=(1-A^\top x)_+$ is $\{6,25,26\}$, with no load equal to one. The half-gradient $Ex-3Ad$ vanishes on the positive coordinates of $x$ and is strictly positive on the other three. On the positive coordinates, the half-Hessian $E+3A_{:,U}A_{:,U}^\top$ for $U=\{i:d_i>0\}$ has all leading principal minors positive and determinant 393769623. These tests give a **strict local minimum**
\[
          F_3=3\sum_i d_i=\frac{20725026}{6908239}=3+\frac{309}{6908239}.
\]
The first-order term pays for a small increase of the zero coordinates. The strictly positive quadratic form on the other coordinates absorbs the mixed terms by completing squares. The calculation does not establish global optimality.

For the homogeneous degree-two relaxation, the [integer lower triangle](dan27_rev_dnn.txt) encodes a symmetric Gram matrix $G$ in the order $(x_0,\ldots,x_{26},d_0,\ldots,d_{26},t)$. Here $t$ is the scalar threshold and $s=A^\top x+d-t\mathbf1$ is the vector of surpluses. Capping $x$ at $t$ preserves each clipped deficit and can only decrease the nonedge cost. Thus the following 363 linear forms are nonnegative in the capped scalar problem.
\[
 t,\quad x_i,\quad d_i,\quad s_i,\quad t-x_i,\quad t-d_i,\quad
 t-x_i-d_j\quad (i\to j).
\]
Also $d_i s_i=0$ for every $i$. The checker uses fraction-free elimination to verify every leading principal minor of $G$ is positive. It checks every pairwise product of the forms has nonnegative pairing with $G$ and all 27 complementarity products have zero pairing. Yet
\[
 \frac{\langle E,G_{xx}\rangle+3\operatorname{tr}G_{dd}}{G_{tt}}
   =\frac{2958904848}{1000594451}<3.
\]
In particular no PSD term plus a nonnegative combination of these products and arbitrary multiples of the complementarity equations proves the deficit bound on this prime graph. The matrix was found numerically, then rounded and repaired. The stored certificate is verified entirely by integer arithmetic.

## A prime obstruction to the one-vector certificate

Start with the 64-vertex core $C_4[C_4[C_4]]$ in lexicographic order. Mark $0,4,\ldots,60$. For each mark $v$ add a vertex $t_v$ sending an arc to $v$ and receiving arcs from every core vertex outside $\{v\}\cup O_v$. Between new vertices use $t_v\to t_w$ exactly when $v\to w$. The checker verifies 3-freeness, strong connectivity and a two-step path for each ordered nonedge. For each of the 3,160 unordered pairs it repeatedly adjoins every vertex distinguishing two current members by an incoming or outgoing arc. Every closure is the full vertex set. Hence the 80-vertex graph is prime.

For the core define $Y$ with diagonal 156. At the first differing digit of two vertices, the coefficients for neighboring and opposite digits, respectively, are $(17,13),(21,0),(6,0)$ from outermost to innermost. Form the symmetric matrix $H$ on the 80 price coordinates and one scalar $t$ as follows.

* The core block is $Y$ and all 16 new rows and columns vanish.
* The $t$ column has 293 on the core and $H_{tt}=5933$.

The integer checker diagonalizes $Y$ on an orthogonal basis of within-block contrasts and the constant vector. All eigenvalues are nonnegative. The row sum is 1088, and $1088\cdot5933-64\cdot293^2=960768>0$, so $H$ is positive semidefinite. Put
\[
        L=2H+zz^\top,\qquad z=(\mathbf1_{80},20).
\]
The rank-one term ensures positivity on the new vertices. The Gram entries for **all pairs** of the linear forms
\[
             t,\quad x_i,\quad t-x_i,\quad (A^\top x)_i-t
\]
are at least one under $L$. In particular $L$ is doubly nonnegative and satisfies these pairwise products even with the upper bounds $x_i\le t$.

Write $Q=L_{xx}$ and $b=L_{xt}$. The exact pairings are
\[
 \langle E,Q\rangle=28720,\quad\langle J,Q\rangle=145664,\quad
 \mathbf1^\top b=39104,\quad L_{tt}=12266 .
\]
Since $QA\ge b\mathbf1^\top$, every nonnegative row-stochastic $W$ satisfies
\[
 3\langle E+J/3-WA^\top-AW^\top,Q\rangle
 \le 3\cdot28720+145664-6\cdot39104=-2800 .
\]
Thus the residual cannot be a sum of a PSD matrix and an entrywise nonnegative matrix. This conclusion uses the row-stochastic constraint on $W$.

For the homogeneous deficit relaxation take nonnegative deficit variables $d$ with $A^\top x+d\ge t\mathbf1$. Give every $d_i$ a zero Gram row. All pairwise products of the indicated nonnegative forms remain nonnegative, while
\[
 \langle x^\top Ex+3\|d\|^2-3t^2,L\rangle=28720-3\cdot12266=-8078 .
\]
This excludes PSD plus nonnegative combinations of these products, including the usual degree-two relaxation at zero deficit. It says nothing against a stronger relaxation with extra valid inequalities, or against the scalar FDN inequality.

## Two checks on hypotheses

At a minimum of the clipped functional, write $U=\{i:(A^\top x)_i<1\}$ and $T=\{i:(A^\top x)_i=1\}$. For a signed direction $y$ at a positive stationary point the coefficient of $\epsilon^2$ for sufficiently small $\epsilon>0$ is
\[
 y^\top Ey+3\sum_{i\in U}(A^\top y)_i^2+
 3\sum_{i\in T}(-(A^\top y)_i)_+^2 .
\]
The last term follows by expanding the clipped square at zero. In the opposite direction it becomes $3\sum_{i\in T}((A^\top y)_i)_+^2$. If $T$ is nonempty, dropping both one-sided terms needs a separate argument. The minimum reduction above uses the constrained quadratic and requires no such Hessian assumption.

The original companion script computes the cap using all numerically tight vertices. Its LP does not solve for $\mu$. The new checker verifies explicit integer KKT data for `dan27_rev`, `dan10`, `mixed13`, $C_4[C_{10},C_{10},T_6,T_6]$ and the three-level cube. In the first three examples the nonnegative residual $Ex-A\mu$ can be positive at zero primal coordinates, so the checker verifies its vanishing on both supports used in the averaged proof. The limiting $C_4[C_\infty,C_\infty,T_\infty,T_\infty]$ calculation uses exact block masses with the transitive test mass at the source. These examples verify particular witnesses only.
