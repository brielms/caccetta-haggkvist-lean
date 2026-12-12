# An exact obstruction and repair for the minimized shifted form

[NonedgeSPN.lean](DirectCH/NonedgeSPN.lean) checks the graph, both separating vectors and the repair using the repository's `mSubMatForm`. The [standalone checker](check_nonedge_spn.py) also reproduces the integer factorization used in the proof.

Number vertices from zero. Row $i$ of $A$ has a one in column $j$ if bit $j$ of its mask is set. Use
$$
(254,508,8,16,32,68,140,284,572,125).
$$
This graph is 3-free, maximal, strongly connected and prime. Let $d=A^{\mathsf T}\mathbf1$. At $n=10$ and $q=3$ the reduced matrix is
$$
M=9A^{\mathsf T}A-dd^{\mathsf T}+J-I .
$$
We seek an entrywise nonnegative correction $N$ such that $M-N$ is positive semidefinite.

## Why arcs are required

Put $w=(2,2,-1,-1,-1,-1,0,0,2,2)$. Then
$$
Aw=(-2,-2,-1,-1,-1,-1,-2,-1,-2,-2).
$$
We have $\sum w_i=4$, $\|w\|^2=20$, $\|Aw\|^2=25$ and $\sum (Aw)_i=-15$. The minimizing shift is $-5$ and
$$
w^{\mathsf T}Mw=9\cdot25-15^2+4^2-20=-4.
$$

Every positive coordinate points to every negative coordinate. Thus $ww^{\mathsf T}$ is positive semidefinite and nonnegative on nonedges. Any correction vanishing on adjacent pairs gives $w^{\mathsf T}Nw\ge0$, which is impossible. The witness has negative entries on arcs, so it does not disprove ordinary SPN or scalar copositivity.

## Three arc pairs are optimal under the unit cap

Now impose $0\le N\le J-I$. A unit symmetric entry on one opposite-sign pair gives $w^{\mathsf T}Nw=-4$, enough for this particular vector. To test the entire matrix, take
$$
v=(12,9,-6,-6,-6,-5,0,3,9,12).
$$
Its reduced value is $-322$. The only negative product on a nonedge comes from vertices 5 and 7, giving at most 30 units of relief across both orders. Each ordered adjacent entry contributes at most 72 times its coefficient. Thus
$$
72\sum_{i,j:\ A_{ij}+A_{ji}=1}N_{ij}\ \ge\ 292.
$$
A correction on at most two unordered adjacent pairs could supply only 288.

Put ones in both orders of the three arc pairs $\{0,2\},\{0,3\},\{0,4\}$ and the two nonedges $\{4,6\},\{5,7\}$, with zeros everywhere else. The leading principal minors of $M-N$ are
$$
8,\ 64,\ 792,\ 8576,\ 124432,\ 1621984,\ 8730238,\ 60821053,\ 224153044,\ 137587947.
$$
Lean checks a sum of ten squares with positive coefficients after clearing denominators. The proof establishes the unit-capped decomposition for this example. Universal validity of the unit cap remains open.
