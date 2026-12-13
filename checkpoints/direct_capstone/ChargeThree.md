# Nonedge transport with a variable diagonal

**CH(3) remains open.** The new result is an exact minimax identity and
a direct sufficient condition for the literal three-cycle bound.
The uniform-diagonal version of the transport inequality fails on the
prime 15-vertex example below. A nonuniform choice of five vertices
resolves the same example.

## The open inequality

Write $A$ for binary adjacency, $E=J-I-A-A^\top$ for distinct nonedges,
$H=I+3A-J$, and $F=A-E$. On a nonempty completed, strongly connected
prime 3-free graph, assume that neither orientation has a nonzero
$w\ge0$ with $Fw\ge0$ in that orientation. These restrictions follow
at a first shifted failure by [ContactZeros](ContactZeros.md),
[TransportPrime](DirectCH/TransportPrime.lean) and
[SelectorRadius](DirectCH/SelectorRadius.lean).

Choose one orientation. Let $X$ be symmetric positive semidefinite and
entrywise nonnegative. Set $U=HX$. For a signed vector $z$ define
$$
 g_i(X,z)=
 \sum_{j\in O_i}(U_{ij}-z_j)
 + \sum_{j\in E_i}(z_j-U_{ij})_+ .
$$
Here $O_i$ and $E_i$ are the successors and distinct nonneighbors of $i$.
The question is whether one orientation always satisfies
$$
     U_{ii}>0\quad(\text{all }i)
     \quad\Longrightarrow\quad
     \max_i g_i(X,z)>0\quad(\text{every }z).
     \tag{1}
$$
The orientation must work for all $X$. There is no size-independent
margin in (1).

[ChargeThree](DirectCH/ChargeThree.lean) proves
`literal_CH3_of_charge`. It suffices to establish (1) through the
target order. At a smallest shifted failure the existing inverse
theorem gives $w>0$ with $Hw=\mathbf1$. Take $X=ww^\top$ and $z=w$.
Then $U_{ij}=w_j$ so every diagonal entry is positive and all gains
are zero. The reverse graph has its own strict equalizer. This uses
the original shifted failure directly, without assuming minimality
for the stronger simultaneous row game.

## The transport problem

Fix a budget $K\ge0$. Take a probability vector $\alpha$ and take
$d\ge0$ of total $K$. With $D=\operatorname{diag}(d)$ require
$$
 0\le Z\le DE,\qquad B=DA-Z,\qquad \mathbf1^\top B=0.
$$
The tail indexes the first coordinate of $Z$. In particular,
$\sum_i Z_{ij}=\sum_{i\to j}d_i$. The incoming mass at $j$ is
distributed among its nonneighbors, with capacity $d_i$ at each
nonneighbor $i$. The individual column budgets are feasible exactly
when $F^\top d\le0$. The difficult part is getting them to work together.

Require a single such choice satisfying
$$
            \sum_i \alpha_i U_{ii}\le \sum_{i,j} B_{ij} U_{ij}
       \qquad\text{for every admissible }X .                        \tag{2}
$$
For instance it suffices to give an entrywise nonnegative $M$ for
which the symmetric part of
$(B^\top-\operatorname{diag}(\alpha))H-M$ is positive semidefinite.
There is no need to find a strict inequality on matrices with zeros.

[ChargeMatrix](DirectCH/ChargeMatrix.lean),
[ChargeCut](DirectCH/ChargeCut.lean) and
[ChargeDual](DirectCH/ChargeDual.lean) prove `Charge.balance_iff`.
For a nonempty finite graph, feasibility of (2) is equivalent to
$$
    \min_i U_{ii}\ \le\ K\max_i g_i(X,z)
      \qquad\text{for every admissible }X\text{ and every signed }z. \tag{3}
$$
This holds at a fixed $K$. Condition (3) implies (1). No converse from
the qualitative condition (1) to a finite uniform budget is used.

For (2) to (3), subtract $z_j$ from each entry in column $j$. The
right side of (2) is unchanged by balance. The caps on $Z$ give
an upper bound $\sum_i d_i g_i(X,z)$. The left side of (2) is at
least the smallest diagonal entry.

For (3) to (2), a pure choice consists of a diagonal vertex $a$, a
tail $i$ and a subset $T$ of its nonneighbors. Its payoff is
$$
 K\left(\sum_{j\in O_i}(U_{ij}-z_j)
       -\sum_{j\in T}(U_{ij}-z_j)\right)-U_{aa}.
$$
Choosing $T$ where $U_{ij}\le z_j$ realizes the positive part.
A finite nonnegative combination of tests is one test, since both
$X$ and $z$ combine linearly and the matrix cone is closed under
nonnegative sums. Finite minimax and compactness now give one
probability on the pure choices. Use the marginal at $a$ for $\alpha$,
$K$ times the marginal at $i$ for $d_i$, and $K$ times the mass with
tail $i$ and $j\in T$ for $Z_{ij}$. At $X=0$ the two signs of each
coordinate offset force exact balance. At $z=0$ one recovers (2).

## Exact obstruction and repair

[check_charge_three.py](check_charge_three.py) runs with NumPy and
SymPy on Colab. It checks the following graph and matrices over the
integers, independently of the floating-point search. The row masks are

~~~text
992 2141 2289 2261 417 9984 2976 8992 26112 4096 21002 432 2078 22018 4622
~~~

This is a different graph from the 15-vertex control in
[PeakSquares](PeakSquares.md). It is 3-free, completed, strongly
connected and prime. Strict separating prices in both orientations
exclude all nonzero weak laws. A small uniform perturbation of each
separating price makes its entries strictly positive while retaining
all strict inequalities.

For the displayed orientation, the checker's integer $X,z$ have
$X>0$ entrywise, $X$ positive definite, $\operatorname{tr}(HX)=14$,
and $-g_i$ in vertex order equal to
$$
 (9,15,5,1251,8,282,13,271,6,7,1744,8,9,3,7).
$$
Consequently the right side of (2) is at most $-3K$, while uniform
$\alpha$ gives $14/15$ on the left. **No budget can repair this
uniform choice.** This is an obstruction to (2) with uniform weights.
It does not refute (1), the reverse orientation, or the earlier
certificate with an extra $F^\top N F$ term. Some diagonal entries
of $HX$ are negative.

For the same graph and orientation use
$$
 \alpha=(0,11,0,0,18,0,0,0,10,23,0,0,29,0,0)/91,\qquad K=401/91 .
$$
The checker gives $d,Z,M$ with denominator 91 and proves both
matrix signs using all 15 leading principal minors. The determinant
of $X$ is $1861664688718300126700$. After clearing denominators,
the determinant of the residual plus its transpose is
$15078168045075605849377428$.

The integer example and its graph checks are separate from the general
Lean theorems. The remaining step is a proof of (1) or a universal
construction for (2) on the indicated graph class.
