# Two positive null vectors below the Seymour endpoint

**CH(3) remains open.** [TangentThree](DirectCH/TangentThree.lean)
reduces it to a symmetry question on one invertible matrix. This
strengthens the [support tests](RowThree.md). In particular, the
[30-vertex example](SkewPencil.md) for the earlier crossing condition
does not supply a witness for this reduction.

Write $A$ for adjacency and set
$$
 K=A-A^\top,\qquad B_s=I+(3-s)A+sA^\top,\qquad M_s=B_s-J.
$$
A parameter $r\in[0,1]$ is live on a graph if $M_r z>0$ for some $z>0$.

## A sufficient statement to prove

Take a prime, strongly connected, 3-free graph in which adding any missing
arc creates a short cycle. Take **$0\le s<1$** with $B_s$ invertible.
Put
$$
 u=B_s^{-1}\mathbf1,\qquad v=B_s^{-\top}\mathbf1.
$$
The open test `Tangent.InverseTest n` asks, through order $n$, for
$$
 u>0,\quad v>0,\quad \mathbf1^\top u=1
 \quad\Longrightarrow\quad u=v.
$$
`literal_CH3_of_inverse_symmetry` proves that this implies the literal
ceiling bound for $n\le3r$. The test may be stronger than necessary.

The two totals coincide automatically. With total one, $M_su=0$ and
$v^\top M_s=0$. The equality $u=v$ would give $Ku=0$, so the same
probability would work at **every** parameter. In particular, a graph
whose determinant polynomial $\det M_t$ is nonzero would be excluded
by showing that its singularities below one never have two positive
null vectors.

## What the descent preserves

`Tangent.necessary` takes a shifted failure through order $n$ to
`Tangent.Critical` on at most $n$ vertices. It has all the premises of
the test and **distinct** $u,v$. Both null spaces of $M_s$ are lines.
This says nothing by itself about the multiplicity of $s$ as a
determinant root. Invertibility of $B_s$ follows by pairing $B_s d=0$
with $v$, getting $\sum d_i=0$, and using the right null line.

No smaller 3-free graph is live anywhere on $[0,1]$. When $s>0$, every
positive $w$ on any smaller 3-free graph with $M_s w\ge0$ satisfies
$M_s w=Kw=0$ on that graph. Also, neither orientation admits a probability
$p$ with both $M_0p\le0$ and $M_1p\le0$. Constructing one such probability
in either orientation using the additional hypotheses would suffice by
`literal_CH3_of_tangent`.

There are two possibilities in `Critical.origin`.

* On the original minimum-order live graph the previous `Skew.Crossing`,
  `RowChoice.Obstruction` and failure of `Skew.Bounded` are retained.
* Descent can instead select a smaller graph **at the same $s$**, where
  $0<s<1$ and
  $$
       v^\top Ku=0,\qquad v^\top K B_s^{-1} K u\ge0.
  $$
  One cannot assume that this graph has a live parameter.

## Why no zero coordinates are needed

1. Start with the singular laws from [RowThree](DirectCH/RowThree.lean).
   At zero, `RowChoice.full_zero` excludes a missing coordinate by
   reduction modulo three. In the interior call a positive probability
   uneven if $M_s x=0$ and $Kx\ne0$. If no smaller graph carries one,
   a boundary null probability is balanced on its support, giving the
   forbidden joint price on that support. This works in either orientation.
2. Otherwise choose the smallest graph with an uneven law at this $s$.
   It is too small to be live for any parameter. For $x>0$ with
   $M_s x\ge0$ there cannot be $d,h$ with $M_s d+hKx>0$. Perturbing to
   $(s-\epsilon h,x+\epsilon d)$ would make every row strict.
   [TangentGame](DirectCH/TangentGame.lean) uses finite minimax on both
   signs of these directions to get a probability $y$ with
   $y^\top M_s=0$ and $y^\top Kx=0$.
3. [TangentSupport](DirectCH/TangentSupport.lean) gives the crucial
   strict inequality. A boundary null probability $z$ is balanced on
   its support by minimality. The cut inequality `RowChoice.cut_balance`
   then gives $Kz\ge0$ everywhere. Equality everywhere would give
   $M_0z=0$, impossible with a zero coordinate. Thus $a^\top Kz>0$
   for every $a>0$. In reverse this contradicts $y^\top Kx=0$ if $y$
   is on the boundary. The same argument after completing the graph
   forces every added arc to have zero contribution, impossible for a
   new arc with strictly positive endpoint prices.
4. [TangentSimple](DirectCH/TangentSimple.lean) subtracts the total
   times the probability from any independent null vector. Tilt in
   this zero-sum direction until a coordinate first vanishes. In the
   stationary case choose the sign so the skew pairing cannot increase.
   The boundary exclusion rules out the tilt. The argument for positive
   weak laws on smaller graphs gives [rigidity](DirectCH/TangentRigid.lean)
   since a positive left law forces all weak rows to vanish.
5. [TangentPrime](DirectCH/TangentPrime.lean) contracts a module by
   pooling its mass at one representative. Exterior rows are unchanged.
   Interior rows split into the representative row and the internal
   load. Strict feasibility would pass to a smaller graph. In the
   stationary case rigidity on the quotient and the module forces
   balance on the original graph. A proper terminal set is also
   impossible since the omitted incoming coefficient is $s<1$.
6. For [curvature](DirectCH/TangentCurvature.lean), put $d=B_s^{-1}Ku$,
   $f=B_s^{-1}Kd$. Then $\sum d_i=0$ by stationarity and
   $$
   M_{s+h}(u+hd+h^2f)=-h^2\left(\mathbf1\sum_i f_i+hKf\right).
   $$
   A negative total for $f$ would give a live parameter for small $h>0$.
   This proves the second inequality without a differentiability assumption.

## Exact checks and the range of the test

[check_tangent_three.py](check_tangent_three.py) uses integer determinant
polynomials, real root isolation and cofactor signs. Run it with assertions
enabled alongside [check_skew_three.py](check_skew_three.py) on Colab.

| Graph | Exact outcome |
| --- | --- |
| 30 vertices from `SkewPencil` | The only root on $[0,1]$ is $1$, with multiplicity one. |
| 22 vertices | The unique root on $[0,1]$ lies between $33319/33567$ and $7658/7715$. Both null lines have mixed signs. |
| 10 vertices, prime | There is a root in $(1.444,1.445)$ with $B_s$ invertible and distinct positive normalized laws. |

In the last case the cofactor signs give positive laws, and equality
would imply a common kernel for all $M_t$, contradicting the nonzero
determinant polynomial. This disproves extending the test through
$1.445$ even for prime, completed, strongly connected 3-free graphs.
These examples provide checks on the proposed test. They do not prove it.
