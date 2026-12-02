# Degree fifteen on the triangle row

[Lean verified every positive order through 43](ff_Order.lean) with zero warnings and the standard axiom guard. Both cases at order 44 have exact linear certificates. At order 45, seventeen parents admit an exact 39-square certificate and eighteen admit a linear certificate. Their finite kernel replays are running. The unresolved case has sixteen parents at order 45. The pooled semidefinite search gave zero separation margin, including when the root satisfies the sharp underpayment condition. Splitting by the number of returning neutrals gives a linear certificate when all thirteen return. A zero margin describes the relaxation and supplies no graph.

The [degree-fourteen theorem](../compromise_fourteen_20261202/ft_Triangle.lean) has passed Lean through order 42. Restriction from 43 to 42 costs at most one outgoing neighbour. At 44 and 45 vertices the maximum-indegree packing inequality is respectively (3h+79\le132) and (3h+79\le135), and a failing graph would have (h>15). The top-order obligation consists of maximum indegrees 16, 17 and 18.

The durable Colab session is `tri13-maxroot`. Discovery logs use `/content/tri15-{44,45}-{h}.{log,rc}` and exact certificates use the suffix `.dual.json`. A replayed graph-level proof at 45 vertices is required to close the rung.
