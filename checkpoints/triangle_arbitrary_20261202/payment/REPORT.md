# Same-vertex payment for arbitrary degree

## Verified result

At every positive degree $d$, consider a triangle- and digon-free orientation of order $3d$ and constant outdegree $d$. Suppose every indegree is at least $d-1$ and the graph has no proper nonempty vertex set closed under all outgoing arcs. **At least five distinct vertices have indegree exactly $d-1$, and each reaches every neutral vertex in two steps.** A neutral vertex is distinct from its root and has no arc in either direction with that root. The theorem has no upper bound on the indegrees. [five_tight_rows](FourSupport.lean)

The six modules below passed Lean 4.35.0 with zero diagnostics. The final replays of `SquarePorts`, `SquareBridge` and `FourSupport` included their latest source edits. The guarded terminal theorems report only `propext`, `Classical.choice` and `Quot.sound`.

## Proof and module manifest

| File in dependency order | What the kernel verified |
| --- | --- |
| [ThreeSupport.lean](ThreeSupport.lean) | With three positive balancing roots, their outgoing rows are pairwise disjoint and miss a vertex. This forces four full rows if the minimum degree is $d>0$, the order is at most $3d$, and every neutral row is at most its outgoing row. |
| [SupportClosure.lean](SupportClosure.lean) | For a balanced distribution on full neutral rows, the set of vertices hit by its support is nonempty and outgoing-closed. Every member also has a strict two-step predecessor in the support. Consequently, on an irreducible regular endpoint with $n ≤ 1 + 2d + I(u)$ at every vertex, every vertex receives both kinds of hit from roots attaining equality. |
| [PortCapacity.lean](PortCapacity.lean) | With any marked roots and an induced class $F$, row $x$ can exit to $y$ only if the entering marks of $x$ are disjoint from the outgoing marks of $y$. For a marked $y$, its incoming relation with $x$ must also permit that arc. If each $x ∈ F$ has degree at least $d$ and at most $b$ compatible exits, $2d < \#F + 2b$. The aggregate bound retains each row's own exit count. |
| [SquarePorts.lean](SquarePorts.lean) | At order $3d$, the four-cycle incidence profiles force exactly $d$ double-hit vertices. Opposite hits would leave a vertex's entire row inside this set with itself excluded. Consecutive hits give every single-hit class size $(d-2)/2$. The double-hit vertices then require more internal arcs than an orientation permits. |
| [SquareBridge.lean](SquareBridge.lean) | Four actual marked vertices forming an induced directed four-cycle give these incidence profiles if they all have indegree $d-1$, they hit every vertex, and their incoming and neutral counts agree at each vertex. |
| [FourSupport.lean](FourSupport.lean) | Any set of at most four vertices supplying a parent to every vertex of a triangle-free orientation is an induced directed four-cycle. Exact weighted column balance on that cycle forces all four weights equal. Applying the preceding results to the actual supported distribution proves `five_tight_rows`. |

## Durable probe

The [probe](support_patterns.py) ran on the named `colab-cli` connection `tri17-paired-roots` under PID `85617`. Its VM files use the prefix `/content/pay-support-patterns` with `.py`, `.pid`, `.log` and `.rc`. It exited 0. [Downloaded output](support_patterns.log)

The enumeration found 6, 32 and 317 triangle-free orientations up to relabelling on 3, 4 and 5 support vertices respectively. Positive internal balance was feasible on 1, 2 and 3 classes respectively. All three five-point examples had a source pointing to every other supporting vertex. The script checked reported positive weights with exact fractions. It used a floating-point feasibility solver to exclude other classes. The fractional external-target model reaches density $1/2$ on the directed four-cycle. This explains why the proof needed triangle restrictions on arcs between external vertices.

## Remaining obligation

The same-vertex target is $∃ v,\ |N^{++}(v)| + I(v) ≥ 2d$. The five-row theorem constrains a hypothetical counterexample under its floor and irreducibility hypotheses. For larger supports, identify a nonempty class whose incoming marks and potential external targets make the aggregate capacity inequality impossible. At the square it is the set of double-hit columns. When some indegree lies below $n-1-2d$, the dual distribution may have strict column slack. A proof must also handle those graphs. No additional degree or order has been closed by this lane.
