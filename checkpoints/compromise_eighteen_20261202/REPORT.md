# Degree eighteen on the triangle row

## 2 December, through order 53

Lean checked the unconditional degree-18 theorem for every positive order at most 53, with zero diagnostics and the standard axioms. The maximum-indegree-19 case uses a direct table at order 53. The other possible maxima at that order are excluded by adding a source and using the degree-18 tables for maximum indegrees 21 and 22 at order 54. [Theorem](et_Order53.lean) and [mixed padding argument](et_Padding.lean)

**Order 54 alone remains.** The high-indegree tables already exclude maxima 21 and 22 there. The frontier comprises maxima 19 and 20. Some return-count cases have fitted weights or verified individual tables, but a complete Lean cover for those two maxima is missing. In particular, the five two-root trials at overlaps 7 through 11 produced no certificate for the zero-return configuration at maximum 19. The order-53 and two high-indegree proof bundles, sources and receipts are preserved. The arbitrary-degree work now has a separate [report](../triangle_arbitrary_20261202/REPORT.md).

The inherited degree-18 Colab replay subsequently produced proof archives for maximum 19 and return counts 3 through 16. Its final log reports no certificate for return count 2. Counts 0 and 1 also lack a complete exclusion. For maximum 20 there are fitted split tables for counts 2 through 15 and additional witness tables. The maximum-20 case has not been discharged. The three runtime snapshots are stored outside OneDrive under `C:/Users/briel/ch-local-runs/tri11-frame-continuation/tri18-snapshot-<session>.tgz`. The checked order-53 proof and the three tables it uses are committed on the work branch.

## 15:21 UTC on 2 December

Lean verified the unconditional [degree-18 theorem through order 52](et_Order.lean) with zero diagnostics and the three standard axioms. It deletes one vertex at order 52, applies the [degree-17 theorem](../compromise_seventeen_20261202/sv_Triangle.lean), and pads smaller positive orders. The remaining orders are 53 and 54.

For a restart, the [launch script](tri18-run.sh) takes `high`, `split` or `pair`. The input archive `/content/tri18-kit.tgz` contains the generic Python helpers, `compromise_eleven_20261201/order33_flags.py`, and the degree-17 starting tables in their original `checkpoints/` paths. Reattach to the matching session and read the corresponding `.log`, `.pid` and `.rc` files before relaunching a job.

At order 54 a maximum indegree h obeys h > 18 and 3h+94 ≤ 162, hence h is 19, 20, 21 or 22. When h=19 the root has sixteen neutral vertices. Two adjacent zero-return maxima share between seven and eleven heads. The first computational runs compare degree-17 weights with the new populations, fit new pooled or split weights where necessary, and test the five zero-return overlaps. Their durable logs and exit records are under `/content/tri18-*` on `tri13-maxroot` (higher indegrees), `tri17-paired-kernel` (return counts) and `tri17-paired-roots` (two zero-return maxima). [Task and verification criteria](BRIEF.md).
