# Degree eighteen on the triangle row

## Order 54 on 2 December, 20:30 UTC

Lean verified that every vertex of a triangle-free, digon-free 18-outregular candidate has indegree at most 20 and at least 15 strict second neighbors. When the maximum indegree is 19, every maximum shares an out-neighbor with at most two neutral vertices. The latter theorem joins the 14 individual checked return counts from 3 through 16. At maximum indegree 20, if all maxima have zero returns, their closed outgoing neighborhoods pack disjointly, so at most two maxima exist. The three theorem files passed targeted Lean 4.35.0 replay with zero diagnostics and guarded axiom checks. [Ceiling and second neighborhood](et_Ceiling.lean), [return bound](et_Return19.lean), [packing theorem](max20/ZeroMaxima.lean), [individual table receipts](return19/receipts)

The maximum-19 obligation now consists of return counts 0, 1 and 2. For zero returns, integer certificates have been found for five possible overlaps of an adjacent pair of zero-return maxima. The graph-to-certificate bridge is in progress. At maximum 20 the replay covers 15 positive return counts, and an independent packed certificate handles the conditional zero-return case. Both still require completed Lean assembly. The entire degree is verified through order 53. [Maximum 19](low19/REPORT.md), [maximum 20](max20/REPORT.md)

Reattach to `tri18-ladder-verification` for the positive-return tables. The job has PID and exit markers at `/content/positive20-tables.{pid,rc}` and separate `/content/table-*.{log,rc}` for every target. The five compact families are `compact/h20r1` through `compact/h20r5`. The ten affine families are `affine/h20r6` through `affine/h20r15`. The table inputs are indexed by SHA-256 in [the register](max20/positive-tables.jsonl).

## 2 December, through order 53

Lean checked the unconditional degree-18 theorem for every positive order at most 53, with zero diagnostics and the standard axioms. The maximum-indegree-19 case uses a direct table at order 53. The other possible maxima at that order are excluded by adding a source and using the degree-18 tables for maximum indegrees 21 and 22 at order 54. [Theorem](et_Order53.lean) and [mixed padding argument](et_Padding.lean)

**Order 54 alone remains.** The high-indegree tables already exclude maxima 21 and 22 there. The frontier comprises maxima 19 and 20. Some return-count cases have fitted weights or verified individual tables, but a complete Lean cover for those two maxima is missing. In particular, the five two-root trials at overlaps 7 through 11 produced no certificate for the zero-return configuration at maximum 19. The order-53 and two high-indegree proof bundles, sources and receipts are preserved. The arbitrary-degree work now has a separate [report](../triangle_arbitrary_20261202/REPORT.md).

The inherited degree-18 Colab replay subsequently produced proof archives for maximum 19 and return counts 3 through 16. Its final log reports no certificate for return count 2. Counts 0 and 1 also lack a complete exclusion. For maximum 20 there are fitted split tables for counts 2 through 15 and additional witness tables. The maximum-20 case has not been discharged. The three runtime snapshots are stored outside OneDrive under `C:/Users/briel/ch-local-runs/tri11-frame-continuation/tri18-snapshot-<session>.tgz`. The checked order-53 proof and the three tables it uses are committed on the work branch.

## 15:21 UTC on 2 December

Lean verified the unconditional [degree-18 theorem through order 52](et_Order.lean) with zero diagnostics and the three standard axioms. It deletes one vertex at order 52, applies the [degree-17 theorem](../compromise_seventeen_20261202/sv_Triangle.lean), and pads smaller positive orders. The remaining orders are 53 and 54.

For a restart, the [launch script](tri18-run.sh) takes `high`, `split` or `pair`. The input archive `/content/tri18-kit.tgz` contains the generic Python helpers, `compromise_eleven_20261201/order33_flags.py`, and the degree-17 starting tables in their original `checkpoints/` paths. Reattach to the matching session and read the corresponding `.log`, `.pid` and `.rc` files before relaunching a job.

At order 54 a maximum indegree h obeys h > 18 and 3h+94 ≤ 162, hence h is 19, 20, 21 or 22. When h=19 the root has sixteen neutral vertices. Two adjacent zero-return maxima share between seven and eleven heads. The first computational runs compare degree-17 weights with the new populations, fit new pooled or split weights where necessary, and test the five zero-return overlaps. Their durable logs and exit records are under `/content/tri18-*` on `tri13-maxroot` (higher indegrees), `tri17-paired-kernel` (return counts) and `tri17-paired-roots` (two zero-return maxima). [Task and verification criteria](BRIEF.md).
