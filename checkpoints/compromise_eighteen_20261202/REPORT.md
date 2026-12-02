# Degree eighteen on the triangle row

## 15:21 UTC on 2 December

Lean verified the unconditional [degree-18 theorem through order 52](et_Order.lean) with zero diagnostics and the three standard axioms. It deletes one vertex at order 52, applies the [degree-17 theorem](../compromise_seventeen_20261202/sv_Triangle.lean), and pads smaller positive orders. The remaining orders are 53 and 54.

For a restart, the [launch script](tri18-run.sh) takes `high`, `split` or `pair`. The input archive `/content/tri18-kit.tgz` contains the generic Python helpers, `compromise_eleven_20261201/order33_flags.py`, and the degree-17 starting tables in their original `checkpoints/` paths. Reattach to the matching session and read the corresponding `.log`, `.pid` and `.rc` files before relaunching a job.

At order 54 a maximum indegree h obeys h > 18 and 3h+94 ≤ 162, hence h is 19, 20, 21 or 22. When h=19 the root has sixteen neutral vertices. Two adjacent zero-return maxima share between seven and eleven heads. The first computational runs compare degree-17 weights with the new populations, fit new pooled or split weights where necessary, and test the five zero-return overlaps. Their durable logs and exit records are under `/content/tri18-*` on `tri13-maxroot` (higher indegrees), `tri17-paired-kernel` (return counts) and `tri17-paired-roots` (two zero-return maxima). [Task and verification criteria](BRIEF.md).
