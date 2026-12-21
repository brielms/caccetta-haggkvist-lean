Turn 11 is complete. **CH(3) and all-q CH remain OPEN.**

### Deliverables

- [Mathematical treatise](dag_turn11_trackB.md) — 12 theorems and their proofs
- [Executive report](turn11_trackB_report.md)
- [Exact verification lab](dag_turn11_trackB_lab.py)

### Strongest results

**PROVED — A new scalar sufficient test.** Writing \(m=g-(q-2)o\),

\[
\boxed{
\min_{\substack{0\le w\le qp\\\sum w_i=1}}w^TRm
\le \min_i(R^2m)_i\le M\le P-1.
}
\]

The leftmost quantity is nonnegative on **all 26 admissible controls** and negative on all six forbidden controls. Its universal sign remains open.

**PROVED — Quantitative coalescence.** Every selector on a hypothetical pure minimum at three must satisfy

\[
\sum_i p_i\,p(O_i\cap O_{\sigma(i)})
\ge \frac4{13}P(1-P).
\]

This also forces a nonnegative transitive-boundary circulation of at least that mass.

**PROVED — Green bridge.** Weighted A2 implies \(M\ge0\) through an exact stationary evaluation with a nonnegative entropy remainder.

**BARRIER / KILLED.** Randomized-selector optimization returns exactly \(3P(P-1)\). Universal combined gap routing also fails, with an explicit rational Prime10 obstruction.

### Verification

Both the requested command and `--certificates` completed with exit code 0. All 32 controls passed their exact checks, including the seven requested Hodge optimizations using \(v=p\).

Only the three requested files were created. No Turn 10 files were accessed. The proofs have not been formalized in Lean.