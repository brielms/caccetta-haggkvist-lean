**Turn 4 is complete. CH(3) remains open.** The new reductions isolate a more restrictive candidate for exact closure.

- [dag_turn4.md](./dag_turn4.md) — complete proofs, barriers and remaining conjecture.
- [dag_turn4_lab.py](./dag_turn4_lab.py) — reproducible LP diagnostics and rational certificates. Full run passed.

### PROVED

- **Theorem J, all \(q\).** Exact classification of every optimal KKT pair at a first violation, including the active incoming-mass constraint. An equivalent relaxation produces strictly positive two-level primal and dual laws on **every root deletion, in both orientations**.
- **Theorem K.** Coupled forbidden-rectangle inequalities and a hereditary replacement theorem involving several vertices simultaneously.
- **Theorem L.** Same-order replacements at maximum game value, with exact equality conditions, modular restrictions and a finite optimization over attainable demand levels.

### BARRIERS and diagnostics

| Test | Result |
|---|---:|
| Named root deletions | 212 passed |
| Asymmetric annealing proposals | 19,800 |
| Rationally certified hard cuts | 43 passed |
| Seven-family CH mixture | 3 failures |
| Arithmetic identity checks | 216 passed |

The strongest mixture obstruction has unrestricted optimum \(3\), while the seven-family convex hull has exact minimum \(1618/531>3\).

The three constant-price equations alone also fail on a hard cut of \(C_4\), admitting a positive law with price sum \(10/3\) despite true optimum \(3\).

### Highest-leverage Turn 5 strike

**Force a vertex-saving replacement in Theorem L using the simultaneous positive laws of Theorem J.** The strengthened replacement test recovers exact equality on both tight substitution controls. The outstanding step is proving that every hypothetical first strict failure admits a replacement that saves a vertex, improves a score, or violates the necessary equality conditions.