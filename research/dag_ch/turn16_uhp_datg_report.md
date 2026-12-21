**PROVED — the first subdiagonal is crossed.**

The new paper theorem establishes
\[
\boxed{\mathrm{CH}(q,r)\quad\text{for every }q\ge4096,\quad r\le q+1.}
\]

The new region is the infinite family \(r=q+1\). Its proof requires no finite UHP certificate tables.

The key discovery is that the pointwise ball-growth floor genuinely fails below the diagonal. At its first failure, the exceptional directed cycles have common external exits. Counting their vertices as centers supplies enough additional reach to compensate for the deficits elsewhere.

I also proved arbitrary-weight SNC from the supplied unweighted theorem, developed the weighted DATG completion and reachability operators, and isolated a whole-plane transport inequality.

**Exact lab passed.** All 26 admissible controls, four additional asymmetric primes and six forbidden controls were checked. The proposed transport inequality passed in both orientations on all 30 admissible inputs.

### Deliverables

- [Full mathematical treatise](dag_turn16_uhp_datg.md)
- [Executive report](turn16_uhp_datg_report.md)
- [Exact verification lab](dag_turn16_uhp_datg_lab.py)

**OPEN:** Full CH remains unresolved. The new crossing theorem has undergone mathematical review and exact arithmetic checks, but has not been formalized in Lean. The bounded portion of the existing upper-half-plane proof still relies on its original verified certificates.