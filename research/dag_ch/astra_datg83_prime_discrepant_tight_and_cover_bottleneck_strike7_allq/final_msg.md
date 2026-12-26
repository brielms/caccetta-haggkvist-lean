Completed Pillar 83 with all three deliverables.

- [Mathematical report](research/dag_ch/astra_datg83_prime_discrepant_tight_and_cover_bottleneck_strike7_allq/report.md)
- [Standalone exact verifier](research/dag_ch/astra_datg83_prime_discrepant_tight_and_cover_bottleneck_strike7_allq/verify_astra_datg83.py)
- [Concise summary](research/dag_ch/astra_datg83_prime_discrepant_tight_and_cover_bottleneck_strike7_allq/final_msg.md)

**Principal results**

- A common positive tight law satisfies \(\max_i w_i\le1/(q+1)\), with cyclic decomposition at equality.
- At order \(2q+1\), discrepancy requires at least three weight levels and primitive range at least \(3q\) on each side.
- The \(r=0\) minimum-failure branch requires \(\delta\ge4\). Simultaneous zero diagonal with equal minimum degrees requires \(E\ge2q\).
- Two all-\(q\) certificates use selected deletion laws and capacitated contraction repair.
- The unrestricted affordable-cover implication is equivalent to weighted CH, even on strong prime graphs with both orientations affordable.

The exact search examined **1,022 distinct saturated completions**, including 330 prime irregular graphs. None yielded the requested positive tight example.

**Verification passed** — exit code 0, zero warnings, zero bytecode caches, 37.23 seconds wall time, and 13,200 KiB peak RSS.

Prime irregular existence above the tournament endpoint and unrestricted CH remain open. The report concludes with a new one-inverse test for the surviving \(r=0\) obstruction.