Completed both deliverables.

- [report.md](research/dag_ch/astra_w3_2_uniform_backward_packing_eq6_closure/report.md)
- [verify_astra_w3_2.py](research/dag_ch/astra_w3_2_uniform_backward_packing_eq6_closure/verify_astra_w3_2.py)

**Main results**

- Proved \(U_3\ge0\) through \(d=7\) and \(U_4\ge0\) through \(d=9\), with unrestricted in-degrees.
- Proved \(U_q\ge0\) at arbitrary degree when every arc has at most \(\max(q+2,\lfloor d/2\rfloor+1)\) common successors.
- Established the exact minimum of \(B_x\) for every prescribed out-neighborhood, including strongly connected Eulerian realizations.
- Constructed Eulerian graphs with arbitrarily long chains of negative allocations and proved their global scores remain positive.
- Derived weighted and higher-radius identities.

**Verification:** Exit code 0, zero warnings, 7.10 seconds, 17,080 KiB peak memory, no `__pycache__`.

No \(U_3<0\) or \(U_4<0\) counterexample was found. The unrestricted all-degree sign remains open, including the Eulerian case.