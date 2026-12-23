# Colab L4 Proof-Discovery Dossier (CH(3) / Skew-OAI)

Total Colab L4 runtime: `51.31s`.

## Packet 1: Reverse-Engineering Astra §9 Markov Walk P* Past Transitive Triangles
- **Geometric $\text{SNC}_{\text{in+2}}$** ($\max_i \log(l_i s_i / d_i^2) \ge 0$): global min = `+0.000002` at `C7_12` (random viols = `0`).
- **Exact Circulation Ceiling (Max Cycle Mean):**
  - Log-score $\max_{\text{circ }\pi} \sum \pi_i \log(l_i s_i / d_i^2)$: suite min = `+0.000000` (`C7_12@unif`), random viols = `0`.
  - Lin-score $\max_{\text{circ }\pi} \sum \pi_i (l_i + s_i - 2d_i)$: suite min = `-0.000000` (`C7_12@M1_x`), random viols = `1`.
- **12 Explicit Markov Walks (Suite + Adversarial x):**

| Walk | min_log | neg_log | min_lin | neg_lin | worst_lin |
|---|---:|---:|---:|---:|---|
| `P_unif` | `-0.21307` | `32` | `-0.07598` | `33` | `C3[T4]@unif` |
| `P_rev_in` | `-0.44063` | `36` | `-0.17402` | `36` | `C3[T4]@unif` |
| `P_no_shortcut` | `-1.63202` | `36` | `-0.48602` | `37` | `C3[T4]@adv_geom` |
| `P_no_firstleg` | `-0.27859` | `1` | `-0.00000` | `0` | `C7_12@M1_x` |
| `P_fracS_1` | `-0.19874` | `21` | `-0.06661` | `33` | `C3[T4]@unif` |
| `P_fracS_2` | `-0.08059` | `12` | `-0.02858` | `12` | `RegT5[T3]@unif` |
| `P_fracS_4` | `-0.15381` | `3` | `-0.00369` | `1` | `RegT7[T2]@unif` |
| `P_inv_d` | `-0.09490` | `18` | `-0.03226` | `29` | `RegT5[T3]@unif` |
| `P_fracS_inv_d` | `-0.08059` | `12` | `-0.02858` | `12` | `RegT5[T3]@unif` |
| `P_l_over_d` | `-0.04873` | `10` | `-0.01530` | `10` | `RegT5[T3]@unif` |
| `P_s_over_d` | `-0.09490` | `18` | `-0.03226` | `29` | `RegT5[T3]@unif` |
| `P_ls_over_d2` | `-0.01354` | `4` | `-0.00627` | `3` | `RegT7[T2]@unif` |

- **PyTorch L4 GPU Learned Universal LIN Walk:** `min=-0.000000` (`C7_12@M1_x`), `neg=0/54`, exponents `(x, d, l, s, frac_S, shortcut) = [1.746, -1.356, 1.352, 0.049, 1.857, -0.17]`.
- **PyTorch L4 GPU Learned Universal LOG Walk:** `min=+0.000000` (`C7_12@unif`), `neg=0/54`, exponents `(x, d, l, s, frac_S, shortcut) = [2.086, -1.364, 1.361, 0.344, 1.879, -0.198]`.

## Packet 2: Near-Tight Irregular Extremizer Atlas & Winning Dual q* Reverse-Engineering
### Top Irregular Full-Support TF Extremizers for `v(I + 3A) -> 1^-`
| n | v(I+3A) | irreg_L1 | prime | sat | trans_tri |
|---:|---:|---:|---|---|---:|

### Candidate Explicit Row Laws q(D, x) Across Near-Tight Extremizer Atlas
| Row Law | max(q^T M1 x) | fails(>0) | mean_cos(q, q*) | worst_graph |
|---|---:|---:|---:|---|
| `q_oai` | `+0.000000` | `0/9` | `0.9813` | `C4[T2]` |
| `x1_primal` | `+0.000000` | `0/9` | `0.9951` | `C4[T2]` |
| `pi_unif` | `+0.000000` | `0/9` | `0.9946` | `C4[T2]` |
| `pi_fracS` | `+0.000000` | `0/9` | `0.9951` | `C4[T2]` |
| `pi_fracS_invd` | `+0.000000` | `0/9` | `0.9940` | `C4[T2]` |
| `pi_ls_d2` | `+0.000000` | `0/9` | `0.9944` | `C4[T2]` |
| `x_l_over_d` | `+0.000000` | `0/9` | `0.9927` | `C4[T2]` |
| `oai_tt_damp` | `+0.000000` | `0/9` | `0.9506` | `C4[T2]` |
| `half_oai_pi` | `+0.000000` | `0/9` | `0.9942` | `C4[T2]` |

### Out-of-Sample Check of Markov Walks on Newly Discovered SA Near-Tight Graphs
| Walk | min_log | neg_log | min_lin | neg_lin |
|---|---:|---:|---:|---:|
| `P_rev_in` | `+0.09378` | `0/1` | `+0.02842` | `0/1` |
| `P_fracS_1` | `+0.09822` | `0/1` | `+0.02842` | `0/1` |
| `P_fracS_4` | `+0.09822` | `0/1` | `+0.02842` | `0/1` |
| `P_inv_d` | `+0.09865` | `0/1` | `+0.02842` | `0/1` |
| `P_s_over_d` | `+0.09476` | `0/1` | `+0.02842` | `0/1` |
| `P_ls_over_d2` | `+0.09907` | `0/1` | `+0.02842` | `0/1` |
| `P_unif` | `+0.09821` | `0/1` | `+0.02842` | `0/1` |
| `P_no_shortcut` | `+0.09681` | `0/1` | `+0.02842` | `0/1` |
| `P_no_firstleg` | `+0.09882` | `0/1` | `+0.02842` | `0/1` |
| `P_fracS_2` | `+0.09822` | `0/1` | `+0.02842` | `0/1` |
| `P_fracS_inv_d` | `+0.09866` | `0/1` | `+0.02842` | `0/1` |
| `P_l_over_d` | `+0.10151` | `0/1` | `+0.02842` | `0/1` |

## Packet 3: Live `alpha -> 1^+` Phase-Transition Microscope (Real `delta > 0` Minimal CEs)
| alpha | seed | n | m | tf | reg | delta | tr(Pi) | single_arc mu | short_cycle mu | out_star mu | outgoing_cut mu | rand_unbal mu |
|---:|---|---:|---:|---|---|---:|---:|---:|---:|---:|---:|---:|
| 1.50 | `C_3^{1..1}` | 3 | 3 | `False` | `True` | `0.16667` | `0.3279` | `0.5246` | `-0.0000` | `0.5246` | `0.5246` | `0.5246` |
| 1.50 | `C_4^{1..1}` | 4 | 4 | `True` | `True` | `0.12500` | `0.2189` | `0.3623` | `-0.0000` | `0.3623` | `0.3623` | `0.3623` |
| 1.30 | `C_3^{1..1}` | 3 | 3 | `False` | `True` | `0.10000` | `0.3312` | `0.9599` | `-0.0000` | `0.9599` | `0.9599` | `0.9599` |
| 1.30 | `C_4^{1..1}` | 4 | 4 | `True` | `True` | `0.07500` | `0.2300` | `0.6826` | `-0.0000` | `0.6826` | `0.6826` | `0.6826` |
| 1.20 | `C_3^{1..1}` | 3 | 3 | `False` | `True` | `0.06667` | `0.3323` | `1.5106` | `-0.0000` | `1.5106` | `1.5106` | `1.5106` |
| 1.20 | `C_4^{1..1}` | 4 | 4 | `True` | `True` | `0.05000` | `0.2362` | `1.0919` | `-0.0000` | `1.0919` | `1.0919` | `1.0919` |
| 1.12 | `C_3^{1..1}` | 3 | 3 | `False` | `True` | `0.04000` | `0.3330` | `2.6176` | `-0.0000` | `2.6176` | `2.6176` | `2.6176` |
| 1.12 | `C_4^{1..1}` | 4 | 4 | `True` | `True` | `0.03000` | `0.2414` | `1.9188` | `-0.0000` | `1.9188` | `1.9188` | `1.9188` |
| 1.08 | `C_3^{1..1}` | 3 | 3 | `False` | `True` | `0.02667` | `0.3332` | `4.0044` | `-0.0000` | `4.0044` | `4.0044` | `4.0044` |
| 1.08 | `C_4^{1..1}` | 4 | 4 | `True` | `True` | `0.02000` | `0.2442` | `2.9571` | `-0.0000` | `2.9571` | `2.9571` | `2.9571` |
| 1.05 | `C_3^{1..1}` | 3 | 3 | `False` | `True` | `0.01667` | `0.3333` | `6.5027` | `-0.0000` | `6.5027` | `6.5027` | `6.5027` |
| 1.05 | `C_4^{1..1}` | 4 | 4 | `True` | `True` | `0.01250` | `0.2463` | `4.8295` | `-0.0000` | `4.8295` | `4.8295` | `4.8295` |
| 1.03 | `C_3^{1..1}` | 3 | 3 | `False` | `True` | `0.01000` | `0.3333` | `10.9461` | `-0.0000` | `10.9461` | `10.9461` | `10.9461` |
| 1.03 | `C_4^{1..1}` | 4 | 4 | `True` | `True` | `0.00750` | `0.2478` | `8.1611` | `-0.0000` | `8.1611` | `8.1611` | `8.1611` |
