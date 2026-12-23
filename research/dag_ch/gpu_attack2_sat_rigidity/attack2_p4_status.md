{
  "nbformat": 4,
  "nbformat_minor": 5,
  "metadata": {
    "jupytext": {
      "notebook_metadata_filter": "-all",
      "cell_metadata_filter": "-all",
      "text_representation": {
        "extension": ".md",
        "format_name": "markdown"
      }
    },
    "kernelspec": {
      "name": "python3",
      "language": "python",
      "display_name": "Python 3 (ipykernel)"
    }
  },
  "cells": [
    {
      "id": "c0b435ef",
      "cell_type": "markdown",
      "source": "# Attack 2 Phase 4 Status \u2014 Bimodal-In-Degree Saturated Gap-Product & Split-Core Rising Strike\n- Elapsed: `653.3s` (`10.9m`) | Waves: `20/20`\n- **Best UNWEIGHTED (`x=1/n`) irregular saturated gap-product:** `+0.296296` (n=60, imbal_w=0.03167, src=p4_w11:4A_n60)\n- **Best WEIGHTED FULL-SUPPORT (`imbal_w>=0.04, min_x>=1/(4n)`) saturated gap-product:** `+0.085735` (n=21, imbal_w=0.0403, min_x=0.01194, src=p4_w1:4A_n21)\n- **Best UNCONSTRAINED (`imbal_w>=0.01`) saturated gap-product:** `+0.017695` (n=10, imbal_w=0.01003, min_x=0.00068, src=p4_w8:4B_n10)\n- **Unbalanced tight TF hits (`lam>=0.9999, imbal_w>1e-4`):** `0`\n- **Worst Prime Saturated Rising Directed Coffee Drop (`max R - B`):** `0.146233`\n\n## Top PRIME SATURATED Irregular Extremizers (Phase 4)\n| n | v(I+3A) | imbal_w | TT | Var(d^-) | rising v(C_t) | Coffee Drop R-B |\n|---:|---:|---:|---:|---:|---:|---:|\n| 12 | `0.992637` | `0.01221` | 54 | `0.00029` | `0.99362@0.25` | `-0.001004` |\n| 9 | `0.980316` | `0.03155` | 15 | `0.00128` | \u2014 | \u2014 |\n| 10 | `0.959548` | `0.03767` | 32 | `0.00385` | \u2014 | \u2014 |\n| 12 | `0.958577` | `0.03826` | 65 | `0.00362` | \u2014 | \u2014 |\n| 8 | `0.950535` | `0.04248` | 10 | `0.00411` | `0.95362@0.5` | `-0.008548` |\n| 10 | `0.948659` | `0.04586` | 17 | `0.00229` | \u2014 | \u2014 |\n| 8 | `0.828715` | `0.11489` | 8 | `0.02339` | \u2014 | \u2014 |",
      "metadata": {}
    }
  ]
}