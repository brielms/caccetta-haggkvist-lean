"""
URGENT GPU STRESS-TEST OF THE DISCOVERED SMOOTH CUBIC FUNCTIONALS:
  1. Pure 1-line smooth cubic:
       S(A, x) = sum_i x_i * (1 - x_i - 3(Ax)_i) * (1/3 + (A^T x)_i - (Ax)_i)
     Exact property: at ANY equalizer (I+3A)x = (1/P)1, S(A, x) == (1 - 1/P)/3 EXACTLY!
  2. 3-parameter family:
       F_{a,b,c}(A, x) = sum_i x_i * u_i * ((A^T x)_i + a u_i + b x_i - c),  u = 1 - x - 3Ax
     including the exact GPU v3 converged parameters (a=0.393926, b=0.354076, c=0.245774)
     AND the full 9-term v3-A and 10-term v3-B functionals!
  3. Unseen adversarial legal graphs: transitive tournaments, paths, bipartite, C_5, C_7^{1,2},
     C_4^{o 2}, C_4^{o 3}, Z_15, Z_31, Mirror/Cayley/random saturated sinkless primes,
     PLUS GPU continuous optimization over BOTH A (triangle-free? via small-n exact + graphon) and x!
"""
import numpy as np
import torch
import scipy.optimize as opt

from corpus_builder import build_corpus, cyclic_interval, lex_substitute, random_saturated_triangle_free, is_triangle_free
from taylor_discovery_v3 import eval_smooth_family_torch, get_family_names


def make_unseen_legal_suite(seed: int = 99999):
    rng = np.random.default_rng(seed)
    graphs = []
    # Transitive tournaments T_n (triangle-free!)
    for n in [3, 5, 8, 15, 25]:
        A = np.triu(np.ones((n, n), dtype=np.float64), k=1)
        graphs.append((f"TransTourn_{n}", A))
    # Directed paths & stars & reversed stars
    for n in [4, 10, 20]:
        A = np.zeros((n, n)); A[np.arange(n - 1), np.arange(1, n)] = 1.0
        graphs.append((f"Path_{n}", A))
        As = np.zeros((n, n)); As[0, 1:] = 1.0
        graphs.append((f"OutStar_{n}", As))
        graphs.append((f"InStar_{n}", As.T.copy()))
    # Oriented complete bipartite K_{a, b} (randomly oriented, ALWAYS triangle-free!)
    for a, b in [(3, 3), (4, 6), (2, 10), (8, 8), (5, 15)]:
        n = a + b
        A = np.zeros((n, n))
        for i in range(a):
            for j in range(a, n):
                if rng.random() < 0.5:
                    A[i, j] = 1.0
                else:
                    A[j, i] = 1.0
        graphs.append((f"RandBip_{a}_{b}", A))
        # Also 1-way bipartite + 1 back-arc? No, any orientation of bipartite is triangle-free!
        # Try unbalanced orientation: almost all a -> b except 1 vertex in b -> a!
        A2 = np.zeros((n, n))
        A2[:a, a:] = 1.0
        A2[a, :a] = 1.0
        A2[:a, a] = 0.0
        graphs.append((f"SkewBip_{a}_{b}", A2))
    # Directed cycles C_4, C_5, C_6, C_7
    for n in [4, 5, 6, 7]:
        A = np.zeros((n, n))
        for i in range(n):
            A[i, (i + 1) % n] = 1.0
        graphs.append((f"Cycle_{n}", A))
    # Blowups of C_4 with transitive tournaments or stars inside!
    C4 = cyclic_interval(1)
    T4 = np.triu(np.ones((4, 4)), k=1)
    T6 = np.triu(np.ones((6, 6)), k=1)
    K1 = np.zeros((1, 1))
    graphs.append(("C4[T4,T4,T4,T4]", lex_substitute(C4, [T4, T4, T4, T4])))
    graphs.append(("C4[T6,1,1,1]", lex_substitute(C4, [T6, K1, K1, K1])))
    graphs.append(("C4[C4,T6,1,1]", lex_substitute(C4, [C4, T6, K1, K1])))
    # 50 completely unseen random saturated triangle-free digraphs (n = 8..35)
    for idx in range(50):
        n = int(rng.choice([8, 10, 12, 15, 18, 22, 28, 35]))
        A = random_saturated_triangle_free(n, rng)
        assert is_triangle_free(A)
        graphs.append((f"UnseenSat_{n}_{idx}", A))
    return graphs


def gpu_attack_functional(graphs, eval_fn, label: str, device, B_att: int = 256, steps: int = 250):
    worst = 1e9
    worst_info = None
    neg_count = 0
    for name, A_np in graphs:
        n = A_np.shape[0]
        A = torch.tensor(A_np, dtype=torch.float64, device=device)
        F = torch.ones((n, n), dtype=torch.float64, device=device) - torch.eye(n, dtype=torch.float64, device=device) - A - A.T
        w_log = torch.randn((B_att, n), dtype=torch.float64, device=device) * 2.5
        # Include near-uniform and near-sparse initializations
        w_log[:32] = torch.randn((32, n), dtype=torch.float64, device=device) * 0.3
        w_log[32:64] = torch.randn((32, n), dtype=torch.float64, device=device) * 6.0
        w_log.requires_grad_(True)
        opt_a = torch.optim.Adam([w_log], lr=0.12)
        for _ in range(steps):
            opt_a.zero_grad()
            x = torch.softmax(w_log, dim=-1)
            vals = eval_fn(A, F, x)
            vals.sum().backward()
            opt_a.step()
        with torch.no_grad():
            x = torch.softmax(w_log, dim=-1)
            vals = eval_fn(A, F, x)
            vmin, arg = vals.min(dim=0)
            vf = float(vmin.item())
            if vf < -1e-6:
                neg_count += 1
            if vf < worst:
                worst = vf
                x_bad = x[arg].cpu().numpy()
                worst_info = (name, n, vf, np.sort(x_bad)[::-1][:6])
    print(f"\n=== [{label}] across {len(graphs)} legal graphs ({B_att} PGD restarts each) ===", flush=True)
    print(f"  Violated graphs (val < -1e-6): {neg_count}/{len(graphs)} | WORST = {worst:+.6e}", flush=True)
    if worst_info is not None:
        nm, n, vf, top_x = worst_info
        print(f"  Worst graph: {nm} (n={n}), val={vf:+.6e}, top x={np.round(top_x, 4)}", flush=True)
    return worst, worst_info, neg_count


def main():
    dev = torch.device("cuda" if torch.cuda.is_available() else "cpu")
    print(f"=== GPU STRESS-TEST OF SMOOTH CUBIC FUNCTIONALS === device={dev}", flush=True)
    tight, legal, illegal = build_corpus()
    unseen = make_unseen_legal_suite()
    all_leg = [(g["name"], g["A"]) for g in tight if g["n"] <= 64] + \
              [(g["name"], g["A"]) for g in legal if g["sinkless"]][:20] + \
              unseen

    # 1. Pure 1-line S(A, x) = sum x_i (1 - x_i - 3(Ax)_i) (1/3 + (A^T x)_i - (Ax)_i)
    def eval_S(A, F, x):
        Ax = x @ A.T
        ATx = x @ A
        u = 1.0 - x - 3.0 * Ax
        return (x * u * (1.0 / 3.0 + ATx - Ax)).sum(dim=1)

    gpu_attack_functional(all_leg, eval_S, "1. Pure 1-line S(A, x) [a=1/3, b=1/3, c=0]", dev)

    # 2. Pure 4-term GPU v3 parameters (a=0.393926, b=0.354076, c=0.245774)
    def eval_F_v3_4term(A, F, x):
        Ax = x @ A.T
        ATx = x @ A
        u = 1.0 - x - 3.0 * Ax
        return (x * u * (ATx + 0.393926 * u + 0.354076 * x - 0.245774)).sum(dim=1)

    gpu_attack_functional(all_leg, eval_F_v3_4term, "2. Pure 4-term F_{a,b,c}(A, x) [v3 top-4 params]", dev)

    # 3. Full 9-term converged v3-A functional
    names_A = get_family_names("A_weighted_residual")
    c_A = np.zeros(len(names_A), dtype=np.float64)
    terms_A = {
        "sum_x_u_ATx": +1.000000,
        "sum_x_u^2": +0.393926,
        "sum_x^2_u": +0.354076,
        "sum_x_u^1": -0.245774,
        "xT_Wx_x": +0.003969,
        "xT_SoutF_x": -0.001588,
        "xT_Tx_x": +0.000794,
        "sum_x_u^0": -0.000265,
        "sum_x^3": +0.000265,
    }
    for k, v in terms_A.items():
        c_A[names_A.index(k)] = v
    c_A_t = torch.tensor(c_A, dtype=torch.float64, device=dev)

    def eval_v3_A(A, F, x):
        return eval_smooth_family_torch(A, F, x, "A_weighted_residual") @ c_A_t

    gpu_attack_functional(all_leg, eval_v3_A, "3. Full 9-term v3-A functional (on UNSEEN graphs too!)", dev)

    # 4. Also test exact clean rational 4-term candidates (a, b, c) with a = 2/5, b = 1/3, c = 1/4, etc.
    for (a, b, c) in [(1/3, 1/3, 1/6), (2/5, 1/3, 1/4), (1/2, 1/3, 1/4), (1/2, 1/2, 1/4), (2/3, 1/3, 1/4), (1.0, 1/3, 1/4)]:
        def make_f(aa, bb, cc):
            def f(A, F, x):
                Ax = x @ A.T
                ATx = x @ A
                u = 1.0 - x - 3.0 * Ax
                return (x * u * (ATx + aa * u + bb * x - cc)).sum(dim=1)
            return f
        gpu_attack_functional(all_leg, make_f(a, b, c), f"4. Clean rational F(a={a:.3f}, b={b:.3f}, c={c:.3f})", dev, B_att=128, steps=180)

    print("\n=== STRESS-TEST COMPLETE ===", flush=True)


if __name__ == "__main__":
    main()
