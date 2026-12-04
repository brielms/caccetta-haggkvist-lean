"""Evaluate the puncture and retained-shell inequalities on exact shell sizes."""
from argparse import ArgumentParser


def allowed_prefix(q, degree, size, boundary, outside, known):
    for rung in range(1, known + 1):
        if size <= q * rung and degree - outside >= rung:
            return False
        if degree > outside and size + boundary * max(0, rung + outside - degree) <= q * rung:
            return False
    return True


def allowed_segment(q, degree, shell, outside, known):
    for kept in range(1, shell + 1):
        # At the i-th deletion the remaining graph has shell-i vertices.
        losses = [min(shell - kept, (shell - i - 1) // q) for i in range(kept)]
        if degree - outside <= max(losses):
            continue
        for rung in range(1, min(known, degree - shell + kept) + 1):
            missing = sum(max(0, rung + outside + loss - degree) for loss in losses)
            if degree + kept + missing <= q * rung:
                return False
    return True


def analyze(q, degree, order, known, shell):
    assert (shell + q - 1) // q <= known
    candidates = range(order - 1 - degree - shell + 1)
    first = allowed_prefix(q, degree, degree, degree, shell, known)
    prefix = [t for t in candidates if first and
              allowed_prefix(q, degree, degree + shell, shell, t, known)]
    segment = [t for t in prefix if allowed_segment(q, degree, shell, t, known)]
    # At zero returns, every head of a second-row vertex is inside the shell
    # or in the third layer. Pick the low row supplied by the shell's own rung.
    zero = [t for t in segment if t + (shell - 1) // q >= degree]
    print(f"q={q} r={degree} n={order} second={shell} "
          f"prefix={prefix} retained={segment} zero_return={zero}", flush=True)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("q", type=int)
    parser.add_argument("degree", type=int)
    parser.add_argument("order", type=int)
    parser.add_argument("known", type=int)
    parser.add_argument("shell", type=int, nargs="+")
    args = parser.parse_args()
    for s in args.shell:
        analyze(args.q, args.degree, args.order, args.known, s)
