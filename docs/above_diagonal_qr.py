"""Draw the above-the-diagonal (q >= r) Caccetta-Haggkvist coverage map for r = 1..240.

Each cell is a (q, r) pair with r <= q <= 270. Highlights the finite strip triangle
between the diagonal q = r and the top strip q = 2r - 6, contrasting:
  - Base pair-count frontier (r >= 232, q >= r + 32, 231 r^2 < q^3)
  - PairBoost v1 (r >= 80, q >= r + 10, 80 r^2 < q^3; 4,450 cells closed, 538 open)
  - PairBoost v2 (kn_PairBoostV2.lean: r >= 43, q >= r + 2, 43 r^2 < q^3; 501 more
    cells closed = 4,951 / 4,988 or 99.26%, leaving only 37 open cells: 28 on q = r
    and 9 on q = r + 1).
Includes a zoomed inset of the r = 10..80, q = 10..88 frontier inside the empty
below-diagonal space so the v2 wedge and all 37 remaining open cells are clearly visible.
"""
from html import escape
from pathlib import Path

here = Path(__file__).resolve().parent

R_MAX = 240
Q_MAX = 270
CELL = 2.5
X0, Y0 = 56, 86
W = Q_MAX * CELL
H = R_MAX * CELL
WIDTH = int(X0 + W + 24)
HEIGHT = int(Y0 + H + 54)

OPEN_37 = (
    {(r, r) for r in list(range(12, 37)) + [38, 40, 42]}
    | {(r + 1, r) for r in [19, 21, 23, 25, 27, 29, 31, 33, 35]}
)

EXCURSION_16 = {
    (14, 13), (16, 15), (18, 17), (19, 18), (20, 18), (21, 20), (22, 20), (23, 22),
    (24, 22), (25, 24), (26, 24), (27, 26), (28, 26), (30, 28), (32, 30), (38, 37),
}


def cell_x(q):
    return X0 + (q - 1) * CELL


def cell_y(r):
    return Y0 + (R_MAX - r) * CELL


def classify(q, r):
    if q < r:
        return None
    if r <= 9:
        return "small"
    if q >= 2 * r - 2:
        return "shen"
    if q > 2 * r - 6:
        return "strip"
    # Inside r >= 10 and r <= q <= 2r - 6 (the 4,988-cell open triangle before PairBoost)
    if r >= 232 or q >= r + 32 or 231 * r * r < q * q * q:
        return "old_pair"
    if r >= 80 or q >= r + 10 or 80 * r * r < q * q * q:
        return "v1_boost"
    if (q, r) in OPEN_37:
        return "open"
    if (q, r) in EXCURSION_16:
        return "v2_exc"
    return "v2_direct"


COLORS = {
    "small":     ("Small degrees (1 <= r <= 9, all n)", "#397aba"),
    "shen":      ("Shen (2000): q >= 2r - 2", "#3fa9b5"),
    "strip":     ("Strip extensions: q > 2r - 6", "#64b5a0"),
    "old_pair":  ("Base pair-count: r >= 232, q >= r + 32, 231 r^2 < q^3", "#8158ac"),
    "v1_boost":  ("PairBoost v1: r >= 80, q >= r + 10, 80 r^2 < q^3", "#188256"),
    "v2_direct": ("PairBoost v2 direct (485): DP + var b + max_d", "#e69f00"),
    "v2_exc":    ("PairBoost v2 b=0 drop (16): closes all q = r + 2", "#00b4d8"),
    "open":      ("Remaining open (37 cells: 28 on q = r, 9 on q = r + 1)", "#d9534f"),
}

out = [
    f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {WIDTH} {HEIGHT}" width="{WIDTH}" height="{HEIGHT}" '
    'font-family="-apple-system,BlinkMacSystemFont,Segoe UI,Helvetica,Arial,sans-serif" font-size="11">',
    '<title>Caccetta-Haggkvist above the diagonal (q >= r): 99.26% of the open triangle closed (37 cells left)</title>',
    '<style>'
    '.t{fill:#57606a}.tb{fill:#24292f}.g{stroke:#d0d7de;stroke-width:.6}.ax{stroke:#8c959f;stroke-width:1}'
    '.sub{fill:#f6f8fa}.box{fill:#ffffff;stroke:#8c959f;stroke-width:1}.zbox{fill:none;stroke:#24292f;stroke-width:1.1;stroke-dasharray:3,2}'
    '@media (prefers-color-scheme:dark){'
    '.t{fill:#9198a1}.tb{fill:#e6edf3}.g{stroke:#30363d}.ax{stroke:#6e7681}'
    '.sub{fill:#161b22}.box{fill:#0d1117;stroke:#6e7681}.zbox{stroke:#e6edf3}}'
    '</style>',
]

# Background for below-diagonal (q < r) region
out.append(f'<rect x="{X0}" y="{Y0}" width="{W:.1f}" height="{H:.1f}" class="sub"/>')

# Legend (4 rows x 2 cols)
keys = list(COLORS.keys())
for idx, k in enumerate(keys):
    label, fill = COLORS[k]
    lx = X0 + (idx % 2) * 340
    ly = 16 + (idx // 2) * 16.5
    out.append(f'<rect x="{lx}" y="{ly - 9.5}" width="10.5" height="10.5" rx="2" fill="{fill}"/>')
    out.append(f'<text class="t" x="{lx + 15}" y="{ly}">{escape(label)}</text>')

# Compress each row into horizontal runs of identical category for tiny, crisp SVG
counts = {k: 0 for k in COLORS}
for r in range(1, R_MAX + 1):
    q = r
    while q <= Q_MAX:
        cat = classify(q, r)
        q2 = q + 1
        while q2 <= Q_MAX and classify(q2, r) == cat:
            q2 += 1
        if cat is not None:
            counts[cat] += (q2 - q)
            x = cell_x(q)
            y = cell_y(r)
            w = (q2 - q) * CELL
            out.append(f'<rect x="{x:.1f}" y="{y:.1f}" width="{w + 0.15:.2f}" height="{CELL + 0.15:.2f}" fill="{COLORS[cat][1]}"/>')
        q = q2

# Subtle gridlines & ticks
for q in [1, 43, 80, 120, 160, 200, 232, 260]:
    x = cell_x(q)
    out.append(f'<line x1="{x:.1f}" y1="{Y0}" x2="{x:.1f}" y2="{Y0 + H:.1f}" class="g" stroke-dasharray="2,3"/>')
    out.append(f'<text class="t" x="{x:.1f}" y="{Y0 + H + 15:.1f}" text-anchor="middle">{q}</text>')
for r in [1, 43, 80, 120, 160, 200, 232]:
    y = cell_y(r) + CELL / 2
    out.append(f'<line x1="{X0}" y1="{y:.1f}" x2="{X0 + W:.1f}" y2="{y:.1f}" class="g" stroke-dasharray="2,3"/>')
    out.append(f'<text class="t" x="{X0 - 7}" y="{y + 4:.1f}" text-anchor="end">{r}</text>')

# Dashed highlight box around the zoomed frontier on the main plot: r = 10..80, q = 10..88
ZR_MIN, ZR_MAX = 10, 80
ZQ_MIN, ZQ_MAX = 10, 88
bx = cell_x(ZQ_MIN) - 1
by = cell_y(ZR_MAX) - 1
bw = (ZQ_MAX - ZQ_MIN + 1) * CELL + 2
bh = (ZR_MAX - ZR_MIN + 1) * CELL + 2
out.append(f'<rect x="{bx:.1f}" y="{by:.1f}" width="{bw:.1f}" height="{bh:.1f}" class="zbox"/>')

# Zoomed inset inside the empty upper-left below-diagonal triangle!
# Diagonal passes through (X0 + 239*2.5, Y0) -> (X0, Y0 + 239*2.5); sum (dx + dy) = 597.5.
# Inset box spans x in [X0+16, X0+296] (w=280), y in [Y0+16, Y0+284] (h=268) => max dx+dy = 580 < 597.5.
IX, IY = X0 + 16, Y0 + 16
IW, IH = 278, 270
ZCELL = 2.85
ZX0 = IX + 32
ZY0 = IY + 26
ZW = (ZQ_MAX - ZQ_MIN + 1) * ZCELL
ZH = (ZR_MAX - ZR_MIN + 1) * ZCELL

# Connector line from main zoom box top-left corner to inset bottom-left/bottom-right
out.append(f'<line x1="{bx:.1f}" y1="{by:.1f}" x2="{IX + 16:.1f}" y2="{IY + IH:.1f}" class="ax" stroke-dasharray="3,3"/>')
out.append(f'<line x1="{bx + bw:.1f}" y1="{by:.1f}" x2="{IX + IW:.1f}" y2="{IY + IH:.1f}" class="ax" stroke-dasharray="3,3"/>')

# Inset card frame
out.append(f'<rect x="{IX}" y="{IY}" width="{IW}" height="{IH}" rx="5" class="box"/>')
out.append(f'<text class="tb" x="{IX + IW / 2:.1f}" y="{IY + 16}" text-anchor="middle" font-size="11.5" font-weight="600">'
           'Zoom: PairBoost v2 frontier (r = 10..80, q = 10..88)</text>')
out.append(f'<rect x="{ZX0:.1f}" y="{ZY0:.1f}" width="{ZW:.1f}" height="{ZH:.1f}" class="sub"/>')

for r in range(ZR_MIN, ZR_MAX + 1):
    q = max(r, ZQ_MIN)
    while q <= ZQ_MAX:
        cat = classify(q, r)
        q2 = q + 1
        while q2 <= ZQ_MAX and classify(q2, r) == cat:
            q2 += 1
        if cat is not None:
            x = ZX0 + (q - ZQ_MIN) * ZCELL
            y = ZY0 + (ZR_MAX - r) * ZCELL
            w = (q2 - q) * ZCELL
            out.append(f'<rect x="{x:.2f}" y="{y:.2f}" width="{w + 0.15:.2f}" height="{ZCELL + 0.15:.2f}" fill="{COLORS[cat][1]}"/>')
        q = q2

# Inset gridlines & ticks
for q in [10, 20, 43, 60, 80]:
    x = ZX0 + (q - ZQ_MIN) * ZCELL
    out.append(f'<line x1="{x:.1f}" y1="{ZY0:.1f}" x2="{x:.1f}" y2="{ZY0 + ZH:.1f}" class="g" stroke-dasharray="2,2"/>')
    out.append(f'<text class="t" x="{x:.1f}" y="{ZY0 + ZH + 13:.1f}" text-anchor="middle" font-size="9.5">{q}</text>')
for r in [10, 20, 43, 60, 80]:
    y = ZY0 + (ZR_MAX - r) * ZCELL + ZCELL / 2
    out.append(f'<line x1="{ZX0:.1f}" y1="{y:.1f}" x2="{ZX0 + ZW:.1f}" y2="{y:.1f}" class="g" stroke-dasharray="2,2"/>')
    out.append(f'<text class="t" x="{ZX0 - 5:.1f}" y="{y + 3:.1f}" text-anchor="end" font-size="9.5">{r}</text>')

out.append(f'<text class="t" x="{ZX0 + 6:.1f}" y="{ZY0 + 18:.1f}" font-size="9.5">Below diagonal</text>')
out.append(f'<text class="t" x="{ZX0 + 6:.1f}" y="{ZY0 + 30:.1f}" font-size="9.5">(q &lt; r)</text>')
out.append(f'<text class="t" x="{ZX0 + ZW / 2:.1f}" y="{IY + IH - 6:.1f}" text-anchor="middle" font-size="9.5" font-weight="600">'
           '501 cells closed by v2 (485 amber + 16 cyan); 37 red cells open</text>')

# Main axes labels
out.append(f'<text class="t" x="{X0 + W / 2:.1f}" y="{Y0 + H + 38:.1f}" text-anchor="middle" font-weight="600">'
           'cutoff q = ⌈n/r⌉  (above the diagonal q ≥ r; 4,951 / 4,988 closed = 99.26%, 37 open in red)</text>')
out.append(f'<text class="t" x="16" y="{Y0 + H / 2:.1f}" text-anchor="middle" transform="rotate(-90 16 {Y0 + H / 2:.1f})" font-weight="600">degree r</text>')
out.append('</svg>')

assert counts["open"] == 37, f"expected 37 open, got {counts['open']}"
assert counts["v2_exc"] == 16, f"expected 16 exc, got {counts['v2_exc']}"
assert counts["v2_direct"] == 485, f"expected 485 direct, got {counts['v2_direct']}"
assert counts["v1_boost"] == 4450, f"expected 4450 v1, got {counts['v1_boost']}"

(here / "above-diagonal-q-r.svg").write_text("\n".join(out) + "\n", encoding="utf-8", newline="\n")
print("wrote above-diagonal-q-r.svg; counts:", counts)
