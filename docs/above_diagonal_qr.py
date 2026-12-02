"""Draw the above-the-diagonal (q >= r) Caccetta-Haggkvist coverage map for r = 1..240.

Each cell is a (q, r) pair with r <= q <= 270. Highlights the finite strip triangle
between the diagonal q = r and the top strip q = 2r - 6, contrasting the earlier
pair-count frontier (r >= 232, q >= r + 32, 231 r^2 < q^3) against the core-surplus
boosted frontier (r >= 80, q >= r + 10, 80 r^2 < q^3; PublicPairBoost.lean), which
closes 4,450 / 4,988 open cells (89.2%, 492,696 orders for r >= 10), leaving 538.
"""
from html import escape
from pathlib import Path

here = Path(__file__).resolve().parent

R_MAX = 240
Q_MAX = 270
CELL = 2.5
X0, Y0 = 56, 72
W = Q_MAX * CELL
H = R_MAX * CELL
WIDTH = int(X0 + W + 24)
HEIGHT = int(Y0 + H + 54)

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
    # Inside r >= 10 and r <= q <= 2r - 6
    if r >= 232 or q >= r + 32 or 231 * r * r < q * q * q:
        return "old_pair"
    if r >= 80 or q >= r + 10 or 80 * r * r < q * q * q:
        return "new_boost"
    return "open"

COLORS = {
    "small": ("Small degrees (1 ≤ r ≤ 9, all n)", "#397aba"),
    "shen": ("Shen (2000): q ≥ 2r − 2", "#3fa9b5"),
    "strip": ("Strip extensions: q > 2r − 6", "#64b5a0"),
    "old_pair": ("Base pair-count: r ≥ 232, q ≥ r + 32, or 231 r² < q³", "#8158ac"),
    "new_boost": ("Core-surplus boost (NEW): r ≥ 80, q ≥ r + 10, or 80 r² < q³", "#188256"),
    "open": ("Remaining open (538 cells: r ≤ 79, q ≤ r + 9, q³ ≤ 80 r²)", "#d9534f"),
}

out = [
    f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {WIDTH} {HEIGHT}" width="{WIDTH}" height="{HEIGHT}" '
    'font-family="-apple-system,BlinkMacSystemFont,Segoe UI,Helvetica,Arial,sans-serif" font-size="11.5">',
    '<title>Caccetta-Haggkvist above the diagonal (q >= r): 89.2% of the open triangle closed</title>',
    '<style>'
    '.t{fill:#57606a}.g{stroke:#d0d7de;stroke-width:.6}.ax{stroke:#8c959f;stroke-width:1}'
    '.sub{fill:#f6f8fa}'
    '@media (prefers-color-scheme:dark){.t{fill:#9198a1}.g{stroke:#30363d}.ax{stroke:#6e7681}.sub{fill:#161b22}}'
    '</style>',
]

# Background for below-diagonal (q < r) region
out.append(f'<rect x="{X0}" y="{Y0}" width="{W:.1f}" height="{H:.1f}" class="sub"/>')

# Legend (3 rows x 2 cols)
keys = list(COLORS.keys())
for idx, k in enumerate(keys):
    label, fill = COLORS[k]
    lx = X0 + (idx % 2) * 340
    ly = 18 + (idx // 2) * 18
    out.append(f'<rect x="{lx}" y="{ly - 10}" width="11" height="11" rx="2" fill="{fill}"/>')
    out.append(f'<text class="t" x="{lx + 16}" y="{ly}">{escape(label)}</text>')

# Compress each row into horizontal runs of identical category for tiny, crisp SVG!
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
for q in [1, 40, 80, 120, 160, 200, 232, 260]:
    x = cell_x(q)
    out.append(f'<line x1="{x:.1f}" y1="{Y0}" x2="{x:.1f}" y2="{Y0 + H:.1f}" class="g" stroke-dasharray="2,3"/>')
    out.append(f'<text class="t" x="{x:.1f}" y="{Y0 + H + 15:.1f}" text-anchor="middle">{q}</text>')
for r in [1, 40, 80, 120, 160, 200, 232]:
    y = cell_y(r) + CELL / 2
    out.append(f'<line x1="{X0}" y1="{y:.1f}" x2="{X0 + W:.1f}" y2="{y:.1f}" class="g" stroke-dasharray="2,3"/>')
    out.append(f'<text class="t" x="{X0 - 7}" y="{y + 4:.1f}" text-anchor="end">{r}</text>')

# Callout label in the below-diagonal white space
out.append(f'<text class="t" x="{X0 + 18}" y="{Y0 + 36}" font-size="12" font-weight="600">Below diagonal (q &lt; r)</text>')
out.append(f'<text class="t" x="{X0 + 18}" y="{Y0 + 52}" font-size="11">Not plotted here</text>')

# Callout arrow/label pointing to the new emerald wedge & tiny 538-cell open red sliver
out.append(f'<text class="t" x="{X0 + W / 2:.1f}" y="{Y0 + H + 38:.1f}" text-anchor="middle" font-weight="600">'
           'cutoff q = ⌈n/r⌉  (above the diagonal q ≥ r; 4,450 newly closed cells in green, 538 open in red)</text>')
out.append(f'<text class="t" x="16" y="{Y0 + H / 2:.1f}" text-anchor="middle" transform="rotate(-90 16 {Y0 + H / 2:.1f})" font-weight="600">degree r</text>')
out.append('</svg>')

(here / "above-diagonal-q-r.svg").write_text("\n".join(out) + "\n", encoding="utf-8", newline="\n")
print("wrote above-diagonal-q-r.svg; counts:", counts)
