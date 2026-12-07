"""Draw the full (q, r) Caccetta-Haggkvist verification frontier map for README.md.

Plots cutoff q = ceil(n/r) (x-axis) against minimum outdegree r (y-axis) for
1 <= q, r <= 440, with a zoom inset for 1 <= q, r <= 30. Reflects every
unconditional theorem verified on main:
  - Small degrees: 1 <= r <= 9 (all n; PublicResults.lean)
  - Cutoff q = 3: r <= 17 (all n <= 3r) and r = 18 through n <= 53 (FlagSOSN6T4_17_50.lean)
  - Above the diagonal (q >= r): 100% closed for all r >= 1 (AboveDiagonalAll.lean)
  - First subdiagonal (r = q + 1): 100% closed for all q >= 1 (SubdiagonalAll.lean)
  - Second subdiagonal (r = q + 2): closed for 1 <= q <= 7 and all q >= 395 (SubdiagonalAll.lean)
"""
from html import escape
from pathlib import Path
import xml.etree.ElementTree as ET

here = Path(__file__).resolve().parent

MAX_N = 440
CELL = 1.45
X0, Y0 = 58, 92
W = MAX_N * CELL
H = MAX_N * CELL
WIDTH = int(X0 + W + 24)
HEIGHT = int(Y0 + H + 56)


def cx(q):
    return X0 + (q - 1) * CELL


def cy(r):
    return Y0 + (MAX_N - r) * CELL


LEGEND = [
    ("Shen (2000): q ≥ 2r − 2", "#3fa9b5"),
    ("Above diagonal (q ≥ r): 100% closed (AboveDiagonalAll)", "#188256"),
    ("First subdiagonal (r = q + 1): 100% closed, all q ≥ 1", "#ff3b7f"),
    ("Second subdiagonal (r = q + 2): q ≥ 395 (+ 1 ≤ q ≤ 7)", "#f59e0b"),
    ("Small degrees (1 ≤ r ≤ 9, all n) & q = 3 (r ≤ 17)", "#397aba"),
    ("Open cells (q < r, below proved subdiagonals)", None),
]

out = [
    f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {WIDTH} {HEIGHT}" width="{WIDTH}" height="{HEIGHT}" '
    'font-family="-apple-system,BlinkMacSystemFont,Segoe UI,Helvetica,Arial,sans-serif" font-size="11.5">',
    '<title>Caccetta-Haggkvist Lean 4 verification frontier across (q, r)</title>',
    '<style>'
    '.t{fill:#57606a}.tb{fill:#24292f}.g{stroke:#d0d7de;stroke-width:.6}.ax{stroke:#8c959f;stroke-width:1}'
    '.open{fill:#f6f8fa}.box{fill:#ffffff;stroke:#8c959f;stroke-width:1}'
    '.zbox{fill:none;stroke:#24292f;stroke-width:1.1;stroke-dasharray:3,2}'
    '.ob{fill:#f6f8fa;stroke:#8c959f;stroke-width:.8}'
    '@media (prefers-color-scheme:dark){'
    '.t{fill:#9198a1}.tb{fill:#e6edf3}.g{stroke:#30363d}.ax{stroke:#6e7681}'
    '.open{fill:#161b22}.box{fill:#0d1117;stroke:#6e7681}'
    '.zbox{stroke:#e6edf3}.ob{fill:#161b22;stroke:#6e7681}}'
    '</style>',
]

# Title
out.append(f'<text class="tb" x="{X0}" y="22" font-size="14" font-weight="700">'
           'Caccetta–Häggkvist Verification Frontier (1 ≤ q, r ≤ 440)</text>')

# Legend (3 rows x 2 cols)
for idx, (label, fill) in enumerate(LEGEND):
    lx = X0 + (idx % 2) * 332
    ly = 42 + (idx // 2) * 17
    if fill:
        out.append(f'<rect x="{lx}" y="{ly - 9.5}" width="11" height="11" rx="2" fill="{fill}"/>')
    else:
        out.append(f'<rect x="{lx}" y="{ly - 9.5}" width="11" height="11" rx="2" class="ob"/>')
    out.append(f'<text class="t" x="{lx + 16}" y="{ly}">{escape(label)}</text>')

# Main canvas background (open region)
out.append(f'<rect x="{X0}" y="{Y0}" width="{W:.1f}" height="{H:.1f}" class="open"/>')

# 1. Above diagonal (q >= r): polygon (1,1) -> (440,1) -> (440,440)
pts_above = f"{cx(1):.1f},{cy(1)+CELL:.1f} {cx(MAX_N)+CELL:.1f},{cy(1)+CELL:.1f} {cx(MAX_N)+CELL:.1f},{cy(MAX_N):.1f}"
out.append(f'<polygon points="{pts_above}" fill="#188256"/>')

# 2. Shen (2000) region: q >= 2r - 2 (for r >= 10)
# Top-left vertex at r = 221, q = 440; bottom-left at r = 10, q = 18
pts_shen = (
    f"{cx(18):.1f},{cy(10)+CELL:.1f} "
    f"{cx(MAX_N)+CELL:.1f},{cy(10)+CELL:.1f} "
    f"{cx(MAX_N)+CELL:.1f},{cy(221):.1f}"
)
out.append(f'<polygon points="{pts_shen}" fill="#3fa9b5"/>')

# 3. Small degrees 1 <= r <= 9 (full horizontal band across all q)
out.append(f'<rect x="{cx(1):.1f}" y="{cy(9):.1f}" width="{W:.1f}" height="{9 * CELL:.1f}" fill="#397aba"/>')

# 4. q = 3 vertical bar for r = 1..17 (and partial r = 18 through n = 53)
out.append(f'<rect x="{cx(3):.1f}" y="{cy(17):.1f}" width="{CELL + 1.2:.1f}" height="{17 * CELL:.1f}" fill="#397aba"/>')

# 5. First subdiagonal r = q + 1 (100% closed, ALL q >= 1; rendered crisp 2.6px stroke)
out.append(
    f'<line x1="{cx(1)+CELL/2:.1f}" y1="{cy(2)+CELL/2:.1f}" '
    f'x2="{cx(MAX_N - 1)+CELL/2:.1f}" y2="{cy(MAX_N)+CELL/2:.1f}" '
    'stroke="#ff3b7f" stroke-width="2.8" stroke-linecap="butt"/>'
)

# 6. Second subdiagonal r = q + 2 (tail q >= 395 closed, rendered crisp 2.8px stroke)
out.append(
    f'<line x1="{cx(395)+CELL/2:.1f}" y1="{cy(397)+CELL/2:.1f}" '
    f'x2="{cx(MAX_N - 2)+CELL/2:.1f}" y2="{cy(MAX_N)+CELL/2:.1f}" '
    'stroke="#f59e0b" stroke-width="3.0" stroke-linecap="butt"/>'
)

# Gridlines and ticks
ticks = [1, 50, 100, 150, 200, 250, 300, 350, 395, 440]
for q in ticks:
    x = cx(q) + CELL / 2
    out.append(f'<line x1="{x:.1f}" y1="{Y0}" x2="{x:.1f}" y2="{Y0 + H:.1f}" class="g" stroke-dasharray="2,3"/>')
    out.append(f'<text class="t" x="{x:.1f}" y="{Y0 + H + 15:.1f}" text-anchor="middle" font-size="10.5">{q}</text>')
for r in [1, 50, 100, 150, 200, 250, 300, 350, 395, 440]:
    y = cy(r) + CELL / 2
    out.append(f'<line x1="{X0}" y1="{y:.1f}" x2="{X0 + W:.1f}" y2="{y:.1f}" class="g" stroke-dasharray="2,3"/>')
    out.append(f'<text class="t" x="{X0 - 7}" y="{y + 3.5:.1f}" text-anchor="end" font-size="10.5">{r}</text>')

# Direct annotations on main plane
out.append(f'<text fill="#ffffff" x="{cx(325):.1f}" y="{cy(95):.1f}" font-size="12" font-weight="600">Shen (2000)</text>')
out.append(f'<text fill="#ffffff" x="{cx(310):.1f}" y="{cy(220):.1f}" font-size="12" font-weight="600">Above diagonal</text>')
out.append(f'<text fill="#ffffff" x="{cx(310):.1f}" y="{cy(206):.1f}" font-size="10.5">100% closed (q ≥ r)</text>')
out.append(f'<text fill="#ff3b7f" x="{cx(175):.1f}" y="{cy(215):.1f}" font-size="11.5" font-weight="700" '
           f'transform="rotate(-45 {cx(175):.1f} {cy(215):.1f})">r = q + 1 (100% closed, all q ≥ 1)</text>')
out.append(f'<text fill="#d97706" x="{cx(345):.1f}" y="{cy(425):.1f}" font-size="10.5" font-weight="700" text-anchor="end">'
           'r = q + 2 (q ≥ 395)</text>')
out.append(f'<line x1="{cx(349):.1f}" y1="{cy(422):.1f}" x2="{cx(408):.1f}" y2="{cy(412):.1f}" stroke="#d97706" stroke-width="1.2"/>')

# Main border
out.append(f'<rect x="{X0}" y="{Y0}" width="{W:.1f}" height="{H:.1f}" fill="none" class="ax"/>')

# Zoom box on main plot: 1 <= q, r <= 30
ZMAX = 30
bx = cx(1) - 1
by = cy(ZMAX) - 1
bw = ZMAX * CELL + 2
bh = ZMAX * CELL + 2
out.append(f'<rect x="{bx:.1f}" y="{by:.1f}" width="{bw:.1f}" height="{bh:.1f}" class="zbox"/>')

# Zoom inset card in top-left open region
IX, IY = X0 + 18, Y0 + 18
IW, IH = 274, 278
ZCELL = 7.2
ZX0 = IX + 34
ZY0 = IY + 28
ZW = ZMAX * ZCELL
ZH = ZMAX * ZCELL

out.append(f'<line x1="{bx:.1f}" y1="{by:.1f}" x2="{IX + 12:.1f}" y2="{IY + IH:.1f}" class="ax" stroke-dasharray="3,3"/>')
out.append(f'<line x1="{bx + bw:.1f}" y1="{by:.1f}" x2="{IX + IW - 12:.1f}" y2="{IY + IH:.1f}" class="ax" stroke-dasharray="3,3"/>')

out.append(f'<rect x="{IX}" y="{IY}" width="{IW}" height="{IH}" rx="6" class="box"/>')
out.append(f'<text class="tb" x="{IX + IW / 2:.1f}" y="{IY + 18}" text-anchor="middle" font-size="11.5" font-weight="700">'
           'Zoom: Small (q, r) Frontier (1 ≤ q, r ≤ 30)</text>')
out.append(f'<rect x="{ZX0:.1f}" y="{ZY0:.1f}" width="{ZW:.1f}" height="{ZH:.1f}" class="open"/>')

for r in range(1, ZMAX + 1):
    for q in range(1, ZMAX + 1):
        fill = None
        if r <= 9 or (q == 3 and r <= 17):
            fill = "#397aba"
        elif q >= 2 * r - 2:
            fill = "#3fa9b5"
        elif q >= r:
            fill = "#188256"
        elif r == q + 1:
            fill = "#ff3b7f"
        if fill:
            x = ZX0 + (q - 1) * ZCELL
            y = ZY0 + (ZMAX - r) * ZCELL
            out.append(f'<rect x="{x:.2f}" y="{y:.2f}" width="{ZCELL - 0.55:.2f}" height="{ZCELL - 0.55:.2f}" fill="{fill}"/>')

# Highlight (q = 3, r = 18) partial cell (n <= 53 proved, n = 54 open)
px = ZX0 + (3 - 1) * ZCELL
py = ZY0 + (ZMAX - 18) * ZCELL
out.append(f'<rect x="{px:.2f}" y="{py:.2f}" width="{ZCELL - 0.55:.2f}" height="{ZCELL - 0.55:.2f}" fill="#93c5fd" stroke="#2563eb" stroke-width="0.6"/>')

for v in [1, 5, 10, 15, 20, 25, 30]:
    x = ZX0 + (v - 1) * ZCELL + ZCELL / 2
    out.append(f'<text class="t" x="{x:.1f}" y="{ZY0 + ZH + 13:.1f}" text-anchor="middle" font-size="9.5">{v}</text>')
    y = ZY0 + (ZMAX - v) * ZCELL + ZCELL / 2
    out.append(f'<text class="t" x="{ZX0 - 5:.1f}" y="{y + 3:.1f}" text-anchor="end" font-size="9.5">{v}</text>')

out.append(f'<rect x="{ZX0:.1f}" y="{ZY0:.1f}" width="{ZW:.1f}" height="{ZH:.1f}" fill="none" class="ax"/>')
out.append(f'<text class="t" x="{IX + IW / 2:.1f}" y="{IY + IH - 8:.1f}" text-anchor="middle" font-size="9.5">'
           'q = 3, r = 18: n ≤ 53 proved (n = 54 open)</text>')

# Axis titles
out.append(f'<text class="t" x="{X0 + W / 2:.1f}" y="{Y0 + H + 38:.1f}" text-anchor="middle" font-weight="600">'
           'cutoff q = ⌈n / r⌉  (above diagonal q ≥ r &amp; first subdiagonal r = q + 1: 100% closed)</text>')
out.append(f'<text class="t" x="16" y="{Y0 + H / 2:.1f}" text-anchor="middle" '
           f'transform="rotate(-90 16 {Y0 + H / 2:.1f})" font-weight="600">degree r</text>')
out.append('</svg>')

svg_text = "\n".join(out) + "\n"
ET.fromstring(svg_text)
(here / "frontier-q-r.svg").write_text(svg_text, encoding="utf-8", newline="\n")
print("wrote & validated docs/frontier-q-r.svg", WIDTH, HEIGHT)
