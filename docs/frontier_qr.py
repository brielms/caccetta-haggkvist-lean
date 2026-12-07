"""Draw the full (q, r) Caccetta-Haggkvist verification frontier map for README.md.

Plots cutoff q = ceil(n/r) (x-axis) against minimum outdegree r (y-axis) for
1 <= q, r <= 620, with a zoom inset for 1 <= q, r <= 30. Reflects every
unconditional theorem verified on main:
  - Small degrees: 1 <= r <= 9 (all n; PublicResults.lean)
  - Cutoff q = 3: r <= 17 (all n <= 3r) and r = 18 through n <= 53 (FlagSOSN6T4_17_50.lean)
  - Above the diagonal (q >= r): 100% closed for all r >= 1 (AboveDiagonalAll.lean)
  - First subdiagonal (r = q + 1): 100% closed for all q >= 1 (SubdiagonalAll.lean)
  - Second subdiagonal (r = q + 2): closed for 1 <= q <= 7 and all q >= 65 (UniformSubdiagDelta.lean, SubdiagonalAll.lean)
  - Third subdiagonal (r = q + 3): closed for 1 <= q <= 6 and all odd q >= 77 (TiltedBallWalkQ3Odd.lean, SubdiagonalAll.lean)
  - Uniform general-Delta floor (57 + 4*Delta <= q, q >= 65, r <= 1.25 q): rootStratDelta_floor (UniformSubdiagDelta.lean)
  - 1-bit general-Delta tilted ball-walk engine (3 <= Delta <= q/4, odd q >= 15 & even q >= 50): TiltedBallWalkDelta.lean
  - Subdiagonal collar floor (70 r^2 < q^3, r >= q + 2): uniform collar-floor wedge
    crossing r = 2q at q = 281 (ParabolaCollarRelV.lean; collar floor, not full CH closure)
"""
from html import escape
import math
from pathlib import Path
import xml.etree.ElementTree as ET

here = Path(__file__).resolve().parent

MAX_N = 620
CELL = 1.05
X0, Y0 = 58, 124
W = MAX_N * CELL
H = MAX_N * CELL
WIDTH = int(X0 + W + 24)
HEIGHT = int(Y0 + H + 56)


def cx(q):
    return X0 + (q - 1) * CELL


def cy(r):
    return Y0 + (MAX_N - r) * CELL


LEGEND = [
    ("Shen (2000): q ≥ 2r − 2", "#3fa9b5", "solid"),
    ("Above diagonal (q ≥ r): 100% closed (AboveDiagonalAll)", "#188256", "solid"),
    ("First subdiagonal (r = q + 1): 100% closed, all q ≥ 1", "#ff3b7f", "solid"),
    ("Second subdiagonal (r = q + 2): q ≥ 65 (+ 1 ≤ q ≤ 7)", "#f59e0b", "solid"),
    ("Third subdiagonal (r = q + 3): odd q ≥ 77 (1 ≤ q ≤ 6)", "#65a30d", "dashed"),
    ("Small degrees (1 ≤ r ≤ 9, all n) & q = 3 (r ≤ 17)", "#397aba", "solid"),
    ("Collar floor: 70 r² < q³ (breaks r > 2q at q = 281)", "#8b5cf6", "collar"),
    ("Uniform Δ-floor: 57 + 4Δ ≤ q (r ≤ 1.25 q, q ≥ 65)", "#f59e0b", "delta"),
    ("Open cells (q < r, below proved subdiagonals)", None, "open"),
]

out = [
    f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {WIDTH} {HEIGHT}" width="{WIDTH}" height="{HEIGHT}" '
    'font-family="-apple-system,BlinkMacSystemFont,Segoe UI,Helvetica,Arial,sans-serif" font-size="11">',
    '<title>Caccetta-Haggkvist Lean 4 verification frontier across (q, r)</title>',
    '<style>'
    '.t{fill:#57606a}.tb{fill:#24292f}.g{stroke:#d0d7de;stroke-width:.6}.ax{stroke:#8c959f;stroke-width:1}'
    '.open{fill:#f6f8fa}.box{fill:#ffffff;stroke:#8c959f;stroke-width:1}'
    '.zbox{fill:none;stroke:#24292f;stroke-width:1.1;stroke-dasharray:3,2}'
    '.ob{fill:#f6f8fa;stroke:#8c959f;stroke-width:.8}'
    '.r2q{stroke:#6e7681;stroke-width:1.1;stroke-dasharray:4,3}'
    '.cw{fill:#8b5cf6;fill-opacity:.24;stroke:#7c3aed;stroke-width:1.4}'
    '.cwt{fill:#6d28d9}'
    '.dw{fill:#f59e0b;fill-opacity:.18;stroke:#d97706;stroke-width:1.2;stroke-dasharray:4,2}'
    '.dwt{fill:#b45309}'
    '.s3{stroke:#65a30d;stroke-width:2.2;stroke-dasharray:5,2.5;stroke-linecap:butt}'
    '.s3t{fill:#4d7c0f}'
    '@media (prefers-color-scheme:dark){'
    '.t{fill:#9198a1}.tb{fill:#e6edf3}.g{stroke:#30363d}.ax{stroke:#6e7681}'
    '.open{fill:#161b22}.box{fill:#0d1117;stroke:#6e7681}'
    '.zbox{stroke:#e6edf3}.ob{fill:#161b22;stroke:#6e7681}'
    '.r2q{stroke:#8b949e}.cw{fill:#a78bfa;fill-opacity:.26;stroke:#a78bfa}.cwt{fill:#c4b5fd}'
    '.dw{fill:#fbbf24;fill-opacity:.20;stroke:#fbbf24}.dwt{fill:#fcd34d}'
    '.s3{stroke:#a3e635}.s3t{fill:#bef264}}'
    '</style>',
]

# Title
out.append(f'<text class="tb" x="{X0}" y="22" font-size="14" font-weight="700">'
           'Caccetta–Häggkvist Verification Frontier (1 ≤ q, r ≤ 620)</text>')

# Legend (5 rows x 2 cols)
for idx, (label, fill, kind) in enumerate(LEGEND):
    lx = X0 + (idx % 2) * 336
    ly = 42 + (idx // 2) * 16.0
    if kind == "solid":
        out.append(f'<rect x="{lx}" y="{ly - 9.2}" width="11" height="11" rx="2" fill="{fill}"/>')
    elif kind == "dashed":
        out.append(f'<rect x="{lx}" y="{ly - 9.2}" width="11" height="11" rx="2" class="ob"/>')
        out.append(f'<line x1="{lx + 1}" y1="{ly - 3.7:.1f}" x2="{lx + 10}" y2="{ly - 3.7:.1f}" '
                   f'stroke="{fill}" stroke-width="2.4" stroke-dasharray="3.5,1.5"/>')
    elif kind == "collar":
        out.append(f'<rect x="{lx}" y="{ly - 9.2}" width="11" height="11" rx="2" class="cw"/>')
    elif kind == "delta":
        out.append(f'<rect x="{lx}" y="{ly - 9.2}" width="11" height="11" rx="2" class="dw"/>')
    else:
        out.append(f'<rect x="{lx}" y="{ly - 9.2}" width="11" height="11" rx="2" class="ob"/>')
    out.append(f'<text class="t" x="{lx + 16}" y="{ly}">{escape(label)}</text>')

# Main canvas background (open region)
out.append(f'<rect x="{X0}" y="{Y0}" width="{W:.1f}" height="{H:.1f}" class="open"/>')

# 0. Translucent violet subdiagonal collar-floor wedge: 70 r^2 < q^3, r >= q + 2
# First integer point: q = 74, r = 76; hits top edge r = 620 at q = (70 * 620^2)^(1/3) ~ 299.66.
q_top = (70.0 * (MAX_N ** 2)) ** (1.0 / 3.0)
wedge_pts = []
# Upper parabolic arc from q = 74 up to q_top (r = MAX_N)
for q_val in range(74, int(math.floor(q_top)) + 1, 2):
    r_val = min(float(MAX_N), math.sqrt((q_val ** 3) / 70.0))
    wedge_pts.append(f"{cx(q_val)+CELL/2:.1f},{cy(r_val)+CELL/2:.1f}")
wedge_pts.append(f"{cx(q_top)+CELL/2:.1f},{cy(MAX_N):.1f}")
# Top edge across to r = q + 2 at (MAX_N - 2, MAX_N)
wedge_pts.append(f"{cx(MAX_N - 2)+CELL/2:.1f},{cy(MAX_N):.1f}")
# Lower boundary back along r = q + 2 to (74, 76)
wedge_pts.append(f"{cx(74)+CELL/2:.1f},{cy(76)+CELL/2:.1f}")
out.append(f'<polygon points="{" ".join(wedge_pts)}" class="cw"/>')

# 0b. Translucent amber uniform general-Delta floor cone: 57 + 4*Delta <= q, q >= 65, r = q + Delta
# Starts at (q = 65, r = 67) and hits top edge r = 620 at q = (4 * 620 + 57) / 5 = 507.4.
q_delta_top = (4.0 * MAX_N + 57.0) / 5.0
pts_delta = (
    f"{cx(65)+CELL/2:.1f},{cy(67)+CELL/2:.1f} "
    f"{cx(q_delta_top)+CELL/2:.1f},{cy(MAX_N):.1f} "
    f"{cx(MAX_N - 2)+CELL/2:.1f},{cy(MAX_N):.1f}"
)
out.append(f'<polygon points="{pts_delta}" class="dw"/>')

# Reference dashed ray r = 2q (from (1, 2) to (310, 620)), showing 70 r^2 < q^3 crossing at (281, 563)
out.append(
    f'<line x1="{cx(1)+CELL/2:.1f}" y1="{cy(2)+CELL/2:.1f}" '
    f'x2="{cx(MAX_N // 2)+CELL/2:.1f}" y2="{cy(MAX_N):.1f}" class="r2q"/>'
)

# 1. Above diagonal (q >= r): polygon (1,1) -> (MAX_N,1) -> (MAX_N,MAX_N)
pts_above = f"{cx(1):.1f},{cy(1)+CELL:.1f} {cx(MAX_N)+CELL:.1f},{cy(1)+CELL:.1f} {cx(MAX_N)+CELL:.1f},{cy(MAX_N):.1f}"
out.append(f'<polygon points="{pts_above}" fill="#188256"/>')

# 2. Shen (2000) region: q >= 2r - 2 (for r >= 10)
r_shen_top = (MAX_N + 2) // 2
pts_shen = (
    f"{cx(18):.1f},{cy(10)+CELL:.1f} "
    f"{cx(MAX_N)+CELL:.1f},{cy(10)+CELL:.1f} "
    f"{cx(MAX_N)+CELL:.1f},{cy(r_shen_top):.1f}"
)
out.append(f'<polygon points="{pts_shen}" fill="#3fa9b5"/>')

# 3. Small degrees 1 <= r <= 9 (full horizontal band across all q)
out.append(f'<rect x="{cx(1):.1f}" y="{cy(9):.1f}" width="{W:.1f}" height="{9 * CELL:.1f}" fill="#397aba"/>')

# 4. q = 3 vertical bar for r = 1..17
out.append(f'<rect x="{cx(3):.1f}" y="{cy(17):.1f}" width="{CELL + 1.1:.1f}" height="{17 * CELL:.1f}" fill="#397aba"/>')

# 5. First subdiagonal r = q + 1 (100% closed, ALL q >= 1)
out.append(
    f'<line x1="{cx(1)+CELL/2:.1f}" y1="{cy(2)+CELL/2:.1f}" '
    f'x2="{cx(MAX_N - 1)+CELL/2:.1f}" y2="{cy(MAX_N)+CELL/2:.1f}" '
    'stroke="#ff3b7f" stroke-width="2.2" stroke-linecap="butt"/>'
)

# 6. Second subdiagonal r = q + 2 (closed for ALL q >= 65 via UniformSubdiagDelta.chdegAt_subdiag2_ge_65)
# Drawn with a slight visual offset above r = q + 1 so all three parallel subdiagonals stay distinct.
out.append(
    f'<line x1="{cx(65)+CELL/2 - 1.5:.1f}" y1="{cy(67)+CELL/2 - 1.5:.1f}" '
    f'x2="{cx(MAX_N - 2)+CELL/2 - 1.5:.1f}" y2="{cy(MAX_N)+CELL/2 - 1.5:.1f}" '
    'stroke="#f59e0b" stroke-width="2.2" stroke-linecap="butt"/>'
)

# 7. Third subdiagonal r = q + 3 (closed for ALL odd q >= 77 via TiltedBallWalkQ3Odd.chdegAt_subdiag3_odd_ge_77)
out.append(
    f'<line x1="{cx(77)+CELL/2 - 3.3:.1f}" y1="{cy(80)+CELL/2 - 3.3:.1f}" '
    f'x2="{cx(MAX_N - 3)+CELL/2 - 3.3:.1f}" y2="{cy(MAX_N)+CELL/2 - 3.3:.1f}" '
    'class="s3"/>'
)

# Highlight start dots for r = q + 2 (q = 65) and r = q + 3 (odd q = 77)
out.append(f'<circle cx="{cx(65)+CELL/2 - 1.5:.1f}" cy="{cy(67)+CELL/2 - 1.5:.1f}" r="3.2" fill="#f59e0b" stroke="#ffffff" stroke-width="1"/>')
out.append(f'<circle cx="{cx(77)+CELL/2 - 3.3:.1f}" cy="{cy(80)+CELL/2 - 3.3:.1f}" r="3.1" fill="#65a30d" stroke="#ffffff" stroke-width="1"/>')

# Highlight crossing dot where 70 r^2 < q^3 breaks r > 2q at (q = 281, r = 563)
out.append(f'<circle cx="{cx(281)+CELL/2:.1f}" cy="{cy(563)+CELL/2:.1f}" r="3.6" fill="#7c3aed" stroke="#ffffff" stroke-width="1"/>')

# Gridlines and ticks
ticks = [1, 65, 200, 281, 400, 500, 620]
for q in ticks:
    x = cx(q) + CELL / 2
    out.append(f'<line x1="{x:.1f}" y1="{Y0}" x2="{x:.1f}" y2="{Y0 + H:.1f}" class="g" stroke-dasharray="2,3"/>')
    out.append(f'<text class="t" x="{x:.1f}" y="{Y0 + H + 15:.1f}" text-anchor="middle" font-size="10">{q}</text>')
for r in [1, 100, 200, 300, 400, 500, 563, 620]:
    y = cy(r) + CELL / 2
    out.append(f'<line x1="{X0}" y1="{y:.1f}" x2="{X0 + W:.1f}" y2="{y:.1f}" class="g" stroke-dasharray="2,3"/>')
    out.append(f'<text class="t" x="{X0 - 7}" y="{y + 3.5:.1f}" text-anchor="end" font-size="10">{r}</text>')

# Direct annotations on main plane
out.append(f'<text fill="#ffffff" x="{cx(455):.1f}" y="{cy(125):.1f}" font-size="12" font-weight="600">Shen (2000)</text>')
out.append(f'<text fill="#ffffff" x="{cx(430):.1f}" y="{cy(305):.1f}" font-size="12" font-weight="600">Above diagonal</text>')
out.append(f'<text fill="#ffffff" x="{cx(430):.1f}" y="{cy(287):.1f}" font-size="10.5">100% closed (q ≥ r)</text>')
out.append(f'<text fill="#ff3b7f" x="{cx(255):.1f}" y="{cy(245):.1f}" font-size="11" font-weight="700" '
           f'transform="rotate(-45 {cx(255):.1f} {cy(245):.1f})">r = q + 1 (100% closed, all q ≥ 1)</text>')
out.append(f'<text class="dwt" x="{cx(372):.1f}" y="{cy(422):.1f}" font-size="9.6" font-weight="700" '
           f'transform="rotate(-48 {cx(372):.1f} {cy(422):.1f})">57 + 4Δ ≤ q (r ≤ 1.25 q)</text>')
out.append(f'<text fill="#d97706" x="{cx(452):.1f}" y="{cy(560):.1f}" font-size="10.2" font-weight="700" text-anchor="end">'
           'r = q + 2 (CH closed, q ≥ 65)</text>')
out.append(f'<line x1="{cx(456):.1f}" y1="{cy(557):.1f}" x2="{cx(548):.1f}" y2="{cy(550):.1f}" stroke="#d97706" stroke-width="1.2"/>')
out.append(f'<text class="s3t" x="{cx(432):.1f}" y="{cy(538):.1f}" font-size="10.2" font-weight="700" text-anchor="end">'
           'r = q + 3 (odd q ≥ 77)</text>')
out.append(f'<line x1="{cx(436):.1f}" y1="{cy(535):.1f}" x2="{cx(520):.1f}" y2="{cy(525):.1f}" stroke="#65a30d" stroke-width="1.2"/>')

# Collar-floor wedge & r = 2q crossing annotations
out.append(f'<text class="cwt" x="{cx(310):.1f}" y="{cy(462):.1f}" font-size="11" font-weight="700">'
           '70 r² &lt; q³</text>')
out.append(f'<text class="cwt" x="{cx(310):.1f}" y="{cy(446):.1f}" font-size="9.5">'
           '(collar floor, r ≥ q + 2)</text>')
out.append(f'<text class="cwt" x="{cx(316):.1f}" y="{cy(592):.1f}" font-size="9.8" font-weight="700">'
           'breaks r &gt; 2q at (281, 563)</text>')
out.append(f'<line x1="{cx(313):.1f}" y1="{cy(588):.1f}" x2="{cx(285):.1f}" y2="{cy(566):.1f}" stroke="#7c3aed" stroke-width="1.2"/>')
out.append(f'<text class="t" x="{cx(172):.1f}" y="{cy(366):.1f}" font-size="9.5" '
           f'transform="rotate(-63.4 {cx(172):.1f} {cy(366):.1f})">r = 2q</text>')

# Main border
out.append(f'<rect x="{X0}" y="{Y0}" width="{W:.1f}" height="{H:.1f}" fill="none" class="ax"/>')

# Zoom box on main plot: 1 <= q, r <= 30
ZMAX = 30
bx = cx(1) - 1
by = cy(ZMAX) - 1
bw = ZMAX * CELL + 2
bh = ZMAX * CELL + 2
out.append(f'<rect x="{bx:.1f}" y="{by:.1f}" width="{bw:.1f}" height="{bh:.1f}" class="zbox"/>')

# Compact zoom inset card in top-left open region (strictly above 70 r^2 < q^3 curve!)
IX, IY = X0 + 12, Y0 + 12
ZCELL = 5.6
ZW = ZMAX * ZCELL
ZH = ZMAX * ZCELL
ZX0 = IX + 28
ZY0 = IY + 24
IW = int(28 + ZW + 14)
IH = int(24 + ZH + 32)

out.append(f'<line x1="{bx:.1f}" y1="{by:.1f}" x2="{IX + 8:.1f}" y2="{IY + IH:.1f}" class="ax" stroke-dasharray="3,3"/>')
out.append(f'<line x1="{bx + bw:.1f}" y1="{by:.1f}" x2="{IX + IW - 8:.1f}" y2="{IY + IH:.1f}" class="ax" stroke-dasharray="3,3"/>')

out.append(f'<rect x="{IX}" y="{IY}" width="{IW}" height="{IH}" rx="6" class="box"/>')
out.append(f'<text class="tb" x="{IX + IW / 2:.1f}" y="{IY + 16}" text-anchor="middle" font-size="10.5" font-weight="700">'
           'Zoom: Small (q, r) (1 ≤ q, r ≤ 30)</text>')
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
            out.append(f'<rect x="{x:.2f}" y="{y:.2f}" width="{ZCELL - 0.45:.2f}" height="{ZCELL - 0.45:.2f}" fill="{fill}"/>')

# Highlight (q = 3, r = 18) partial cell (n <= 53 proved, n = 54 open)
px = ZX0 + (3 - 1) * ZCELL
py = ZY0 + (ZMAX - 18) * ZCELL
out.append(f'<rect x="{px:.2f}" y="{py:.2f}" width="{ZCELL - 0.45:.2f}" height="{ZCELL - 0.45:.2f}" fill="#93c5fd" stroke="#2563eb" stroke-width="0.6"/>')

for v in [1, 5, 10, 15, 20, 25, 30]:
    x = ZX0 + (v - 1) * ZCELL + ZCELL / 2
    out.append(f'<text class="t" x="{x:.1f}" y="{ZY0 + ZH + 11.5:.1f}" text-anchor="middle" font-size="8.8">{v}</text>')
    y = ZY0 + (ZMAX - v) * ZCELL + ZCELL / 2
    out.append(f'<text class="t" x="{ZX0 - 4:.1f}" y="{y + 2.8:.1f}" text-anchor="end" font-size="8.8">{v}</text>')

out.append(f'<rect x="{ZX0:.1f}" y="{ZY0:.1f}" width="{ZW:.1f}" height="{ZH:.1f}" fill="none" class="ax"/>')
out.append(f'<text class="t" x="{IX + IW / 2:.1f}" y="{IY + IH - 6:.1f}" text-anchor="middle" font-size="8.8">'
           'q = 3, r = 18: n ≤ 53 proved (n = 54 open)</text>')

# Axis titles
out.append(f'<text class="t" x="{X0 + W / 2:.1f}" y="{Y0 + H + 38:.1f}" text-anchor="middle" font-weight="600">'
           'cutoff q = ⌈n / r⌉  (q ≥ r &amp; r = q + 1: 100%; r = q + 2: q ≥ 65; r = q + 3: odd q ≥ 77; 70 r² &lt; q³: collar floor)</text>')
out.append(f'<text class="t" x="16" y="{Y0 + H / 2:.1f}" text-anchor="middle" '
           f'transform="rotate(-90 16 {Y0 + H / 2:.1f})" font-weight="600">degree r</text>')
out.append('</svg>')

svg_text = "\n".join(out) + "\n"
ET.fromstring(svg_text)
(here / "frontier-q-r.svg").write_text(svg_text, encoding="utf-8", newline="\n")
print("wrote & validated docs/frontier-q-r.svg", WIDTH, HEIGHT)
