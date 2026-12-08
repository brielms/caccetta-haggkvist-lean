"""Draw the full (q, r) Caccetta-Haggkvist PROVED verification frontier map for README.md.

Plots cutoff q = ceil(n/r) (x-axis) against minimum outdegree r (y-axis) for
1 <= q, r <= 620, with a zoom inset for 1 <= q, r <= 30. Shows ONLY
unconditionally proved Caccetta-Haggkvist regions verified on main (no
intermediate collar-floor or ball-growth scaffolding wedges):
  - Small degrees: 1 <= r <= 9 (all n; PublicResults.lean)
  - Cutoff q = 3: r <= 17 (all n <= 3r) and r = 18 through n <= 53 (FlagSOSN6T4_17_50.lean)
  - Above the diagonal (q >= r): 100% closed for all r >= 1 (AboveDiagonalAll.lean)
  - First subdiagonal (r = q + 1): 100% closed for all q >= 1 (SubdiagonalAll.lean)
  - Second subdiagonal (r = q + 2): closed for 1 <= q <= 7 and all q >= 65 (UniformSubdiagDelta.lean)
  - Third subdiagonal (r = q + 3): closed for 1 <= q <= 6, all odd q >= 77, and all even q >= 304 (full tail q >= 304; TiltedBallWalkQ3Odd.lean, TentKernelEvenCone.lean)
  - Even parabolic cone (r = q + Delta, Delta >= 3): closed for all even q >= 304 with (24*Delta - 4)*(Delta - 1) < q + Delta - 1 (TentKernelEvenCone.lean)
"""
from html import escape
from pathlib import Path
import xml.etree.ElementTree as ET

here = Path(__file__).resolve().parent

MAX_N = 620
CELL = 1.05
X0, Y0 = 58, 108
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
    ("Second subdiagonal (r = q + 2): all q ≥ 65 (+ 1 ≤ q ≤ 7)", "#f59e0b", "solid"),
    ("Third subdiagonal (r = q + 3): odd q ≥ 77 & all q ≥ 304", "#65a30d", "solid"),
    ("Even parabolic cone (Δ ≥ 3, even q ≥ 304, TentKernelEvenCone)", "#7c3aed", "dashed"),
    ("Small degrees (1 ≤ r ≤ 9, all n) & q = 3 (r ≤ 17)", "#397aba", "solid"),
    ("Open cells (q < r, not yet closed in Lean)", None, "open"),
]

out = [
    f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {WIDTH} {HEIGHT}" width="{WIDTH}" height="{HEIGHT}" '
    'font-family="-apple-system,BlinkMacSystemFont,Segoe UI,Helvetica,Arial,sans-serif" font-size="11">',
    '<title>Caccetta-Haggkvist Lean 4 proved regions across (q, r)</title>',
    '<style>'
    '.t{fill:#57606a}.tb{fill:#24292f}.g{stroke:#d0d7de;stroke-width:.6}.ax{stroke:#8c959f;stroke-width:1}'
    '.open{fill:#f6f8fa}.box{fill:#ffffff;stroke:#8c959f;stroke-width:1}'
    '.zbox{fill:none;stroke:#24292f;stroke-width:1.1;stroke-dasharray:3,2}'
    '.ob{fill:#f6f8fa;stroke:#8c959f;stroke-width:.8}'
    '.s3{stroke:#65a30d;stroke-width:2.2;stroke-dasharray:5,2.5;stroke-linecap:butt}'
    '.s3t{fill:#4d7c0f}'
    '@media (prefers-color-scheme:dark){'
    '.t{fill:#9198a1}.tb{fill:#e6edf3}.g{stroke:#30363d}.ax{stroke:#6e7681}'
    '.open{fill:#161b22}.box{fill:#0d1117;stroke:#6e7681}'
    '.zbox{stroke:#e6edf3}.ob{fill:#161b22;stroke:#6e7681}'
    '.s3{stroke:#a3e635}.s3t{fill:#bef264}}'
    '</style>',
]

# Title
out.append(f'<text class="tb" x="{X0}" y="22" font-size="14" font-weight="700">'
           'Caccetta–Häggkvist Proved Regions in Lean 4 (1 ≤ q, r ≤ 620)</text>')

# Legend (4 rows x 2 cols)
for idx, (label, fill, kind) in enumerate(LEGEND):
    lx = X0 + (idx % 2) * 336
    ly = 42 + (idx // 2) * 16.0
    if kind == "solid":
        out.append(f'<rect x="{lx}" y="{ly - 9.2}" width="11" height="11" rx="2" fill="{fill}"/>')
    elif kind == "dashed":
        out.append(f'<rect x="{lx}" y="{ly - 9.2}" width="11" height="11" rx="2" class="ob"/>')
        out.append(f'<line x1="{lx + 1}" y1="{ly - 3.7:.1f}" x2="{lx + 10}" y2="{ly - 3.7:.1f}" '
                   f'stroke="{fill}" stroke-width="2.4" stroke-dasharray="3.5,1.5"/>')
    else:
        out.append(f'<rect x="{lx}" y="{ly - 9.2}" width="11" height="11" rx="2" class="ob"/>')
    out.append(f'<text class="t" x="{lx + 16}" y="{ly}">{escape(label)}</text>')

# Main canvas background (open region — strictly unproved cells!)
out.append(f'<rect x="{X0}" y="{Y0}" width="{W:.1f}" height="{H:.1f}" class="open"/>')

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
    f'<line x1="{cx(65)+CELL/2 - 1.6:.1f}" y1="{cy(67)+CELL/2 - 1.6:.1f}" '
    f'x2="{cx(MAX_N - 2)+CELL/2 - 1.6:.1f}" y2="{cy(MAX_N)+CELL/2 - 1.6:.1f}" '
    'stroke="#f59e0b" stroke-width="2.2" stroke-linecap="butt"/>'
)

# 7. Third subdiagonal r = q + 3: dashed odd-only q = 77..303, solid ALL q >= 304
out.append(
    f'<line x1="{cx(77)+CELL/2 - 3.5:.1f}" y1="{cy(80)+CELL/2 - 3.5:.1f}" '
    f'x2="{cx(304)+CELL/2 - 3.5:.1f}" y2="{cy(307)+CELL/2 - 3.5:.1f}" '
    'class="s3"/>'
)
out.append(
    f'<line x1="{cx(304)+CELL/2 - 3.5:.1f}" y1="{cy(307)+CELL/2 - 3.5:.1f}" '
    f'x2="{cx(MAX_N - 3)+CELL/2 - 3.5:.1f}" y2="{cy(MAX_N)+CELL/2 - 3.5:.1f}" '
    'stroke="#65a30d" stroke-width="2.2" stroke-linecap="butt"/>'
)

# 8. Even parabolic cone (Delta >= 4, even q >= 304, (24*Delta - 4)*(Delta - 1) < q + Delta - 1)
for delta in (4, 5):
    q_start = max(304, (24 * delta - 4) * (delta - 1) - delta + 2)
    if q_start % 2 == 1:
        q_start += 1
    if q_start + delta <= MAX_N:
        off = 3.5 + (delta - 3) * 1.9
        out.append(
            f'<line x1="{cx(q_start)+CELL/2 - off:.1f}" y1="{cy(q_start + delta)+CELL/2 - off:.1f}" '
            f'x2="{cx(MAX_N - delta)+CELL/2 - off:.1f}" y2="{cy(MAX_N)+CELL/2 - off:.1f}" '
            'stroke="#7c3aed" stroke-width="1.8" stroke-dasharray="4,2.2" stroke-linecap="butt"/>'
        )

# Highlight start dots for r = q + 2 (q = 65) and r = q + 3 (odd q = 77)
out.append(f'<circle cx="{cx(65)+CELL/2 - 1.6:.1f}" cy="{cy(67)+CELL/2 - 1.6:.1f}" r="3.2" fill="#f59e0b" stroke="#ffffff" stroke-width="1"/>')
out.append(f'<circle cx="{cx(77)+CELL/2 - 3.5:.1f}" cy="{cy(80)+CELL/2 - 3.5:.1f}" r="3.1" fill="#65a30d" stroke="#ffffff" stroke-width="1"/>')

# Gridlines and ticks
ticks = [1, 65, 100, 200, 300, 400, 500, 620]
for q in ticks:
    x = cx(q) + CELL / 2
    out.append(f'<line x1="{x:.1f}" y1="{Y0}" x2="{x:.1f}" y2="{Y0 + H:.1f}" class="g" stroke-dasharray="2,3"/>')
    out.append(f'<text class="t" x="{x:.1f}" y="{Y0 + H + 15:.1f}" text-anchor="middle" font-size="10">{q}</text>')
for r in [1, 100, 200, 300, 400, 500, 620]:
    y = cy(r) + CELL / 2
    out.append(f'<line x1="{X0}" y1="{y:.1f}" x2="{X0 + W:.1f}" y2="{y:.1f}" class="g" stroke-dasharray="2,3"/>')
    out.append(f'<text class="t" x="{X0 - 7}" y="{y + 3.5:.1f}" text-anchor="end" font-size="10">{r}</text>')

# Direct annotations on main plane
out.append(f'<text fill="#ffffff" x="{cx(455):.1f}" y="{cy(125):.1f}" font-size="12" font-weight="600">Shen (2000)</text>')
out.append(f'<text fill="#ffffff" x="{cx(430):.1f}" y="{cy(305):.1f}" font-size="12" font-weight="600">Above diagonal</text>')
out.append(f'<text fill="#ffffff" x="{cx(430):.1f}" y="{cy(287):.1f}" font-size="10.5">100% closed (q ≥ r)</text>')
out.append(f'<text fill="#ff3b7f" x="{cx(255):.1f}" y="{cy(245):.1f}" font-size="11" font-weight="700" '
           f'transform="rotate(-45 {cx(255):.1f} {cy(245):.1f})">r = q + 1 (100% closed, all q ≥ 1)</text>')
out.append(f'<text fill="#d97706" x="{cx(420):.1f}" y="{cy(552):.1f}" font-size="10.5" font-weight="700" text-anchor="end">'
           'r = q + 2 (closed, all q ≥ 65)</text>')
out.append(f'<line x1="{cx(424):.1f}" y1="{cy(549):.1f}" x2="{cx(535):.1f}" y2="{cy(539):.1f}" stroke="#d97706" stroke-width="1.2"/>')
out.append(f'<text class="s3t" x="{cx(396):.1f}" y="{cy(524):.1f}" font-size="10.5" font-weight="700" text-anchor="end">'
           'r = q + 3 (odd q ≥ 77; all q ≥ 304) + even Δ = 4, 5 cone</text>')
out.append(f'<line x1="{cx(400):.1f}" y1="{cy(521):.1f}" x2="{cx(505):.1f}" y2="{cy(511):.1f}" stroke="#65a30d" stroke-width="1.2"/>')
out.append(f'<text class="t" x="{cx(265):.1f}" y="{cy(435):.1f}" font-size="12" font-weight="600" text-anchor="middle">'
           'Open (q &lt; r)</text>')

# Main border
out.append(f'<rect x="{X0}" y="{Y0}" width="{W:.1f}" height="{H:.1f}" fill="none" class="ax"/>')

# Zoom box on main plot: 1 <= q, r <= 30
ZMAX = 30
bx = cx(1) - 1
by = cy(ZMAX) - 1
bw = ZMAX * CELL + 2
bh = ZMAX * CELL + 2
out.append(f'<rect x="{bx:.1f}" y="{by:.1f}" width="{bw:.1f}" height="{bh:.1f}" class="zbox"/>')

# Compact zoom inset card in top-left open region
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
           'cutoff q = ⌈n / r⌉  (proved CH only: q ≥ r &amp; r = q + 1: 100%; r = q + 2: q ≥ 65; r = q + 3: odd q ≥ 77, all q ≥ 304; even Δ ≥ 3 cone)</text>')
out.append(f'<text class="t" x="16" y="{Y0 + H / 2:.1f}" text-anchor="middle" '
           f'transform="rotate(-90 16 {Y0 + H / 2:.1f})" font-weight="600">degree r</text>')
out.append('</svg>')

svg_text = "\n".join(out) + "\n"
ET.fromstring(svg_text)
(here / "frontier-q-r.svg").write_text(svg_text, encoding="utf-8", newline="\n")
print("wrote & validated docs/frontier-q-r.svg", WIDTH, HEIGHT)
