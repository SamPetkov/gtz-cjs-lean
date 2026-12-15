"""Run python make_motion.py with Pillow installed. Output goes beside this file.

A stack of two orthogonal frames divided by sqrt(2). When the second
input coordinate vanishes, the selected images lie in a two-dimensional
plane containing both the least and greatest stretch directions.
"""
from math import atan2, cos, dist, pi, sin, sqrt
from functools import lru_cache
from pathlib import Path

from PIL import Image, ImageDraw, ImageFont

W, H, S = 840, 420, 2
NAVY, WHITE, MUTED = "#0B192B", "#FFF4DD", "#A9BDCF"
GOLD, MINT, CORAL = "#FFCC66", "#51E2CC", "#FF8776"
GRID = "#304560"


@lru_cache(None)
def face(size, style):
    pair = {"regular": ("segoeui.ttf", "DejaVuSans.ttf"),
            "bold": ("segoeuib.ttf", "DejaVuSans-Bold.ttf"),
            "mono": ("consola.ttf", "DejaVuSansMono.ttf")}[style]
    for font in pair:
        try:
            return ImageFont.truetype(font, size * S)
        except OSError:
            pass
    return ImageFont.load_default(size=size * S)


def label(draw, x, y, value, size=19, color=WHITE, style="regular", anchor="lm"):
    draw.text((S*x, S*y), value, fill=color, font=face(size, style), anchor=anchor)


def scaled(points):
    return [(round(x*S), round(y*S)) for x, y in points]


def stroke(draw, points, color, width=1.5):
    draw.line(scaled(points), fill=color, width=round(S*width), joint="curve")


def disk(draw, p, radius, fill, outline=None, width=1.5):
    x, y = p
    draw.ellipse(scaled([(x-radius, y-radius), (x+radius, y+radius)]),
                 fill, outline, round(S*width))


def render():
    def small(i):
        return frame(i).resize((W, H), Image.Resampling.LANCZOS)

    # A common palette stabilizes the background and allows small GIF deltas.
    samples = Image.new("RGB", (W, H*4))
    for j in range(4):
        samples.paste(small(j*COUNT//5), (0, j*H))
    palette = samples.quantize(colors=160)
    frames = [small(i).quantize(palette=palette, dither=Image.Dither.NONE)
              for i in range(COUNT)]
    frames[0].save(Path(__file__).with_name("motion.gif"), save_all=True,
                   append_images=frames[1:], loop=0, duration=70, disposal=1)


COUNT = 96
U = [(1, 0, 0), (0, 1, 0), (0, 0, 1),
     (24/25, 0, 7/25), (0, 1, 0), (-7/25, 0, 24/25)]
U = [tuple(x/sqrt(2) for x in row) for row in U]
for j in range(3):
    for k in range(3):
        assert abs(sum(row[j]*row[k] for row in U) - (j == k)) < 1e-12


def point(phi, row):
    x, z = cos(phi), sin(phi)
    if row is None:
        return x, z
    # Row 2 is zero throughout this slice, so suppress that coordinate.
    return x/sqrt(2), U[row][0]*x + U[row][2]*z


def least(row):
    # Two equal-length row vectors give Gram eigenvalues 1/2 +/- |dot|.
    # The omitted y direction has squared stretch 1/2.
    if row is None:
        return 1
    return sqrt(0.5 - abs(U[0][0]*U[row][0]))


assert abs(least(3)**2 - 1/50) < 1e-12
assert abs(least(5) - 0.6) < 1e-12


def panel(d, cx, text, row, tint, phi):
    center = (cx, 209)
    radius = 106

    def plot(t):
        a, b = point(t, row)
        return cx + radius*a, 209 - radius*b

    label(d, cx, 69, text, 21, WHITE, "bold", "mm")
    disk(d, center, radius, "#10223A", GRID, 1)
    for k in (-1, 1):
        for j in (-1, 1):
            stroke(d, [center, (cx+k*75, 209+j*75)], "#1A3147", 1)
    for v in [(1, 0), (0, 1)]:
        stroke(d, [(cx+v[0]*110*s, 209+v[1]*110*s) for s in (-1, 1)], GRID, 1)
    if row is not None:
        # The largest inscribed circle marks the minimum over all directions.
        disk(d, center, radius*least(row), None, "#8CA1B5", 1.2)
    boundary = [plot(j*pi/120) for j in range(241)]
    stroke(d, boundary, tint, 2.4)
    for k in range(12):
        disk(d, plot(phi-(12-k)*pi/108), 0.8+k/6, tint)
    p = plot(phi)
    stroke(d, [center, p], WHITE, 2.4)
    disk(d, center, 3.8, WHITE, NAVY, 1)
    disk(d, p, 6, tint, WHITE, 1.5)
    length = dist(p, center)/radius
    assert least(row) - 1e-12 <= length <= 1 + 1e-12
    label(d, cx, 349, f"length  {length:.3f}", 21, tint, "mono", "mm")
    bottom = "Unit input" if row is None else f"Minimum  {least(row):.3f}"
    label(d, cx, 385, bottom, 18, MUTED, "regular", "mm")


def frame(i):
    image = Image.new("RGB", (W*S, H*S), NAVY)
    d = ImageDraw.Draw(image)
    # Start on the short axis of the first output ellipse.
    phi = (atan2(7, 24) - pi)/2 + 2*pi*i/COUNT
    label(d, 420, 26, "What changes when we swap one row?", 25, WHITE, "bold", "mm")
    for x in [282, 558]:
        stroke(d, [(x, 65), (x, 390)], GRID, 1)
    panel(d, 144, "(x, 0, z)", None, GOLD, phi)
    panel(d, 420, "Rows 1, 2, 4", 3, CORAL, phi)
    panel(d, 696, "Rows 1, 2, 6", 5, MINT, phi)
    return image


if __name__ == "__main__":
    render()
