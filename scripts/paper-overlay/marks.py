"""Regions of the published PDF selected by byte ranges of its LaTeX source, through TeX itself.

`instrument` puts a marker at both ends of every range in a copy of the source. A marker is a
`\\pdfsavepos` with a `\\write` of where it landed: it takes no space, so the copy typesets as the
original does (`check_layout` verifies that). Between paragraphs a node would change the spacing
that `\\addvspace` computes, so a marker met there waits for the next paragraph and marks the start
of its first row. `positions` reads back where each range begins and
ends, and `select` takes the words of the published PDF between those two points in reading order.
"""
import re
import subprocess
from collections import defaultdict
from pathlib import Path

BP = 72 / 72.27 / 65536  # scaled points to PDF points

PREAMBLE = rb"""\makeatletter
\newwrite\LL@out\immediate\openout\LL@out=\jobname.llpos
\newtoks\LL@pending
\protected\def\LLm#1{\ifvmode\global\LL@pending\expandafter{\the\LL@pending\LL@w{#1 r}}%
  \else\ifmmode\ifinner\LL@w{#1 h}\else\LL@w{#1 d}\fi\else\LL@w{#1 h}\fi\fi}
\def\LL@w#1{\pdfsavepos\write\LL@out{#1 \the\value{page} \the\pdflastxpos\space\the\pdflastypos}}
\AddToHook{para/begin}{\the\LL@pending\global\LL@pending{}}
\makeatother
"""
DISPLAY_END = re.compile(rb"(\$\$|\\\]|\\end\{(?:equation|align|gather|multline|alignat|flalign)\*?\})\s*$")


def comment_start(line):
    """Offset of the comment in a line of TeX, or None."""
    m = re.search(rb"(?<!\\)%", line)
    return m.start() if m else None


def line_span(tex, first, last):
    """Bytes of lines first..last (1-based), without their leading space and their comments."""
    starts = [0] + [m.end() for m in re.finditer(rb"\n", tex)]
    a, b = starts[first - 1], starts[last] - 1 if last < len(starts) else len(tex)
    while a < b and tex[a:a + 1] in b" \t":
        a += 1
    c = comment_start(tex[starts[last - 1]:b])
    if c is not None:
        b = starts[last - 1] + c
    while b > a and tex[b - 1:b] in b" \t":
        b -= 1
    return a, b


def instrument(tex, spans):
    """The source with markers `k b` and `k e` around span k. An end just after a display is put
    before the display's closing delimiter: after it, a marker in a paragraph that ends there would
    typeset an empty line."""
    inserts = []
    for k, (a, b) in enumerate(spans):
        head = tex[:b]
        m = DISPLAY_END.search(head)
        if m:
            b = m.start()
        inserts += [(a, 1, b"\\LLm{%d b}" % k), (b, 0, b"\\LLm{%d e}" % k)]
    out, last = [], 0
    for pos, _, text in sorted(inserts):
        out += [tex[last:pos], text]
        last = pos
    out.append(tex[last:])
    body = b"".join(out)
    i = body.index(b"\\begin{document}")
    return body[:i] + PREAMBLE + body[i:]


def compile_tex(src_dir, tex, work):
    work = Path(work)
    work.mkdir(parents=True, exist_ok=True)
    for f in Path(src_dir).iterdir():
        if f.is_file() and f.name != "main.tex":
            (work / f.name).write_bytes(f.read_bytes())
    (work / "main.tex").write_bytes(tex)
    subprocess.run(["tectonic", "-X", "compile", "main.tex"], cwd=work, check=True,
                   capture_output=True)
    return work / "main.pdf", work / "main.llpos"


def positions(llpos, page_heights):
    """{k: [(begin, end)]}, one pair per time span k is typeset (a restated theorem twice), each
    end (mode, page, x, y) in PDF points from the top left; mode is h (in a line of text),
    d (in a display) or r (met between paragraphs: the start of the next paragraph's first row)."""
    seen = defaultdict(lambda: {"b": [], "e": []})
    for raw in Path(llpos).read_text().split("\n"):
        if not raw.strip():
            continue
        k, side, mode, page, x, y = raw.split()
        page = int(page)
        seen[int(k)][side].append((mode, page, int(x) * BP, page_heights[page - 1] - int(y) * BP))
    out = {}
    for k, s in seen.items():
        if len(s["b"]) != len(s["e"]):
            raise ValueError(f"span {k}: {len(s['b'])} beginnings and {len(s['e'])} ends")
        out[k] = list(zip(s["b"], s["e"]))
    return out


def body_words(doc, page):
    """The words of a page outside the running head, the page number and the arXiv stamp, and the
    y of the footnote rule (or None)."""
    p = doc[page - 1]
    W, H = p.rect.width, p.rect.height
    words = [w[:5] for w in p.get_text("words")
             if not (w[1] > 0.93 * H or w[3] < 0.06 * H or w[2] < 0.09 * W)]
    rule = None
    for d in p.get_drawings():
        r = d["rect"]
        if r.height < 1.2 and 40 < r.width < 0.5 * W and r.y0 > 0.5 * H and r.x0 < 0.2 * W:
            rule = r.y0 if rule is None else max(rule, r.y0)
    return words, rule


def on_row(w, Y):
    """Whether a word is on the row whose baseline is at Y: some words' boxes end on it."""
    return w[1] < Y < w[3] + 0.5


def after(w, m):
    """Whether word w comes after marker m. On the marker's own row a word that the marker cuts
    (one PDF word may hold a footnote mark and the next word, or a word and its punctuation)
    counts on both sides."""
    mode, _, X, Y = m
    if on_row(w, Y):
        return mode == "r" or w[2] > X + 1
    return w[1] >= Y


def before(w, m):
    mode, _, X, Y = m
    if mode == "d":                           # the whole last row of a display, number included
        return w[1] < Y + 9
    if on_row(w, Y):
        return mode != "r" and w[0] < X - 1
    return w[3] <= Y + 0.5


def select(doc, begin, end):
    """{page: [word]} of the words between two markers."""
    out = {}
    for page in range(begin[1], end[1] + 1):
        words, rule = body_words(doc, page)
        if begin[1] == page:
            words = [w for w in words if after(w, begin)]
        if end[1] == page:
            words = [w for w in words if before(w, end)]
        if rule is not None:
            in_note = lambda m: m[1] == page and m[3] > rule
            if not (in_note(begin) or in_note(end)):
                words = [w for w in words if w[1] < rule]
        if words:
            out[page] = words
    return out


def regions(doc, words_by_page, pad=1.2):
    """[(page, rect, quads)]: one region per page, one quad per row, as fractions of the page."""
    out = []
    for page, words in sorted(words_by_page.items()):
        rows = []
        for b in sorted((w[:4] for w in words), key=lambda b: (b[1], b[0])):
            for r in rows:
                if b[1] < r[3] - 2 and r[1] < b[3] - 2:
                    r[:] = [min(r[0], b[0]), min(r[1], b[1]), max(r[2], b[2]), max(r[3], b[3])]
                    break
            else:
                rows.append(list(b))
        merged = True
        while merged:
            merged = False
            for i in range(len(rows)):
                for j in range(i + 1, len(rows)):
                    a, b = rows[i], rows[j]
                    if b[1] < a[3] - 2 and a[1] < b[3] - 2:
                        rows[i] = [min(a[0], b[0]), min(a[1], b[1]), max(a[2], b[2]), max(a[3], b[3])]
                        del rows[j]
                        merged = True
                        break
                if merged:
                    break
        rows.sort(key=lambda r: r[1])
        W, H = doc[page - 1].rect.width, doc[page - 1].rect.height
        rows = [[max(0, r[0] - pad), max(0, r[1] - pad / 2), min(W, r[2] + pad), min(H, r[3] + pad / 2)]
                for r in rows]
        quads = [[round(v, 6) for v in (r[0] / W, r[1] / H, r[2] / W, r[1] / H, r[2] / W, r[3] / H,
                                        r[0] / W, r[3] / H)] for r in rows]
        x0, y0 = min(r[0] for r in rows), min(r[1] for r in rows)
        x1, y1 = max(r[2] for r in rows), max(r[3] for r in rows)
        out.append((page, [round(v, 6) for v in (x0 / W, y0 / H, (x1 - x0) / W, (y1 - y0) / H)], quads))
    return out


def check_layout(published, marked, tol=1.5):
    """Raise unless the marked build places the words of every page where the unmarked one does
    (compared by word count per page and the positions of the words both share)."""
    if len(published) != len(marked):
        raise ValueError(f"{len(marked)} pages, published has {len(published)}")
    worst = 0
    for i in range(len(published)):
        a = [w[:4] for w in published[i].get_text("words")]
        b = [w[:4] for w in marked[i].get_text("words")]
        if abs(len(a) - len(b)) > 3:
            raise ValueError(f"page {i + 1}: {len(b)} words, published has {len(a)}")
        for w in a[::7]:
            d = min((abs(w[0] - v[0]) + abs(w[1] - v[1]) for v in b), default=99)
            worst = max(worst, d)
    if worst > tol:
        raise ValueError(f"words moved by up to {worst:.1f}pt")
    return worst
