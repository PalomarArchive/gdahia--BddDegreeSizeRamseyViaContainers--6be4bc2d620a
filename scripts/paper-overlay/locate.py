"""Find where every annotation of main.annotations.jsonl lands in the paper, and write positions.json.

usage: python3 scripts/paper-overlay/locate.py

Run it after changing where an annotation points in the LaTeX source, or adding one; build.py
refuses an annotation whose LaTeX location is not the one positions.json was made for. It needs
tectonic (and biber, which tectonic runs for biblatex) on the PATH, pymupdf, and the network: it
downloads the arXiv source that paper.json pins.

It compiles the source twice with tectonic: as it is, and with a marker at both ends of every
annotated span (see marks.py). It stops unless the two typeset every word in the same place.
"""
import gzip
import http.client
import io
import json
import re
import sys
import tarfile
import time
import urllib.request

import pymupdf

import common
import marks


def download(url, attempts=3):
    req = urllib.request.Request(url, headers={"User-Agent": "paper-overlay-build"})
    for attempt in range(1, attempts + 1):
        try:
            with urllib.request.urlopen(req, timeout=120) as r:
                return r.read()
        except (OSError, http.client.HTTPException) as e:
            if attempt == attempts:
                raise SystemExit(f"{url}: {e}")
            time.sleep(5 * attempt)


def paper_source():
    """The folder of the arXiv source, whose main.tex is checked against its pinned sha256."""
    src = common.WORK / "src"
    tex = src / "main.tex"
    want = common.CONFIG["source"]["main_tex_sha256"]
    if not tex.exists() or common.sha256(tex.read_bytes()) != want:
        data = download(common.CONFIG["source"]["url"])
        src.mkdir(parents=True, exist_ok=True)
        try:
            with tarfile.open(fileobj=io.BytesIO(data), mode="r:*") as tar:
                tar.extractall(src, filter="data")
        except tarfile.ReadError:                      # a single gzipped file
            tex.write_bytes(gzip.decompress(data))
        if common.sha256(tex.read_bytes()) != want:
            raise SystemExit(f"{common.CONFIG['source']['url']}: main.tex is not the pinned one")
    return src


def env_range(tex_lines, label):
    """Lines of the environment that holds \\label{label}, and the lines restating it."""
    at = next(i for i, l in enumerate(tex_lines) if "\\label{" + label + "}" in l)
    depth, i = 0, at
    while True:
        for env in reversed(re.findall(r"\\(begin|end)\{([a-z*]+)\}", tex_lines[i])):
            if env[0] == "end":
                depth += 1
            elif depth:
                depth -= 1
            else:
                name = env[1]
                first = i
                break
        else:
            i -= 1
            continue
        break
    depth, j = 0, at
    while True:
        depth += len(re.findall(r"\\begin\{" + re.escape(name) + r"\}", tex_lines[j])) if j > first else 0
        if re.search(r"\\end\{" + re.escape(name) + r"\}", tex_lines[j]):
            if depth == 0:
                break
            depth -= 1
        j += 1
    ranges = [(first + 1, j + 1)]
    m = re.search(r"\\begin\{restatable\}(?:\[.*?\])?\{\w+\}\{(\w+)\}", tex_lines[first])
    if m:
        ranges += [(k + 1, k + 1) for k, l in enumerate(tex_lines) if l.strip() == "\\" + m.group(1) + "*"]
    return ranges


def spans_of(record, tex, tex_lines):
    """The byte spans of main.tex that an annotation selects: a statement has one for its
    environment and one for each restatement."""
    sub = record["subject"][0]
    loc = sub["location"]
    if "bytes" in loc:
        if sub.get("sha256") != common.sha256(tex):
            raise SystemExit(f"{record['id']}: its bytes are of another main.tex (sha256 differs)")
        return [tuple(loc["bytes"])]
    ranges = env_range(tex_lines, loc["label"]) if "label" in loc else [tuple(loc["lines"])]
    return [marks.line_span(tex, a, b) for a, b in ranges]


def main():
    src = paper_source()
    tex = (src / "main.tex").read_bytes()
    tex_lines = tex.decode().split("\n")
    sections = [i + 1 for i, l in enumerate(tex_lines) if re.match(r"\\section\{", l)]
    records = common.records()

    spans, span_of = [], {}
    for r in records:
        found = spans_of(r, tex, tex_lines)
        span_of[r["id"]] = range(len(spans), len(spans) + len(found))
        spans += found
    plain, _ = marks.compile_tex(src, tex, common.WORK / "tex" / "plain")
    marked, llpos = marks.compile_tex(src, marks.instrument(tex, spans), common.WORK / "tex" / "marked")
    shift = marks.check_layout(pymupdf.open(plain), pymupdf.open(marked))
    where = marks.positions(llpos, [p.rect.height for p in pymupdf.open(marked)])
    missing = [k for k in range(len(spans)) if k not in where]
    if missing:
        sys.exit(f"spans {missing} were not typeset")

    pos = lambda m: [m[0], m[1], round(m[2], 3), round(m[3], 3)]
    lines = []
    for r in records:
        first = tex.count(b"\n", 0, spans[span_of[r["id"]][0]][0]) + 1
        entry = {"latex": r["subject"][0]["location"],
                 "section": sum(1 for s in sections if s <= first) or 1,
                 "markers": [[pos(b), pos(e)] for k in span_of[r["id"]] for b, e in where[k]]}
        lines.append(f"{json.dumps(r['id'])}: {json.dumps(entry, ensure_ascii=False)}")
    common.POSITIONS.write_text(f'{{"main_tex_sha256": "{common.sha256(tex)}",\n"annotations": {{\n'
                                + ",\n".join(lines) + "\n}}\n")
    print(f"{len(records)} annotations located ({len(spans)} spans); the marked build moved no word "
          f"by more than {shift:.2f}pt")


if __name__ == "__main__":
    main()
