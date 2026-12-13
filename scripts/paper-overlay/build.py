"""Build the annotated paper from main.annotations.jsonl: the published PDF with a box on every
annotated statement, definition and proof step, each linked to its Lean code.

usage: python3 scripts/paper-overlay/build.py OUT [--self-rev REV]

OUT is the site folder. Links into this repository point to commit REV (default: HEAD), and the
code they show is read from the working tree, so REV should be the commit checked out. Code in
other repositories is read at the revision each annotation or lake-manifest.json pins.

The boxes come from positions.json (see locate.py) and the words of the published PDF, paper.pdf;
this needs pymupdf but neither TeX nor the LaTeX source. The viewer is the one of mathlib-initiative/seifert-van-kampen-tauceti, at the
commit paper.json pins.
"""
import hashlib
import json
import re
import shutil
import sys
from collections import defaultdict
from pathlib import Path

import pymupdf

import common
import marks

NS = "org.mathlib-initiative.formal-companion.overlay"
C = common.CONFIG
SRC = f"arxiv-{C['arxiv']}"
ARXIV = f"https://arxiv.org/abs/{C['arxiv']}"
SELF = "https://github.com/gdahia/BddDegreeSizeRamseyViaContainers"
REPO = common.REPO


def lean_source(end, rev, manifest):
    """(revision, path, lines) of the Lean file that an end points into."""
    f = end["location"]["module"].replace(".", "/") + ".lean"
    if end["uri"] == SELF:
        return rev, f, (REPO / f).read_text().split("\n")
    version = end.get("version") or manifest[end["uri"]]["rev"]
    d = common.repo_at(end["uri"], version)
    return version, f, common.git(d, "show", f"{version}:{f}").split("\n")


def snippet(lines, loc):
    """(first line, last line, text) of a declaration's header, or of the lines an end gives."""
    if "lines" in loc:
        a, b = loc["lines"][0], loc["lines"][-1]
        return a, b, "\n".join(lines[a - 1:b])
    last = loc["declaration"].split(".")[-1]
    pat = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|public)\s+)*"
                     r"(theorem|lemma|def|abbrev|structure|class|instance)\s+(?:\S*\.)?"
                     + re.escape(last) + r"(?![\w'₀-₉])")
    i = next(k for k, l in enumerate(lines) if pat.match(l))
    j = i
    if re.search(r"\b(def|abbrev|structure|class)\b", lines[i].split(last)[0]):
        while j + 1 < len(lines) and lines[j + 1].strip() and not lines[j + 1].startswith(("/--", "theorem", "lemma")):
            j += 1
    else:
        while not re.search(r":=( by)?\s*$|:= by$|:=$", lines[j]) and j + 1 < len(lines):
            j += 1
    return i + 1, j + 1, "\n".join(lines[i:j + 1])


def viewer():
    """The viewer files, from a partial clone at the pinned commit."""
    d = common.repo_at(C["viewer"]["repository"], C["viewer"]["rev"])
    tree = common.WORK / "viewer"
    shutil.rmtree(tree, ignore_errors=True)
    tree.mkdir(parents=True)
    paths = ["pdf-overlay/viewer", "pdf-overlay/vendor", "pdf-overlay/THIRD_PARTY.md", "site/index.html"]
    common.git(d, "--work-tree", str(tree), "checkout", "-q", C["viewer"]["rev"], "--", *paths)
    return tree


def main():
    args = sys.argv[1:]
    rev = None
    if "--self-rev" in args:
        i = args.index("--self-rev")
        rev = args[i + 1]
        del args[i:i + 2]
    if len(args) != 1:
        sys.exit(__doc__)
    out = Path(args[0]).resolve()
    rev = rev or common.git(REPO, "rev-parse", "HEAD").strip()
    if common.git(REPO, "status", "--porcelain", "--", "*.lean"):
        print(f"warning: Lean files differ from {rev[:8]}; GitHub links show {rev[:8]}, snippets show "
              f"the working tree", file=sys.stderr)
    manifest = {p["url"]: p for p in json.loads((REPO / "lake-manifest.json").read_text())["packages"]}

    pdf = common.paper_pdf()
    raw = pdf.read_bytes()
    doc = pymupdf.open(pdf)
    records = common.records()
    pos = json.loads(common.POSITIONS.read_text())
    located = pos["annotations"]
    stale = [r["id"] for r in records if r["id"] not in located
             or located[r["id"]]["latex"] != r["subject"][0]["location"]
             or "bytes" in r["subject"][0]["location"] and r["subject"][0].get("sha256") != pos["main_tex_sha256"]]
    if stale:
        sys.exit(f"positions.json was made for other LaTeX locations of {', '.join(stale)}: "
                 "run scripts/paper-overlay/locate.py")

    ids = {r["id"] for r in records}
    parent = {}
    for r in records:
        p = r["id"].rsplit(".", 1)[0] if r.get("kind") == "proof_step" else None
        if p and p not in ids:
            sys.exit(f"{r['id']}: parent {p} is not an annotation")
        parent[r["id"]] = p
    has_steps = set(parent.values())

    files, warnings = [], []
    for r in records:
        title = r["subject"][0].get("title", r["id"])
        regs = []
        for begin, end in located[r["id"]]["markers"]:
            regs += marks.regions(doc, marks.select(doc, tuple(begin), tuple(end)))
        if not regs:
            warnings.append(f"{r['id']}: no text on the PDF")
            continue
        subjects = []
        for k, (page, rect, quads) in enumerate(regs):
            subjects.append({
                "type": "pdf", "uri": C["pdf"]["url"], "version": C["version"],
                "location": {"page": page, "rect": rect}, "title": title, "sha256": C["pdf"]["sha256"],
                "citation": {"type": "article", "id": SRC, "title": C["title"], "URL": ARXIV + C["version"]},
                "extensions": {NS: {"source_id": SRC, "bytes": len(raw), "physical_page_count": len(doc),
                                    "region": f"{r['id']}@{k}p{page:03}", "quads": quads}}})
        objects = []
        for o in r["object"]:
            if not o.get("location"):
                continue
            version, f, lines = lean_source(o, rev, manifest)
            a, b, text = snippet(lines, o["location"])
            name = o["location"].get("declaration")
            objects.append({**o, "version": version, "role": "key", "extensions": {NS: {
                "declaration": {"id": name or f"{o['location']['module']}:{a}-{b}",
                                "kind": "proof_step" if "lines" in o["location"] else "theorem"},
                "destination": {"href": f"{o['uri']}/blob/{version}/{f}",
                                "fragment": f"L{a}-L{b}" if b > a else f"L{a}", "resolution": "exact"},
                "snippet": {"line": a, "text": text}}}})
        pages_of = sorted({g[0] for g in regs})
        rec = {k: v for k, v in r.items() if k not in ("subject", "object")}
        rec.update(subject=subjects, object=objects if r["relation"] != "noMatch" else r["object"],
                   extensions={NS: {"locator": {"printed": pages_of, "physical": pages_of}}})
        owner = parent[r["id"]] or (r["id"] if r["id"] in has_steps else None)
        sec = located[owner or r["id"]]["section"]
        path = f"annotations/{sec}/{owner}/{r['id']}.json" if owner else f"annotations/{sec}/{r['id']}.json"
        files.append((path, rec))
    files.sort(key=lambda f: f[0])

    vdir = viewer()
    shutil.rmtree(out, ignore_errors=True)
    m = out / "pdf-overlay"
    m.mkdir(parents=True)
    for d in ("viewer", "vendor"):
        shutil.copytree(vdir / "pdf-overlay" / d, m / d)
    shutil.copy(vdir / "pdf-overlay/THIRD_PARTY.md", m)
    shutil.copy(pdf, m / "paper.pdf")
    dump = lambda v: (json.dumps(v, ensure_ascii=False, indent=1) + "\n").encode()

    def write(p, b):
        p = out / p
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_bytes(b)

    for p, a in files:
        write(p, dump(a))
    bundle = dump({"schema": "formal-companion/overlay-annotations", "schema_version": 1,
                   "directory": "annotations", "count": len(files),
                   "annotations": [{"path": p, "annotation": a} for p, a in files]})
    write("pdf-overlay/annotations.bundle.json", bundle)
    write("pdf-overlay/GENERATED.json", dump({"annotations": {
        "directory": "annotations", "count": len(files),
        "bundle": {"path": "annotations.bundle.json", "sha256": hashlib.sha256(bundle).hexdigest()}}}))
    write("pdf-overlay/overlay.config.json", dump({
        "schema": "formal-companion/overlay-config", "schema_version": 1, "source_id": SRC,
        "title": C["title"], "lede": C["lede"],
        "display": {"strip_prefix": "BddDegreeSizeRamseyViaContainers.", "minimal": True},
        "storage_key": "bdd-degree-size-ramsey-page",
        "pdf": {"file_name": "paper.pdf", "publish": {"license": C["license"]}},
        "site": {"output_root": "site", "index": "index.html", "mount": "pdf-overlay"}}))
    write("pdf-overlay/verso.json", dump({}))
    index = (vdir / "site/index.html").read_text()
    write("index.html", re.sub(r"<title>.*?</title>", f"<title>{C['title']}</title>", index).encode())
    write(".nojekyll", b"")

    kinds = defaultdict(int)
    for _, a in files:
        kinds[a.get("kind")] += 1
    print(f"{len(files)} annotations: {dict(kinds)}")
    for w in warnings:
        print("warning:", w, file=sys.stderr)
    if warnings:
        sys.exit(1)


if __name__ == "__main__":
    main()
