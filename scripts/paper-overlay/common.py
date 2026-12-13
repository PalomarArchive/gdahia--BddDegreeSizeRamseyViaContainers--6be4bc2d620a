"""What locate.py and build.py share: the pinned inputs of paper.json and partial clones of the
repositories that the annotations point into, cached in .lake/paper-overlay/ (ignored by git).
"""
import hashlib
import json
import re
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent
CONFIG = json.loads((HERE / "paper.json").read_text())
WORK = REPO / ".lake" / "paper-overlay"
POSITIONS = HERE / "positions.json"


def sha256(b):
    return hashlib.sha256(b).hexdigest()


def paper_pdf():
    """The published PDF, kept beside this file and checked against its pinned sha256."""
    path = HERE / "paper.pdf"
    if sha256(path.read_bytes()) != CONFIG["pdf"]["sha256"]:
        raise SystemExit(f"{path}: not the PDF that paper.json pins")
    return path


def git(d, *args, **kw):
    return subprocess.run(["git", "-C", str(d), *args], check=True, capture_output=True, text=True,
                          **kw).stdout


def repo_at(url, rev):
    """A bare partial clone of url holding commit rev, without file contents until they are read."""
    d = WORK / "repos" / (re.sub(r"[^\w.-]", "_", url.removeprefix("https://github.com/")) + ".git")
    if not (d / "config").exists():
        d.mkdir(parents=True, exist_ok=True)
        git(d, "init", "-q", "--bare", "--template=")
        git(d, "remote", "add", "origin", url)
        git(d, "config", "remote.origin.promisor", "true")
        git(d, "config", "remote.origin.partialclonefilter", "blob:none")
    # A ref per fetched commit: asking for a missing object itself would make git fetch it lazily,
    # with its whole history.
    if subprocess.run(["git", "-C", str(d), "show-ref", "-q", "--verify", f"refs/pins/{rev}"]).returncode:
        git(d, "fetch", "-q", "--depth", "1", "--filter=blob:none", "origin", rev)
        git(d, "update-ref", f"refs/pins/{rev}", "FETCH_HEAD")
    return d


def records():
    return [json.loads(l) for l in (REPO / "main.annotations.jsonl").read_text().splitlines() if l.strip()]
