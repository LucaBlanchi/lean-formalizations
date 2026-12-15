"""Freeze a committed AI Math manuscript without touching the proof tree."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]


def snapshot(folder, site, revision="HEAD", replace=False):
    slug = "irreducibility-random-littlewood-polynomials" if folder.name == "littlewood" else folder.name
    if not re.fullmatch(r"[a-z0-9]+(-[a-z0-9]+)*", slug):
        raise ValueError("Invalid paper slug")

    def git(*args):
        return subprocess.check_output(["git", "-C", site, *args])

    commit = git("rev-parse", "--verify", "--end-of-options", revision+"^{commit}").decode().strip()
    path = f"src/content/ai-math/{slug}.tex"
    source = git("show", f"{commit}:{path}")
    # Drop only the AI Math index fields, preserving the actual submitted TeX.
    tex = re.sub(rb"\A(?:% (?:date|lean|scope|subject|cross-list): [^\n]*\n)+", b"", source)
    if b"\\documentclass" not in tex or b"\\end{document}" not in tex:
        raise ValueError("Expected a self-contained manuscript")
    files = {"main.tex": tex}
    for asset in set(re.findall(r"https://lucablanchi\.it/ai-math/checks/([\w./-]+)", tex.decode())):
        if ".." in asset or asset.startswith("/"):
            raise ValueError(asset)
        files["checks/"+asset] = git("show", f"{commit}:public/ai-math/checks/{asset}")
    manifest = {"source": path, "site_commit": commit,
                "sha256": {k: hashlib.sha256(files[k]).hexdigest() for k in sorted(files)}}
    dest = folder / "paper"
    meta = dest / "snapshot.json"
    old = json.loads(meta.read_text()) if meta.exists() else {}
    if dest.exists() and old != manifest and not replace:
        raise ValueError("Frozen snapshot differs. Review statement changes before using --replace.")
    if old:
        for name, sha in old["sha256"].items():
            file = dest / name
            if not file.resolve().is_relative_to(dest.resolve()) or hashlib.sha256(file.read_bytes()).hexdigest() != sha:
                raise ValueError(f"Local changes to {file}. Restore or preserve them first.")
        if old == manifest:
            return
        if old["sha256"].keys() - files.keys():
            raise ValueError("Review obsolete supplements before replacing the paper directory.")
    for name, data in files.items():
        file = dest / name
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_bytes(data)
    meta.write_text(json.dumps(manifest, indent=2)+"\n")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("project")
    cli.add_argument("--site", type=Path, default=ROOT.parent / "lucablanchi.it")
    cli.add_argument("--revision", default="HEAD")
    cli.add_argument("--replace", action="store_true")
    args = cli.parse_args()
    folder = ROOT / args.project
    if folder.resolve().parent != ROOT or not (folder/"comparator.json").is_file():
        cli.error("Choose an existing project directory")
    snapshot(folder, args.site, args.revision, args.replace)
