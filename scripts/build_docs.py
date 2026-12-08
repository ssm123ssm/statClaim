"""Gather the Lean library's documentation into dist/docs, which the site serves at /docs/.

uv run python scripts/build_docs.py [--out dist/docs]
uv run python scripts/build_docs.py --check-pins

`make docs` runs this after building the API reference with doc-gen4 (docbuild/) and the
blueprint with leanblueprint (blueprint/). It copies them to api/ and blueprint/ and writes
the index page that links them.

docbuild/ shares the library's .lake/packages, so its manifest must pin every package the
library's manifest pins to the same revision; otherwise building the documentation would
check the library's own dependencies out at other revisions. --check-pins checks this.

doc-gen4 runs with DOCGEN_SRC=file, so each declaration's source link is a file:// path:
asking git for them, as doc-gen4 otherwise does, failed on CI's Linux runners. This turns
each package's paths into GitHub links at the revision docbuild's manifest pins, and the
library's own at its current commit, and fails if any file:// link is left.

GitHub Pages refuses a site over 1 GB, and the API reference documents Mathlib too (about
700 MB in all), so this stops at LIMIT: the documentation then fails alone and the studio
is still published.
"""

import argparse
import json
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
API = ROOT / "docbuild/.lake/build/doc"
BLUEPRINT = ROOT / "blueprint/web"
LIMIT = 900 * 1024 * 1024

INDEX = """<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>StatClaim: the Lean library</title>
<style>
  body { font: 16px/1.55 system-ui, sans-serif; max-width: 42rem; margin: 3rem auto;
    padding: 0 1rem; color: #1f2328; }
  a { color: #5b3cc4; }
  li { margin: 0.6rem 0; }
</style>
</head>
<body>
<h1>StatClaim: the Lean library</h1>
<p>Lean checks every StatClaim certificate against this library. Researchers never need
to read it; contributors and reviewers start here.</p>
<ul>
  <li><a href="blueprint/">Blueprint</a>: what the library proves, in words, each
    statement linked to its Lean declaration, with a dependency graph.</li>
  <li><a href="api/">API reference</a>: every declaration, written by doc-gen4.</li>
  <li><a href="../">Web studio</a>: write and check a study's claims.</li>
</ul>
</body>
</html>
"""


def pins(manifest: Path) -> dict[str, str]:
    packages = json.loads(manifest.read_text())["packages"]
    return {package["name"]: package["rev"] for package in packages if "rev" in package}


def check_pins() -> int:
    library, docs = pins(ROOT / "lake-manifest.json"), pins(ROOT / "docbuild/lake-manifest.json")
    differ = sorted(name for name, rev in library.items() if docs.get(name) != rev)
    if differ:
        print(
            f"docbuild/lake-manifest.json pins {', '.join(differ)} differently from "
            "lake-manifest.json; run `lake update` in docbuild/.",
            file=sys.stderr,
        )
        return 1
    print(f"docbuild pins the library's {len(library)} packages at the same revisions.")
    return 0


def github(url: str) -> str:
    """The https form of a GitHub remote, without .git."""
    if url.startswith("git@github.com:"):
        url = "https://github.com/" + url.removeprefix("git@github.com:")
    return url.removesuffix(".git").rstrip("/")


def git(*args: str) -> str:
    return subprocess.check_output(["git", *args], cwd=ROOT, text=True).strip()


def source_bases() -> list[tuple[str, str]]:
    """Each package's file:// prefix and the GitHub base its links become, longest first,
    since the library's own directory contains the others."""
    manifest = json.loads((ROOT / "docbuild/lake-manifest.json").read_text())
    packages = (ROOT / "docbuild" / manifest["packagesDir"]).resolve()
    bases = []
    for package in manifest["packages"]:
        if package.get("type") == "git":
            directory = packages / package["name"].strip("«»")
            base = f"{github(package['url'])}/blob/{package['rev']}/"
            bases.append((f"file://{directory}/", base))
    origin = github(git("remote", "get-url", "origin"))
    bases.append((f"file://{ROOT}/", f"{origin}/blob/{git('rev-parse', 'HEAD')}/"))
    return sorted(bases, key=lambda base: -len(base[0]))


def link_sources(api: Path) -> None:
    bases = source_bases()
    for page in api.rglob("*.html"):
        text = page.read_text(encoding="utf-8")
        if 'href="file://' not in text:
            continue
        for prefix, base in bases:
            text = text.replace(f'href="{prefix}', f'href="{base}')
        if 'href="file://' in text:
            raise SystemExit(f"{page} keeps a file:// link no package accounts for.")
        page.write_text(text, encoding="utf-8")


def build(out: Path) -> None:
    for part, source in (("API reference", API), ("blueprint", BLUEPRINT)):
        if not (source / "index.html").is_file():
            raise SystemExit(f"The {part} is not built ({source}); run make docs.")
    shutil.rmtree(out, ignore_errors=True)
    out.mkdir(parents=True)
    shutil.copytree(API, out / "api")
    link_sources(out / "api")
    shutil.copytree(BLUEPRINT, out / "blueprint")
    (out / "index.html").write_text(INDEX, encoding="utf-8")
    size = sum(file.stat().st_size for file in out.rglob("*") if file.is_file())
    if size > LIMIT:
        raise SystemExit(f"The documentation is {size >> 20} MB, over {LIMIT >> 20} MB.")
    print(f"The documentation is {size >> 20} MB.")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--out", type=Path, default=ROOT / "dist/docs")
    parser.add_argument("--check-pins", action="store_true", help="only check docbuild's pins")
    arguments = parser.parse_args()
    if arguments.check_pins:
        return check_pins()
    build(arguments.out)
    print(f"Wrote {arguments.out}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
