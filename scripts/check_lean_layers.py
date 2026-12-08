"""Check the layers of the Lean library, and that StatClaim.lean imports all of it.

uv run python scripts/check_lean_layers.py          # check
uv run python scripts/check_lean_layers.py --write  # rewrite StatClaim.lean

Each library file lives in one layer and imports only Mathlib, Lean, and the layers at
or below its own. The foundations import nothing of StatClaim but other foundations, so
the general mathematics never depends on a method, the semantics, the DSL or the studio.
"""

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LIBRARY = ROOT / "StatClaim"
INDEX = ROOT / "StatClaim.lean"

# Lowest first. A file may import its own layer and every layer before it.
LAYERS = [
    "Foundations",
    "Core",
    "Modules",
    "Interface",
    "Generated",
    "Spec",
    "Methods",
    "Semantics",
]
IMPORT = re.compile(r"^(?:public )?import ([\w.]+)", re.M)


def module(path: Path) -> str:
    return ".".join(path.relative_to(ROOT).with_suffix("").parts)


def library() -> list[Path]:
    return sorted(LIBRARY.rglob("*.lean"))


def problems() -> list[str]:
    found = []
    for path in library():
        relative = path.relative_to(LIBRARY)
        layer = relative.parts[0] if len(relative.parts) > 1 else None
        if layer not in LAYERS:
            found.append(f"{module(path)} is not in a layer ({', '.join(LAYERS)}).")
            continue
        allowed = LAYERS[: LAYERS.index(layer) + 1]
        for name in IMPORT.findall(path.read_text()):
            if name.startswith(("Mathlib.", "Lean.")) or name in ("Mathlib", "Lean"):
                continue
            parts = name.split(".")
            if parts[0] != "StatClaim" or len(parts) < 3 or parts[1] not in allowed:
                found.append(f"{module(path)} ({layer}) imports {name}.")
    return found


def index_text() -> str:
    def rank(path: Path) -> tuple[int, str]:
        return LAYERS.index(path.relative_to(LIBRARY).parts[0]), module(path)

    imports = [f"public import {module(path)}" for path in sorted(library(), key=rank)]
    return "module\n\n" + "\n".join(imports) + "\n"


def main() -> int:
    found = problems()
    if "--write" in sys.argv:
        INDEX.write_text(index_text())
    elif INDEX.read_text() != index_text():
        found.append(
            "StatClaim.lean does not import exactly the library, layer by layer; run "
            "uv run python scripts/check_lean_layers.py --write."
        )
    for problem in found:
        print(problem, file=sys.stderr)
    return 1 if found else 0


if __name__ == "__main__":
    sys.exit(main())
