"""Check that every Lean declaration the blueprint cites exists.

uv run python scripts/check_blueprint.py

The blueprint (blueprint/src/) links each statement to its declarations with `\\lean{...}`.
This asks Lean whether the library has each one, so a renamed declaration fails the check
instead of leaving a dead link.
"""

import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCES = ROOT / "blueprint/src"
LEAN = re.compile(r"\\lean\{([^}]*)\}")


def cited() -> list[str]:
    names = []
    for path in sorted(SOURCES.rglob("*.tex")):
        for group in LEAN.findall(path.read_text()):
            names += [name.strip() for name in group.split(",") if name.strip()]
    return names


def program(names: list[str]) -> str:
    listed = ", ".join(f"`{name}" for name in names)
    return (
        "import StatClaim\n\n"
        "open Lean Elab Command in\n"
        "run_cmd do\n"
        "  let env ← getEnv\n"
        f"  let missing := #[{listed}].filter (!env.contains ·)\n"
        "  unless missing.isEmpty do\n"
        '    throwError m!"The blueprint cites declarations Lean does not have: {missing}"\n'
    )


def main() -> int:
    names = cited()
    if not names:
        print("The blueprint cites no declarations.", file=sys.stderr)
        return 1
    with tempfile.TemporaryDirectory() as directory:
        file = Path(directory) / "Blueprint.lean"
        file.write_text(program(names))
        run = subprocess.run(
            ["lake", "env", "lean", str(file)], cwd=ROOT, capture_output=True, text=True
        )
    if run.returncode:
        print(run.stdout + run.stderr, file=sys.stderr)
        return 1
    print(f"The blueprint's {len(names)} Lean declarations exist.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
