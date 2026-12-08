"""A Lean-proved method is one Python file under statclaim/proved, as it is one Lean file:
the shared code that dispatches on a test names no method."""

import ast
from pathlib import Path

import pytest

import statclaim.language as language
from statclaim.proved import NAMES, code, methods, typed

ROOT = Path(__file__).resolve().parents[1]

# Where shared code handles a test by its method: the record, the printed form, the
# report, the run, the claim's requirements, the derivation and its check, the Lean data,
# the counterexample and the studio's reading. Planning, results and combinations keep
# their own registries, as in Lean, where they are optional fields of a method.
DISPATCH = {
    "src/statclaim/language/normalize.py": ("normalize", "_proved"),
    "src/statclaim/language/registry.py": ("_with_methods",),
    "src/statclaim/language_printer.py": ("analysis", "proved"),
    "src/statclaim/language_inspection.py": ("_inspect",),
    "src/statclaim/language_runner.py": ("_run_request",),
    "src/statclaim/language_compiler.py": ("requirements",),
    "src/statclaim/derivations.py": (
        "derive_program",
        "derive_proved",
        "_proved_steps",
        "contract_of",
        "test_key",
    ),
    "src/statclaim/derivation_checker.py": ("_expected", "_premises", "_block", "_proved_expected"),
    "src/statclaim/lean_translation/data.py": ("test", "level_hint", "exact_member"),
    "src/statclaim/lean_translation/certificate.py": (
        "witness_inputs",
        "counterexamples",
        "refutation_theorem",
    ),
    "studio/api.py": ("reading",),
}


def method_names() -> set[str]:
    names = set()
    for method in methods():
        names |= {method.key, method.binding}
        names |= {c.name for cs in code(method).CONSTRUCTORS.values() for c in cs}
    # Shared by every test's module; an assignment's randomisation is a field.
    return names - {"typeI", "randomisation"}


@pytest.mark.parametrize("path", sorted(DISPATCH))
def test_shared_dispatch_names_no_method(path):
    tree = ast.parse((ROOT / path).read_text())
    functions = {
        node.name: node
        for node in ast.walk(tree)
        if isinstance(node, ast.FunctionDef) and node.name in DISPATCH[path]
    }
    assert set(functions) == set(DISPATCH[path])
    names = method_names()
    for name, function in functions.items():
        found = {node.id for node in ast.walk(function) if isinstance(node, ast.Name)}
        found |= {
            node.value
            for node in ast.walk(function)
            if isinstance(node, ast.Constant) and isinstance(node.value, str)
        }
        assert not found & names, f"{path}: {name} names {sorted(found & names)}"


def test_each_method_file_declares_the_method_whole():
    assert [method.key for method in methods()] == [code(method).METHOD.key for method in methods()]
    assert len(NAMES) == len(set(NAMES)) == len(methods())
    for method in methods():
        module = code(method)
        cls = typed(method)
        assert cls.__name__ == method.binding
        # The registry offers every constructor the file declares, in its module.
        for name, constructors in module.CONSTRUCTORS.items():
            offered = language.MODULES[name].constructors
            assert all(any(c is o for o in offered) for c in constructors), name
        # Its first constructor builds its tests.
        assert next(iter(module.CONSTRUCTORS.values()))[0].result == cls.__name__.removesuffix("IR")
        assert {"lean", "reading"} <= set(vars(module))
