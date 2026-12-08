"""The methods Lean gives meaning to: the proved methods' entries, as the writer reads them.

Each method is declared once, by its file under `src/statclaim/proved/`.
`scripts/update_lean_methods.py` writes `StatClaim/Methods/Registry.lean` from the entries,
and the registry checks that each Lean method is declared with the binding named there.
The writer (`data.py`) reads them to name a test's method and the Lean data it writes, and
to know which bindings the semantics declares.
"""

from statclaim.proved import ProvedMethod, by_key, methods

LEAN_METHODS: tuple[ProvedMethod, ...] = methods()
BY_KEY = by_key()


def lean_test(label: str, key: str, *fields: str, variant: str = "mk") -> str:
    """A test of a registered method, as Lean data: its method and the method's data, built
    by the named constructor from the given fields."""
    method = BY_KEY[key]
    arguments = "".join(f"\n        {field}" for field in fields)
    data = f"({method.constructor_of(variant)}{arguments})"
    return f".method {label} .{method.constructor}\n      {data}"
