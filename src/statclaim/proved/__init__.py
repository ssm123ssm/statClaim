"""The methods Lean proves, one file each: the one declaration of a method in Python.

Each file holds a method's entry, `METHOD`, and its code. `NAMES` lists the files in the
order of `StatClaim/Methods/Registry.lean`, which `scripts/update_lean_methods.py` writes
from the entries; adding a method is one file here and its name in `NAMES`. Shared modules
find a value's method with `of` and call its code; none of them names a method.

A method's file defines its entry, `METHOD` (`core.ProvedMethod`): data only, which the
independent checker reads with its own code. The language reads its typed class, named by
the entry's binding, and:
    FIELDS                         its public fields, in the order of its canonical record
    CONSTRUCTORS                   its constructors, by the module that offers them; the
                                   registry puts them where that module says PROVED, or adds
                                   the module where its list says PROVED_MODULES
    variant(test)                  record fields that pick among its constructors
    constructor_for(record)        the constructor that writes a record, and the rest
Its code, which shared modules call through `hook`, may define:
    describe(test, request)        its report before it runs
    run(test, request, options)    its report once run (options: project, output, timeout)
    reading(test)                  how the studio reads it
    lean(label, record)            its test as Lean data
    hint(record)                   a hint for Lean's fixed-sample Type I check
    exact_member(record)           whether a combination reads it as an exact member
    counterexample(record)         a rate and risk that refute its Type I claim
    witness_at(p, record)          where that witness lies, in words
    refutation(record)             more Lean data the refutation reads
    LOWER_BOUND                    True when the witness's risk is a lower bound

The entry's family names the premises it shares with other methods: two_arm, one_arm,
two_stage, matched, rate, association or randomisation.

Shared modules load the files the first time they ask, after the language, which the
files build on.
"""

import importlib
from functools import cache
from types import ModuleType
from typing import Any

from statclaim.proved.core import Premise, ProvedMethod, Rule

__all__ = [
    "NAMES",
    "Premise",
    "ProvedMethod",
    "Rule",
    "by_key",
    "code",
    "hook",
    "methods",
    "of",
    "typed",
]

NAMES = (
    "fisher",
    "wald",
    "score",
    "pearson",
    "likelihood_ratio",
    "farrington_manning",
    "fisher_exact",
    "mcnemar",
    "mcnemar_asymptotic",
    "rate_test",
    "randomisation",
    "binomial_exact_one_sided",
    "binomial_score",
    "binomial_wald",
    "two_stage",
    "binomial_two_sided",
)


@cache
def _modules() -> tuple[ModuleType, ...]:
    return tuple(importlib.import_module(f"statclaim.proved.{name}") for name in NAMES)


def methods() -> tuple[ProvedMethod, ...]:
    """Every proved method's entry, in the registry's order."""
    return tuple(module.METHOD for module in _modules())


@cache
def by_key() -> dict[str, ProvedMethod]:
    return {method.key: method for method in methods()}


@cache
def _codes() -> dict[str, ModuleType]:
    return {module.METHOD.key: module for module in _modules()}


@cache
def _bindings() -> dict[str, ProvedMethod]:
    return {method.binding: method for method in methods()}


def code(method: ProvedMethod) -> ModuleType:
    """The file that holds the method's code."""
    return _codes()[method.key]


def hook(method: ProvedMethod | None, name: str) -> Any:
    """The method's code of that name, or None when there is no method or it defines none."""
    return None if method is None else getattr(code(method), name, None)


def typed(method: ProvedMethod) -> type:
    """The class of the method's typed tests."""
    return getattr(code(method), method.binding)


def of(value: object) -> ProvedMethod | None:
    """The method of a typed test: its class, or the nearest base class that declares one."""
    bindings = _bindings()
    return next(
        (bindings[cls.__name__] for cls in type(value).__mro__ if cls.__name__ in bindings),
        None,
    )


def __getattr__(name: str) -> object:
    # Data for the independent checker, which may read StatClaim's data but call none of
    # its functions: the entries, by key, by contract, and their rules.
    if name == "METHODS":
        return methods()
    if name == "BY_KEY":
        return by_key()
    if name == "BY_CONTRACT":
        return {c: m for m in methods() for c in m.contracts.values()}
    if name == "RULES":
        return {rule: text for m in methods() for rule, text in m.rules.items()}
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")


# The files build on the language, and the language's registry loads them: whichever is
# imported first, the language loads before any method's file, once these names exist.
import statclaim.language  # noqa: E402, F401
