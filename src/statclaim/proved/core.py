"""What a proved method's entry says. It imports nothing from the rest of StatClaim, so
every module can read an entry, the independent checker included.

An entry is data. The method's code, its typed object, constructors and wording, is in
the same file as its entry, under names `statclaim.proved` documents.
"""

from collections.abc import Mapping
from dataclasses import dataclass, field


@dataclass(frozen=True)
class Rule:
    """One inference rule: when the premise holds for the facts, conclude."""

    premise: str
    conclusion: str
    # An obligation rule may fail without making the declaration invalid; the
    # failure is then recorded as an unresolved obligation.
    obligation: str | None = None
    code: str | None = None
    # Bump when the premise or what counts as satisfying it changes.
    version: int = 1


# A condition on a test's canonical record: (path, operator, operand). A path names a
# field, with dots for nested records; an operand starting with "@" is another path.
# Operators: "==", "in", and ">" and "<", which compare numbers exactly.
type Condition = tuple[str, str, object]

# Two independent binomial arms with positive sizes, for the design and the null alike.
BINOMIAL_ARMS: tuple[Condition, ...] = (
    ("design.model", "==", "@null.model"),
    ("design.model.module", "==", "two_arm_binomial"),
    ("design.model.n_control", ">", 0),
    ("design.model.n_treatment", ">", 0),
)


@dataclass(frozen=True)
class Premise:
    """A premise of the method's own, beyond those of its family: the rule it applies, the
    facts it records, each read from the record by its path, and when it holds."""

    rule: str
    facts: tuple[tuple[str, str], ...]
    conditions: tuple[Condition, ...]


@dataclass(frozen=True)
class ProvedMethod:
    """A method Lean proves: how Lean knows it, and how StatClaim checks a test of it."""

    # Lean: its canonical test key and where Lean defines it.
    key: str  # the canonical program's "test"
    constructor: str  # its `MethodId` constructor
    namespace: str  # the namespace of its `method` (and `member`) under StatClaim.Methods
    module: str  # the Lean module that defines it, under StatClaim/Methods
    binding: str  # the class of the typed value that declares one of its tests
    member: bool = False  # whether a combination can read its law and rejection event
    data: str = ""  # the full name of its data type, when not `StatClaim.Methods.{namespace}.Data`
    # Its contract: the policy a derivation names, by the record's alternative when the
    # method has several ("" otherwise), and the family whose premises it shares.
    contracts: Mapping[str, str] = field(default_factory=dict)
    family: str = ""
    # The alternative its family checks the null against, when the record names none.
    alternative: str = "two_sided"
    premises: tuple[Premise, ...] = ()
    rules: Mapping[str, Rule] = field(default_factory=dict)
    # Said when verify(...) meets data-dependent stopping; None when the test has no design
    # that could stop early.
    sampling: str | None = None
    # How the catalogue classifies its objects and the modules it adds: name -> (class, text).
    objects: Mapping[str, tuple[str, str]] = field(default_factory=dict)
    modules: Mapping[str, tuple[str, str]] = field(default_factory=dict)

    def constructor_of(self, name: str = "mk") -> str:
        """The full name of a constructor of the method's data."""
        data = self.data or f"StatClaim.Methods.{self.namespace}.Data"
        return f"{data}.{name}"


def level(alpha: object) -> str:
    """A level as the studio writes it: the fraction and its percentage."""
    return f"{alpha} ({float(alpha) * 100:.3g}%)"  # type: ignore[arg-type]


def read(record: object, path: str) -> object:
    """The field a dotted path names in a canonical record."""
    for part in path.split("."):
        assert isinstance(record, dict)
        record = record[part]
    return record


def facts(name: str, premise: Premise, record: dict) -> dict:
    """The facts a premise records for the named declaration."""
    return {"subject": name, **{fact: read(record, path) for fact, path in premise.facts}}
