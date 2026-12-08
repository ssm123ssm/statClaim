"""The methods Lean gives meaning to, one entry each.

This list is the one declaration of a method on the Lean side.
`scripts/update_lean_methods.py` writes `StatClaim/Methods/Registry.lean` from it. The
writer (`data.py`) reads it to name a test's method, and to name the Lean data it writes
for one of the method's tests.

To add a method:
- Write its Lean file under `StatClaim/Methods/`: its data, form, contract and claims, as a
  `Method`. Write a `Member` too if it can be a member of a combination.
- Add an entry here and regenerate the registry.
- Write its data in `data.py`.
"""

from dataclasses import dataclass


@dataclass(frozen=True)
class LeanMethod:
    """A registered method: its canonical test key and where Lean defines it."""

    key: str  # the canonical program's "test"
    constructor: str  # its `MethodId` constructor
    namespace: str  # the namespace of its `method` (and `member`) under StatClaim.Methods
    module: str  # the Lean module that defines it, under StatClaim/Methods
    member: bool  # whether a combination can read its law and rejection event
    data: str = ""  # the full name of its data type, when not `StatClaim.Methods.{namespace}.Data`

    def constructor_of(self, name: str = "mk") -> str:
        """The full name of a constructor of the method's data."""
        data = self.data or f"StatClaim.Methods.{self.namespace}.Data"
        return f"{data}.{name}"


LEAN_METHODS: tuple[LeanMethod, ...] = (
    LeanMethod("fisher", "fisher", "Fisher", "Fisher", True),
    LeanMethod("wald_test", "wald", "Wald", "Wald", True),
    LeanMethod("score_test", "score", "Score", "Score", True),
    LeanMethod("pearson_test", "pearson", "Pearson", "Pearson", True),
    LeanMethod(
        "likelihood_ratio_test", "likelihoodRatio", "LikelihoodRatio", "LikelihoodRatio", True
    ),
    LeanMethod(
        "farrington_manning", "farringtonManning", "FarringtonManning", "FarringtonManning", True
    ),
    LeanMethod("fisher_exact", "fisherExact", "FisherExact", "FisherExact", True),
    LeanMethod("mcnemar", "mcnemar", "McNemar", "McNemar", True),
    LeanMethod(
        "mcnemar_asymptotic", "mcnemarAsymptotic", "McNemarAsymptotic", "McNemarAsymptotic", True
    ),
    LeanMethod("rate_test", "rateTest", "RateTest", "RateTest", True),
    LeanMethod(
        "randomisation",
        "randomisation",
        "Randomisation",
        "Randomisation",
        False,
        "StatClaim.Semantics.Randomised",
    ),
    LeanMethod(
        "binomial_exact_one_sided",
        "binomialExactOneSided",
        "BinomialExactOneSided",
        "BinomialExactOneSided",
        False,
    ),
    LeanMethod(
        "binomial_score_test",
        "binomialScore",
        "BinomialScore",
        "OneSampleZ",
        False,
        "StatClaim.Methods.OneSampleZ.Data",
    ),
    LeanMethod(
        "binomial_wald_test",
        "binomialWald",
        "BinomialWald",
        "OneSampleZ",
        False,
        "StatClaim.Methods.OneSampleZ.Data",
    ),
    LeanMethod("two_stage", "twoStage", "TwoStage", "TwoStage", False),
)

BY_KEY = {method.key: method for method in LEAN_METHODS}


def lean_test(label: str, key: str, *fields: str, variant: str = "mk") -> str:
    """A test of a registered method, as Lean data: its method and the method's data, built
    by the named constructor from the given fields."""
    method = BY_KEY[key]
    arguments = "".join(f"\n        {field}" for field in fields)
    data = f"({method.constructor_of(variant)}{arguments})"
    return f".method {label} .{method.constructor}\n      {data}"
