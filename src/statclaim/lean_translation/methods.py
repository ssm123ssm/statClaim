"""The methods Lean gives meaning to, one entry each.

This list is the one declaration of a method on the Lean side.
`scripts/update_lean_methods.py` writes `StatClaim/Methods/Registry.lean` from it, and the
registry checks that each Lean method is declared with the binding named here. The writer
(`data.py`) reads it to name a test's method and the Lean data it writes, and to know which
bindings the semantics declares.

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
    binding: str  # the type of the binding that declares one of its tests
    member: bool = False  # whether a combination can read its law and rejection event
    data: str = ""  # the full name of its data type, when not `StatClaim.Methods.{namespace}.Data`

    def constructor_of(self, name: str = "mk") -> str:
        """The full name of a constructor of the method's data."""
        data = self.data or f"StatClaim.Methods.{self.namespace}.Data"
        return f"{data}.{name}"


ONE_SAMPLE_Z = "StatClaim.Methods.OneSampleZ.Data"

LEAN_METHODS: tuple[LeanMethod, ...] = (
    LeanMethod("fisher", "fisher", "Fisher", "Fisher", "AnalysisIR", member=True),
    LeanMethod("wald_test", "wald", "Wald", "Wald", "WaldAnalysisIR", member=True),
    LeanMethod("score_test", "score", "Score", "Score", "ScoreAnalysisIR", member=True),
    LeanMethod("pearson_test", "pearson", "Pearson", "Pearson", "PearsonAnalysisIR", member=True),
    LeanMethod(
        "likelihood_ratio_test",
        "likelihoodRatio",
        "LikelihoodRatio",
        "LikelihoodRatio",
        "LikelihoodRatioAnalysisIR",
        member=True,
    ),
    LeanMethod(
        "farrington_manning",
        "farringtonManning",
        "FarringtonManning",
        "FarringtonManning",
        "FarringtonManningAnalysisIR",
        member=True,
    ),
    LeanMethod(
        "fisher_exact",
        "fisherExact",
        "FisherExact",
        "FisherExact",
        "AssociationAnalysisIR",
        member=True,
    ),
    LeanMethod("mcnemar", "mcnemar", "McNemar", "McNemar", "MatchedAnalysisIR", member=True),
    LeanMethod(
        "mcnemar_asymptotic",
        "mcnemarAsymptotic",
        "McNemarAsymptotic",
        "McNemarAsymptotic",
        "AsymptoticMcNemarAnalysisIR",
        member=True,
    ),
    LeanMethod("rate_test", "rateTest", "RateTest", "RateTest", "RateAnalysisIR", member=True),
    LeanMethod(
        "randomisation",
        "randomisation",
        "Randomisation",
        "Randomisation",
        "RandomisationAnalysisIR",
        data="StatClaim.Semantics.Randomised",
    ),
    LeanMethod(
        "binomial_exact_one_sided",
        "binomialExactOneSided",
        "BinomialExactOneSided",
        "BinomialExactOneSided",
        "OneSampleAnalysisIR",
    ),
    LeanMethod(
        "binomial_score_test",
        "binomialScore",
        "BinomialScore",
        "OneSampleZ",
        "OneSampleScoreAnalysisIR",
        data=ONE_SAMPLE_Z,
    ),
    LeanMethod(
        "binomial_wald_test",
        "binomialWald",
        "BinomialWald",
        "OneSampleZ",
        "OneSampleWaldAnalysisIR",
        data=ONE_SAMPLE_Z,
    ),
    LeanMethod("two_stage", "twoStage", "TwoStage", "TwoStage", "TwoStageAnalysisIR"),
    LeanMethod(
        "binomial_two_sided_test",
        "binomialTwoSided",
        "BinomialTwoSided",
        "BinomialTwoSided",
        "OneSampleTwoSidedAnalysisIR",
    ),
)

BY_KEY = {method.key: method for method in LEAN_METHODS}


def lean_test(label: str, key: str, *fields: str, variant: str = "mk") -> str:
    """A test of a registered method, as Lean data: its method and the method's data, built
    by the named constructor from the given fields."""
    method = BY_KEY[key]
    arguments = "".join(f"\n        {field}" for field in fields)
    data = f"({method.constructor_of(variant)}{arguments})"
    return f".method {label} .{method.constructor}\n      {data}"
