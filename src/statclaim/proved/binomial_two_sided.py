"""The two-sided exact binomial test of one response rate."""

from dataclasses import dataclass
from fractions import Fraction

from statclaim.language.core import Constructor, FieldSpec, LocatedValue, _constructor
from statclaim.language.coverage import in_lean
from statclaim.language.ir import OneArmModelIR, OneRateTestIR
from statclaim.language_syntax import Span
from statclaim.proved.binomial_exact_one_sided import build as one_sided
from statclaim.proved.core import ProvedMethod, level
from statclaim.report import certified, planning_report

METHOD = ProvedMethod(
    "binomial_two_sided_test",
    "binomialTwoSided",
    "BinomialTwoSided",
    "BinomialTwoSided",
    "OneSampleTwoSidedAnalysisIR",
    contracts={"": "tests.binomial/binomial_two_sided_test"},
    family="one_arm",
    objects={
        "OneSampleTwoSidedAnalysis": (
            "Core statistical objects",
            "A fixed one-arm sample, point null and level for the two-sided exact binomial test.",
        ),
    },
)


@dataclass(frozen=True)
class OneSampleTwoSidedAnalysisIR(OneRateTestIR):
    """The two-sided exact binomial test: rejects a count when the null probability of the
    counts no more likely than it is at most alpha."""

    test = "binomial_two_sided_test"


# Its public fields, in the order of its canonical record.
FIELDS: dict[str, FieldSpec] = {
    "model": FieldSpec(OneArmModelIR),
    "null_rate": FieldSpec(Fraction),
    "alpha": FieldSpec(Fraction, description="Requested finite-sample error ceiling."),
}


def build(arguments: dict[str, LocatedValue], span: Span) -> OneSampleTwoSidedAnalysisIR:
    test = one_sided(arguments, span)
    return OneSampleTwoSidedAnalysisIR(test.model, test.null_rate, test.alpha)


# Its constructors, by the module that offers them: see statclaim.proved.
CONSTRUCTORS: dict[str, tuple[Constructor, ...]] = {
    "tests.binomial": (
        _constructor(
            "binomial_two_sided_test",
            (("model", OneArmModelIR), ("null_rate", "number"), ("alpha", "level")),
            "OneSampleTwoSidedAnalysis",
            build,
            documentation="Two-sided exact binomial test of a response rate equal "
            "to null_rate. Rejects a count when the probability at null_rate of the "
            "counts no more likely than it is at most alpha. Lean proves the Type I "
            "bound for every sample size, null rate and level.",
            lean=in_lean("analysis", "Methods/BinomialTwoSided"),
        ),
    ),
}

CUTOFF_FIELD = False


def report(n: int, rate: Fraction, alpha: Fraction) -> dict:
    return planning_report(
        "design",
        f"Two-sided exact binomial test with {n} responses has Type I error at most {alpha} "
        f"when the response probability is {rate}.",
        [
            "Responses are independent with one common response rate.",
            "The sample size, null rate and level were fixed before outcomes were observed.",
        ],
    )


def describe(test, request) -> dict:
    return report(test.model.n, test.null_rate, test.alpha)


def run(test, request, options: dict) -> dict:
    return certified(describe(test, request))


def reading(test) -> str:
    return (
        f"Two-sided exact binomial test of response rate {test.null_rate}, "
        f"with claimed Type I error at most {level(test.alpha)}"
    )


def lean(label: str, record: dict) -> str:
    from statclaim.lean_translation import data

    return data.one_arm(label, record, cutoff=CUTOFF_FIELD)
