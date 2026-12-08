"""The two-sided exact binomial test of one response rate."""

from fractions import Fraction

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
