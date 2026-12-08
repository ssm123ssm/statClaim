"""The two-sided one-sample Wald test of one response rate."""

from fractions import Fraction

from statclaim.asymptotic import one_sample_score_probability
from statclaim.proved.binomial_score import CUTOFF, CUTOFF_RULE, ONE_SAMPLE_Z, report
from statclaim.proved.core import ProvedMethod, level
from statclaim.report import certified

METHOD = ProvedMethod(
    "binomial_wald_test",
    "binomialWald",
    "BinomialWald",
    "OneSampleZ",
    "OneSampleWaldAnalysisIR",
    data=ONE_SAMPLE_Z,
    contracts={"": "tests.binomial/binomial_wald_test"},
    family="one_arm",
    premises=(CUTOFF,),
    rules={"one-sample-score-cutoff": CUTOFF_RULE},
    objects={
        "OneSampleWaldAnalysis": (
            "Core statistical objects",
            "A fixed one-arm sample, Wald cutoff, point null and requested Type I error ceiling.",
        ),
    },
)

CUTOFF_FIELD, ESTIMATED, RULE = True, True, "Wald"


def describe(test, request) -> dict:
    return report(
        test.model.n, test.null_rate, test.squared_cutoff, test.alpha, estimated=ESTIMATED
    )


def run(test, request, options: dict) -> dict:
    return certified(describe(test, request))


def reading(test) -> str:
    return (
        f"Two-sided {RULE} test of response rate {test.null_rate}, with squared "
        f"cutoff {test.squared_cutoff} and claimed Type I error at most {level(test.alpha)}"
    )


def lean(label: str, record: dict) -> str:
    from statclaim.lean_translation import data

    return data.one_arm(label, record, cutoff=CUTOFF_FIELD)


def counterexample(record: dict) -> tuple[Fraction, Fraction] | None:
    reference = Fraction(record["null_rate"])
    cutoff = Fraction(record["squared_cutoff"])
    risk = one_sample_score_probability(
        record["model"]["n"], reference, cutoff, estimated=ESTIMATED
    )
    return (reference, risk) if risk > Fraction(record["alpha"]) else None


def witness_at(p: str, record: dict) -> str:
    return f"null response rate p = {p}"
