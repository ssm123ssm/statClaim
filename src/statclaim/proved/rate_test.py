"""The exact test of equal incidence rates, given the total events."""

from statclaim.proved.core import ProvedMethod, level
from statclaim.report import incidence_report, run_incidence

METHOD = ProvedMethod(
    "rate_test",
    "rateTest",
    "RateTest",
    "RateTest",
    "RateAnalysisIR",
    member=True,
    contracts={"": "tests.association/rate_test"},
    family="rate",
    sampling=(
        "the rate test assumes follow-up ends without regard to the events. Data-dependent "
        "stopping needs a design with its own guarantee. This is not evidence of inflated "
        "error."
    ),
    objects={
        "RateAnalysis": (
            "Observational studies",
            "The exact test of equal incidence rates, given the total events.",
        ),
    },
)


def describe(test, request) -> dict:
    verify = request.operation == "verify"
    return incidence_report(test.lower(), stopping=test.plan.stopping, verify=verify)


def run(test, request, options: dict) -> dict:
    verify = request.operation == "verify"
    return run_incidence(test.lower(), verify=verify, stopping=test.plan.stopping, **options)


def reading(test) -> str:
    study = test.plan.model
    return (
        f"Exact test of equal rates of {study.outcome} with and without {study.exposure}, "
        f"at level {level(test.alpha)}"
    )


def exact_member(record: dict) -> bool:
    return True


def lean(label: str, record: dict) -> str:
    from statclaim.lean_translation import data

    parts, _ = data.study_parts(record)
    return data.lean_test(label, METHOD.key, *parts)
