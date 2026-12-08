"""McNemar's exact test of no association within matched pairs."""

from statclaim.proved.core import ProvedMethod, level
from statclaim.report import matched_report, run_matched

METHOD = ProvedMethod(
    "mcnemar",
    "mcnemar",
    "McNemar",
    "McNemar",
    "MatchedAnalysisIR",
    member=True,
    contracts={"": "tests.association/mcnemar"},
    family="matched",
    sampling=(
        "McNemar's test assumes the number of pairs was fixed in advance. Data-dependent "
        "stopping needs a design with its own guarantee. This is not evidence of inflated "
        "error."
    ),
    objects={
        "MatchedAnalysis": (
            "Observational studies",
            "McNemar's exact test of no association within matched pairs.",
        ),
    },
)


def describe(test, request) -> dict:
    verify = request.operation == "verify"
    return matched_report(test.lower(), stopping=test.plan.stopping, verify=verify)


def run(test, request, options: dict) -> dict:
    verify = request.operation == "verify"
    return run_matched(test.lower(), verify=verify, stopping=test.plan.stopping, **options)


def reading(test) -> str:
    study = test.plan.model
    return (
        f"McNemar's exact test of association between {study.exposure} and "
        f"{study.outcome} within pairs, at level {level(test.alpha)}"
    )


def exact_member(record: dict) -> bool:
    return True


def lean(label: str, record: dict) -> str:
    from statclaim.lean_translation import data

    parts, _ = data.study_parts(record)
    return data.lean_test(label, METHOD.key, *parts)
