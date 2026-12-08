"""The randomisation test of the sharp null."""

from statclaim.proved.core import ProvedMethod, level
from statclaim.report import randomisation_report, run_randomisation

METHOD = ProvedMethod(
    "randomisation",
    "randomisation",
    "Randomisation",
    "Randomisation",
    "RandomisationAnalysisIR",
    data="StatClaim.Semantics.Randomised",
    contracts={"": "tests.randomisation/randomisation_test"},
    family="randomisation",
    sampling=(
        "the randomisation test counts the splits of a fixed set of units. Data-dependent "
        "stopping changes which units are analysed and needs a design with its own guarantee. "
        "This is not evidence of inflated error."
    ),
    objects={
        "RandomisationAnalysis": (
            "Core statistical objects",
            "Design, sharp null and alpha for a randomisation test; its level is proved in Lean.",
        ),
    },
    modules={
        "tests.randomisation": (
            "Analyses and claims",
            (
                "Randomisation test of the sharp null that treatment changes no participant's "
                "outcome, for any two-arm model. Its level follows from the complete, "
                "stratified or blocked randomisation declared on the assignment; Lean proves "
                "it for every statistic fixed in advance. With clusters randomised, the test "
                "permutes clusters. Up to 10,000 randomised units and 1,000 strata or blocks."
            ),
        ),
    },
)


def describe(test, request) -> dict:
    return randomisation_report(test.lower(), stopping=test.plan.stopping)


def run(test, request, options: dict) -> dict:
    return run_randomisation(test.lower(), stopping=test.plan.stopping, **options)


def reading(test) -> str:
    return f"Randomisation test of {test.hypothesis.statement}, at level {level(test.alpha)}"


def exact_member(record: dict) -> bool:
    return True


def lean(label: str, record: dict) -> str:
    from statclaim.lean_translation import data

    record = data.fields(record, data.ANALYSIS, "A randomisation test", {"draws"})
    stated_null = data.fields(record["null"], {"predicate", "model"}, "A sharp null")
    if stated_null["predicate"] != "no_effect":
        raise data.Outside("A randomisation test requires a sharp null.")
    draws = f"(some {data.count(record['draws'], 'A draw count')})" if "draws" in record else "none"
    return data.lean_test(
        label,
        METHOD.key,
        data.design(record["design"]),
        data.model(stated_null["model"]),
        data.level(record["alpha"]),
        draws,
    )
