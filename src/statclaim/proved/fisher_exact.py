"""Fisher's exact test of no association in an observational study."""

from statclaim.proved.core import ProvedMethod, level
from statclaim.report import association_report, run_association

METHOD = ProvedMethod(
    "fisher_exact",
    "fisherExact",
    "FisherExact",
    "FisherExact",
    "AssociationAnalysisIR",
    member=True,
    contracts={"": "tests.association/fisher_exact"},
    family="association",
    sampling=(
        "Fisher's test of association assumes the study's size was fixed in advance. "
        "Data-dependent stopping needs a design with its own guarantee. This is not evidence "
        "of inflated error."
    ),
    objects={
        "AssociationAnalysis": (
            "Observational studies",
            "Fisher's exact test of no association, with an exact alpha.",
        ),
    },
)


def describe(test, request) -> dict:
    return association_report(test.lower(), stopping=test.plan.stopping)


def run(test, request, options: dict) -> dict:
    return run_association(test.lower(), stopping=test.plan.stopping, **options)


def reading(test) -> str:
    study = test.plan.model
    return (
        f"Fisher's exact test of association between {study.exposure} and "
        f"{study.outcome}, at level {level(test.alpha)}"
    )


def exact_member(record: dict) -> bool:
    return True


def lean(label: str, record: dict) -> str:
    from statclaim.lean_translation import data

    parts, model = data.study_parts(record)
    has_groups = model["study"] == "case_control" or {"exposed", "unexposed"} <= model.keys()
    return data.lean_test(label, METHOD.key, *parts, variant="groups" if has_groups else "mixture")
