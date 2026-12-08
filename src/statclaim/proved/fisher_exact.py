"""Fisher's exact test of no association in an observational study."""

from fractions import Fraction

from statclaim.language.analyses import _matched_refused, _rates_refused, _simple_binary
from statclaim.language.core import Constructor, FieldSpec, LocatedValue, _constructor, fail
from statclaim.language.coverage import ASSOCIATION, in_lean
from statclaim.language.ir import (
    AssociationAnalysisIR,
    AssociationNullIR,
    ObservationalStudyIR,
    PlanIR,
)
from statclaim.language_syntax import Span
from statclaim.methods.core import Guarantee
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


# Its public fields, in the order of its canonical record.
FIELDS: dict[str, FieldSpec] = {
    "design": FieldSpec(PlanIR, attribute="plan"),
    "null": FieldSpec(AssociationNullIR, attribute="hypothesis"),
    "alpha": FieldSpec(Fraction, description="Exact declared significance level."),
    "guarantee": FieldSpec(Guarantee, description="The error-rate statement Lean proves."),
}


def build(arguments: dict[str, LocatedValue], span: Span) -> AssociationAnalysisIR:
    design, null = arguments["design"], arguments["null"]
    _matched_refused(
        design,
        "fisher_exact ignores the matching, so its guarantee does not apply to matched pairs. "
        "Use mcnemar for a matched study.",
    )
    _rates_refused(
        design,
        "fisher_exact compares counts of participants; a person-time cohort counts events over "
        "person-time. Use rate_test.",
    )
    _simple_binary(design, "fisher_exact")
    if not isinstance(design.value.model, ObservationalStudyIR):
        fail(
            "type",
            "fisher_exact tests association in an observational study, but this design is a "
            "randomised trial. Use fisher from tests.fisher to compare randomised arms.",
            design.span,
        )
    if design.value.model != null.value.model:
        fail(
            "model_mismatch",
            "fisher_exact: the null belongs to a different study. Declare "
            "no_association(model=...) over the study the design samples.",
            null.span,
        )
    return AssociationAnalysisIR(design.value, null.value, arguments["alpha"].value)


# Its constructors, by the module that offers them: see statclaim.proved.
CONSTRUCTORS: dict[str, tuple[Constructor, ...]] = {
    "tests.association": (
        _constructor(
            "fisher_exact",
            (("design", PlanIR), ("null", AssociationNullIR), ("alpha", "level")),
            "AssociationAnalysis",
            build,
            documentation="Fisher's exact test of no association in an observational "
            "2x2 study. Lean proves its level for every design: with group sizes "
            "fixed by a cohort or case-control study, and with only the total fixed, "
            "by averaging over the number exposed. The bound concerns association, "
            "not an effect of the exposure.",
            lean=in_lean("analysis", ASSOCIATION),
        ),
    ),
}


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
