"""The exact test of equal incidence rates, given the total events."""

from fractions import Fraction

from statclaim.language.analyses import _simple_binary
from statclaim.language.core import Constructor, FieldSpec, LocatedValue, _constructor, fail
from statclaim.language.coverage import INCIDENCE, in_lean
from statclaim.language.ir import AssociationNullIR, PersonTimeStudyIR, PlanIR, RateAnalysisIR
from statclaim.language_syntax import Span
from statclaim.methods.core import Guarantee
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


# Its public fields, in the order of its canonical record.
FIELDS: dict[str, FieldSpec] = {
    "design": FieldSpec(PlanIR, attribute="plan"),
    "null": FieldSpec(AssociationNullIR, attribute="hypothesis"),
    "alpha": FieldSpec(Fraction, description="Exact declared significance level."),
    "guarantee": FieldSpec(Guarantee, description="The error-rate statement Lean proves."),
}


def build(arguments: dict[str, LocatedValue], span: Span) -> RateAnalysisIR:
    design, null = arguments["design"], arguments["null"]
    _simple_binary(design, "rate_test", outcome=False)
    if not isinstance(design.value.model, PersonTimeStudyIR):
        fail(
            "type",
            "rate_test compares incidence rates over person-time, but this design does not "
            "count person-time. Use person_time_cohort, or fisher_exact to compare counts.",
            design.span,
        )
    if design.value.model != null.value.model:
        fail(
            "model_mismatch",
            "rate_test: the null belongs to a different study. Declare "
            "no_association(model=...) over the study the design samples.",
            null.span,
        )
    return RateAnalysisIR(design.value, null.value, arguments["alpha"].value)


# Its constructors, by the module that offers them: see statclaim.proved.
CONSTRUCTORS: dict[str, tuple[Constructor, ...]] = {
    "tests.association": (
        _constructor(
            "rate_test",
            (("design", PlanIR), ("null", AssociationNullIR), ("alpha", "level")),
            "RateAnalysis",
            build,
            documentation="The exact test of equal incidence rates: given the total "
            "events, a two-sided binomial test of the exposed share at the exposed "
            "share of person-time. Lean proves its level for every rate and any "
            "person-time, given the total and on average over it.",
            lean=in_lean("analysis", INCIDENCE),
        ),
    ),
}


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
