"""McNemar's exact test of no association within matched pairs."""

from fractions import Fraction

from statclaim.language.analyses import _simple_binary
from statclaim.language.core import Constructor, FieldSpec, LocatedValue, _constructor, fail
from statclaim.language.coverage import MATCHED, in_lean
from statclaim.language.ir import AssociationNullIR, MatchedAnalysisIR, MatchedStudyIR, PlanIR
from statclaim.language_syntax import Span
from statclaim.methods.core import Guarantee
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


# Its public fields, in the order of its canonical record.
FIELDS: dict[str, FieldSpec] = {
    "design": FieldSpec(PlanIR, attribute="plan"),
    "null": FieldSpec(AssociationNullIR, attribute="hypothesis"),
    "alpha": FieldSpec(Fraction, description="Exact declared significance level."),
    "guarantee": FieldSpec(Guarantee, description="The error-rate statement Lean proves."),
}


def build(arguments: dict[str, LocatedValue], span: Span) -> MatchedAnalysisIR:
    design, null = arguments["design"], arguments["null"]
    _simple_binary(design, "mcnemar", outcome=False)
    if not isinstance(design.value.model, MatchedStudyIR):
        fail(
            "type",
            "mcnemar tests matched pairs, but this design is not matched. For unmatched "
            "groups use fisher_exact.",
            design.span,
        )
    if design.value.model != null.value.model:
        fail(
            "model_mismatch",
            "mcnemar: the null belongs to a different study. Declare no_association(model=...) "
            "over the study the design samples.",
            null.span,
        )
    return MatchedAnalysisIR(design.value, null.value, arguments["alpha"].value)


# Its constructors, by the module that offers them: see statclaim.proved.
CONSTRUCTORS: dict[str, tuple[Constructor, ...]] = {
    "tests.association": (
        _constructor(
            "mcnemar",
            (("design", PlanIR), ("null", AssociationNullIR), ("alpha", "level")),
            "MatchedAnalysis",
            build,
            documentation="McNemar's exact test of no association within matched "
            "pairs: given the discordant pairs, a two-sided binomial test at one half. "
            "Lean proves its level given the number of discordant pairs and on "
            "average over it.",
            lean=in_lean("analysis", MATCHED),
        ),
    ),
}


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
