"""Pearson's chi-square test of equal proportions, with or without Yates' correction."""

from dataclasses import dataclass
from fractions import Fraction
from typing import Literal as Choice
from typing import cast

from statclaim.asymptotic import pearson_weights, table_certificate, table_witness
from statclaim.language.analyses import TYPE_I, _choice, _observational_refused, _positive_cutoff
from statclaim.language.core import Constructor, FieldSpec, LocatedValue, _constructor
from statclaim.language.coverage import in_lean
from statclaim.language.designs import BINOMIAL_ASSUMPTIONS, check_design
from statclaim.language.ir import HypothesisIR, LevelTestIR, PlanIR
from statclaim.language_contracts import HypothesisContract
from statclaim.language_syntax import Span
from statclaim.proved.core import BINOMIAL_ARMS, Premise, ProvedMethod, Rule, level
from statclaim.report import certified, planning_report, unmet

METHOD = ProvedMethod(
    "pearson_test",
    "pearson",
    "Pearson",
    "Pearson",
    "PearsonAnalysisIR",
    member=True,
    contracts={"": "tests.pearson/pearson_test"},
    family="two_arm",
    premises=(
        Premise(
            "pearson-cutoff",
            (("squared_cutoff", "squared_cutoff"), ("correction", "correction")),
            (
                *BINOMIAL_ARMS,
                ("squared_cutoff", ">", 0),
                ("correction", "in", ("none", "yates")),
            ),
        ),
    ),
    rules={
        "pearson-cutoff": Rule(
            "The squared cutoff is positive and the table uses the declared correction.",
            "{subject}: the squared cutoff is {squared_cutoff} and correction is {correction}.",
        ),
    },
    sampling=(
        "data-dependent stopping needs a justified sampling law before the fixed-sample "
        "guarantee can be used. This is not evidence of inflated error."
    ),
    objects={
        "PearsonAnalysis": (
            "Core statistical objects",
            (
                "Fixed binomial arms, equality null, squared cutoff, choice of continuity "
                "correction and requested Type I error ceiling."
            ),
        ),
    },
    modules={
        "tests.pearson": (
            "Analyses and claims",
            (
                "Pearson's two-by-two chi-square rule for independent fixed binomial arms, "
                "with optional Yates correction. Lean checks a finite-sample Type I claim."
            ),
        ),
    },
)


PEARSON_CONTRACT = HypothesisContract(
    ("equal_proportions",),
    "p_treatment = p_control (equal arm success probabilities)",
    "Pearson's two-by-two chi-square rule uses independent binomial arms and a positive "
    "rational squared critical value. The correction can be none or yates.",
)


@dataclass(frozen=True)
class PearsonAnalysisIR(LevelTestIR):
    plan: PlanIR
    hypothesis: HypothesisIR
    alpha: Fraction
    squared_cutoff: Fraction
    correction: Choice["none", "yates"]

    test = "pearson_test"
    contract = PEARSON_CONTRACT


# Its public fields, in the order of its canonical record.
FIELDS: dict[str, FieldSpec] = {
    "design": FieldSpec(PlanIR, attribute="plan"),
    "null": FieldSpec(HypothesisIR, attribute="hypothesis"),
    "alpha": FieldSpec(Fraction, description="Requested finite-sample error ceiling."),
    "squared_cutoff": FieldSpec(Fraction, description="Squared critical value."),
    "correction": FieldSpec(str, description="Continuity correction, none or yates."),
}


def build(arguments: dict[str, LocatedValue], span: Span) -> PearsonAnalysisIR:
    design, null, cutoff = (arguments[key] for key in ("design", "null", "squared_cutoff"))
    _observational_refused(design, "pearson_test")
    check_design(design.value.model, BINOMIAL_ASSUMPTIONS, "pearson_test", design.span)
    correction = cast(
        Choice["none", "yates"],
        _choice(arguments, "correction", {"none": None, "yates": None}, "none"),
    )
    return PearsonAnalysisIR(
        design.value, null.value, arguments["alpha"].value, _positive_cutoff(cutoff), correction
    )


# Its constructors, by the module that offers them: see statclaim.proved.
CONSTRUCTORS: dict[str, tuple[Constructor, ...]] = {
    "tests.pearson": (
        _constructor(
            "pearson_test",
            (
                ("design", PlanIR),
                ("null", HypothesisIR),
                ("squared_cutoff", "number"),
                ("alpha", "level"),
                ("correction", "string", True),
            ),
            "PearsonAnalysis",
            build,
            hypothesis_contract=PearsonAnalysisIR.contract,
            documentation=PearsonAnalysisIR.contract.guidance,
            lean=in_lean("analysis", "Modules/Pearson"),
        ),
        TYPE_I,
    ),
}


def report(nc: int, nt: int, cutoff: Fraction, alpha: Fraction, *, corrected: bool) -> dict:
    rule = "Pearson's test with Yates's correction" if corrected else "Uncorrected Pearson test"
    return planning_report(
        "design",
        f"{rule} with {nc} controls, {nt} treated participants and squared cutoff {cutoff} "
        f"has Type I error at most {alpha} for every common null proportion.",
        [
            "The arm counts are independent binomial samples.",
            "The arm sizes and the cutoff are fixed before outcomes are observed.",
        ],
    )


def describe(test, request) -> dict:
    model = test.plan.model
    corrected = test.correction == "yates"
    return report(
        model.n_control, model.n_treatment, test.squared_cutoff, test.alpha, corrected=corrected
    )


def run(test, request, options: dict) -> dict:
    model = test.plan.model
    corrected = test.correction == "yates"
    result = certified(describe(test, request))
    weights = pearson_weights(model.n_control, model.n_treatment, test.squared_cutoff, corrected)
    if (
        result.get("verification", {}).get("stage") == "proof"
        and table_certificate(weights, test.alpha) is None
    ):
        return unmet(
            result,
            "typeI_target",
            "pearson_bound_unproved",
            f"The interval check did not establish the requested ceiling {test.alpha}.",
        )
    return result


def reading(test) -> str:
    title = "Pearson test with Yates correction" if test.correction == "yates" else "Pearson test"
    return f"{title} of {test.hypothesis.statement}, at level {level(test.alpha)}"


def table(record: dict) -> tuple[tuple[int, ...], Fraction]:
    model = record["design"]["model"]
    cutoff, corrected = Fraction(record["squared_cutoff"]), record["correction"] == "yates"
    weights = pearson_weights(model["n_control"], model["n_treatment"], cutoff, corrected)
    return weights, Fraction(record["alpha"])


def lean(label: str, record: dict) -> str:
    from statclaim.lean_translation import data

    record = data.fields(
        record, data.ANALYSIS | {"squared_cutoff", "correction"}, "A Pearson analysis"
    )
    cutoff = data.exact(record["squared_cutoff"], "A squared cutoff")
    corrected = data.boolean(record["correction"] == "yates")
    parts = (data.design(record["design"]), data.null(record["null"]), data.level(record["alpha"]))
    return data.lean_test(label, METHOD.key, *parts, corrected, cutoff)


def hint(record: dict) -> str | None:
    from statclaim.lean_translation import data

    return str(list(table_certificate(*table(record)) or ())) if data.fixed(record) else None


def counterexample(record: dict) -> tuple[Fraction, Fraction] | None:
    return table_witness(*table(record))
