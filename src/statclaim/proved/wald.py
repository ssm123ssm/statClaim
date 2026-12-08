"""The unpooled Wald test of equal proportions."""

from dataclasses import dataclass
from fractions import Fraction

from statclaim.asymptotic import table_certificate, table_witness, unbalanced_wald_weights
from statclaim.language.analyses import TYPE_I, _observational_refused, _positive_cutoff
from statclaim.language.core import Constructor, FieldSpec, LocatedValue, _constructor
from statclaim.language.coverage import in_lean
from statclaim.language.designs import BINOMIAL_ASSUMPTIONS, check_design
from statclaim.language.ir import HypothesisIR, PlanIR, ProportionZAnalysisIR
from statclaim.language_contracts import HypothesisContract
from statclaim.language_syntax import Span
from statclaim.proved.core import BINOMIAL_ARMS, Premise, ProvedMethod, Rule, level
from statclaim.report import proportion_z_report, run_proportion_z
from statclaim.wald import find_certificate, find_counterexample

METHOD = ProvedMethod(
    "wald_test",
    "wald",
    "Wald",
    "Wald",
    "WaldAnalysisIR",
    member=True,
    contracts={"": "tests.wald/wald_test"},
    family="two_arm",
    premises=(
        Premise(
            "wald-design",
            (
                ("n_control", "design.model.n_control"),
                ("n_treatment", "design.model.n_treatment"),
                ("squared_cutoff", "squared_cutoff"),
            ),
            (*BINOMIAL_ARMS, ("squared_cutoff", ">", 0)),
        ),
    ),
    rules={
        "wald-design": Rule(
            "The Wald certificate uses positive arm sizes and a positive squared cutoff.",
            "{subject}: control has {n_control} observations, treatment has {n_treatment}, "
            "and the squared cutoff is {squared_cutoff}.",
        ),
    },
    sampling=(
        "data-dependent stopping needs a justified sampling law before the fixed-sample "
        "guarantee can be used. This is not evidence of inflated error."
    ),
    objects={
        "WaldAnalysis": (
            "Core statistical objects",
            (
                "Design, equality null, squared Wald critical value and requested "
                "finite-sample error ceiling."
            ),
        ),
    },
    modules={
        "tests.wald": (
            "Analyses and claims",
            (
                "Two-sided unpooled Wald rule for equal proportions and fixed binomial arms. "
                "Lean checks a uniform finite-sample Type I error ceiling for the specified "
                "cutoff."
            ),
        ),
    },
)


WALD_CONTRACT = HypothesisContract(
    ("equal_proportions",),
    "p_treatment = p_control (equal arm success probabilities)",
    "The two-sided unpooled Wald analysis uses fixed binomial arms and a positive rational "
    "squared critical value. Alpha is the requested finite-sample error ceiling.",
)


@dataclass(frozen=True)
class WaldAnalysisIR(ProportionZAnalysisIR):
    test = "wald_test"
    contract = WALD_CONTRACT


# Its public fields, in the order of its canonical record.
FIELDS: dict[str, FieldSpec] = {
    "design": FieldSpec(PlanIR, attribute="plan"),
    "null": FieldSpec(HypothesisIR, attribute="hypothesis"),
    "alpha": FieldSpec(Fraction, description="Requested finite-sample error ceiling."),
    "squared_cutoff": FieldSpec(Fraction, description="Squared critical value."),
}


def build(arguments: dict[str, LocatedValue], span: Span) -> WaldAnalysisIR:
    design, null, cutoff = (arguments[key] for key in ("design", "null", "squared_cutoff"))
    _observational_refused(design, "wald_test")
    model = design.value.model
    check_design(model, BINOMIAL_ASSUMPTIONS, "wald_test", design.span)
    return WaldAnalysisIR(
        design.value, null.value, arguments["alpha"].value, _positive_cutoff(cutoff)
    )


# Its constructors, by the module that offers them: see statclaim.proved.
CONSTRUCTORS: dict[str, tuple[Constructor, ...]] = {
    "tests.wald": (
        _constructor(
            "wald_test",
            (
                ("design", PlanIR),
                ("null", HypothesisIR),
                ("squared_cutoff", "number"),
                ("alpha", "level"),
            ),
            "WaldAnalysis",
            build,
            hypothesis_contract=WALD_CONTRACT,
            documentation=WALD_CONTRACT.guidance,
            lean=in_lean("analysis", "Modules/Wald", "Modules/UnpooledWald", "Modules/WaldBound"),
        ),
        TYPE_I,
    ),
}

POOLED, TITLE = False, "Unpooled Wald test"


def describe(test, request) -> dict:
    model = test.plan.model
    return proportion_z_report(
        model.n_control,
        test.squared_cutoff,
        test.alpha,
        pooled=POOLED,
        n_treatment=model.n_treatment,
    )


def run(test, request, options: dict) -> dict:
    model = test.plan.model
    return run_proportion_z(
        model.n_control,
        test.squared_cutoff,
        test.alpha,
        pooled=POOLED,
        n_treatment=model.n_treatment,
    )


def reading(test) -> str:
    return (
        f"{TITLE} of {test.hypothesis.statement}, with squared cutoff {test.squared_cutoff} "
        f"and claimed Type I error at most {level(test.alpha)}"
    )


def unbalanced(record: dict) -> bool:
    model = record["design"]["model"]
    return model["n_control"] != model["n_treatment"]


def table(record: dict) -> tuple[tuple[int, ...], Fraction]:
    model = record["design"]["model"]
    cutoff = Fraction(record["squared_cutoff"])
    weights = unbalanced_wald_weights(model["n_control"], model["n_treatment"], cutoff)
    return weights, Fraction(record["alpha"])


def lean(label: str, record: dict) -> str:
    from statclaim.lean_translation import data

    record = data.fields(record, data.ANALYSIS | {"squared_cutoff"}, "A two-proportion Z analysis")
    cutoff = data.exact(record["squared_cutoff"], "A squared cutoff")
    parts = (data.design(record["design"]), data.null(record["null"]), data.level(record["alpha"]))
    variant = "unbalanced" if unbalanced(record) else "balanced"
    return data.lean_test(label, METHOD.key, *parts, cutoff, variant=variant)


def hint(record: dict) -> str | None:
    from statclaim.lean_translation import data

    if not data.fixed(record):
        return None
    if unbalanced(record):
        return str(list(table_certificate(*table(record)) or ()))
    n, cutoff, alpha = _balanced(record)
    found = find_certificate(n, cutoff, alpha, pooled=POOLED)
    return "⟨[], []⟩" if found is None else f"⟨{list(found.weights)}, {list(found.cells)}⟩"


def counterexample(record: dict) -> tuple[Fraction, Fraction] | None:
    if unbalanced(record):
        return table_witness(*table(record))
    n, cutoff, alpha = _balanced(record)
    if find_certificate(n, cutoff, alpha, pooled=POOLED) is not None:
        return None
    return find_counterexample(n, cutoff, alpha, pooled=POOLED)


def _balanced(record: dict) -> tuple[int, Fraction, Fraction]:
    n = record["design"]["model"]["n_control"]
    return n, Fraction(record["squared_cutoff"]), Fraction(record["alpha"])
