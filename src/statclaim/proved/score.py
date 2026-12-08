"""The pooled score test of equal proportions."""

from dataclasses import dataclass
from fractions import Fraction

from statclaim.language.analyses import TYPE_I, _observational_refused, _positive_cutoff
from statclaim.language.core import Constructor, FieldSpec, LocatedValue, _constructor, fail
from statclaim.language.coverage import in_lean
from statclaim.language.designs import BINOMIAL_ASSUMPTIONS, check_design
from statclaim.language.ir import HypothesisIR, PlanIR, ProportionZAnalysisIR
from statclaim.language_contracts import HypothesisContract
from statclaim.language_syntax import Span
from statclaim.proved.core import BINOMIAL_ARMS, Premise, ProvedMethod, Rule, level
from statclaim.report import proportion_z_report, run_proportion_z
from statclaim.wald import find_certificate, find_counterexample

METHOD = ProvedMethod(
    "score_test",
    "score",
    "Score",
    "Score",
    "ScoreAnalysisIR",
    member=True,
    contracts={"": "tests.score/score_test"},
    family="two_arm",
    premises=(
        Premise(
            "score-design",
            (("n", "design.model.n_control"), ("squared_cutoff", "squared_cutoff")),
            (
                *BINOMIAL_ARMS,
                ("design.model.n_control", "==", "@design.model.n_treatment"),
                ("squared_cutoff", ">", 0),
            ),
        ),
    ),
    rules={
        "score-design": Rule(
            "The score certificate uses equal positive arm sizes and a positive squared cutoff.",
            "{subject}: both arms have {n} observations and the squared cutoff is "
            "{squared_cutoff}.",
        ),
    },
    sampling=(
        "data-dependent stopping needs a justified sampling law before the fixed-sample "
        "guarantee can be used. This is not evidence of inflated error."
    ),
    objects={
        "ScoreAnalysis": (
            "Core statistical objects",
            (
                "Design, equality null, squared score critical value and requested "
                "finite-sample error ceiling."
            ),
        ),
    },
    modules={
        "tests.score": (
            "Analyses and claims",
            (
                "Two-sided pooled score test for equal binomial proportions and balanced "
                "fixed arms. Lean checks a finite-sample Type I error ceiling or an exact "
                "counterexample."
            ),
        ),
    },
)


SCORE_CONTRACT = HypothesisContract(
    ("equal_proportions",),
    "p_treatment = p_control (equal arm success probabilities)",
    "The two-sided pooled score test uses equal arm sizes and a positive rational "
    "squared critical value. Alpha is the requested finite-sample error ceiling.",
)


@dataclass(frozen=True)
class ScoreAnalysisIR(ProportionZAnalysisIR):
    test = "score_test"
    contract = SCORE_CONTRACT


# Its public fields, in the order of its canonical record.
FIELDS: dict[str, FieldSpec] = {
    "design": FieldSpec(PlanIR, attribute="plan"),
    "null": FieldSpec(HypothesisIR, attribute="hypothesis"),
    "alpha": FieldSpec(Fraction, description="Requested finite-sample error ceiling."),
    "squared_cutoff": FieldSpec(Fraction, description="Squared critical value."),
}


def build(arguments: dict[str, LocatedValue], span: Span) -> ScoreAnalysisIR:
    design, null, cutoff = (arguments[key] for key in ("design", "null", "squared_cutoff"))
    _observational_refused(design, "score_test")
    model = design.value.model
    check_design(model, BINOMIAL_ASSUMPTIONS, "score_test", design.span)
    if model.n_control != model.n_treatment:
        fail("unequal_arm_sizes", "This test requires equal sizes in both arms.", design.span)
    return ScoreAnalysisIR(
        design.value, null.value, arguments["alpha"].value, _positive_cutoff(cutoff)
    )


# Its constructors, by the module that offers them: see statclaim.proved.
CONSTRUCTORS: dict[str, tuple[Constructor, ...]] = {
    "tests.score": (
        _constructor(
            "score_test",
            (
                ("design", PlanIR),
                ("null", HypothesisIR),
                ("squared_cutoff", "number"),
                ("alpha", "level"),
            ),
            "ScoreAnalysis",
            build,
            hypothesis_contract=SCORE_CONTRACT,
            documentation=SCORE_CONTRACT.guidance,
            lean=in_lean("analysis", "Modules/Wald", "Modules/UnpooledWald", "Modules/WaldBound"),
        ),
        TYPE_I,
    ),
}

POOLED, TITLE = True, "Pooled score test"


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


def lean(label: str, record: dict) -> str:
    from statclaim.lean_translation import data

    record = data.fields(record, data.ANALYSIS | {"squared_cutoff"}, "A two-proportion Z analysis")
    cutoff = data.exact(record["squared_cutoff"], "A squared cutoff")
    parts = (data.design(record["design"]), data.null(record["null"]), data.level(record["alpha"]))
    return data.lean_test(label, METHOD.key, *parts, cutoff)


def hint(record: dict) -> str | None:
    from statclaim.lean_translation import data

    if not data.fixed(record):
        return None
    found = find_certificate(*_parameters(record), pooled=POOLED)
    return "⟨[], []⟩" if found is None else f"⟨{list(found.weights)}, {list(found.cells)}⟩"


def counterexample(record: dict) -> tuple[Fraction, Fraction] | None:
    if find_certificate(*_parameters(record), pooled=POOLED) is not None:
        return None
    return find_counterexample(*_parameters(record), pooled=POOLED)


def _parameters(record: dict) -> tuple[int, Fraction, Fraction]:
    n = record["design"]["model"]["n_control"]
    return n, Fraction(record["squared_cutoff"]), Fraction(record["alpha"])
