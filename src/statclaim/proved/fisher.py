"""Fisher's exact test of equal proportions, one-sided Fisher and the exact difference test."""

from collections.abc import Callable
from fractions import Fraction

from statclaim.design import inspect_design
from statclaim.language.analyses import _observational_refused
from statclaim.language.core import Constructor, FieldSpec, LocatedValue, _constructor, fail
from statclaim.language.coverage import in_lean
from statclaim.language.designs import BINOMIAL_ASSUMPTIONS, check_design
from statclaim.language.ir import AnalysisIR, HypothesisIR, PlanIR
from statclaim.language_contracts import FISHER_CONTRACT, MARGIN_CONTRACT, ONE_SIDED_FISHER_CONTRACT
from statclaim.language_syntax import Span
from statclaim.planning import MAX_MARGIN_ARM, fisher_bounds, margin_grid
from statclaim.proved.core import ProvedMethod, level
from statclaim.report import margin_report, run_margin, verify_design_only

METHOD = ProvedMethod(
    "fisher",
    "fisher",
    "Fisher",
    "Fisher",
    "AnalysisIR",
    member=True,
    contracts={
        "": "tests.fisher/fisher",
        "greater": "tests.fisher/fisher_one_sided",
        "margin": "tests.difference/difference_test",
    },
    family="two_arm",
    sampling=(
        "data-dependent stopping needs a justified sampling law before the fixed-sample "
        "guarantee can be used. This is not evidence of inflated error."
    ),
    objects={
        "Analysis": (
            "Core statistical objects",
            "Design, compatible null and exact alpha.",
        ),
    },
    modules={
        "tests.fisher": (
            "Analyses and claims",
            (
                "Two-sided Fisher analysis for the equality null and one-sided analysis for "
                '"treatment no better than control", with Lean-backed result and Type I '
                "claims under fixed sampling."
            ),
        ),
        "tests.difference": (
            "Analyses and claims",
            (
                "Exact test of p_treatment - p_control <= margin, for non-inferiority "
                "(negative margin) or superiority (zero). Its error bound covers the whole "
                "null. Up to 120 participants per arm."
            ),
        ),
    },
)


# Its public fields, in the order of its canonical record.
FIELDS: dict[str, FieldSpec] = {
    "design": FieldSpec(PlanIR, attribute="plan"),
    "null": FieldSpec(HypothesisIR, attribute="hypothesis"),
    "alpha": FieldSpec(Fraction, description="Exact declared significance level."),
}


def build(alternative: str) -> Callable:
    def build(arguments: dict[str, LocatedValue], span: Span) -> AnalysisIR:
        plan, hypothesis = arguments["design"].value, arguments["null"].value
        test = "fisher" if alternative == "two_sided" else "fisher_one_sided"
        _observational_refused(arguments["design"], test)
        check_design(plan.model, BINOMIAL_ASSUMPTIONS, test, arguments["design"].span)
        return AnalysisIR(plan, hypothesis, arguments["alpha"].value, alternative)

    return build


def build_difference(arguments: dict[str, LocatedValue], span: Span) -> AnalysisIR:
    plan, null, alpha = arguments["design"].value, arguments["null"], arguments["alpha"]
    _observational_refused(arguments["design"], "difference_test")
    if not -1 < null.value.value < 1:
        fail("domain", "The margin must lie strictly between -1 and 1.", null.span)
    if alpha.value == 0:
        fail("domain", "alpha must be positive for this test.", alpha.span)
    check_design(plan.model, BINOMIAL_ASSUMPTIONS, "difference_test", arguments["design"].span)
    if max(plan.model.n_control, plan.model.n_treatment) > MAX_MARGIN_ARM:
        fail(
            "domain",
            f"The exact difference test currently supports up to {MAX_MARGIN_ARM} per arm; "
            "larger designs take too long to verify.",
            arguments["design"].span,
        )
    return AnalysisIR(plan, null.value, alpha.value, "margin")


# Its constructors, by the module that offers them: see statclaim.proved.
CONSTRUCTORS: dict[str, tuple[Constructor, ...]] = {
    "tests.fisher": (
        _constructor(
            "fisher",
            (("design", PlanIR), ("null", HypothesisIR), ("alpha", "level")),
            "Analysis",
            build("two_sided"),
            hypothesis_contract=FISHER_CONTRACT,
            documentation=FISHER_CONTRACT.guidance,
            lean=in_lean("analysis", "Modules/Fisher", "Modules/FisherRegion"),
        ),
        _constructor(
            "fisher_one_sided",
            (("design", PlanIR), ("null", HypothesisIR), ("alpha", "level")),
            "Analysis",
            build("greater"),
            hypothesis_contract=ONE_SIDED_FISHER_CONTRACT,
            documentation=ONE_SIDED_FISHER_CONTRACT.guidance,
            lean=in_lean("analysis", "Modules/FisherOneSided"),
        ),
    ),
    "tests.difference": (
        _constructor(
            "difference_test",
            (("design", PlanIR), ("null", HypothesisIR), ("alpha", "level")),
            "Analysis",
            build_difference,
            hypothesis_contract=MARGIN_CONTRACT,
            documentation=MARGIN_CONTRACT.guidance,
            lean=in_lean("analysis", "Modules/DifferenceTest"),
        ),
    ),
}

TITLES = {
    "two_sided": "Fisher's exact test",
    "greater": "One-sided Fisher's exact test",
    "margin": "Exact difference test",
}


def describe(test, request) -> dict:
    if test.alternative == "margin":
        return margin_report(test.margin_test(), verify=request.operation == "verify")
    return inspect_design(test.lower())


def run(test, request, options: dict) -> dict:
    if test.alternative == "margin":
        return run_margin(test.margin_test(), verify=request.operation == "verify", **options)
    if request.claim.kind != "typeI":
        raise ValueError("This claim has no registered verification adapter.")
    return verify_design_only(test.lower(), **options)


def reading(test) -> str:
    title = TITLES[test.alternative]
    return f"{title} of {test.hypothesis.statement}, at level {level(test.alpha)}"


def exact_member(record: dict) -> bool:
    """Whether a combination reads this test as an exact member: one-sided and margin
    tests are; the two-sided test is read through its family's joint law."""
    return record.get("alternative") in ("greater", "margin")


def lean(label: str, record: dict) -> str:
    from statclaim.lean_translation import data

    exact = exact_member(record)
    record = data.fields(
        record, data.ANALYSIS | ({"alternative"} if exact else set()), "An analysis"
    )
    analysis = (
        data.design(record["design"]),
        data.null(record["null"]),
        data.level(record["alpha"]),
    )
    if not exact:
        return data.lean_test(label, METHOD.key, *analysis, variant="twoSided")
    if record["alternative"] != "margin":
        return data.lean_test(label, METHOD.key, *analysis, variant="greater")
    selected = data.margin_test(record)
    assert selected.thresholds is not None
    margin, thresholds = data.rational(selected.margin), str(list(selected.thresholds))
    return data.lean_test(label, METHOD.key, *analysis, margin, thresholds, variant="margin")


def hint(record: dict) -> str | None:
    from statclaim.lean_translation import data

    if record.get("alternative") == "greater":
        model = record["design"]["model"]
        alpha = Fraction(record["alpha"])
        return str(list(fisher_bounds(model["n_control"], model["n_treatment"], alpha)))
    if record.get("alternative") == "margin":
        test = data.margin_test(record)
        grid, shift = margin_grid(test.margin)
        assert test.cells is not None
        return f"⟨{grid}, {max(shift, 0)}, {max(-shift, 0)}, {list(test.cells)}⟩"
    return None


# The constructors of the one-sided and margin tests; the two-sided test is fisher(...).
ALTERNATIVES = {"greater": "fisher_one_sided", "margin": "difference_test"}


def variant(test) -> dict:
    """The record field that picks the constructor: the alternative, unless two-sided."""
    return {} if test.alternative == "two_sided" else {"alternative": test.alternative}


def constructor_for(record: dict) -> tuple[str | None, dict]:
    """The constructor that writes the record, and the record without its alternative."""
    rest = {key: value for key, value in record.items() if key != "alternative"}
    if "alternative" not in record:
        return "fisher", rest
    return ALTERNATIVES.get(record["alternative"]), rest
