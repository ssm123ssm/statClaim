"""Fisher's exact test of equal proportions, one-sided Fisher and the exact difference test."""

from fractions import Fraction

from statclaim.design import inspect_design
from statclaim.planning import fisher_bounds, margin_grid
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
