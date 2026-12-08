"""The Farrington–Manning score test of noninferiority."""

from fractions import Fraction

from statclaim.asymptotic import fm_certificate, fm_regions, fm_witness
from statclaim.proved.core import BINOMIAL_ARMS, Premise, ProvedMethod, Rule, level
from statclaim.report import certified, planning_report, unmet

METHOD = ProvedMethod(
    "farrington_manning",
    "farringtonManning",
    "FarringtonManning",
    "FarringtonManning",
    "FarringtonManningAnalysisIR",
    member=True,
    contracts={"": "tests.farrington_manning/farrington_manning"},
    family="two_arm",
    # The null is a noninferiority margin, which the family checks as a margin's null.
    alternative="margin",
    premises=(
        Premise(
            "farrington-manning-cutoff",
            (("margin", "null.value"), ("squared_cutoff", "squared_cutoff")),
            (
                *BINOMIAL_ARMS,
                ("null.value", ">", -1),
                ("null.value", "<", 0),
                ("squared_cutoff", ">", 0),
            ),
        ),
    ),
    rules={
        "farrington-manning-cutoff": Rule(
            "The independent binomial arms have positive sizes, the margin is strictly "
            "negative and above minus one, and the squared cutoff is positive.",
            "{subject}: the noninferiority margin is {margin} and the squared cutoff is "
            "{squared_cutoff}.",
        ),
    },
    sampling=(
        "data-dependent stopping needs a justified sampling law before the fixed-sample "
        "guarantee can be used. This is not evidence of inflated error."
    ),
    objects={
        "FarringtonManningAnalysis": (
            "Core statistical objects",
            (
                "Independent binomial arms, negative noninferiority margin, squared cutoff "
                "and requested Type I error ceiling."
            ),
        ),
    },
    modules={
        "tests.farrington_manning": (
            "Analyses and claims",
            (
                "One-sided Farrington–Manning score test of binomial noninferiority at a "
                "negative risk-difference margin. Lean checks a uniform Type I error ceiling "
                "or a null witness."
            ),
        ),
    },
)


def report(nc: int, nt: int, margin: Fraction, cutoff: Fraction, alpha: Fraction) -> dict:
    return planning_report(
        "design",
        f"One-sided Farrington–Manning test with {nc} controls, {nt} treated participants and "
        f"squared cutoff {cutoff} has Type I error at most {alpha} whenever "
        f"p_treatment - p_control <= {margin}.",
        [
            "The arm counts are independent binomial samples.",
            "The arm sizes and the cutoff are fixed before outcomes are observed.",
        ],
    )


def describe(test, request) -> dict:
    model = test.plan.model
    return report(
        model.n_control, model.n_treatment, test.hypothesis.value, test.squared_cutoff, test.alpha
    )


def run(test, request, options: dict) -> dict:
    model = test.plan.model
    margin = test.hypothesis.value
    result = certified(describe(test, request))
    if (
        result.get("verification", {}).get("stage") == "proof"
        and fm_certificate(
            model.n_control, model.n_treatment, margin, test.squared_cutoff, test.alpha
        )
        is None
    ):
        return unmet(
            result,
            "typeI_target",
            "farrington_manning_bound_unproved",
            f"The interval check did not establish the requested ceiling {test.alpha}.",
        )
    return result


def reading(test) -> str:
    return (
        f"Farrington–Manning score test of {test.hypothesis.statement}, with squared cutoff "
        f"{test.squared_cutoff} and claimed Type I error at most {level(test.alpha)}"
    )


def parameters(record: dict) -> tuple[int, int, Fraction, Fraction, Fraction]:
    model = record["design"]["model"]
    return (
        model["n_control"],
        model["n_treatment"],
        Fraction(record["null"]["value"]),
        Fraction(record["squared_cutoff"]),
        Fraction(record["alpha"]),
    )


def region(hint: tuple) -> str:
    from statclaim.lean_translation import data

    thresholds, bounds = hint
    brackets = ", ".join(f"({data.rational(lo)}, {data.rational(hi)})" for lo, hi in bounds)
    return f"⟨{list(thresholds)}, [{brackets}]⟩"


def lean(label: str, record: dict) -> str:
    from statclaim.lean_translation import data

    record = data.fields(
        record, data.ANALYSIS | {"squared_cutoff"}, "A Farrington–Manning analysis"
    )
    cutoff = data.exact(record["squared_cutoff"], "A squared cutoff")
    margin = data.exact(record["null"]["value"], "A risk-difference margin")
    parts = (data.design(record["design"]), data.null(record["null"]), data.level(record["alpha"]))
    return data.lean_test(label, METHOD.key, *parts, margin, cutoff)


def hint(record: dict) -> str | None:
    from statclaim.lean_translation import data

    if not data.fixed(record):
        return None
    found = fm_certificate(*parameters(record))
    if found is None:
        return "⟨⟨[], []⟩, 0, 0, []⟩"
    bounds, grid, shift, cells = found
    return f"⟨{region(bounds)}, {grid}, {shift}, {list(cells)}⟩"


def counterexample(record: dict) -> tuple[Fraction, Fraction] | None:
    return fm_witness(*parameters(record))


# A refuted claim's witness: where the rejection probability exceeds alpha, which for this
# test is a lower bound on its Type I error, and the region the bound reads.
LOWER_BOUND = True


def witness_at(p: str, record: dict) -> str:
    treatment = Fraction(p) + Fraction(record["null"]["value"])
    return f"p_control = {p} and p_treatment = {treatment}"


def refutation(record: dict) -> list[str]:
    _, inner = fm_regions(*parameters(record)[:-1])
    return [region(inner)]
