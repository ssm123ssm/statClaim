"""The binomial likelihood-ratio test of equal proportions."""

from fractions import Fraction

from statclaim.asymptotic import likelihood_ratio_weights, table_certificate, table_witness
from statclaim.proved.core import BINOMIAL_ARMS, Premise, ProvedMethod, Rule, level
from statclaim.report import certified, planning_report, unmet

METHOD = ProvedMethod(
    "likelihood_ratio_test",
    "likelihoodRatio",
    "LikelihoodRatio",
    "LikelihoodRatio",
    "LikelihoodRatioAnalysisIR",
    member=True,
    contracts={"": "tests.likelihood_ratio/likelihood_ratio_test"},
    family="two_arm",
    premises=(
        Premise(
            "likelihood-ratio-cutoff",
            (("ratio_cutoff", "ratio_cutoff"),),
            (*BINOMIAL_ARMS, ("ratio_cutoff", ">", 1)),
        ),
    ),
    rules={
        "likelihood-ratio-cutoff": Rule(
            "The critical likelihood ratio is strictly greater than one.",
            "{subject}: the likelihood-ratio cutoff is {ratio_cutoff}.",
        ),
    },
    sampling=(
        "data-dependent stopping needs a justified sampling law before the fixed-sample "
        "guarantee can be used. This is not evidence of inflated error."
    ),
    objects={
        "LikelihoodRatioAnalysis": (
            "Core statistical objects",
            "Independent binomial arms, equality null, likelihood-ratio cutoff and Type I ceiling.",
        ),
    },
    modules={
        "tests.likelihood_ratio": (
            "Analyses and claims",
            (
                "Binomial likelihood-ratio test of equal proportions. Lean checks the exact "
                "rule at a rational likelihood-ratio cutoff over every common probability."
            ),
        ),
    },
)


def report(nc: int, nt: int, cutoff: Fraction, alpha: Fraction) -> dict:
    return planning_report(
        "design",
        f"Binomial likelihood-ratio test with {nc} controls, {nt} treated participants and "
        f"ratio cutoff {cutoff} has Type I error at most {alpha} for every common null proportion.",
        [
            "The arm counts are independent binomial samples.",
            "The arm sizes and the cutoff are fixed before outcomes are observed.",
        ],
    )


def describe(test, request) -> dict:
    model = test.plan.model
    return report(model.n_control, model.n_treatment, test.ratio_cutoff, test.alpha)


def run(test, request, options: dict) -> dict:
    model = test.plan.model
    result = certified(describe(test, request))
    weights = likelihood_ratio_weights(model.n_control, model.n_treatment, test.ratio_cutoff)
    if (
        result.get("verification", {}).get("stage") == "proof"
        and table_certificate(weights, test.alpha) is None
    ):
        return unmet(
            result,
            "typeI_target",
            "likelihood_ratio_bound_unproved",
            f"The interval check did not establish the requested ceiling {test.alpha}.",
        )
    return result


def reading(test) -> str:
    return (
        f"Likelihood-ratio test of {test.hypothesis.statement}, with ratio cutoff "
        f"{test.ratio_cutoff} and claimed Type I error at most {level(test.alpha)}"
    )


def table(record: dict) -> tuple[tuple[int, ...], Fraction]:
    model = record["design"]["model"]
    cutoff = Fraction(record["ratio_cutoff"])
    weights = likelihood_ratio_weights(model["n_control"], model["n_treatment"], cutoff)
    return weights, Fraction(record["alpha"])


def lean(label: str, record: dict) -> str:
    from statclaim.lean_translation import data

    record = data.fields(record, data.ANALYSIS | {"ratio_cutoff"}, "A likelihood-ratio analysis")
    cutoff = data.exact(record["ratio_cutoff"], "A likelihood-ratio cutoff")
    parts = (data.design(record["design"]), data.null(record["null"]), data.level(record["alpha"]))
    return data.lean_test(label, METHOD.key, *parts, cutoff)


def hint(record: dict) -> str | None:
    from statclaim.lean_translation import data

    return str(list(table_certificate(*table(record)) or ())) if data.fixed(record) else None


def counterexample(record: dict) -> tuple[Fraction, Fraction] | None:
    return table_witness(*table(record))
