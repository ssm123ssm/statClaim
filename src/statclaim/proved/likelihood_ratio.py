"""The binomial likelihood-ratio test of equal proportions."""

from statclaim.proved.core import BINOMIAL_ARMS, Premise, ProvedMethod, Rule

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
