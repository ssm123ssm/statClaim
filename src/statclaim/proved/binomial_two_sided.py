"""The two-sided exact binomial test of one response rate."""

from statclaim.proved.core import ProvedMethod

METHOD = ProvedMethod(
    "binomial_two_sided_test",
    "binomialTwoSided",
    "BinomialTwoSided",
    "BinomialTwoSided",
    "OneSampleTwoSidedAnalysisIR",
    contracts={"": "tests.binomial/binomial_two_sided_test"},
    family="one_arm",
    objects={
        "OneSampleTwoSidedAnalysis": (
            "Core statistical objects",
            "A fixed one-arm sample, point null and level for the two-sided exact binomial test.",
        ),
    },
)
