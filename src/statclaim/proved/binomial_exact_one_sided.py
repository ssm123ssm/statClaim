"""The one-sided exact binomial test of one response rate."""

from statclaim.proved.core import ProvedMethod

METHOD = ProvedMethod(
    "binomial_exact_one_sided",
    "binomialExactOneSided",
    "BinomialExactOneSided",
    "BinomialExactOneSided",
    "OneSampleAnalysisIR",
    contracts={"": "tests.binomial/binomial_test"},
    family="one_arm",
    objects={
        "OneSampleAnalysis": (
            "Core statistical objects",
            "One-sided exact binomial test with its null rate and alpha.",
        ),
    },
)
