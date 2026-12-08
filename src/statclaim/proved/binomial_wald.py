"""The two-sided one-sample Wald test of one response rate."""

from statclaim.proved.binomial_score import CUTOFF, CUTOFF_RULE, ONE_SAMPLE_Z
from statclaim.proved.core import ProvedMethod

METHOD = ProvedMethod(
    "binomial_wald_test",
    "binomialWald",
    "BinomialWald",
    "OneSampleZ",
    "OneSampleWaldAnalysisIR",
    data=ONE_SAMPLE_Z,
    contracts={"": "tests.binomial/binomial_wald_test"},
    family="one_arm",
    premises=(CUTOFF,),
    rules={"one-sample-score-cutoff": CUTOFF_RULE},
    objects={
        "OneSampleWaldAnalysis": (
            "Core statistical objects",
            "A fixed one-arm sample, Wald cutoff, point null and requested Type I error ceiling.",
        ),
    },
)
