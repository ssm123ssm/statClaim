"""The two-sided one-sample score test of one response rate."""

from statclaim.proved.core import Premise, ProvedMethod, Rule

ONE_SAMPLE_Z = "StatClaim.Methods.OneSampleZ.Data"
CUTOFF = Premise(
    "one-sample-score-cutoff",
    (("squared_cutoff", "squared_cutoff"),),
    (("squared_cutoff", ">", 0),),
)
CUTOFF_RULE = Rule(
    "The squared normal critical value is positive.",
    "{subject}: the squared cutoff is {squared_cutoff}.",
)

METHOD = ProvedMethod(
    "binomial_score_test",
    "binomialScore",
    "BinomialScore",
    "OneSampleZ",
    "OneSampleScoreAnalysisIR",
    data=ONE_SAMPLE_Z,
    contracts={"": "tests.binomial/binomial_score_test"},
    family="one_arm",
    premises=(CUTOFF,),
    rules={"one-sample-score-cutoff": CUTOFF_RULE},
    objects={
        "OneSampleScoreAnalysis": (
            "Core statistical objects",
            (
                "A fixed one-arm sample, point null, squared cutoff and requested Type I "
                "error ceiling."
            ),
        ),
    },
)
