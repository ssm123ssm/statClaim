"""The randomisation test of the sharp null."""

from statclaim.proved.core import ProvedMethod

METHOD = ProvedMethod(
    "randomisation",
    "randomisation",
    "Randomisation",
    "Randomisation",
    "RandomisationAnalysisIR",
    data="StatClaim.Semantics.Randomised",
    contracts={"": "tests.randomisation/randomisation_test"},
    family="randomisation",
    sampling=(
        "the randomisation test counts the splits of a fixed set of units. Data-dependent "
        "stopping changes which units are analysed and needs a design with its own guarantee. "
        "This is not evidence of inflated error."
    ),
    objects={
        "RandomisationAnalysis": (
            "Core statistical objects",
            "Design, sharp null and alpha for a randomisation test; its level is proved in Lean.",
        ),
    },
    modules={
        "tests.randomisation": (
            "Analyses and claims",
            (
                "Randomisation test of the sharp null that treatment changes no participant's "
                "outcome, for any two-arm model. Its level follows from the complete, "
                "stratified or blocked randomisation declared on the assignment; Lean proves "
                "it for every statistic fixed in advance. With clusters randomised, the test "
                "permutes clusters. Up to 10,000 randomised units and 1,000 strata or blocks."
            ),
        ),
    },
)
