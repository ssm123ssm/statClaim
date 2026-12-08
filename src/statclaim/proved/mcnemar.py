"""McNemar's exact test of no association within matched pairs."""

from statclaim.proved.core import ProvedMethod

METHOD = ProvedMethod(
    "mcnemar",
    "mcnemar",
    "McNemar",
    "McNemar",
    "MatchedAnalysisIR",
    member=True,
    contracts={"": "tests.association/mcnemar"},
    family="matched",
    sampling=(
        "McNemar's test assumes the number of pairs was fixed in advance. Data-dependent "
        "stopping needs a design with its own guarantee. This is not evidence of inflated "
        "error."
    ),
    objects={
        "MatchedAnalysis": (
            "Observational studies",
            "McNemar's exact test of no association within matched pairs.",
        ),
    },
)
