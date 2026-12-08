"""The two-stage test of one response rate, with an interim stop."""

from statclaim.proved.core import ProvedMethod

METHOD = ProvedMethod(
    "two_stage",
    "twoStage",
    "TwoStage",
    "TwoStage",
    "TwoStageAnalysisIR",
    contracts={"": "designs.two_stage/two_stage_test"},
    family="two_stage",
    objects={
        "TwoStageAnalysis": (
            "Adaptive design objects",
            "Complete policy: stages, rule and the null response rate.",
        ),
    },
)
