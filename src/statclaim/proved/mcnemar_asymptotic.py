"""McNemar's test without continuity correction, at a squared cutoff."""

from statclaim.proved.core import Premise, ProvedMethod, Rule

METHOD = ProvedMethod(
    "mcnemar_asymptotic",
    "mcnemarAsymptotic",
    "McNemarAsymptotic",
    "McNemarAsymptotic",
    "AsymptoticMcNemarAnalysisIR",
    member=True,
    contracts={"": "tests.association/mcnemar_asymptotic"},
    family="matched",
    premises=(
        Premise(
            "mcnemar-cutoff", (("squared_cutoff", "squared_cutoff"),), (("squared_cutoff", ">", 0),)
        ),
    ),
    rules={
        "mcnemar-cutoff": Rule(
            "The squared chi-square cutoff is positive.",
            "{subject}: the squared cutoff is {squared_cutoff}.",
        ),
    },
    sampling=(
        "McNemar's test assumes the number of pairs was fixed in advance. Data-dependent "
        "stopping needs a design with its own guarantee. This is not evidence of inflated "
        "error."
    ),
    objects={
        "AsymptoticMcNemarAnalysis": (
            "Core statistical objects",
            (
                "Matched design, no-association null, squared cutoff and requested Type I "
                "error ceiling."
            ),
        ),
    },
)
