"""Fisher's exact test of no association in an observational study."""

from statclaim.proved.core import ProvedMethod

METHOD = ProvedMethod(
    "fisher_exact",
    "fisherExact",
    "FisherExact",
    "FisherExact",
    "AssociationAnalysisIR",
    member=True,
    contracts={"": "tests.association/fisher_exact"},
    family="association",
    sampling=(
        "Fisher's test of association assumes the study's size was fixed in advance. "
        "Data-dependent stopping needs a design with its own guarantee. This is not evidence "
        "of inflated error."
    ),
    objects={
        "AssociationAnalysis": (
            "Observational studies",
            "Fisher's exact test of no association, with an exact alpha.",
        ),
    },
)
