"""The exact test of equal incidence rates, given the total events."""

from statclaim.proved.core import ProvedMethod

METHOD = ProvedMethod(
    "rate_test",
    "rateTest",
    "RateTest",
    "RateTest",
    "RateAnalysisIR",
    member=True,
    contracts={"": "tests.association/rate_test"},
    family="rate",
    sampling=(
        "the rate test assumes follow-up ends without regard to the events. Data-dependent "
        "stopping needs a design with its own guarantee. This is not evidence of inflated "
        "error."
    ),
    objects={
        "RateAnalysis": (
            "Observational studies",
            "The exact test of equal incidence rates, given the total events.",
        ),
    },
)
