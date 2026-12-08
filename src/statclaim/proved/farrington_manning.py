"""The Farrington–Manning score test of noninferiority."""

from statclaim.proved.core import BINOMIAL_ARMS, Premise, ProvedMethod, Rule

METHOD = ProvedMethod(
    "farrington_manning",
    "farringtonManning",
    "FarringtonManning",
    "FarringtonManning",
    "FarringtonManningAnalysisIR",
    member=True,
    contracts={"": "tests.farrington_manning/farrington_manning"},
    family="two_arm",
    # The null is a noninferiority margin, which the family checks as a margin's null.
    alternative="margin",
    premises=(
        Premise(
            "farrington-manning-cutoff",
            (("margin", "null.value"), ("squared_cutoff", "squared_cutoff")),
            (
                *BINOMIAL_ARMS,
                ("null.value", ">", -1),
                ("null.value", "<", 0),
                ("squared_cutoff", ">", 0),
            ),
        ),
    ),
    rules={
        "farrington-manning-cutoff": Rule(
            "The independent binomial arms have positive sizes, the margin is strictly "
            "negative and above minus one, and the squared cutoff is positive.",
            "{subject}: the noninferiority margin is {margin} and the squared cutoff is "
            "{squared_cutoff}.",
        ),
    },
    sampling=(
        "data-dependent stopping needs a justified sampling law before the fixed-sample "
        "guarantee can be used. This is not evidence of inflated error."
    ),
    objects={
        "FarringtonManningAnalysis": (
            "Core statistical objects",
            (
                "Independent binomial arms, negative noninferiority margin, squared cutoff "
                "and requested Type I error ceiling."
            ),
        ),
    },
    modules={
        "tests.farrington_manning": (
            "Analyses and claims",
            (
                "One-sided Farrington–Manning score test of binomial noninferiority at a "
                "negative risk-difference margin. Lean checks a uniform Type I error ceiling "
                "or a null witness."
            ),
        ),
    },
)
