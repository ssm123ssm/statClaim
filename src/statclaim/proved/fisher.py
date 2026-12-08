"""Fisher's exact test of equal proportions, one-sided Fisher and the exact difference test."""

from statclaim.proved.core import ProvedMethod

METHOD = ProvedMethod(
    "fisher",
    "fisher",
    "Fisher",
    "Fisher",
    "AnalysisIR",
    member=True,
    contracts={
        "": "tests.fisher/fisher",
        "greater": "tests.fisher/fisher_one_sided",
        "margin": "tests.difference/difference_test",
    },
    family="two_arm",
    sampling=(
        "data-dependent stopping needs a justified sampling law before the fixed-sample "
        "guarantee can be used. This is not evidence of inflated error."
    ),
    objects={
        "Analysis": (
            "Core statistical objects",
            "Design, compatible null and exact alpha.",
        ),
    },
    modules={
        "tests.fisher": (
            "Analyses and claims",
            (
                "Two-sided Fisher analysis for the equality null and one-sided analysis for "
                '"treatment no better than control", with Lean-backed result and Type I '
                "claims under fixed sampling."
            ),
        ),
        "tests.difference": (
            "Analyses and claims",
            (
                "Exact test of p_treatment - p_control <= margin, for non-inferiority "
                "(negative margin) or superiority (zero). Its error bound covers the whole "
                "null. Up to 120 participants per arm."
            ),
        ),
    },
)
