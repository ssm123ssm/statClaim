"""Pearson's chi-square test of equal proportions, with or without Yates' correction."""

from statclaim.proved.core import BINOMIAL_ARMS, Premise, ProvedMethod, Rule

METHOD = ProvedMethod(
    "pearson_test",
    "pearson",
    "Pearson",
    "Pearson",
    "PearsonAnalysisIR",
    member=True,
    contracts={"": "tests.pearson/pearson_test"},
    family="two_arm",
    premises=(
        Premise(
            "pearson-cutoff",
            (("squared_cutoff", "squared_cutoff"), ("correction", "correction")),
            (
                *BINOMIAL_ARMS,
                ("squared_cutoff", ">", 0),
                ("correction", "in", ("none", "yates")),
            ),
        ),
    ),
    rules={
        "pearson-cutoff": Rule(
            "The squared cutoff is positive and the table uses the declared correction.",
            "{subject}: the squared cutoff is {squared_cutoff} and correction is {correction}.",
        ),
    },
    sampling=(
        "data-dependent stopping needs a justified sampling law before the fixed-sample "
        "guarantee can be used. This is not evidence of inflated error."
    ),
    objects={
        "PearsonAnalysis": (
            "Core statistical objects",
            (
                "Fixed binomial arms, equality null, squared cutoff, choice of continuity "
                "correction and requested Type I error ceiling."
            ),
        ),
    },
    modules={
        "tests.pearson": (
            "Analyses and claims",
            (
                "Pearson's two-by-two chi-square rule for independent fixed binomial arms, "
                "with optional Yates correction. Lean checks a finite-sample Type I claim."
            ),
        ),
    },
)
