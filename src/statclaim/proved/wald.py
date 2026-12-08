"""The unpooled Wald test of equal proportions."""

from statclaim.proved.core import BINOMIAL_ARMS, Premise, ProvedMethod, Rule

METHOD = ProvedMethod(
    "wald_test",
    "wald",
    "Wald",
    "Wald",
    "WaldAnalysisIR",
    member=True,
    contracts={"": "tests.wald/wald_test"},
    family="two_arm",
    premises=(
        Premise(
            "wald-design",
            (
                ("n_control", "design.model.n_control"),
                ("n_treatment", "design.model.n_treatment"),
                ("squared_cutoff", "squared_cutoff"),
            ),
            (*BINOMIAL_ARMS, ("squared_cutoff", ">", 0)),
        ),
    ),
    rules={
        "wald-design": Rule(
            "The Wald certificate uses positive arm sizes and a positive squared cutoff.",
            "{subject}: control has {n_control} observations, treatment has {n_treatment}, "
            "and the squared cutoff is {squared_cutoff}.",
        ),
    },
    sampling=(
        "data-dependent stopping needs a justified sampling law before the fixed-sample "
        "guarantee can be used. This is not evidence of inflated error."
    ),
    objects={
        "WaldAnalysis": (
            "Core statistical objects",
            (
                "Design, equality null, squared Wald critical value and requested "
                "finite-sample error ceiling."
            ),
        ),
    },
    modules={
        "tests.wald": (
            "Analyses and claims",
            (
                "Two-sided unpooled Wald rule for equal proportions and fixed binomial arms. "
                "Lean checks a uniform finite-sample Type I error ceiling for the specified "
                "cutoff."
            ),
        ),
    },
)
