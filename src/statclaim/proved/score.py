"""The pooled score test of equal proportions."""

from statclaim.proved.core import BINOMIAL_ARMS, Premise, ProvedMethod, Rule

METHOD = ProvedMethod(
    "score_test",
    "score",
    "Score",
    "Score",
    "ScoreAnalysisIR",
    member=True,
    contracts={"": "tests.score/score_test"},
    family="two_arm",
    premises=(
        Premise(
            "score-design",
            (("n", "design.model.n_control"), ("squared_cutoff", "squared_cutoff")),
            (
                *BINOMIAL_ARMS,
                ("design.model.n_control", "==", "@design.model.n_treatment"),
                ("squared_cutoff", ">", 0),
            ),
        ),
    ),
    rules={
        "score-design": Rule(
            "The score certificate uses equal positive arm sizes and a positive squared cutoff.",
            "{subject}: both arms have {n} observations and the squared cutoff is "
            "{squared_cutoff}.",
        ),
    },
    sampling=(
        "data-dependent stopping needs a justified sampling law before the fixed-sample "
        "guarantee can be used. This is not evidence of inflated error."
    ),
    objects={
        "ScoreAnalysis": (
            "Core statistical objects",
            (
                "Design, equality null, squared score critical value and requested "
                "finite-sample error ceiling."
            ),
        ),
    },
    modules={
        "tests.score": (
            "Analyses and claims",
            (
                "Two-sided pooled score test for equal binomial proportions and balanced "
                "fixed arms. Lean checks a finite-sample Type I error ceiling or an exact "
                "counterexample."
            ),
        ),
    },
)
