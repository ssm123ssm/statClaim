"""The one-sided exact binomial test of one response rate."""

from statclaim.proved.core import ProvedMethod, level

METHOD = ProvedMethod(
    "binomial_exact_one_sided",
    "binomialExactOneSided",
    "BinomialExactOneSided",
    "BinomialExactOneSided",
    "OneSampleAnalysisIR",
    contracts={"": "tests.binomial/binomial_test"},
    family="one_arm",
    objects={
        "OneSampleAnalysis": (
            "Core statistical objects",
            "One-sided exact binomial test with its null rate and alpha.",
        ),
    },
)

CUTOFF_FIELD = False


def reading(test) -> str:
    return (
        f"Exact binomial test that the response rate exceeds {test.null_rate}, "
        f"at level {level(test.alpha)}, with {test.model.n} participants"
    )


def lean(label: str, record: dict) -> str:
    from statclaim.lean_translation import data

    return data.one_arm(label, record, cutoff=CUTOFF_FIELD)
