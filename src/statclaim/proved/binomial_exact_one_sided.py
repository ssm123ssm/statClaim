"""The one-sided exact binomial test of one response rate."""

from fractions import Fraction

from statclaim.language.core import Constructor, FieldSpec, LocatedValue, _constructor, fail
from statclaim.language.coverage import ONE_SAMPLE, in_lean
from statclaim.language.ir import OneArmModelIR, OneSampleAnalysisIR
from statclaim.language_syntax import Span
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


# Its public fields, in the order of its canonical record.
FIELDS: dict[str, FieldSpec] = {
    "model": FieldSpec(OneArmModelIR),
    "null_rate": FieldSpec(Fraction),
    "alpha": FieldSpec(Fraction),
}


def build(arguments: dict[str, LocatedValue], span: Span) -> OneSampleAnalysisIR:
    rate = arguments["null_rate"]
    if not 0 < rate.value < 1:
        fail("domain", "null_rate must lie strictly between 0 and 1.", rate.span)
    return OneSampleAnalysisIR(arguments["model"].value, rate.value, arguments["alpha"].value)


# Its constructors, by the module that offers them: see statclaim.proved.
CONSTRUCTORS: dict[str, tuple[Constructor, ...]] = {
    "tests.binomial": (
        _constructor(
            "binomial_test",
            (("model", OneArmModelIR), ("null_rate", "number"), ("alpha", "level")),
            "OneSampleAnalysis",
            build,
            documentation="One-sided exact binomial test. Null: response rate <= "
            "null_rate. Rejects at the smallest response count whose upper tail "
            "probability at null_rate is at most alpha.",
            lean=in_lean("analysis", ONE_SAMPLE),
        ),
    ),
}

CUTOFF_FIELD = False


def reading(test) -> str:
    return (
        f"Exact binomial test that the response rate exceeds {test.null_rate}, "
        f"at level {level(test.alpha)}, with {test.model.n} participants"
    )


def lean(label: str, record: dict) -> str:
    from statclaim.lean_translation import data

    return data.one_arm(label, record, cutoff=CUTOFF_FIELD)
