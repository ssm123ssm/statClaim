"""The two-sided one-sample Wald test of one response rate."""

from dataclasses import dataclass
from fractions import Fraction

from statclaim.asymptotic import one_sample_score_probability
from statclaim.language.core import Constructor, FieldSpec, LocatedValue, _constructor
from statclaim.language.coverage import in_lean
from statclaim.language.ir import OneArmModelIR
from statclaim.language_syntax import Span
from statclaim.proved.binomial_score import (
    CUTOFF,
    CUTOFF_RULE,
    ONE_SAMPLE_Z,
    OneSampleScoreAnalysisIR,
    report,
)
from statclaim.proved.binomial_score import build as score_test
from statclaim.proved.core import ProvedMethod, level
from statclaim.report import certified

METHOD = ProvedMethod(
    "binomial_wald_test",
    "binomialWald",
    "BinomialWald",
    "OneSampleZ",
    "OneSampleWaldAnalysisIR",
    data=ONE_SAMPLE_Z,
    contracts={"": "tests.binomial/binomial_wald_test"},
    family="one_arm",
    premises=(CUTOFF,),
    rules={"one-sample-score-cutoff": CUTOFF_RULE},
    objects={
        "OneSampleWaldAnalysis": (
            "Core statistical objects",
            "A fixed one-arm sample, Wald cutoff, point null and requested Type I error ceiling.",
        ),
    },
)


@dataclass(frozen=True)
class OneSampleWaldAnalysisIR(OneSampleScoreAnalysisIR):
    test = "binomial_wald_test"


# Its public fields, in the order of its canonical record.
FIELDS: dict[str, FieldSpec] = {
    "model": FieldSpec(OneArmModelIR),
    "null_rate": FieldSpec(Fraction),
    "alpha": FieldSpec(Fraction, description="Requested finite-sample error ceiling."),
    "squared_cutoff": FieldSpec(Fraction, description="Squared critical value."),
}


def build(arguments: dict[str, LocatedValue], span: Span) -> OneSampleWaldAnalysisIR:
    score = score_test(arguments, span)
    return OneSampleWaldAnalysisIR(score.model, score.null_rate, score.alpha, score.squared_cutoff)


# Its constructors, by the module that offers them: see statclaim.proved.
CONSTRUCTORS: dict[str, tuple[Constructor, ...]] = {
    "tests.binomial": (
        _constructor(
            "binomial_wald_test",
            (
                ("model", OneArmModelIR),
                ("null_rate", "number"),
                ("squared_cutoff", "number"),
                ("alpha", "level"),
            ),
            "OneSampleWaldAnalysis",
            build,
            documentation="Two-sided one-sample Wald rule for a binomial response "
            "rate equal to null_rate. The variance uses the observed proportion. "
            "Lean checks the exact rejection probability at the null rate.",
            lean=in_lean("analysis", "Modules/OneSampleScore"),
        ),
    ),
}

CUTOFF_FIELD, ESTIMATED, RULE = True, True, "Wald"


def describe(test, request) -> dict:
    return report(
        test.model.n, test.null_rate, test.squared_cutoff, test.alpha, estimated=ESTIMATED
    )


def run(test, request, options: dict) -> dict:
    return certified(describe(test, request))


def reading(test) -> str:
    return (
        f"Two-sided {RULE} test of response rate {test.null_rate}, with squared "
        f"cutoff {test.squared_cutoff} and claimed Type I error at most {level(test.alpha)}"
    )


def lean(label: str, record: dict) -> str:
    from statclaim.lean_translation import data

    return data.one_arm(label, record, cutoff=CUTOFF_FIELD)


def counterexample(record: dict) -> tuple[Fraction, Fraction] | None:
    reference = Fraction(record["null_rate"])
    cutoff = Fraction(record["squared_cutoff"])
    risk = one_sample_score_probability(
        record["model"]["n"], reference, cutoff, estimated=ESTIMATED
    )
    return (reference, risk) if risk > Fraction(record["alpha"]) else None


def witness_at(p: str, record: dict) -> str:
    return f"null response rate p = {p}"
