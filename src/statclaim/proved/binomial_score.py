"""The two-sided one-sample score test of one response rate."""

from dataclasses import dataclass
from fractions import Fraction

from statclaim.asymptotic import one_sample_score_probability
from statclaim.language.core import Constructor, FieldSpec, LocatedValue, _constructor, fail
from statclaim.language.coverage import in_lean
from statclaim.language.ir import OneArmModelIR, OneRateTestIR
from statclaim.language_syntax import Span
from statclaim.proved.binomial_exact_one_sided import build as one_sided
from statclaim.proved.core import Premise, ProvedMethod, Rule, level
from statclaim.report import certified, planning_report

ONE_SAMPLE_Z = "StatClaim.Methods.OneSampleZ.Data"
CUTOFF = Premise(
    "one-sample-score-cutoff",
    (("squared_cutoff", "squared_cutoff"),),
    (("squared_cutoff", ">", 0),),
)
CUTOFF_RULE = Rule(
    "The squared normal critical value is positive.",
    "{subject}: the squared cutoff is {squared_cutoff}.",
)

METHOD = ProvedMethod(
    "binomial_score_test",
    "binomialScore",
    "BinomialScore",
    "OneSampleZ",
    "OneSampleScoreAnalysisIR",
    data=ONE_SAMPLE_Z,
    contracts={"": "tests.binomial/binomial_score_test"},
    family="one_arm",
    premises=(CUTOFF,),
    rules={"one-sample-score-cutoff": CUTOFF_RULE},
    objects={
        "OneSampleScoreAnalysis": (
            "Core statistical objects",
            (
                "A fixed one-arm sample, point null, squared cutoff and requested Type I "
                "error ceiling."
            ),
        ),
    },
)


@dataclass(frozen=True)
class OneSampleScoreAnalysisIR(OneRateTestIR):
    test = "binomial_score_test"

    squared_cutoff: Fraction


# Its public fields, in the order of its canonical record.
FIELDS: dict[str, FieldSpec] = {
    "model": FieldSpec(OneArmModelIR),
    "null_rate": FieldSpec(Fraction),
    "alpha": FieldSpec(Fraction, description="Requested finite-sample error ceiling."),
    "squared_cutoff": FieldSpec(Fraction, description="Squared critical value."),
}


def build(arguments: dict[str, LocatedValue], span: Span) -> OneSampleScoreAnalysisIR:
    test = one_sided(arguments, span)
    cutoff = arguments["squared_cutoff"]
    if cutoff.value <= 0:
        fail("domain", "squared_cutoff must be strictly positive.", cutoff.span)
    return OneSampleScoreAnalysisIR(test.model, test.null_rate, test.alpha, cutoff.value)


# Its constructors, by the module that offers them: see statclaim.proved.
CONSTRUCTORS: dict[str, tuple[Constructor, ...]] = {
    "tests.binomial": (
        _constructor(
            "binomial_score_test",
            (
                ("model", OneArmModelIR),
                ("null_rate", "number"),
                ("squared_cutoff", "number"),
                ("alpha", "level"),
            ),
            "OneSampleScoreAnalysis",
            build,
            documentation="Two-sided one-sample score rule for a binomial response "
            "rate equal to null_rate. Lean checks the exact rejection probability "
            "at that rate against the requested finite-sample ceiling.",
            lean=in_lean("analysis", "Modules/OneSampleScore"),
        ),
    ),
}

CUTOFF_FIELD, ESTIMATED, RULE = True, False, "score"


def report(
    n: int, rate: Fraction, cutoff: Fraction, alpha: Fraction, *, estimated: bool = False
) -> dict:
    rule = "Wald" if estimated else "score"
    return planning_report(
        "design",
        f"Two-sided binomial {rule} test with {n} responses and squared cutoff {cutoff} "
        f"has Type I error at most {alpha} when the response probability is {rate}.",
        [
            "Responses are independent with one common response rate.",
            "The sample size, null rate and level were fixed before outcomes were observed.",
        ],
    )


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
