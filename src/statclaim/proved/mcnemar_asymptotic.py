"""McNemar's test without continuity correction, at a squared cutoff."""

from dataclasses import dataclass
from fractions import Fraction

from statclaim.asymptotic import mcnemar_certificate, mcnemar_witness
from statclaim.language.analyses import _positive_cutoff, _simple_binary
from statclaim.language.core import Constructor, FieldSpec, LocatedValue, _constructor
from statclaim.language.coverage import in_lean
from statclaim.language.ir import AssociationNullIR, LevelTestIR, PlanIR
from statclaim.language_syntax import Span
from statclaim.matched import matched_assumptions
from statclaim.proved.core import Premise, ProvedMethod, Rule, level
from statclaim.proved.mcnemar import build as exact_mcnemar
from statclaim.report import certified, planning_report, unmet

METHOD = ProvedMethod(
    "mcnemar_asymptotic",
    "mcnemarAsymptotic",
    "McNemarAsymptotic",
    "McNemarAsymptotic",
    "AsymptoticMcNemarAnalysisIR",
    member=True,
    contracts={"": "tests.association/mcnemar_asymptotic"},
    family="matched",
    premises=(
        Premise(
            "mcnemar-cutoff", (("squared_cutoff", "squared_cutoff"),), (("squared_cutoff", ">", 0),)
        ),
    ),
    rules={
        "mcnemar-cutoff": Rule(
            "The squared chi-square cutoff is positive.",
            "{subject}: the squared cutoff is {squared_cutoff}.",
        ),
    },
    sampling=(
        "McNemar's test assumes the number of pairs was fixed in advance. Data-dependent "
        "stopping needs a design with its own guarantee. This is not evidence of inflated "
        "error."
    ),
    objects={
        "AsymptoticMcNemarAnalysis": (
            "Core statistical objects",
            (
                "Matched design, no-association null, squared cutoff and requested Type I "
                "error ceiling."
            ),
        ),
    },
)


@dataclass(frozen=True)
class AsymptoticMcNemarAnalysisIR(LevelTestIR):
    plan: PlanIR
    hypothesis: AssociationNullIR
    alpha: Fraction
    squared_cutoff: Fraction

    test = "mcnemar_asymptotic"


# Its public fields, in the order of its canonical record.
FIELDS: dict[str, FieldSpec] = {
    "design": FieldSpec(PlanIR, attribute="plan"),
    "null": FieldSpec(AssociationNullIR, attribute="hypothesis"),
    "alpha": FieldSpec(Fraction, description="Requested finite-sample error ceiling."),
    "squared_cutoff": FieldSpec(Fraction, description="Squared critical value."),
}


def build(arguments: dict[str, LocatedValue], span: Span) -> AsymptoticMcNemarAnalysisIR:
    matched = exact_mcnemar(arguments, span)
    _simple_binary(arguments["design"], "mcnemar_asymptotic")
    cutoff = _positive_cutoff(arguments["squared_cutoff"])
    return AsymptoticMcNemarAnalysisIR(matched.plan, matched.hypothesis, matched.alpha, cutoff)


# Its constructors, by the module that offers them: see statclaim.proved.
CONSTRUCTORS: dict[str, tuple[Constructor, ...]] = {
    "tests.association": (
        _constructor(
            "mcnemar_asymptotic",
            (
                ("design", PlanIR),
                ("null", AssociationNullIR),
                ("squared_cutoff", "number"),
                ("alpha", "level"),
            ),
            "AsymptoticMcNemarAnalysis",
            build,
            documentation="McNemar's two-sided chi-square test without continuity "
            "correction. Its finite-sample Type I error is checked over all "
            "discordance probabilities in the fixed matched-pairs design.",
            lean=in_lean("analysis", "Modules/McNemarAsymptotic"),
        ),
    ),
}


def report(n: int, cutoff: Fraction, alpha: Fraction) -> dict:
    return planning_report(
        "design",
        f"Uncorrected two-sided McNemar test with {n} matched pairs and squared cutoff "
        f"{cutoff} has Type I error at most {alpha} for every discordance probability.",
        list(matched_assumptions()),
    )


def describe(test, request) -> dict:
    return report(test.plan.model.pairs, test.squared_cutoff, test.alpha)


def run(test, request, options: dict) -> dict:
    result = certified(describe(test, request))
    pairs = test.plan.model.pairs
    if (
        result.get("verification", {}).get("stage") == "proof"
        and mcnemar_certificate(pairs, test.squared_cutoff, test.alpha) is None
    ):
        return unmet(
            result,
            "typeI_target",
            "mcnemar_bound_unproved",
            f"The interval check did not establish the requested ceiling {test.alpha}.",
        )
    return result


def reading(test) -> str:
    study = test.plan.model
    return (
        f"Uncorrected McNemar test of association between {study.exposure} and "
        f"{study.outcome} within pairs, with squared cutoff {test.squared_cutoff} and claimed "
        f"Type I error at most {level(test.alpha)}"
    )


def parameters(record: dict) -> tuple[int, Fraction, Fraction]:
    pairs = record["design"]["model"]["pairs"]
    return pairs, Fraction(record["squared_cutoff"]), Fraction(record["alpha"])


def exact_member(record: dict) -> bool:
    return True


def lean(label: str, record: dict) -> str:
    from statclaim.lean_translation import data

    parts, _ = data.study_parts(record, {"squared_cutoff"})
    return data.lean_test(
        label, METHOD.key, *parts, data.exact(record["squared_cutoff"], "A squared cutoff")
    )


def hint(record: dict) -> str | None:
    from statclaim.lean_translation import data

    return str(list(mcnemar_certificate(*parameters(record)) or ())) if data.fixed(record) else None


def counterexample(record: dict) -> tuple[Fraction, Fraction] | None:
    return mcnemar_witness(*parameters(record))


def witness_at(p: str, record: dict) -> str:
    return f"discordance probability q = {p}"
