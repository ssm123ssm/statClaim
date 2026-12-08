"""The two-stage test of one response rate, with an interim stop."""

from fractions import Fraction

from statclaim.language.core import Constructor, FieldSpec, LocatedValue, _constructor
from statclaim.language.coverage import TWO_STAGE, in_lean
from statclaim.language.ir import RuleIR, TwoStageAnalysisIR, TwoStageModelIR
from statclaim.language.points import _probability
from statclaim.language_syntax import Span
from statclaim.proved.core import ProvedMethod

METHOD = ProvedMethod(
    "two_stage",
    "twoStage",
    "TwoStage",
    "TwoStage",
    "TwoStageAnalysisIR",
    contracts={"": "designs.two_stage/two_stage_test"},
    family="two_stage",
    objects={
        "TwoStageAnalysis": (
            "Adaptive design objects",
            "Complete policy: stages, rule and the null response rate.",
        ),
    },
)


# Its public fields, in the order of its canonical record.
FIELDS: dict[str, FieldSpec] = {
    "design": FieldSpec(TwoStageModelIR),
    "rule": FieldSpec(RuleIR),
    "null_rate": FieldSpec(Fraction),
}


def build(arguments: dict[str, LocatedValue], span: Span) -> TwoStageAnalysisIR:
    return TwoStageAnalysisIR(
        arguments["design"].value,
        arguments["rule"].value,
        _probability(arguments["null_rate"], "null_rate"),
    )


# Its constructors, by the module that offers them: see statclaim.proved.
CONSTRUCTORS: dict[str, tuple[Constructor, ...]] = {
    "designs.two_stage": (
        _constructor(
            "two_stage_test",
            (("design", TwoStageModelIR), ("rule", RuleIR), ("null_rate", "number")),
            "TwoStageAnalysis",
            build,
            documentation="The complete policy: stages, interim stop, final decision "
            "and the null response rate it tests.",
            lean=in_lean("analysis", TWO_STAGE),
        ),
    ),
}


def reading(test) -> str:
    return f"Two-stage test of a response rate above {test.null_rate}"


def lean(label: str, record: dict) -> str:
    from statclaim.lean_translation import data

    record = data.fields(record, {"test", "design", "rule", "null_rate"}, "A two-stage analysis")
    stages = data.fields(record["design"], {"module", "n_stage1", "n_stage2"}, "Stage sizes")
    if stages["module"] != "two_stage_binomial":
        raise data.Outside("A two-stage analysis requires a two-stage binomial model.")
    first = data.count(stages["n_stage1"], "A stage size")
    second = data.count(stages["n_stage2"], "A stage size")
    rule, rate = data.stage_rule(record["rule"]), data.probability(record["null_rate"])
    return data.lean_test(label, METHOD.key, f"⟨{first}, {second}⟩", rule, rate)
