"""The two-stage test of one response rate, with an interim stop."""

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
