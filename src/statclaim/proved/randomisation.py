"""The randomisation test of the sharp null."""

from fractions import Fraction

from statclaim.language.analyses import TYPE_I, _observational_refused
from statclaim.language.core import Constructor, FieldSpec, LocatedValue, _constructor, fail
from statclaim.language.coverage import RANDOMISATION, in_lean
from statclaim.language.designs import _fitting
from statclaim.language.ir import NullIR, PlanIR, RandomisationAnalysisIR, SharpNullIR
from statclaim.language_contracts import HypothesisContract
from statclaim.language_syntax import Span
from statclaim.methods.core import Guarantee
from statclaim.proved.core import ProvedMethod, level
from statclaim.randomisation import MAX_DRAWS, MAX_UNITS, count_splits, splits_needed
from statclaim.report import randomisation_report, run_randomisation

METHOD = ProvedMethod(
    "randomisation",
    "randomisation",
    "Randomisation",
    "Randomisation",
    "RandomisationAnalysisIR",
    data="StatClaim.Semantics.Randomised",
    contracts={"": "tests.randomisation/randomisation_test"},
    family="randomisation",
    sampling=(
        "the randomisation test counts the splits of a fixed set of units. Data-dependent "
        "stopping changes which units are analysed and needs a design with its own guarantee. "
        "This is not evidence of inflated error."
    ),
    objects={
        "RandomisationAnalysis": (
            "Core statistical objects",
            "Design, sharp null and alpha for a randomisation test; its level is proved in Lean.",
        ),
    },
    modules={
        "tests.randomisation": (
            "Analyses and claims",
            (
                "Randomisation test of the sharp null that treatment changes no participant's "
                "outcome, for any two-arm model. Its level follows from the complete, "
                "stratified or blocked randomisation declared on the assignment; Lean proves "
                "it for every statistic fixed in advance. With clusters randomised, the test "
                "permutes clusters. Up to 10,000 randomised units and 1,000 strata or blocks."
            ),
        ),
    },
)


RANDOMISATION_CONTRACT = HypothesisContract(
    ("no_effect",),
    "treatment changes no participant's outcome (the sharp null)",
    "The randomisation test supports only the sharp null no_effect(model=...). It does not "
    "test equal means or proportions: when effects differ between participants, its error "
    "under those nulls is not guaranteed. Keep your null if it states your question, and "
    "choose a test that supports it.",
)


# Its public fields, in the order of its canonical record.
FIELDS: dict[str, FieldSpec] = {
    "design": FieldSpec(PlanIR, attribute="plan"),
    "null": FieldSpec(SharpNullIR, attribute="hypothesis"),
    "alpha": FieldSpec(Fraction, description="Exact declared significance level."),
    "draws": FieldSpec(int, optional=True, description="Random draws, if Monte Carlo."),
    "guarantee": FieldSpec(Guarantee, description="The error-rate statement Lean proves."),
}


def build(arguments: dict[str, LocatedValue], span: Span) -> RandomisationAnalysisIR:
    design, alpha = arguments["design"], arguments["alpha"]
    _observational_refused(design, "randomisation_test")
    assignment = design.value.model.assignment
    unit, units, treated = assignment.randomised_units
    if assignment.randomisation is None:
        constructor = "cluster_assignment" if assignment.clustered else "assignment"
        fail(
            "undeclared_randomisation",
            "randomisation_test needs the assignment to say how it was randomised: its level "
            "follows from the randomisation alone. If every split of the "
            f"{units} {unit}s into arms of these sizes was equally likely, declare "
            f'randomisation="complete" in {constructor}(...); for strata or blocks, declare '
            'randomisation="stratified" with strata=[...] or "blocked" with block_size=...',
            design.span,
        )
    if assignment.population == "per_protocol":
        model = design.value.model
        others = "fisher" if model.outcome == "binary" else next(iter(_fitting(model)), "")
        fail(
            "population_mismatch",
            "randomisation_test needs every randomised unit analysed, in the arm it was "
            "assigned to: its level comes from how exactly those units were randomised. The "
            'assignment declares population="per_protocol", which leaves out units excluded '
            "after randomisation, so the units analysed were not randomised as a set. Analyse "
            'everyone randomised and declare population="randomised"'
            + (
                f"; for a per-protocol analysis, use another test, such as {others}, whose "
                "claim says it covers the per-protocol population only."
                if others
                else "."
            ),
            design.span,
        )
    if units > MAX_UNITS:
        fail(
            "domain",
            f"randomisation_test supports up to {MAX_UNITS} randomised units; this design has "
            f"{units}.",
            design.span,
        )
    if alpha.value == 0:
        fail("domain", "alpha must be positive for this test.", alpha.span)
    drawn = arguments.get("draws")
    draws = drawn.value if drawn is not None else None
    if draws is not None:
        assert drawn is not None  # draws is None without it
        if not 1 <= draws <= MAX_DRAWS:
            fail("domain", f"draws must be a whole number from 1 to {MAX_DRAWS}.", drawn.span)
        if Fraction(1, draws + 1) > alpha.value:
            fail(
                "never_rejects",
                f"With {draws} drawn assignments, no Monte Carlo p-value is below "
                f"1/{draws + 1}, which is above the level {alpha.value}. The test can never "
                f"reject. Draw at least {splits_needed(alpha.value) - 1}.",
                drawn.span,
            )
        return RandomisationAnalysisIR(design.value, arguments["null"].value, alpha.value, draws)
    splits = count_splits(assignment.groups)
    if Fraction(1, splits) > alpha.value:
        grouped = assignment.randomisation != "complete"
        layout = f", in {len(assignment.groups)} strata or blocks" if grouped else ""
        fail(
            "never_rejects",
            f"With {units} {unit}s, {treated} treated{layout}, there are {splits} equally likely "
            f"splits, so no p-value is below 1/{splits}, which is above the level "
            f"{alpha.value}. The test can never reject. It needs at least "
            f"{splits_needed(alpha.value)} splits: randomise more {unit}s, use fewer strata or "
            "larger blocks, or use a larger level.",
            design.span,
        )
    return RandomisationAnalysisIR(design.value, arguments["null"].value, alpha.value)


# Its constructors, by the module that offers them: see statclaim.proved.
CONSTRUCTORS: dict[str, tuple[Constructor, ...]] = {
    "tests.randomisation": (
        _constructor(
            "randomisation_test",
            (
                ("design", PlanIR),
                ("null", NullIR),
                ("alpha", "level"),
                ("draws", "integer", True),
            ),
            "RandomisationAnalysis",
            build,
            hypothesis_contract=RANDOMISATION_CONTRACT,
            documentation="Randomisation test of the sharp null. Its level follows "
            "from the randomisation declared on the assignment, and Lean proves it "
            "for every test statistic fixed in advance; no distribution is assumed. "
            "With cluster_assignment the clusters are randomised, so the test "
            "permutes clusters. Without draws the p-value counts every possible "
            "assignment; with draws=B it compares the observed assignment with B "
            "drawn at random, which Lean also proves. " + RANDOMISATION_CONTRACT.guidance,
            lean=in_lean("analysis", RANDOMISATION),
        ),
        TYPE_I,
    ),
}


def describe(test, request) -> dict:
    return randomisation_report(test.lower(), stopping=test.plan.stopping)


def run(test, request, options: dict) -> dict:
    return run_randomisation(test.lower(), stopping=test.plan.stopping, **options)


def reading(test) -> str:
    return f"Randomisation test of {test.hypothesis.statement}, at level {level(test.alpha)}"


def exact_member(record: dict) -> bool:
    return True


def lean(label: str, record: dict) -> str:
    from statclaim.lean_translation import data

    record = data.fields(record, data.ANALYSIS, "A randomisation test", {"draws"})
    stated_null = data.fields(record["null"], {"predicate", "model"}, "A sharp null")
    if stated_null["predicate"] != "no_effect":
        raise data.Outside("A randomisation test requires a sharp null.")
    draws = f"(some {data.count(record['draws'], 'A draw count')})" if "draws" in record else "none"
    return data.lean_test(
        label,
        METHOD.key,
        data.design(record["design"]),
        data.model(stated_null["model"]),
        data.level(record["alpha"]),
        draws,
    )
