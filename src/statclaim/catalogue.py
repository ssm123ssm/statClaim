"""Classified public inventory; signatures and fields come from live registries."""

from statclaim.language import DECLARED_MODULE_SUMMARY, MODULES, OPERATIONS, ValueType
from statclaim.language_fields import SCHEMAS
from statclaim.methods import ASSUMPTIONS, METHOD_MODULES, METHODS, OUTCOMES, POWER_FORMULAS
from statclaim.methods.core import ASSUMPTION_KINDS, CHECKS, GRADES, SCOPES, SOURCES
from statclaim.methods.observational import MODULE_SUMMARIES as OBSERVATIONAL_SUMMARIES
from statclaim.reference import (
    DIAGNOSTICS,
    ENUMERATIONS,
    GRAMMAR,
    LIMITS,
    PARAMETER_CHOICES,
    PROGRAM_STATUSES,
    RESULT_STATUSES,
    VALUE_TYPES,
)

MODULE_CLASSES = {
    "models.two_arm_binomial": (
        "Models and hypotheses",
        "Two independent binomial arms, in one call or from an assignment and an outcome; "
        "equality, difference and inequality nulls; observations and the Type I and result "
        "claims shared by two-arm analyses.",
    ),
    "sampling": (
        "Study designs",
        "Fixed sampling is supported. Adaptive sampling is descriptive; its current "
        "Type I error requirement remains unresolved.",
    ),
    "tests.fisher": (
        "Analyses and claims",
        "Two-sided Fisher analysis for the equality null and one-sided analysis for "
        '"treatment no better than control", with Lean-backed result and Type I claims '
        "under fixed sampling.",
    ),
    "tests.wald": (
        "Analyses and claims",
        "Two-sided unpooled Wald rule for equal proportions and fixed binomial arms. "
        "Lean checks a uniform finite-sample Type I error ceiling for the specified cutoff.",
    ),
    "tests.score": (
        "Analyses and claims",
        "Two-sided pooled score test for equal binomial proportions and balanced fixed arms. "
        "Lean checks a finite-sample Type I error ceiling or an exact counterexample.",
    ),
    "tests.likelihood_ratio": (
        "Analyses and claims",
        "Binomial likelihood-ratio test of equal proportions. Lean checks the exact rule "
        "at a rational likelihood-ratio cutoff over every common probability.",
    ),
    "tests.pearson": (
        "Analyses and claims",
        "Pearson's two-by-two chi-square rule for independent fixed binomial arms, "
        "with optional Yates correction. Lean checks a finite-sample Type I claim.",
    ),
    "tests.farrington_manning": (
        "Analyses and claims",
        "One-sided Farrington–Manning score test of binomial noninferiority at a negative "
        "risk-difference margin. Lean checks a uniform Type I error ceiling or a null witness.",
    ),
    "tests.randomisation": (
        "Analyses and claims",
        "Randomisation test of the sharp null that treatment changes no participant's "
        "outcome, for any two-arm model. Its level follows from the complete, stratified or "
        "blocked randomisation declared on the assignment; Lean proves it for every statistic "
        "fixed in advance. With clusters randomised, the test permutes clusters. Up to 10,000 "
        "randomised units and 1,000 strata or blocks.",
    ),
    "models.observational": (
        "Observational studies",
        "Cross-sectional, cohort, person-time cohort, case-control and 1:1 matched "
        "case-control studies, whose exposure was not assigned. Each says what its sampling "
        "fixed: only the total, the exposed and unexposed groups, the numbers of cases and "
        "controls, the pairs, or nothing but person-time. The null of no association, and "
        "observed tables, pairs and events.",
    ),
    "tests.association": (
        "Observational studies",
        "Fisher's exact test of no association in an observational 2x2 study, proved in Lean "
        "for every design: with the group sizes fixed, and with only the total fixed, by "
        "averaging over the number exposed. McNemar's exact test for matched pairs, proved "
        "given the discordant pairs and on average. The exact test of equal incidence rates "
        "for any person-time, proved given the total events and on average. Checked p-values "
        "for observed data. A bound concerns association, not an effect of the exposure.",
    ),
    "estimation.observational": (
        "Observational studies",
        "Prevalence (cross-sectional) and cumulative incidence (cohort) with exact intervals; "
        "the incidence rate ratio of a person-time cohort; the conditional odds ratio of "
        "matched pairs. "
        "Intervals for the odds ratio (any design), the risk ratio and difference (cohort) "
        "and the prevalence ratio and difference (cross-sectional) from an observed table. "
        "Each comes from exact intervals for the two groups' probabilities, with joint "
        "coverage proved in Lean; valid for every pair of probabilities, and conservative. "
        "A design refuses what it cannot estimate.",
    ),
    "tests.difference": (
        "Analyses and claims",
        "Exact test of p_treatment - p_control <= margin, for non-inferiority (negative "
        "margin) or superiority (zero). Its error bound covers the whole null. Up to 120 "
        "participants per arm.",
    ),
    "multiplicity.bonferroni": (
        "Multiplicity and composition",
        "Bonferroni for two to twenty endpoints; dependence between them is unrestricted. "
        "A family of two-sided Fisher analyses is proved outright. Any other family, "
        "with one-sided, margin or cited tests, is conditional: Lean checks the combination "
        "and the members are assumed.",
    ),
    "multiplicity.graphical": (
        "Multiplicity and composition",
        "A graphical procedure: each test starts with a share of the level and passes it on "
        "after a rejection. The contract checks the shares and transitions. The procedure's "
        "guarantee is cited, not checked by Lean.",
    ),
    "multiplicity.fixed_sequence": (
        "Multiplicity and composition",
        "Hierarchical testing in a fixed order, each test at the full level and only after "
        "every earlier test rejected. Lean checks the combination; the tests' own bounds "
        "are assumed.",
    ),
    "planning": (
        "Study planning",
        "Exact power at a planning point, target checks and a bounded sample-size search "
        "with equal or unequal allocation for the fixed Fisher analysis, for Fisher's test "
        "of association in every observational design, for McNemar's test and for the rate "
        "test given its events. "
        "Targets also apply to one-sample tests and two-stage designs. "
        "A size can be certified as sufficient or as the smallest in the declared range. "
        "Cited tests get approximate power from a normal formula, or the noncentral t for "
        "tests of cluster summaries, by calculation only.",
    ),
    "estimation": (
        "Analyses and claims",
        "Confidence interval for a difference of two proportions, from an exact interval "
        "per arm. Valid for every pair of rates; conservative.",
    ),
    "tests.binomial": (
        "Analyses and claims",
        "One-sided exact binomial test for a single arm. Type I error is checked for every "
        "rate at or below the null rate; power and sample size use the planning module. "
        "Observed counts give a Lean-checked p-value and decision, and an exact "
        "confidence interval with checked coverage.",
    ),
    "designs.group_sequential": (
        "Adaptive designs",
        "One test repeated at several looks, stopping at the first rejection. alpha_spending "
        "splits the level across the looks, and Lean checks that the split gives the overall "
        "bound; it ignores the correlation between looks. group_sequential uses it: each "
        "look's level is at most the nominal level an O'Brien-Fleming or Pocock spending "
        "function gives it, a cited rule. Each look's own bound is assumed.",
    ),
    "designs.adaptive": (
        "Adaptive designs",
        "Student's t-test whose size per arm is re-estimated at an interim look from the "
        "blinded variance. Its Type I error is not proved; simulate(...) judges it at the "
        "target's null scenarios.",
    ),
    "designs.two_stage": (
        "Adaptive designs",
        "Single-arm two-stage binomial policy with an interim stop, using count thresholds "
        "or Beta-posterior thresholds. Type I error and power are checked for the complete "
        "policy; the error bound covers every rate at or below the null rate. "
        "Designs can be proposed or found by an optimal or minimax search. "
        "Observed counts give a checked decision.",
    ),
}
# Cited method modules describe themselves; adding one needs no edit here.
MODULE_CLASSES.update({group.name: ("Cited analyses", group.summary) for group in METHOD_MODULES})
MODULE_CLASSES.update(
    {
        outcome.module: ("Models and hypotheses", f"{outcome.summary} Fixes no distribution.")
        for outcome in OUTCOMES.values()
        if not outcome.builtin
    }
)
MODULE_CLASSES["tests.declared"] = ("Declared analyses", DECLARED_MODULE_SUMMARY)
MODULE_CLASSES.update(
    {name: ("Cited analyses", summary) for name, summary in OBSERVATIONAL_SUMMARIES.items()}
)
OBJECT_CLASSES = {
    "Guarantee": (
        "Claims and results",
        "An error-rate statement: quantity, relation, bound, null and scope.",
    ),
    "Assignment": (
        "Core statistical objects",
        "How participants reach the two arms: the arm sizes, clusters and, when declared, "
        "the randomisation. Shared by outcomes on the same participants.",
    ),
    "Outcome": (
        "Core statistical objects",
        "What is measured on each participant: its kind and which direction is better.",
    ),
    "Model": (
        "Core statistical objects",
        "Two binomial arms: an assignment and a binary outcome.",
    ),
    "StudyDesign": ("Core statistical objects", "Model with a stopping rule."),
    "Hypothesis": ("Core statistical objects", "A null restriction, not an assertion of truth."),
    "Analysis": ("Core statistical objects", "Design, compatible null and exact alpha."),
    "WaldAnalysis": (
        "Core statistical objects",
        "Design, equality null, squared Wald critical value and requested "
        "finite-sample error ceiling.",
    ),
    "ScoreAnalysis": (
        "Core statistical objects",
        "Design, equality null, squared score critical value and requested "
        "finite-sample error ceiling.",
    ),
    "AsymptoticMcNemarAnalysis": (
        "Core statistical objects",
        "Matched design, no-association null, squared cutoff and requested Type I error ceiling.",
    ),
    "LikelihoodRatioAnalysis": (
        "Core statistical objects",
        "Independent binomial arms, equality null, likelihood-ratio cutoff and Type I ceiling.",
    ),
    "PearsonAnalysis": (
        "Core statistical objects",
        "Fixed binomial arms, equality null, squared cutoff, choice of continuity "
        "correction and requested Type I error ceiling.",
    ),
    "FarringtonManningAnalysis": (
        "Core statistical objects",
        "Independent binomial arms, negative noninferiority margin, squared cutoff and "
        "requested Type I error ceiling.",
    ),
    "OutcomeModel": (
        "Core statistical objects",
        "Two arms: an assignment and a continuous, survival or other registered outcome.",
    ),
    "OutcomeNull": ("Core statistical objects", "A null restriction for such a model."),
    "Stratum": (
        "Core statistical objects",
        "One stratum of a stratified or blocked assignment: randomised units per arm.",
    ),
    "SharpNull": (
        "Core statistical objects",
        "The sharp null: treatment changes no participant's outcome. Not a null about means.",
    ),
    "RandomisationAnalysis": (
        "Core statistical objects",
        "Design, sharp null and alpha for a randomisation test; its level is proved in Lean.",
    ),
    "CitedAnalysis": (
        "Core statistical objects",
        "Design, null and alpha for a test whose guarantee is cited, not proved.",
    ),
    "Observation": ("Core statistical objects", "Observed counts tied to an analysis."),
    "Family": ("Core statistical objects", "Analyses, family alpha and declared joint law."),
    "Sequential": (
        "Adaptive design objects",
        "Looks at cumulative sample sizes, each with the level spent there.",
    ),
    "ComposedFamily": (
        "Core statistical objects",
        "A family, sequence or graph of analyses and other combinations; the members are assumed.",
    ),
    "Rates": ("Planning objects", "Planning point for two arms; an input, not a fact."),
    "Rate": ("Planning objects", "Planning point for a single response rate."),
    "MeanDifference": (
        "Planning objects",
        "Planning point for a continuous outcome: a mean difference and an SD.",
    ),
    "HazardRatio": (
        "Planning objects",
        "Planning point for a survival outcome: a hazard ratio and a number of events.",
    ),
    "Correlation": ("Planning objects", "Planning point for two continuous variables."),
    "OutcomeMeans": (
        "Planning objects",
        "Planning point for a measured outcome by a yes-or-no exposure: two means and an SD.",
    ),
    "OddsPerSd": (
        "Planning objects",
        "Planning point for logistic regression on a measured exposure: odds ratio per SD.",
    ),
    "Slope": (
        "Planning objects",
        "Planning point for a linear regression: a slope and two standard deviations.",
    ),
    "ExponentialSurvival": (
        "Planning objects",
        "Planning point for a survival outcome given by times: hazard ratio, median, accrual.",
    ),
    "Risks": (
        "Planning objects",
        "Planning point for a cohort: the risk without and with exposure; an input, not a fact.",
    ),
    "ExposurePrevalence": (
        "Planning objects",
        "Planning point for a case-control study: the share of controls and of cases exposed.",
    ),
    "GroupCandidates": (
        "Planning objects",
        "Cohort or case-control designs searched by the number exposed or of cases.",
    ),
    "OutcomePrevalence": (
        "Planning objects",
        "Planning point for a cross-sectional study: prevalence by exposure, and share exposed.",
    ),
    "TotalCandidates": (
        "Planning objects",
        "Studies that fix only their total, searched by the total; sufficiency only.",
    ),
    "DiscordantPairs": (
        "Planning objects",
        "Planning point for a matched study: the share of discordant pairs and the odds ratio.",
    ),
    "IncidenceRates": (
        "Planning objects",
        "Planning point for a person-time cohort: the rate ratio, person-time and events.",
    ),
    "ClusterCandidates": (
        "Planning objects",
        "Cluster-randomised trials searched by clusters per arm or by cluster size.",
    ),
    "CountCandidates": (
        "Planning objects",
        "Matched studies searched by their pairs, or the rate test by its events.",
    ),
    "SingleProportion": (
        "Planning objects",
        "Planning point for one proportion, such as a prevalence.",
    ),
    "PrecisionTarget": (
        "Planning objects",
        "Required margin of error of an interval, absolute or relative, with an optional "
        "assurance.",
    ),
    "PlannedInterval": (
        "Planning objects",
        "An interval a study plans to report, for a precision target.",
    ),
    "IntervalCandidates": ("Planning objects", "Sizes searched for a planned interval."),
    "PowerTarget": ("Planning objects", "Required power at a point and a Type I bound."),
    "EndpointPoints": (
        "Planning objects",
        "One planning point per member of a family, and the correlation between endpoints.",
    ),
    "NullScenarios": (
        "Planning objects",
        "Points at the null where a simulated Type I error is judged, for a design whose level "
        "is not proved.",
    ),
    "Reestimation": (
        "Adaptive design objects",
        "Student's t-test with its size per arm re-estimated from the blinded interim variance.",
    ),
    "Feasibility": ("Planning objects", "One analysis assessed against one target."),
    "Candidates": ("Planning objects", "Finite equal-arm design space for a search."),
    "Sizing": ("Planning objects", "Candidates searched for a design meeting a target."),
    "OneArmModel": ("Core statistical objects", "One arm with a fixed sample size."),
    "OneSampleAnalysis": (
        "Core statistical objects",
        "One-sided exact binomial test with its null rate and alpha.",
    ),
    "OneSampleTwoSidedAnalysis": (
        "Core statistical objects",
        "A fixed one-arm sample, point null and level for the two-sided exact binomial test.",
    ),
    "OneSampleScoreAnalysis": (
        "Core statistical objects",
        "A fixed one-arm sample, point null, squared cutoff and requested Type I error ceiling.",
    ),
    "OneSampleWaldAnalysis": (
        "Core statistical objects",
        "A fixed one-arm sample, Wald cutoff, point null and requested Type I error ceiling.",
    ),
    "OneSampleObservation": (
        "Core statistical objects",
        "Observed responses for a one-sample test.",
    ),
    "DifferenceInterval": (
        "Core statistical objects",
        "Observed two-arm counts and a confidence level.",
    ),
    "Interval": ("Core statistical objects", "Observed count and confidence level."),
    "OneArmCandidates": ("Planning objects", "Sample sizes searched for a one-sample test."),
    "TwoStageModel": ("Adaptive design objects", "Stage sizes of a single-arm design."),
    "TwoStageObservation": (
        "Adaptive design objects",
        "Observed counts, with stage two only if the study continued.",
    ),
    "TwoStageCandidates": (
        "Planning objects",
        "Two-stage designs searched by an optimal or minimax criterion.",
    ),
    "LookCandidates": (
        "Planning objects",
        "Designs with looks whose look sizes are searched freely, ranked by a minimax or "
        "optimal criterion.",
    ),
    "Prior": ("Adaptive design objects", "Beta prior with positive integer parameters."),
    "Rule": ("Adaptive design objects", "Interim continuation and final decision rule."),
    "TwoStageAnalysis": (
        "Adaptive design objects",
        "Complete policy: stages, rule and the null response rate.",
    ),
    "Claim": (
        "Claims and results",
        "Requested typeI, result, familywise or planning proposition.",
    ),
    "VerificationResult": (
        "Claims and results",
        "Explicit verification outcome; optional evidence.",
    ),
    "CalculationResult": ("Claims and results", "Calculation outcome; no proof evidence."),
    "Evidence": ("Evidence and inspection", "Checked properties, assumptions and certificate."),
    "CertificateReference": ("Evidence and inspection", "Certificate identity, path and hash."),
    "CalculationDetails": ("Evidence and inspection", "Exact p-value, alpha and test details."),
    "PlanningDetails": (
        "Evidence and inspection",
        "Calculated sizes, power and target components; not proof evidence.",
    ),
    "OneSampleDetails": (
        "Evidence and inspection",
        "Calculated critical value, error and power of a one-sample test.",
    ),
    "OneSampleResultDetails": (
        "Evidence and inspection",
        "Exact one-sided p-value, critical value and decision.",
    ),
    "DifferenceDetails": (
        "Evidence and inspection",
        "Estimate and interval for a difference of two proportions.",
    ),
    "MarginDetails": (
        "Evidence and inspection",
        "Thresholds, power and decision of an exact difference test.",
    ),
    "IntervalDetails": (
        "Evidence and inspection",
        "Estimate and exact confidence interval endpoints.",
    ),
    "StageResultDetails": (
        "Evidence and inspection",
        "Decision and error bound for observed two-stage counts.",
    ),
    "PolicyDetails": (
        "Evidence and inspection",
        "Calculated error, power and expected sample size of a two-stage policy.",
    ),
    "CrossSectionalStudy": (
        "Observational studies",
        "A sample from one population with exposure and outcome measured at once; only the "
        "total is fixed.",
    ),
    "CohortStudy": (
        "Observational studies",
        "Participants followed from exposure to outcome, with the groups or only the total fixed.",
    ),
    "CaseControlStudy": (
        "Observational studies",
        "Cases and controls sampled in fixed numbers; estimates odds ratios only.",
    ),
    "AssociationNull": (
        "Observational studies",
        "No association between exposure and outcome: an odds ratio of 1.",
    ),
    "PersonTimeStudy": (
        "Observational studies",
        "A cohort followed over person-time; it measures incidence rates.",
    ),
    "RateAnalysis": (
        "Observational studies",
        "The exact test of equal incidence rates, given the total events.",
    ),
    "ObservedEvents": (
        "Observational studies",
        "Events and person-time in the exposed and unexposed groups.",
    ),
    "RateResult": ("Observational studies", "The rate test applied to observed events."),
    "RateRatio": ("Observational studies", "An interval for the incidence rate ratio."),
    "Proportion": (
        "Observational studies",
        "Prevalence or cumulative incidence with its exact interval.",
    ),
    "RateResultDetails": (
        "Evidence and inspection",
        "Exact p-value and decision of the rate test for observed events.",
    ),
    "MatchedStudy": (
        "Observational studies",
        "A 1:1 matched case-control study: pairs of one case and one control.",
    ),
    "MatchedAnalysis": (
        "Observational studies",
        "McNemar's exact test of no association within matched pairs.",
    ),
    "MatchedPairs": (
        "Observational studies",
        "Observed pairs by who was exposed: both, only the case, only the control, neither.",
    ),
    "MatchedResult": ("Observational studies", "McNemar's test applied to observed pairs."),
    "MatchedInterval": (
        "Observational studies",
        "An interval for the conditional odds ratio of a matched study.",
    ),
    "MatchedResultDetails": (
        "Evidence and inspection",
        "Exact p-value and decision of McNemar's test for observed pairs.",
    ),
    "CitedAssociation": (
        "Observational studies",
        "A cited test of no association: regression with covariates, correlation or a survey "
        "analysis.",
    ),
    "AssociationTable": (
        "Observational studies",
        "An observed 2x2 table: exposed and unexposed cases and noncases.",
    ),
    "AssociationResult": (
        "Observational studies",
        "Fisher's test applied to an observed table.",
    ),
    "EffectInterval": (
        "Observational studies",
        "An interval for an effect measure the design can estimate.",
    ),
    "AssociationResultDetails": (
        "Evidence and inspection",
        "Exact p-value and decision of Fisher's test for an observed table.",
    ),
    "EffectIntervalDetails": (
        "Evidence and inspection",
        "An effect measure's interval, estimate and the level used per group.",
    ),
    "AssociationAnalysis": (
        "Observational studies",
        "Fisher's exact test of no association, with an exact alpha.",
    ),
    "AssociationPowerDetails": (
        "Evidence and inspection",
        "Group sizes, the planning point's measures and the exact power of Fisher's test of "
        "association; not proof evidence.",
    ),
    "MatchedPowerDetails": (
        "Evidence and inspection",
        "Pairs, the planning point and the exact power of McNemar's test; not proof evidence.",
    ),
    "RatePowerDetails": (
        "Evidence and inspection",
        "Events, the planning point and the exact power of the rate test; not proof evidence.",
    ),
    "PrecisionDetails": (
        "Evidence and inspection",
        "Margin of error of a planned interval at the expected counts, and its assurance; a "
        "calculation.",
    ),
    "ApproximatePowerDetails": (
        "Evidence and inspection",
        "Approximate power and critical estimate of a cited test; not a bound.",
    ),
    "LooksPowerDetails": (
        "Evidence and inspection",
        "Exact power of Fisher's test at interim looks, the expected size and the exact Type I "
        "at the control rate; a calculation.",
    ),
    "SimulationDetails": (
        "Evidence and inspection",
        "Power and Type I error estimated by simulate(...), with 95% intervals, the number "
        "of runs and the seed. Estimates, not bounds and not evidence.",
    ),
    "Diagnostic": ("Evidence and inspection", "A diagnostic code, severity and message."),
}
CLAIM_TYPES = {"TypeIClaim", "ResultClaim", "FamilywiseClaim", "PlanningClaim", "IntervalClaim"}


def catalogue() -> dict:
    """Fail on unclassified registry changes instead of silently omitting new APIs."""
    if set(MODULES) != set(MODULE_CLASSES):
        raise ValueError("Classify every module in catalogue.MODULE_CLASSES")
    schemas = {ValueType(kind).label: fields for kind, fields in SCHEMAS.items()}
    if set(schemas) != set(OBJECT_CLASSES):
        raise ValueError("Classify every public object in catalogue.OBJECT_CLASSES")
    constructors = [c for m in MODULES.values() for c in m.constructors] + list(OPERATIONS.values())
    if any(c.result not in schemas.keys() | CLAIM_TYPES for c in constructors):
        raise ValueError("Classify every constructor result in the catalogue")
    return {
        "objects": [
            {
                "name": name,
                "classification": group,
                "description": description,
                "fields": {
                    field: ValueType(spec.kind, spec.optional).label
                    for field, spec in schemas[name].items()
                },
            }
            for name, (group, description) in OBJECT_CLASSES.items()
        ],
        "modules": [
            {
                "name": name,
                "classification": MODULE_CLASSES[name][0],
                "support": MODULE_CLASSES[name][1],
                "constructors": [_constructor(c) for c in module.constructors],
            }
            for name, module in MODULES.items()
        ],
        "operations": [_constructor(c) for c in OPERATIONS.values()],
        "grammar": GRAMMAR,
        "value_types": VALUE_TYPES,
        "result_statuses": RESULT_STATUSES,
        "program_statuses": PROGRAM_STATUSES,
        "evidence_grades": {
            key: {
                "meaning": grade.label,
                "sources": list(grade.sources),
                "machine_checked": grade.machine_checked,
            }
            for key, grade in GRADES.items()
        },
        "evidence_sources": SOURCES,
        "machine_checks": CHECKS,
        "scopes": SCOPES,
        "assumption_kinds": ASSUMPTION_KINDS,
        "enumerations": ENUMERATIONS,
        "parameter_choices": PARAMETER_CHOICES,
        "limits": LIMITS,
        "cited_methods": [
            {
                **method.to_dict(),
                "module": method.module,
                "outcome": method.outcome,
                "null": method.null,
                "nulls": list(method.nulls),
                "relation": method.relation,
                "scope": method.scope,
                "assumptions": [item.id for item in method.assumptions],
                "references": list(method.references),
                "minimum_sizes": {
                    "per_arm": method.min_per_arm,
                    "total": method.min_total,
                    "unit": method.unit,
                },
                "power": ", ".join(f.key for f in method.formulas) or None,
            }
            for method in METHODS.values()
        ],
        "power_formulas": [
            {
                **formula.to_dict(),
                "point": formula.point,
                "assumptions": [item.id for item in formula.assumptions],
                "references": list(formula.references),
            }
            for formula in POWER_FORMULAS.values()
        ],
        "assumptions": [item.to_dict() for item in ASSUMPTIONS.values()],
        "diagnostics": {
            code: {"severity": severity, "meaning": meaning}
            for code, (severity, meaning) in DIAGNOSTICS.items()
        },
    }


def _constructor(constructor) -> dict:
    return {
        "name": constructor.name,
        "signature": constructor.signature,
        "typed_signature": "{}({}) -> {}".format(
            constructor.name,
            ", ".join(
                f"{p.name}{'?' if p.optional else ''}: {ValueType(p.kind).label}"
                for p in constructor.parameters
            ),
            constructor.result,
        ),
        "parameters": {p.name: ValueType(p.kind).label for p in constructor.parameters},
        "optional": [p.name for p in constructor.parameters if p.optional],
        "result": constructor.result,
        "description": constructor.documentation,
        "contract": (
            constructor.hypothesis_contract.to_dict() if constructor.hypothesis_contract else None
        ),
        "choices": {
            p.name: list(PARAMETER_CHOICES[p.name])
            for p in constructor.parameters
            if ValueType(p.kind).label == "string" and p.name in PARAMETER_CHOICES
        },
    }


def _table(header: tuple[str, ...], rows) -> list[str]:
    lines = ["| " + " | ".join(header) + " |", "| " + " | ".join("---" for _ in header) + " |"]
    lines += ["| " + " | ".join(str(cell) for cell in row) + " |" for row in rows]
    return [*lines, ""]


def _meanings(title: str, values: dict, name: str = "Value") -> list[str]:
    return [
        f"### {title}",
        "",
        *_table((name, "Meaning"), ((f"`{k}`", v) for k, v in values.items())),
    ]


def render_catalogue() -> str:
    data = catalogue()
    lines = [
        "# Language reference and catalogue",
        "",
        "Generated from the language registries. Update with "
        "`uv run python scripts/update_catalogue.py`; CI checks for drift.",
        "",
        "All APIs are preview APIs. Object availability does not imply a proof adapter. "
        "See [scope](scope.md) for supported guarantees and the "
        "[language guide](stat-language.md) for a walkthrough.",
        "",
        "Contents: [grammar](#grammar), [value types](#value-types), [objects](#objects), "
        "[modules and constructors](#modules), [operations](#built-in-operations), "
        "[statuses and other fixed values](#statuses-and-other-fixed-values), "
        "[cited methods](#cited-methods), [assumptions](#assumptions), [limits](#limits), "
        "[diagnostic codes](#diagnostic-codes).",
        "",
        "## Grammar",
        "",
        "```ebnf",
        data["grammar"].rstrip(),
        "```",
        "",
        "Statements end at a newline; calls and lists may span lines. Names must be declared "
        "before use and cannot be redeclared. There is no arithmetic, no control flow and no "
        "way to run other code.",
        "",
        "## Value types",
        "",
        *_table(("Type", "Meaning"), ((f"`{k}`", v) for k, v in data["value_types"].items())),
        "## Objects",
        "",
        "A field is read with a dot: `analysis.alpha`. Only the fields listed here exist.",
        "",
    ]
    for group in dict.fromkeys(o["classification"] for o in data["objects"]):
        lines += [f"### {group}", "", "| Object | Meaning | Public fields |", "| --- | --- | --- |"]
        for obj in data["objects"]:
            if obj["classification"] == group:
                fields = ", ".join(f"`{n}: {t}`" for n, t in obj["fields"].items())
                lines.append(f"| {obj['name']} | {obj['description']} | {fields} |")
        lines.append("")
    lines += [
        "Claim constructors return `TypeIClaim`, `ResultClaim`, `FamilywiseClaim` or "
        "`PlanningClaim`, "
        "all represented by Claim. Exact numbers, strings, booleans and lists are value types. "
        "Optional evidence stays optional through field access.",
        "",
        "## Modules",
        "",
        "`use` imports built-in constructors; it does not load arbitrary files or plugins. "
        "Arguments may be given by position or by name. A `?` marks an argument that may be "
        "left out.",
        "",
    ]
    for module in data["modules"]:
        lines += [f"### `{module['name']}` — {module['classification']}", "", module["support"], ""]
        for c in module["constructors"]:
            lines.append(f"- `{c['typed_signature']}`")
            if c["description"]:
                lines.append(f"  {c['description']}")
            if c["contract"]:
                lines.append(
                    f"  Required null: {c['contract']['expected_null']}; same model required."
                )
        lines.append("")
    lines += ["## Built-in operations", ""]
    lines += [f"- `{c['typed_signature']}`" for c in data["operations"]]
    lines += [
        "",
        "Verification and calculation run only on explicit execution; the editor plans them. "
        "Compilation cannot create evidence.",
        "",
        "## Statuses and other fixed values",
        "",
        *_meanings("Result status (`result.status`)", data["result_statuses"], "Status"),
        *_meanings("File status (`Program status`)", data["program_statuses"], "Status"),
        "### Evidence grade (`evidence.grade`)",
        "",
        *_table(
            ("Grade", "Meaning", "`evidence.sources`", "`evidence.machine_checked`"),
            (
                (
                    f"`{k}`",
                    g["meaning"],
                    ", ".join(f"`{s}`" for s in g["sources"]),
                    f"`{g['machine_checked']}`",
                )
                for k, g in data["evidence_grades"].items()
            ),
        ),
        *_meanings("Evidence source", data["evidence_sources"]),
        *_meanings("What a machine checked", data["machine_checks"]),
        *_meanings("Guarantee scope (`claim.scope`)", data["scopes"]),
        *_meanings("Assumption kind", data["assumption_kinds"], "Kind"),
    ]
    for title, values in data["enumerations"].items():
        lines += _meanings(f"`{title}`", values)
    used: dict[str, dict[str, None]] = {}
    for module in data["modules"]:
        for constructor in module["constructors"]:
            for name in constructor["choices"]:
                used.setdefault(name, {})[constructor["name"]] = None
    lines += [
        "### String inputs with fixed values",
        "",
        "Other string inputs, such as `name`, take free text.",
        "",
        *_table(
            ("Input", "Values", "Constructors"),
            (
                (
                    f"`{name}`",
                    ", ".join(f"`{value}`" for value in values),
                    ", ".join(f"`{c}`" for c in used.get(name, {})),
                )
                for name, values in data["parameter_choices"].items()
            ),
        ),
    ]
    lines += [
        "## Cited methods",
        "",
        "Guarantees taken from the literature. See [cited methods](cited-methods.md).",
        "",
        *_table(
            (
                "Constructor",
                "Version",
                "Outcome",
                "Null",
                "Error rate",
                "Scope",
                "Minimum size",
                "Power",
            ),
            (
                (
                    f"`{m['key']}`",
                    m["version"],
                    m["outcome"],
                    " or ".join(f"`{null}`" for null in m["nulls"]),
                    "equals alpha" if m["relation"] == "equals" else "at most alpha",
                    f"`{m['scope']}`",
                    f"{m['minimum_sizes']['per_arm']} "
                    + ("clusters " if m["minimum_sizes"]["unit"] == "cluster" else "")
                    + f"per arm, {m['minimum_sizes']['total']} total",
                    ", ".join(f"`{key}`" for key in m["power"].split(", "))
                    if m["power"]
                    else "none",
                )
                for m in data["cited_methods"]
            ),
        ),
    ]
    for m in data["cited_methods"]:
        lines += [
            f"**`{m['key']}`** ({m['title']}) assumes "
            + ", ".join(f"`{a}`" for a in m["assumptions"])
            + ". References:",
            "",
            *[f"- {reference}" for reference in m["references"]],
            "",
        ]
    lines += [
        "### Power formulas",
        "",
        "Approximate power for cited tests, by calculation only. See "
        "[power for cited tests](planning.md#power-for-cited-tests).",
        "",
        *_table(
            ("Formula", "Version", "Planning point", "Assumes"),
            (
                (
                    f"`{f['key']}`",
                    f["version"],
                    f"`{f['point']}`",
                    ", ".join(f"`{a}`" for a in f["assumptions"]),
                )
                for f in data["power_formulas"]
            ),
        ),
    ]
    for f in data["power_formulas"]:
        lines += [f"**`{f['key']}`** ({f['title']}). References:", ""]
        lines += [*[f"- {reference}" for reference in f["references"]], ""]
    lines += [
        "## Assumptions",
        "",
        "Assumptions of the cited methods and of combinations, by id. The exact modules' "
        "assumptions are classified in `methods/identify.py`.",
        "",
        *_table(
            ("Id", "Kind", "Text"),
            ((f"`{a['id']}`", a["kind"], a["text"]) for a in data["assumptions"]),
        ),
        "## Limits",
        "",
        *_table(("Quantity", "Supported"), data["limits"].items()),
        "## Diagnostic codes",
        "",
        "An `error` makes the file invalid. An `obligation` leaves a claim unresolved; it "
        "is never a finding that the claim is false.",
        "",
        *_table(
            ("Code", "Severity", "Reported when"),
            ((f"`{k}`", d["severity"], d["meaning"]) for k, d in data["diagnostics"].items()),
        ),
        "## Lean library concepts",
        "",
        "The formal library also defines parameter domains, procedures, guarantees and "
        "composition rules. These are not all standalone `.stat` constructors yet. "
        "See [core object model](core-object-model.md) and [Lean objects](lean-objects.md).",
        "",
        "The [exact claim interface](lean-objects.md#exact-claim-interface) connects exact "
        "modules' statements and kernel checks to the program semantics.",
        "",
        "The same content is available in machine-readable form from "
        "`statclaim catalogue --json`. See [adding modules](adding-modules.md).",
        "",
    ]
    return "\n".join(lines)
