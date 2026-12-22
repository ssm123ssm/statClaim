"""Closed vocabularies of the language: statuses, diagnostic codes, limits, grammar.

Everything here is data for the generated reference (docs/catalogue.md). Tests
keep it in step with the code: every diagnostic code raised anywhere must be
listed, and the grammar's examples are run through the real parser.
"""

from statclaim.composition import MAX_MEMBERS
from statclaim.methods.assumptions import POPULATIONS
from statclaim.methods.core import SCOPES
from statclaim.methods.observational import SCALES as OBSERVATIONAL_SCALES
from statclaim.methods.observational import SURVEYS as OBSERVATIONAL_SURVEYS
from statclaim.planning import (
    CRITERIA,
    MAX_CITED_ARM,
    MAX_MARGIN_ARM,
    MAX_ONE_ARM,
    MAX_PER_ARM,
    MAX_RATIO,
    MAX_SEARCH_TOTAL,
    MAX_STAGE,
)
from statclaim.randomisation import MAX_GROUPS, MAX_UNITS

GRAMMAR = """\
file        = { statement NEWLINE } ;
statement   = "use" module
            | "let" NAME "=" expression
            | operation ;                      (* verify, calculate or simulate *)
operation   = ( "verify" | "calculate" ) "(" expression ")"
            | ( "verify" | "calculate" ) expression       (* older spelling *)
            | "simulate" "(" expression "," arguments ")" ;   (* seed, and runs *)
module      = NAME { "." NAME } ;
expression  = primary { "." NAME } ;           (* field access *)
primary     = NAME                             (* a name declared earlier *)
            | NAME "(" [ arguments ] ")"       (* constructor call *)
            | "[" [ expression { "," expression } [ "," ] ] "]"
            | NUMBER | STRING ;
arguments   = argument { "," argument } [ "," ] ;
argument    = [ NAME "=" ] expression ;        (* positional before named *)
NUMBER      = [ "-" ] DIGITS [ "." DIGITS ]    (* exact decimal *)
            | [ "-" ] DIGITS "/" DIGITS ;      (* exact fraction *)
STRING      = '"' { character } '"' ;          (* JSON escapes *)
NAME        = ( letter | "_" ) { letter | digit | "_" } ;   (* ASCII *)
comment     = "#" to the end of the line ;
"""
# Each line must parse; the test also checks that the rejected ones are rejected.
GRAMMAR_ACCEPTS = (
    "use models.two_arm_binomial",
    "let study = two_arm_binomial(n_control=100, n_treatment=100)",
    "let study = two_arm_binomial(100, n_treatment=100)",
    "let level = 0.025",
    "let level = 1/40",
    "let shift = mean_difference_at_most(model=study, value=-2)",
    'let family = bonferroni(analyses=[a, b,], alpha=1/20, joint_law="binomial_marginals",)',
    "let file = verify(claim).evidence.certificate.file",
    "verify(typeI(analysis))",
    "verify typeI(analysis)",
    "simulate(meets(analysis=a, target=t), seed=7, runs=20000)",
    "let x = f(  # a comment inside a call\n    1,\n)",
)
GRAMMAR_REJECTS = (
    "let x = 1 + 2",
    "let x = f(a=1, 2)",
    "x = 1",
    "let x = 1;",
    "let x = 1/0",
    "let 1x = 2",
    "typeI(analysis)",
)

VALUE_TYPES = {
    "integer": "A whole number, such as `100`.",
    "exact number": "An exact decimal or fraction: `0.025` and `1/40` are the same value. "
    "Never a floating-point approximation.",
    "level": "An exact number between 0 and 1, used for alpha and confidence levels. "
    "Some tests require it strictly inside.",
    "string": 'Text in double quotes, such as `"binomial_marginals"`.',
    "boolean": "`true` or `false`; appears in results only.",
    "list": "Items in square brackets. Family members and looks must be named analyses.",
    "Option[T]": "A value that may be absent, such as evidence after a failed check. "
    "Reading a field of an absent value gives an absent value.",
}

# Shown with every result that carries evidence: what any status covers, and what it cannot.
SCOPE_NOTE = (
    "These results concern the study as declared in this file, under the listed "
    "assumptions. They say nothing about how the study is run."
)

RESULT_STATUSES = {
    "verified": "Lean proved the guarantee for the procedure as declared, under the listed "
    "assumptions. It says nothing about how the study is run. Evidence grade `proved`.",
    "refuted": "Lean verified a counterexample to the guarantee for the declared procedure.",
    "conditional": "Lean proved how the parts combine; each part's own guarantee is assumed. "
    "Like every status, it concerns the study as declared. Evidence grade `conditional`.",
    "cited": "The study fits a published method's contract; the guarantee is cited, not "
    "machine-checked. Evidence grade `cited`.",
    "declared": "The author named and vouched for the test or one of its parts. Nothing "
    "about that guarantee was checked or cited. Evidence grade `declared`.",
    "calculated": "A `calculate` request produced numbers. No evidence.",
    "simulated": "A `simulate` request estimated power and Type I error from simulated "
    "studies, with 95% intervals. An estimate with Monte Carlo error. No evidence.",
    "unresolved_obligation": "A requirement is unmet or a target is missed. No evidence. "
    "Not a finding that the claim is false.",
    "backend_error": "Lean could not be run or failed for a technical reason. No evidence.",
    "not_executed": "The request was planned by `compile` and has not been run.",
}
PROGRAM_STATUSES = {
    "invalid": "The file has an error and nothing was run.",
    "elaborated": "The file compiles with no open requirement; nothing was run.",
    "refuted": "Lean verified a counterexample to at least one claim.",
    "unresolved_obligation": "At least one claim has an unmet requirement.",
    "declared": "Every claim went through; the weakest part anywhere is a declared test.",
    "cited": "Every claim went through; the weakest part anywhere is cited.",
    "conditional": "Every claim went through; the weakest part is a proved combination "
    "of tests that are themselves provable.",
    "verified": "Every verified claim was proved; calculations and simulations may also be "
    "present.",
    "simulated": "Only calculations and simulations were requested; simulated values are "
    "estimates.",
    "calculated": "Only calculations were requested.",
    "stale_source": "The file changed while it was being checked. Run it again.",
}
ENUMERATIONS = {
    "Claim.kind": {
        "typeI": "Type I error of an analysis or a sequential design.",
        "familywise": "Familywise error of a family.",
        "result": "The p-value and decision for observed data.",
        "meets": "A design meets a power and Type I target.",
        "sample_size": "Some, or the smallest, size in a range meets a target.",
        "interval": "A confidence interval and its coverage.",
    },
    "StudyDesign.stopping": {
        "fixed": "From `fixed(...)`: sizes set in advance, one analysis.",
        "data_dependent": "From `adaptive(...)`: leaves error claims unresolved.",
    },
    "assignment randomisation": {
        "complete": "Every split of the units into arms of the declared sizes was equally "
        "likely. With cluster_assignment, the units are the clusters.",
        "stratified": "The same within each declared stratum, independently between strata. "
        "Needs strata=[stratum(control=..., treatment=...), ...] adding up to the arm sizes.",
        "blocked": "The same within each block of block_size units, independently between "
        "blocks, every block with its stratum's allocation. Needs block_size; strata optional.",
    },
    "assignment population": POPULATIONS,
    "bonferroni joint_law": {
        "binomial_marginals": "The only value, and the default. Allowed only when every "
        "member is a two-sided Fisher analysis; leave it out otherwise.",
    },
    "two_stage_candidates criterion": dict.fromkeys(
        CRITERIA, "Ranking used by the two-stage design search."
    ),
    "Diagnostic.severity": {
        "error": "The file is invalid.",
        "obligation": "A requirement is open; the file is valid.",
    },
    "Assumption status": {
        "declared": "The file itself states it.",
        "assumed": "Nothing in the file can show it.",
        "condition": "Says which null, population or planning point the claim is about.",
    },
}
# The values a string input accepts, by parameter name, wherever the parameter appears.
# Editors offer them as choices; inputs not listed here take free text.
PARAMETER_CHOICES = {
    "correction": {
        "none": "Use Pearson's uncorrected chi-square statistic.",
        "yates": "Apply Yates's continuity correction to the two-by-two table.",
    },
    "rejecting": {
        "any": "A family's power is the chance of rejecting at least one endpoint.",
        "all": "A family's power is the chance of rejecting every endpoint.",
    },
    "better": {
        "higher": "Higher outcome values are better for the treatment.",
        "lower": "Lower outcome values are better for the treatment.",
    },
    "population": POPULATIONS,
    "randomisation": ENUMERATIONS["assignment randomisation"],
    "joint_law": ENUMERATIONS["bonferroni joint_law"],
    "criterion": {
        "optimal": "Minimises the expected sample size: at the null rate for a two-stage "
        "design, at the planning point for a design with looks.",
        "minimax": "Minimises the largest possible sample size.",
    },
    "scope": SCOPES,
    "spending": {
        "obrien_fleming": "O'Brien-Fleming-type spending: little of the level at early looks.",
        "pocock": "Pocock-type spending: nearly equal levels at every look.",
    },
    "group": {
        "exposed": "The cohort's exposed group.",
        "unexposed": "The cohort's unexposed group.",
    },
    # The intervals a study can plan for a precision target.
    "measure": {
        "response_rate": "One arm's response rate.",
        "prevalence": "A cross-sectional study's prevalence.",
        "cumulative_incidence": "A cohort's cumulative incidence, or one group's.",
        "difference": "A two-arm trial's difference in proportions, treatment minus control.",
        "risk_difference": "A cohort's risk difference.",
        "prevalence_difference": "A cross-sectional study's prevalence difference.",
        "risk_ratio": "A cohort's risk ratio.",
        "prevalence_ratio": "A cross-sectional study's prevalence ratio.",
        "odds_ratio": "The odds ratio of a cohort, case-control or cross-sectional study.",
        "conditional_odds_ratio": "A matched study's conditional odds ratio.",
        "rate_ratio": "A person-time cohort's incidence rate ratio.",
    },
    "exposure_scale": OBSERVATIONAL_SCALES,
    "outcome_scale": OBSERVATIONAL_SCALES,
    "survey": OBSERVATIONAL_SURVEYS,
}
LIMITS = {
    "Analyses in a family, or looks in a sequential design": f"2 to {MAX_MEMBERS}",
    "Participants per arm, exact test with a margin": f"up to {MAX_MARGIN_ARM}",
    "Participants per arm, Fisher planning search": f"up to {MAX_PER_ARM}",
    "Participants per arm, cited-test planning search": f"up to {MAX_CITED_ARM}",
    "Allocation ratio in a planning search": f"1 to {MAX_RATIO}",
    "Participants, one-sample binomial test": f"up to {MAX_ONE_ARM}",
    "Randomised units, participants or clusters, randomisation test": f"up to {MAX_UNITS}",
    "Strata or blocks, randomisation test": f"up to {MAX_GROUPS}",
    "Participants per stage, two-stage design": f"up to {MAX_STAGE}",
    "Total participants, two-stage design search": f"up to {MAX_SEARCH_TOTAL}",
}

# code: (severity, when it is reported)
DIAGNOSTICS = {
    "contract_derivation": ("error", "Independent checking of a contract derivation failed."),
    # Reading the file
    "syntax": ("error", "The text does not follow the grammar."),
    "number": ("error", "A number is malformed or has a zero denominator."),
    "string": ("error", "A string is unterminated or has a bad escape."),
    "name": ("error", "A name is not an ASCII identifier."),
    "depth": ("error", "An expression is nested too deeply."),
    # Names and modules
    "unknown_module": ("error", "`use` names a module that does not exist."),
    "module_conflict": ("error", "Two loaded modules define the same constructor."),
    "unknown_constructor": (
        "error",
        "A call names no loaded constructor; the hint names the module to `use`.",
    ),
    "unknown_name": ("error", "A name is used before it is declared."),
    "redefinition": ("error", "A name is declared twice; bindings are immutable."),
    "reserved_name": ("error", "A binding uses the name of a built-in operation."),
    "dependency": ("error", "A declaration depends on one that failed."),
    # Calls and values
    "arguments": ("error", "An argument is missing, unknown, repeated or surplus."),
    "type": ("error", "An argument has the wrong type, or belongs to another kind of outcome."),
    "domain": ("error", "A value is outside its allowed range."),
    "unknown_field": ("error", "An object has no public field of that name."),
    "absent_value": ("error", "A field is read from a value that is absent."),
    "runtime_dependency": (
        "error",
        "A constructor is given a value that exists only after execution.",
    ),
    "unsupported_claim": ("error", "The claim cannot be used with this operation."),
    # Statistical contracts
    "model_mismatch": ("error", "The design and the null are declared over different models."),
    "hypothesis_mismatch": (
        "error",
        "The test does not support the declared null. Not a finding that the null is false.",
    ),
    "alternative_in_null": ("error", "The planning point lies inside the null."),
    "no_power_formula": ("error", "A cited or declared test with no power formula is planned."),
    "no_simulation_model": (
        "error",
        "A test with no simulation model is simulated, or simulate(...) is given a claim it "
        "cannot simulate.",
    ),
    "direction_mismatch": (
        "error",
        "A one-sided null asks about the direction the model's better= does not call better.",
    ),
    "complex_sample": (
        "error",
        "A method that assumes simple random sampling is given a stratified, cluster or "
        "weighted survey.",
    ),
    "matched_design": (
        "error",
        "An unmatched analysis or table is given a matched study, whose matching it ignores.",
    ),
    "not_estimable": (
        "error",
        "The design cannot estimate the measure, such as a risk ratio from a case-control study.",
    ),
    "observational_design": (
        "error",
        "A test that relies on randomised arms is given an observational study, whose "
        "exposure was not assigned.",
    ),
    "unequal_arm_sizes": ("error", "The test requires the same size in both arms."),
    "unit_mismatch": (
        "error",
        "The test's unit does not fit the declared design: it assumes independent participants "
        "or observations where clusters or repeated measurements are declared, or it takes one "
        "summary per cluster where participants were randomised.",
    ),
    "undeclared_randomisation": (
        "error",
        "A randomisation test is declared on an assignment that does not say how it was "
        "randomised.",
    ),
    "population_mismatch": (
        "error",
        "A randomisation test is declared on an assignment whose analysis leaves out "
        'randomised units (population="per_protocol").',
    ),
    "never_rejects": (
        "error",
        "A randomisation test has too few equally likely splits to reach its level, so it "
        "could never reject.",
    ),
    "planning_point": ("error", "The planning point does not fit the analysis."),
    "rule_mismatch": ("error", "A stopping rule does not fit the two-stage design."),
    "sampling_contract": ("error", "A joint law is given where none applies, or is not supported."),
    "family_size": ("error", "A family or sequential design has too few or too many entries."),
    "duplicate_analysis": (
        "error",
        "A family or sequential design lists an analysis twice, or asks the same question of "
        "a named outcome twice.",
    ),
    "outcome_conflict": (
        "error",
        "One outcome name is given to outcomes of different kinds or better directions.",
    ),
    "sequential_question": ("error", "The looks of a sequential design differ in test or null."),
    "sequence_level": (
        "error",
        "A test in a fixed sequence or a graph is not declared at the overall level.",
    ),
    "graph_definition": ("error", "The weights or transitions of a graph are not valid."),
    "sequential_order": ("error", "The looks are not in order of growing sample size."),
    "sequential_boundary": (
        "error",
        "A look's level exceeds the nominal level its spending boundary allows there.",
    ),
    # Open requirements
    "wald_bound_unproved": (
        "obligation",
        "The checked Wald bounds over the null intervals do not establish the requested ceiling.",
    ),
    "score_bound_unproved": (
        "obligation",
        "The checked score bounds over the null intervals do not establish the requested ceiling.",
    ),
    "mcnemar_bound_unproved": (
        "obligation",
        "A uniform finite-sample Type I error ceiling for the McNemar rule remains open.",
    ),
    "likelihood_ratio_bound_unproved": (
        "obligation",
        "The finite-sample Type I error ceiling for the likelihood-ratio rule remains open.",
    ),
    "pearson_bound_unproved": (
        "obligation",
        "The finite-sample Type I error ceiling for the Pearson rule remains open.",
    ),
    "farrington_manning_bound_unproved": (
        "obligation",
        "The finite-sample Type I error ceiling for the Farrington–Manning rule remains open.",
    ),
    "sampling_scope": (
        "obligation",
        "The design stops on the data, which the guarantee does "
        "not cover. Not evidence of inflated error.",
    ),
    "allocation": ("obligation", "The members' levels sum to more than the overall level."),
    "typeI_target_not_established": (
        "obligation",
        "The analysis's level exceeds the requested Type I bound.",
    ),
    "typeI_target_not_met": ("obligation", "The calculated Type I error exceeds the target."),
    "power_target_not_met": ("obligation", "The calculated power is below the target."),
    "domain_bound_not_met": ("obligation", "An exact probability violates a uniform domain bound."),
    "domain_bounds_undecided": ("obligation", "The subdivision did not settle a domain bound."),
    "no_feasible_candidate": ("obligation", "No design in the searched range meets the target."),
    "verification": ("obligation", "Lean could not establish the claim; the message says why."),
    "source_changed": ("obligation", "The file changed while it was being checked."),
    "snapshot_changed": ("obligation", "The retained copy of the file changed during the run."),
}
