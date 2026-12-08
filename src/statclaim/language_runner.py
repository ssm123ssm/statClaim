"""Execute typed language requests through the existing verification backend."""

import dataclasses
import json
import math
import tempfile
from collections.abc import Collection
from fractions import Fraction
from pathlib import Path

from statclaim import (
    association_planning,
    cited_planning,
    looks_planning,
    plan_kinds,
    precision_planning,
    program_evidence,
    simulated_planning,
)
from statclaim.composition import composition_claims
from statclaim.language import (
    LANGUAGE_VERSION,
    AnalysisIR,
    AssociationAnalysisIR,
    AssociationResultIR,
    AsymptoticMcNemarAnalysisIR,
    CitedAnalysisIR,
    CitedAssociationIR,
    ComposedFamilyIR,
    EffectIntervalIR,
    FamilyIR,
    FarringtonManningAnalysisIR,
    FeasibilityIR,
    LikelihoodRatioAnalysisIR,
    MatchedAnalysisIR,
    MatchedIntervalIR,
    MatchedResultIR,
    ObservationIR,
    OneArmCandidatesIR,
    OneSampleObservationIR,
    OneSampleScoreAnalysisIR,
    OneSampleTwoSidedAnalysisIR,
    PearsonAnalysisIR,
    ProportionIR,
    ProportionZAnalysisIR,
    RandomisationAnalysisIR,
    RateAnalysisIR,
    RateRatioIR,
    RateResultIR,
    RequestIR,
    TotalCandidatesIR,
    TwoStageCandidatesIR,
    TwoStageObservationIR,
    group_probabilities,
    planned_analysis,
)
from statclaim.language_compiler import compile_source
from statclaim.language_inspection import (
    GRADE_ORDER,
    cited_report,
    inspect_planning,
    inspect_request,
    weakest_link,
    with_population,
)
from statclaim.language_syntax import Diagnostic, Source, Span
from statclaim.language_values import (
    STATUS_GRADES,
    CalculationResult,
    Evidence,
    ExecutionResult,
    VerificationResult,
    resolve,
    serialize,
)
from statclaim.methods.core import GRADES, SCOPES
from statclaim.methods.identify import identify
from statclaim.reference import SCOPE_NOTE
from statclaim.report import (
    run_association,
    run_association_plan,
    run_association_result,
    run_association_search,
    run_binomial_result,
    run_composition,
    run_count_search,
    run_effect_interval,
    run_farrington_manning,
    run_incidence,
    run_interval,
    run_likelihood_ratio,
    run_margin,
    run_margin_search,
    run_matched,
    run_mcnemar_asymptotic,
    run_one_sample_score,
    run_one_sample_search,
    run_one_sample_two_sided,
    run_pearson,
    run_policy_plan,
    run_power_plan,
    run_proportion_z,
    run_randomisation,
    run_sample_size,
    run_stage_result,
    run_total_search,
    run_two_stage_search,
    test_design,
    verify_design,
    verify_design_only,
    verify_family,
)
from statclaim.verification import digest, lean_available

STATUS_OF_GRADE = {grade: status for status, grade in STATUS_GRADES.items()}


def _weakest_line(request: dict) -> list[str]:
    """Say so when a claim's own status is stronger than the weakest part inside it."""
    link = request["weakest_link"]
    own = STATUS_GRADES.get(request["status"])
    if own is None or GRADE_ORDER.index(link["grade"]) <= GRADE_ORDER.index(own):
        return []
    parts = ", ".join(link["parts"])
    return [f"  Weakest part: {GRADES[link['grade']].label} ({parts})"]


def _count_template(analysis, target, bounds: tuple[int, int], minimal: bool):
    """The first candidate of a search over pairs or events; the search builds the others."""
    from statclaim.matched import MatchedTest
    from statclaim.observational_planning import MatchedPowerPlan, RatePowerPlan

    point, low = target.at, bounds[0]
    common = (target.minimum, target.maximum_typeI, "sample_size", bounds, minimal)
    if isinstance(analysis, MatchedAnalysisIR):
        test = analysis.lower()
        return MatchedPowerPlan(
            MatchedTest(low, test.alpha, test.exposure, test.outcome),
            point.share,
            point.odds_ratio,
            *common,
        )
    return RatePowerPlan(
        analysis.lower(),
        point.exposed_time,
        point.unexposed_time,
        point.rate_ratio,
        low,
        *common,
    )


def _run_request(request: RequestIR, project: Path, output: Path, timeout: float) -> dict:
    subject = request.claim.subject
    if isinstance(subject, LikelihoodRatioAnalysisIR):
        model = subject.plan.model
        return run_likelihood_ratio(
            model.n_control, model.n_treatment, subject.ratio_cutoff, subject.alpha
        )
    if isinstance(subject, PearsonAnalysisIR):
        model = subject.plan.model
        return run_pearson(
            model.n_control,
            model.n_treatment,
            subject.squared_cutoff,
            subject.alpha,
            corrected=subject.correction == "yates",
        )
    if isinstance(subject, OneSampleTwoSidedAnalysisIR):
        return run_one_sample_two_sided(subject.model.n, subject.null_rate, subject.alpha)
    if isinstance(subject, OneSampleScoreAnalysisIR):
        return run_one_sample_score(
            subject.model.n,
            subject.null_rate,
            subject.squared_cutoff,
            subject.alpha,
            estimated=subject.test == "binomial_wald_test",
        )
    if isinstance(subject, AsymptoticMcNemarAnalysisIR):
        return run_mcnemar_asymptotic(
            subject.plan.model.pairs, subject.squared_cutoff, subject.alpha
        )
    if isinstance(subject, FarringtonManningAnalysisIR):
        model = subject.plan.model
        return run_farrington_manning(
            model.n_control,
            model.n_treatment,
            subject.hypothesis.value,
            subject.squared_cutoff,
            subject.alpha,
        )
    if isinstance(subject, ProportionZAnalysisIR):
        return run_proportion_z(
            subject.plan.model.n_control,
            subject.squared_cutoff,
            subject.alpha,
            pooled=subject.test == "score_test",
            n_treatment=subject.plan.model.n_treatment,
        )
    if isinstance(subject, (CitedAnalysisIR, CitedAssociationIR)):
        # The contract checks passed during compilation. No backend runs: the
        # guarantee is the published result, restated with its assumptions.
        report = cited_report(subject)
        grade = subject.method.grade
        prefix = (
            "Declared by the author, not checked" if grade == "declared" else "Cited, not checked"
        )
        report.update(
            status=grade,
            evidence_grade=grade,
            established_properties=[f"{prefix}: {report['target_property']}"],
        )
        # With Lean, the program certificate checks its contract facts and its grade.
        return program_evidence.attach(report) or report
    if request.claim.kind in ("meets", "sample_size"):
        options = {
            "verify": request.operation == "verify",
            "project": project,
            "output": output,
            "timeout": timeout,
        }
        report = inspect_planning(request)
        if request.operation == "simulate":
            # Refused while compiling unless the analysis has a simulation model.
            return simulated_planning.run(report, subject, request.settings)
        # The analysis's kind runs the claim: see plan_kinds.KINDS.
        kind = plan_kinds.kind_of(planned_analysis(subject))
        return plan_kinds.resolve(kind.calculate)(report, subject, request, options)
    if isinstance(subject, (RateAnalysisIR, RateResultIR, RateRatioIR, ProportionIR)):
        plan = getattr(getattr(subject, "analysis", subject), "plan", None)
        return run_incidence(
            subject.lower(),
            verify=request.operation == "verify",
            stopping=plan.stopping if plan is not None else "fixed",
            project=project,
            output=output,
            timeout=timeout,
        )
    if isinstance(subject, (MatchedAnalysisIR, MatchedResultIR, MatchedIntervalIR)):
        analysis = getattr(subject, "analysis", subject)
        plan = getattr(analysis, "plan", None)
        return run_matched(
            subject.lower(),
            verify=request.operation == "verify",
            stopping=plan.stopping if plan is not None else "fixed",
            project=project,
            output=output,
            timeout=timeout,
        )
    if isinstance(subject, EffectIntervalIR):
        return run_effect_interval(
            subject.lower(),
            verify=request.operation == "verify",
            project=project,
            output=output,
            timeout=timeout,
        )
    if isinstance(subject, AssociationResultIR):
        return run_association_result(
            subject.lower(),
            verify=request.operation == "verify",
            stopping=subject.analysis.plan.stopping,
            project=project,
            output=output,
            timeout=timeout,
        )
    if request.claim.kind == "interval":
        return run_interval(
            subject.lower(),
            verify=request.operation == "verify",
            project=project,
            output=output,
            timeout=timeout,
        )
    if request.claim.kind == "result" and isinstance(subject, TwoStageObservationIR):
        return run_stage_result(
            subject.lower(),
            verify=request.operation == "verify",
            project=project,
            output=output,
            timeout=timeout,
        )
    if request.claim.kind == "result" and isinstance(subject, OneSampleObservationIR):
        return run_binomial_result(
            subject.lower(),
            verify=request.operation == "verify",
            project=project,
            output=output,
            timeout=timeout,
        )
    if isinstance(subject, ComposedFamilyIR) and subject.lower().rules.grade == "cited":
        # A cited combination rule: its contract was checked while compiling.
        report = inspect_request(request)
        report.update(
            status="cited",
            evidence_grade="cited",
            established_properties=composition_claims(subject.lower()),
        )
        return program_evidence.attach(report) or report
    if isinstance(subject, ComposedFamilyIR):
        return run_composition(
            inspect_request(request),
            subject.lower(),
            project=project,
            output=output,
            timeout=timeout,
        )
    if request.claim.kind == "familywise" and isinstance(subject, FamilyIR):
        return verify_family(subject.lower(), project=project, output=output, timeout=timeout)
    margin = subject.analysis if isinstance(subject, ObservationIR) else subject
    if isinstance(margin, AnalysisIR) and margin.alternative == "margin":
        observed = None
        if isinstance(subject, ObservationIR):
            observed = (subject.control_successes, subject.treatment_successes)
        return run_margin(
            margin.margin_test(observed=observed),
            verify=request.operation == "verify",
            project=project,
            output=output,
            timeout=timeout,
        )
    if isinstance(subject, AssociationAnalysisIR):
        return run_association(
            subject.lower(),
            stopping=subject.plan.stopping,
            project=project,
            output=output,
            timeout=timeout,
        )
    if isinstance(subject, RandomisationAnalysisIR):
        return run_randomisation(
            subject.lower(),
            stopping=subject.plan.stopping,
            project=project,
            output=output,
            timeout=timeout,
        )
    if request.claim.kind == "typeI" and isinstance(subject, AnalysisIR):
        return verify_design_only(subject.lower(), project=project, output=output, timeout=timeout)
    if request.claim.kind != "result" or not isinstance(subject, ObservationIR):
        raise ValueError("This claim has no registered verification adapter.")
    options = {
        "control_successes": subject.control_successes,
        "treatment_successes": subject.treatment_successes,
    }
    if request.operation == "calculate":
        return test_design(subject.analysis.lower(), **options)
    return verify_design(
        subject.analysis.lower(), **options, project=project, output=output, timeout=timeout
    )


def _effect_line(calculation: dict) -> str:
    """An effect measure's estimate and interval, in decimals."""
    decimal = lambda record: f"{float(Fraction(record['fraction'])):.4g}"  # noqa: E731
    estimate = calculation["estimate"]
    upper = calculation["upper"]
    return (
        f"  {calculation['measure'].replace('_', ' ')} "
        + (f"~ {decimal(estimate)}" if estimate else "undefined (a zero count)")
        + f"; interval = [{decimal(calculation['lower'])}, "
        + (decimal(upper) if upper else "no finite bound")
        + f"] at level {calculation['level']['fraction']}; no formal certificate issued."
    )


def _result_value(
    index: int,
    request: RequestIR,
    source_id: str,
    status: str,
    details: dict,
    diagnostics: tuple[Diagnostic, ...],
) -> ExecutionResult:
    if request.operation in ("calculate", "simulate"):
        return CalculationResult(
            index,
            request.claim,
            source_id,
            status,
            details.get("calculation"),
            details.get("decision"),
            diagnostics,
            request.operation,
        )
    evidence = None
    if status in ("verified", "conditional"):
        evidence = Evidence(
            request.claim,
            details["certificate"],
            tuple(details["established_properties"]),
            tuple(details["required_assumptions"]),
            details["evidence_grade"],
            tuple(details.get("references", ())),
            None,
            tuple(
                details.get("assumptions")
                or [identify(text) for text in details["required_assumptions"]]
            ),
        )
    if status in ("cited", "declared"):
        evidence = Evidence(
            request.claim,
            None,
            tuple(details["established_properties"]),
            tuple(details["required_assumptions"]),
            details["evidence_grade"],
            tuple(details["references"]),
            details["method"],
            tuple(details["assumptions"]),
        )
    # Keep the established aggregate report status for CLI compatibility, but
    # distinguish backend errors from missing statistical requirements in values.
    failure = details.get("verification", {})
    if (
        status == "unresolved_obligation"
        and failure
        and failure.get("stage")
        not in ("sampling_scope", "allocation", "typeI_target", "power_target", "search_exhausted")
    ):
        status = "backend_error"
    counterexample = details.get("counterexample")
    if counterexample is not None:
        counterexample = {**counterexample, "certificate": details["certificate"]}
    return VerificationResult(
        index, request.claim, source_id, status, evidence, diagnostics, counterexample
    )


def check_source(
    source: Source,
    *,
    project: Path,
    output: Path | None = None,
    timeout: float = 120,
    elaborate_only: bool = False,
    operations: Collection[str] | None = None,
) -> dict:
    """Elaborate the entire file before any calculation, build, or certificate write.

    Each verified request has its own ordinary certificate. The run receipt is a
    source/IR provenance record, not an additional mathematical certificate.

    `operations` runs only the requests with those operations, such as
    ("calculate",) to recalculate without building proofs. The others are reported
    as not executed.
    """
    if not math.isfinite(timeout) or timeout <= 0:
        raise ValueError("Timeout must be a positive, finite number of seconds.")
    if elaborate_only and output is not None:
        raise ValueError("--output is for execution; --elaborate-only does not write artifacts.")
    compilation = compile_source(source)
    program = compilation.program
    diagnostics = list(compilation.diagnostics)
    source_id = digest(source.text.encode())
    report = {
        "schema_version": 1,
        "language_version": LANGUAGE_VERSION,
        "source": {"path": source.path, "sha256": source_id},
        "status": compilation.status,
        "backend_invoked": False,
        "certificate_issued": False,
        "program": program.to_dict(),
        "requests": [],
        "values": {},
        "diagnostics": [diagnostic.to_dict() for diagnostic in diagnostics],
    }

    def with_goals():
        from statclaim.goal_inspection import execution_results

        report["goal_results"] = execution_results(source, compilation, report)
        if not program.requests and compilation.status != "invalid":
            design = report["goal_results"]["design"]
            if design["status"] in ("blocked", "backend_error"):
                report["status"] = "unresolved_obligation"
                for requirement in design["requirements"]:
                    if requirement not in report["diagnostics"]:
                        report["diagnostics"].append(requirement)
                if design["status"] == "backend_error":
                    report["diagnostics"].append(
                        Diagnostic(
                            "verification", design["message"], source.span(0, 0), "obligation"
                        ).to_dict()
                    )
        return report

    if compilation.status == "invalid":
        return with_goals()
    obligations = compilation.request_diagnostics
    values: dict[int, ExecutionResult] = {}
    if elaborate_only:
        for index, (request, blockers) in enumerate(
            zip(program.requests, obligations, strict=True), 1
        ):
            details = inspect_request(request)
            value = _result_value(index, request, source_id, "not_executed", {}, blockers)
            values[index] = value
            report["requests"].append(
                {
                    "request_id": index,
                    "operation": request.operation,
                    "claim": request.claim.kind,
                    "subject": request.claim.name,
                    "source": request.span.to_dict(),
                    "status": "blocked" if blockers else "planned",
                    "value": value.to_dict(),
                    "report": details,
                }
            )
        report["values"] = {
            binding.name: serialize(resolve(binding.value, values)) for binding in program.bindings
        }
        return with_goals()
    source_path = Path(source.path)
    original_present = source_path.is_file()

    # Purely unsupported files leave no output directory behind.
    def wanted(request) -> bool:
        return operations is None or request.operation in operations

    building = operations is None or "verify" in operations
    executable = (
        not program.requests
        and bool(program.bindings)
        and building
        and lean_available(project.resolve())
    ) or any(
        not blockers and wanted(request)
        for request, blockers in zip(program.requests, obligations, strict=True)
    )
    directory = None
    if executable:
        if output is None:
            parent = project.resolve() / ".statclaim/programs"
            parent.mkdir(parents=True, exist_ok=True)
            directory = Path(tempfile.mkdtemp(prefix=f"{source_id[:12]}-", dir=parent))
        else:
            directory = output.resolve()
            directory.mkdir(parents=True, exist_ok=False)
        (directory / "Source.stat").write_bytes(source.text.encode("utf-8"))
        report["run_directory"] = str(directory)
    # Every program a check runs is built in Lean once, even one that only calculates:
    # Lean decides the contracts and proves the claims. Each verify request takes its evidence
    # from that build. A run
    # left to calculations and simulations, as when recalculating, builds nothing.
    program_run = None
    if building and directory is not None and lean_available(project.resolve()):
        try:
            program_run = program_evidence.build(
                source, project=project, output=directory / "lean", timeout=timeout
            )
        except (ValueError, KeyError, OSError) as error:
            program_run = None  # every claim is left unresolved
            report["lean"] = {
                "status": "failed",
                "stage": "binding",
                "message": f"StatClaim could not bind the accepted program to Lean data. ({error})",
                "error": str(error),
            }
        if program_run is not None and program_run.bundle is not None:
            from statclaim.lean_translation.certificate import summary

            assert program_run.issued is not None
            report["lean"] = {
                "status": "checked",
                "certificate_directory": str(program_run.bundle),
                "contract_facts": program_run.contract_facts,
                "outside_lean": summary(program_run.issued["inputs"])["outside_lean"],
            }
        elif program_run is not None and program_run.failure is not None:
            report["lean"] = {"status": "failed", **program_run.failure}
    for index, (request, blockers) in enumerate(zip(program.requests, obligations, strict=True), 1):
        request_diagnostics = list(blockers)
        if blockers:
            result = inspect_request(request)
            status = "unresolved_obligation"
        elif not wanted(request):
            result = inspect_request(request)
            status = "not_executed"
        else:
            token = program_evidence.CURRENT.set(
                None
                if program_run is None or request.operation != "verify"
                else dataclasses.replace(program_run, request=index)
            )
            try:
                result = _run_request(request, project, directory / f"request-{index:03d}", timeout)
            finally:
                program_evidence.CURRENT.reset(token)
            if program_run is not None and request.operation == "verify":
                result = program_evidence.bind_report(program_run, index, request, result)
            result = with_population(result, request.claim.subject)
            status = result["status"]
            if request.operation in ("calculate", "simulate"):
                done = "calculated" if request.operation == "calculate" else "simulated"
                status = done if result["decision"] is not None else "unresolved_obligation"
            if status == "unresolved_obligation":
                message = result.get("verification", {}).get(
                    "message",
                    "The requested guarantee remains unresolved under the declared sampling plan.",
                )
                code = result.get("verification", {}).get("code", "verification")
                diagnostic = Diagnostic(code, message, request.span, "obligation")
                diagnostics.append(diagnostic)
                request_diagnostics.append(diagnostic)
        value = _result_value(index, request, source_id, status, result, tuple(request_diagnostics))
        values[index] = value
        report["requests"].append(
            {
                "request_id": index,
                "operation": request.operation,
                "claim": request.claim.kind,
                "subject": request.claim.name,
                "source": request.span.to_dict(),
                "weakest_link": weakest_link(request.claim.subject),
                "status": status,
                "value": value.to_dict(),
                "report": result,
            }
        )
    report["values"] = {
        binding.name: serialize(resolve(binding.value, values)) for binding in program.bindings
    }
    report["backend_invoked"] = program_run is not None or any(
        r["report"]["backend_invoked"] for r in report["requests"]
    )
    report["certificate_issued"] = any(
        r["report"]["certificate_issued"] for r in report["requests"]
    ) or bool(not program.requests and program_run and program_run.issued)
    statuses = [r["status"] for r in report["requests"]]
    # A file is only as strong as its weakest part. A claim that went through is
    # counted by the weakest grade anywhere inside it, so a proved combination of
    # cited or declared tests does not make the file look proved.
    for request in report["requests"]:
        if request["status"] in STATUS_GRADES:
            statuses.append(STATUS_OF_GRADE[request["weakest_link"]["grade"]])
    report["status"] = next(
        (
            status
            for status in (
                "refuted",
                "unresolved_obligation",
                "declared",
                "cited",
                "conditional",
                "verified",
                "simulated",
            )
            if status in statuses
        ),
        "calculated" if program.requests else compilation.status,
    )
    # Certificates concern the retained snapshot. Do not display their status as
    # verification of a file that was edited while the backend was checking it.
    try:
        current_source = (
            source_path.read_bytes().decode("utf-8") if original_present else source.text
        )
    except (OSError, UnicodeError):
        current_source = None
    if original_present and current_source != source.text:
        report["status"] = "stale_source"
        diagnostics.append(
            Diagnostic(
                "source_changed",
                "The source changed during execution. "
                "Certificates refer to the retained Source.stat snapshot; rerun the current file.",
                program.requests[0].span if program.requests else source.span(0, 0),
                "obligation",
            )
        )
    if directory and digest((directory / "Source.stat").read_bytes()) != source_id:
        report["status"] = "stale_source"
        diagnostics.append(
            Diagnostic(
                "snapshot_changed",
                "The retained source snapshot changed "
                "during execution. The run cannot attest source provenance; rerun the program.",
                program.requests[0].span if program.requests else source.span(0, 0),
                "obligation",
            )
        )
    report["diagnostics"] = [diagnostic.to_dict() for diagnostic in diagnostics]
    with_goals()
    if directory:
        pending = directory / "run.pending.json"
        pending.write_text(json.dumps(report, indent=2) + "\n")
        pending.replace(directory / "run.json")
    return report


def _approximate_lines(details: dict) -> list[str]:
    """Approximate power of a cited test, with the formula and what it rests on."""
    calculation = details["calculation"]
    approximation = calculation.get("approximation", cited_planning.APPROXIMATE)
    lines = []
    observational = [
        f"{key} = {calculation[key]}"
        for key in ("exposed", "unexposed", "cases", "controls", "pairs", "events")
        if key in calculation
    ]
    if "covariates" in calculation:
        observational = [f"n = {calculation['total_sample_size']}"]
        observational.append(f"covariates = {calculation['covariates']}")
        if "degrees_of_freedom" in calculation:
            observational.append(f"degrees of freedom = {calculation['degrees_of_freedom']}")
        if "design_effect" in calculation:
            effective = float(calculation["effective_sample_size"]["decimal_approximation"])
            observational.append(
                f"design effect {calculation['design_effect']['fraction']}, so effectively "
                f"{effective:.1f}"
            )
    if observational and "power" in calculation and "n_control" not in calculation:
        # A cited observational test: power in the study's own units.
        lines += [
            "  " + "; ".join(observational),
            f"  power ~ {float(calculation['power']['decimal_approximation']):.4f} "
            f"({approximation}); "
            f"power target met = {str(calculation['power_target_met']).lower()}",
            f"  rejects when the estimate is {calculation['reject_when']} "
            f"{float(calculation['critical_estimate']['decimal_approximation']):.4g}",
            f"  level {calculation['alpha']['fraction']}; requested Type I bound "
            f"{calculation['maximum_typeI']['fraction']}; Type I target met = "
            f"{str(calculation['typeI_target_met']).lower()}",
        ]
    if "n_control" in calculation:
        lines.append(
            f"  arm sizes = ({calculation['n_control']}, {calculation['n_treatment']}); "
            f"total = {calculation['total_sample_size']}"
        )
        if "clusters_control" in calculation:
            effect = calculation.get("design_effect")
            lines.append(
                f"  clusters = ({calculation['clusters_control']}, "
                f"{calculation['clusters_treatment']}) of "
                f"({calculation['cluster_size_control']['fraction']}, "
                f"{calculation['cluster_size_treatment']['fraction']}) participants; "
                f"icc {calculation['icc']['fraction']}"
                + (f"; design effect {effect['fraction']}" if effect else "")
            )
        if "expected_events" in calculation:
            show = lambda key: float(calculation[key]["decimal_approximation"])  # noqa: E731
            lines.append(
                f"  expected events ~ {show('expected_events'):.2f}; probability of an event by "
                f"the analysis {show('event_probability_control'):.4f} (control), "
                f"{show('event_probability_treatment'):.4f} (treatment)"
            )
        lines += [
            f"  power ~ {float(calculation['power']['decimal_approximation']):.4f} "
            f"({approximation}); "
            f"power target met = {str(calculation['power_target_met']).lower()}",
            f"  rejects when the estimate is {calculation['reject_when']} "
            f"{float(calculation['critical_estimate']['decimal_approximation']):.4g}; "
            f"standard error ~ {float(calculation['standard_error']['decimal_approximation']):.4g}",
            f"  level {calculation['alpha']['fraction']}; requested Type I bound "
            f"{calculation['maximum_typeI']['fraction']}; Type I target met = "
            f"{str(calculation['typeI_target_met']).lower()}",
        ]
        if "typeI_at_control_rate" in calculation:
            exact = float(calculation["typeI_at_control_rate"]["decimal_approximation"])
            lines.append(
                f"  exact Type I with both arms at the control rate ~ {exact:.4f} (the level "
                "is cited, not this)"
            )
    if "candidates_evaluated" in calculation:
        lines.append(f"  candidates evaluated = {calculation['candidates_evaluated']}")
    if "power_ceiling" in calculation:
        lines.append(
            f"  power ceiling ~ {float(calculation['power_ceiling']['decimal_approximation']):.4f}"
            " as clusters grow without bound: more participants per cluster cannot reach the "
            "target; add clusters"
        )
    formula = details["formula"]
    lines.append(f"  Formula: {formula['title']} ({formula['key']}, version {formula['version']})")
    lines.append("  Assumptions:")
    lines.extend(
        f"    [{item['id']}] {item['text']} ({item['status']})" for item in details["assumptions"]
    )
    lines.append("  References:")
    lines.extend(f"    {reference}" for reference in details["references"])
    lines.append(f"  decision = {details['decision']}; no formal certificate issued.")
    return lines


def _type_one_label(calculation: dict) -> str:
    """At the null; for a design judged at several null scenarios, the worst of them."""
    if "null_scenarios" in calculation:
        return "worst Type I over the null scenarios"
    if "endpoints" in calculation:
        return "familywise error under the global null"
    return "Type I at the null"


def _simulated_lines(details: dict) -> list[str]:
    """A simulated estimate: what was simulated, the numbers with intervals, and the basis."""
    calculation = details["calculation"]
    show = lambda record: f"{float(record['decimal_approximation']):.4f}"  # noqa: E731
    lines = [f"  {details['target_property']}"]
    if "power_lower" in calculation:
        if "n_control" in calculation:
            lines.append(
                f"  arm sizes = ({calculation['n_control']}, {calculation['n_treatment']}); "
                f"total = {calculation['total_sample_size']}"
            )
        elif "covariates" in calculation:
            lines.append(
                f"  n = {calculation['total_sample_size']}; covariates = "
                f"{calculation['covariates']}; degrees of freedom = "
                f"{calculation['degrees_of_freedom']}"
            )
        if "endpoints" in calculation:
            lines.append(
                "  endpoints: "
                + ", ".join(
                    f"{item['name']} ~ {show(item['power']['rate'])}"
                    for item in calculation["endpoints"]
                )
                + f"; any ~ {show(calculation['power_any']['rate'])}, all ~ "
                f"{show(calculation['power_all']['rate'])} ({calculation['procedure']}, "
                f"correlation {calculation['correlation']['fraction']}; power means "
                f"{calculation['rejecting']})"
            )
        if "null_scenarios" in calculation:
            lines.append(
                f"  re-estimated after {calculation['interim_per_arm']} per arm, ending with "
                f"{calculation['initial_per_arm']} to {calculation['max_per_arm']} per arm; "
                "expected total ~ "
                f"{float(calculation['expected_sample_size']['decimal_approximation']):.1f}"
            )
            for null in calculation["null_scenarios"]:
                lines.append(
                    f"  Type I at sd {null['sd']['fraction']} ~ {show(null['typeI'])} (95% "
                    f"interval {show(null['typeI_lower'])} to {show(null['typeI_upper'])}); "
                    "expected total ~ "
                    f"{float(null['expected_sample_size']['decimal_approximation']):.1f}"
                )
        if "looks" in calculation:
            looks = calculation["looks"]
            lines.append(
                "  looks: "
                + ", ".join(
                    f"({look['n_control']}, {look['n_treatment']}) at {_level_text(look['alpha'])}"
                    for look in looks
                )
                + "; stopping ~ "
                + ", ".join(show(look["stop"]) for look in looks)
                + " (under the null "
                + ", ".join(show(look["stop_null"]) for look in looks)
                + ")"
            )
            expected = calculation["expected_sample_size"]["decimal_approximation"]
            null = calculation["expected_sample_size_null"]["decimal_approximation"]
            lines.append(
                f"  expected total ~ {float(expected):.1f} (under the null ~ {float(null):.1f})"
            )
        if "clusters_control" in calculation:
            varied = calculation.get("cluster_size_cv")
            lines.append(
                f"  clusters = ({calculation['clusters_control']}, "
                f"{calculation['clusters_treatment']}) of mean size "
                f"({calculation['cluster_size_control']['fraction']}, "
                f"{calculation['cluster_size_treatment']['fraction']}); icc "
                f"{calculation['icc']['fraction']}"
                + (f"; sizes vary with CV {varied['fraction']}" if varied else "")
            )
        lines += [
            f"  power ~ {show(calculation['power'])} "
            f"(95% interval {show(calculation['power_lower'])} to "
            f"{show(calculation['power_upper'])}); power target met = "
            f"{str(calculation['power_target_met']).lower()}",
            f"  {_type_one_label(calculation)} ~ {show(calculation['typeI'])} (95% interval "
            f"{show(calculation['typeI_lower'])} to {show(calculation['typeI_upper'])}); "
            f"level {calculation['alpha']['fraction']}; Type I target met = "
            f"{str(calculation['typeI_target_met']).lower()}"
            + (
                f" (judged on the simulation: at most {calculation['maximum_typeI']['fraction']})"
                if calculation.get("typeI_judged")
                else ""
            ),
            f"  scenario: {calculation['scenario']}",
        ]
    if "screened" in calculation:
        lines.append(
            f"  look sizes searched: {calculation['candidates']} choices, ranked "
            f"{calculation['criterion']}; {calculation['screened']} near the target by the "
            "normal approximation, simulated in that order"
        )
    if "candidates_evaluated" in calculation:
        lines.append(
            f"  candidates evaluated = {calculation['candidates_evaluated']}; "
            f"confirmation runs = {calculation['confirmations']}"
        )
    simulation = details["simulation"]
    lines.append(
        f"  Simulation: {simulation['title']} ({simulation['key']}, version "
        f"{simulation['version']}); {simulation['runs']:,} runs, seed {simulation['seed']}; "
        f"engine version {simulation['engine_version']}; {simulation['interval']} intervals"
    )
    lines.append("  Assumptions:")
    lines.extend(
        f"    [{item['id']}] {item['text']} ({item['status']})" for item in details["assumptions"]
    )
    lines.append("  References:")
    lines.extend(f"    {reference}" for reference in details["references"])
    lines.append(f"  decision = {details['decision']}; an estimate, not evidence.")
    return lines


def _group_lines(calculation: dict) -> list[str]:
    """Group sizes of an observational design, and what its planning point implies."""
    if "cases" in calculation:
        sizes = f"cases = {calculation['cases']}; controls = {calculation['controls']}"
        point = (
            f"exposed: {calculation['exposure_cases']['fraction']} of cases, "
            f"{calculation['exposure_controls']['fraction']} of controls"
        )
    else:
        sizes = f"exposed = {calculation['exposed']}; unexposed = {calculation['unexposed']}"
        point = (
            f"risk {calculation['risk_exposed']['fraction']} with exposure, "
            f"{calculation['risk_unexposed']['fraction']} without"
        )
    measures = [
        f"{name.replace('_', ' ')} {float(calculation[name]['decimal_approximation']):.4g}"
        for name in ("risk_ratio", "odds_ratio")
        if calculation.get(name) is not None
    ]
    if measures:
        point += f" ({', '.join(measures)})"
    return [f"  {sizes}; total = {calculation['total_sample_size']}", f"  planning point: {point}"]


def _precision_lines(details: dict) -> list[str]:
    """A planned interval's margin of error, and its assurance when asked."""
    calculation = details["calculation"]

    def show(record):
        return "unbounded" if record is None else f"{float(record['decimal_approximation']):.4g}"

    lines = []
    sizes = [
        f"{key.replace('_', ' ')} = {calculation[key]}"
        for key in (
            "n_control",
            "n_treatment",
            "unexposed",
            "exposed",
            "controls",
            "cases",
            "pairs",
            "events",
        )
        if key in calculation
    ]
    if not sizes and "total_sample_size" in calculation:
        sizes = [f"n = {calculation['total_sample_size']}"]
    if sizes:
        lines.append("  " + "; ".join(sizes))
    if "margin_achieved" in calculation:
        words = "relative margin of error" if calculation["relative"] else "margin of error"
        lines += [
            f"  {calculation['method']} {calculation['level']['fraction']} interval for the "
            f"{calculation['measure'].replace('_', ' ')} at the expected counts: "
            f"{show(calculation['lower'])} to {show(calculation['upper'])} around "
            f"{show(calculation['estimate'])}",
            f"  {words} {show(calculation['margin_achieved'])}; target "
            f"{calculation['target_margin']['fraction']}",
        ]
    if "assurance" in calculation:
        lines.append(
            f"  assurance {show(calculation['assurance'])}, the chance the interval is narrow "
            f"enough; required {calculation['minimum_assurance']['fraction']}"
        )
    lines.append(f"  precision target met = {str(calculation['precision_target_met']).lower()}")
    if "candidates_evaluated" in calculation:
        lines.append(f"  candidates evaluated = {calculation['candidates_evaluated']}")
    if "note" in calculation:
        lines.append(f"  note: {calculation['note']}")
    lines.append("  Assumptions:")
    lines.extend(f"    {item['text']}" for item in details.get("assumptions", []))
    lines.append(f"  decision = {details['decision']}; a calculation, not checked by Lean.")
    return lines


def _level_text(record: dict) -> str:
    """A look's level: the fraction, or for a long one such as a computed boundary, its
    decimal."""
    text = record["fraction"]
    return text if len(text) <= 11 else f"~{float(record['decimal_approximation']):.6f}"


def _looks_lines(details: dict) -> list[str]:
    """Fisher's test at looks: each look's exact chance of stopping, and the expected size."""
    calculation = details["calculation"]
    show = lambda record: f"{float(record['decimal_approximation']):.4f}"  # noqa: E731
    searched = (
        [
            f"  look sizes searched: {calculation['candidates']} choices, ranked "
            f"{calculation['criterion']}; {calculation['candidates_evaluated']} evaluated, "
            f"{calculation['feasible']} met the power target (the ranking is a calculation)"
        ]
        if "criterion" in calculation
        else []
    )
    if "looks" not in calculation:
        return [*searched, "  no choice of look sizes meets the power target"]
    looks = calculation["looks"]
    expected = calculation["expected_sample_size"]
    expected_null = calculation["expected_sample_size_null"]
    return [
        f"  arm sizes = ({calculation['n_control']}, {calculation['n_treatment']}); "
        f"total = {calculation['total_sample_size']}",
        "  looks: "
        + ", ".join(
            f"({look['n_control']}, {look['n_treatment']}) at {_level_text(look['alpha'])}"
            for look in looks
        )
        + "; stopping ~ "
        + ", ".join(show(look["stop"]) for look in looks)
        + " (under the null "
        + ", ".join(show(look["stop_null"]) for look in looks)
        + ")",
        f"  expected total ~ {float(expected['decimal_approximation']):.1f} (under the null ~ "
        f"{float(expected_null['decimal_approximation']):.1f})",
        f"  power ~ {show(calculation['power'])} (exact sum over every path of counts); power "
        f"target met = {str(calculation['power_target_met']).lower()}",
        f"  exact Type I with both arms at the control rate ~ "
        f"{show(calculation['typeI_at_control_rate'])}; level {calculation['alpha']['fraction']}"
        f"; Type I target met = {str(calculation['typeI_target_met']).lower()}",
        *searched,
    ]


def _planning_lines(details: dict) -> list[str]:
    if details.get("verification_scope") == "precision":
        return _precision_lines(details)
    if details.get("verification_scope") == "looks_planning":
        return _looks_lines(details)
    if details.get("verification_scope") == "cited_planning":
        return _approximate_lines(details)
    calculation = details["calculation"]
    lines = []
    if "n_control" in calculation:
        lines.append(
            f"  arm sizes = ({calculation['n_control']}, {calculation['n_treatment']}); "
            f"total = {calculation['total_sample_size']}"
        )
    if "cases" in calculation or "exposed" in calculation:
        lines.extend(_group_lines(calculation))
    if "exposed_share" in calculation:
        noun = "risk" if "risk_exposed" in calculation else "prevalence"
        measures = ", ".join(
            f"{name.replace('_', ' ')} {float(calculation[name]['decimal_approximation']):.4g}"
            for name in (f"{noun}_ratio", "odds_ratio")
            if calculation.get(name) is not None
        )
        lines += [
            f"  n = {calculation['total_sample_size']}; expected exposed ~ "
            f"{float(calculation['expected_exposed']['decimal_approximation']):.4g}",
            f"  planning point: {calculation['exposed_share']['fraction']} exposed; {noun} "
            f"{calculation[f'{noun}_exposed']['fraction']} with exposure, "
            f"{calculation[f'{noun}_unexposed']['fraction']} without"
            + (f" ({measures})" if measures else ""),
        ]
    if "pairs" in calculation:
        lines += [
            f"  pairs = {calculation['pairs']}; expected discordant pairs ~ "
            f"{float(calculation['expected_discordant_pairs']['decimal_approximation']):.4g}",
            f"  planning point: {calculation['discordant']['fraction']} of pairs discordant; "
            f"conditional odds ratio {calculation['odds_ratio']['fraction']} (the case is the "
            f"exposed one in {calculation['case_exposed_share']['fraction']} of them)",
        ]
    if "events" in calculation:
        lines += [
            f"  events = {calculation['events']}",
            f"  planning point: rate ratio {calculation['rate_ratio']['fraction']}; "
            f"{calculation['exposed_time_share']['fraction']} of person-time exposed, so "
            f"{calculation['exposed_event_share']['fraction']} of events among the exposed",
        ]
    if "critical_value" in calculation:
        lines.append(
            f"  n = {calculation['n']}; reject at {calculation['critical_value']} or more "
            f"responses; Type I at the null rate ~ {calculation['typeI']['decimal_approximation']}"
        )
    if "n_stage1" in calculation:
        if "continue_above" in calculation:
            lines.append(
                f"  continue above {calculation['continue_above']} responses in stage one; "
                f"reject above {calculation['reject_above']} in total "
                f"({calculation['criterion']} design; ranking is calculated, not certified)"
            )
        lines.append(
            f"  stages = ({calculation['n_stage1']}, {calculation['n_stage2']}); "
            f"Type I at the null rate ~ {calculation['typeI']['decimal_approximation']}; "
            "expected sample size under the null ~ "
            f"{calculation['expected_sample_size_null']['decimal_approximation']}"
        )
    if "power" in calculation:
        lines.append(
            f"  power ~ {calculation['power']['decimal_approximation']}; "
            f"power target met = {str(calculation['power_target_met']).lower()}; "
            f"Type I target met = {str(calculation['typeI_target_met']).lower()}"
        )
    if "minimum_sample_size_claim" in calculation:
        lines.append(
            f"  candidates evaluated = {calculation['candidates_evaluated']}; "
            "smallest-in-range claim: "
            f"{calculation['minimum_sample_size_claim'].replace('_', ' ')}"
        )
    elif "candidates_evaluated" in calculation:
        lines.append(f"  candidates evaluated = {calculation['candidates_evaluated']}")
    lines.append(f"  decision = {details['decision']}; no formal certificate issued.")
    return lines


def calculate_precision(report: dict, subject, request: RequestIR, options: dict) -> dict:
    return precision_planning.run(report, subject)


def calculate_looks(report: dict, subject, request: RequestIR, options: dict) -> dict:
    """Only Fisher's test at looks reaches here; t-test looks are simulated."""
    return looks_planning.run(report, subject)


def calculate_cited(report: dict, subject, request: RequestIR, options: dict) -> dict:
    """verify(...) was refused while compiling: approximate power is a calculation."""
    return cited_planning.run(report, subject)


def calculate_cited_association(report: dict, subject, request: RequestIR, options: dict) -> dict:
    return association_planning.run(report, subject)


def calculate_count(report: dict, subject, request: RequestIR, options: dict) -> dict:
    """McNemar's test or the rate test: exact power, checked in Lean when verified."""
    analysis = planned_analysis(subject)
    if isinstance(subject, FeasibilityIR):
        return run_association_plan(report, subject.lower(), **options)
    candidates = subject.candidates
    bounds = (candidates.min_size, candidates.max_size)
    return run_count_search(
        report,
        _count_template(analysis, subject.target, bounds, subject.minimal),
        bounds,
        minimal=subject.minimal,
        **options,
    )


def calculate_association(report: dict, subject, request: RequestIR, options: dict) -> dict:
    """Fisher's test of association: exact power, checked in Lean when verified."""
    analysis = planned_analysis(subject)
    if isinstance(subject, FeasibilityIR):
        return run_association_plan(report, subject.lower(), **options)
    if isinstance(subject.candidates, TotalCandidatesIR):
        from statclaim.association import AssociationTest
        from statclaim.observational_planning import TotalPowerPlan

        candidates, target, test = subject.candidates, subject.target, analysis.lower()
        bounds = (candidates.min_n, candidates.max_n)
        template = TotalPowerPlan(
            AssociationTest(test.design, test.alpha, None, bounds[0], test.exposure, test.outcome),
            *group_probabilities(target.at),
            target.at.exposed_share,
            target.minimum,
            target.maximum_typeI,
            "sample_size",
            bounds,
        )
        return run_total_search(report, template, bounds, **options)
    target, candidates = subject.target, subject.candidates
    return run_association_search(
        report,
        analysis.lower(),
        (*group_probabilities(target.at), target.minimum, target.maximum_typeI),
        (candidates.min_size, candidates.max_size),
        minimal=subject.minimal,
        ratio=candidates.ratio,
        **options,
    )


def calculate_margin(report: dict, subject, request: RequestIR, options: dict) -> dict:
    """The difference test with a margin."""
    analysis = planned_analysis(subject)
    options = dict(options)
    del options["verify"]
    verify = request.operation == "verify"
    if isinstance(subject, FeasibilityIR):
        return run_margin(subject.lower(), verify=verify, **options)
    candidates = subject.candidates
    return run_margin_search(
        analysis.margin_test(subject.target, sizes=(1, 1)),
        (candidates.min_per_arm, candidates.max_per_arm),
        candidates.ratio,
        verify=verify,
        **options,
    )


def calculate_exact(report: dict, subject, request: RequestIR, options: dict) -> dict:
    """Fisher's two-arm test, a one-sample test or a two-stage design."""
    if isinstance(subject, FeasibilityIR):
        run = run_power_plan if isinstance(subject.analysis, AnalysisIR) else run_policy_plan
        return run(report, subject.lower(), **options)
    target, candidates = subject.target, subject.candidates
    if isinstance(candidates, TwoStageCandidatesIR):
        return run_two_stage_search(
            report,
            candidates.null_rate,
            (target.at.value, target.minimum, target.maximum_typeI),
            candidates.max_total,
            candidates.criterion,
            **options,
        )
    if isinstance(candidates, OneArmCandidatesIR):
        return run_one_sample_search(
            report,
            candidates.analysis.plan(target, candidates.min_n),
            (candidates.min_n, candidates.max_n),
            minimal=subject.minimal,
            **options,
        )
    return run_sample_size(
        report,
        candidates.analysis.alpha,
        (target.at.p_control, target.at.p_treatment, target.minimum, target.maximum_typeI),
        (candidates.min_per_arm, candidates.max_per_arm),
        minimal=subject.minimal,
        ratio=candidates.ratio,
        alternative=candidates.analysis.alternative,
        **options,
    )


def _lean_lines(report: dict) -> list[str]:
    """What the run's one Lean build of the whole program checked, or why it did not."""
    lean = report.get("lean")
    if lean is None:
        return []
    if lean["status"] == "failed":
        # A failed build leaves each claim unresolved with the same message; say it once.
        shown = {diagnostic["message"] for diagnostic in report["diagnostics"]}
        return [] if lean["message"] in shown else [lean["message"]]
    facts = lean["contract_facts"]
    lines = [
        f"Whole program in Lean: the declarations meet {facts} contract "
        f"fact{'' if facts == 1 else 's'}, each decided by Lean."
    ]
    if any(request["status"] in ("calculated", "simulated") for request in report["requests"]):
        lines.append("  Calculated and simulated values are not proved in Lean.")
    lines.append(f"  Certificate: {lean['certificate_directory']}")
    return lines


def render_report(report: dict, source: Source) -> str:
    lines = []
    for diagnostic in report["diagnostics"]:
        lines.append(
            Diagnostic(
                diagnostic["code"],
                diagnostic["message"],
                Span(**diagnostic["source"]),
                diagnostic["severity"],
            ).format(source)
        )
    for request in report["requests"]:
        details = request["report"]
        names = [
            name
            for name, value in report.get("values", {}).items()
            if isinstance(value, dict)
            and value.get("type") in ("VerificationResult", "CalculationResult")
            and value["request_id"] == request["request_id"]
        ]
        label = f" [{', '.join(names)}]" if names else ""
        status = request["value"]["status"]
        if status == "not_executed":
            status = request["status"]
        lines.append(f"{status}{label}: {request['claim']}({request['subject']})")
        lines.extend(_weakest_line(request) if "weakest_link" in request else [])
        if status == "refuted":
            lines.append(f"  Refuted in Lean. {details['verification']['message']}")
            lines.append(f"  Certificate: {details['certificate']['directory']}")
        elif details["certificate_issued"]:
            evidence = request["value"]["evidence"]
            lines.append(
                f"  Evidence: {GRADES[evidence['grade']].label}; "
                f"guarantee: {SCOPES[evidence['scope']]}"
            )
            for claim in details["established_properties"]:
                lines.append(f"  {claim}")
            lines.append("  Assumptions:")
            lines.extend(f"    {assumption}" for assumption in details["required_assumptions"])
            if details.get("references"):
                lines.append("  References:")
                lines.extend(f"    {reference}" for reference in details["references"])
            lines.append(f"  Certificate: {details['certificate']['directory']}")
        elif request["status"] in ("cited", "declared"):
            evidence = request["value"]["evidence"]
            lines.append(
                f"  Evidence: {GRADES[evidence['grade']].label}; "
                f"guarantee: {SCOPES[evidence['scope']]}"
            )
            method = details["method"]
            lines.append(
                f"  Method: {method['title']} ({method['key']}, version {method['version']})"
            )
            lines.append(f"  {details['target_property']}")
            lines.append("  Assumptions:")
            lines.extend(
                f"    [{item['id']}] {item['text']} ({item['status']})"
                for item in evidence["assumptions"]
            )
            lines.append("  References:")
            lines.extend(f"    {reference}" for reference in details["references"])
            if details.get("lean_check"):
                lines.append(
                    "  Checked in Lean: the declarations' contract facts hold, and the claim "
                    "rests on its own premise."
                )
        elif request["status"] in ("planned", "blocked"):
            lines.append(f"  {details['target_property']}")
            lines.append("  Assumptions:")
            lines.extend(f"    {assumption}" for assumption in details["required_assumptions"])
        elif request["status"] == "simulated":
            lines.extend(_simulated_lines(details))
        elif request["status"] == "calculated" and request["claim"] in ("meets", "sample_size"):
            lines.extend(_planning_lines(details))
        elif request["status"] == "calculated" and "measure" in details["calculation"]:
            lines.append(_effect_line(details["calculation"]))
        elif (
            request["status"] == "calculated"
            and "exposed_time" in details["calculation"]
            and ("p_value" in details["calculation"])
        ):
            calculation = details["calculation"]
            p_value = float(Fraction(calculation["p_value"]["fraction"]))
            lines.append(
                f"  {calculation['events']} events; p-value ~ {p_value:.4g}; "
                f"decision = {details['decision']}; no formal certificate issued."
            )
        elif request["status"] == "calculated" and "discordant_pairs" in details["calculation"]:
            calculation = details["calculation"]
            p_value = float(Fraction(calculation["p_value"]["fraction"]))
            lines.append(
                f"  {calculation['discordant_pairs']} discordant pairs; p-value ~ {p_value:.4g}; "
                f"decision = {details['decision']}; no formal certificate issued."
            )
        elif request["status"] == "calculated" and "exposed_cases" in details["calculation"]:
            calculation = details["calculation"]
            p_value = float(Fraction(calculation["p_value"]["fraction"]))
            lines.append(
                f"  p-value ~ {p_value:.4g} (exact: {calculation['p_value']['fraction']}); "
                f"decision = {details['decision']}; no formal certificate issued."
            )
        elif request["status"] == "calculated" and request["claim"] == "interval":
            calculation = details["calculation"]
            lines.append(
                (
                    f"  {calculation['responses']} responses out of {calculation['n']}; "
                    if "responses" in calculation
                    else f"  control {calculation['control_successes']} of "
                    f"{calculation['n_control']}, treatment "
                    f"{calculation['treatment_successes']} of {calculation['n_treatment']}; "
                )
                + f"estimate ~ {float(Fraction(calculation['estimate']['fraction'])):.4f}; "
                f"interval = [{calculation['lower']['decimal_approximation']}, "
                f"{calculation['upper']['decimal_approximation']}] at level "
                f"{calculation['level']['fraction']}; no formal certificate issued."
            )
        elif (
            request["status"] == "calculated"
            and "needed_treatment_successes" in details["calculation"]
        ):
            calculation = details["calculation"]
            lines.append(
                "  observed difference ~ "
                f"{calculation['observed_difference']['decimal_approximation']}; needs at least "
                f"{calculation['needed_treatment_successes']} treatment successes; "
                f"decision = {details['decision']}; no formal certificate issued."
            )
        elif request["status"] == "calculated" and "stage1_responses" in details["calculation"]:
            calculation = details["calculation"]
            second = calculation["stage2_responses"]
            lines.append(
                f"  stage one: {calculation['stage1_responses']} of {calculation['n_stage1']}; "
                + (
                    "stopped at the interim look; "
                    if second is None
                    else f"stage two: {second} of {calculation['n_stage2']}; "
                )
                + f"decision = {details['decision']}; no formal certificate issued."
            )
        elif request["status"] == "calculated" and "responses" in details["calculation"]:
            calculation = details["calculation"]
            lines.append(
                f"  {calculation['responses']} responses out of {calculation['n']}; "
                f"p-value ~ {calculation['p_value']['decimal_approximation']}; "
                f"rejects at {calculation['critical_value']} or more; "
                f"decision = {details['decision']}; no formal certificate issued."
            )
        elif request["status"] == "calculated":
            lines.append(
                f"  p-value = {details['calculation']['p_value']['fraction']}; "
                f"decision = {details['decision']}; no formal certificate issued."
            )
    lines.extend(_lean_lines(report))
    lines.append(f"Program status: {report['status']}")
    if any(request["status"] in STATUS_GRADES for request in report["requests"]):
        lines.append(SCOPE_NOTE)
    if report["status"] == "elaborated":
        lines.append("Structural checks passed; no Lean proof or certificate was produced.")
    if report.get("run_directory"):
        lines.append(f"Source snapshot and run report: {report['run_directory']}")
    return "\n".join(lines)
