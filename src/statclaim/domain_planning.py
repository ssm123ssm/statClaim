"""Certified continuous-domain planning for the one-sided Fisher test.

Monotonicity of the rejection region allows one exact corner evaluation to
bound a whole cell. A finite subdivision can be inconclusive near a target.

Related feasible-set formulation: Nakamura (2026), doi:10.3390/stats9050105.
"""

from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from itertools import groupby
from math import comb

from statclaim.fisher import fraction_record
from statclaim.language.ir import FeasibilityIR, GlobalCandidatesIR, planned_analysis
from statclaim.planning import (
    MAX_PER_ARM,
    fisher_bounds,
    margin_rejection_probability,
    planning_assumptions,
)
from statclaim.report import certified, planning_report, unmet

GRID_FACTOR = 1024
MAX_CELLS = 4096


@dataclass(frozen=True)
class DomainBound:
    status: str
    cells: tuple[int, ...] = ()
    witness: tuple[Fraction, Fraction] | None = None


def _thresholds(nc: int, nt: int, bounds: tuple[int, ...]) -> tuple[int, ...]:
    return tuple(
        next((y for y in range(nt + 1) if x < bounds[x + y]), nt + 1) for x in range(nc + 1)
    )


def _check_domain(nc, nt, thresholds, difference, target, *, upper: bool) -> DomainBound:
    grid = difference.denominator * GRID_FACTOR
    shift = difference.numerator * GRID_FACTOR
    end = grid if upper else grid - shift
    cells = []
    pending = [(0, end)]
    evaluated = 0
    uncertain = False

    @lru_cache(maxsize=256)
    def probability(c, t):
        return margin_rejection_probability(
            nc, nt, thresholds, Fraction(c, grid), Fraction(t, grid)
        )

    while pending:
        low, high = pending.pop()
        evaluated += 1
        if upper:
            valid = probability(low, min(grid, high + shift)) <= target
        else:
            valid = probability(high, low + shift) >= target
        if valid:
            cells.append(high)
            continue
        middle = (low + high) // 2
        # This point is in the actual domain, so a violation is an exact witness.
        treatment = min(grid, middle + shift)
        actual = probability(middle, treatment)
        if (upper and actual > target) or (not upper and actual < target):
            return DomainBound(
                "violated", witness=(Fraction(middle, grid), Fraction(treatment, grid))
            )
        if evaluated >= MAX_CELLS:
            return DomainBound("undecided")
        if high - low <= 1:
            uncertain = True
            continue
        pending.extend(((middle, high), (low, middle)))
    return DomainBound("undecided") if uncertain else DomainBound("met", tuple(cells))


@lru_cache(maxsize=128)
def evaluate(nc, nt, alpha, negligible, meaningful, ceiling, minimum):
    bounds = fisher_bounds(nc, nt, alpha)
    thresholds = _thresholds(nc, nt, bounds)
    # The kernel also checks this shape and equality with Fisher's rejection region.
    monotone = all(a <= b for a, b in zip(thresholds, thresholds[1:], strict=False))
    agrees = all(
        (x < bounds[x + y]) == (y >= thresholds[x]) for x in range(nc + 1) for y in range(nt + 1)
    )
    if not monotone or not agrees:
        unknown = DomainBound("undecided")
        return bounds, thresholds, unknown, unknown
    upper = _check_domain(nc, nt, thresholds, negligible, ceiling, upper=True)
    lower = _check_domain(nc, nt, thresholds, meaningful, minimum, upper=False)
    return bounds, thresholds, upper, lower


def classify_candidate(nc: int, nt: int, alpha: Fraction, domain, minimum: Fraction) -> dict:
    _, _, upper, lower = evaluate(
        nc,
        nt,
        alpha,
        domain.negligible_difference,
        domain.meaningful_difference,
        domain.maximum_negligible_rejection,
        minimum,
    )
    result = {"status": "undecided"}
    if upper.status == lower.status == "met":
        result = {"status": "admissible"}
    else:
        for constraint, bound in (("negligible_rejection", upper), ("meaningful_power", lower)):
            if bound.witness is not None:
                pc, pt = bound.witness
                result = {
                    "status": "refuted",
                    "constraint": constraint,
                    "p_control": str(pc),
                    "p_treatment": str(pt),
                }
                break
    return {"n_control": nc, "n_treatment": nt, "result": result}


def summarize_classifications(rows: list[dict]) -> dict:
    """Contiguous runs of equally classified control-arm sizes, and justified extrema."""
    groups: dict[str, list[list[int]]] = {
        status: [] for status in ("admissible", "refuted", "undecided")
    }
    for status, run in groupby(rows, key=lambda row: row["result"]["status"]):
        sizes = [row["n_control"] for row in run]
        groups[status].append([sizes[0], sizes[-1]])

    def extreme(ordered):
        for row in ordered:
            status = row["result"]["status"]
            if status != "refuted":
                return row["n_control"] if status == "admissible" else None
        return None

    return {
        "admissible_ranges": groups["admissible"],
        "refuted_ranges": groups["refuted"],
        "undecided_ranges": groups["undecided"],
        "range_complete": not groups["undecided"],
        "minimum_admissible": extreme(rows),
        "maximum_admissible": extreme(reversed(rows)),
    }


def format_ranges(ranges: list[list[int]]) -> str:
    return ", ".join(str(lo) if lo == hi else f"{lo}–{hi}" for lo, hi in ranges) or "none"


def global_ceiling(alpha: Fraction, domain, ratio: int) -> tuple[int, int, str]:
    """Find a certified exclusion threshold via a binomial tail or reciprocal bound."""
    negligible, ceiling = domain.negligible_difference, domain.maximum_negligible_rejection
    if negligible <= 0 or ceiling >= 1:
        raise ValueError(
            "A global ceiling needs a positive negligible difference and ceiling below 1."
        )
    base = Fraction(ratio, ratio + 1)
    critical, power = 1, base
    while power > alpha:
        critical += 1
        power *= base
    a, d = negligible.numerator, negligible.denominator
    for control in range(1, MAX_PER_ARM // ratio + 2):
        n = ratio * control
        if n < critical:
            continue
        lower = sum(comb(n, j) * a**j * (d - a) ** (n - j) for j in range(critical))
        if Fraction(d**n - lower, d**n) > ceiling:
            return control, critical, "exact_tail"
    threshold = (Fraction(critical) / (negligible * (1 - ceiling)) - 1) / ratio
    return max(1, threshold.numerator // threshold.denominator + 1), critical, "analytic"


def summarize_global_classifications(rows: list[dict], first_excluded: int) -> dict:
    summary = summarize_classifications(rows)
    gap = len(rows) + 1
    if gap < first_excluded:
        undecided = summary["undecided_ranges"]
        if undecided and undecided[-1][1] == gap - 1:
            undecided[-1][1] = first_excluded - 1
        else:
            undecided.append([gap, first_excluded - 1])
        summary["range_complete"] = False
        summary["maximum_admissible"] = None
    return summary


def run_classification(report: dict, subject, *, verify: bool) -> dict:
    analysis, target = planned_analysis(subject), subject.target
    space = subject.candidates
    if analysis.alpha > target.maximum_typeI:
        return unmet(
            report,
            "planning",
            "typeI_target_not_established",
            "The analysis's level exceeds the requested Type I error bound.",
        )
    global_search = isinstance(space, GlobalCandidatesIR)
    extra = {}
    if global_search:
        first, critical, method = global_ceiling(analysis.alpha, target.at, space.ratio)
        low, high = 1, min(first - 1, space.classification_limit)
        extra = {
            "first_excluded": first,
            "global_upper_bound": first - 1,
            "critical": critical,
            "ceiling_method": method,
            "classification_limit": space.classification_limit,
        }
    else:
        low, high = space.min_per_arm, space.max_per_arm
    rows = [
        classify_candidate(n, n * space.ratio, analysis.alpha, target.at, target.minimum)
        for n in range(low, high + 1)
    ]
    summary = (
        summarize_global_classifications(rows, first)
        if global_search
        else summarize_classifications(rows)
    )
    report["calculation"] = {
        "classifications": rows,
        **summary,
        **extra,
        "min_per_arm": low,
        "max_per_arm": high,
        "candidates_evaluated": len(rows),
        "undecided_candidates": sum(hi - lo + 1 for lo, hi in summary["undecided_ranges"]),
    }
    report["decision"] = "range_classified"
    report["target_property"] += (
        f" Admissible control-arm sizes: {format_ranges(summary['admissible_ranges'])}."
        f" Refuted: {format_ranges(summary['refuted_ranges'])}."
        f" Undecided: {format_ranges(summary['undecided_ranges'])}."
    )
    if global_search:
        report["target_property"] += f" Every control-arm size >= {first} is refuted."
    for extremum in ("minimum_admissible", "maximum_admissible"):
        if summary[extremum] is not None:
            report["target_property"] += (
                f" {extremum.replace('_', ' ').capitalize()} control-arm size: {summary[extremum]}."
            )
    return certified(report) if verify else report


def describe(subject) -> dict:
    target, analysis = subject.target, planned_analysis(subject)
    domain = target.at
    goal = (
        f"Type I error <= {target.maximum_typeI} under p_treatment <= p_control; "
        f"rejection probability <= {domain.maximum_negligible_rejection} whenever "
        f"p_treatment - p_control <= {domain.negligible_difference}; "
        f"power >= {target.minimum} whenever p_treatment - p_control >= "
        f"{domain.meaningful_difference}, for every admissible pair of rates."
    )
    if isinstance(subject, FeasibilityIR):
        model = analysis.plan.model
        text = f"Arm sizes ({model.n_control}, {model.n_treatment}) give {goal}"
    else:
        space = subject.candidates
        if isinstance(space, GlobalCandidatesIR):
            text = (
                f"Certify a global upper bound on admissible sizes with {space.ratio} "
                f"treatments per control against {goal} Classify the finite prefix "
                f"up to {space.classification_limit} controls."
            )
        elif subject.classify:
            text = (
                f"Classify every candidate with {space.ratio} treatments per control and "
                f"{space.min_per_arm} to {space.max_per_arm} controls against {goal} "
                "Check admissible and refuted classifications; undecided rows make no "
                "statistical assertion."
            )
        else:
            text = (
                f"Some size with {space.ratio} treatments per control and "
                f"{space.min_per_arm} to {space.max_per_arm} controls gives {goal}"
            )
    report = planning_report(
        "risk_difference_domain",
        text,
        [
            *planning_assumptions("greater")[:3],
            "The declared risk differences specify continuous planning domains.",
        ],
    )
    report["references"] = [
        "Related framework: Nakamura, S. (2026). Identifying Feasible Sample Sizes "
        "from Incomplete Design Information. Stats, 9(5), 105. "
        "https://doi.org/10.3390/stats9050105."
    ]
    return report


def run(report: dict, subject, *, verify: bool) -> dict:
    if getattr(subject, "classify", False):
        return run_classification(report, subject, verify=verify)
    analysis, target = planned_analysis(subject), subject.target
    domain = target.at
    fixed = isinstance(subject, FeasibilityIR)
    model = analysis.plan.model
    sizes = (
        [(model.n_control, model.n_treatment)]
        if fixed
        else (
            (n, n * subject.candidates.ratio)
            for n in range(subject.candidates.min_per_arm, subject.candidates.max_per_arm + 1)
        )
    )
    typeI_met = analysis.alpha <= target.maximum_typeI
    evaluated, undecided = 0, 0
    calculation = {}
    report["decision"] = "undecided"
    for nc, nt in sizes:
        evaluated += 1
        _, _, upper, lower = evaluate(
            nc,
            nt,
            analysis.alpha,
            domain.negligible_difference,
            domain.meaningful_difference,
            domain.maximum_negligible_rejection,
            target.minimum,
        )
        calculation = {
            "n_control": nc,
            "n_treatment": nt,
            "total_sample_size": nc + nt,
            "typeI_bound": fraction_record(analysis.alpha),
            "typeI_target_met": typeI_met,
            "negligible_rejection_status": upper.status,
            "domain_power_status": lower.status,
            "power_target_met": lower.status == "met",
            "negligible_target_met": upper.status == "met",
        }
        if upper.status == "met":
            calculation["negligible_rejection_upper_bound"] = fraction_record(
                domain.maximum_negligible_rejection
            )
        if lower.status == "met":
            calculation["domain_power_lower_bound"] = fraction_record(target.minimum)
        for name, bound in (("negligible", upper), ("meaningful", lower)):
            if bound.witness:
                calculation[f"{name}_witness"] = [str(rate) for rate in bound.witness]
        if typeI_met and upper.status == lower.status == "met":
            report["decision"] = "target_met"
            break
        violated = "violated" in (upper.status, lower.status)
        undecided += int(not violated)
        if fixed:
            report["decision"] = "target_not_met" if violated else "undecided"
    else:
        if not fixed:
            report["decision"] = "undecided" if undecided else "no_feasible_candidate"
            calculation = {"power_target_met": False, "typeI_target_met": typeI_met}
    if not fixed:
        calculation["min_per_arm"] = subject.candidates.min_per_arm
        calculation["max_per_arm"] = subject.candidates.max_per_arm
        calculation["candidates_evaluated"] = evaluated
        calculation["undecided_candidates"] = undecided
        if report["decision"] == "target_met":
            report["target_property"] += f" Selected arm sizes are ({nc}, {nt})."
    report["calculation"] = calculation
    if verify:
        if report["decision"] == "target_met":
            return certified(report)
        if report["decision"] == "target_not_met":
            return unmet(
                report,
                "planning",
                "domain_bound_not_met",
                "An exact rejection probability violates a requested domain bound.",
            )
        if report["decision"] == "no_feasible_candidate":
            return unmet(
                report,
                "planning",
                "no_feasible_candidate",
                "Every candidate in the range violates a domain bound.",
            )
        return unmet(
            report,
            "planning",
            "domain_bounds_undecided",
            "The finite subdivision did not settle all requested domain bounds.",
        )
    return report
