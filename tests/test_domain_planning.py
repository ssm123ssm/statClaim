"""Continuous risk-difference planning and whole-program proof coverage."""

import shutil
from fractions import Fraction as F
from pathlib import Path

import pytest

from statclaim.derivation_checker import check_derivation
from statclaim.domain_planning import evaluate
from statclaim.language_compiler import compile_source
from statclaim.language_runner import check_source
from statclaim.language_syntax import Source
from statclaim.planning import fisher_rejection_probability
from statclaim.verification import recheck_certificate

ROOT = Path(__file__).resolve().parents[1]
EXAMPLE = (ROOT / "examples/risk_difference_domain.stat").read_text()
TARGET = (F(1, 20), F(1, 20), F(3, 5), F(1, 10), F(4, 5))


def test_uniform_targets_and_opposing_size_constraints():
    _, _, upper, lower = evaluate(20, 20, *TARGET)
    assert upper.status == lower.status == "met"
    assert upper.cells[-1] == 20 * 1024
    assert lower.cells[-1] == 2 * 1024
    _, _, upper, lower = evaluate(5, 5, *TARGET)
    assert lower.status == "violated"
    pc, pt = lower.witness
    assert pt - pc >= TARGET[2]
    assert fisher_rejection_probability(5, 5, TARGET[0], pc, pt, "greater") < TARGET[4]
    _, _, upper, lower = evaluate(60, 60, *TARGET)
    assert upper.status == "violated"
    pc, pt = upper.witness
    assert pt - pc <= TARGET[1]
    assert fisher_rejection_probability(60, 60, TARGET[0], pc, pt, "greater") > TARGET[3]


def test_cell_budget_exhaustion_is_undecided(monkeypatch):
    from statclaim import domain_planning

    _, thresholds, _, _ = evaluate(20, 20, *TARGET)
    monkeypatch.setattr(domain_planning, "MAX_CELLS", 1)
    result = domain_planning._check_domain(20, 20, thresholds, TARGET[1], TARGET[3], upper=True)
    assert result.status == "undecided" and not result.cells and result.witness is None


def test_domain_contract_and_minimality():
    compilation = compile_source(Source(EXAMPLE))
    assert compilation.status == "elaborated"
    assert all(check_derivation(d.to_dict()) == [] for d in compilation.derivations)
    for bad in (
        EXAMPLE.replace("meaningful_difference=3/5", "meaningful_difference=1/20"),
        EXAMPLE.replace("sample_size(candidates=", "smallest_sample_size(candidates="),
    ):
        assert compile_source(Source(bad)).status == "invalid"


def test_fixed_and_search_calculations(tmp_path):
    report = check_source(
        Source(EXAMPLE), project=ROOT, output=tmp_path / "run", operations=("calculate",)
    )
    details = report["requests"][0]["report"]
    assert details["decision"] == "target_met"
    assert any("10.3390/stats9050105" in reference for reference in details["references"])
    assert details["calculation"]["domain_power_lower_bound"]["fraction"] == "4/5"
    assert details["calculation"]["negligible_rejection_upper_bound"]["fraction"] == "1/10"
    search = report["values"]["recommendation"]
    assert search["decision"] == "target_met"
    assert search["calculation"]["n_control"] == search["calculation"]["n_treatment"] == 10
    small = EXAMPLE.replace("n_control=20, n_treatment=20", "n_control=5, n_treatment=5")
    report = check_source(
        Source(small), project=ROOT, output=tmp_path / "small", operations=("calculate",)
    )
    assert report["requests"][0]["report"]["decision"] == "target_not_met"
    impossible = EXAMPLE.replace("min_per_arm=5, max_per_arm=20", "min_per_arm=5, max_per_arm=5")
    report = check_source(
        Source(impossible), project=ROOT, output=tmp_path / "impossible", operations=("calculate",)
    )
    assert report["values"]["recommendation"]["decision"] == "no_feasible_candidate"


@pytest.mark.lean
@pytest.mark.skipif(not shutil.which("lake"), reason="Lean required")
def test_domain_claims_replay(tmp_path):
    report = check_source(Source(EXAMPLE), project=ROOT, output=tmp_path / "run")
    assert report["status"] == "verified", report["diagnostics"]
    for name in ("checked", "sizing"):
        evidence = report["values"][name]["evidence"]
        assert evidence["grade"] == "proved"
        assert any("10.3390/stats9050105" in reference for reference in evidence["references"])
        assert "throughout the meaningful domain" in " ".join(evidence["established_properties"])
        assert "throughout the negligible domain" in " ".join(evidence["established_properties"])
    bundle = Path(report["values"]["sizing"]["evidence"]["certificate"]["directory"])
    assert recheck_certificate(bundle, project=ROOT)["kind"] == "statclaim_program_certificate"
