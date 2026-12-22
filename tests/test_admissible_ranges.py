"""Exhaustive finite risk-difference ranges, including gaps and certified witnesses."""

import shutil
import subprocess
from fractions import Fraction as F
from pathlib import Path

import pytest

from statclaim import domain_planning
from statclaim.derivation_checker import check_derivation
from statclaim.language_compiler import compile_source
from statclaim.language_runner import check_source
from statclaim.language_syntax import Source
from statclaim.lean_translation import certificate
from statclaim.planning import fisher_rejection_probability
from statclaim.verification import recheck_certificate

ROOT = Path(__file__).resolve().parents[1]
EXAMPLE = (ROOT / "examples/admissible_sample_sizes.stat").read_text()
LEAN = pytest.mark.lean
NEEDS_LEAN = pytest.mark.skipif(not shutil.which("lake"), reason="Lean required")


def source(text=EXAMPLE):
    return Source(text, "admissible.stat")


def test_classifies_every_size_and_keeps_discrete_gaps(tmp_path):
    text = EXAMPLE + (
        "let minimum = assessed.calculation.minimum_admissible\n"
        "let ranges = assessed.calculation.admissible_ranges\n"
        "let rows = assessed.calculation.classifications\n"
    )
    report = check_source(
        source(text), project=ROOT, output=tmp_path / "run", operations=("calculate",)
    )
    calculation = report["values"]["assessed"]["calculation"]
    assert calculation["range_complete"]
    assert calculation["admissible_ranges"] == [[6, 12], [16, 16]]
    assert calculation["refuted_ranges"] == [[4, 5], [13, 15], [17, 18]]
    assert calculation["minimum_admissible"] == 6
    assert calculation["maximum_admissible"] == 16
    assert report["values"]["minimum"] == 6
    assert report["values"]["ranges"] == calculation["admissible_ranges"]
    assert report["values"]["rows"] == calculation["classifications"]
    rows = calculation["classifications"]
    assert [row["n_control"] for row in rows] == list(range(4, 19))
    for row in rows:
        result = row["result"]
        if result["status"] != "refuted":
            continue
        pc, pt = (F(result[key]) for key in ("p_control", "p_treatment"))
        risk = fisher_rejection_probability(
            row["n_control"], row["n_treatment"], F(1, 20), pc, pt, "greater"
        )
        if result["constraint"] == "negligible_rejection":
            assert pt - pc <= F(1, 5) and risk > F(1, 4)
        else:
            assert pt - pc >= F(3, 4) and risk < F(3, 4)


def test_unequal_allocation_is_enumerated(tmp_path):
    text = EXAMPLE.replace(
        "equal_arm_sizes(analysis=analysis, min_per_arm=4, max_per_arm=18)",
        "allocated_arm_sizes(analysis=analysis, min_control=4, max_control=8, "
        "treatment_per_control=2)",
    )
    report = check_source(
        source(text), project=ROOT, output=tmp_path / "allocated", operations=("calculate",)
    )
    rows = report["values"]["assessed"]["calculation"]["classifications"]
    assert [(row["n_control"], row["n_treatment"]) for row in rows] == [
        (n, 2 * n) for n in range(4, 9)
    ]


def test_unknown_rows_only_block_the_relevant_extremum():
    def summarize(statuses):
        rows = [
            {"n_control": n, "result": {"status": status}} for n, status in enumerate(statuses, 1)
        ]
        return domain_planning.summarize_classifications(rows)

    summary = summarize(["undecided", "admissible", "refuted"])
    assert summary["minimum_admissible"] is None
    assert summary["maximum_admissible"] == 2
    summary = summarize(["refuted", "admissible", "undecided", "admissible", "refuted"])
    assert summary["minimum_admissible"] == 2
    assert summary["maximum_admissible"] == 4
    assert not summary["range_complete"]
    assert summarize(["refuted", "refuted"])["minimum_admissible"] is None


def test_range_contract():
    compilation = compile_source(source())
    assert compilation.status == "elaborated"
    assert all(check_derivation(item.to_dict()) == [] for item in compilation.derivations)
    wrong = EXAMPLE.replace("at=domain", "at=binomial_rates(p_control=1/4, p_treatment=3/4)")
    assert compile_source(source(wrong)).status == "invalid"
    wrong = EXAMPLE.replace("fisher_one_sided", "fisher").replace(
        "proportion_difference_at_most(model=study, value=0)", "equal_proportions(model=study)"
    )
    assert compile_source(source(wrong)).status == "invalid"


@LEAN
@NEEDS_LEAN
def test_range_certifies_extrema_and_replays(tmp_path):
    report = check_source(source(), project=ROOT, output=tmp_path / "run")
    assert report["status"] == "verified", report["diagnostics"]
    evidence = report["values"]["checked"]["evidence"]
    properties = " ".join(evidence["established_properties"])
    assert "every refuted candidate has a checked violating parameter pair" in properties
    assert "minimum admissible size" in properties and "maximum admissible size" in properties
    bundle = Path(evidence["certificate"]["directory"])
    assert "DomainRangePlan.checkRows_cons_of" in (bundle / "Proof.lean").read_text()
    assert recheck_certificate(bundle, project=ROOT)["kind"] == "statclaim_program_certificate"
    allocated = EXAMPLE.replace(
        "equal_arm_sizes(analysis=analysis, min_per_arm=4, max_per_arm=18)",
        "allocated_arm_sizes(analysis=analysis, min_control=4, max_control=6, "
        "treatment_per_control=2)",
    )
    report = check_source(source(allocated), project=ROOT, output=tmp_path / "allocated")
    assert report["status"] == "verified", report["diagnostics"]


@LEAN
@NEEDS_LEAN
def test_partial_and_empty_ranges_still_have_checked_classifications(tmp_path, monkeypatch):
    impossible = EXAMPLE.replace("min_per_arm=4, max_per_arm=18", "min_per_arm=13, max_per_arm=15")
    report = check_source(source(impossible), project=ROOT, output=tmp_path / "empty")
    assert report["status"] == "verified", report["diagnostics"]
    calculation = report["values"]["assessed"]["calculation"]
    assert calculation["admissible_ranges"] == [] and calculation["range_complete"]
    assert calculation["minimum_admissible"] is None and calculation["maximum_admissible"] is None
    monkeypatch.setattr(domain_planning, "MAX_CELLS", 1)
    domain_planning.evaluate.cache_clear()
    try:
        partial = EXAMPLE.replace("min_per_arm=4, max_per_arm=18", "min_per_arm=4, max_per_arm=8")
        report = check_source(source(partial), project=ROOT, output=tmp_path / "partial")
        assert report["status"] == "verified", report["diagnostics"]
        calculation = report["values"]["assessed"]["calculation"]
        assert calculation["undecided_ranges"] and not calculation["range_complete"]
        assert (
            calculation["minimum_admissible"] is None and calculation["maximum_admissible"] is None
        )
    finally:
        domain_planning.evaluate.cache_clear()


@LEAN
@NEEDS_LEAN
@pytest.mark.parametrize("tamper", ["witness", "omitted_row"])
def test_kernel_rejects_incorrect_classification(tmp_path, tamper):
    inputs = certificate.payload(source(), ROOT)
    rows = inputs["reported"][0]["classifications"]
    if tamper == "witness":
        # At these meaningful rates Fisher's test rejects with probability one.
        rows[0]["result"].update(p_control="0", p_treatment="1")
    else:
        rows.pop(2)
    proof = tmp_path / "Proof.lean"
    proof.write_text(certificate.proof(inputs, "0" * 64))
    result = subprocess.run(
        ["lake", "env", "lean", str(proof)], cwd=ROOT, text=True, capture_output=True, timeout=120
    )
    assert result.returncode != 0
    assert "decide" in result.stdout + result.stderr
