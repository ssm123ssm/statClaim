"""Global admissible size certificates for one-sided Fisher designs."""

import shutil
import subprocess
from fractions import Fraction as F
from pathlib import Path

import pytest

from statclaim.language_compiler import compile_source
from statclaim.language_runner import check_source
from statclaim.language_syntax import Source
from statclaim.lean_translation import certificate
from statclaim.verification import recheck_certificate

ROOT = Path(__file__).resolve().parents[1]
EXAMPLE = (ROOT / "examples/global_admissible_sample_sizes.stat").read_text()
NEEDS_LEAN = pytest.mark.skipif(not shutil.which("lake"), reason="Lean required")


def source(text=EXAMPLE):
    return Source(text, "global.stat")


def run(tmp_path, text=EXAMPLE, *, verify=False):
    kwargs = {} if verify else {"operations": ("calculate",)}
    report = check_source(source(text), project=ROOT, output=tmp_path, **kwargs)
    assert report["status"] == ("verified" if verify else "calculated"), report["diagnostics"]
    return report


def limited(limit, text=EXAMPLE):
    return text.replace(
        "analysis=analysis, target=target)",
        f"analysis=analysis, target=target, classification_limit={limit})",
    )


def test_global_range_and_limited_prefix(tmp_path):
    calculation = run(tmp_path / "full")["values"]["assessed"]["calculation"]
    assert calculation["first_excluded"] == 18
    assert calculation["global_upper_bound"] == 17
    assert calculation["ceiling_method"] == "exact_tail"
    assert calculation["admissible_ranges"] == [[6, 12], [16, 16]]
    assert calculation["minimum_admissible"] == 6
    assert calculation["maximum_admissible"] == 16
    assert calculation["range_complete"]
    partial = run(tmp_path / "partial", limited(8))["values"]["assessed"]["calculation"]
    assert partial["minimum_admissible"] == 6
    assert partial["maximum_admissible"] is None
    assert partial["undecided_ranges"] == [[9, 17]]
    assert partial["undecided_candidates"] == 9
    assert partial["first_excluded"] == 18
    assert not partial["range_complete"]


@pytest.mark.parametrize(
    "old,new",
    [
        ("negligible_difference=1/5", "negligible_difference=0"),
        ("maximum_negligible_rejection=1/4", "maximum_negligible_rejection=1"),
        ("target=target)", "target=target, treatment_per_control=0)"),
        ("target=target)", "target=target, classification_limit=-1)"),
    ],
)
def test_invalid_global_targets(old, new):
    assert compile_source(source(EXAMPLE.replace(old, new))).status == "invalid"


@pytest.mark.lean
@NEEDS_LEAN
def test_global_certificate_and_replay(tmp_path):
    report = run(tmp_path / "full", verify=True)
    evidence = report["values"]["checked"]["evidence"]
    properties = " ".join(evidence["established_properties"])
    assert "every size above the certified global upper bound is inadmissible" in properties
    assert "minimum admissible size" in properties
    assert "maximum admissible size" in properties
    bundle = Path(evidence["certificate"]["directory"])
    assert recheck_certificate(bundle, project=ROOT)["kind"] == "statclaim_program_certificate"
    partial = run(tmp_path / "partial", limited(8), verify=True)
    properties = " ".join(partial["values"]["checked"]["evidence"]["established_properties"])
    assert "minimum admissible size" in properties
    assert "maximum admissible size" not in properties
    assert "every size above the certified global upper bound is inadmissible" in properties


@pytest.mark.lean
@NEEDS_LEAN
@pytest.mark.parametrize("ratio,analytic", [(2, False), (1, True)])
def test_ceiling_only_certificate(tmp_path, ratio, analytic):
    text = limited(0).replace(
        "classification_limit=0", f"classification_limit=0, treatment_per_control={ratio}"
    )
    if analytic:
        text = text.replace("negligible_difference=1/5", "negligible_difference=1/100000")
    report = run(tmp_path / "ceiling", text, verify=True)
    calculation = report["values"]["assessed"]["calculation"]
    assert calculation["classifications"] == []
    assert calculation["minimum_admissible"] is None
    assert calculation["maximum_admissible"] is None
    assert calculation["undecided_ranges"] == [[1, calculation["global_upper_bound"]]]
    assert calculation["ceiling_method"] == ("analytic" if analytic else "exact_tail")
    if analytic:
        assert F(calculation["critical"]) < (ratio * calculation["first_excluded"] + 1) * F(
            1, 100000
        ) * F(3, 4)


@pytest.mark.lean
@NEEDS_LEAN
def test_false_global_ceiling_fails_kernel(tmp_path):
    inputs = certificate.payload(source(limited(0)), ROOT)
    inputs["reported"][0]["first_excluded"] = 1
    proof = tmp_path / "Proof.lean"
    proof.write_text(certificate.proof(inputs, "0" * 64))
    result = subprocess.run(
        ["lake", "env", "lean", str(proof)], cwd=ROOT, text=True, capture_output=True, timeout=120
    )
    assert result.returncode != 0
    assert "decide" in result.stdout + result.stderr
