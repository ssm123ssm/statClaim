import shutil
from fractions import Fraction
from pathlib import Path

import pytest

from statclaim.derivation_checker import check_derivation
from statclaim.language_compiler import compile_source
from statclaim.language_printer import program_source
from statclaim.language_runner import check_source
from statclaim.language_syntax import Source
from statclaim.lean_translation.data import declarations, verify_claims

ROOT = Path(__file__).resolve().parents[1]
EXAMPLE = ROOT / "examples/binomial_two_sided.stat"


def source() -> Source:
    return Source(EXAMPLE.read_text(), str(EXAMPLE))


def test_the_two_sided_exact_test_binds_a_point_null():
    compiled = compile_source(source())
    assert not compiled.diagnostics
    assert all(not check_derivation(d.to_dict()) for d in compiled.derivations)
    third, half = (request.claim.guarantee for request in compiled.program.requests)
    assert (third.null, third.bound, third.scope) == (
        "response rate = 1/3",
        Fraction(1, 20),
        "finite_sample",
    )
    assert half.null == "response rate = 1/2"
    canonical = compiled.program.to_dict()
    assert verify_claims(canonical)[0]["subject"]["test"] == "binomial_two_sided_test"
    printed = compile_source(Source(program_source(canonical)))
    assert not printed.diagnostics
    assert declarations(printed.program.to_dict()) == declarations(canonical)
    assert verify_claims(printed.program.to_dict()) == verify_claims(canonical)


def test_the_null_rate_must_be_interior():
    text = EXAMPLE.read_text().replace("null_rate=1/3", "null_rate=1")
    compiled = compile_source(Source(text, "bad.stat"))
    assert any(d.code == "domain" for d in compiled.diagnostics)


@pytest.mark.lean
@pytest.mark.skipif(not shutil.which("lake"), reason="Lean required")
def test_lean_proves_both_claims(tmp_path):
    report = check_source(source(), project=ROOT, output=tmp_path / "two-sided")
    assert [request["status"] for request in report["requests"]] == ["verified", "verified"]
