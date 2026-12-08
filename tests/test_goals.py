"""Whole-design obligations and editor goals must not invent execution evidence."""

import subprocess
from fractions import Fraction
from pathlib import Path

import pytest

from statclaim.goal_inspection import execution_results, inspect_goals
from statclaim.language_compiler import compile_source
from statclaim.language_runner import check_source
from statclaim.language_syntax import Source
from statclaim.lsp import Server
from statclaim.lsp_features import Document

ROOT = Path(__file__).resolve().parents[1]
BASE = (ROOT / "tests/fixtures/fisher.stat").read_text()
DESIGN = BASE[: BASE.index("verify typeI")]


def inspect(text):
    source = Source(text, "study.stat")
    return inspect_goals(source, compile_source(source))


def test_design_goal_exists_without_explicit_requests_and_inspection_never_executes(monkeypatch):
    def forbidden(*_args, **_kwargs):
        pytest.fail("Inspection must not execute numerical or proof backends")

    monkeypatch.setattr(subprocess, "Popen", forbidden)
    monkeypatch.setattr("statclaim.language_runner.check_source", forbidden)
    monkeypatch.setattr("statclaim.report.fisher_exact", forbidden)
    goals = inspect(DESIGN)
    assert goals["design"]["status"] == "ready"
    assert goals["design"]["assumptions"]
    assert goals["design"]["contracts"] == 1
    assert goals["design"]["declarations"] == 4
    assert goals["requests"] == []
    assert "execution" not in goals
    analysis = next(d for d in goals["declarations"] if d["name"] == "analysis")
    assert analysis["field_values"]["alpha"] == "1/20"
    assert analysis["dependencies"] == ["plan", "null"]


def test_sampling_and_allocation_obligations_exist_without_verify_statements():
    adaptive = inspect(DESIGN.replace("fixed(", "adaptive("))
    assert adaptive["design"]["status"] == "blocked"
    assert "sampling_scope" in {d["code"] for d in adaptive["design"]["requirements"]}
    over = (ROOT / "examples/overallocated.stat").read_text()
    over = "\n".join(line for line in over.splitlines() if "verify" not in line)
    allocation = inspect(over)
    assert allocation["design"]["status"] == "blocked"
    assert "allocation" in {d["code"] for d in allocation["design"]["requirements"]}


def test_an_inline_analysis_contributes_to_the_implicit_goal_without_a_named_analysis():
    text = DESIGN.replace("let analysis = fisher(", "let claim = typeI(fisher(")
    text = text.replace("alpha=1/20)", "alpha=1/20))").replace("fixed(", "adaptive(")
    goals = inspect(text)
    assert goals["design"]["status"] == "blocked"
    assert goals["requests"] == []
    assert goals["design"]["assumptions"]
    assert any(d["code"] == "sampling_scope" for d in goals["design"]["requirements"])


@pytest.mark.parametrize(
    "suffix", ["let unfinished = fisher(", "let bad = missing", "let bad = 1 +"]
)
def test_incomplete_source_keeps_healthy_context_without_reusing_old_evidence(suffix):
    info = inspect(DESIGN + suffix)
    assert info["design"]["status"] == "blocked"
    assert "study" in [d["name"] for d in info["declarations"]]
    assert info["diagnostics"]
    assert info["source_sha256"] != inspect(DESIGN)["source_sha256"]


def test_failed_analysis_contract_has_a_source_and_an_invalid_context():
    info = inspect(DESIGN.replace("alpha=1/20", "alpha=2"))
    assert info["design"]["status"] == "blocked"
    analysis = next(d for d in info["declarations"] if d["name"] == "analysis")
    assert not analysis["valid"]
    assert any(
        d["code"] == "domain" and d["source"]["line"] == 9 for d in info["design"]["requirements"]
    )


def test_named_requests_keep_identity_after_upstream_edits_and_track_dependencies():
    text = (
        DESIGN
        + "let validity = typeI(analysis)\nlet checked = verify(validity)\nlet alias = checked\n"
    )
    first = inspect(text)
    changed = inspect(
        text.replace("alpha=1/20", "alpha=1/100").replace("let study", "let extra = 1\nlet study")
    )
    assert first["requests"][0]["id"] == changed["requests"][0]["id"]
    assert first["requests"][0]["names"] == ["checked", "alias"]
    assert "1/100" in changed["requests"][0]["goal"]
    assert set(first["requests"][0]["dependencies"]) == {
        "study",
        "plan",
        "null",
        "analysis",
        "validity",
    }
    assert next(d for d in first["declarations"] if d["name"] == "study")["goals"]


def test_calculation_and_simulation_requests_are_distinct_from_proofs():
    for name, operation in [
        ("examples/fisher_result.stat", "calculate"),
        ("examples/tutorial/28_simulated_power.stat", "simulate"),
    ]:
        goals = inspect((ROOT / name).read_text())
        assert any(g["operation"] == operation for g in goals["requests"])
        assert all(g["status"] in {"ready", "blocked"} for g in goals["requests"])
    cited = inspect((ROOT / "examples/t_test.stat").read_text())
    assert cited["design"]["coverage_notes"]
    assert "premise" in cited["design"]["coverage_notes"][0]["note"]


def test_empty_document_has_an_incomplete_design_goal():
    assert inspect("")["design"]["status"] == "incomplete"
    assert inspect("use sampling\n")["design"]["status"] == "incomplete"


def test_request_expression_preserves_multiline_and_unicode_source_locations():
    text = DESIGN + 'let label = "🧪"\nlet checked = verify(\n  typeI(analysis)\n).status\n'
    goals = inspect(text)
    assert goals["requests"][0]["expression"] == "verify(\n  typeI(analysis)\n)"


def test_local_compatibility_ignores_unrelated_later_errors_but_global_goal_does_not():
    original = inspect(DESIGN)
    later_error = inspect(DESIGN + "let later = missing\n")
    before = next(d for d in original["declarations"] if d["name"] == "analysis")
    after = next(d for d in later_error["declarations"] if d["name"] == "analysis")
    assert after["local_goal"] == before["local_goal"]
    assert after["local_goal"]["status"] == "ready"
    assert later_error["design"]["status"] == "blocked"
    assert after["available"] == ["study", "plan", "null"]


def test_a_future_declaration_never_becomes_a_local_input():
    info = inspect("let first = later\nlet later = 1\n")
    first, later = info["declarations"]
    assert first["local_goal"]["status"] == "blocked"
    assert first["available_dependencies"] == []
    assert first["unavailable_dependencies"] == ["later"]
    assert first["available"] == []
    assert later["available"] == []
    assert later["local_goal"]["status"] == "ready"


def test_local_goals_include_earlier_applicability_obligations_and_scope_requests():
    info = inspect(
        DESIGN.replace("fixed(", "adaptive(")
        + "let claim = typeI(analysis)\nlet checked = verify(claim)\n"
    )
    claim = next(d for d in info["declarations"] if d["name"] == "claim")
    assert claim["local_goal"]["status"] == "blocked"
    assert any(r["code"] == "sampling_scope" for r in claim["local_goal"]["requirements"])
    analysis = next(d for d in info["declarations"] if d["name"] == "analysis")
    assert analysis["requests_here"] == []
    checked = next(d for d in info["declarations"] if d["name"] == "checked")
    assert checked["requests_here"] == [info["requests"][0]["id"]]


def test_nested_request_in_a_projection_belongs_to_its_enclosing_declaration():
    info = inspect(DESIGN + "let status = verify(typeI(analysis)).status\n")
    result = info["declarations"][-1]
    assert result["requests_here"] == [info["requests"][0]["id"]]


def test_cursor_follows_multiline_declarations_and_inline_requests_with_utf16():
    text = "# 🧪\r\n" + BASE.replace("fisher(design=plan,", "fisher(\n design=plan,")
    document = Document("file:///study.stat", 7, text)
    info = document.goals(document.mapping.position(text.index("design=plan")))
    assert info["focus"] == "analysis"
    assert info["version"] == 7
    request = document.goals(document.mapping.position(text.index("verify typeI")))
    assert request["focus"] == request["requests"][0]["id"]
    assert document.goals({"line": 0, "character": 4})["focus"] is None


def test_lsp_goals_are_versioned_and_do_not_reuse_an_older_compilation():
    messages = []
    server = Server(messages.append)
    server.handle({"id": 1, "method": "initialize"})
    uri = "untitled:study.stat"
    server.handle(
        {
            "method": "textDocument/didOpen",
            "params": {"textDocument": {"uri": uri, "version": 2, "text": DESIGN}},
        }
    )
    server.handle({"id": 2, "method": "statclaim/goals", "params": {"textDocument": {"uri": uri}}})
    assert messages[-1]["result"]["design"]["status"] == "ready"
    server.handle(
        {
            "method": "textDocument/didChange",
            "params": {
                "textDocument": {"uri": uri, "version": 3},
                "contentChanges": [{"text": DESIGN.replace("fixed(", "adaptive(")}],
            },
        }
    )
    server.handle({"id": 3, "method": "statclaim/goals", "params": {"textDocument": {"uri": uri}}})
    assert messages[-1]["result"]["version"] == 3
    assert messages[-1]["result"]["design"]["status"] == "blocked"


def test_execution_failure_does_not_turn_a_compatible_design_into_a_false_claim():
    source = Source(BASE)
    compilation = compile_source(source)
    result = execution_results(
        source,
        compilation,
        {
            "lean": {"status": "checked", "contract_facts": 4},
            "requests": [
                {"request_id": 1, "status": "refuted", "report": {"counterexample": {"p": "1/2"}}}
            ],
        },
    )
    assert result["design"]["status"] == "checked"
    assert next(iter(result["requests"].values()))["status"] == "refuted"
    assert next(iter(result["requests"].values()))["counterexample"] == {"p": "1/2"}


def test_design_only_run_without_lean_never_invents_a_certificate(monkeypatch, tmp_path):
    monkeypatch.setattr("statclaim.language_runner.lean_available", lambda *_: False)
    report = check_source(Source(DESIGN), project=tmp_path)
    assert report["requests"] == []
    assert report["goal_results"]["design"]["status"] == "not_checked"
    assert not report["certificate_issued"]
    assert not list(tmp_path.iterdir())
    blocked = check_source(Source(DESIGN.replace("fixed(", "adaptive(")), project=tmp_path)
    assert blocked["status"] == "unresolved_obligation"
    assert any(d["code"] == "sampling_scope" for d in blocked["diagnostics"])


def test_a_projected_runtime_value_is_exposed_with_its_execution_snapshot(tmp_path):
    text = DESIGN + (
        "let counts = observe(analysis=analysis, control_successes=10, treatment_successes=30)\n"
        "let p = calculate(result(counts)).calculation.p_value\n"
    )
    report = check_source(Source(text), project=tmp_path, operations={"calculate"})
    assert report["goal_results"]["values"]["p"] == report["values"]["p"]
    assert 0 < Fraction(report["goal_results"]["values"]["p"]) < Fraction(1, 20)


@pytest.mark.lean
def test_design_only_file_gets_a_real_program_certificate(tmp_path):
    report = check_source(
        Source(DESIGN.replace("=100", "=3")), project=ROOT, output=tmp_path / "run"
    )
    assert report["requests"] == []
    assert report["backend_invoked"]
    assert report["certificate_issued"]
    assert report["goal_results"]["design"]["status"] == "checked"
    bundle = Path(report["goal_results"]["design"]["certificate"])
    assert (bundle / "certificate.json").is_file()


@pytest.mark.lean
def test_goal_demo_runs_proof_calculation_and_simulation_separately(tmp_path):
    path = ROOT / "examples/goal_view.stat"
    report = check_source(
        Source(path.read_text(), str(path)), project=ROOT, output=tmp_path / "demo"
    )
    goals = report["goal_results"]
    assert goals["design"]["status"] == "checked"
    proof, calculation, simulation = goals["requests"].values()
    assert proof["status"] == "verified" and proof["certificate"]
    assert calculation["status"] == "calculated" and not calculation["certificate"]
    assert calculation["calculation"]["p_value"]
    assert simulation["status"] == "simulated" and not simulation["certificate"]
    assert simulation["calculation"]["runs"] == 1000
    assert simulation["calculation"]["power_lower"]
