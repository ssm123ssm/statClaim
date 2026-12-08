"""Pure, versioned design and request goals shared by Studio and language clients.

Inspection describes obligations, never execution. Only execution_results may attach
results, and clients must match the complete source snapshot before displaying them.
"""

from collections import Counter
from dataclasses import fields, is_dataclass
from fractions import Fraction
from hashlib import sha256

from statclaim.derivation_checker import check_derivation
from statclaim.derivations import derive_program
from statclaim.language import (
    CalculationResultIR,
    FieldIR,
    ProgramIR,
    ValueType,
    VerificationResultIR,
    normalize,
)
from statclaim.language.elaborate import references
from statclaim.language.ir import BindingIR, is_deferred
from statclaim.language_compiler import Compilation, requirements
from statclaim.language_fields import fields_for, project
from statclaim.language_inspection import inspect_request
from statclaim.language_syntax import Call, Diagnostic, FieldAccess, ListExpr, Source, parse
from statclaim.lean_translation.table import TABLE, InLean, NotInLean

DESIGN_GOAL = (
    "The declared components form a compatible design under the stated assumptions "
    "and supported statistical contracts."
)
SCOPE = (
    "Checks concern the study as specified. Real-world assumptions and scientific "
    "suitability require researcher judgment. Untranslated or cited guarantees "
    "do not become Lean proofs."
)


def _unique(items):
    return list(dict.fromkeys(items))


def _calls(expression):
    match expression:
        case Call(name=name, arguments=arguments):
            yield name
            for argument in arguments:
                yield from _calls(argument.value)
        case FieldAccess(subject=subject):
            yield from _calls(subject)
        case ListExpr(items=items):
            for item in items:
                yield from _calls(item)


def inspect_goals(source: Source, compilation: Compilation) -> dict:
    """Describe the whole study, declarations and explicit requests without running them."""
    program = compilation.program
    statements, _ = parse(source)
    bindings = {b.name: b for b in program.bindings}
    contracts = {d.name: d.to_dict() for d in compilation.derivations}
    nested_contracts = {}
    covered = {id(b.value) for b in program.bindings if b.name in contracts}
    seen: set[int] = set()

    def nested(value, name, span):
        # An analysis may be written inside a claim or an observation without its
        # own `let`. It still contributes design obligations and assumptions.
        if id(value) in seen or id(value) in covered:
            return []
        seen.add(id(value))
        found = derive_program(
            ProgramIR(program.modules, (BindingIR(name, value, span, (), ()),), ())
        )
        if found:
            return [d.to_dict() for d in found]
        children = []
        if is_dataclass(value) and not isinstance(value, type):
            children = [(f.name, getattr(value, f.name)) for f in fields(value)]
        elif isinstance(value, tuple):
            children = [(str(i), v) for i, v in enumerate(value)]
        return [d for field, child in children for d in nested(child, name + "." + field, span)]

    for bound_value in program.bindings:
        nested_contracts[bound_value.name] = nested(
            bound_value.value, bound_value.name, bound_value.span
        )
    declarations = []
    assumptions = []
    obligations = []
    coverage = []
    for statement in statements:
        name = getattr(statement, "name", None)
        if name is None or statement.expression is None:
            continue
        binding = bindings.get(name)
        derivations = [contracts[name]] if name in contracts else nested_contracts.get(name, [])
        derivation = derivations[0] if derivations else None
        problems = []
        for contract in derivations:
            assumptions.extend(contract["assumptions"])
            for item in contract["obligations"]:
                obligations.append(
                    {
                        **Diagnostic(
                            item["code"], item["statement"], statement.span, "obligation"
                        ).to_dict(),
                        "declaration": name,
                    }
                )
            current_problems = check_derivation(contract)
            problems.extend(current_problems)
            for message in current_problems:
                obligations.append(
                    Diagnostic("contract_derivation", message, statement.span).to_dict()
                )
        value = binding.value if binding else None
        field_values = {}
        if binding:
            for field in fields_for(value):
                projected = project(value, field, binding.span, program.requests)
                if isinstance(projected, (str, int, Fraction, bool)):
                    field_values[field] = str(projected)
                elif isinstance(projected, FieldIR):
                    field_values[field] = "available after execution"
        for constructor in _unique(_calls(statement.expression)):
            entry = TABLE.get(constructor)
            if (
                isinstance(entry, NotInLean)
                or isinstance(entry, InLean)
                and entry.role == "premise"
            ):
                coverage.append(
                    {
                        "declaration": name,
                        "constructor": constructor,
                        "note": entry.reason
                        if isinstance(entry, NotInLean)
                        else "The statistical guarantee enters as a cited or declared premise.",
                    }
                )
        kind = (
            value.value_type
            if isinstance(value, FieldIR)
            else ValueType("list" if isinstance(value, tuple) else type(value))
        )
        declarations.append(
            {
                "name": name,
                "type": kind.label if binding else "incomplete or invalid",
                "source": statement.span.to_dict(),
                "dependencies": list(binding.dependencies)
                if binding
                else references(statement.expression)
                if statement.expression is not None
                else [],
                "fields": {
                    field: ValueType(
                        spec.kind,
                        spec.optional or (isinstance(value, FieldIR) and value.value_type.optional),
                    ).label
                    for field, spec in fields_for(value).items()
                }
                if binding
                else {},
                "contract": derivation,
                "contracts": derivations,
                "contract_checked": bool(derivation and not problems),
                "valid": binding is not None,
                "field_values": field_values,
            }
        )

    def closure(names):
        seen = set()
        pending = list(names)
        while pending:
            name = pending.pop()
            if name in seen:
                continue
            seen.add(name)
            if name in bindings:
                pending.extend(bindings[name].dependencies)
        return [d["name"] for d in declarations if d["name"] in seen]

    counts: Counter = Counter()
    goals = []
    for index, request in enumerate(program.requests, 1):
        results = [
            b.name
            for b in program.bindings
            if isinstance(b.value, (VerificationResultIR, CalculationResultIR))
            and b.value.request_id == index
        ]
        # Result names survive upstream edits and reordering. Inline requests use their
        # operation and named subject, rather than their changing source coordinates.
        key = ":".join(
            [request.operation, *(results[:1] or [request.claim.kind, request.claim.name])]
        )
        counts[key] += 1
        identifier = f"request:{key}:{counts[key]}"
        request_statement = next(
            (
                s
                for s in statements
                if s.span.line <= request.span.line <= s.span.end_line and s.expression is not None
            ),
            None,
        )
        dependencies = (
            closure(references(request_statement.expression))
            if request_statement and request_statement.expression is not None
            else []
        )
        details = inspect_request(request)
        needed = [d.to_dict() for d in requirements(program, request)]
        assumptions.extend(details.get("required_assumptions", []))
        goals.append(
            {
                "id": identifier,
                "request_id": index,
                "operation": request.operation,
                "names": results,
                "subject": request.claim.name,
                "kind": request.claim.kind,
                "title": results[0]
                if results
                else f"{request.operation} {request.claim.kind}({request.claim.name})",
                "goal": details.get("target_property", request.claim.kind),
                "expression": source.text[
                    source.line_starts[request.span.line - 1]
                    + request.span.column
                    - 1 : source.line_starts[request.span.end_line - 1]
                    + request.span.end_column
                    - 1
                ].strip(),
                "scope": request.claim.scope,
                "source": request.span.to_dict(),
                "dependencies": dependencies,
                "assumptions": details.get("required_assumptions", []),
                "requirements": needed,
                "status": "blocked" if needed else "ready",
                "claim": normalize(request.claim),
            }
        )
    # Compiler errors concern the specification; request-specific unmet guarantees
    # remain with their request instead of being mistaken for incompatible designs.
    errors = [d.to_dict() for d in compilation.diagnostics if d.severity == "error"]
    design_requirements = [*errors, *obligations]
    unique = {}
    for item in design_requirements:
        requirement_key = (
            item["code"],
            item["message"],
            item["source"]["line"],
            item["source"]["column"],
        )
        unique[requirement_key] = item

    def contains(span, position):
        return (
            (span["line"], span["column"])
            <= (position["line"], position["column"])
            <= (span["end_line"], span["end_column"])
        )

    available: list[str] = []
    for declaration in declarations:
        name = declaration["name"]
        earlier = set(available)
        declaration["available"] = list(available)
        declaration["available_dependencies"] = [
            dependency for dependency in declaration["dependencies"] if dependency in earlier
        ]
        declaration["unavailable_dependencies"] = [
            dependency for dependency in declaration["dependencies"] if dependency not in earlier
        ]
        relevant = {name, *(n for n in closure(declaration["dependencies"]) if n in earlier)}
        local_requirements = [
            item
            for item in unique.values()
            if item.get("declaration") in relevant
            or any(
                d["name"] in relevant and contains(d["source"], item["source"])
                for d in declarations
            )
        ]
        local_contracts = [
            contract for d in declarations if d["name"] in relevant for contract in d["contracts"]
        ]
        declaration["local_goal"] = {
            "id": f"declaration:{name}",
            "kind": "declaration",
            "title": f"Compatibility of {name}",
            "goal": f"{name} is well formed and its inputs satisfy the supported "
            "compatibility and applicability contracts.",
            "status": "ready" if declaration["valid"] and not local_requirements else "blocked",
            "source": declaration["source"],
            "requirements": local_requirements,
            "assumptions": _unique(a for c in local_contracts for a in c["assumptions"]),
            "coverage_notes": [item for item in coverage if item["declaration"] in relevant],
        }
        declaration["requests_here"] = [
            g["id"] for g in goals if contains(declaration["source"], g["source"])
        ]
        declaration["dependents"] = [d["name"] for d in declarations if name in d["dependencies"]]
        declaration["goals"] = [
            g["id"] for g in goals if name in g["dependencies"] or name in g["names"]
        ]
        if declaration["valid"]:
            available.append(name)
    return {
        "schema_version": 1,
        "source_sha256": sha256(source.text.encode("utf-8")).hexdigest(),
        "scope_note": SCOPE,
        "design": {
            "id": "design",
            "title": "Whole-design validity",
            "goal": DESIGN_GOAL,
            "status": "blocked"
            if design_requirements
            else "ready"
            if declarations
            else "incomplete",
            "requirements": list(unique.values()),
            "assumptions": _unique(assumptions),
            "declarations": len(declarations),
            "contracts": len(contracts) + sum(map(len, nested_contracts.values())),
            "checks": [
                "Types, references and parameter domains",
                "Model, hypothesis and analysis compatibility",
                "Known sampling and composition requirements",
            ],
            "coverage_notes": coverage,
        },
        "requests": goals,
        "declarations": declarations,
        "diagnostics": [d.to_dict() for d in compilation.diagnostics],
    }


def execution_results(source: Source, compilation: Compilation, report: dict) -> dict:
    """Normalize explicit run results for either UI; never infer a proof from inspection."""
    goals = inspect_goals(source, compilation)
    lean = report.get("lean") or {}
    status = goals["design"]["status"]
    if status == "ready":
        status = {"checked": "checked", "failed": "backend_error"}.get(
            lean.get("status", ""), "not_checked"
        )
    design = {
        "status": status,
        "message": lean.get("message")
        or (
            "Lean checked the translated contract facts; assumptions and coverage remain explicit."
            if lean.get("status") == "checked"
            else "Live checks only; no whole-design Lean check was completed."
        ),
        "contract_facts": lean.get("contract_facts", 0),
        "certificate": lean.get("certificate_directory"),
        "requirements": goals["design"]["requirements"],
    }
    requests = {}
    for goal in goals["requests"]:
        result = next(
            (r for r in report["requests"] if r["request_id"] == goal["request_id"]), None
        )
        if result is None:
            continue
        details = result.get("report") or {}
        value = result.get("value") or {}
        requests[goal["id"]] = {
            "status": value.get("status") or result["status"],
            "claim": goal["claim"],
            "message": (details.get("verification") or {}).get("message"),
            "established": details.get("established_properties") or [],
            "calculation": details.get("calculation"),
            "decision": details.get("decision"),
            "counterexample": details.get("counterexample"),
            "certificate": (details.get("certificate") or {}).get("file"),
        }
    design["outside_lean"] = lean.get("outside_lean", {})
    return {
        "source_sha256": goals["source_sha256"],
        "design": design,
        "requests": requests,
        "values": {
            b.name: report["values"][b.name]
            for b in compilation.program.bindings
            if is_deferred(b.value) and b.name in report.get("values", {})
        },
    }
