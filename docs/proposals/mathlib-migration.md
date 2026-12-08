# Mathlib-inspired architecture

Status: in progress. Step 2 done.

## Aim

Extending StatClaim should resemble contributing to Mathlib. A contributor defines a
test, proves its properties, and inherits the guarantees that follow from them. Adding a
method should not require editing the core syntax, encoding, soundness proof or method
dispatch. Researchers using the DSL or the studio never need Lean, and existing
programs, certificates and studio links keep working.

## Baseline

Before this work, each new method touched 30–39 files: the likelihood-ratio test
(`25b91f2`) 39, the unequal-arm Wald test (`57c172c`) 30, the one-sample Wald test
(`f2bed08`) 35. Each edited the same core Lean files (`Syntax`, `Encode`, `Injective`,
`Contracts`, `Exact`, `Soundness`, `Theorems`) and about 15 Python files. Single tests
had method-specific constructors (`fisher`, `exact` with seven kinds, `exactStudy` with
five, `randomised`, `oneSample`, `oneSampleScore`, `oneSampleWald`, `twoStage`).

## Principles

1. **Contributing means proving a property.** A few property classes, each consumed by
   a generic Type I theorem.
2. **Abstractions grow from duplication**, not from an up-front taxonomy.
3. **Fixed statements, searched proofs.** Trusted code fixes each claim's statement;
   instances and tactics only supply proofs.
4. **One declaration, everything else derived.** One registry entry per method
   generates its Lean dispatch and drives the Python writer.
5. **Migrate by proof.** The frozen statements in
   `tests/fixtures/lean_semantics/Agreement.lean` and the reference statements in
   `tests/lean/SemanticsReference.lean` are kernel-checked equivalences between the
   old and new meaning of every pinned program.
6. **The library stands alone.** Foundations import only Mathlib and each other.
7. **Lean's own documentation**: doc-gen4 and a blueprint.

## Steps

1. Baseline: above.
2. Layering (done): `StatClaim/Foundations/` holds distributions, finite p-values,
   grids, Horner evaluation and polynomial bounds, and imports only Mathlib.
   `scripts/check_lean_layers.py` checks every layer's imports in `make lean-check`, and
   that `StatClaim.lean` imports the whole library.
3. Property classes.
4. One registry for methods.
5. Consolidate the method-specific constructors.
6. Demonstrate with a new method.
7. Documentation.
