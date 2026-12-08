# Mathlib-inspired architecture

Status: done.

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

## Design

A registered method owns one canonical test key (`fisher`, `wald_test`,
`binomial_score_test`, ...); variants that share a key, such as the two-sided, one-sided
and margin forms of Fisher's test, are one method whose data records the variant. A
method supplies, in its own file under `StatClaim/Methods/`:

- its data (the declared design, null, level and parameters) and its canonical form;
- that the form determines the data (`form_injective`), using the encoding lemmas of
  `StatClaim/Spec/`;
- its contract, its Type I statement and check, and, when it can be refuted, a checked
  counterexample;
- when it can be a member of a combination, its law and rejection event as an
  `ExactModule`.

`StatClaim/Methods/Registry.lean` is generated from the Python registry of methods: an
enumeration of the methods, their keys, and the dispatch from a method to its file. The
semantics has one constructor for every registered method, `Test.method`, and reads
everything else through the registry, so adding a method edits neither the syntax, the
encoding, the injectivity proof nor the soundness proof.

Property classes build a method's check from what it proves about its rejection
region. A test of equal proportions on two binomial arms that rejects by a decidable
rule on the counts gets a uniform check over the null and a refutation at a rate
(`EqualProportionsRule`); a test of a fixed rate on one binomial sample gets its exact
size (`FixedRateRule`).

## Steps

1. Baseline: above.
2. Layering (done): `StatClaim/Foundations/` holds distributions, finite p-values,
   grids, Horner evaluation and polynomial bounds, and imports only Mathlib.
   `scripts/check_lean_layers.py` checks every layer's imports in `make lean-check`, and
   that `StatClaim.lean` imports the whole library.
3. Property classes (done): `EqualProportionsRule` (Pearson, likelihood ratio,
   unequal-arm Wald) and `FixedRateRule` (one-sample score and Wald), each with its
   generic check and refutation.
4. One registry (done): `lean_translation/methods.py` lists the methods;
   `scripts/update_lean_methods.py` writes `StatClaim/Methods/Registry.lean` from it,
   and `make lean-check` fails when it is out of date. Python writes each test with
   the same entry. Distinct keys make a test's form determine its method
   (`MethodId.ofKey_key`).
5. Consolidate (done): the constructors `fisher`, `exact`, `exactStudy`, `randomised`,
   `oneSample`, `oneSampleScore`, `oneSampleWald` and `twoStage` are gone; every test
   Lean proves is `Test.method`. One theorem, `Program.refuted_by`, replaces the eight
   refutation theorems. Evidence that the meaning is unchanged: the frozen statements
   of every pinned program (`Agreement.lean`) and the reference statements
   (`SemanticsReference.lean`) still hold, by `rfl` or rational arithmetic, and every
   corpus program prints the same canonical form.
6. Demonstrate (done): the two-sided exact binomial test, `binomial_two_sided_test`
   ([example](../../examples/binomial_two_sided.stat)). In Lean it is one file,
   `StatClaim/Methods/BinomialTwoSided.lean`: a `FixedRateRule` instance and one
   theorem, that its size is at most its level for every input (from
   `probabilityOrdered_rejection_mass_le`), so a certificate checks nothing numerical.
   Its registry entry regenerates `Registry.lean` and `StatClaim.lean`. None of
   `Syntax`, `Encode`, `Injective`, `Contracts`, `Meaning`, `Soundness` or `Theorems`
   changed; each of the three baseline methods edited six or seven of them. The language
   still names a method in about a dozen Python files (its typed object, builder,
   constructor, canonical form, printer, fields, runner, report, contract derivation and
   its checker, catalogue entry and studio label). Driving those from one entry too is
   the natural next step, beyond this migration.
7. Documentation (done): `make docs` builds the API reference with doc-gen4 (the nested
   project `docbuild/`) and the blueprint with leanblueprint (`blueprint/src/`), and the
   site serves both at `/docs/`, beside the studio at the root. `make lean-check` checks
   that every declaration the blueprint cites exists, and that `docbuild/` pins the
   library's packages at the same revisions. CI builds the documentation on main; a failed
   build holds back only `/docs/`, never the studio. `docs/adding-modules.md` is the
   contributor guide.
