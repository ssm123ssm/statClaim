# Adding an object or module

There is no external plugin loader yet. Modules are registered in the repository.
Start with an issue containing a small `.stat` example and the desired claim.

A method whose guarantee Lean cannot prove yet is added as a
[cited method](cited-methods.md) instead; step 4 does not apply to it.

A cited way of combining tests, such as the graphical procedure or another
error-spending function, needs no new Lean either. Add a `CitedRule` to
`composition.CITED_RULES`: the constant fields of its canonical form, whether its
members are looks at one question or a family of questions, whether each member
uses the whole level or at most it, and whether it takes a graph. Then run
`uv run python scripts/update_lean_premises.py` and
`uv run python scripts/check_trusted_lean.py`. Lean's one constructor for cited
procedures, `Test.procedure`, reads the rule from `StatClaim/Generated/Methods.lean`,
and the build checks that the new entry is told apart from the others.

1. Define the model, hypothesis, design and assumptions precisely. Explain which
   combinations must fail and why.
2. For anything but a test Lean proves (step 4), add a typed object in
   `language/ir.py`, its builder in the module of its area
   (`designs`, `analyses`, `points`, `checks`, `searches`), and its constructor in
   `language/registry.py`. Add an analysis contract in `language_contracts.py`;
   never silently replace the user's null.
3. Publish fields through `language_fields.py`. Keep compilation pure: no Lean,
   calculations, filesystem writes or evidence generation while editing.
4. For a test whose claims Lean proves, add a method: one file under
   `StatClaim/Methods/` defining a `Method` (`StatClaim/Spec/Method.lean`), which gives
   its data, canonical form and the proof that the form determines the data (for most
   methods `Function.Injective form`, given through `Method.form_injective_of`), its
   contract, and its Type I statement with a kernel check. A method whose tests can be
   members of a combination also gives a `Member`: their law and rejection event. A
   test of equal proportions on two binomial arms that rejects by a decidable rule gets
   its check and refutation from an `EqualProportionsRule` instance, and a test of one
   binomial rate from a `FixedRateRule`. `StatClaim/Methods/BinomialTwoSided.lean` is a
   short example: an instance and one theorem.
   In Python the method is also one file, under `src/statclaim/proved/`, with its name
   in `NAMES` there; `proved/__init__.py` lists what the file defines, and
   `binomial_two_sided.py` is a short example. Its entry, `METHOD`, is data: how Lean
   knows it, its contracts, the family of premises it shares and its own premises as
   conditions on the canonical record, and its catalogue lines. The independent checker
   reads only this. The rest of the file is its typed class, its `FIELDS` (which give its
   canonical record, printed form and public fields), its builder and `CONSTRUCTORS`,
   its reports, its studio reading, its Lean data and hint, and, where Lean can refute
   its claims, its counterexample search. Shared code finds it with `proved.of` and
   calls it through `proved.hook`. Run `uv run python scripts/update_lean_methods.py`,
   which writes `StatClaim/Methods/Registry.lean` from the entries. The semantics reads
   every method through the registry (`Test.method`), so the syntax, encoding,
   injectivity and soundness proofs stay as they are. Add a reference statement to
   `tests/lean/SemanticsReference.lean`. Then run
   `uv run python scripts/check_lean_layers.py --write` and
   `uv run python scripts/check_trusted_lean.py`.
   A new kind of claim or combination still needs a constructor in
   `StatClaim/Semantics/Syntax.lean`, with its encoding, contracts, meaning and case in
   `Injective.lean`; a test fails if a constructor has no reference statement.
   Unsupported claims must retain an unresolved requirement, never a verified flag.
   Give each new assumption sentence an id and kind in `methods/identify.py`.
   Add any new diagnostic code, status or limit to `reference.py`; a test fails
   if a code is raised but not documented.
5. Classify new modules and field-bearing types in `catalogue.py` (a proved method
   classifies its own in its entry). Run
   `uv run python scripts/update_catalogue.py` to refresh the reference. Give each
   new constructor its Lean status where the registry defines it, `lean=...` in the
   words of `language/coverage.py`: its role and the Lean files that give it
   meaning, or why it has none. A test fails otherwise. A new kind of cited test or
   combination is also listed in `DECLARATIONS` in `lean_translation/data.py`, so
   Lean checks its contracts; proved methods are listed from their entries, and every
   other value is read where it is used.
6. Add tests: valid and mismatched nulls/models, invalid inputs, missing adapters,
   exact calculations, real Lean checks, certificate replay/tampering and LSP
   diagnostics. Add UI tests when result/evidence behavior changes.
7. Add a small example and update scope docs. Run the contributor checks.
8. For new tests and designs, propose sample-size and operating-characteristic
   support alongside the analysis where possible. State the planning inputs,
   target, applicable claims and evidence method; record unsupported planning
   explicitly. This is the [planning roadmap](study-planning.md), not an existing
   plugin API. Bayesian modules should also specify priors and decision criteria.

   A new kind of planned analysis is one entry in `plan_kinds.KINDS`. The entry names
   how `calculate`, `verify` and `simulate` are checked, how the claim is described,
   run and derived, and which record it publishes. Then teach the independent checker
   in `derivation_checker.py` to re-derive the new derivation from its JSON.

Keep registry metadata, runtime behavior and formal statements aligned.
A maintainer reviews mathematical meaning and assumptions before merging.
