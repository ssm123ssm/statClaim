# Trusted Lean

A certificate proves what the Lean definitions say it proves, so a reviewer must read
those definitions. Lean's kernel checks every proof, so proofs need no review. This page
lists every Lean file of the library with what in it is trusted:

- **Trusted in full**: the semantics' syntax, the meaning of every claim, its premises
  and grade, the contracts, the encoding of a program as data, the interface every method
  fills (`Spec/Method.lean`), and the generated registries of methods, cited methods and
  procedures.
- **Definitions trusted**: the objects and procedures claims are stated in, each method's
  form, contract and statements (`StatClaim/Methods/`), and the statement of each checked
  claim; Lean checks the theorems and each check's soundness.
- **Not trusted**: proofs only.

Beyond these files, Lean's kernel, its JSON printer, the toolchain and the StatClaim
parser and elaborator are trusted; see [certificates](certificates.md).

`scripts/check_trusted_lean.py` writes this page, and `make lean-check` fails when it is
out of date: a change to a trusted file changes its line count here, so it shows in
review. Run `uv run python scripts/check_trusted_lean.py` after a reviewed change.

Trusted in full: 2548 lines. Definitions trusted, with proofs Lean checks: 11905 lines. Proofs only: 1993 lines.

| File | What is trusted | Lines |
| --- | --- | ---: |
| `StatClaim/Core/Objects.lean` | Definitions trusted; Lean checks the proofs | 161 |
| `StatClaim/Core/Policy.lean` | Definitions trusted; Lean checks the proofs | 116 |
| `StatClaim/Foundations/BinomialModel.lean` | Definitions trusted; Lean checks the proofs | 261 |
| `StatClaim/Foundations/BinomialMonotone.lean` | Definitions trusted; Lean checks the proofs | 278 |
| `StatClaim/Foundations/BinomialPolynomial.lean` | Definitions trusted; Lean checks the proofs | 78 |
| `StatClaim/Foundations/Design.lean` | Definitions trusted; Lean checks the proofs | 41 |
| `StatClaim/Foundations/FinitePValue.lean` | Definitions trusted; Lean checks the proofs | 89 |
| `StatClaim/Foundations/Grid.lean` | Definitions trusted; Lean checks the proofs | 79 |
| `StatClaim/Foundations/Horner.lean` | Definitions trusted; Lean checks the proofs | 48 |
| `StatClaim/Foundations/Hypergeometric.lean` | Definitions trusted; Lean checks the proofs | 131 |
| `StatClaim/Foundations/PolynomialBound.lean` | Definitions trusted; Lean checks the proofs | 119 |
| `StatClaim/Foundations/ProductBinomial.lean` | Definitions trusted; Lean checks the proofs | 161 |
| `StatClaim/Generated/Methods.lean` | Trusted in full | 551 |
| `StatClaim/Interface/Families.lean` | Definitions trusted; Lean checks the proofs | 178 |
| `StatClaim/Interface/Outcomes.lean` | Definitions trusted; Lean checks the proofs | 82 |
| `StatClaim/Interface/Premises.lean` | Definitions trusted; Lean checks the proofs | 108 |
| `StatClaim/Methods/BinomialExactOneSided.lean` | Definitions trusted; Lean checks the proofs | 67 |
| `StatClaim/Methods/BinomialTwoSided.lean` | Definitions trusted; Lean checks the proofs | 125 |
| `StatClaim/Methods/DomainPlanning.lean` | Definitions trusted; Lean checks the proofs | 159 |
| `StatClaim/Methods/DomainRange.lean` | Definitions trusted; Lean checks the proofs | 230 |
| `StatClaim/Methods/EqualProportions.lean` | Definitions trusted; Lean checks the proofs | 122 |
| `StatClaim/Methods/Exact.lean` | Definitions trusted; Lean checks the proofs | 662 |
| `StatClaim/Methods/FarringtonManning.lean` | Definitions trusted; Lean checks the proofs | 82 |
| `StatClaim/Methods/Fisher.lean` | Definitions trusted; Lean checks the proofs | 251 |
| `StatClaim/Methods/FisherExact.lean` | Definitions trusted; Lean checks the proofs | 149 |
| `StatClaim/Methods/FixedRate.lean` | Definitions trusted; Lean checks the proofs | 82 |
| `StatClaim/Methods/GlobalDomainRange.lean` | Definitions trusted; Lean checks the proofs | 202 |
| `StatClaim/Methods/LikelihoodRatio.lean` | Definitions trusted; Lean checks the proofs | 77 |
| `StatClaim/Methods/McNemar.lean` | Definitions trusted; Lean checks the proofs | 76 |
| `StatClaim/Methods/McNemarAsymptotic.lean` | Definitions trusted; Lean checks the proofs | 72 |
| `StatClaim/Methods/OneSampleZ.lean` | Definitions trusted; Lean checks the proofs | 92 |
| `StatClaim/Methods/Pearson.lean` | Definitions trusted; Lean checks the proofs | 78 |
| `StatClaim/Methods/Plans.lean` | Definitions trusted; Lean checks the proofs | 637 |
| `StatClaim/Methods/Randomisation.lean` | Definitions trusted; Lean checks the proofs | 55 |
| `StatClaim/Methods/RateTest.lean` | Definitions trusted; Lean checks the proofs | 76 |
| `StatClaim/Methods/Registry.lean` | Trusted in full | 129 |
| `StatClaim/Methods/Results.lean` | Definitions trusted; Lean checks the proofs | 366 |
| `StatClaim/Methods/Score.lean` | Definitions trusted; Lean checks the proofs | 89 |
| `StatClaim/Methods/TwoStage.lean` | Definitions trusted; Lean checks the proofs | 72 |
| `StatClaim/Methods/Wald.lean` | Definitions trusted; Lean checks the proofs | 189 |
| `StatClaim/Modules/Association.lean` | Definitions trusted; Lean checks the proofs | 290 |
| `StatClaim/Modules/AssociationPower.lean` | Definitions trusted; Lean checks the proofs | 162 |
| `StatClaim/Modules/BinomialInterval.lean` | Definitions trusted; Lean checks the proofs | 224 |
| `StatClaim/Modules/BinomialPower.lean` | Definitions trusted; Lean checks the proofs | 244 |
| `StatClaim/Modules/Bonferroni.lean` | Definitions trusted; Lean checks the proofs | 70 |
| `StatClaim/Modules/Composition.lean` | Definitions trusted; Lean checks the proofs | 114 |
| `StatClaim/Modules/DifferenceTest.lean` | Definitions trusted; Lean checks the proofs | 346 |
| `StatClaim/Modules/FarringtonManning.lean` | Definitions trusted; Lean checks the proofs | 330 |
| `StatClaim/Modules/Fisher.lean` | Definitions trusted; Lean checks the proofs | 81 |
| `StatClaim/Modules/FisherComputation.lean` | Definitions trusted; Lean checks the proofs | 75 |
| `StatClaim/Modules/FisherFamily.lean` | Definitions trusted; Lean checks the proofs | 94 |
| `StatClaim/Modules/FisherFamilyN.lean` | Definitions trusted; Lean checks the proofs | 65 |
| `StatClaim/Modules/FisherGlobalCeiling.lean` | Definitions trusted; Lean checks the proofs | 210 |
| `StatClaim/Modules/FisherOneSided.lean` | Definitions trusted; Lean checks the proofs | 339 |
| `StatClaim/Modules/FisherPower.lean` | Definitions trusted; Lean checks the proofs | 253 |
| `StatClaim/Modules/FisherRegion.lean` | Definitions trusted; Lean checks the proofs | 89 |
| `StatClaim/Modules/Incidence.lean` | Definitions trusted; Lean checks the proofs | 168 |
| `StatClaim/Modules/LikelihoodRatio.lean` | Definitions trusted; Lean checks the proofs | 174 |
| `StatClaim/Modules/Matched.lean` | Definitions trusted; Lean checks the proofs | 111 |
| `StatClaim/Modules/McNemarAsymptotic.lean` | Definitions trusted; Lean checks the proofs | 107 |
| `StatClaim/Modules/OneSampleBinomial.lean` | Definitions trusted; Lean checks the proofs | 146 |
| `StatClaim/Modules/OneSampleScore.lean` | Definitions trusted; Lean checks the proofs | 63 |
| `StatClaim/Modules/Pearson.lean` | Definitions trusted; Lean checks the proofs | 122 |
| `StatClaim/Modules/Randomisation.lean` | Definitions trusted; Lean checks the proofs | 503 |
| `StatClaim/Modules/TwoArmBinomial.lean` | Definitions trusted; Lean checks the proofs | 87 |
| `StatClaim/Modules/TwoStageBinomial.lean` | Definitions trusted; Lean checks the proofs | 225 |
| `StatClaim/Modules/UnpooledWald.lean` | Definitions trusted; Lean checks the proofs | 68 |
| `StatClaim/Modules/Wald.lean` | Definitions trusted; Lean checks the proofs | 238 |
| `StatClaim/Modules/WaldBound.lean` | Definitions trusted; Lean checks the proofs | 528 |
| `StatClaim/Semantics/Contracts.lean` | Trusted in full | 216 |
| `StatClaim/Semantics/Encode.lean` | Trusted in full | 345 |
| `StatClaim/Semantics/Grades.lean` | Trusted in full | 50 |
| `StatClaim/Semantics/Injective.lean` | Not trusted: Lean checks these proofs |  |
| `StatClaim/Semantics/Intervals.lean` | Definitions trusted; Lean checks the proofs | 306 |
| `StatClaim/Semantics/Meaning.lean` | Trusted in full | 444 |
| `StatClaim/Semantics/Soundness.lean` | Not trusted: Lean checks these proofs |  |
| `StatClaim/Semantics/Syntax.lean` | Trusted in full | 113 |
| `StatClaim/Semantics/Theorems.lean` | Not trusted: Lean checks these proofs |  |
| `StatClaim/Spec/Checked.lean` | Definitions trusted; Lean checks the proofs | 133 |
| `StatClaim/Spec/Contracts.lean` | Trusted in full | 77 |
| `StatClaim/Spec/Data.lean` | Trusted in full | 316 |
| `StatClaim/Spec/Form.lean` | Trusted in full | 143 |
| `StatClaim/Spec/FormLemmas.lean` | Not trusted: Lean checks these proofs |  |
| `StatClaim/Spec/Method.lean` | Trusted in full | 164 |
