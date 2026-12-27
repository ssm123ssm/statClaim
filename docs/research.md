# StatClaim research index

StatClaim is a statistical specification language and Lean 4 formalization. The
[November 2026 preprint (arXiv:2611.30021v1)](https://arxiv.org/abs/2611.30021v1)
introduces the framework. This index describes the capabilities of the repository's
current source, including subsequent developments.

## Mathematical and methodological results added since the preprint

### Clinically constrained sample-size determination

For a fixed one-sided Fisher exact test with independent binomial arms, a design
can require all three of the following over their respective parameter domains:

- Type I error at most `maximum_typeI` for every risk difference at most zero.
- Rejection probability at most `maximum_negligible_rejection` for every risk
  difference at most `negligible_difference`.
- Power at least `minimum` for every risk difference at least `meaningful_difference`.

Here the risk difference is the treatment response rate minus the control response
rate. Lean checks bounds over continuous domains of response rates, including every
admissible baseline rate. The admissible sizes can form a noncontiguous set.
For a positive test level, fixed positive integer allocation ratio, positive
negligible difference and rejection ceiling below one, there is a finite upper
bound on admissible sizes. The proof uses a zero control response rate and a
binomial tail lower bound on the Fisher rejection probability for larger designs.
`GlobalDomainPlan.excludes` certifies exclusion beyond the bound; `minimum_sound`
and `maximum_sound` establish the exact extrema when the relevant candidates
have been classified. Unclassified candidates remain undecided.
The [global example](../examples/global_admissible_sample_sizes.stat) certifies the
admissible equal-arm sizes as 6–12 and 16, with maximum 16, for illustrative
differences of 0.20 and 0.75, a negligible-effect rejection ceiling of 0.25,
minimum power of 0.75 and Type I error ceiling of 0.05.

The feasible-set formulation builds on [Nakamura (2026)](https://doi.org/10.3390/stats9050105).
StatClaim's implementation specializes it to one-sided Fisher designs with checked
continuous-domain bounds and global size exclusion.

- [Planning specification and examples](planning.md#plan-over-continuous-risk-difference-domains)
- [Global upper bound](planning.md#global-admissible-sizes)
- DSL: `risk_difference_domain`, `admissible_sample_sizes`,
  `global_admissible_sample_sizes`.
- Lean: [`DomainPlanning`](../StatClaim/Methods/DomainPlanning.lean),
  [`DomainRange`](../StatClaim/Methods/DomainRange.lean),
  [`FisherGlobalCeiling`](../StatClaim/Modules/FisherGlobalCeiling.lean),
  [`GlobalDomainRange`](../StatClaim/Methods/GlobalDomainRange.lean)

### Finite-sample audits of asymptotic statistical tests

For supported binomial and matched-pair models, StatClaim can certify a Type I
error ceiling or refute it with a Lean-checked parameter witness. The mathematics
connects the implemented rejection rule to its exact sampling probability and,
where required, bounds that probability over a continuous composite null.

| Test | Scope | Proof source and worked example |
| --- | --- | --- |
| Unpooled Wald | Independent binomial arms, unequal or equal sizes | [Lean](../StatClaim/Methods/Wald.lean), [example](../examples/tutorial/54_unequal_arm_wald.stat) |
| Pooled score | Equal fixed binomial arms | [Lean](../StatClaim/Methods/Score.lean), [example](../examples/score_bound.stat) |
| Pearson chi-square | Unequal or equal fixed arms, optional Yates correction | [Lean](../StatClaim/Modules/Pearson.lean), [example](../examples/tutorial/51_pearson_unequal_arms.stat) |
| Likelihood ratio | Two independent fixed binomial arms, rational ratio cutoff | [Lean](../StatClaim/Modules/LikelihoodRatio.lean), [example](../examples/tutorial/52_likelihood_ratio.stat) |
| Farrington–Manning | One-sided noninferiority, composite null | [Lean](../StatClaim/Modules/FarringtonManning.lean), [example](../examples/tutorial/49_farrington_manning.stat) |
| Uncorrected McNemar | Matched binary pairs, all discordance probabilities | [Lean](../StatClaim/Modules/McNemarAsymptotic.lean), [example](../examples/tutorial/48_asymptotic_mcnemar.stat) |
| One-sample score and Wald | Exact rejection probability at a declared binomial null rate | [Lean](../StatClaim/Modules/OneSampleScore.lean), [score example](../examples/tutorial/50_one_sample_score.stat), [Wald example](../examples/tutorial/53_one_sample_wald.stat) |

The probability-ordered two-sided exact binomial test also has a general Type I
error theorem for every sample size, null rate and level in
[`BinomialTwoSided.lean`](../StatClaim/Methods/BinomialTwoSided.lean).
See [scope](scope.md) for the supported assumptions and limitations.

### Whole-program formal semantics

The current certificate represents the compiled protocol as one Lean program.
`Program.sound` connects checked contracts and numerical hints to the statistical
claims of that program. `Program.form_injective` establishes that the printed
canonical form determines the program. Refutation certificates establish the
negation of supported claims with checked counterexamples (`Program.refuted_by`). Evidence grades track
the premises of each claim.

- [Certificate and replay guide](certificates.md)
- Lean: [`Soundness`](../StatClaim/Semantics/Soundness.lean),
  [`Injective`](../StatClaim/Semantics/Injective.lean),
  [`Theorems`](../StatClaim/Semantics/Theorems.lean),
  [`Grades`](../StatClaim/Semantics/Grades.lean)
- [Lean blueprint and API documentation](https://ssm123ssm.github.io/statClaim/docs/)

## Further capabilities and evidence

- [Two-stage single-arm binomial designs](planning.md#plan-an-adaptive-design):
  Lean proves Type I error over the composite null and power at a specified alternative
  for supported futility-stopping policies. Expected sample size, early termination
  probabilities and optimal/minimax candidate ranking are calculated. See
  [`TwoStageBinomial.lean`](../StatClaim/Modules/TwoStageBinomial.lean) and
  [the Simon replication](../replication/simon_results.md).
- [Exact and conservative confidence intervals, observational study designs and association tests](observational.md).
- [Bonferroni, fixed sequences, graphical multiplicity and group-sequential procedures](multiple-testing.md), with proved, conditional or cited guarantees as appropriate.
- [Group-sequential look-size searches, power and precision, simulation and adaptive designs](planning.md), with their individual evidence grades.
- [Replication studies](../replication/README.md), including 102 Simon two-stage designs and a clinical trial analysis plan.
- [Full classified language catalog](catalogue.md) and [scope of guarantees](scope.md).

## Citation and reproducibility

The [preprint and software citation metadata](../CITATION.cff) identify the
framework. For capabilities introduced after v1, a citation can also identify
the exact repository commit or release, with the relevant mathematical source
and example linked above. The [certificate guide](certificates.md) explains how
to reproduce and replay formal claims. Research directions that are still under
investigation are described in the [roadmap](../ROADMAP.md).
