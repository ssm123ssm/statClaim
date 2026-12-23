module

public import StatClaim.Methods.DomainRange
public import StatClaim.Modules.FisherGlobalCeiling

/-! A checked finite prefix and a theorem excluding all larger sizes.
For upper feasible boundaries of prespecified rules, see Nakamura (2026),
doi:10.3390/stats9050105. The global Fisher specialization is proved here. -/

@[expose] public section
set_option autoImplicit false

namespace StatClaim.Semantics

open MeasureTheory StatClaim.Modules

structure GlobalDomainPlan where
  alpha : SignificanceLevel
  negligible : ProbabilityFraction
  meaningful : ProbabilityFraction
  maximumNegligible : ProbabilityFraction
  power : ProbabilityFraction
  error : ProbabilityFraction
  declaredSizes : FixedSampleDesign
  search : GlobalSearch
  firstExcluded : ℕ
  critical : ℕ
  ceilingMethod : CeilingMethod
  rows : List DomainRow

def GlobalDomainPlan.prefix (p : GlobalDomainPlan) : DomainRangePlan :=
  ⟨p.alpha, p.negligible, p.meaningful, p.maximumNegligible, p.power, p.error,
    p.declaredSizes, ⟨1, min p.search.limit (p.firstExcluded - 1), p.search.ratio,
      p.search.positive, false⟩, p.rows⟩

def GlobalDomainPlan.atSize (p : GlobalDomainPlan) (sizes : FixedSampleDesign) : DomainPlan :=
  ⟨sizes, p.alpha, p.negligible, p.meaningful, p.maximumNegligible, p.power, p.error,
    sizes, none⟩

def GlobalDomainPlan.admissible (p : GlobalDomainPlan) (sizes : FixedSampleDesign) : Prop :=
  sizes.nTreatment = p.search.ratio * sizes.nControl ∧ domainPlan.Statement (p.atSize sizes)

def GlobalDomainPlan.tailCondition (p : GlobalDomainPlan) : Prop :=
  let n := p.search.ratio * p.firstExcluded
  match p.ceilingMethod with
  | .exactTail => p.maximumNegligible.num * p.negligible.den ^ n <
      OneSampleBinomial.tailNumerator n p.negligible.num p.negligible.den p.critical *
        p.maximumNegligible.den
  | .analytic => (p.critical : ℚ) < ((n : ℚ) + 1) * p.negligible.value * (1 - p.maximumNegligible.value)

instance (p : GlobalDomainPlan) : Decidable p.tailCondition := by
  unfold GlobalDomainPlan.tailCondition
  dsimp only
  split <;> infer_instance

def GlobalDomainPlan.ceilingCheck (p : GlobalDomainPlan) : Prop :=
  0 < p.firstExcluded ∧ 0 < p.critical ∧ 0 < p.negligible.value ∧
  p.maximumNegligible.value < 1 ∧
  ((p.search.ratio : ℚ) / (p.search.ratio + 1)) ^ p.critical ≤ p.alpha.value ∧ p.tailCondition

instance (p : GlobalDomainPlan) : Decidable p.ceilingCheck := by
  unfold GlobalDomainPlan.ceilingCheck
  infer_instance

/-- The single negligible-effect witness excludes every size at or above the
reported ceiling, with no upper bound on the size. -/
def GlobalDomainPlan.tailStatement (p : GlobalDomainPlan) : Prop :=
  ∀ sizes : FixedSampleDesign, sizes.nTreatment = p.search.ratio * sizes.nControl →
    p.firstExcluded ≤ sizes.nControl →
    p.maximumNegligible.real <
      (p.atSize sizes).rejectProbability (FisherOneSided.zeroRate, p.negligible.point)

theorem GlobalDomainPlan.tail_sound (p : GlobalDomainPlan) (checked : p.ceilingCheck) :
    p.tailStatement := by
  obtain ⟨_, _, _, _, threshold, tail⟩ := checked
  intro sizes allocation beyond
  let n := p.search.ratio * p.firstExcluded
  have enough : n ≤ sizes.nTreatment := by
    rw [allocation]
    exact Nat.mul_le_mul_left _ beyond
  have tailBound : p.maximumNegligible.real <
      (ProbabilityTheory.binomial sizes.nTreatment p.negligible.point).real {y | p.critical ≤ y} := by
    unfold GlobalDomainPlan.tailCondition at tail
    cases method : p.ceilingMethod with
    | exactTail =>
      rw [method] at tail
      have base : p.maximumNegligible.real <
          (ProbabilityTheory.binomial n p.negligible.point).real {y | p.critical ≤ y} := by
        rw [← OneSampleBinomial.law_eq ⟨n, p.critical⟩, ProbabilityFraction.point,
          OneSampleBinomial.rejection_probability ⟨n, p.critical⟩ _ _ p.negligible.bounded p.negligible.positive]
        unfold ProbabilityFraction.real
        rw [div_lt_div_iff₀ (by exact_mod_cast p.maximumNegligible.positive)
          (by exact_mod_cast Nat.pow_pos p.negligible.positive)]
        exact_mod_cast tail
      exact base.trans_le (binomial_tail_mono_size _ _ enough)
    | analytic =>
      rw [method] at tail
      have cast : (p.critical : ℝ) < ((n : ℝ) + 1) * p.negligible.real * (1-p.maximumNegligible.real) := by
        rw [← p.negligible.real_cast, ← p.maximumNegligible.real_cast]
        exact_mod_cast tail
      have nonneg : 0 ≤ p.negligible.real * (1-p.maximumNegligible.real) := by
        change 0 ≤ (p.negligible.point : ℝ) * (1-(p.maximumNegligible.point : ℝ))
        exact mul_nonneg p.negligible.point.property.1 (sub_nonneg.mpr p.maximumNegligible.point.property.2)
      have size : (n : ℝ) ≤ sizes.nTreatment := by exact_mod_cast enough
      have scaled := mul_le_mul_of_nonneg_right (add_le_add_right size 1) nonneg
      apply binomial_tail_analytic
      change (p.critical : ℝ) < ((sizes.nTreatment : ℝ)+1)*p.negligible.real*(1-p.maximumNegligible.real)
      nlinarith
  exact tailBound.trans_le (FisherOneSided.rejection_ge_tail sizes p.alpha p.search.ratio
    p.critical allocation threshold p.negligible.point)

def globalDomainPlan : Checked GlobalDomainPlan where
  Statement := fun p => p.tailStatement ∧ domainRangePlan.Statement p.prefix
  Hint := List DomainHints
  empty := []
  check := fun p h => decide p.ceilingCheck && domainRangePlan.check p.prefix h
  sound := by
    intro p h checked
    obtain ⟨ceiling, rows⟩ := Bool.and_eq_true_iff.mp checked
    exact ⟨p.tail_sound (of_decide_eq_true ceiling), domainRangePlan.sound p.prefix h rows⟩

/-- The global ceiling is a refutation of every larger design, not an
extrapolation of the finite numerical search. -/
theorem GlobalDomainPlan.excludes (p : GlobalDomainPlan) (held : globalDomainPlan.Statement p)
    (sizes : FixedSampleDesign) (beyond : p.firstExcluded ≤ sizes.nControl) : ¬ p.admissible sizes := by
  intro ⟨allocation, admissible⟩
  have within : (p.negligible.point : ℝ) - (FisherOneSided.zeroRate : ℝ) ≤ p.negligible.real := by
    simp [FisherOneSided.zeroRate, ProbabilityFraction.point, ProbabilityFraction.real, ratPoint]
  exact (not_lt_of_ge (admissible.2.2.1 _ within)) (held.1 sizes allocation beyond)

/-- The prefix checks the same statistical targets as the global design, with
the additional requirement that the candidate belongs to the enumerated prefix. -/
theorem GlobalDomainPlan.prefix_admissible (p : GlobalDomainPlan) (sizes : FixedSampleDesign) :
    domainPlan.Statement (p.prefix.atSize sizes) ↔
      sizes.nControl ≤ p.prefix.range.high ∧ p.admissible sizes := by
  change (_ ∧ _ ∧ _ ∧ _) ↔ _
  simp only [GlobalDomainPlan.admissible, GlobalDomainPlan.atSize, DomainRangePlan.atSize,
    domainPlan, DomainPlan.selectionFits, GlobalDomainPlan.prefix, true_and]
  -- All positive control sizes satisfy the lower bound of one.
  have positive := sizes.controlPositive
  tauto

/-- Transfer a certified extremum of the finite prefix to the statistical
question over all sizes, while recording the prefix bound. -/
theorem GlobalDomainPlan.prefixExtreme_sound (p : GlobalDomainPlan)
    (held : globalDomainPlan.Statement p) (minimum : Bool) (n : ℕ)
    (found : DomainRow.firstAdmissible (if minimum then p.rows else p.rows.reverse) = some n) :
    (∃ sizes, sizes.nControl = n ∧ p.admissible sizes) ∧ n ≤ p.prefix.range.high ∧
    (∀ sizes : FixedSampleDesign, sizes.nControl ≤ p.prefix.range.high →
      (if minimum then sizes.nControl < n else n < sizes.nControl) → ¬ p.admissible sizes) := by
  obtain ⟨⟨row, member, size, feasible⟩, others⟩ :=
    p.prefix.extreme_sound held.2 minimum n found
  have meets := (p.prefix_admissible row.sizes).mp feasible
  refine ⟨⟨row.sizes, size, meets.2⟩, size ▸ meets.1, ?_⟩
  intro sizes high closer admissible
  obtain ⟨other, included, control, treatment, _⟩ := p.prefix.candidate_covered held.2
    sizes.nControl sizes.controlPositive high
  have equal : other.sizes = sizes := FixedSampleDesign.ext_sizes control
    (treatment.trans admissible.1.symm)
  have closer' : if minimum then other.sizes.nControl < n else n < other.sizes.nControl := by
    simpa [equal] using closer
  have meets' : domainPlan.Statement (p.prefix.atSize other.sizes) := by
    rw [equal, p.prefix_admissible]
    exact ⟨high, admissible⟩
  exact others other included closer' meets'

/-- A reported minimum is global even when the prefix ends before the ceiling. -/
theorem GlobalDomainPlan.minimum_sound (p : GlobalDomainPlan)
    (held : globalDomainPlan.Statement p) (n : ℕ)
    (found : DomainRow.firstAdmissible p.rows = some n) :
    (∃ sizes, sizes.nControl = n ∧ p.admissible sizes) ∧
    ∀ sizes : FixedSampleDesign, p.admissible sizes → n ≤ sizes.nControl := by
  obtain ⟨existsSize, within, others⟩ := p.prefixExtreme_sound held true n found
  refine ⟨existsSize, ?_⟩
  intro sizes admissible
  by_contra! closer
  exact others sizes (closer.le.trans within) closer admissible

/-- A reported maximum is global because every size above the prefix has the
analytical refutation, including sizes beyond any computational search limit. -/
theorem GlobalDomainPlan.maximum_sound (p : GlobalDomainPlan)
    (held : globalDomainPlan.Statement p) (n : ℕ)
    (found : DomainRow.globalMaximum p.rows p.firstExcluded = some n) :
    (∃ sizes, sizes.nControl = n ∧ p.admissible sizes) ∧
    ∀ sizes : FixedSampleDesign, p.admissible sizes → sizes.nControl ≤ n := by
  unfold DomainRow.globalMaximum at found
  split at found
  · next length =>
    obtain ⟨_, _, _, _, _, enumeration⟩ := held.2.1
    have lengths := congrArg List.length enumeration
    have prefixLength : p.rows.length = p.prefix.range.high := by
      simpa [GlobalDomainPlan.prefix] using lengths
    have full := prefixLength.symm.trans length
    obtain ⟨existsSize, _, others⟩ := p.prefixExtreme_sound held false n found
    refine ⟨existsSize, ?_⟩
    intro sizes admissible
    by_contra! closer
    by_cases beyond : p.firstExcluded ≤ sizes.nControl
    · exact p.excludes held sizes beyond admissible
    · have high : sizes.nControl ≤ p.prefix.range.high := by rw [full]; omega
      exact others sizes high closer admissible
  · contradiction

end StatClaim.Semantics
