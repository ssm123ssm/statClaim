module

public import StatClaim.Methods.DomainPlanning

/-! Classifications of all sizes in a finite risk-difference design space.
An undecided row imposes no assertion about feasibility. Refuted rows carry
strict probability inequalities at declared parameter pairs.

Related feasible-set formulation: Nakamura (2026), *Identifying Feasible Sample
Sizes from Incomplete Design Information*, doi:10.3390/stats9050105.
This module checks the fixed one-sided Fisher specialization. -/

@[expose] public section
set_option autoImplicit false

namespace StatClaim.Semantics

open MeasureTheory StatClaim.Modules

def DomainPlan.witnessNumerator (p : DomainPlan) (point : BinomialPoint) (h : DomainHints) : ℕ :=
  DifferenceTest.thresholdNumerator p.sizes.nControl p.sizes.nTreatment
    point.control.num point.control.den point.treatment.num point.treatment.den h.thresholds

def DomainPlan.witnessDenominator (p : DomainPlan) (point : BinomialPoint) : ℕ :=
  rejectionDenominator p.sizes.nControl p.sizes.nTreatment point.control.den point.treatment.den

theorem DomainPlan.witnessDenominator_pos (p : DomainPlan) (point : BinomialPoint) :
    0 < p.witnessDenominator point :=
  rejectionDenominator_pos _ _ _ _ point.control.positive point.treatment.positive

theorem DomainPlan.witnessProbability (p : DomainPlan) (point : BinomialPoint) (h : DomainHints)
    (valid : OneSided.regionCheck (p.sizes, p.alpha) h.fisher) (same : p.sameRegion h) :
    p.rejectProbability (OneSided.BinomialPoint.parameter point) =
      (p.witnessNumerator point h : ℝ) / p.witnessDenominator point := by
  rw [p.regionProbability h valid same]
  unfold DomainPlan.witnessNumerator DomainPlan.witnessDenominator
  rw [DifferenceTest.thresholdNumerator_eq]
  exact DifferenceTest.rejection_probability _ _ _ _ _ _ _ point.control.bounded
    point.control.positive point.treatment.bounded point.treatment.positive

/-- Each classification has a proposition independent of the numerical hints.
The displayed witness itself must belong to the domain and violate its bound. -/
def DomainVerdict.Holds (p : DomainPlan) : DomainVerdict → Prop
  | .admissible => domainPlan.Statement p
  | .negligible point =>
      (point.treatment.real - point.control.real ≤ p.negligible.real) ∧
      p.maximumNegligible.real < p.rejectProbability (OneSided.BinomialPoint.parameter point) ∧
      ¬ domainPlan.Statement p
  | .meaningful point =>
      (p.meaningful.real ≤ point.treatment.real - point.control.real) ∧
      p.rejectProbability (OneSided.BinomialPoint.parameter point) < p.power.real ∧
      ¬ domainPlan.Statement p
  | .undecided => True

def DomainVerdict.check (p : DomainPlan) (h : DomainHints) : DomainVerdict → Bool
  | .admissible => domainPlan.check p h
  | .negligible point =>
    decide (OneSided.regionCheck (p.sizes, p.alpha) h.fisher ∧ p.sameRegion h ∧
      point.treatment.value - point.control.value ≤ p.negligible.value ∧
      p.maximumNegligible.num * p.witnessDenominator point <
        p.witnessNumerator point h * p.maximumNegligible.den)
  | .meaningful point =>
    decide (OneSided.regionCheck (p.sizes, p.alpha) h.fisher ∧ p.sameRegion h ∧
      p.meaningful.value ≤ point.treatment.value - point.control.value ∧
      p.witnessNumerator point h * p.power.den < p.power.num * p.witnessDenominator point)
  | .undecided => true

theorem DomainVerdict.sound (p : DomainPlan) (h : DomainHints) (v : DomainVerdict)
    (checked : v.check p h = true) : v.Holds p := by
  cases v with
  | admissible => exact domainPlan.sound p h checked
  | undecided => trivial
  | negligible point =>
    obtain ⟨valid, same, domain, strict⟩ := of_decide_eq_true checked
    have within : point.treatment.real - point.control.real ≤ p.negligible.real := by
      rw [← point.treatment.real_cast, ← point.control.real_cast, ← p.negligible.real_cast]
      exact_mod_cast domain
    have violates : p.maximumNegligible.real <
        p.rejectProbability (OneSided.BinomialPoint.parameter point) := by
      rw [p.witnessProbability point h valid same]
      unfold ProbabilityFraction.real
      rw [div_lt_div_iff₀ (by exact_mod_cast p.maximumNegligible.positive)
        (by exact_mod_cast p.witnessDenominator_pos point)]
      exact_mod_cast strict
    refine ⟨within, violates, ?_⟩
    intro met
    exact (not_lt_of_ge (met.2.2.1 _ within)) violates
  | meaningful point =>
    obtain ⟨valid, same, domain, strict⟩ := of_decide_eq_true checked
    have within : p.meaningful.real ≤ point.treatment.real - point.control.real := by
      rw [← point.treatment.real_cast, ← point.control.real_cast, ← p.meaningful.real_cast]
      exact_mod_cast domain
    have violates : p.rejectProbability (OneSided.BinomialPoint.parameter point) < p.power.real := by
      rw [p.witnessProbability point h valid same]
      exact ratio_lt_of_check _ _ _ _ (p.witnessDenominator_pos point) p.power.positive strict
    refine ⟨within, violates, ?_⟩
    intro met
    exact (not_lt_of_ge (met.2.2.2 _ within)) violates

structure DomainRangePlan where
  alpha : SignificanceLevel
  negligible : ProbabilityFraction
  meaningful : ProbabilityFraction
  maximumNegligible : ProbabilityFraction
  power : ProbabilityFraction
  error : ProbabilityFraction
  declaredSizes : FixedSampleDesign
  range : SearchRange
  rows : List DomainRow

def DomainRangePlan.atSize (p : DomainRangePlan) (sizes : FixedSampleDesign) : DomainPlan :=
  ⟨sizes, p.alpha, p.negligible, p.meaningful, p.maximumNegligible, p.power, p.error,
    p.declaredSizes, some p.range⟩

def DomainRangePlan.complete (p : DomainRangePlan) : Prop :=
  0 < p.range.low ∧ p.range.low ≤ p.range.high + 1 ∧ p.range.minimal = false ∧
  p.negligible.value < p.meaningful.value ∧ p.alpha.value ≤ p.error.value ∧
  p.rows.map (fun row => (row.sizes.nControl, row.sizes.nTreatment)) =
    (List.range' p.range.low (p.range.high + 1 - p.range.low)).map
      (fun n => (n, p.range.ratio * n))

instance (p : DomainRangePlan) : Decidable p.complete := by
  unfold DomainRangePlan.complete
  infer_instance

def DomainRangePlan.checkRows (p : DomainRangePlan) : List DomainRow → List DomainHints → Bool
  | [], [] => true
  | row :: rows, h :: hints => row.verdict.check (p.atSize row.sizes) h && p.checkRows rows hints
  | _, _ => false

/-- Compose separately kernel-checked rows without reducing the entire range
as one arithmetic expression. -/
theorem DomainRangePlan.checkRows_cons_of (p : DomainRangePlan) (row : DomainRow)
    (rows : List DomainRow) (h : DomainHints) (hints : List DomainHints)
    (first : row.verdict.check (p.atSize row.sizes) h = true)
    (rest : p.checkRows rows hints = true) :
    p.checkRows (row :: rows) (h :: hints) = true := by
  simp [checkRows, first, rest]

theorem DomainRangePlan.checkRows_sound (p : DomainRangePlan) :
    ∀ rows hints, p.checkRows rows hints = true →
      ∀ row ∈ rows, row.verdict.Holds (p.atSize row.sizes)
  | [], _, _, _, member => by simp at member
  | _ :: _, [], checked, _, _ => by simp [checkRows] at checked
  | first :: rest, h :: hints, checked, row, member => by
    have checks := Bool.and_eq_true_iff.mp checked
    rcases List.mem_cons.mp member with rfl | later
    · exact DomainVerdict.sound _ h _ checks.1
    · exact checkRows_sound p rest hints checks.2 row later

/-- When an extremum is reported, its row is admissible and every candidate
closer to the corresponding end of the search range has been refuted. -/
def DomainRangePlan.knownExtreme (p : DomainRangePlan) (minimum : Bool) : Prop :=
  let ordered := if minimum then p.rows else p.rows.reverse
  match DomainRow.firstAdmissible ordered with
  | none => True
  | some n =>
    (∃ row ∈ p.rows, row.sizes.nControl = n ∧ row.verdict.isAdmissible = true) ∧
    (∀ row ∈ p.rows, (if minimum then row.sizes.nControl < n else n < row.sizes.nControl) →
      row.verdict.isRefuted = true)

instance (p : DomainRangePlan) (minimum : Bool) : Decidable (p.knownExtreme minimum) := by
  unfold DomainRangePlan.knownExtreme
  dsimp only
  split <;> infer_instance

theorem DomainVerdict.admissible_sound (p : DomainPlan) (v : DomainVerdict)
    (held : v.Holds p) (admissible : v.isAdmissible = true) : domainPlan.Statement p := by
  cases v <;> simp_all [DomainVerdict.isAdmissible, DomainVerdict.Holds]

theorem DomainVerdict.refuted_sound (p : DomainPlan) (v : DomainVerdict)
    (held : v.Holds p) (refuted : v.isRefuted = true) : ¬ domainPlan.Statement p := by
  cases v <;> simp_all [DomainVerdict.isRefuted, DomainVerdict.Holds]

/-- Every reported row is sound and the rows enumerate every candidate exactly once.
No monotonicity of feasibility with sample size is assumed. -/
def domainRangePlan : Checked DomainRangePlan where
  Statement := fun p => p.complete ∧ p.knownExtreme true ∧ p.knownExtreme false ∧
    ∀ row ∈ p.rows, row.verdict.Holds (p.atSize row.sizes)
  Hint := List DomainHints
  empty := []
  check := fun p hints => decide (p.complete ∧ p.knownExtreme true ∧ p.knownExtreme false) &&
    p.checkRows p.rows hints
  sound := by
    intro p hints checked
    obtain ⟨structureChecked, rows⟩ := Bool.and_eq_true_iff.mp checked
    obtain ⟨complete, minimum, maximum⟩ := of_decide_eq_true structureChecked
    exact ⟨complete, minimum, maximum, p.checkRows_sound _ _ rows⟩

/-- A decided row's status exactly characterizes whether its design meets
the three probability bounds. -/
theorem DomainVerdict.decided_exact (p : DomainPlan) (v : DomainVerdict)
    (held : v.Holds p) (decided : v.isAdmissible || v.isRefuted = true) :
    domainPlan.Statement p ↔ v.isAdmissible = true := by
  cases v <;> simp_all [DomainVerdict.isAdmissible, DomainVerdict.isRefuted, DomainVerdict.Holds]

/-- Every size in the declared search interval has a row at the prescribed
allocation, with the proposition that its classification asserts. -/
theorem DomainRangePlan.candidate_covered (p : DomainRangePlan) (held : domainRangePlan.Statement p)
    (n : ℕ) (low : p.range.low ≤ n) (high : n ≤ p.range.high) :
    ∃ row ∈ p.rows, row.sizes.nControl = n ∧ row.sizes.nTreatment = p.range.ratio * n ∧
      row.verdict.Holds (p.atSize row.sizes) := by
  obtain ⟨_, _, _, _, _, enumeration⟩ := held.1
  have member : n ∈ List.range' p.range.low (p.range.high + 1 - p.range.low) := by
    apply List.mem_range'_1.mpr
    exact ⟨low, by omega⟩
  have pair : (n, p.range.ratio * n) ∈
      (List.range' p.range.low (p.range.high + 1 - p.range.low)).map
        (fun k => (k, p.range.ratio * k)) := List.mem_map.mpr ⟨n, member, rfl⟩
  rw [← enumeration] at pair
  obtain ⟨row, included, sizes⟩ := List.mem_map.mp pair
  exact ⟨row, included, congrArg Prod.fst sizes, congrArg Prod.snd sizes,
    held.2.2.2 row included⟩

/-- A reported extreme is a true feasible candidate, and all candidates
farther toward that end of the finite range are mathematically infeasible. -/
theorem DomainRangePlan.extreme_sound (p : DomainRangePlan) (held : domainRangePlan.Statement p)
    (minimum : Bool) (n : ℕ)
    (found : DomainRow.firstAdmissible (if minimum then p.rows else p.rows.reverse) = some n) :
    (∃ row ∈ p.rows, row.sizes.nControl = n ∧ domainPlan.Statement (p.atSize row.sizes)) ∧
    (∀ row ∈ p.rows, (if minimum then row.sizes.nControl < n else n < row.sizes.nControl) →
      ¬ domainPlan.Statement (p.atSize row.sizes)) := by
  have known : p.knownExtreme minimum := by
    cases minimum
    · exact held.2.2.1
    · exact held.2.1
  unfold DomainRangePlan.knownExtreme at known
  dsimp only at known
  rw [found] at known
  obtain ⟨⟨row, member, size, admissible⟩, other⟩ := known
  exact ⟨⟨row, member, size, DomainVerdict.admissible_sound _ _ (held.2.2.2 row member) admissible⟩,
    fun r member closer => DomainVerdict.refuted_sound _ _ (held.2.2.2 r member) (other r member closer)⟩

end StatClaim.Semantics
