module

public import StatClaim.Methods.Exact

/-!
# Tests of equal proportions by a decidable rule

A test of equal proportions on two binomial arms that rejects by a decidable rule on the
counts in each arm. Under the null the counts are two binomials with one common proportion,
so the rejection probability is a polynomial in it: one kernel check bounds it over the whole
null (`PolynomialBound`), and an exact rational rate where it exceeds the level refutes the
claim. A method states its rule as an instance and gets its Type I check, its refutation and
its member of a combination from this file.

Trusted: the statement `typeI`. Lean checks the rest.
-/

@[expose] public section

set_option autoImplicit false

namespace StatClaim.Semantics

open MeasureTheory StatClaim.Modules

/-- A test of equal proportions on two binomial arms of the given sizes, at the given level,
that rejects the counts `(control, treatment)` exactly when `rejects` holds. -/
class EqualProportionsRule (Data : Type) where
  sizes : Data → FixedSampleDesign
  alpha : Data → SignificanceLevel
  rejects : Data → ℕ → ℕ → Prop
  decidable : ∀ d, DecidableRel (rejects d)

attribute [instance] EqualProportionsRule.decidable

namespace EqualProportionsRule

variable {Data : Type} [EqualProportionsRule Data]

def degree (d : Data) : ℕ := (sizes d).nControl + (sizes d).nTreatment

def weight (d : Data) : ℕ → ℕ :=
  BinomialPolynomial.weight (sizes d).nControl (sizes d).nTreatment (rejects d)

def coefficients (d : Data) : List ℕ := PolynomialBound.weights (degree d) (weight d)

def region (d : Data) : Set TwoArmBinomial.Counts := BinomialPolynomial.region (rejects d)

variable (Data) in
/-- Under every common proportion, the test rejects with probability at most its level. -/
def typeI : Checked Data where
  Statement := fun d => ∀ θ, TwoArmBinomial.equalProportions θ →
    ((TwoArmBinomial.model (sizes d)).law θ).real (region d) ≤ ((alpha d).value : ℝ)
  Hint := List ℕ
  empty := []
  check := fun d h =>
    PolynomialBound.check (degree d) 1 (coefficients d) (alpha d).value.num.toNat
      (alpha d).value.den h
  sound := by
    intro d h ok θ null
    rw [TwoArmBinomial.law_under_null _ _ null]
    change (productBinomial (sizes d).nControl (sizes d).nTreatment θ.1 θ.1).real
      (region d) ≤ _
    rw [region, BinomialPolynomial.probability]
    have cap := PolynomialBound.le_of_check _ 1 _ _ _ h (by decide) (alpha d).value.den_pos ok θ.1
    have level := congrArg (fun q : ℚ => (q : ℝ)) (OneSided.level_eq (sizes d, alpha d))
    simp only [OneSided.levelNum, Rat.cast_div, Rat.cast_natCast] at level
    exact cap.trans level.ge

/-- A rate in `[0, 1]` and the exact rejection probability there, above the level. -/
def refute (d : Data) (witness : ℚ × ℚ) : Bool :=
  let (rate, reported) := witness
  decide (0 ≤ rate ∧ rate ≤ 1 ∧
    reported = PolynomialBound.pointProbability (degree d) 1 (coefficients d) rate ∧
    (alpha d).value < reported)

theorem refute_sound (d : Data) (witness : ℚ × ℚ) (checked : refute d witness = true) :
    ¬ (typeI Data).Statement d := by
  obtain ⟨rate, reported⟩ := witness
  obtain ⟨lower, upper, exactRisk, above⟩ := of_decide_eq_true checked
  obtain ⟨p, _, risk⟩ := PolynomialBound.pointProbability_eq (degree d) 1 (weight d)
    rate lower upper
  intro claim
  have equal : TwoArmBinomial.equalProportions (p, p) := rfl
  have bound := claim (p, p) equal
  rw [TwoArmBinomial.law_under_null _ _ equal] at bound
  change (productBinomial (sizes d).nControl (sizes d).nTreatment p p).real
    (region d) ≤ _ at bound
  rw [region, BinomialPolynomial.probability] at bound
  change PolynomialBound.value (degree d) 1 (weight d) p ≤ _ at bound
  change _ = (PolynomialBound.pointProbability (degree d) 1 (coefficients d) rate : ℝ) at risk
  rw [risk, ← exactRisk] at bound
  exact (not_le_of_gt (show ((alpha d).value : ℝ) < (reported : ℝ) by exact_mod_cast above)) bound

noncomputable section

variable (Data) in
/-- The test as an exact module: the two-arm binomial model, its null and its region. -/
def moduleSpec : ExactModule where
  Input := Data
  Parameter := TwoArmBinomial.Parameters
  Outcome := TwoArmBinomial.Counts
  law := fun d => TwoArmBinomial.model (sizes d)
  null := fun _ => TwoArmBinomial.equalProportions
  procedure := fun d => ⟨region d, .of_discrete⟩
  level := fun d => (alpha d).value
  typeI := typeI Data
  bound := fun _ h => h
  Observation := ObservedCounts
  Report := ReportedResult
  Point := BinomialPoint
  Target := ProbabilityFraction
  Endpoints := PUnit
  result := none
  interval := none
  power := none

end

end EqualProportionsRule

end StatClaim.Semantics
