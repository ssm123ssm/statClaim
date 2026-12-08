module

public import StatClaim.Methods.Exact

/-!
# One-sample tests of a fixed rate by a decidable rule

A test of one fixed response rate in a binomial sample that rejects by a decidable rule on
the count. Its null is a single rate, so its Type I error is its exact size there: a fraction
with denominator `den ^ n` that a kernel check computes (`binomial_real_ratPoint`). A method
states its rule as an instance and gets its Type I check and its refutation from this file.

Trusted: the statement `typeI`. Lean checks the rest.
-/

@[expose] public section

set_option autoImplicit false

namespace StatClaim.Semantics

open MeasureTheory

/-- A test of the rate `rate` in `n` independent binary responses, at level `alpha`, that
rejects a count exactly when `rejects` holds. -/
class FixedRateRule (Data : Type) where
  n : Data → ℕ
  rate : Data → ProbabilityFraction
  alpha : Data → ℚ
  rejects : Data → ℕ → Prop
  decidable : ∀ d, DecidablePred (rejects d)

attribute [instance] FixedRateRule.decidable

namespace FixedRateRule

variable {Data : Type} [FixedRateRule Data]

/-- The test's exact size at its null rate. -/
def risk (d : Data) : ℚ :=
  (countNumerator (n d) (rate d).num (rate d).den (rejects d) : ℚ) / (rate d).den ^ (n d)

noncomputable section

/-- The null rate as a point of `[0, 1]`. -/
def point (d : Data) : unitInterval :=
  ratPoint (rate d).num (rate d).den (rate d).bounded (rate d).positive

end

theorem risk_eq (d : Data) :
    (risk d : ℝ) = (ProbabilityTheory.binomial (n d) (point d)).real {k | rejects d k} := by
  rw [point, binomial_real_ratPoint]
  simp [risk]

variable (Data) in
/-- At its null rate, the test rejects with probability at most its level. -/
def typeI : Checked Data where
  Statement := fun d =>
    (ProbabilityTheory.binomial (n d) (point d)).real {k | rejects d k} ≤ (alpha d : ℝ)
  Hint := PUnit
  empty := PUnit.unit
  check := fun d _ => decide (risk d ≤ alpha d)
  sound := by
    intro d _ checked
    rw [← risk_eq]
    exact (Rat.cast_le (K := ℝ)).mpr (of_decide_eq_true checked)

/-- The null rate and the exact size there, above the level. -/
def refute (d : Data) (witness : ℚ × ℚ) : Bool :=
  decide (witness.1 = (rate d).value ∧ witness.2 = risk d ∧ alpha d < witness.2)

theorem refute_sound (d : Data) (witness : ℚ × ℚ) (valid : refute d witness = true) :
    ¬ (typeI Data).Statement d := by
  obtain ⟨_, eq, above⟩ := of_decide_eq_true valid
  change ¬ (_ ≤ (alpha d : ℝ))
  rw [← risk_eq]
  exact not_le_of_gt ((Rat.cast_lt (K := ℝ)).mpr (eq ▸ above))

end FixedRateRule

end StatClaim.Semantics
