module

public import StatClaim.Methods.FixedRate
public import StatClaim.Foundations.FinitePValue

/-!
# The two-sided exact binomial test

The exact test of a fixed response rate in one binomial sample, two-sided: it rejects a count
when the null probability of the counts no more likely than it is at most the level (the
probability-ordered p-value, with ties counted exactly). It is a decidable rule on the count
(`FixedRateRule`), and its Type I claim holds at every sample size, rate and level
(`probabilityOrdered_rejection_mass_le`), so a certificate checks nothing numerical.

Trusted: the form, the contract and the rule. Lean checks the proofs.
-/

@[expose] public section

set_option autoImplicit false

namespace StatClaim.Methods.BinomialTwoSided

open MeasureTheory StatClaim.Semantics

structure Data where
  n : ℕ
  nullRate : ProbabilityFraction
  alpha : ProbabilityFraction

/-- A count's probability at the null rate, times `den ^ n`. -/
def weight (d : Data) (k : ℕ) : ℕ := binomialWeight d.n d.nullRate.num d.nullRate.den k

/-- The total weight of the counts no more likely than `k`: its p-value, times `den ^ n`. -/
def tail (d : Data) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (d.n + 1), if weight d j ≤ weight d k then weight d j else 0

/-- Reject a count whose p-value is at most the level. -/
instance rule : FixedRateRule Data where
  n := Data.n
  rate := Data.nullRate
  alpha d := d.alpha.value
  rejects d k := (tail d k : ℚ) ≤ d.alpha.value * (d.nullRate.den : ℚ) ^ d.n
  decidable _ _ := inferInstance

/-- The test's size is at most its level, at every sample size, rate and level. -/
theorem risk_le (d : Data) : FixedRateRule.risk d ≤ d.alpha.value := by
  have positive : (0 : ℚ) < (d.nullRate.den : ℚ) ^ d.n := by
    have := d.nullRate.positive
    positivity
  set D : ℚ := (d.nullRate.den : ℚ) ^ d.n with hD
  let mass : ℕ → ℚ := fun k => (weight d k : ℚ) / D
  have pValue : ∀ k, probabilityOrderedPValue (Finset.range (d.n + 1)) mass k =
      (tail d k : ℚ) / D := by
    intro k
    simp only [probabilityOrderedPValue, tail, mass, Finset.sum_filter, Nat.cast_sum,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : weight d j ≤ weight d k
    · simp [h, div_le_div_iff_of_pos_right positive]
    · simp [h, div_le_div_iff_of_pos_right positive]
  have alpha_nonnegative : 0 ≤ d.alpha.value := by
    unfold ProbabilityFraction.value
    positivity
  have bound := probabilityOrdered_rejection_mass_le (Finset.range (d.n + 1)) mass
    (fun _ _ => by positivity) d.alpha.value alpha_nonnegative
  refine le_of_eq_of_le ?_ bound
  simp only [FixedRateRule.risk, countNumerator, Finset.sum_filter, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  have rejects : FixedRateRule.rejects d k ↔
      probabilityOrderedPValue (Finset.range (d.n + 1)) mass k ≤ d.alpha.value := by
    rw [pValue, div_le_iff₀ positive]
    rfl
  by_cases h : FixedRateRule.rejects d k
  · simp only [h, ite_true, rejects.mp h]
    simp [mass, weight, FixedRateRule.n, FixedRateRule.rate, hD]
  · simp only [h, ite_false, show ¬ _ from fun p => h (rejects.mpr p)]
    simp

/-- The Type I claim, proved for every input: its check is trivial. -/
def typeI : Checked Data where
  Statement := (FixedRateRule.typeI Data).Statement
  Hint := PUnit
  empty := PUnit.unit
  check := fun _ _ => true
  sound := fun d _ _ => by
    change _ ≤ _
    rw [← FixedRateRule.risk_eq]
    exact (Rat.cast_le (K := ℝ)).mpr (risk_le d)

def form (d : Data) : Form :=
  .object [("alpha", some (.prob d.alpha)), ("model", some (oneArmForm d.n)),
    ("null_rate", some (.prob d.nullRate)), ("test", some (.str "binomial_two_sided_test"))]

theorem form_injective (a b : Data) (_ : true = true) (_ : true = true) (h : form a = form b) :
    false = false ∧ (none : Option (List ℕ)).isSome = (none : Option (List ℕ)).isSome ∧
      (none = (none : Option (List ℕ)) → a = b) := by
  refine ⟨rfl, rfl, fun _ => ?_⟩
  unfold form at h
  same_object h as e
  simp at e
  obtain ⟨_, _, _⟩ := a; obtain ⟨_, _, _⟩ := b
  simp_all

/-- The level, read from its fraction. -/
def level (d : Data) : SignificanceLevel :=
  ⟨d.alpha.value, by unfold ProbabilityFraction.value; positivity,
    by
      unfold ProbabilityFraction.value
      exact (div_le_one (by exact_mod_cast d.alpha.positive)).mpr
        (by exact_mod_cast d.alpha.bounded)⟩

def method : Method where
  key := "binomial_two_sided_test"
  Data := Data
  form := form
  binding := "OneSampleTwoSidedAnalysisIR"
  form_key := fun _ => by simp [form, Form.text]
  form_injective := form_injective
  check := fun d => decide (0 < d.n ∧ d.n ≤ 1000) && d.nullRate.interior && d.alpha.interior
  level := level
  fixed := fun _ => true
  finiteSample := true
  typeI := typeI.certified

end StatClaim.Methods.BinomialTwoSided
