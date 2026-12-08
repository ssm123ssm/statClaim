module

public import StatClaim.Methods.FixedRate
public import StatClaim.Modules.OneSampleScore

/-!
# Two-sided score and Wald tests of one rate

The two-sided score and Wald tests of a fixed response rate in one binomial sample, rejecting
when the squared statistic exceeds a cutoff: decidable rules on the count (`FixedRateRule`).
They differ only in the variance: the null rate's, or the observed rate's.

Trusted: the forms, the contracts and the rules. Lean checks the proofs.
-/

@[expose] public section

set_option autoImplicit false

namespace StatClaim.Methods.OneSampleZ

open MeasureTheory StatClaim.Semantics

structure Data where
  n : ℕ
  nullRate : ProbabilityFraction
  alpha : ProbabilityFraction
  cutoff : ℚ

/-- The test with the observed rate's variance (Wald) or the null rate's (score). -/
def rule (estimated : Bool) : FixedRateRule Data where
  n := Data.n
  rate := Data.nullRate
  alpha d := d.alpha.value
  rejects d k := Modules.OneSampleScore.rejects d.n d.nullRate.value d.cutoff k estimated
  decidable _ _ := inferInstance

def form (key : String) (d : Data) : Form :=
  .object [("alpha", some (.prob d.alpha)), ("model", some (oneArmForm d.n)),
    ("null_rate", some (.prob d.nullRate)), ("squared_cutoff", some (.rat d.cutoff)),
    ("test", some (.str key))]

theorem form_injective (key : String) (a b : Data) (_ : true = true) (_ : true = true)
    (h : form key a = form key b) :
    false = false ∧ (none : Option (List ℕ)).isSome = (none : Option (List ℕ)).isSome ∧
      (none = (none : Option (List ℕ)) → a = b) := by
  refine ⟨rfl, rfl, fun _ => ?_⟩
  unfold form at h
  same_object h as e
  simp at e
  obtain ⟨_, _, _, _⟩ := a; obtain ⟨_, _, _, _⟩ := b
  simp_all

/-- A rate given as a fraction, as a level. -/
def level (d : Data) : SignificanceLevel :=
  ⟨d.alpha.value, by unfold ProbabilityFraction.value; positivity,
    by
      unfold ProbabilityFraction.value
      exact (div_le_one (by exact_mod_cast d.alpha.positive)).mpr
        (by exact_mod_cast d.alpha.bounded)⟩

/-- The test with the given key and variance. -/
def method (key binding : String) (estimated : Bool) : Method :=
  letI := rule estimated
  { key := key
    Data := Data
    form := form key
    binding := binding
    form_key := fun _ => by simp [form, Form.text]
    form_injective := form_injective key
    check := fun d => decide (0 < d.n ∧ d.n ≤ 1000 ∧ 0 < d.cutoff) && d.nullRate.interior
    level := level
    fixed := fun _ => true
    finiteSample := false
    typeI := (FixedRateRule.typeI Data).certified
    Witness := ℚ × ℚ
    refute := FixedRateRule.refute
    refute_sound := fun d w _ valid => FixedRateRule.refute_sound d w valid }

end StatClaim.Methods.OneSampleZ

namespace StatClaim.Methods.BinomialScore

/-- The two-sided score test of one rate. -/
def method : StatClaim.Semantics.Method := OneSampleZ.method "binomial_score_test" "OneSampleScoreAnalysisIR" false

end StatClaim.Methods.BinomialScore

namespace StatClaim.Methods.BinomialWald

/-- The two-sided Wald test of one rate. -/
def method : StatClaim.Semantics.Method := OneSampleZ.method "binomial_wald_test" "OneSampleWaldAnalysisIR" true

end StatClaim.Methods.BinomialWald
