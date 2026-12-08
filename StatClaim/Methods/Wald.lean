module

public import StatClaim.Methods.EqualProportions

/-!
# The Wald test of equal proportions

The two-proportion Wald test with unpooled variance, rejecting when the squared statistic
exceeds a cutoff. On equal arms its region is the balanced Z region (`Modules.Wald`); on
unequal arms it is a decidable rule on the counts (`EqualProportionsRule`). The form does not
say which: the arm sizes do, and a canonical test records the one they give.

Trusted: the form, the contract and the statements. Lean checks the proofs.
-/

@[expose] public section

set_option autoImplicit false

namespace StatClaim.Methods.Wald

open MeasureTheory StatClaim.Semantics StatClaim.Modules

inductive Data where
  | balanced (design : Design) (null : Null) (alpha : SignificanceLevel) (cutoff : ℚ)
  | unbalanced (design : Design) (null : Null) (alpha : SignificanceLevel) (cutoff : ℚ)

def Data.design : Data → Design
  | .balanced design .. | .unbalanced design .. => design

def Data.null : Data → Null
  | .balanced _ null .. | .unbalanced _ null .. => null

def Data.alpha : Data → SignificanceLevel
  | .balanced _ _ alpha _ | .unbalanced _ _ alpha _ => alpha

def Data.cutoff : Data → ℚ
  | .balanced _ _ _ cutoff | .unbalanced _ _ _ cutoff => cutoff

def Data.sizes (d : Data) : FixedSampleDesign := d.design.model.sizes

def form (d : Data) : Form :=
  .object [("alpha", some (.level d.alpha)), ("design", some d.design.form),
    ("null", some d.null.form), ("squared_cutoff", some (.rat d.cutoff)),
    ("test", some (.str "wald_test"))]

def canonical : Data → Bool
  | .balanced design .. => decide (design.model.sizes.nControl = design.model.sizes.nTreatment)
  | .unbalanced design .. => decide (design.model.sizes.nControl ≠ design.model.sizes.nTreatment)

theorem form_key (d : Data) : (form d).text "test" = some "wald_test" := by
  simp [form, Form.text]

theorem form_injective (a b : Data) (ca : canonical a = true) (cb : canonical b = true)
    (h : form a = form b) :
    true = true ∧ (none : Option (List ℕ)).isSome = (none : Option (List ℕ)).isSome ∧
      (none = (none : Option (List ℕ)) → a = b) := by
  refine ⟨rfl, rfl, fun _ => ?_⟩
  unfold form at h
  same_object h as e
  simp at e
  cases a <;> cases b <;> simp only [Data.alpha, Data.design, Data.null, Data.cutoff] at e <;>
    casesm* _ ∧ _ <;> subst_vars <;> simp_all [canonical]

/-- The test on unequal arms, as a rule on the counts. -/
structure Unbalanced where
  sizes : FixedSampleDesign
  alpha : SignificanceLevel
  cutoff : ℚ

instance : EqualProportionsRule Unbalanced where
  sizes := Unbalanced.sizes
  alpha := Unbalanced.alpha
  rejects u := UnpooledWald.rejects u.sizes.nControl u.sizes.nTreatment u.cutoff.num.toNat
    u.cutoff.den
  decidable _ := inferInstance

def Data.unbalancedInput (d : Data) : Unbalanced := ⟨d.sizes, d.alpha, d.cutoff⟩

def Data.balancedInput (d : Data) : ProportionZExact.Input := ⟨d.sizes, d.alpha, d.cutoff⟩

def typeI : Certified Data where
  Statement
    | .balanced design _ alpha cutoff =>
      (ProportionZExact.typeI false).Statement ⟨design.model.sizes, alpha, cutoff⟩
    | .unbalanced design _ alpha cutoff =>
      (EqualProportionsRule.typeI Unbalanced).Statement ⟨design.model.sizes, alpha, cutoff⟩
  Hint
    | .balanced .. => (ProportionZExact.typeI false).Hint
    | .unbalanced .. => (EqualProportionsRule.typeI Unbalanced).Hint
  empty
    | .balanced .. => (ProportionZExact.typeI false).empty
    | .unbalanced .. => (EqualProportionsRule.typeI Unbalanced).empty
  check
    | .balanced design _ alpha cutoff, h =>
      (ProportionZExact.typeI false).check ⟨design.model.sizes, alpha, cutoff⟩ h
    | .unbalanced design _ alpha cutoff, h =>
      (EqualProportionsRule.typeI Unbalanced).check ⟨design.model.sizes, alpha, cutoff⟩ h
  sound := by
    intro d h checked
    cases d with
    | balanced => exact (ProportionZExact.typeI false).sound _ h checked
    | unbalanced => exact (EqualProportionsRule.typeI Unbalanced).sound _ h checked

def check (d : Data) : Bool :=
  let sizes := d.sizes
  d.null.fits d.design && decide (d.design.model.outcome = .binary) &&
  decide (d.null.key = .equal_proportions) && d.design.model.features.isEmpty &&
  match d with
  | .balanced .. => decide (sizes.nControl = sizes.nTreatment ∧ 0 < d.cutoff)
  | .unbalanced .. => decide (sizes.nControl ≠ sizes.nTreatment ∧ 0 < d.cutoff)

/-- On equal arms, a common rate and the test's exact rejection probability there, above
the level; on unequal arms, the same on the polynomial of the rule. -/
def refute : Data → ℚ × ℚ → Bool
  | .balanced design _ alpha cutoff, (rate, reported) =>
    let sizes := design.model.sizes
    decide (sizes.nTreatment = sizes.nControl) &&
      Modules.Wald.checkCounterexample sizes.nControl cutoff.num.toNat cutoff.den
        alpha.value rate reported (Modules.Wald.varianceAdjustment false cutoff.num.toNat)
  | .unbalanced design _ alpha cutoff, witness =>
    EqualProportionsRule.refute (⟨design.model.sizes, alpha, cutoff⟩ : Unbalanced) witness

theorem refute_sound (d : Data) (witness : ℚ × ℚ) (_ : (d.design.stopping == .fixed) = true)
    (valid : refute d witness = true) : ¬ typeI.Statement d := by
  cases d with
  | balanced design null alpha cutoff =>
    obtain ⟨rate, reported⟩ := witness
    obtain ⟨compatible, checked⟩ := Bool.and_eq_true_iff.mp valid
    obtain ⟨θ, equal, _, exactRate, excess⟩ := Modules.Wald.exact_at_of_check
      design.model.sizes (of_decide_eq_true compatible) cutoff.num.toNat cutoff.den
      cutoff.den_pos alpha.value rate reported
      (Modules.Wald.varianceAdjustment false cutoff.num.toNat) checked
    intro holds
    exact (not_le_of_gt (exactRate ▸ excess)) (holds θ equal)
  | unbalanced design null alpha cutoff =>
    exact EqualProportionsRule.refute_sound _ witness valid

def method : Method where
  key := "wald_test"
  Data := Data
  form := form
  binding := "WaldAnalysisIR"
  canonical := canonical
  form_key := form_key
  form_injective := form_injective
  check := check
  level := Data.alpha
  fixed := fun d => d.design.stopping == .fixed
  finiteSample := true
  composable := true
  assumable := fun _ => true
  typeI := typeI
  question := fun d => some ("wald_test", d.null.key, d.null.value)
  sizes := fun d => some (d.sizes.nControl, d.sizes.nTreatment)
  Witness := ℚ × ℚ
  refute := refute
  refute_sound := refute_sound

noncomputable def member : Member method where
  view
    | .balanced design _ alpha cutoff =>
      (ProportionZExact.moduleSpec false).view ⟨design.model.sizes, alpha, cutoff⟩
    | .unbalanced design _ alpha cutoff =>
      (EqualProportionsRule.moduleSpec Unbalanced).view ⟨design.model.sizes, alpha, cutoff⟩
  null
    | .balanced design _ alpha cutoff =>
      (ProportionZExact.moduleSpec false).null ⟨design.model.sizes, alpha, cutoff⟩
    | .unbalanced design _ alpha cutoff =>
      (EqualProportionsRule.moduleSpec Unbalanced).null ⟨design.model.sizes, alpha, cutoff⟩
  reject
    | .balanced design _ alpha cutoff =>
      ((ProportionZExact.moduleSpec false).procedure ⟨design.model.sizes, alpha, cutoff⟩).reject
    | .unbalanced design _ alpha cutoff =>
      ((EqualProportionsRule.moduleSpec Unbalanced).procedure
        ⟨design.model.sizes, alpha, cutoff⟩).reject
  measurable
    | .balanced design _ alpha cutoff =>
      ((ProportionZExact.moduleSpec false).procedure ⟨design.model.sizes, alpha, cutoff⟩).measurable
    | .unbalanced design _ alpha cutoff =>
      ((EqualProportionsRule.moduleSpec Unbalanced).procedure
        ⟨design.model.sizes, alpha, cutoff⟩).measurable
  bound
    | .balanced design _ alpha cutoff, holds =>
      (ProportionZExact.moduleSpec false).bound ⟨design.model.sizes, alpha, cutoff⟩ holds
    | .unbalanced design _ alpha cutoff, holds =>
      (EqualProportionsRule.moduleSpec Unbalanced).bound ⟨design.model.sizes, alpha, cutoff⟩ holds

end StatClaim.Methods.Wald
