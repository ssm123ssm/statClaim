module

public import StatClaim.Methods.GlobalDomainRange
public import StatClaim.Modules.Fisher
public import StatClaim.Interface.Families

/-!
# Fisher's exact test on two binomial arms

Three variants share the key `fisher`: the two-sided test, the one-sided test of a
greater treatment proportion, and the test of a risk-difference margin on a grid with
declared rejection thresholds. The canonical form tells them apart by its `alternative`.

Trusted: the form, the contract and the statements. Lean checks the proofs.
-/

@[expose] public section

set_option autoImplicit false

namespace StatClaim.Methods.Fisher

open MeasureTheory StatClaim.Semantics StatClaim.Interface

inductive Data where
  | twoSided (design : Design) (null : Null) (alpha : SignificanceLevel)
  | greater (design : Design) (null : Null) (alpha : SignificanceLevel)
  /-- The margin repeats the null's value; the thresholds are printed beside the test. -/
  | margin (design : Design) (null : Null) (alpha : SignificanceLevel) (margin : ℚ)
      (thresholds : List ℕ)

def Data.design : Data → Design
  | .twoSided design .. | .greater design .. | .margin design .. => design

def Data.null : Data → Null
  | .twoSided _ null _ | .greater _ null _ | .margin _ null _ .. => null

def Data.alpha : Data → SignificanceLevel
  | .twoSided _ _ alpha | .greater _ _ alpha | .margin _ _ alpha .. => alpha

def Data.sizes (d : Data) : FixedSampleDesign := d.design.model.sizes

def form : Data → Form
  | .twoSided design null alpha => .object [("alpha", some (.level alpha)),
      ("design", some design.form), ("null", some null.form), ("test", some (.str "fisher"))]
  | .greater design null alpha => .object [("alpha", some (.level alpha)),
      ("alternative", some (.str "greater")), ("design", some design.form),
      ("null", some null.form), ("test", some (.str "fisher"))]
  | .margin design null alpha .. => .object [("alpha", some (.level alpha)),
      ("alternative", some (.str "margin")), ("design", some design.form),
      ("null", some null.form), ("test", some (.str "fisher"))]

def thresholds : Data → Option (List ℕ)
  | .margin _ _ _ _ thresholds => some thresholds
  | _ => none

def canonical : Data → Bool
  | .margin _ null _ margin _ => null.value == some margin
  | _ => true

def assumable : Data → Bool
  | .twoSided .. => false
  | _ => true

theorem form_key (d : Data) : (form d).text "test" = some "fisher" := by
  cases d <;> simp [form, Form.text]

theorem form_injective (a b : Data) (ca : canonical a = true) (cb : canonical b = true)
    (h : form a = form b) :
    assumable a = assumable b ∧ (thresholds a).isSome = (thresholds b).isSome ∧
      (thresholds a = thresholds b → a = b) := by
  cases a <;> cases b <;> simp only [form] at h
  all_goals try separate h ["alternative"]
  all_goals same_object h as e
  all_goals simp at e
  all_goals casesm* _ ∧ _
  all_goals subst_vars
  all_goals simp_all [canonical, thresholds, assumable]

def check : Data → Bool
  | .twoSided design null _ =>
    null.fits design && decide (design.model.outcome = .binary) &&
    decide (null.key = .equal_proportions) && design.model.features.isEmpty
  | .greater design null alpha =>
    null.fits design && decide (design.model.outcome = .binary) &&
    decide (null.key = .proportion_difference_at_most) && decide (null.value = some 0) &&
    design.model.features.isEmpty && decide (0 < alpha.value) && decide (alpha.value < 1)
  | .margin design null alpha margin thresholds =>
    let sizes := design.model.sizes
    null.fits design && decide (design.model.outcome = .binary) &&
    decide (null.key = .proportion_difference_at_most ∧ null.value = some margin) &&
    design.model.features.isEmpty && decide (0 < alpha.value ∧ alpha.value < 1) &&
    decide (sizes.nControl ≤ 120 ∧ sizes.nTreatment ≤ 120 ∧ -1 < margin ∧ margin < 1) &&
    decide (thresholds.length = sizes.nControl + 1) &&
    thresholds.all (fun t => decide (t ≤ sizes.nTreatment + 1))

def oneSidedInput (d : Data) : OneSided.Input := (d.sizes, d.alpha)

def marginInput : Data → Margin.Input
  | .margin design _ alpha margin thresholds => ⟨design.model.sizes, alpha, margin, thresholds⟩
  | d => ⟨d.sizes, d.alpha, 0, []⟩

noncomputable section

/-- The two-sided Fisher test on a fixed design, as its module defines it. -/
def analysis (sizes : FixedSampleDesign) (alpha : SignificanceLevel) :=
  Modules.Fisher.analysis sizes (Core.StudyDesign.fixed (Modules.TwoArmBinomial.model sizes)) alpha

end

def typeI : Certified Data where
  Statement
    | .twoSided design _ alpha =>
      ((analysis design.model.sizes alpha).typeIClaim (Core.Compatibility.fixed _)
        (alpha.value : ℝ)).statement
    | .greater design _ alpha => OneSided.moduleSpec.typeI.Statement (design.model.sizes, alpha)
    | .margin design _ alpha margin thresholds =>
      Margin.moduleSpec.typeI.Statement ⟨design.model.sizes, alpha, margin, thresholds⟩
  Hint
    | .twoSided .. => PUnit
    | .greater .. => OneSided.typeI.Hint
    | .margin .. => Margin.typeI.Hint
  empty
    | .twoSided .. => PUnit.unit
    | .greater .. => OneSided.typeI.empty
    | .margin .. => Margin.typeI.empty
  check
    | .twoSided .., _ => true
    | .greater design _ alpha, h => OneSided.typeI.check (design.model.sizes, alpha) h
    | .margin design _ alpha margin thresholds, h =>
      Margin.typeI.check ⟨design.model.sizes, alpha, margin, thresholds⟩ h
  sound := by
    intro d h checked
    cases d with
    | twoSided design _ alpha =>
      exact Modules.Fisher.typeI_statement design.model.sizes _ (Core.Compatibility.fixed _) alpha
    | greater design _ alpha => exact OneSided.typeI.sound _ h checked
    | margin design _ alpha margin thresholds => exact Margin.typeI.sound _ h checked

def question : Data → Option (String × Generated.NullKey × Option ℚ)
  | .twoSided _ null _ => some ("fisher", null.key, null.value)
  | .greater _ null _ => some ("fisher_one_sided", null.key, null.value)
  | .margin _ null .. => some ("difference_test", null.key, null.value)

def result : Data → ResultData → Checked Unit
  | .twoSided design _ alpha, .fisher observed reported low high bound =>
    fisherResult.atInput ⟨design.model.sizes, alpha, observed, reported, low, high, bound⟩
  | .margin design _ alpha value thresholds, .margin observed rejected bound gridded =>
    let spec := marginResult.atInput
      (⟨design.model.sizes, alpha, gridded, thresholds⟩, observed, rejected, bound)
    { spec with check := fun x h => decide (gridded = value) && spec.check x h,
                sound := fun x h checked => spec.sound x h (Bool.and_eq_true_iff.mp checked).2 }
  | _, _ => Checked.unsupported

def plan (d : Data) (range : Option SearchRange) (target : PlanningTarget)
    (selected : PlanSelection) : Checked Unit :=
  let spec (method : ArmMethod) (p : BinomialPoint) (sizes : FixedSampleDesign) :=
    let checked := armPlan.atInput ⟨method, sizes, d.alpha, p, target.error, target.power, range⟩
    checked.require (fun _ => range.isSome || decide (sizes = d.sizes))
  match target.point, selected, d with
  | .arms p, .arms sizes, .twoSided .. => spec .twoSided p sizes
  | .arms p, .arms sizes, .greater .. => spec .oneSided p sizes
  | .riskDifference negligible meaningful maximum, .arms sizes, .greater .. =>
    domainPlan.atInput ⟨sizes, d.alpha, negligible, meaningful, maximum,
      target.power, target.error, d.sizes, range⟩
  | .riskDifference negligible meaningful maximum, .globalDomainRange n k method rows, .greater .. =>
    match range with
    | some r => globalDomainPlan.atInput ⟨d.alpha, negligible, meaningful, maximum,
        target.power, target.error, d.sizes, ⟨r.ratio, r.positive, r.high⟩, n, k, method, rows⟩
    | none => Checked.unsupported
  | .riskDifference negligible meaningful maximum, .domainRange rows, .greater .. =>
    match range with
    | some r => domainRangePlan.atInput ⟨d.alpha, negligible, meaningful, maximum,
        target.power, target.error, d.sizes, r, rows⟩
    | none => Checked.unsupported
  | _, _, _ => Checked.unsupported

def method : Method where
  key := "fisher"
  Data := Data
  form := form
  binding := "AnalysisIR"
  thresholds := thresholds
  canonical := canonical
  assumable := assumable
  jointMember
    | .twoSided .. => true
    | _ => false
  form_key := form_key
  form_injective := form_injective
  check := check
  level := Data.alpha
  fixed := fun d => d.design.stopping == .fixed
  finiteSample := true
  composable := true
  typeI := typeI
  question := question
  sizes := fun d => some (d.sizes.nControl, d.sizes.nTreatment)
  gridMargin
    | .margin _ _ _ margin _ => some margin
    | _ => none
  observes
    | .greater .. => true
    | _ => false
  observed
    | .greater design _ alpha, o, r => OneSided.result.atInput ((design.model.sizes, alpha), o, r)
    | _, _, _ => Checked.unsupported
  result := result
  plan := plan

noncomputable section

theorem twoSided_bound (sizes : FixedSampleDesign) (alpha : SignificanceLevel) :
    ∀ θ, (analysis sizes alpha).hypothesis θ →
      ((binomialView sizes).base.law θ).real (analysis sizes alpha).procedure.rejectionEvent ≤
        alpha.value :=
  model_bound (Core.Compatibility.fixed _) (Modules.Fisher.typeI_statement sizes
    (Core.StudyDesign.fixed (Modules.TwoArmBinomial.model sizes)) (Core.Compatibility.fixed _) alpha)

def memberView : Data → View
  | .twoSided design .. => binomialView design.model.sizes
  | .greater design _ alpha => OneSided.moduleSpec.view (design.model.sizes, alpha)
  | .margin design _ alpha margin thresholds =>
    Margin.moduleSpec.view ⟨design.model.sizes, alpha, margin, thresholds⟩

def member : Member method where
  view := memberView
  null
    | .twoSided design _ alpha => (analysis design.model.sizes alpha).hypothesis
    | .greater design _ alpha => OneSided.moduleSpec.null (design.model.sizes, alpha)
    | .margin design _ alpha margin thresholds =>
      Margin.moduleSpec.null ⟨design.model.sizes, alpha, margin, thresholds⟩
  reject
    | .twoSided design _ alpha => (analysis design.model.sizes alpha).procedure.rejectionEvent
    | .greater design _ alpha => (OneSided.moduleSpec.procedure (design.model.sizes, alpha)).reject
    | .margin design _ alpha margin thresholds =>
      (Margin.moduleSpec.procedure ⟨design.model.sizes, alpha, margin, thresholds⟩).reject
  measurable
    | .twoSided design _ alpha => (analysis design.model.sizes alpha).procedure.rejection_measurable
    | .greater design _ alpha => (OneSided.moduleSpec.procedure (design.model.sizes, alpha)).measurable
    | .margin design _ alpha margin thresholds =>
      (Margin.moduleSpec.procedure ⟨design.model.sizes, alpha, margin, thresholds⟩).measurable
  bound
    | .twoSided design _ alpha, _ => twoSided_bound design.model.sizes alpha
    | .greater design _ alpha, holds => OneSided.moduleSpec.bound (design.model.sizes, alpha) holds
    | .margin design _ alpha margin thresholds, holds =>
      Margin.moduleSpec.bound ⟨design.model.sizes, alpha, margin, thresholds⟩ holds

end

end StatClaim.Methods.Fisher
