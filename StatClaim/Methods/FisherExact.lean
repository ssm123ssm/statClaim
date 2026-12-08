module

public import StatClaim.Methods.Plans

/-!
# Fisher's exact test of association

Fisher's exact test of no association between a binary exposure and a binary outcome in an
observational study. When the design fixes both groups (a case-control study, or a cohort
with fixed exposure groups) the counts are two binomials; otherwise they are a mixture over
the exposure total. The study tells which, and a canonical test records the one it gives.

Trusted: the form, the contract and the statements. Lean checks the proofs.
-/

@[expose] public section

set_option autoImplicit false

namespace StatClaim.Methods.FisherExact

open MeasureTheory StatClaim.Semantics StatClaim.Modules

inductive Data where
  | groups (design : StudyDesign) (null : StudyNull) (alpha : SignificanceLevel)
  | mixture (design : StudyDesign) (null : StudyNull) (alpha : SignificanceLevel)

def Data.design : Data → StudyDesign
  | .groups design .. | .mixture design .. => design

def Data.null : Data → StudyNull
  | .groups _ null _ | .mixture _ null _ => null

def Data.alpha : Data → SignificanceLevel
  | .groups _ _ alpha | .mixture _ _ alpha => alpha

def form (d : Data) : Form :=
  .object [("alpha", some (.level d.alpha)), ("design", some d.design.form),
    ("null", some d.null.form), ("test", some (.str "fisher_exact"))]

/-- Whether the study fixes both groups. -/
def fixesGroups (study : Study) : Bool :=
  study.design == .case_control || (study.exposed.isSome && study.unexposed.isSome)

def canonical : Data → Bool
  | .groups design .. => fixesGroups design.model
  | .mixture design .. => !fixesGroups design.model

theorem form_injective (a b : Data) (ca : canonical a = true) (cb : canonical b = true)
    (h : form a = form b) :
    true = true ∧ (none : Option (List ℕ)).isSome = (none : Option (List ℕ)).isSome ∧
      (none = (none : Option (List ℕ)) → a = b) := by
  refine ⟨rfl, rfl, fun _ => ?_⟩
  unfold form at h
  same_object h as e
  simp at e
  cases a <;> cases b <;> simp only [Data.alpha, Data.design, Data.null] at e <;>
    casesm* _ ∧ _ <;> subst_vars <;> simp_all [canonical]

def fits : Data → Bool
  | .groups design .. =>
    match design.model.groups with
    | some (first, second) => decide (0 < first ∧ 0 < second)
    | none => false
  | .mixture design .. =>
    let study := design.model
    study.groups.isNone && decide (study.design = .cohort ∨ study.design = .cross_sectional) &&
    decide (0 < study.n.getD 0)

def typeI : Certified Data where
  Statement
    | .groups design _ alpha => fisherGroupsTypeI.Statement (design.model.groupSizes, alpha)
    | .mixture design _ alpha => mixtureTypeI.Statement (design.model.n.getD 0, alpha)
  Hint
    | .groups .. => fisherGroupsTypeI.Hint
    | .mixture .. => mixtureTypeI.Hint
  empty
    | .groups .. => fisherGroupsTypeI.empty
    | .mixture .. => mixtureTypeI.empty
  check
    | .groups design _ alpha, h => fisherGroupsTypeI.check (design.model.groupSizes, alpha) h
    | .mixture design _ alpha, h => mixtureTypeI.check (design.model.n.getD 0, alpha) h
  sound := by
    intro d h checked
    cases d with
    | groups => exact fisherGroupsTypeI.sound _ h checked
    | mixture => exact mixtureTypeI.sound _ h checked

def result : Data → ResultData → Checked Unit
  | .groups design _ alpha, .association observed reported =>
    groupsResult.atInput (design.model, alpha, observed, reported)
  | .mixture design _ alpha, .association observed reported =>
    mixtureResult.atInput (design.model, alpha, observed, reported)
  | _, _ => Checked.unsupported

def plan (d : Data) (range : Option SearchRange) (target : PlanningTarget)
    (selected : PlanSelection) : Checked Unit :=
  match target.point, selected, d with
  | .association _ _ p none, .arms sizes, .groups design _ alpha =>
    let spec := groupPlan.atInput ⟨sizes, alpha, p, target, range⟩
    spec.require (fun _ => range.isSome || decide (sizes = design.model.groupSizes))
  | .association _ _ p (some exposed), .count n, .mixture design _ alpha =>
    let spec := totalPlan.atInput ⟨n, alpha, exposed, p, target, range⟩
    spec.require (fun _ => range.isSome || decide (design.model.n = some n))
  | _, _, _ => Checked.unsupported

def method : Method where
  key := "fisher_exact"
  Data := Data
  form := form
  binding := "AssociationAnalysisIR"
  cohort := fun d => d.design.model.design == .cohort
  canonical := canonical
  form_key := fun _ => by simp [form, Form.text]
  form_injective := form_injective
  check := fun d =>
    let study := d.design.model
    decide (d.null.model = study) && decide (study.survey = .simple_random) &&
    decide (study.exposureScale = .binary) && decide (study.outcomeScale = .binary) &&
    fits d && decide (0 < d.alpha.value ∧ d.alpha.value < 1)
  level := Data.alpha
  fixed := fun d => d.design.stopping == .fixed
  finiteSample := true
  composable := true
  assumable := fun _ => true
  typeI := typeI
  result := result
  plan := plan

noncomputable def member : Member method where
  view
    | .groups design _ alpha => fisherGroupsModule.view (design.model.groupSizes, alpha)
    | .mixture design _ alpha => mixtureModule.view (design.model.n.getD 0, alpha)
  null
    | .groups design _ alpha => fisherGroupsModule.null (design.model.groupSizes, alpha)
    | .mixture design _ alpha => mixtureModule.null (design.model.n.getD 0, alpha)
  reject
    | .groups design _ alpha => (fisherGroupsModule.procedure (design.model.groupSizes, alpha)).reject
    | .mixture design _ alpha => (mixtureModule.procedure (design.model.n.getD 0, alpha)).reject
  measurable
    | .groups design _ alpha =>
      (fisherGroupsModule.procedure (design.model.groupSizes, alpha)).measurable
    | .mixture design _ alpha => (mixtureModule.procedure (design.model.n.getD 0, alpha)).measurable
  bound
    | .groups design _ alpha, holds =>
      fisherGroupsModule.bound (design.model.groupSizes, alpha) holds
    | .mixture design _ alpha, holds => mixtureModule.bound (design.model.n.getD 0, alpha) holds

end StatClaim.Methods.FisherExact
