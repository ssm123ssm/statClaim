module

public import StatClaim.Methods.Plans

/-!
# McNemar's exact test

The exact test of no association in a matched case-control study: under the null each
discordant pair is equally likely to favour the case or the control.

Trusted: the form, the contract and the statements. Lean checks the proofs.
-/

@[expose] public section

set_option autoImplicit false

namespace StatClaim.Methods.McNemar

open MeasureTheory StatClaim.Semantics StatClaim.Modules

structure Data where
  design : StudyDesign
  null : StudyNull
  alpha : SignificanceLevel

def Data.input (d : Data) : StudyLevel := (d.design.model.pairs.getD 0, d.alpha)

def form (d : Data) : Form :=
  .object [("alpha", some (.level d.alpha)), ("design", some d.design.form),
    ("null", some d.null.form), ("test", some (.str "mcnemar"))]

/-- The form determines the data. -/
theorem form_injective : Function.Injective form := by
  intro a b h
  unfold form at h
  same_object h as e
  simp at e
  obtain ⟨_, _, _⟩ := a; obtain ⟨_, _, _⟩ := b
  simp_all

def method : Method where
  key := "mcnemar"
  Data := Data
  form := form
  binding := "MatchedAnalysisIR"
  cohort := fun d => d.design.model.design == .cohort
  form_key := fun _ => by simp [form, Form.text]
  form_injective := Method.form_injective_of _ form_injective
  check := fun d =>
    let study := d.design.model
    decide (d.null.model = study) && decide (study.survey = .simple_random) &&
    decide (study.exposureScale = .binary) && decide (study.outcomeScale = .binary) &&
    decide (study.design = .matched_case_control ∧ 0 < study.pairs.getD 0) &&
    decide (0 < d.alpha.value ∧ d.alpha.value < 1)
  level := Data.alpha
  fixed := fun d => d.design.stopping == .fixed
  finiteSample := true
  composable := true
  assumable := fun _ => true
  typeI := (matchedTypeI.along Data.input).certified
  result := fun d r =>
    match r with
    | .matched observed reported => matchedResult.atInput (d.design.model, d.alpha, observed, reported)
    | _ => Checked.unsupported
  plan := fun d range target selected =>
    match target.point, selected with
    | .matched discordant odds share, .count n =>
      let spec := matchedPlan.atInput ⟨n, d.alpha, discordant, share, odds, target, range⟩
      spec.require (fun _ => range.isSome || decide (d.design.model.pairs = some n))
    | _, _ => Checked.unsupported

noncomputable def member : Member method :=
  matchedModule.member method Data.input (fun _ h => h) (fun _ => rfl)

end StatClaim.Methods.McNemar
