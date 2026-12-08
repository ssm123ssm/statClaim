module

public import StatClaim.Methods.Plans

/-!
# The exact test of equal incidence rates

The conditional exact test of equal incidence rates in a person-time cohort: given the total
events, the exposed events are binomial with the exposed share of person-time.

Trusted: the form, the contract and the statements. Lean checks the proofs.
-/

@[expose] public section

set_option autoImplicit false

namespace StatClaim.Methods.RateTest

open MeasureTheory StatClaim.Semantics StatClaim.Modules

structure Data where
  design : StudyDesign
  null : StudyNull
  alpha : SignificanceLevel

def form (d : Data) : Form :=
  .object [("alpha", some (.level d.alpha)), ("design", some d.design.form),
    ("null", some d.null.form), ("test", some (.str "rate_test"))]

theorem form_injective (a b : Data) (_ : true = true) (_ : true = true) (h : form a = form b) :
    true = true ∧ (none : Option (List ℕ)).isSome = (none : Option (List ℕ)).isSome ∧
      (none = (none : Option (List ℕ)) → a = b) := by
  refine ⟨rfl, rfl, fun _ => ?_⟩
  unfold form at h
  same_object h as e
  simp at e
  obtain ⟨_, _, _⟩ := a; obtain ⟨_, _, _⟩ := b
  simp_all

def method : Method where
  key := "rate_test"
  Data := Data
  form := form
  binding := "RateAnalysisIR"
  cohort := fun d => d.design.model.design == .cohort
  form_key := fun _ => by simp [form, Form.text]
  form_injective := form_injective
  check := fun d =>
    let study := d.design.model
    decide (d.null.model = study) && decide (study.survey = .simple_random) &&
    decide (study.exposureScale = .binary) && decide (study.outcomeScale = .binary) &&
    decide (study.design = .person_time_cohort) &&
    decide (0 < d.alpha.value ∧ d.alpha.value < 1)
  level := Data.alpha
  fixed := fun d => d.design.stopping == .fixed
  finiteSample := true
  composable := true
  assumable := fun _ => true
  typeI := (incidenceTypeI.along Data.alpha).certified
  result := fun d r =>
    match r with
    | .rate observed share reported =>
      rateResult.atInput (d.design.model, d.alpha, observed, share, reported)
    | _ => Checked.unsupported
  plan := fun d range target selected =>
    match target.point, selected with
    | .rate ratio exposed unexposed events reference rate, .count n =>
      let spec := ratePlan.atInput
        ⟨n, d.alpha, ratio, exposed, unexposed, reference, rate, target, range⟩
      spec.require (fun _ => range.isSome || decide (events = some n))
    | _, _ => Checked.unsupported

noncomputable def member : Member method :=
  incidenceModule.member method Data.alpha (fun _ h => h) (fun _ => rfl)

end StatClaim.Methods.RateTest
