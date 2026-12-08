module

public import StatClaim.Methods.Exact

/-!
# McNemar's asymptotic test

McNemar's chi-squared statistic in a matched case-control study, rejecting when it exceeds
a cutoff. Its Type I error is checked exactly, over every discordance probability.

Trusted: the form, the contract and the statements. Lean checks the proofs.
-/

@[expose] public section

set_option autoImplicit false

namespace StatClaim.Methods.McNemarAsymptotic

open MeasureTheory StatClaim.Semantics StatClaim.Modules

structure Data where
  design : StudyDesign
  null : StudyNull
  alpha : SignificanceLevel
  cutoff : ℚ

def Data.input (d : Data) : AsymptoticMcNemar.Input :=
  ⟨d.design.model.pairs.getD 0, d.alpha, d.cutoff⟩

def form (d : Data) : Form :=
  .object [("alpha", some (.level d.alpha)), ("design", some d.design.form),
    ("null", some d.null.form), ("squared_cutoff", some (.rat d.cutoff)),
    ("test", some (.str "mcnemar_asymptotic"))]

theorem form_injective (a b : Data) (_ : true = true) (_ : true = true) (h : form a = form b) :
    true = true ∧ (none : Option (List ℕ)).isSome = (none : Option (List ℕ)).isSome ∧
      (none = (none : Option (List ℕ)) → a = b) := by
  refine ⟨rfl, rfl, fun _ => ?_⟩
  unfold form at h
  same_object h as e
  simp at e
  obtain ⟨_, _, _, _⟩ := a; obtain ⟨_, _, _, _⟩ := b
  simp_all

def method : Method where
  key := "mcnemar_asymptotic"
  Data := Data
  form := form
  binding := "AsymptoticMcNemarAnalysisIR"
  cohort := fun d => d.design.model.design == .cohort
  form_key := fun _ => by simp [form, Form.text]
  form_injective := form_injective
  check := fun d =>
    let study := d.design.model
    decide (d.null.model = study) && decide (study.survey = .simple_random) &&
    decide (study.exposureScale = .binary) && decide (study.outcomeScale = .binary) &&
    decide (study.design = .matched_case_control ∧ 0 < study.pairs.getD 0 ∧ 0 < d.cutoff) &&
    decide (0 < d.alpha.value ∧ d.alpha.value < 1)
  level := Data.alpha
  fixed := fun d => d.design.stopping == .fixed
  finiteSample := true
  composable := true
  assumable := fun _ => true
  typeI := (AsymptoticMcNemar.typeI.along Data.input).certified
  Witness := ℚ × ℚ
  refute := fun d w => AsymptoticMcNemar.checkCounterexample d.input w.1 w.2
  refute_sound := fun d w _ valid => AsymptoticMcNemar.counterexample d.input w.1 w.2 valid

noncomputable def member : Member method :=
  AsymptoticMcNemar.moduleSpec.member method Data.input (fun _ h => h) (fun _ => rfl)

end StatClaim.Methods.McNemarAsymptotic
