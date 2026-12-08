module

public import StatClaim.Methods.Plans

/-!
# Two-stage single-arm designs

A two-stage design for one response rate that continues past an interim look and rejects at
the end, by count thresholds or by posterior probabilities. Programs plan it and report its
results; it has no Type I request of its own.

Trusted: the form, the contract and the statements. Lean checks the proofs.
-/

@[expose] public section

set_option autoImplicit false

namespace StatClaim.Methods.TwoStage

open MeasureTheory StatClaim.Semantics

structure Data where
  stages : Stages
  rule : StageRule
  nullRate : ProbabilityFraction

def form (d : Data) : Form :=
  .object [("design", some d.stages.form), ("null_rate", some (.prob d.nullRate)),
    ("rule", some d.rule.form), ("test", some (.str "two_stage"))]

theorem form_injective (a b : Data) (_ : true = true) (_ : true = true) (h : form a = form b) :
    false = false ∧ (none : Option (List ℕ)).isSome = (none : Option (List ℕ)).isSome ∧
      (none = (none : Option (List ℕ)) → a = b) := by
  refine ⟨rfl, rfl, fun _ => ?_⟩
  unfold form at h
  same_object h as e
  simp at e
  obtain ⟨_, _, _⟩ := a; obtain ⟨_, _, _⟩ := b
  simp_all

def method : Method where
  key := "two_stage"
  Data := Data
  form := form
  binding := "TwoStageAnalysisIR"
  form_key := fun _ => by simp [form, Form.text]
  form_injective := form_injective
  check := fun d =>
    let s := d.stages
    decide (0 < s.first ∧ s.first ≤ 200 ∧ 0 < s.second ∧ s.second ≤ 200) &&
    d.nullRate.interior && d.rule.check s
  level := fun _ => defaultLevel
  fixed := fun _ => true
  finiteSample := false
  hasTypeI := false
  typeI := Checked.unsupported.certified
  result := fun d r =>
    match r with
    | .twoStage first second continued rejected bound =>
      stageResult.atInput ⟨d.stages, d.rule, d.nullRate, first, second, continued, rejected, bound⟩
    | _ => Checked.unsupported
  plan := fun d range target selected =>
    match target.point, selected with
    | .response rate, .stages sizes rule =>
      if range.isSome then Checked.unsupported
      else
        -- The declared rule, rather than a selected replacement, defines a feasibility claim.
        let spec := stagedPlan.atInput ⟨d.stages, d.rule, ⟨d.nullRate, rate, target.error, target.power⟩⟩
        spec.require (fun _ => decide (sizes = d.stages ∧ rule = d.rule))
    | _, _ => Checked.unsupported

end StatClaim.Methods.TwoStage
