module

public import StatClaim.Methods.Exact

/-!
# Randomisation tests

A test of the sharp null of no effect that compares any statistic with its distribution over
the declared randomisation scheme, exactly or with drawn assignments.

Trusted: the form, the contract and the statement. Lean checks the proofs.
-/

@[expose] public section

set_option autoImplicit false

namespace StatClaim.Methods.Randomisation

open MeasureTheory StatClaim.Semantics

abbrev Data := Randomised

def form (r : Data) : Form :=
  .object [("alpha", some (.level r.alpha)), ("design", some r.design.form),
    ("draws", r.draws.map .nat),
    ("null", some (.object [("model", some r.nullModel.form),
      ("predicate", some (.str "no_effect"))])),
    ("test", some (.str "randomisation"))]

/-- The form determines the data. -/
theorem form_injective : Function.Injective form := by
  intro a b h
  unfold form at h
  same_object h as e
  simp [Form.object] at e
  casesm* _ ∧ _
  obtain ⟨_, _, _, _⟩ := a; obtain ⟨_, _, _, _⟩ := b
  simp_all

def method : Method where
  key := "randomisation"
  Data := Data
  form := form
  binding := "RandomisationAnalysisIR"
  form_key := fun _ => by simp [form, Form.text]
  form_injective := Method.form_injective_of _ form_injective
  check := Randomised.check
  level := Randomised.alpha
  fixed := fun r => r.design.stopping == .fixed
  finiteSample := true
  assumable := fun _ => true
  typeI := Randomised.typeI.certified

end StatClaim.Methods.Randomisation
