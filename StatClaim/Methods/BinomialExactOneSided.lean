module

public import StatClaim.Methods.Plans

/-!
# The exact one-sided binomial test

The exact test of a response rate in one binomial sample that rejects above a critical count.
Programs plan it and report its results; it has no Type I request of its own.

Trusted: the form, the contract and the statements. Lean checks the proofs.
-/

@[expose] public section

set_option autoImplicit false

namespace StatClaim.Methods.BinomialExactOneSided

open MeasureTheory StatClaim.Semantics

structure Data where
  n : ℕ
  nullRate : ProbabilityFraction
  alpha : ProbabilityFraction

def form (d : Data) : Form :=
  .object [("alpha", some (.prob d.alpha)), ("model", some (oneArmForm d.n)),
    ("null_rate", some (.prob d.nullRate)), ("test", some (.str "binomial_exact_one_sided"))]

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
  key := "binomial_exact_one_sided"
  Data := Data
  form := form
  binding := "OneSampleAnalysisIR"
  form_key := fun _ => by simp [form, Form.text]
  form_injective := form_injective
  check := fun d => decide (0 < d.n ∧ d.n ≤ 1000) && d.nullRate.interior && d.alpha.interior
  level := fun _ => defaultLevel
  fixed := fun _ => true
  finiteSample := false
  hasTypeI := false
  oneArm := true
  typeI := Checked.unsupported.certified
  result := fun d r =>
    match r with
    | .oneSample count critical reported =>
      oneSampleResult.atInput ⟨d.n, d.nullRate, d.alpha, count, critical, reported⟩
    | _ => Checked.unsupported
  plan := fun d range target selected =>
    match target.point, selected with
    | .response rate, .oneSample n critical =>
      let spec := oneSamplePlan.atInput
        ⟨n, critical, d.alpha, ⟨d.nullRate, rate, target.error, target.power⟩, range⟩
      spec.require (fun _ => range.isSome || decide (n = d.n))
    | _, _ => Checked.unsupported

end StatClaim.Methods.BinomialExactOneSided
