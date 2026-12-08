module

public import StatClaim.Methods.EqualProportions

/-!
# The likelihood-ratio test of equal proportions

The likelihood ratio of a two-by-two table, rejecting when it exceeds a cutoff: a decidable
rule on the counts (`EqualProportionsRule`).

Trusted: the form, the contract and the rule. Lean checks the proofs.
-/

@[expose] public section

set_option autoImplicit false

namespace StatClaim.Methods.LikelihoodRatio

open MeasureTheory StatClaim.Semantics StatClaim.Modules

structure Data where
  design : Design
  null : Null
  alpha : SignificanceLevel
  cutoff : ℚ

def Data.sizes (d : Data) : FixedSampleDesign := d.design.model.sizes

instance : EqualProportionsRule Data where
  sizes := Data.sizes
  alpha := Data.alpha
  rejects d := Modules.LikelihoodRatio.rejects d.sizes.nControl d.sizes.nTreatment
    d.cutoff.num.toNat d.cutoff.den
  decidable _ := inferInstance

def form (d : Data) : Form :=
  .object [("alpha", some (.level d.alpha)), ("design", some d.design.form),
    ("null", some d.null.form), ("ratio_cutoff", some (.rat d.cutoff)),
    ("test", some (.str "likelihood_ratio_test"))]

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
  key := "likelihood_ratio_test"
  Data := Data
  form := form
  binding := "LikelihoodRatioAnalysisIR"
  form_key := fun _ => by simp [form, Form.text]
  form_injective := form_injective
  check := fun d =>
    d.null.fits d.design && decide (d.design.model.outcome = .binary) &&
    decide (d.null.key = .equal_proportions) && d.design.model.features.isEmpty &&
    decide (1 < d.cutoff)
  level := Data.alpha
  fixed := fun d => d.design.stopping == .fixed
  finiteSample := true
  composable := true
  assumable := fun _ => true
  typeI := (EqualProportionsRule.typeI Data).certified
  question := fun d => some ("likelihood_ratio_test", d.null.key, d.null.value)
  sizes := fun d => some (d.sizes.nControl, d.sizes.nTreatment)
  Witness := ℚ × ℚ
  refute := EqualProportionsRule.refute
  refute_sound := fun d w _ valid => EqualProportionsRule.refute_sound d w valid

noncomputable def member : Member method :=
  (EqualProportionsRule.moduleSpec Data).member method id (fun _ h => h) (fun _ => rfl)

end StatClaim.Methods.LikelihoodRatio
