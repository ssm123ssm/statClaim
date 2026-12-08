module

public import StatClaim.Methods.Exact

/-!
# The score test of equal proportions

The two-proportion Z test with pooled variance on equal arms, rejecting when the squared
statistic exceeds a cutoff (`Modules.Wald`, with the pooled adjustment).

Trusted: the form, the contract and the statements. Lean checks the proofs.
-/

@[expose] public section

set_option autoImplicit false

namespace StatClaim.Methods.Score

open MeasureTheory StatClaim.Semantics StatClaim.Modules

structure Data where
  design : Design
  null : Null
  alpha : SignificanceLevel
  cutoff : ℚ

def Data.sizes (d : Data) : FixedSampleDesign := d.design.model.sizes

def Data.input (d : Data) : ProportionZExact.Input := ⟨d.sizes, d.alpha, d.cutoff⟩

def form (d : Data) : Form :=
  .object [("alpha", some (.level d.alpha)), ("design", some d.design.form),
    ("null", some d.null.form), ("squared_cutoff", some (.rat d.cutoff)),
    ("test", some (.str "score_test"))]

theorem form_injective (a b : Data) (_ : true = true) (_ : true = true) (h : form a = form b) :
    true = true ∧ (none : Option (List ℕ)).isSome = (none : Option (List ℕ)).isSome ∧
      (none = (none : Option (List ℕ)) → a = b) := by
  refine ⟨rfl, rfl, fun _ => ?_⟩
  unfold form at h
  same_object h as e
  simp at e
  obtain ⟨_, _, _, _⟩ := a; obtain ⟨_, _, _, _⟩ := b
  simp_all

def refute (d : Data) : ℚ × ℚ → Bool
  | (rate, reported) =>
    decide (d.sizes.nTreatment = d.sizes.nControl) &&
      Modules.Wald.checkCounterexample d.sizes.nControl d.cutoff.num.toNat d.cutoff.den
        d.alpha.value rate reported (Modules.Wald.varianceAdjustment true d.cutoff.num.toNat)

theorem refute_sound (d : Data) (witness : ℚ × ℚ) (valid : refute d witness = true) :
    ¬ (ProportionZExact.typeI true).Statement d.input := by
  obtain ⟨rate, reported⟩ := witness
  obtain ⟨compatible, checked⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨θ, equal, _, exactRate, excess⟩ := Modules.Wald.exact_at_of_check
    d.sizes (of_decide_eq_true compatible) d.cutoff.num.toNat d.cutoff.den
    d.cutoff.den_pos d.alpha.value rate reported
    (Modules.Wald.varianceAdjustment true d.cutoff.num.toNat) checked
  intro holds
  exact (not_le_of_gt (exactRate ▸ excess)) (holds θ equal)

def method : Method where
  key := "score_test"
  Data := Data
  form := form
  binding := "ScoreAnalysisIR"
  form_key := fun _ => by simp [form, Form.text]
  form_injective := form_injective
  check := fun d =>
    d.null.fits d.design && decide (d.design.model.outcome = .binary) &&
    decide (d.null.key = .equal_proportions) && d.design.model.features.isEmpty &&
    decide (d.sizes.nControl = d.sizes.nTreatment ∧ 0 < d.cutoff)
  level := Data.alpha
  fixed := fun d => d.design.stopping == .fixed
  finiteSample := true
  composable := true
  assumable := fun _ => true
  typeI := ((ProportionZExact.typeI true).along Data.input).certified
  question := fun d => some ("score_test", d.null.key, d.null.value)
  sizes := fun d => some (d.sizes.nControl, d.sizes.nTreatment)
  Witness := ℚ × ℚ
  refute := refute
  refute_sound := fun d w _ valid => refute_sound d w valid

noncomputable def member : Member method :=
  (ProportionZExact.moduleSpec true).member method Data.input (fun _ h => h) (fun _ => rfl)

end StatClaim.Methods.Score
