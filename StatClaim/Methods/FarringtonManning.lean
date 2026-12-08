module

public import StatClaim.Methods.Exact

/-!
# The Farrington–Manning test of a risk-difference margin

The score test of non-inferiority by a negative margin on two binomial arms
(`Modules.FarringtonManning`), with its region checked on a grid.

Trusted: the form, the contract and the statements. Lean checks the proofs.
-/

@[expose] public section

set_option autoImplicit false

namespace StatClaim.Methods.FarringtonManning

open MeasureTheory StatClaim.Semantics StatClaim.Modules

/-- The margin repeats the null's value. -/
structure Data where
  design : Design
  null : Null
  alpha : SignificanceLevel
  margin : ℚ
  cutoff : ℚ

def Data.sizes (d : Data) : FixedSampleDesign := d.design.model.sizes

def Data.input (d : Data) : FarringtonManningExact.Input := ⟨d.sizes, d.alpha, d.margin, d.cutoff⟩

def form (d : Data) : Form :=
  .object [("alpha", some (.level d.alpha)), ("design", some d.design.form),
    ("null", some d.null.form), ("squared_cutoff", some (.rat d.cutoff)),
    ("test", some (.str "farrington_manning"))]

def canonical (d : Data) : Bool := d.null.value == some d.margin

theorem form_injective (a b : Data) (ca : canonical a = true) (cb : canonical b = true)
    (h : form a = form b) :
    true = true ∧ (none : Option (List ℕ)).isSome = (none : Option (List ℕ)).isSome ∧
      (none = (none : Option (List ℕ)) → a = b) := by
  refine ⟨rfl, rfl, fun _ => ?_⟩
  unfold form at h
  same_object h as e
  simp at e
  obtain ⟨_, _, _, _, _⟩ := a; obtain ⟨_, _, _, _, _⟩ := b
  simp only [canonical, beq_iff_eq] at ca cb
  simp_all

def method : Method where
  key := "farrington_manning"
  Data := Data
  form := form
  binding := "FarringtonManningAnalysisIR"
  canonical := canonical
  form_key := fun _ => by simp [form, Form.text]
  form_injective := form_injective
  check := fun d =>
    d.null.fits d.design && decide (d.design.model.outcome = .binary) &&
    decide (d.null.key = .proportion_difference_at_most ∧ d.null.value = some d.margin) &&
    d.design.model.features.isEmpty && decide (-1 < d.margin ∧ d.margin < 0 ∧ 0 < d.cutoff) &&
    decide (0 < d.alpha.value ∧ d.alpha.value < 1)
  level := Data.alpha
  fixed := fun d => d.design.stopping == .fixed
  finiteSample := true
  composable := true
  assumable := fun _ => true
  typeI := (FarringtonManningExact.typeI.along Data.input).certified
  question := fun d => some ("farrington_manning", d.null.key, d.null.value)
  sizes := fun d => some (d.sizes.nControl, d.sizes.nTreatment)
  Witness := ℚ × ℚ × FarringtonManning.RegionHint
  refute := fun d w => FarringtonManningExact.checkCounterexample d.input w.2.2 w.1 w.2.1
  refute_sound := fun d w _ valid =>
    FarringtonManningExact.counterexample d.input w.2.2 w.1 w.2.1 valid

noncomputable def member : Member method :=
  FarringtonManningExact.moduleSpec.member method Data.input (fun _ h => h) (fun _ => rfl)

end StatClaim.Methods.FarringtonManning
