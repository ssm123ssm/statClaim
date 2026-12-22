module

public import StatClaim.Methods.Plans
public import StatClaim.Modules.DifferenceTest

/-! Uniform operating characteristics of a one-sided Fisher test over risk differences. -/

@[expose] public section
set_option autoImplicit false

namespace StatClaim.Semantics

open MeasureTheory StatClaim.Modules

structure DomainPlan where
  sizes : FixedSampleDesign
  alpha : SignificanceLevel
  negligible : ProbabilityFraction
  meaningful : ProbabilityFraction
  maximumNegligible : ProbabilityFraction
  power : ProbabilityFraction
  error : ProbabilityFraction
  declaredSizes : FixedSampleDesign
  range : Option SearchRange

def DomainPlan.selectionFits (p : DomainPlan) : Prop :=
  match p.range with
  | none => p.sizes = p.declaredSizes
  | some r => r.minimal = false ∧ 0 < r.low ∧ r.low ≤ p.sizes.nControl ∧
      p.sizes.nControl ≤ r.high ∧ p.sizes.nTreatment = r.ratio * p.sizes.nControl

instance (p : DomainPlan) : Decidable p.selectionFits := by
  unfold DomainPlan.selectionFits
  split <;> infer_instance

structure DomainHints where
  fisher : List ℕ
  thresholds : List ℕ
  negligibleCells : List ℕ
  meaningfulCells : List ℕ

def DomainHints.empty : DomainHints := ⟨[], [], [], []⟩

/-- Split each rational boundary on a grid fine enough for adaptive subdivision. -/
def domainGrid (p : ProbabilityFraction) : ℕ := p.den * 1024

def domainShift (p : ProbabilityFraction) : ℕ := p.num * 1024

theorem domainGrid_pos (p : ProbabilityFraction) : 0 < domainGrid p := by
  exact Nat.mul_pos p.positive (by decide)

theorem domainShift_le (p : ProbabilityFraction) : domainShift p ≤ domainGrid p := by
  exact Nat.mul_le_mul_right _ p.bounded

theorem domainShift_value (p : ProbabilityFraction) :
    (domainShift p : ℝ) / domainGrid p = p.real := by
  simp only [domainShift, domainGrid, Nat.cast_mul, Nat.cast_ofNat, ProbabilityFraction.real]
  ring_nf

def DomainPlan.sameRegion (p : DomainPlan) (h : DomainHints) : Prop :=
  ∀ x, x < p.sizes.nControl + 1 → ∀ y, y < p.sizes.nTreatment + 1 →
    FisherOneSided.hintReject h.fisher x y =
      DifferenceTest.rejects p.sizes.nTreatment h.thresholds x y

instance (p : DomainPlan) (h : DomainHints) : Decidable (p.sameRegion h) := by
  unfold DomainPlan.sameRegion
  infer_instance

noncomputable def DomainPlan.rejectProbability (p : DomainPlan) (θ : TwoArmBinomial.Parameters) : ℝ :=
  ((Core.Policy.fixed (TwoArmBinomial.model p.sizes)).law θ).real
    (FisherOneSided.analysis p.sizes p.alpha).rejection

theorem DomainPlan.regionProbability (p : DomainPlan) (h : DomainHints)
    (valid : OneSided.regionCheck (p.sizes, p.alpha) h.fisher) (same : p.sameRegion h)
    (θ : TwoArmBinomial.Parameters) :
    p.rejectProbability θ = (productBinomial p.sizes.nControl p.sizes.nTreatment θ.1 θ.2).real
      (DifferenceTest.region p.sizes.nTreatment h.thresholds) := by
  classical
  unfold DomainPlan.rejectProbability
  rw [Core.Policy.fixed_law]
  change (productBinomial _ _ _ _).real _ = _
  rw [productBinomial_real_eq_sum, productBinomial_real_eq_sum]
  apply Finset.sum_congr rfl
  intro counts member
  obtain ⟨x, y⟩ := counts
  simp only [binomialCountSupport, Finset.mem_product, Finset.mem_range] at member
  have x_le : x ≤ p.sizes.nControl := by omega
  have y_le : y ≤ p.sizes.nTreatment := by omega
  have left : (x, y) ∈ (FisherOneSided.analysis p.sizes p.alpha).rejection ↔
      FisherOneSided.hintReject h.fisher x y = true := by
    change (x, y) ∈ (↑(FisherOneSided.region _ _ _) : Set (ℕ × ℕ)) ↔ _
    rw [Finset.mem_coe, OneSided.level_eq (p.sizes, p.alpha),
      FisherOneSided.mem_region_iff _ _ _ _ p.alpha.value.den_pos,
      FisherOneSided.checkedReject_eq_hint _ _ _ _ h.fisher valid x y x_le y_le]
    simp [x_le, y_le]
  have agree : (x, y) ∈ (FisherOneSided.analysis p.sizes p.alpha).rejection ↔
      (x, y) ∈ DifferenceTest.region p.sizes.nTreatment h.thresholds := by
    rw [left, same x member.1 y member.2]
    rfl
  simp only [agree]

def domainPlan : Checked DomainPlan where
  Statement := fun p =>
    p.selectionFits ∧
    ((FisherOneSided.analysis p.sizes p.alpha).typeIClaim p.error.real).statement ∧
    (∀ θ, (θ.2 : ℝ) - (θ.1 : ℝ) ≤ p.negligible.real →
      p.rejectProbability θ ≤ p.maximumNegligible.real) ∧
    (∀ θ, p.meaningful.real ≤ (θ.2 : ℝ) - (θ.1 : ℝ) →
      p.power.real ≤ p.rejectProbability θ)
  Hint := DomainHints
  empty := DomainHints.empty
  check := fun p h =>
    let g := domainGrid p.negligible
    let s := domainShift p.negligible
    let g' := domainGrid p.meaningful
    let s' := domainShift p.meaningful
    decide (p.selectionFits ∧ p.alpha.value ≤ p.error.value ∧ p.negligible.value < p.meaningful.value ∧
      OneSided.levelCheck (p.sizes, p.alpha) h.fisher ∧ p.sameRegion h ∧
      DifferenceTest.Increasing p.sizes.nControl p.sizes.nTreatment h.thresholds ∧
      h.negligibleCells ≠ [] ∧ Grid.lastOf 0 h.negligibleCells = g ∧
      h.meaningfulCells ≠ [] ∧ Grid.lastOf 0 h.meaningfulCells = g' - s') &&
    Grid.cellsOk (DifferenceTest.cellCheck p.sizes.nControl p.sizes.nTreatment h.thresholds
      g s 0 p.maximumNegligible.num p.maximumNegligible.den) 0 h.negligibleCells &&
    Grid.cellsOk (DifferenceTest.powerCellCheck p.sizes.nControl p.sizes.nTreatment h.thresholds
      g' s' p.power.num p.power.den) 0 h.meaningfulCells
  sound := by
    intro p h checked
    simp only [Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨selection, level, _, valid, same, increasing, ne, complete, ne', complete'⟩,
      upper⟩, lower⟩ := checked
    have typeI := OneSided.typeI.sound (p.sizes, p.alpha) h.fisher (by exact decide_eq_true valid)
    refine ⟨selection, ?_, ?_, ?_⟩
    · intro θ null
      have bound : (p.alpha.value : ℝ) ≤ p.error.real := by
        rw [← p.error.real_cast]
        exact_mod_cast level
      exact (typeI θ null).trans bound
    · intro θ negligible
      rw [p.regionProbability h valid.1 same]
      have claim := DifferenceTest.typeI_of_cells p.sizes h.thresholds increasing
        (domainGrid p.negligible) (domainGrid_pos _) (domainShift p.negligible) 0 (Or.inr rfl)
        p.maximumNegligible.num p.maximumNegligible.den p.maximumNegligible.positive
        h.negligibleCells ne upper complete
      have applies : (DifferenceTest.analysis p.sizes h.thresholds
          (((domainShift p.negligible : ℚ) - (0 : ℕ)) / domainGrid p.negligible)).hypothesis θ := by
        change (θ.2 : ℝ) - (θ.1 : ℝ) ≤
          ((((domainShift p.negligible : ℚ) - (0 : ℕ)) / domainGrid p.negligible : ℚ) : ℝ)
        simpa [Rat.cast_div, domainShift_value] using negligible
      have result := claim θ applies
      rw [Core.Policy.fixed_law] at result
      exact result
    · intro θ meaningful
      rw [p.regionProbability h valid.1 same]
      exact DifferenceTest.power_of_cells p.sizes h.thresholds increasing
        (domainGrid p.meaningful) (domainGrid_pos _) (domainShift p.meaningful) (domainShift_le _)
        p.power.num p.power.den p.power.positive h.meaningfulCells ne' lower complete' θ
        (by rw [domainShift_value]; exact meaningful)

end StatClaim.Semantics
