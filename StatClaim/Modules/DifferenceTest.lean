module

public import StatClaim.Modules.FisherPower
public import StatClaim.Foundations.BinomialMonotone
public import StatClaim.Foundations.Grid

/-!
An exact test for a difference of two proportions with a margin, such as a
non-inferiority test. The null is `p_treatment - p_control ≤ margin`. The test
rejects when the treatment successes reach a threshold that depends on the
control successes. The thresholds are part of the declared test; they must not
decrease as control successes increase.

The rejection region is a lower set in control successes and an upper set in
treatment successes, so its probability over a rectangle of rates is largest at
one corner. The range of control rates is cut into cells; one kernel evaluation
per cell bounds the error over that cell, and the cells cover the whole null.
-/

@[expose] public section

set_option autoImplicit false

namespace StatClaim.Modules.DifferenceTest

open MeasureTheory TwoArmBinomial
open Grid (list_sum_range cellsOk lastOf cell_exists)

/-- Reject when the treatment successes reach the threshold listed for the
observed control successes. A missing entry never rejects. -/
def rejects (nTreatment : ℕ) (thresholds : List ℕ) (control treatment : ℕ) : Bool :=
  decide (thresholds.getD control (nTreatment + 1) ≤ treatment)

def region (nTreatment : ℕ) (thresholds : List ℕ) : Set (ℕ × ℕ) :=
  {counts | rejects nTreatment thresholds counts.1 counts.2 = true}

/-- More control successes never lower the number of treatment successes needed. -/
def Increasing (nControl nTreatment : ℕ) (thresholds : List ℕ) : Prop :=
  ∀ x, x < nControl →
    thresholds.getD x (nTreatment + 1) ≤ thresholds.getD (x + 1) (nTreatment + 1)

instance (nControl nTreatment : ℕ) (thresholds : List ℕ) :
    Decidable (Increasing nControl nTreatment thresholds) := by
  unfold Increasing
  infer_instance

theorem region_lower (nControl nTreatment : ℕ) (thresholds : List ℕ)
    (increasing : Increasing nControl nTreatment thresholds) (x y : ℕ) (bound : x < nControl)
    (member : (x + 1, y) ∈ region nTreatment thresholds) :
    (x, y) ∈ region nTreatment thresholds := by
  simp only [region, rejects, Set.mem_ofPred_eq, decide_eq_true_eq] at member ⊢
  exact (increasing x bound).trans member

theorem region_upper (nTreatment : ℕ) (thresholds : List ℕ) (x y : ℕ)
    (member : (x, y) ∈ region nTreatment thresholds) :
    (x, y + 1) ∈ region nTreatment thresholds := by
  simp only [region, rejects, Set.mem_ofPred_eq, decide_eq_true_eq] at member ⊢
  exact member.trans (Nat.le_succ y)

/-- Null: the treatment rate exceeds the control rate by at most the margin. -/
noncomputable def analysis (sizes : FixedSampleDesign) (thresholds : List ℕ)
    (margin : ℚ) : Core.PolicyAnalysis (Core.Policy.fixed (model sizes)) where
  hypothesis := proportionDifferenceAtMost margin
  rejection := region sizes.nTreatment thresholds
  rejection_measurable := .of_discrete

/-- Exact rejection probability at rational rates. -/
theorem rejection_probability (nControl nTreatment : ℕ) (thresholds : List ℕ)
    (a d b e : ℕ) (le₁ : a ≤ d) (positive₁ : 0 < d) (le₂ : b ≤ e) (positive₂ : 0 < e) :
    (productBinomial nControl nTreatment (ratPoint a d le₁ positive₁)
        (ratPoint b e le₂ positive₂)).real
        (region nTreatment thresholds) =
      (rejectionNumerator nControl nTreatment a d b e (rejects nTreatment thresholds) : ℝ) /
        (rejectionDenominator nControl nTreatment d e : ℝ) := by
  rw [rejectionDenominator_cast]
  exact productBinomial_real_ratPoint _ _ a d b e le₁ positive₁ le₂ positive₂ _ _
    (fun _ _ _ _ => Iff.rfl)

/-! ### A cheaper evaluation

The treatment weights are computed once as a list. For each control count the
rejected treatment counts form a tail of that list. -/

theorem tail_sum_range (f : ℕ → ℕ) (start : ℕ) :
    ∀ n, (((List.range n).map f).drop start).sum =
      ∑ i ∈ Finset.range n, if start ≤ i then f i else 0 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, Finset.sum_range_succ, ← ih]
    by_cases reached : start ≤ n
    · rw [List.drop_append_of_le_length (by simpa using reached)]
      simp [reached]
    · have beyond : n < start := Nat.lt_of_not_le reached
      rw [List.drop_of_length_le (by simp; omega), List.drop_of_length_le (by simp; omega)]
      simp [reached]

theorem tailSums_getD (weights : List ℕ) (start : ℕ) :
    (weights.scanr (· + ·) 0).getD start 0 = (weights.drop start).sum := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_scanr]
  split
  · simp only [Option.getD_some]
    generalize weights.drop start = rest
    induction rest with
    | nil => rfl
    | cons x xs ih => simp [ih]
  · rw [List.drop_of_length_le (by omega)]
    rfl

/-- Recurrence for successive binomial weights, before the exact division. -/
theorem binomialWeight_step_mul (n a d k : ℕ) (hk : k < n) :
    binomialWeight n a d (k + 1) * ((k + 1) * (d - a)) =
      binomialWeight n a d k * ((n - k) * a) := by
  unfold binomialWeight
  simp only [← Nat.choose_eq_fast_choose]
  have expo : n - k = n - (k + 1) + 1 := by omega
  rw [expo, pow_succ a k, pow_succ (d - a)]
  rw [← expo]
  -- Factor the choose recurrence before rearranging the integer products.
  calc
    n.choose (k + 1) * (a ^ k * a) * (d - a) ^ (n - (k + 1)) * ((k + 1) * (d - a)) =
      (n.choose (k + 1) * (k + 1)) * a ^ k * (d - a) ^ (n - (k + 1)) * (d - a) * a := by ring
    _ = n.choose k * a ^ k * ((d - a) ^ (n - (k + 1)) * (d - a)) * ((n - k) * a) := by
      rw [Nat.choose_succ_right_eq]
      ring

def weightsLoop (n a d : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | remaining + 1, k, weight =>
    weight :: weightsLoop n a d remaining (k + 1)
      (weight * ((n - k) * a) / ((k + 1) * (d - a)))

theorem weightsLoop_eq (n a d : ℕ) (interior : a < d) :
    ∀ remaining k, k + remaining ≤ n + 1 →
      weightsLoop n a d remaining k (binomialWeight n a d k) =
        (List.range' k remaining).map (binomialWeight n a d) := by
  intro remaining
  induction remaining with
  | zero => intro k _; simp [weightsLoop]
  | succ r ih =>
    intro k bounded
    rw [weightsLoop, List.range'_succ, List.map_cons]
    by_cases empty : r = 0
    · simp [empty, weightsLoop]
    · have hk : k < n := by omega
      rw [← binomialWeight_step_mul n a d k hk,
        Nat.mul_div_cancel _ (Nat.mul_pos (by omega) (by omega))]
      rw [ih (k + 1) (by omega)]

def fastWeights (n a d : ℕ) : List ℕ :=
  if a < d then weightsLoop n a d (n + 1) 0 ((d - a) ^ n)
  else (List.range (n + 1)).map (binomialWeight n a d)

theorem fastWeights_eq (n a d : ℕ) :
    fastWeights n a d = (List.range (n + 1)).map (binomialWeight n a d) := by
  unfold fastWeights
  split
  · next h =>
    have zero : binomialWeight n a d 0 = (d - a) ^ n := by
      simp [binomialWeight, ← Nat.choose_eq_fast_choose]
    rw [← zero, weightsLoop_eq n a d h _ _ (by omega), List.range_eq_range']
  · rfl


/-- The same numerator as `rejectionNumerator` for this rule, sharing the
treatment weights across control counts. -/
def thresholdNumerator (nControl nTreatment a d b e : ℕ) (thresholds : List ℕ) : ℕ :=
  let tails := (fastWeights nTreatment b e).scanr (· + ·) 0
  (List.zipWith (fun weight x => weight * tails.getD (thresholds.getD x (nTreatment + 1)) 0)
    (fastWeights nControl a d) (List.range (nControl + 1))).sum

theorem thresholdNumerator_eq (nControl nTreatment a d b e : ℕ) (thresholds : List ℕ) :
    thresholdNumerator nControl nTreatment a d b e thresholds =
      rejectionNumerator nControl nTreatment a d b e (rejects nTreatment thresholds) := by
  unfold thresholdNumerator rejectionNumerator
  simp only [fastWeights_eq, List.zipWith_map_left, List.zipWith_self]
  rw [list_sum_range]
  apply Finset.sum_congr rfl
  intro x _
  rw [tailSums_getD, tail_sum_range, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  simp [rejects]

/-- One cell: control rates from `low/grid` to `high/grid`. The bound is
evaluated at the smallest control rate and the largest treatment rate the null
allows in the cell. -/
def cellCheck (nControl nTreatment : ℕ) (thresholds : List ℕ) (grid shiftPos shiftNeg
    boundNum boundDen low high : ℕ) : Bool :=
  decide (low ≤ high) && decide (high ≤ grid) &&
    decide (thresholdNumerator nControl nTreatment low grid
        (min grid (high + shiftPos - shiftNeg)) grid thresholds * boundDen ≤
      boundNum * rejectionDenominator nControl nTreatment grid grid)

/-- Type I error over the whole null, from one checked list of cells. The margin
is `(shiftPos - shiftNeg) / grid`, with one of the two shifts zero. -/
theorem typeI_of_cells (sizes : FixedSampleDesign) (thresholds : List ℕ)
    (increasing : Increasing sizes.nControl sizes.nTreatment thresholds)
    (grid : ℕ) (grid_pos : 0 < grid) (shiftPos shiftNeg : ℕ)
    (one_sided : shiftPos = 0 ∨ shiftNeg = 0) (boundNum boundDen : ℕ) (boundDen_pos : 0 < boundDen)
    (cells : List ℕ) (nonempty : cells ≠ [])
    (ok : cellsOk (cellCheck sizes.nControl sizes.nTreatment thresholds grid
      shiftPos shiftNeg boundNum boundDen) shiftNeg cells = true)
    (complete : lastOf shiftNeg cells = grid) :
    ((analysis sizes thresholds (((shiftPos : ℚ) - shiftNeg) / grid)).typeIClaim
      ((boundNum : ℝ) / boundDen)).statement := by
  intro parameter null
  rw [Core.Policy.fixed_law]
  change (productBinomial sizes.nControl sizes.nTreatment parameter.1 parameter.2).real
    (region sizes.nTreatment thresholds) ≤ _
  have gridR : (0 : ℝ) < grid := by exact_mod_cast grid_pos
  have margin : (parameter.2 : ℝ) - (parameter.1 : ℝ) ≤ ((shiftPos : ℝ) - shiftNeg) / grid := by
    have stated : (parameter.2 : ℝ) - (parameter.1 : ℝ) ≤
        ((((shiftPos : ℚ) - shiftNeg) / grid : ℚ) : ℝ) := null
    simpa using stated
  have control0 := parameter.1.property.1
  have control1 := parameter.1.property.2
  have treatment0 := parameter.2.property.1
  have treatment1 := parameter.2.property.2
  -- Scale the control rate to the grid and locate its cell.
  have scaled : (parameter.2 : ℝ) * grid - (parameter.1 : ℝ) * grid ≤
      (shiftPos : ℝ) - shiftNeg := by
    have := mul_le_mul_of_nonneg_right margin gridR.le
    rwa [sub_mul, div_mul_cancel₀ _ gridR.ne'] at this
  have above : (shiftNeg : ℝ) ≤ (parameter.1 : ℝ) * grid := by
    rcases one_sided with zero | zero
    · rw [zero, Nat.cast_zero] at scaled
      nlinarith [mul_nonneg treatment0 gridR.le]
    · rw [zero, Nat.cast_zero]
      exact mul_nonneg control0 gridR.le
  have below : (parameter.1 : ℝ) * grid ≤ (lastOf shiftNeg cells : ℝ) := by
    rw [complete]
    nlinarith
  obtain ⟨a, b, checked, left, right⟩ :=
    cell_exists _ ((parameter.1 : ℝ) * grid) cells shiftNeg nonempty ok above below
  simp only [cellCheck, Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨a_le_b, b_le_grid⟩, bound⟩ := checked
  rw [thresholdNumerator_eq] at bound
  have a_le_grid : a ≤ grid := a_le_b.trans b_le_grid
  have top_le : min grid (b + shiftPos - shiftNeg) ≤ grid := min_le_left _ _
  -- The cell's corner dominates the true rates.
  have corner_control : ratPoint a grid a_le_grid grid_pos ≤ parameter.1 := by
    apply Subtype.coe_le_coe.mp
    change (a : ℝ) / grid ≤ (parameter.1 : ℝ)
    rw [div_le_iff₀ gridR]
    exact left
  have corner_treatment :
      parameter.2 ≤ ratPoint (min grid (b + shiftPos - shiftNeg)) grid top_le grid_pos := by
    apply Subtype.coe_le_coe.mp
    change (parameter.2 : ℝ) ≤ ((min grid (b + shiftPos - shiftNeg) : ℕ) : ℝ) / grid
    rw [le_div_iff₀ gridR]
    by_cases capped : grid ≤ b + shiftPos - shiftNeg
    · rw [min_eq_left capped]
      nlinarith
    · rw [min_eq_right (le_of_lt (not_le.mp capped))]
      have reaches : (shiftNeg : ℝ) ≤ (b : ℝ) := above.trans right
      have enough : shiftNeg ≤ b + shiftPos :=
        (by exact_mod_cast reaches : shiftNeg ≤ b).trans (Nat.le_add_right _ _)
      rw [Nat.cast_sub enough, Nat.cast_add]
      linarith
  refine le_trans (productBinomial_real_le_corner sizes.nControl sizes.nTreatment _
    (fun x y bound member => region_lower _ _ _ increasing x y bound member)
    (fun x y _ member => region_upper _ _ x y member)
    _ parameter.1 parameter.2 _ corner_control corner_treatment) ?_
  rw [rejection_probability]
  exact ratio_le_of_check _ _ _ _ (rejectionDenominator_pos _ _ _ _ grid_pos grid_pos)
    boundDen_pos bound

/-- Lower corner of a cell on the boundary of a positive risk difference. -/
def powerCellCheck (nControl nTreatment : ℕ) (thresholds : List ℕ) (grid shift
    boundNum boundDen low high : ℕ) : Bool :=
  decide (low ≤ high) && decide (high + shift ≤ grid) &&
    decide (boundNum * rejectionDenominator nControl nTreatment grid grid ≤
      thresholdNumerator nControl nTreatment high grid (low + shift) grid thresholds * boundDen)

/-- Uniform power for every admissible pair of rates with a difference at least
`shift / grid`. The lower corner gives a conservative probability on each cell. -/
theorem power_of_cells (sizes : FixedSampleDesign) (thresholds : List ℕ)
    (increasing : Increasing sizes.nControl sizes.nTreatment thresholds)
    (grid : ℕ) (grid_pos : 0 < grid) (shift : ℕ) (shift_le : shift ≤ grid)
    (boundNum boundDen : ℕ) (boundDen_pos : 0 < boundDen)
    (cells : List ℕ) (nonempty : cells ≠ [])
    (ok : cellsOk (powerCellCheck sizes.nControl sizes.nTreatment thresholds grid shift
      boundNum boundDen) 0 cells = true)
    (complete : lastOf 0 cells = grid - shift) :
    ∀ parameter : Parameters, (shift : ℝ) / grid ≤ (parameter.2 : ℝ) - (parameter.1 : ℝ) →
      (boundNum : ℝ) / boundDen ≤
        (productBinomial sizes.nControl sizes.nTreatment parameter.1 parameter.2).real
          (region sizes.nTreatment thresholds) := by
  intro parameter alternative
  have gridR : (0 : ℝ) < grid := by exact_mod_cast grid_pos
  have scaled : (shift : ℝ) ≤ (parameter.2 : ℝ) * grid - (parameter.1 : ℝ) * grid := by
    have h := (div_le_iff₀ gridR).mp alternative
    linarith
  have left : (0 : ℝ) ≤ (parameter.1 : ℝ) * grid :=
    mul_nonneg parameter.1.property.1 gridR.le
  have right : (parameter.1 : ℝ) * grid ≤ (lastOf 0 cells : ℝ) := by
    rw [complete, Nat.cast_sub shift_le]
    nlinarith [parameter.2.property.2]
  obtain ⟨a, b, checked, lower, upper⟩ :=
    cell_exists _ ((parameter.1 : ℝ) * grid) cells 0 nonempty ok (by simpa using left) right
  simp only [powerCellCheck, Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨a_le_b, b_shift_le⟩, bound⟩ := checked
  rw [thresholdNumerator_eq] at bound
  have b_le_grid : b ≤ grid := by omega
  have a_shift_le : a + shift ≤ grid := by omega
  have corner_control : parameter.1 ≤ ratPoint b grid b_le_grid grid_pos := by
    apply Subtype.coe_le_coe.mp
    change (parameter.1 : ℝ) ≤ (b : ℝ) / grid
    exact (le_div_iff₀ gridR).2 upper
  have corner_treatment : ratPoint (a + shift) grid a_shift_le grid_pos ≤ parameter.2 := by
    apply Subtype.coe_le_coe.mp
    change ((a + shift : ℕ) : ℝ) / grid ≤ parameter.2.val
    rw [div_le_iff₀ gridR, Nat.cast_add]
    linarith
  refine le_trans ?_ (productBinomial_real_le_corner sizes.nControl sizes.nTreatment _
    (fun x y h member => region_lower _ _ _ increasing x y h member)
    (fun x y _ member => region_upper _ _ x y member)
    parameter.1 (ratPoint b grid b_le_grid grid_pos) (ratPoint (a + shift) grid a_shift_le grid_pos)
      parameter.2 corner_control corner_treatment)
  rw [rejection_probability]
  exact le_ratio_of_check _ _ _ _ (rejectionDenominator_pos _ _ _ _ grid_pos grid_pos)
    boundDen_pos bound

/-- Power at one declared pair of rates, from one natural-number check. -/
theorem power_of_check (sizes : FixedSampleDesign) (thresholds : List ℕ) (margin : ℚ)
    (a d b e : ℕ) (le₁ : a ≤ d) (positive₁ : 0 < d) (le₂ : b ≤ e) (positive₂ : 0 < e)
    (boundNum boundDen : ℕ) (boundDen_pos : 0 < boundDen)
    (check : boundNum * rejectionDenominator sizes.nControl sizes.nTreatment d e ≤
      rejectionNumerator sizes.nControl sizes.nTreatment a d b e
        (rejects sizes.nTreatment thresholds) * boundDen) :
    ((analysis sizes thresholds margin).powerClaim
      (fun parameter => parameter = FisherPower.ratePoint a d b e le₁ positive₁ le₂ positive₂)
      ((boundNum : ℝ) / boundDen)).statement := by
  intro parameter alternative
  rw [show parameter = FisherPower.ratePoint a d b e le₁ positive₁ le₂ positive₂ from
    alternative, Core.Policy.fixed_law]
  change _ ≤ (productBinomial sizes.nControl sizes.nTreatment (ratPoint a d le₁ positive₁)
    (ratPoint b e le₂ positive₂)).real
    (region sizes.nTreatment thresholds)
  rw [rejection_probability]
  exact le_ratio_of_check _ _ _ _ (rejectionDenominator_pos _ _ _ _ positive₁ positive₂)
    boundDen_pos check

end StatClaim.Modules.DifferenceTest
