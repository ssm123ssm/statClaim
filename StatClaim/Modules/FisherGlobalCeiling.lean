module

public import StatClaim.Modules.FisherOneSided
public import StatClaim.Modules.OneSampleBinomial

/-! A finite-sample ceiling for a one-sided Fisher design. At rates (0, δ),
the observed control count is zero and the conditional p-value is bounded by
the with-replacement probability of drawing only treatment units. -/

@[expose] public section

open MeasureTheory
namespace StatClaim

set_option autoImplicit false

/-- The exact probability of sampling only from a designated subset without replacement
is bounded by the corresponding with-replacement probability. -/
theorem choose_ratio_le_power (m n k : ℕ) (hmn : m ≤ n) (hn : 0 < n) (hk : k ≤ m) :
    (m.choose k : ℚ) / n.choose k ≤ ((m : ℚ) / n) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have km : k < m := by omega
    have kn : k < n := km.trans_le hmn
    have hpos : (0 : ℚ) < n.choose k := by exact_mod_cast Nat.choose_pos (by omega : k ≤ n)
    have hpos' : (0 : ℚ) < n.choose (k + 1) := by exact_mod_cast Nat.choose_pos (by omega : k + 1 ≤ n)
    have stepm : (m.choose (k+1) : ℚ) * (k+1) = (m.choose k : ℚ) * ((m-k : ℕ) : ℚ) := by
      exact_mod_cast Nat.choose_succ_right_eq m k
    have stepn : (n.choose (k+1) : ℚ) * (k+1) = (n.choose k : ℚ) * ((n-k : ℕ) : ℚ) := by
      exact_mod_cast Nat.choose_succ_right_eq n k
    have kpos : (0 : ℚ) < (k : ℚ) + 1 := by positivity
    have comp : (0 : ℚ) < ((n-k : ℕ) : ℚ) := by exact_mod_cast Nat.sub_pos_of_lt kn
    have mp : (m.choose (k+1) : ℚ) = (m.choose k : ℚ) * ((m-k : ℕ) : ℚ) / (k+1) :=
      (eq_div_iff (ne_of_gt kpos)).mpr stepm
    have np : (n.choose (k+1) : ℚ) = (n.choose k : ℚ) * ((n-k : ℕ) : ℚ) / (k+1) :=
      (eq_div_iff (ne_of_gt kpos)).mpr stepn
    have ratio : ((m-k : ℕ) : ℚ) / ((n-k : ℕ) : ℚ) ≤ (m : ℚ) / n := by
      rw [div_le_div_iff₀ comp (by exact_mod_cast hn)]
      push_cast [Nat.cast_sub km.le, Nat.cast_sub kn.le]
      have le : (m : ℚ) ≤ n := by exact_mod_cast hmn
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℚ) k) (sub_nonneg.mpr le)]
    have equal : ((m.choose k : ℚ) * ((m-k : ℕ) : ℚ) / ((k : ℚ)+1)) /
        ((n.choose k : ℚ) * ((n-k : ℕ) : ℚ) / ((k : ℚ)+1)) =
        ((m.choose k : ℚ) / n.choose k) * (((m-k : ℕ) : ℚ) / ((n-k : ℕ) : ℚ)) := by
      field_simp
    rw [mp, np, equal, pow_succ]
    exact mul_le_mul (ih (by omega)) ratio (by positivity) (by positivity)

namespace Modules.FisherOneSided

theorem lowerPValue_zero (nc nt y : ℕ) (hy : y ≤ nt) :
    lowerPValue nc nt y 0 = (nt.choose y : ℚ) / (nc+nt).choose y := by
  unfold lowerPValue lowerTailPValue
  have single : (hypergeometricSupport nc nt y).filter (fun k => k ≤ 0) = {0} := by
    ext k
    simp only [hypergeometricSupport, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    omega
  rw [single]
  simp [hypergeometricMass, hypergeometricWeight]

/-- At zero control responses, every treatment count above the critical count
rejects at every positive size with the given allocation ratio. -/
theorem rejects_zero_control (sizes : FixedSampleDesign) (level : SignificanceLevel)
    (ratio critical y : ℕ) (allocation : sizes.nTreatment = ratio * sizes.nControl)
    (bound : ((ratio : ℚ) / (ratio + 1)) ^ critical ≤ level.value)
    (reaches : critical ≤ y) (feasible : y ≤ sizes.nTreatment) :
    (0, y) ∈ region sizes.nControl sizes.nTreatment level.value := by
  have share : (sizes.nTreatment : ℚ) / (sizes.nControl + sizes.nTreatment : ℕ) =
      (ratio : ℚ) / (ratio + 1) := by
    rw [allocation]
    push_cast
    have ncpos : (0 : ℚ) < sizes.nControl := by exact_mod_cast sizes.controlPositive
    field_simp
    ring
  have ratio_nonnegative : (0 : ℚ) ≤ (ratio : ℚ)/(ratio+1) := by positivity
  have ratio_le_one : (ratio : ℚ)/(ratio+1) ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    linarith
  have pv : lowerPValue sizes.nControl sizes.nTreatment y 0 ≤ level.value := by
    rw [lowerPValue_zero _ _ _ feasible]
    refine (choose_ratio_le_power _ _ _ (Nat.le_add_left _ _) (Nat.add_pos_left sizes.controlPositive _) feasible).trans ?_
    rw [share]
    exact (pow_le_pow_of_le_one ratio_nonnegative ratio_le_one reaches).trans bound
  simp only [region, binomialCountSupport, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range, Nat.lt_succ_iff, Nat.zero_add]
  exact ⟨⟨Nat.zero_le _, feasible⟩, pv⟩

noncomputable def zeroRate : unitInterval := ⟨0, le_rfl, zero_le_one⟩

/-- At the parameter pair (0, δ), the rejection probability is at least the
binomial upper tail at the critical treatment count. -/
theorem rejection_ge_tail (sizes : FixedSampleDesign) (level : SignificanceLevel)
    (ratio critical : ℕ) (allocation : sizes.nTreatment = ratio * sizes.nControl)
    (bound : ((ratio : ℚ) / (ratio + 1)) ^ critical ≤ level.value) (delta : unitInterval) :
    (ProbabilityTheory.binomial sizes.nTreatment delta).real {y | critical ≤ y} ≤
      ((Core.Policy.fixed (TwoArmBinomial.model sizes)).law (zeroRate, delta)).real
        (analysis sizes level).rejection := by
  classical
  rw [Core.Policy.fixed_law]
  change _ ≤ (productBinomial sizes.nControl sizes.nTreatment zeroRate delta).real _
  let tail : Set ℕ := {y | critical ≤ y ∧ y ≤ sizes.nTreatment}
  have same : (ProbabilityTheory.binomial sizes.nTreatment delta).real {y | critical ≤ y} =
      (ProbabilityTheory.binomial sizes.nTreatment delta).real tail := by
    rw [binomial_real_eq_expectation, binomial_real_eq_expectation]
    unfold binomialExpectation
    apply Finset.sum_congr rfl
    intro y mem
    have feasible : y ≤ sizes.nTreatment := by simpa [Nat.lt_succ_iff] using mem
    simp [tail, feasible]
  have product : (productBinomial sizes.nControl sizes.nTreatment zeroRate delta).real
      ({0} ×ˢ tail) = (ProbabilityTheory.binomial sizes.nTreatment delta).real tail := by
    rw [productBinomial, measureReal_prod_prod, ← binomialMass_eq_mathlib]
    simp [binomialMass, zeroRate]
  rw [same, ← product]
  apply measureReal_mono _ (measure_ne_top _ _)
  rintro ⟨x,y⟩ member
  have hx : x = 0 := by simpa using member.1
  subst x
  exact Finset.mem_coe.mpr (rejects_zero_control sizes level ratio critical y allocation bound
    member.2.1 member.2.2)

end Modules.FisherOneSided

/-- A binomial upper tail is nondecreasing in the number of trials. -/
theorem binomial_tail_mono_size (p : unitInterval) (critical : ℕ) :
    Monotone (fun n => (ProbabilityTheory.binomial n p).real {x | critical ≤ x}) := by
  classical
  apply monotone_nat_of_le_succ
  intro n
  rw [binomial_real_eq_expectation, binomial_real_eq_expectation, binomialExpectation_succ]
  have bigger := binomialExpectation_le n (p : ℝ) p.property.1 p.property.2
    (f := fun x => if critical ≤ x then 1 else 0)
    (g := fun x => if critical ≤ x + 1 then 1 else 0) (by
      intro x
      split <;> split <;> simp_all; omega)
  simp only [Set.mem_ofPred_eq] at *
  nlinarith [mul_nonneg p.property.1 (sub_nonneg.mpr bigger)]

/-- A reciprocal moment of a binomial count, bounded by one after scaling. -/
theorem binomial_reciprocal_bound (n : ℕ) (p : unitInterval) :
    ((n : ℝ)+1) * (p : ℝ) * binomialExpectation n (p : ℝ) (fun x => 1/((x : ℝ)+1)) ≤ 1 := by
  have shifted : ((n : ℝ)+1) * (p : ℝ) *
      binomialExpectation n (p : ℝ) (fun x => 1/((x : ℝ)+1)) =
        ∑ x ∈ Finset.range (n+1), binomialMass (n+1) (p : ℝ) (x+1) := by
    unfold binomialExpectation
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x mem
    have choose : ((n : ℝ)+1) * n.choose x = ((n+1).choose (x+1) : ℝ) * ((x : ℝ)+1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq n x
    unfold binomialMass
    rw [show n+1-(x+1) = n-x by omega, pow_succ]
    have nonzero : (x : ℝ)+1 ≠ 0 := by positivity
    field_simp
    linear_combination ((p : ℝ) ^ x * (p : ℝ) * (1-(p : ℝ)) ^ (n-x)) * choose
  rw [shifted]
  have total := binomialMass_sum_one (n+1) (p : ℝ)
  rw [Finset.sum_range_succ' _ (n+1)] at total
  linarith [binomialMass_nonnegative (n+1) (p : ℝ) 0 p.property.1 p.property.2]

/-- A computable analytical upper bound on the lower tail. This bound is useful
when an exact integer tail at the derived ceiling would be too large to compute. -/
theorem binomial_tail_analytic (n critical : ℕ) (p : unitInterval) (ceiling : ℝ)
    (strict : (critical : ℝ) < ((n : ℝ)+1) * (p : ℝ) * (1-ceiling)) :
    ceiling < (ProbabilityTheory.binomial n p).real {x | critical ≤ x} := by
  classical
  let f : Set ℕ := {x | x < critical}
  have complement : (ProbabilityTheory.binomial n p).real f =
      1 - (ProbabilityTheory.binomial n p).real {x | critical ≤ x} := by
    rw [show f = {x | critical ≤ x}ᶜ by ext x; simp [f, not_le],
      measureReal_compl .of_discrete, probReal_univ]
  have fail : (ProbabilityTheory.binomial n p).real f ≤
      (critical : ℝ) * binomialExpectation n (p : ℝ) (fun x => 1/((x : ℝ)+1)) := by
    rw [binomial_real_eq_expectation]
    refine (binomialExpectation_le n (p : ℝ) p.property.1 p.property.2
      (g := fun x => (critical : ℝ) * (1/((x : ℝ)+1))) ?_).trans ?_
    · intro x
      by_cases hx : x < critical
      · simp only [f, Set.mem_ofPred_eq, hx, ite_true]
        rw [mul_one_div, le_div_iff₀ (by positivity)]
        rw [one_mul]
        exact_mod_cast (by omega : x+1 ≤ critical)
      · simp only [f, Set.mem_ofPred_eq, hx, ite_false]
        positivity
    · unfold binomialExpectation
      rw [Finset.mul_sum]
      apply le_of_eq
      apply Finset.sum_congr rfl
      intro x _
      ring
  have scale_nonneg : 0 ≤ ((n : ℝ)+1) * (p : ℝ) :=
    mul_nonneg (by positivity) p.property.1
  have upper : ((n : ℝ)+1) * (p : ℝ) *
      (1 - (ProbabilityTheory.binomial n p).real {x | critical ≤ x}) ≤ critical := by
    rw [← complement]
    calc
      _ ≤ ((n : ℝ)+1) * (p : ℝ) * ((critical : ℝ) *
          binomialExpectation n (p : ℝ) (fun x => 1/((x : ℝ)+1))) :=
        mul_le_mul_of_nonneg_left fail scale_nonneg
      _ = (critical : ℝ) * (((n : ℝ)+1) * (p : ℝ) *
          binomialExpectation n (p : ℝ) (fun x => 1/((x : ℝ)+1))) := by ring
      _ ≤ (critical : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left (binomial_reciprocal_bound n p) (Nat.cast_nonneg _)
      _ = _ := mul_one _
  by_contra! h
  have lower := mul_le_mul_of_nonneg_left (sub_le_sub_left h 1) scale_nonneg
  exact (not_lt_of_ge (lower.trans upper)) strict

end StatClaim
