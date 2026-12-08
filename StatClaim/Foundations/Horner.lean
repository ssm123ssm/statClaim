module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

/-!
Evaluating a homogeneous polynomial `∑ t, w t * high ^ t * complement ^ (n - t)` in natural
numbers by Horner's rule, so the kernel evaluates it in few multiplications.
-/

@[expose] public section

set_option autoImplicit false

namespace StatClaim.Horner

/-- Evaluate the homogeneous polynomial and return the complement power for the next step. -/
def evaluate (high complement : ℕ) : List ℕ → ℕ × ℕ
  | [] => (0, 1)
  | weight :: rest =>
      let (value, power) := evaluate high complement rest
      (weight * power + high * value, complement * power)

theorem evaluate_eq (high complement : ℕ) (ws : List ℕ) :
    evaluate high complement ws =
      (∑ t ∈ Finset.range ws.length,
        (ws[t]?.getD 0) * high ^ t * complement ^ (ws.length - 1 - t),
        complement ^ ws.length) := by
  induction ws with
  | nil => simp [evaluate]
  | cons weight rest ih =>
    rw [evaluate, ih]
    simp only [List.length_cons, Finset.sum_range_succ', List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.getD_some, pow_zero, mul_one,
      Nat.sub_zero, Nat.sub_succ, pow_succ, Finset.mul_sum, Prod.mk.injEq]
    constructor
    · rw [add_comm (weight * complement ^ rest.length)]
      congr 1
      apply Finset.sum_congr rfl
      intro t _
      have hsub : ((rest.length + 1).pred - t).pred = rest.length.pred - t := by
        simp only [Nat.pred_eq_sub_one]
        omega
      rw [hsub]
      ring
    · exact Nat.mul_comm _ _

end StatClaim.Horner
