module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
Grids of cells on an interval. A bound checked by integer arithmetic on each cell of a
list that covers the interval holds at every point of it. Exact tests use this to turn
finitely many kernel evaluations into a bound over a whole null.
-/

@[expose] public section

set_option autoImplicit false

namespace StatClaim.Grid

/-- The number of cells the unit interval is divided into by default. -/
def size : ℕ := 16384

theorem list_sum_range (f : ℕ → ℕ) :
    ∀ n, ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  intro n
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

/-- Consecutive cells, each passing the check. -/
def cellsOk (check : ℕ → ℕ → Bool) : ℕ → List ℕ → Bool
  | _, [] => true
  | low, high :: rest => check low high && cellsOk check high rest

def lastOf : ℕ → List ℕ → ℕ
  | low, [] => low
  | _, high :: rest => lastOf high rest

theorem lastOf_append : ∀ (first : List ℕ) (low : ℕ) (second : List ℕ),
    lastOf low (first ++ second) = lastOf (lastOf low first) second := by
  intro first
  induction first with
  | nil => intro low second; rfl
  | cons high rest ih => intro low second; exact ih high second

/-- Cells can be checked in pieces: a long list is the join of shorter ones. -/
theorem cellsOk_append (check : ℕ → ℕ → Bool) : ∀ (first : List ℕ) (low middle : ℕ)
    (second : List ℕ), lastOf low first = middle → cellsOk check low first = true →
    cellsOk check middle second = true → cellsOk check low (first ++ second) = true := by
  intro first
  induction first with
  | nil =>
    intro low middle second reached _ ok
    rw [← reached] at ok
    exact ok
  | cons high rest ih =>
    intro low middle second reached ok_first ok_second
    simp only [cellsOk, Bool.and_eq_true] at ok_first
    simp only [List.cons_append, cellsOk, Bool.and_eq_true]
    exact ⟨ok_first.1, ih high middle second reached ok_first.2 ok_second⟩

/-- Any point between the first and last boundary lies in a checked cell. -/
theorem cell_exists (check : ℕ → ℕ → Bool) (point : ℝ) :
    ∀ (rest : List ℕ) (low : ℕ), rest ≠ [] → cellsOk check low rest = true →
      (low : ℝ) ≤ point → point ≤ (lastOf low rest : ℝ) →
      ∃ a b : ℕ, check a b = true ∧ (a : ℝ) ≤ point ∧ point ≤ (b : ℝ) := by
  intro rest
  induction rest with
  | nil => intro low nonempty; exact absurd rfl nonempty
  | cons high rest ih =>
    intro low _ ok above below
    simp only [cellsOk, Bool.and_eq_true] at ok
    by_cases inside : point ≤ (high : ℝ)
    · exact ⟨low, high, ok.1, above, inside⟩
    · have nonempty : rest ≠ [] := by
        intro empty
        rw [empty] at below
        exact inside below
      exact ih high nonempty ok.2 (le_of_lt (not_le.mp inside)) below

end StatClaim.Grid
