module

public import StatClaim.Spec.Method

/-!
What contracts read about a declaration: the features of a declared design, whether a null
fits a design, and the ranges of the parameters of planning-only and randomisation tests.

Trusted: with each method's `check`, this decides which programs the semantics accepts.
-/

@[expose] public section

set_option autoImplicit false

namespace StatClaim.Semantics

/-- The declared design features a test's assumptions can contradict. -/
def Model.features (model : Model) : List Generated.DesignFeature :=
  (match model.measurements with
    | some count => if 1 < count then [.repeated_measures] else []
    | none => []) ++
  (if model.clusters.isSome then [.clusters] else [])

/-- A null fits a test on a design: it is about the design's model, and it has a value
exactly when its form takes one. -/
def Null.fits (null : Null) (design : Design) : Bool :=
  decide (null.model = design.model) && decide (null.value.isSome = null.key.takesValue)

def ProbabilityFraction.interior (p : ProbabilityFraction) : Bool :=
  decide (0 < p.num ∧ p.num < p.den)

def StageRule.check (r : StageRule) (s : Stages) : Bool :=
  match r with
  | .threshold interim final => decide (interim < s.first ∧ interim ≤ final ∧
      final < s.first + s.second)
  | .posterior a b reference interim final =>
    decide (0 < a ∧ 0 < b) && reference.interior && interim.interior && final.interior

/-- The declared scheme determines the groups and the attainable p-values. -/
def Randomised.check (r : Randomised) : Bool :=
  let m := r.design.model
  let (c, t) := r.sizes
  let validParts := r.parts.all (fun (a, b) => decide (0 < a + b)) &&
    decide ((r.parts.map Prod.fst).sum = c ∧ (r.parts.map Prod.snd).sum = t)
  let validScheme := match m.randomisation with
    | some "complete" => m.strata.isEmpty && m.blockSize.isNone
    | some "stratified" => decide (2 ≤ m.strata.length) && m.blockSize.isNone && validParts
    | some "blocked" =>
      match m.blockSize with
      | some b => decide (2 ≤ b) && validParts && r.parts.all (fun (a, t) =>
          decide ((a + t) % b = 0 ∧ (t * b) % (a + t) = 0))
      | none => false
    | _ => false
  let denominator := match r.draws with
    | some b => b + 1
    | none => (r.groups.map (fun (a, b) => Nat.fast_choose a b)).prod
  decide (r.nullModel = m ∧ 0 < c ∧ 0 < t ∧ c + t ≤ 10000) &&
  (m.population.isNone || m.population == some "randomised") && validScheme &&
  decide (r.groups.length ≤ 1000) &&
  (match r.draws with | some b => decide (0 < b ∧ b ≤ 10000000) | none => true) &&
  decide (0 < r.alpha.value ∧ r.alpha.value < 1 ∧ (1 : ℚ) / denominator ≤ r.alpha.value)

/-- What a cited test of association's minimum total counts: the pairs of a matched
study, nothing for a person-time cohort, otherwise the fixed group sizes or `n`. -/
def Study.total (study : Study) : Option ℕ :=
  match study.design with
  | .matched_case_control => study.pairs
  | .person_time_cohort => none
  | .case_control => some (study.cases.getD 0 + study.controls.getD 0)
  | .cohort =>
    match study.exposed, study.unexposed with
    | some exposed, some unexposed => some (exposed + unexposed)
    | _, _ => study.n
  | .cross_sectional => study.n

end StatClaim.Semantics
