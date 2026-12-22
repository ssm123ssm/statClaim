module

public import StatClaim.Foundations.Design
public import StatClaim.Generated.Methods
public import StatClaim.Interface.Premises

/-!
The data of a compiled program that tests are declared with: models, designs, nulls,
studies, observed counts, reported values, planning points and selections, field for
field as in the canonical program a certificate binds. A key the canonical program
writes only when it is declared is an `Option` or a list here, so two different programs
in canonical form never have the same canonical form.

Trusted: with the semantics, this decides what a certificate says. See
docs/proposals/lean-semantics.md.
-/

@[expose] public section

set_option autoImplicit false

namespace StatClaim.Semantics

instance : DecidableEq FixedSampleDesign := fun a b =>
  decidable_of_iff (a.nControl = b.nControl ∧ a.nTreatment = b.nTreatment) (by
    cases a; cases b; simp)

/-- A two-arm model as declared: its outcome, its arm sizes, and whatever else the file
declares about the assignment and the outcome. -/
structure Model where
  outcome : Generated.OutcomeKind
  sizes : FixedSampleDesign
  /-- Clusters per arm, when whole clusters were assigned. -/
  clusters : Option (ℕ × ℕ) := none
  randomisation : Option String := none
  /-- Randomised units per arm in each stratum, when strata are declared. -/
  strata : List (ℕ × ℕ) := []
  blockSize : Option ℕ := none
  population : Option String := none
  better : Option String := none
  /-- Measurements per participant, when there is more than one. -/
  measurements : Option ℕ := none
  /-- The outcome's name, when the file gives one. -/
  name : Option String := none
  deriving DecidableEq

/-- How a design stops: at its fixed sizes, or by a rule that depends on the data. -/
inductive Stopping where
  | fixed
  | data_dependent
  deriving DecidableEq, Repr

structure Design where
  model : Model
  stopping : Stopping
  deriving DecidableEq

/-- A null form, the model it is about, and its value when the form takes one. -/
structure Null where
  key : Generated.NullKey
  model : Model
  value : Option ℚ := none
  deriving DecidableEq

/-- An observational study as declared: what its design fixed, the exposure and the
outcome, and how they were measured and sampled. A size the design does not fix is
absent, as in the canonical program. -/
structure Study where
  design : Generated.ObservationalDesign
  n : Option ℕ := none
  cases : Option ℕ := none
  controls : Option ℕ := none
  exposed : Option ℕ := none
  unexposed : Option ℕ := none
  pairs : Option ℕ := none
  exposure : String
  outcome : String
  exposureScale : Generated.Scale := .binary
  outcomeScale : Generated.Scale := .binary
  survey : Generated.Survey := .simple_random
  clusters : Option ℕ := none
  deriving DecidableEq

structure StudyDesign where
  model : Study
  stopping : Stopping
  deriving DecidableEq

/-- No association between a study's exposure and outcome: the only null of a study. -/
structure StudyNull where
  model : Study
  deriving DecidableEq

/-- Group sizes in the order used by the conditional table law. -/
def Study.groups (study : Study) : Option (ℕ × ℕ) :=
  match study.design with
  | .case_control => (·, ·) <$> study.controls <*> study.cases
  | .cohort => (·, ·) <$> study.unexposed <*> study.exposed
  | _ => none

def Study.groupSizes (study : Study) : FixedSampleDesign :=
  let sizes := study.groups.getD (0, 0)
  ⟨max 1 sizes.1, max 1 sizes.2, by omega, by omega⟩

/-- Where an assumed test's guarantee comes from: a method in the registry, or the
author's own declaration, with the scope and references the file gives. -/
inductive Guarantee where
  | cited (method : Generated.TrialMethod)
  | declared (method : String) (scope : Interface.Scope) (references : List String)

def Guarantee.scope : Guarantee → Interface.Scope
  | .cited method => method.scope
  | .declared _ scope _ => scope

/-- A probability represented by the natural numbers used in the kernel checks, in
lowest terms, so its value determines it. -/
structure ProbabilityFraction where
  num : ℕ
  den : ℕ
  bounded : num ≤ den
  positive : 0 < den
  reduced : Nat.Coprime num den
  deriving DecidableEq

def ProbabilityFraction.value (p : ProbabilityFraction) : ℚ := (p.num : ℚ) / p.den

structure ObservedCounts where
  control : ℕ
  treatment : ℕ

structure ReportedResult where
  pValue : ProbabilityFraction
  reject : Bool

structure ReportedTable extends ReportedResult where
  mass : ProbabilityFraction

structure AssociationTable where
  model : Study
  exposedCases : ℕ
  exposedNoncases : ℕ
  unexposedCases : ℕ
  unexposedNoncases : ℕ

def AssociationTable.exposed (t : AssociationTable) : ℕ := t.exposedCases + t.exposedNoncases
def AssociationTable.unexposed (t : AssociationTable) : ℕ := t.unexposedCases + t.unexposedNoncases
def AssociationTable.total (t : AssociationTable) : ℕ := t.exposed + t.unexposed

def AssociationTable.sides (t : AssociationTable) : ℕ × ℕ × ObservedCounts :=
  if t.model.design = .case_control then
    (t.exposedNoncases + t.unexposedNoncases, t.exposedCases + t.unexposedCases,
      ⟨t.exposedNoncases, t.exposedCases⟩)
  else (t.unexposed, t.exposed, ⟨t.unexposedCases, t.exposedCases⟩)

structure PairCounts where
  model : Study
  both : ℕ
  caseOnly : ℕ
  controlOnly : ℕ
  neither : ℕ

def PairCounts.discordant (p : PairCounts) : ℕ := p.caseOnly + p.controlOnly
def PairCounts.total (p : PairCounts) : ℕ := p.both + p.discordant + p.neither

structure EventCounts where
  model : Study
  exposed : ℕ
  unexposed : ℕ
  exposedTime : ℚ
  unexposedTime : ℚ

def EventCounts.total (e : EventCounts) : ℕ := e.exposed + e.unexposed
def EventCounts.share (e : EventCounts) : ℚ := e.exposedTime / (e.exposedTime + e.unexposedTime)

structure ReportedTails extends ReportedResult where
  upper : ℕ
  lower : ℕ

inductive StageRule where
  | threshold (interim final : ℕ)
  | posterior (priorA priorB : ℕ) (reference interim final : ProbabilityFraction)
  deriving DecidableEq

structure Stages where
  first : ℕ
  second : ℕ
  deriving DecidableEq

inductive ResultData where
  | fisher (observed : ObservedCounts) (reported : ReportedTable) (low high : ℕ)
      (bound : ProbabilityFraction)
  | margin (observed : ObservedCounts) (reject : Bool) (bound : ProbabilityFraction)
      (gridded : ℚ)
  | association (observed : AssociationTable) (reported : ReportedTable)
  | matched (observed : PairCounts) (reported : ReportedTails)
  | rate (observed : EventCounts) (share : ProbabilityFraction) (reported : ReportedTails)
  | oneSample (responses critical : ℕ) (reported : ReportedResult)
  | twoStage (first : ℕ) (second : Option ℕ) (continued reject : Bool) (bound : ProbabilityFraction)

structure Endpoints where
  lower : ProbabilityFraction
  upper : ProbabilityFraction

inductive IntervalData where
  | binomial (n x : ℕ) (level tail : ProbabilityFraction) (endpoints : Endpoints)
  | proportion (study : Study) (measure : String) (group : Option String) (cases : ℕ) (level tail : ProbabilityFraction)
      (endpoints : Endpoints)
  | difference (model : Model) (observed : ObservedCounts) (level tail : ProbabilityFraction)
      (control treatment : Endpoints)
  | association (table : AssociationTable) (measure : String) (level tail : ProbabilityFraction)
      (control treatment : Endpoints)
  | matched (pairs : PairCounts) (level tail : ProbabilityFraction) (endpoints : Endpoints)
  | rate (events : EventCounts) (level tail : ProbabilityFraction) (endpoints : Endpoints)

structure BinomialPoint where
  control : ProbabilityFraction
  treatment : ProbabilityFraction

structure Randomised where
  design : Design
  nullModel : Model
  alpha : SignificanceLevel
  draws : Option ℕ

def Randomised.sizes (r : Randomised) : ℕ × ℕ :=
  let model := r.design.model
  model.clusters.getD (model.sizes.nControl, model.sizes.nTreatment)

def Randomised.parts (r : Randomised) : List (ℕ × ℕ) :=
  if r.design.model.strata.isEmpty then [r.sizes] else r.design.model.strata

def Randomised.groups (r : Randomised) : List (ℕ × ℕ) :=
  match r.design.model.blockSize with
  | none => r.parts.map (fun (c, t) => (c + t, t))
  | some block => r.parts.flatMap (fun (c, t) =>
      List.replicate ((c + t) / block) (block, t * block / (c + t)))

inductive PlanningPoint where
  | arms (point : BinomialPoint)
  | riskDifference (negligible meaningful maximumNegligible : ProbabilityFraction)
  | response (rate : ProbabilityFraction)
  | association (firstKey secondKey : String) (point : BinomialPoint)
      (exposed : Option ProbabilityFraction)
  | matched (discordant : ProbabilityFraction) (odds : ℚ) (caseShare : ProbabilityFraction)
  | rate (ratio exposedTime unexposedTime : ℚ) (events : Option ℕ)
      (nullShare alternativeShare : ProbabilityFraction)

structure PlanningTarget where
  point : PlanningPoint
  power : ProbabilityFraction
  error : ProbabilityFraction

structure SearchRange where
  low : ℕ
  high : ℕ
  ratio : ℕ
  positive : 0 < ratio
  minimal : Bool

inductive SearchKind where
  | arms | groups | total | pairs | events | oneSample


/-- A candidate's reported classification. A refutation identifies a specific
parameter pair and the probability bound it violates. -/
inductive DomainVerdict where
  | admissible
  | negligible (point : BinomialPoint)
  | meaningful (point : BinomialPoint)
  | undecided

structure DomainRow where
  sizes : FixedSampleDesign
  verdict : DomainVerdict

def DomainVerdict.isAdmissible : DomainVerdict → Bool
  | .admissible => true
  | _ => false

def DomainVerdict.isRefuted : DomainVerdict → Bool
  | .negligible _ | .meaningful _ => true
  | _ => false

/-- The first possible admissible size in an ordered list is known only when
all earlier sizes are refuted and this size is admissible. -/
def DomainRow.firstAdmissible : List DomainRow → Option ℕ
  | [] => none
  | row :: rows =>
    if row.verdict.isAdmissible then some row.sizes.nControl
    else if row.verdict.isRefuted then firstAdmissible rows else none

/-- The analytical check avoids enormous exact binomial integers when the
first excluded size exceeds the enumeration budget. -/
inductive CeilingMethod where
  | exactTail
  | analytic

structure GlobalSearch where
  ratio : ℕ
  positive : 0 < ratio
  limit : ℕ

/-- A global maximum is only reported when every potentially admissible size
has been included in the finite prefix and all higher rows are refuted. -/
def DomainRow.globalMaximum (rows : List DomainRow) (firstExcluded : ℕ) : Option ℕ :=
  if rows.length = firstExcluded - 1 then firstAdmissible rows.reverse else none

inductive PlanSelection where
  | arms (sizes : FixedSampleDesign)
  | domainRange (rows : List DomainRow)
  | globalDomainRange (firstExcluded critical : ℕ) (ceilingMethod : CeilingMethod) (rows : List DomainRow)
  | oneSample (n critical : ℕ)
  | stages (sizes : Stages) (rule : StageRule)
  | count (n : ℕ)

end StatClaim.Semantics
