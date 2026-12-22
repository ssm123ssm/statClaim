module

public import StatClaim.Methods.Registry

/-!
A compiled program as Lean data: its tests and requested claims, field for field as in the
canonical program a certificate binds. A single test is a test of a registered method
(`StatClaim/Methods/Registry.lean`) with the data its method reads; combinations and cited
tests are their own constructors. Two different programs in canonical form never have the
same canonical form (`Injective.lean`).

Tests are identified by name, and models by everything they declare, as the Python
compiler identifies them.

Trusted: with `Meaning`, `Contracts` and `Grades`, this decides what a certificate
says. See docs/proposals/lean-semantics.md.
-/

@[expose] public section

set_option autoImplicit false

namespace StatClaim.Semantics

inductive Test where
  /-- A test of a registered method, with the data its method reads. -/
  | method (name : String) (id : MethodId) (data : id.method.Data)
  /-- A conditional composition supplies a view and level premise for this test. -/
  | member (test : Test)
  /-- A test whose level is a premise: cited from the registry or declared by the author. -/
  | assumed (name : String) (guarantee : Guarantee) (design : Design) (null : Null)
      (alpha : SignificanceLevel)
  /-- A cited test of association in an observational study, adjusted for the listed
  covariates. -/
  | associated (name : String) (method : Generated.AssociationMethod) (design : StudyDesign)
      (null : StudyNull) (alpha : SignificanceLevel) (adjusted : List String)
  /-- A family at shares of the level. A family of Fisher tests records the joint law it
  declares (`binomial_marginals`); its claim holds whatever the joint law, so the
  meaning reads nothing from it. -/
  | bonferroni (name : String) (members : List Test) (alpha : SignificanceLevel)
      (joint : Option String)
  /-- A design with looks: one question asked at growing sizes, each look at its share. -/
  | looks (name : String) (members : List Test) (alpha : SignificanceLevel)
  /-- A combination by a cited procedure from the generated registry: a graphical procedure,
  or boundaries from an error-spending function. The semantics cites the procedure's
  guarantee and does not compute it; `rule` says what the contracts read. Only a graph
  takes `weights` and `transitions`. -/
  | procedure (name : String) (rule : Generated.Procedure) (members : List Test)
      (alpha : SignificanceLevel) (weights : List ℚ) (transitions : List (List ℚ))
  | sequence (name : String) (members : List Test) (alpha : SignificanceLevel)


inductive PlanQuery where
  | meets (test : Test)
  | search (test : Test) (kind : SearchKind) (range : SearchRange)
  | admissible (test : Test) (range : SearchRange)
  | globalAdmissible (test : Test) (search : GlobalSearch)
  | stageSearch (reference : ProbabilityFraction) (maxTotal : ℕ) (criterion : String)

def PlanQuery.test : PlanQuery → Option Test
  | .meets t | .search t .. | .admissible t .. | .globalAdmissible t .. => some t
  | .stageSearch .. => none


inductive Request where
  | typeI (test : Test)
  | familywise (test : Test)
  | result (name : String) (test : Test) (observed : ObservedCounts) (reported : ReportedResult)
  | checkedResult (name : String) (test : Test) (data : ResultData)
  | interval (name : String) (data : IntervalData)
  | planned (name : String) (query : PlanQuery) (target : PlanningTarget)
      (selected : Option PlanSelection)

/-- A program's `verify` requests, in order, and every test and combination it declares,
in the order of its bindings. -/
structure Program where
  requests : List Request
  declarations : List Test

def Request.test : Request → Option Test
  | .typeI t | .familywise t => some t
  | .result _ t .. | .checkedResult _ t .. => some t
  | .interval .. => none
  | .planned _ q .. => q.test

def Test.name : Test → String
  | .method name .. => name
  | .member test => test.name
  | .assumed name .. => name
  | .associated name .. => name
  | .bonferroni name .. => name
  | .looks name .. => name
  | .procedure name .. => name
  | .sequence name .. => name

def Request.name : Request → String
  | .result name .. | .checkedResult name .. | .interval name .. => name
  | .planned name .. => name
  | .typeI t | .familywise t => t.name

def Test.level : Test → SignificanceLevel
  | .method _ id d => id.method.level d
  | .member test => test.level
  | .assumed _ _ _ _ alpha => alpha
  | .associated _ _ _ _ alpha _ => alpha
  | .bonferroni _ _ alpha _ => alpha
  | .looks _ _ alpha => alpha
  | .procedure _ _ _ alpha _ _ => alpha
  | .sequence _ _ alpha => alpha

def Test.alpha (t : Test) : ℚ := t.level.value

end StatClaim.Semantics
