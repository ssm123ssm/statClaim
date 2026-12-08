module

public import StatClaim.Semantics.Syntax

/-!
The contract checks of a program, computed from its data. `decide +kernel` evaluates
them; plain `decide` cannot reduce rational arithmetic.

Trusted. See docs/proposals/lean-semantics.md.
-/

@[expose] public section

set_option autoImplicit false

namespace StatClaim.Semantics

open MeasureTheory StatClaim.Interface

/-- Whole clusters were assigned. The model's law is then one the instance gives. -/
def Model.clustered (model : Model) : Bool :=
  model.clusters.isSome

/-- What a cited test's minimum sizes count, in each arm. -/
def Model.counts (model : Model) (unit : Generated.CountUnit) : ℕ × ℕ :=
  match unit with
  | .cluster => model.clusters.getD (0, 0)
  | .participant => (model.sizes.nControl, model.sizes.nTreatment)

/-- A row of a graph passes nothing to its own test, nothing negative, and at most all. -/
def rowFits (index : ℕ) (row : List ℚ) : Bool :=
  decide (row[index]? = some 0) && row.all (fun t => decide (0 ≤ t)) && decide (row.sum ≤ 1)

/-- A single test, not a combination. -/
def Test.single : Test → Bool
  | .method .. | .member .. | .assumed .. | .associated .. => true
  | _ => false

/-- A design with looks. -/
def Test.isLooks : Test → Bool
  | .looks .. => true
  | .procedure _ rule .. => rule.question == .looks
  | _ => false

def Test.composable : Test → Bool
  | .method _ id _ => id.method.composable
  | t => t.single

/-- A test a conditional combination assumes as a member, with its own law. -/
def Test.assumableMember : Test → Bool
  | .method _ id d => id.method.assumable d
  | _ => false

def Test.isMember : Test → Bool
  | .member .. => true
  | _ => false

def Test.hasTypeI : Test → Bool
  | .method _ id _ => id.method.hasTypeI
  | .member .. => false
  | t => t.single || t.isLooks

/-- The question a look asks: its test, and its null's form and value. -/
def Test.question : Test → Option (String × Generated.NullKey × Option ℚ)
  | .method _ id d => id.method.question d
  | .assumed _ (.cited cited) _ null _ => some (cited.key, null.key, null.value)
  | .assumed _ (.declared cited ..) _ null _ => some (cited, null.key, null.value)
  | .member t => t.question
  | _ => none

/-- The arm sizes a look is taken at. -/
def Test.sizes : Test → Option (ℕ × ℕ)
  | .method _ id d => id.method.sizes d
  | .assumed _ _ design .. => some (design.model.sizes.nControl, design.model.sizes.nTreatment)
  | .member t => t.sizes
  | _ => none

/-- Each look is taken at no fewer participants in either arm, and more in all. -/
def growing : List (ℕ × ℕ) → Bool
  | a :: b :: rest =>
    decide (a.1 ≤ b.1 ∧ a.2 ≤ b.2 ∧ a.1 + a.2 < b.1 + b.2) && growing (b :: rest)
  | _ => true

mutual
def Test.check : Test → Bool
  | .method _ id d => id.method.check d
  | .member t => t.assumableMember && t.check
  | .assumed _ (.declared ..) design null alpha =>
    null.fits design && decide (0 < alpha.value) && decide (alpha.value < 1)
  | .assumed _ (.cited cited) design null alpha =>
    let counts := design.model.counts cited.unit
    null.fits design && cited.nulls.contains null.key &&
    decide (null.key.outcome = cited.outcome) &&
    decide (design.model.outcome = cited.outcome) &&
    decide (cited.unit = if design.model.clustered then .cluster else .participant) &&
    decide (cited.minPerArm ≤ counts.1) && decide (cited.minPerArm ≤ counts.2) &&
    decide (cited.minTotal ≤ counts.1 + counts.2) &&
    design.model.features.all (fun feature =>
      cited.assumptions.all fun assumption => !(feature.contradicts.contains assumption)) &&
    (match cited.nullValue with
      | none => true
      | some value => decide (null.value = some value)) &&
    decide (0 < alpha.value) && decide (alpha.value < 1)
  | .associated _ cited design null alpha adjusted =>
    let study := design.model
    decide (null.model = study) && cited.designs.contains study.design &&
    cited.outcomeScales.contains study.outcomeScale &&
    cited.exposureScales.contains study.exposureScale && cited.surveys.contains study.survey &&
    (match study.total with
      | some total => decide (cited.minTotal ≤ total)
      | none => true) &&
    (match cited.minClusters with
      | some least => study.survey != .cluster || decide (least ≤ study.clusters.getD 0)
      | none => true) &&
    (adjusted.isEmpty || cited.covariates) &&
    decide (0 < alpha.value) && decide (alpha.value < 1)
  | .bonferroni _ members _ _ =>
    Test.checkAll members && members.all (fun t => t.composable || t.isLooks)
  | .looks _ members _ =>
    Test.checkAll members && members.all Test.composable &&
    (match members with
      | [] => false
      | first :: rest =>
        first.question.isSome && rest.all (fun look => look.question == first.question)) &&
    (match members.mapM Test.sizes with
      | some sizes => growing sizes
      | none => false)
  | .procedure _ rule members alpha weights rows =>
    Test.checkAll members && members.all Test.composable &&
    -- Looks ask one question at growing sizes.
    (match rule.question with
      | .looks =>
        (match members with
          | [] => false
          | first :: rest =>
            first.question.isSome && rest.all (fun look => look.question == first.question)) &&
        (match members.mapM Test.sizes with
          | some sizes => growing sizes
          | none => false)
      | .family => true) &&
    (match rule.levels with
      | .equal => members.all (fun t => decide (t.alpha = alpha.value))
      | .atMost => members.all (fun t => decide (t.alpha ≤ alpha.value))) &&
    -- A graph's shares of the level add up to at most the whole, and so do the shares
    -- each test passes on; other procedures take neither.
    (if rule.graph then
      decide (weights.length = members.length) &&
      weights.all (fun w => decide (0 ≤ w)) && decide (weights.sum ≤ 1) &&
      decide (rows.length = members.length) &&
      (List.range rows.length).all (fun index => rowFits index (rows.getD index []))
    else weights.isEmpty && rows.isEmpty)
  | .sequence _ members alpha =>
    (Test.checkAll members && members.all (fun t => !t.single || t.composable)) &&
    members.all (fun t => decide (t.alpha = alpha.value))
termination_by structural t => t

def Test.checkAll : List Test → Bool
  | [] => true
  | t :: ts => Test.check t && Test.checkAll ts
termination_by structural ts => ts
end

/-- A test that reports a p-value and decision for observed counts. -/
def Test.observes : Test → Bool
  | .method _ id d => id.method.observes d
  | _ => false

/-- A Type I claim is about a single test or a design with looks, and a familywise claim
about another combination. -/
def Request.check : Request → Bool
  | .typeI t => t.hasTypeI && t.check
  | .familywise t => !t.single && !t.isLooks && t.check
  | .result _ t .. => t.observes && t.check
  | .checkedResult _ t .. => t.single && t.check
  | .interval .. => true
  | .planned _ q .. => q.test.all Test.check

mutual

/-- Conditional compositions carry a named premise for exact members. A declared
binomial joint law instead uses the concrete two-sided Fisher tests. The canonical
program records the composition, so these choices are checked in Lean. -/
def Test.memberRoles : Test → Bool
  | .bonferroni _ members _ joint =>
    (joint.isNone || joint == some "binomial_marginals") &&
    Test.validMemberRoles joint.isNone members
  | .looks _ members _ | .procedure _ _ members ..
  | .sequence _ members _ => Test.validMemberRoles true members
  | _ => true
termination_by structural t => t

def Test.validMemberRoles (conditional : Bool) : List Test → Bool
  | [] => true
  | t :: ts =>
    let role := if conditional then !t.assumableMember else
      match t with
      | .method _ id d => id.method.jointMember d
      | _ => false
    role && t.memberRoles && Test.validMemberRoles conditional ts
termination_by structural ts => ts

end

def Test.rootRole (t : Test) : Bool := !t.isMember && t.memberRoles

/-- Every declared test and combination meets its contracts, and every request has its
shape. -/
def Program.Contracts (p : Program) : Prop :=
  (p.declarations.all (fun t => t.check && t.rootRole) &&
    p.requests.all (fun q => q.test.all Test.rootRole) &&
    p.requests.all Request.check) = true

instance (p : Program) : Decidable p.Contracts :=
  inferInstanceAs (Decidable (_ = true))

end StatClaim.Semantics
