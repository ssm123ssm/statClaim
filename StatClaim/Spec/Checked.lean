module

public import StatClaim.Spec.Data
public import StatClaim.Interface.Premises
public import StatClaim.Modules.TwoArmBinomial

/-!
Checked claims and exact modules: the interface every exact method and every claim kind
shares. A `Checked` claim states a proposition about its input and certifies it by a
kernel check that is proved sound; an `ExactModule` is a sampling law, a null and a test,
with the claims it can check about them. A `View` is a model as its tests see it.

Trusted: the statement of each checked claim, what a certificate proves. Each check and
its soundness proof are not: Lean checks them.
-/

@[expose] public section

set_option autoImplicit false

namespace StatClaim.Semantics

open MeasureTheory StatClaim.Interface StatClaim.Modules

structure Checked (Input : Type) where
  Statement : Input → Prop
  Hint : Type
  empty : Hint
  check : Input → Hint → Bool
  sound : ∀ x h, check x h = true → Statement x

/-- A module's sampling law and test, and the claims it can check about them. -/
structure ExactModule where
  Input : Type
  Parameter : Type
  Outcome : Type
  [space : MeasurableSpace Outcome]
  law : Input → Core.Model Parameter Outcome
  null : Input → Core.Hypothesis Parameter
  procedure : Input → TestInterface Outcome
  level : Input → ℚ
  typeI : Checked Input
  bound : ∀ x, typeI.Statement x →
    ∀ θ, null x θ → ((law x).law θ).real (procedure x).reject ≤ level x
  Observation : Type
  Report : Type
  Point : Type
  Target : Type
  Endpoints : Type
  result : Option (Checked (Input × Observation × Report))
  interval : Option (Checked (Input × Observation × Endpoints))
  power : Option (Checked (Input × Point × Target))

attribute [instance] ExactModule.space

/-- An unsupported claim slot cannot be certified. -/
def Checked.unsupported {Input : Type} : Checked Input where
  Statement := fun _ => False
  Hint := PUnit
  empty := PUnit.unit
  check := fun _ _ => false
  sound := fun _ _ h => Bool.noConfusion h

def Checked.established {Input : Type} (statement : Input → Prop)
    (proved : ∀ x, statement x) : Checked Input where
  Statement := statement
  Hint := PUnit
  empty := PUnit.unit
  check := fun _ _ => true
  sound := fun x _ _ => proved x

def Checked.atInput {α : Type} (checked : Checked α) (x : α) : Checked Unit where
  Statement := fun _ => checked.Statement x
  Hint := checked.Hint
  empty := checked.empty
  check := fun _ h => checked.check x h
  sound := fun _ => checked.sound x

def Checked.and {Input : Type} (a b : Checked Input) : Checked Input where
  Statement := fun x => a.Statement x ∧ b.Statement x
  Hint := a.Hint × b.Hint
  empty := (a.empty, b.empty)
  check := fun x h => a.check x h.1 && b.check x h.2
  sound := fun x h checked =>
    let parts := Bool.and_eq_true_iff.mp checked
    ⟨a.sound x h.1 parts.1, b.sound x h.2 parts.2⟩

def Checked.require {Input : Type} (checked : Checked Input) (guard : Input → Bool) :
    Checked Input where
  Statement := checked.Statement
  Hint := checked.Hint
  empty := checked.empty
  check := fun x h => guard x && checked.check x h
  sound := fun x h valid => checked.sound x h (Bool.and_eq_true_iff.mp valid).2

noncomputable section

/-- A model as its tests see it: its law, and how it reads a null. -/
structure View where
  Parameter : Type
  Outcome : Type
  [space : MeasurableSpace Outcome]
  base : Core.Model Parameter Outcome
  /-- The parameters at which a null holds. A null form the model has no reading for is
  read as `True`, the strongest claim; the contracts refuse such programs. -/
  null : Null → Core.Hypothesis Parameter

attribute [instance] View.space

def ExactModule.view (spec : ExactModule) (x : spec.Input) : View where
  Parameter := spec.Parameter
  Outcome := spec.Outcome
  base := spec.law x
  null := fun _ => spec.null x

def binomialNull (null : Null) : Core.Hypothesis Modules.TwoArmBinomial.Parameters :=
  match null.key with
  | .equal_proportions => Modules.TwoArmBinomial.equalProportions
  | .proportion_difference => Modules.TwoArmBinomial.proportionDifference (null.value.getD 0)
  | .proportion_difference_at_most =>
    Modules.TwoArmBinomial.proportionDifferenceAtMost (null.value.getD 0)
  | _ => fun _ => True

/-- The binomial model Lean defines, at the given arm sizes. -/
def binomialView (sizes : FixedSampleDesign) : View :=
  { Parameter := Modules.TwoArmBinomial.Parameters
    Outcome := Modules.TwoArmBinomial.Counts
    base := Modules.TwoArmBinomial.model sizes
    null := binomialNull }

end

end StatClaim.Semantics
