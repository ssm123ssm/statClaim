module

public import StatClaim.Spec.Checked
public import StatClaim.Spec.FormLemmas

/-!
# Methods

What a registered method of testing contributes to the semantics. A method owns one
canonical test key; its data records everything a program declares about one of its tests
(design, null, level, parameters and, when its forms differ, which variant it is).

A `Method` is the part Lean's interpreter runs, when it prints a program's canonical form
and its grades: the form, the contract, and the claims a certificate checks. A `Member` is
the law and the rejection event a combination reads off the method's tests, when the method
can be one of its members.

`StatClaim/Methods/Registry.lean`, generated from the Python registry, lists the methods.
The semantics reads every method through it (`Test.method`), so adding a method adds a file
under `StatClaim/Methods/` and a registry entry, and edits none of the syntax, the encoding,
the injectivity proof or the soundness proof.

Trusted: the fields that say what a method's tests mean (`form`, `check`, `level`, `fixed`,
the statements of `typeI`, `observed`, `result` and `plan`, and a member's law, null and
rejection event). The proofs in a method are not: Lean checks them.
-/

@[expose] public section

set_option autoImplicit false

namespace StatClaim.Semantics

open MeasureTheory StatClaim.Interface

/-- A claim about each input that a kernel check certifies, with hints whose type may
depend on the input. -/
structure Certified (Input : Type) where
  Statement : Input → Prop
  Hint : Input → Type
  empty : (x : Input) → Hint x
  check : (x : Input) → Hint x → Bool
  sound : ∀ x h, check x h = true → Statement x

/-- A checked claim, with the same hints for every input. -/
def Checked.certified {Input : Type} (c : Checked Input) : Certified Input where
  Statement := c.Statement
  Hint := fun _ => c.Hint
  empty := fun _ => c.empty
  check := c.check
  sound := c.sound

/-- A checked claim about what a function gives. -/
def Checked.along {α β : Type} (c : Checked α) (f : β → α) : Checked β where
  Statement := fun x => c.Statement (f x)
  Hint := c.Hint
  empty := c.empty
  check := fun x h => c.check (f x) h
  sound := fun x h checked => c.sound (f x) h checked

/-- A registered method: its tests' data and canonical form, their contract, and the claims
a certificate can check about them. -/
structure Method where
  /-- The canonical key of the method's tests. No two registered methods share one. -/
  key : String
  /-- What a program declares about one of the method's tests, other than its name. -/
  Data : Type
  /-- The test's canonical form, as the canonical program writes it. -/
  form : Data → Form
  /-- The rejection thresholds the canonical program writes beside the test, if any. -/
  thresholds : Data → Option (List ℕ) := fun _ => none
  /-- Hints the form does not print are the values its printed fields give. -/
  canonical : Data → Bool := fun _ => true
  /-- Whether a conditional combination assumes the test as a member, with its own law. -/
  assumable : Data → Bool := fun _ => false
  /-- Whether a family with a declared joint law of its binomial marginals may take the test
  as a member. -/
  jointMember : Data → Bool := fun _ => false
  /-- The type of the binding that declares one of the method's tests. -/
  binding : String
  form_key : ∀ d, (form d).text "test" = some key
  /-- The form determines the data, once the thresholds printed beside it agree. -/
  form_injective : ∀ a b, canonical a = true → canonical b = true → form a = form b →
    assumable a = assumable b ∧ (thresholds a).isSome = (thresholds b).isSome ∧
      (thresholds a = thresholds b → a = b)
  /-- The contract: the declared design and null fit the method, and its parameters are
  in range. -/
  check : Data → Bool
  level : Data → SignificanceLevel
  /-- The design stops at fixed sizes, so it supplies the model's law. -/
  fixed : Data → Bool
  /-- The method's guarantee holds at every finite sample size. -/
  finiteSample : Bool
  /-- The method's tests have a Type I claim. -/
  hasTypeI : Bool := true
  /-- The method's tests can be members of a combination. -/
  composable : Bool := false
  /-- The method's tests are about one sample, so a size search counts one arm. -/
  oneArm : Bool := false
  /-- The test's study is a cohort, so a search over groups counts the exposed. -/
  cohort : Data → Bool := fun _ => false
  /-- The Type I claim, and its check. -/
  typeI : Certified Data
  /-- The question a look asks: its test, and its null's form and value. -/
  question : Data → Option (String × Generated.NullKey × Option ℚ) := fun _ => none
  /-- The arm sizes a look is taken at. -/
  sizes : Data → Option (ℕ × ℕ) := fun _ => none
  /-- The margin of a test on a grid, which a reported result repeats. -/
  gridMargin : Data → Option ℚ := fun _ => none
  /-- Whether the test reports a p-value and decision for observed counts. -/
  observes : Data → Bool := fun _ => false
  observed : Data → ObservedCounts → ReportedResult → Checked Unit :=
    fun _ _ _ => Checked.unsupported
  /-- A claim about reported results for observed data. -/
  result : Data → ResultData → Checked Unit := fun _ _ => Checked.unsupported
  /-- A claim about a planning target at selected sizes, or found by a search. -/
  plan : Data → Option SearchRange → PlanningTarget → PlanSelection → Checked Unit :=
    fun _ _ _ _ => Checked.unsupported
  /-- What refutes a Type I claim, such as a rate and the exact rejection probability
  there. -/
  Witness : Type := PUnit
  refute : Data → Witness → Bool := fun _ _ => false
  refute_sound : ∀ d w, fixed d = true → refute d w = true → ¬ typeI.Statement d := by
    intro _ _ _ h; cases h

/-- The `form_injective` field of a method whose tests print no thresholds and whose hints
are all canonical: its form is injective. -/
theorem Method.form_injective_of {Data : Type} {form : Data → Form} (assumable : Data → Bool)
    (injective : Function.Injective form) (a b : Data) (_ : true = true) (_ : true = true)
    (h : form a = form b) :
    assumable a = assumable b ∧
      (none : Option (List ℕ)).isSome = (none : Option (List ℕ)).isSome ∧
      (none = (none : Option (List ℕ)) → a = b) :=
  ⟨congrArg assumable (injective h), rfl, fun _ => injective h⟩

/-- A method's test as a member of a combination: the model it reads, and the null and
rejection event it reads there. Under its null, a test whose Type I claim holds rejects
with probability at most its level. -/
structure Member (M : Method) where
  view : M.Data → View
  null : (d : M.Data) → Core.Hypothesis (view d).Parameter
  reject : (d : M.Data) → Set (view d).Outcome
  measurable : ∀ d, MeasurableSet (reject d)
  bound : ∀ d, M.typeI.Statement d → ∀ θ, null d θ →
    ((view d).base.law θ).real (reject d) ≤ ((M.level d).value : ℝ)

noncomputable section

/-- The member an exact module gives a method whose Type I claim is the module's. -/
def ExactModule.member (E : ExactModule) (M : Method) (input : M.Data → E.Input)
    (statement : ∀ d, M.typeI.Statement d → E.typeI.Statement (input d))
    (level : ∀ d, E.level (input d) = (M.level d).value) : Member M where
  view := fun d => E.view (input d)
  null := fun d => E.null (input d)
  reject := fun d => (E.procedure (input d)).reject
  measurable := fun d => (E.procedure (input d)).measurable
  bound := fun d holds θ null => by
    have := E.bound (input d) (statement d holds) θ null
    rw [level d] at this
    exact this

end

end StatClaim.Semantics
