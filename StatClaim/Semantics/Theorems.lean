module

public import StatClaim.Semantics.Meaning

/-!
What holds for every program, proved once. Not trusted: Lean checks these proofs.
-/

@[expose] public section

set_option autoImplicit false

namespace StatClaim.Semantics

open MeasureTheory StatClaim.Interface

noncomputable section

/-- A one-point instance: trivial laws, tests and graphs that never reject, no slack. -/
noncomputable def Instance.trivial : Instance where
  laws := fun _ => { Parameter := Unit, Outcome := Unit, model := TwoArmModel.trivial }
  studies := fun _ => { Parameter := Unit, Outcome := Unit, model := ObservationalModel.trivial }
  test := fun _ _ => TestInterface.neverRejects _
  studyTest := fun _ _ => TestInterface.neverRejects _
  member := fun _ => ⟨⟨Unit, Unit, TwoArmModel.trivial⟩, fun _ => False,
    TestInterface.neverRejects _⟩
  slack := fun _ => 0
  graph := fun _ _ _ _ _ _ _ _ _ => ∅

theorem ForallViews.intro {Θ Ω : Type} [MeasurableSpace Ω] :
    ∀ (vs : List View) (body : Views Θ Ω vs → Prop), (∀ ws, body ws) → ForallViews Θ Ω vs body
  | [], _, h => h _
  | _ :: vs, body, h => fun w => ForallViews.intro vs (fun ws => body (w, ws)) (fun _ => h _)

theorem Marginals.intro {Θ Ω : Type} [MeasurableSpace Ω] (σ : JointStudy Θ Ω) :
    ∀ (vs : List View) (ws : Views Θ Ω vs) {claim : Prop}, claim → Marginals σ vs ws claim
  | [], _, _, h => h
  | _ :: vs, ws, _, h => fun _ => Marginals.intro σ vs ws.2 h

theorem Premise.trivial_holds_procedure (name : String) (rule : Generated.Procedure)
    (members : List Test) (alpha : SignificanceLevel) :
    (Premise.procedure name rule members alpha).Holds Instance.trivial := by
  refine ⟨Scope.permits_zero _, ?_⟩
  intro Θ Ω _ σ
  refine ForallViews.intro _ _ fun ws => Marginals.intro σ _ ws ?_
  exact familywise_of_nothing σ.law _ (by
    have := alpha.nonnegative
    simp only [Instance.trivial, add_zero]
    exact_mod_cast this)

theorem Premise.trivial_holds (q : Premise) : q.Holds Instance.trivial := by
  cases q with
  | level name method model null alpha =>
    exact neverRejects_meets_level _ _ _ _ alpha.nonnegative
  | association name method study alpha =>
    exact neverRejects_meets_level _ _ _ _ alpha.nonnegative
  | member name alpha =>
    exact neverRejects_meets_level _ _ _ _ alpha.nonnegative
  | procedure name rule members alpha =>
    exact Premise.trivial_holds_procedure name rule members alpha

theorem Premise.allHold_trivial : ∀ premises : List Premise, Premise.AllHold Instance.trivial premises
  | [] => trivial
  | q :: qs => ⟨q.trivial_holds, Premise.allHold_trivial qs⟩

/-- Every request's premises hold together, so no claim is vacuous. -/
theorem Program.satisfiable (p : Program) (r : ℕ) :
    Premise.AllHold Instance.trivial (p.premisesAt r) :=
  Premise.allHold_trivial _

/-- A request about a design that stops by a rule depending on the data is refuted: it
claims `False`, and its premises can all hold. -/
theorem Program.refuted (p : Program) (r : ℕ)
    (stops : (p.requests[r]?.map Request.fixed) = some false) : ¬ p.Claim r := by
  intro claim
  have holds := claim Instance.trivial (Program.satisfiable p r)
  unfold Program.claimAt at holds
  cases found : p.requests[r]? with
  | none => rw [found] at stops; cases stops
  | some q =>
    rw [found] at stops holds
    have fixed : q.fixed = false := Option.some.inj stops
    change q.Holds Instance.trivial at holds
    unfold Request.Holds at holds
    rw [fixed] at holds
    exact holds

/-- What refutes a request: for a Type I claim about a test of a method, the method's
witness. -/
def Request.Witness : Request → Type
  | .typeI (.method _ id _) => id.method.Witness
  | _ => PUnit

def Request.refutes : (q : Request) → q.Witness → Bool
  | .typeI (.method _ id d), w => id.method.fixed d && id.method.refute d w
  | _, _ => false

def Program.Witness (p : Program) (r : ℕ) : Type :=
  p.requests[r]?.elim PUnit Request.Witness

def Request.refutesOf : (entry : Option Request) → entry.elim PUnit Request.Witness → Bool
  | some q => q.refutes
  | none => fun _ => false

def Program.refutes (p : Program) (r : ℕ) : p.Witness r → Bool :=
  Request.refutesOf p.requests[r]?

/-- A checked witness refutes the Type I claim of a test on a fixed design: the claim is
false, and its premises can all hold. -/
theorem Program.refuted_by (p : Program) (r : ℕ) (w : p.Witness r)
    (valid : p.refutes r w = true) : ¬ p.Claim r := by
  have refuted (entry : Option Request) (found : p.requests[r]? = entry)
      (w : entry.elim PUnit Request.Witness) (ok : Request.refutesOf entry w = true) :
      ¬ p.Claim r := by
    intro claim
    have holds := claim Instance.trivial (p.satisfiable r)
    unfold Program.claimAt at holds
    rw [found] at holds
    cases entry with
    | none => cases ok
    | some q =>
      cases q with
      | typeI t =>
        cases t with
        | method name id d =>
          obtain ⟨fixed, refutes⟩ := Bool.and_eq_true_iff.mp ok
          have stops : (Request.typeI (.method name id d)).fixed = true := fixed
          change Request.Holds _ (.typeI (.method name id d)) at holds
          unfold Request.Holds at holds
          rw [stops] at holds
          exact id.method.refute_sound d w fixed refutes holds
        | _ => cases ok
      | _ => cases ok
  exact refuted _ rfl w valid

end

end StatClaim.Semantics
