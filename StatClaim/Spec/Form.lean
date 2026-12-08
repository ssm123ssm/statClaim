module

public import StatClaim.Spec.Data
public import Lean.Data.Json

/-!
The canonical form of a program's data, as the canonical program a certificate binds
writes it: a JSON value whose objects list their keys in increasing order. The printer
refuses an object whose keys are out of order, so two different printed objects are
never the same JSON object.

Trusted: it decides which program a certificate's statements are about. The printer
runs in Lean's interpreter, as the premise collector does, not in the kernel.
-/

@[expose] public section

set_option autoImplicit false

namespace StatClaim.Semantics

open Lean (Json)

/-- A JSON value as the encoder builds it. An object lists its entries in order. -/
inductive Form where
  | null
  | bool (b : Bool)
  | nat (n : ℕ)
  | str (s : String)
  | arr (items : List Form)
  | obj (fields : List (String × Form))

/-- An object from its entries in order; an entry without a value is left out. -/
def Form.object (entries : List (String × Option Form)) : Form :=
  .obj (entries.filterMap fun (key, value) => value.map (key, ·))

/-- A rational as Python's `str(Fraction)` writes it: `-1/10`, `3`, `0`. -/
def ratString (q : ℚ) : String :=
  if q.den = 1 then toString q.num else toString q.num ++ "/" ++ toString q.den

def Form.rat (q : ℚ) : Form := .str (ratString q)

def Form.prob (p : ProbabilityFraction) : Form := .rat p.value

def Form.level (a : SignificanceLevel) : Form := .rat a.value

/-- Whether an object's keys increase strictly, as the printer requires. -/
def keysIncrease : List (String × Form) → Bool
  | [] | [_] => true
  | (a, _) :: (b, v) :: rest => decide (a < b) && keysIncrease ((b, v) :: rest)

mutual
/-- The JSON of a form, or `none` when an object's keys are out of order. -/
def Form.json? : Form → Option Json
  | .null => some .null
  | .bool b => some (.bool b)
  | .nat n => some (Lean.toJson n)
  | .str s => some (.str s)
  | .arr items => (Form.jsonItems? items).map fun js => Json.arr js.toArray
  | .obj fields =>
    if keysIncrease fields then (Form.jsonFields? fields).map Json.mkObj else none

def Form.jsonItems? : List Form → Option (List Json)
  | [] => some []
  | f :: fs => do
    let j ← Form.json? f
    let js ← Form.jsonItems? fs
    pure (j :: js)

def Form.jsonFields? : List (String × Form) → Option (List (String × Json))
  | [] => some []
  | (k, f) :: fs => do
    let j ← Form.json? f
    let js ← Form.jsonFields? fs
    pure ((k, j) :: js)
end

def Model.form (model : Model) : Form :=
  .object [("better", model.better.map .str), ("block_size", model.blockSize.map .nat),
    ("clusters_control", model.clusters.map (.nat ·.1)),
    ("clusters_treatment", model.clusters.map (.nat ·.2)),
    ("measurements", model.measurements.map .nat),
    ("module", some (.str model.outcome.constructor)),
    ("n_control", some (.nat model.sizes.nControl)),
    ("n_treatment", some (.nat model.sizes.nTreatment)),
    ("outcome_name", model.name.map .str), ("population", model.population.map .str),
    ("randomisation", model.randomisation.map .str),
    ("strata", if model.strata.isEmpty then none else
      some (.arr (model.strata.map fun (control, treatment) => .arr [.nat control, .nat treatment])))]

def Study.form (study : Study) : Form :=
  .object [("cases", study.cases.map .nat), ("clusters", study.clusters.map .nat),
    ("controls", study.controls.map .nat), ("exposed", study.exposed.map .nat),
    ("exposure", some (.str study.exposure)),
    ("exposure_scale", if study.exposureScale = .binary then none else
      some (.str study.exposureScale.key)),
    ("n", study.n.map .nat), ("outcome", some (.str study.outcome)),
    ("outcome_scale", if study.outcomeScale = .binary then none else
      some (.str study.outcomeScale.key)),
    ("pairs", study.pairs.map .nat), ("study", some (.str study.design.key)),
    ("survey", if study.survey = .simple_random then none else some (.str study.survey.key)),
    ("unexposed", study.unexposed.map .nat)]

def Stopping.form : Stopping → Form
  | .fixed => .str "fixed"
  | .data_dependent => .str "data_dependent"

def Design.form (design : Design) : Form :=
  .object [("model", some design.model.form), ("stopping", some design.stopping.form)]

def StudyDesign.form (design : StudyDesign) : Form :=
  .object [("model", some design.model.form), ("stopping", some design.stopping.form)]

def StudyNull.form (null : StudyNull) : Form :=
  .object [("model", some null.model.form), ("predicate", some (.str "no_association"))]

def Null.form (null : Null) : Form :=
  .object [("model", some null.model.form), ("predicate", some (.str null.key.key)),
    ("value", null.value.map .rat)]

def scopeForm : Interface.Scope → Form
  | .finiteSample => .str "finite_sample"
  | .largeSample => .str "asymptotic"

def Stages.form (s : Stages) : Form :=
  .object [("module", some (.str "two_stage_binomial")), ("n_stage1", some (.nat s.first)),
    ("n_stage2", some (.nat s.second))]

def StageRule.form : StageRule → Form
  | .threshold interim final => .object [("continue_above", some (.nat interim)),
      ("kind", some (.str "threshold")), ("reject_above", some (.nat final))]
  | .posterior a b reference interim final => .object [
      ("continue_at_least", some (.prob interim)), ("kind", some (.str "posterior")),
      ("prior_a", some (.nat a)), ("prior_b", some (.nat b)), ("reference", some (.prob reference)),
      ("success_at_least", some (.prob final))]

def oneArmForm (n : ℕ) : Form :=
  .object [("module", some (.str "one_arm_binomial")), ("n", some (.nat n))]

def allocationString (ratio : ℕ) : String :=
  if ratio = 1 then "equal_arms" else "1:" ++ toString ratio

end StatClaim.Semantics
