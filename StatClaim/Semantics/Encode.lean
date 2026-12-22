module

public import StatClaim.Semantics.Syntax
public import StatClaim.Spec.Form

/-!
The canonical form of a program's data: the claims of its `verify` requests, as the
canonical program a certificate binds writes them. A build prints it, and the audit
compares it with the certificate's program, so the data Python wrote is the program
the certificate is about.

The data is first written as a `Form`, a JSON value whose objects list their keys in
increasing order. `Injective.lean` proves that two programs in canonical form never have
the same form, and the printer refuses an object whose keys are out of order, so two
different printed objects are never the same JSON object.

Trusted: it decides which program a certificate's statements are about. The printer
runs in Lean's interpreter, as the premise collector does, not in the kernel.
-/

@[expose] public section

set_option autoImplicit false

namespace StatClaim.Semantics

open Lean (Json)

/-- A cited procedure's constant entries: its method and what names it within the method. -/
def _root_.StatClaim.Generated.Procedure.entries (rule : Generated.Procedure) : List (String × Option Form) :=
  rule.fields.map fun (key, value) => (key, some (.str value))

mutual
def Test.form : Test → Form
  | .method _ id d => id.method.form d
  | .member t => Test.form t
  | .assumed _ (.cited cited) design null alpha => .object [("alpha", some (.level alpha)),
      ("design", some design.form), ("null", some null.form), ("test", some (.str cited.key))]
  | .assumed _ (.declared declared scope references) design null alpha => .object [
      ("alpha", some (.level alpha)), ("design", some design.form),
      ("method", some (.str declared)), ("null", some null.form),
      ("references", some (.arr (references.map .str))), ("scope", some (scopeForm scope)),
      ("test", some (.str "declared_test"))]
  | .associated _ cited design null alpha adjusted => .object [
      ("adjusted_for", if adjusted.isEmpty then none else some (.arr (adjusted.map .str))),
      ("alpha", some (.level alpha)), ("design", some design.form), ("null", some null.form),
      ("test", some (.str cited.key))]
  | .bonferroni _ members alpha none => .object [("alpha", some (.level alpha)),
      ("analyses", some (.arr (Test.formMembers members))),
      ("composition", some (.str "conditional")), ("method", some (.str "bonferroni"))]
  | .bonferroni _ members alpha (some joint) => .object [("alpha", some (.level alpha)),
      ("analyses", some (.arr (Test.formMembers members))), ("joint_law", some (.str joint)),
      ("method", some (.str "bonferroni"))]
  | .looks _ members alpha => .object [("alpha", some (.level alpha)),
      ("analyses", some (.arr (Test.formMembers members))),
      ("composition", some (.str "conditional")), ("method", some (.str "alpha_spending"))]
  | .procedure _ rule members alpha weights rows => .object ([("alpha", some (.level alpha)),
      ("analyses", some (.arr (Test.formMembers members))),
      ("composition", some (.str "conditional"))] ++ rule.entries ++
      [("transitions", if rule.graph then some (.arr (rows.map fun row => .arr (row.map .rat)))
        else none),
       ("weights", if rule.graph then some (.arr (weights.map .rat)) else none)])
  | .sequence _ members alpha => .object [("alpha", some (.level alpha)),
      ("analyses", some (.arr (Test.formMembers members))),
      ("composition", some (.str "conditional")), ("method", some (.str "fixed_sequence"))]
termination_by structural t => t

/-- A combination's members, each with its name. -/
def Test.formMembers : List Test → List Form
  | [] => []
  | t :: ts =>
    .object [("analysis", some (Test.form t)), ("name", some (.str t.name))] :: Test.formMembers ts
termination_by structural ts => ts
end

def ObservedCounts.fields (o : ObservedCounts) : List (String × Option Form) :=
  [("control_successes", some (.nat o.control)), ("treatment_successes", some (.nat o.treatment))]

def AssociationTable.form (o : AssociationTable) : Form :=
  .object [("exposed_cases", some (.nat o.exposedCases)),
    ("exposed_noncases", some (.nat o.exposedNoncases)), ("model", some o.model.form),
    ("unexposed_cases", some (.nat o.unexposedCases)),
    ("unexposed_noncases", some (.nat o.unexposedNoncases))]

def PairCounts.form (o : PairCounts) : Form :=
  .object [("both_exposed", some (.nat o.both)), ("case_exposed_only", some (.nat o.caseOnly)),
    ("control_exposed_only", some (.nat o.controlOnly)), ("model", some o.model.form),
    ("neither_exposed", some (.nat o.neither))]

def EventCounts.form (o : EventCounts) : Form :=
  .object [("exposed_events", some (.nat o.exposed)), ("exposed_time", some (.rat o.exposedTime)),
    ("model", some o.model.form), ("unexposed_events", some (.nat o.unexposed)),
    ("unexposed_time", some (.rat o.unexposedTime))]

/-- A result's subject: the analysis and the observed data. -/
def ResultData.subject (analysis : Form) : ResultData → Form
  | .fisher o .. | .margin o .. => .object (("analysis", some analysis) :: o.fields)
  | .association table _ => .object [("analysis", some analysis), ("table", some table.form)]
  | .matched pairs _ => .object [("analysis", some analysis), ("pairs", some pairs.form)]
  | .rate events _ _ => .object [("analysis", some analysis), ("events", some events.form)]
  | .oneSample responses .. => .object [("analysis", some analysis),
      ("responses", some (.nat responses))]
  | .twoStage first second .. => .object [("analysis", some analysis),
      ("stage1_responses", some (.nat first)),
      ("stage2_responses", some ((second.map Form.nat).getD .null))]

def ResultData.reported : ResultData → Form
  | .fisher _ r low high _ => .object [("observed_table_probability", some (.prob r.mass)),
      ("p_value", some (.prob r.pValue)), ("reject_null", some (.bool r.reject)),
      ("support_max", some (.nat high)), ("support_min", some (.nat low))]
  | .margin _ reject .. => .object [("reject_null", some (.bool reject))]
  | .association _ r => .object [("observed_table_probability", some (.prob r.mass)),
      ("p_value", some (.prob r.pValue)), ("reject_null", some (.bool r.reject))]
  | .matched _ r | .rate _ _ r => .object [("lower_tail", some (.nat r.lower)),
      ("p_value", some (.prob r.pValue)), ("reject_null", some (.bool r.reject)),
      ("upper_tail", some (.nat r.upper))]
  | .oneSample _ critical r => .object [("critical_value", some (.nat critical)),
      ("p_value", some (.prob r.pValue)), ("reject_null", some (.bool r.reject))]
  | .twoStage _ _ continued reject bound => .object [("continued", some (.bool continued)),
      ("reject_null", some (.bool reject)), ("typeI_bound", some (.prob bound))]

def IntervalData.form : IntervalData → Form
  | .binomial n x level .. => .object [("level", some (.prob level)),
      ("model", some (oneArmForm n)), ("responses", some (.nat x))]
  | .proportion study measure group cases level .. => .object [("cases", some (.nat cases)),
      ("group", group.map .str), ("level", some (.prob level)), ("measure", some (.str measure)),
      ("model", some study.form)]
  | .difference model observed level .. => .object [
      ("control_successes", some (.nat observed.control)), ("level", some (.prob level)),
      ("model", some model.form), ("treatment_successes", some (.nat observed.treatment))]
  | .association table measure level .. => .object [("level", some (.prob level)),
      ("measure", some (.str measure)), ("table", some table.form)]
  | .matched pairs level .. => .object [("level", some (.prob level)), ("pairs", some pairs.form)]
  | .rate events level .. => .object [("events", some events.form), ("level", some (.prob level))]

def oddsRat (q : ℚ) : ℚ := q / (1 - q)

def Endpoints.form (ends : Endpoints) : Form := .arr [.prob ends.lower, .prob ends.upper]

def twoIntervalOutputs (measure : String) (tail : ProbabilityFraction) (c t : Endpoints) : Form :=
  let cl := c.lower.value
  let cu := c.upper.value
  let tl := t.lower.value
  let tu := t.upper.value
  let (lower, upper) :=
    if measure == "odds_ratio" then
      (if cu < 1 then oddsRat tl / oddsRat cu else 0,
        if 0 < cl && tu < 1 then some (oddsRat tu / oddsRat cl) else none)
    else if measure == "risk_ratio" || measure == "prevalence_ratio" then
      (tl / cu, if 0 < cl then some (tu / cl) else none)
    else (tl - cu, some (tu - cl))
  .object [("control", some c.form), ("lower", some (.rat lower)), ("tail", some (.prob tail)),
    ("treatment", some t.form), ("upper", some ((upper.map Form.rat).getD .null))]

def oneIntervalOutputs (tail : ProbabilityFraction) (lower : ℚ) (upper : Option ℚ)
    (arm : Option Endpoints) : Form :=
  .object [("arm", arm.map Endpoints.form), ("lower", some (.rat lower)),
    ("tail", some (.prob tail)), ("upper", some ((upper.map Form.rat).getD .null))]

def IntervalData.reported : IntervalData → Form
  | .binomial _ _ _ tail e | .proportion _ _ _ _ _ tail e =>
    oneIntervalOutputs tail e.lower.value (some e.upper.value) none
  | .difference _ _ _ tail c t => twoIntervalOutputs "difference" tail c t
  | .association _ measure _ tail c t => twoIntervalOutputs measure tail c t
  | .matched _ _ tail e =>
    oneIntervalOutputs tail (oddsRat e.lower.value)
      (if e.upper.value < 1 then some (oddsRat e.upper.value) else none) (some e)
  | .rate events _ tail e =>
    let scale := events.unexposedTime / events.exposedTime
    oneIntervalOutputs tail (oddsRat e.lower.value * scale)
      (if e.upper.value < 1 then some (oddsRat e.upper.value * scale) else none) (some e)

/-- A planning point. The keys of a study's point are its own; the canonical form lists
the treatment or exposed one first, as their names sort. -/
def PlanningPoint.form : PlanningPoint → Form
  | .arms point => .object [("p_control", some (.prob point.control)),
      ("p_treatment", some (.prob point.treatment))]
  | .riskDifference negligible meaningful maximumNegligible => .object [
      ("maximum_negligible_rejection", some (.prob maximumNegligible)),
      ("meaningful_difference", some (.prob meaningful)),
      ("negligible_difference", some (.prob negligible))]
  | .response r => .object [("response_rate", some (.prob r))]
  | .association first second point exposed => .object [("exposed_share", exposed.map .prob),
      (second, some (.prob point.treatment)), (first, some (.prob point.control))]
  | .matched discordant odds _ => .object [("discordant", some (.prob discordant)),
      ("odds_ratio", some (.rat odds))]
  | .rate ratio exposedTime unexposedTime events .. => .object [("events", events.map .nat),
      ("exposed_time", some (.rat exposedTime)), ("rate_ratio", some (.rat ratio)),
      ("unexposed_time", some (.rat unexposedTime))]

def PlanningTarget.form (target : PlanningTarget) : Form :=
  .object [("at", some target.point.form), ("maximum_typeI", some (.prob target.error)),
    ("minimum_power", some (.prob target.power))]

def DomainVerdict.form : DomainVerdict → Form
  | .admissible => .object [("status", some (.str "admissible"))]
  | .undecided => .object [("status", some (.str "undecided"))]
  | .negligible point => .object [("constraint", some (.str "negligible_rejection")),
      ("p_control", some (.prob point.control)), ("p_treatment", some (.prob point.treatment)),
      ("status", some (.str "refuted"))]
  | .meaningful point => .object [("constraint", some (.str "meaningful_power")),
      ("p_control", some (.prob point.control)), ("p_treatment", some (.prob point.treatment)),
      ("status", some (.str "refuted"))]

def DomainRow.form (row : DomainRow) : Form :=
  .object [("n_control", some (.nat row.sizes.nControl)),
    ("n_treatment", some (.nat row.sizes.nTreatment)), ("result", some row.verdict.form)]

def CeilingMethod.name : CeilingMethod → String
  | .exactTail => "exact_tail"
  | .analytic => "analytic"

def PlanSelection.form : PlanSelection → Form
  | .arms sizes => .object [("n_control", some (.nat sizes.nControl)),
      ("n_treatment", some (.nat sizes.nTreatment))]
  | .domainRange rows => .object [("classifications", some (.arr (rows.map DomainRow.form))),
      ("maximum_admissible", some ((DomainRow.firstAdmissible rows.reverse).map Form.nat |>.getD .null)),
      ("minimum_admissible", some ((DomainRow.firstAdmissible rows).map Form.nat |>.getD .null))]
  | .globalDomainRange n k method rows => .object [
      ("ceiling_method", some (.str method.name)),
      ("classifications", some (.arr (rows.map DomainRow.form))),
      ("critical", some (.nat k)),
      ("first_excluded", some (.nat n)),
      ("maximum_admissible", some ((DomainRow.globalMaximum rows n).map Form.nat |>.getD .null)),
      ("minimum_admissible", some ((DomainRow.firstAdmissible rows).map Form.nat |>.getD .null))]
  | .oneSample n critical => .object [("critical_value", some (.nat critical)), ("n", some (.nat n))]
  | .count n => .object [("n", some (.nat n))]
  | .stages sizes rule => .object [("n_stage1", some (.nat sizes.first)),
      ("n_stage2", some (.nat sizes.second)), ("rule", some rule.form)]

/-- Whether a search's analysis is about a cohort, whose groups are the exposed. -/
def Test.isCohort : Test → Bool
  | .method _ id d => id.method.cohort d
  | _ => false

/-- The candidates of a size search: the analysis and the range searched. -/
def SearchKind.form (kind : SearchKind) (t : Test) (range : SearchRange) : Form :=
  let analysis := ("analysis", some t.form)
  match kind with
  | .arms => .object [("allocation", some (.str (allocationString range.ratio))), analysis,
      ("max_per_arm", some (.nat range.high)), ("min_per_arm", some (.nat range.low))]
  | .groups =>
    if t.isCohort then .object [analysis, ("max_exposed", some (.nat range.high)),
      ("min_exposed", some (.nat range.low)), ("unexposed_per_exposed", some (.nat range.ratio))]
    else .object [analysis, ("controls_per_case", some (.nat range.ratio)),
      ("max_cases", some (.nat range.high)), ("min_cases", some (.nat range.low))]
  | .total | .oneSample => .object [analysis, ("max_n", some (.nat range.high)),
      ("min_n", some (.nat range.low))]
  | .pairs => .object [analysis, ("max_pairs", some (.nat range.high)),
      ("min_pairs", some (.nat range.low))]
  | .events => .object [analysis, ("max_events", some (.nat range.high)),
      ("min_events", some (.nat range.low))]

/-- A planning request's kind and subject. -/
def PlanQuery.form (q : PlanQuery) (target : PlanningTarget) : String × Form :=
  match q with
  | .meets t => ("meets", .object [("analysis", some t.form), ("target", some target.form)])
  | .search t kind range => ("sample_size", .object [("candidates", some (kind.form t range)),
      ("claim", some (.str (if range.minimal then "smallest_in_range" else "sufficient"))),
      ("target", some target.form)])
  | .admissible t range => ("sample_size", .object [("candidates", some (SearchKind.arms.form t range)),
      ("claim", some (.str "admissible_range")), ("target", some target.form)])
  | .globalAdmissible t s => ("sample_size", .object [
      ("candidates", some (.object [("allocation", some (.str (allocationString s.ratio))),
        ("analysis", some t.form), ("classification_limit", some (.nat s.limit))])),
      ("claim", some (.str "global_admissible_range")), ("target", some target.form)])
  | .stageSearch reference maxTotal criterion => ("sample_size", .object [
      ("candidates", some (.object [("criterion", some (.str criterion)),
        ("design", some (.str "two_stage_threshold")), ("max_total", some (.nat maxTotal)),
        ("null_rate", some (.prob reference))])),
      ("claim", some (.str "sufficient")), ("target", some target.form)])

def Request.form (request : Request) : Form :=
  let (kind, subject) : String × Form := match request with
    | .typeI t => ("typeI", t.form)
    | .familywise t => ("familywise", t.form)
    | .result _ t observed _ => ("result", .object (("analysis", some t.form) :: observed.fields))
    | .checkedResult _ t d => ("result", d.subject t.form)
    | .interval _ d => ("interval", d.form)
    | .planned _ q target _ => q.form target
  .object [("kind", some (.str kind)), ("subject", some subject),
    ("subject_name", some (.str request.name))]

def Request.reported : Request → Option Form
  | .result _ _ _ found => some (.object [("p_value", some (.prob found.pValue)),
      ("reject_null", some (.bool found.reject))])
  | .checkedResult _ _ d => some d.reported
  | .interval _ d => some d.reported
  | .planned _ _ _ selected => selected.map PlanSelection.form
  | _ => none

/-- The type of the binding that declares a test. -/
def Test.binding : Test → String
  | .method _ id _ => id.method.binding
  | .member t => t.binding
  | .assumed .. => "CitedAnalysisIR"
  | .associated .. => "CitedAssociationIR"
  | .bonferroni _ _ _ (some _) => "FamilyIR"
  | .looks .. => "SequentialIR"
  | .procedure _ rule .. =>
    match rule.question with
    | .looks => "SequentialIR"
    | .family => "ComposedFamilyIR"
  | _ => "ComposedFamilyIR"

mutual
/-- The rejection thresholds of the tests with a margin, each with its test's name. -/
def Test.thresholds : Test → List Form
  | .method name id d =>
    match id.method.thresholds d with
    | some thresholds =>
      [.object [("name", some (.str name)), ("thresholds", some (.arr (thresholds.map .nat)))]]
    | none => []
  | .member t => Test.thresholds t
  | .bonferroni _ members .. | .looks _ members .. | .procedure _ _ members ..
  | .sequence _ members .. => Test.allThresholds members
  | _ => []
termination_by structural t => t

def Test.allThresholds : List Test → List Form
  | [] => []
  | t :: ts => t.thresholds ++ Test.allThresholds ts
termination_by structural ts => ts
end

def Test.declaration (t : Test) : Form :=
  .object [("name", some (.str t.name)), ("type", some (.str t.binding)), ("value", some t.form)]

/-- The claims and reported outputs of the `verify` requests, in order, and the declarations. -/
def Program.form (program : Program) : Form :=
  let outputs := program.requests.map Request.reported
  let thresholds := Test.allThresholds program.declarations ++
    Test.allThresholds (program.requests.filterMap Request.test)
  .object [("claims", some (.arr (program.requests.map Request.form))),
    ("declarations", some (.arr (program.declarations.map Test.declaration))),
    ("rejection_thresholds", if thresholds.isEmpty then none else some (.arr thresholds)),
    ("reported", if outputs.any Option.isSome then some (.arr (outputs.map (·.getD .null)))
      else none)]

/-- The printed form, or `null` when an object's keys are out of order, which no canonical
program matches. -/
def Program.encode (program : Program) : Json :=
  program.form.json?.getD .null

end StatClaim.Semantics
