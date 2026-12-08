module

public import StatClaim.Spec.Form

/-!
Lemmas about the canonical form of program data: rationals, probabilities, models,
designs, nulls and studies print differently when they differ, and objects with the
same keys are equal only when their entries are. Each method's proof that its form
determines its data (`Method.form_injective`) uses them, with the tactics
`same_object` and `separate`.

Not trusted: Lean checks these proofs.
-/

@[expose] public section

set_option autoImplicit false

namespace StatClaim.Semantics

/-! ## Printing rationals -/

theorem digits_isDigit (n : ℕ) : ∀ c ∈ Nat.toDigits 10 n, c.isDigit = true :=
  fun _ h => Nat.isDigit_of_mem_toDigits (by decide) (by decide) h

theorem digits_inj {a b : ℕ} (h : Nat.toDigits 10 a = Nat.toDigits 10 b) : a = b := by
  have := congrArg (fun l => Nat.ofDigitChars 10 l 0) h
  simpa [Nat.ofDigitChars_toDigits] using this

/-- An integer's characters: a minus sign when negative, then its digits. -/
def intChars (z : ℤ) : List Char :=
  (if z < 0 then ['-'] else []) ++ Nat.toDigits 10 z.natAbs

theorem repr_int_toList (z : ℤ) : z.repr.toList = intChars z := by
  rw [Int.repr_eq_ite]
  unfold intChars
  by_cases h : 0 ≤ z
  · have h' : ¬ z < 0 := by omega
    have e : z.toNat = z.natAbs := by omega
    simp [h, h', e]
  · have h' : z < 0 := by omega
    have e : (-z).toNat = z.natAbs := by omega
    simp [h, h', e, String.toList_append]

theorem intChars_no_slash (z : ℤ) : '/' ∉ intChars z := by
  intro h
  simp only [intChars, List.mem_append] at h
  rcases h with h | h
  · split_ifs at h <;> simp_all
  · have := digits_isDigit _ _ h; revert this; decide

theorem intChars_inj {a b : ℤ} (h : intChars a = intChars b) : a = b := by
  have sign : ∀ z : ℤ, (intChars z).head? = some '-' ↔ z < 0 := by
    intro z
    unfold intChars
    split_ifs with neg
    · simp [neg]
    · simp only [List.nil_append, neg, iff_false]
      intro head
      have := digits_isDigit z.natAbs '-' (List.mem_of_head? head)
      revert this; decide
  have signs : a < 0 ↔ b < 0 := by rw [← sign, ← sign, h]
  unfold intChars at h
  have abs : a.natAbs = b.natAbs := by
    apply digits_inj
    split_ifs at h <;> simp_all
  omega

theorem takeWhile_intChars (z : ℤ) (rest : List Char) (h : ∀ c ∈ rest.head?, c = '/') :
    (intChars z ++ rest).takeWhile (· ≠ '/') = intChars z := by
  rw [List.takeWhile_append_of_pos]
  · cases rest with
    | nil => simp
    | cons c rest => simp_all
  · intro c mem
    have := intChars_no_slash z
    simp only [ne_eq, decide_eq_true_eq]
    rintro rfl
    exact this mem

/-- Rationals print as different strings. -/
theorem ratString_injective : Function.Injective ratString := by
  intro a b h
  have chars := congrArg String.toList h
  have parts : ∀ q : ℚ, (ratString q).toList =
      intChars q.num ++ (if q.den = 1 then [] else '/' :: Nat.toDigits 10 q.den) := by
    intro q
    unfold ratString
    split_ifs <;> simp [String.toList_append, repr_int_toList]
  rw [parts, parts] at chars
  have nums : a.num = b.num := by
    apply intChars_inj
    have := congrArg (List.takeWhile (· ≠ '/')) chars
    rwa [takeWhile_intChars, takeWhile_intChars] at this <;> split_ifs <;> simp
  rw [nums] at chars
  have rest := List.append_cancel_left chars
  have dens : a.den = b.den := by
    by_cases h₁ : a.den = 1 <;> by_cases h₂ : b.den = 1 <;>
      simp only [h₁, h₂, ite_true, ite_false] at rest
    · omega
    · simp at rest
    · simp at rest
    · exact digits_inj (List.cons.inj rest).2
  exact Rat.ext nums dens

theorem allocationString_injective {a b : ℕ} (h : allocationString a = allocationString b) :
    a = b := by
  unfold allocationString at h
  split_ifs at h with ha hb hb
  · omega
  · have := congrArg String.toList h; simp [String.toList_append] at this
  · have := congrArg String.toList h; simp [String.toList_append] at this
  · have := congrArg String.toList h
    simp [String.toList_append] at this
    exact digits_inj this

/-! ## Values -/

theorem ProbabilityFraction.ext_value {p q : ProbabilityFraction} (h : p.value = q.value) :
    p = q := by
  obtain ⟨pn, pd, _, hp, rp⟩ := p
  obtain ⟨qn, qd, _, hq, rq⟩ := q
  have := Rat.div_int_inj (a := pn) (b := pd) (c := qn) (d := qd) (by exact_mod_cast hp)
    (by exact_mod_cast hq) (by simpa using rp) (by simpa using rq)
    (by simp only [ProbabilityFraction.value] at h; push_cast; exact h)
  simp only [Nat.cast_inj] at this
  obtain ⟨rfl, rfl⟩ := this
  rfl

theorem SignificanceLevel.ext_value {a b : SignificanceLevel} (h : a.value = b.value) : a = b := by
  cases a; cases b; simp_all

theorem FixedSampleDesign.ext_sizes {a b : FixedSampleDesign} (h₁ : a.nControl = b.nControl)
    (h₂ : a.nTreatment = b.nTreatment) : a = b := by
  cases a; cases b; simp_all

@[simp] theorem Form.rat_inj {a b : ℚ} : Form.rat a = Form.rat b ↔ a = b :=
  ⟨fun h => ratString_injective (Form.str.inj h), (· ▸ rfl)⟩

@[simp] theorem Form.prob_inj {a b : ProbabilityFraction} : Form.prob a = Form.prob b ↔ a = b :=
  ⟨fun h => ProbabilityFraction.ext_value (Form.rat_inj.1 h), (· ▸ rfl)⟩

@[simp] theorem Form.level_inj {a b : SignificanceLevel} : Form.level a = Form.level b ↔ a = b :=
  ⟨fun h => SignificanceLevel.ext_value (Form.rat_inj.1 h), (· ▸ rfl)⟩

theorem option_map_inj {α : Type} {f : α → Form} (hf : ∀ a b, f a = f b → a = b)
    {a b : Option α} : a.map f = b.map f ↔ a = b :=
  (Option.map_injective (fun a b h => hf a b h)).eq_iff

theorem list_map_inj {α : Type} {f : α → Form} (hf : ∀ a b, f a = f b → a = b)
    {a b : List α} : a.map f = b.map f ↔ a = b :=
  (List.map_injective_iff.2 (fun a b h => hf a b h)).eq_iff

@[simp] theorem map_str {a b : Option String} : a.map Form.str = b.map Form.str ↔ a = b :=
  option_map_inj fun _ _ h => Form.str.inj h

@[simp] theorem map_nat {a b : Option ℕ} : a.map Form.nat = b.map Form.nat ↔ a = b :=
  option_map_inj fun _ _ h => Form.nat.inj h

@[simp] theorem map_rat {a b : Option ℚ} : a.map Form.rat = b.map Form.rat ↔ a = b :=
  option_map_inj fun _ _ h => Form.rat_inj.1 h

@[simp] theorem map_prob {a b : Option ProbabilityFraction} :
    a.map Form.prob = b.map Form.prob ↔ a = b :=
  option_map_inj fun _ _ h => Form.prob_inj.1 h

@[simp] theorem list_str {a b : List String} : a.map Form.str = b.map Form.str ↔ a = b :=
  list_map_inj fun _ _ h => Form.str.inj h

@[simp] theorem list_nat {a b : List ℕ} : a.map Form.nat = b.map Form.nat ↔ a = b :=
  list_map_inj fun _ _ h => Form.nat.inj h

@[simp] theorem list_rat {a b : List ℚ} : a.map Form.rat = b.map Form.rat ↔ a = b :=
  list_map_inj fun _ _ h => Form.rat_inj.1 h

@[simp] theorem list_rows {a b : List (List ℚ)} :
    a.map (fun row => Form.arr (row.map .rat)) = b.map (fun row => Form.arr (row.map .rat)) ↔
      a = b :=
  list_map_inj fun _ _ h => list_rat.1 (Form.arr.inj h)

/-! ## Objects -/

/-- The first value an object's entries give a key. -/
def firstSome (key : String) : List (String × Option Form) → Option Form
  | [] => none
  | (k, v) :: rest => if k = key then v.or (firstSome key rest) else firstSome key rest

def findField (key : String) : List (String × Form) → Option Form
  | [] => none
  | (k, v) :: rest => if k = key then some v else findField key rest

/-- The value an object gives a key. -/
def Form.get (key : String) : Form → Option Form
  | .obj fields => findField key fields
  | _ => none

@[simp] theorem get_object (key : String) (e : List (String × Option Form)) :
    (Form.object e).get key = firstSome key e := by
  induction e with
  | nil => rfl
  | cons head rest ih =>
    obtain ⟨k, v⟩ := head
    cases v <;> simp_all [Form.object, Form.get, firstSome, findField]

@[simp] theorem firstSome_nil (key : String) : firstSome key [] = none := rfl

@[simp] theorem firstSome_cons (key k : String) (v : Option Form) (rest) :
    firstSome key ((k, v) :: rest) =
      if k = key then v.or (firstSome key rest) else firstSome key rest := rfl

/-- Equal objects with the same keys, in an order without repeats, have equal entries. -/
theorem object_inj {e₁ e₂ : List (String × Option Form)}
    (keys : e₁.map Prod.fst = e₂.map Prod.fst) (nodup : (e₁.map Prod.fst).Nodup)
    (h : Form.object e₁ = Form.object e₂) : e₁.map Prod.snd = e₂.map Prod.snd := by
  induction e₁ generalizing e₂ with
  | nil => cases e₂ <;> simp_all
  | cons head rest ih =>
    obtain ⟨k, v⟩ := head
    cases e₂ with
    | nil => simp at keys
    | cons head₂ rest₂ =>
      obtain ⟨k₂, w⟩ := head₂
      simp only [List.map_cons, List.cons.injEq] at keys nodup ⊢
      obtain ⟨rfl, keys⟩ := keys
      simp only [List.nodup_cons] at nodup
      have absent : ∀ (l : List (String × Option Form)) (x : Form),
          l.map Prod.fst = rest.map Prod.fst →
          (k, x) ∉ l.filterMap (fun (key, value) => value.map (key, ·)) := by
        intro l x same mem
        simp only [List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq] at mem
        obtain ⟨⟨k', v'⟩, mem', _, _, rfl, rfl⟩ := mem
        exact nodup.1 (same ▸ List.mem_map_of_mem (f := Prod.fst) mem')
      cases v <;> cases w <;>
        simp only [Form.object, List.filterMap_cons, Option.map_none, Option.map_some,
          Form.obj.injEq, List.cons.injEq, Prod.mk.injEq, true_and] at h ⊢
      · exact ih keys nodup.2 (by simpa [Form.object] using h)
      · exact absurd (h ▸ List.mem_cons_self) (absent _ _ rfl)
      · exact absurd (h ▸ List.mem_cons_self) (absent _ _ keys.symm)
      · exact ⟨congrArg some h.1, ih keys nodup.2 (by simpa [Form.object] using h.2)⟩

/-- Equal objects written with the same literal keys: their entries, as equations. -/
syntax "same_object " ident " as " ident : tactic
macro_rules
  | `(tactic| same_object $h as $entries) => `(tactic| (
      have $entries:ident := object_inj (h := $h) (keys := ?keys) (nodup := ?nodup)
      case keys => rfl
      case nodup => simp only [List.map_cons, List.map_nil]; decide
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true,
        Option.some.injEq] at $entries:ident))

/-- Two objects that give a key different values. -/
syntax "separate " ident " [" str,* "]" : tactic
macro_rules
  | `(tactic| separate $h [$keys,*]) => do
    let tactics ← keys.getElems.mapM fun key =>
      `(tactic| (have seen := congrArg (Form.get $key) $h; simp at seen; done))
    `(tactic| first $[| $tactics:tactic]*)

/-! ## Records -/

theorem Generated.OutcomeKind.constructor_inj {a b : Generated.OutcomeKind}
    (h : a.constructor = b.constructor) : a = b := by
  cases a <;> cases b <;> simp_all [Generated.OutcomeKind.constructor]

theorem Generated.NullKey.key_inj {a b : Generated.NullKey} (h : a.key = b.key) : a = b := by
  cases a <;> cases b <;> simp_all [Generated.NullKey.key]

theorem Generated.ObservationalDesign.key_inj {a b : Generated.ObservationalDesign}
    (h : a.key = b.key) : a = b := by
  cases a <;> cases b <;> simp_all [Generated.ObservationalDesign.key]

theorem Generated.Scale.key_inj {a b : Generated.Scale} (h : a.key = b.key) : a = b := by
  cases a <;> cases b <;> simp_all [Generated.Scale.key]

theorem Generated.Survey.key_inj {a b : Generated.Survey} (h : a.key = b.key) : a = b := by
  cases a <;> cases b <;> simp_all [Generated.Survey.key]

@[simp] theorem strata_inj {a b : List (ℕ × ℕ)} :
    a.map (fun x => Form.arr [.nat x.1, .nat x.2]) =
      b.map (fun x => Form.arr [.nat x.1, .nat x.2]) ↔ a = b :=
  (List.map_injective_iff.2 (fun x y h => by
    simp only [Form.arr.injEq, List.cons.injEq, Form.nat.injEq, and_true] at h
    exact Prod.ext h.1 h.2)).eq_iff

theorem pairs_inj {a b : Option (ℕ × ℕ)}
    (h₁ : a.map (fun x => Form.nat x.1) = b.map (fun x => Form.nat x.1))
    (h₂ : a.map (fun x => Form.nat x.2) = b.map (fun x => Form.nat x.2)) : a = b := by
  cases a <;> cases b <;> simp_all [Prod.ext_iff]

@[simp] theorem Model.form_inj {a b : Model} : a.form = b.form ↔ a = b := by
  refine ⟨fun h => ?_, (· ▸ rfl)⟩
  unfold Model.form at h
  same_object h as entries
  obtain ⟨o, ⟨c, t, _, _⟩, cl, r, st, bs, p, be, m, n⟩ := a
  obtain ⟨o', ⟨c', t', _, _⟩, cl', r', st', bs', p', be', m', n'⟩ := b
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := entries
  simp only [map_str, map_nat, Form.str.injEq, Form.nat.injEq] at *
  have := Generated.OutcomeKind.constructor_inj h6
  have := pairs_inj h3 h4
  have : st = st' := by
    by_cases e : st = [] <;> by_cases e' : st' = [] <;>
      simp_all [List.isEmpty_iff]
  subst_vars
  rfl

@[simp] theorem Study.form_inj {a b : Study} : a.form = b.form ↔ a = b := by
  refine ⟨fun h => ?_, (· ▸ rfl)⟩
  unfold Study.form at h
  same_object h as entries
  obtain ⟨d, n, ca, co, e, u, p, x, o, xs, os, s, cl⟩ := a
  obtain ⟨d', n', ca', co', e', u', p', x', o', xs', os', s', cl'⟩ := b
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := entries
  simp only [map_nat, Form.str.injEq] at *
  have := Generated.ObservationalDesign.key_inj h11
  have : xs = xs' := by
    cases xs <;> cases xs' <;> simp_all [Generated.Scale.key]
  have : os = os' := by
    cases os <;> cases os' <;> simp_all [Generated.Scale.key]
  have : s = s' := by
    cases s <;> cases s' <;> simp_all [Generated.Survey.key]
  subst_vars
  rfl

@[simp] theorem Stopping.form_inj {a b : Stopping} : a.form = b.form ↔ a = b := by
  cases a <;> cases b <;> simp [Stopping.form]

@[simp] theorem Design.form_inj {a b : Design} : a.form = b.form ↔ a = b := by
  refine ⟨fun h => ?_, (· ▸ rfl)⟩
  unfold Design.form at h
  same_object h as entries
  cases a; cases b
  simp_all

@[simp] theorem StudyDesign.form_inj {a b : StudyDesign} : a.form = b.form ↔ a = b := by
  refine ⟨fun h => ?_, (· ▸ rfl)⟩
  unfold StudyDesign.form at h
  same_object h as entries
  cases a; cases b
  simp_all

@[simp] theorem StudyNull.form_inj {a b : StudyNull} : a.form = b.form ↔ a = b := by
  refine ⟨fun h => ?_, (· ▸ rfl)⟩
  unfold StudyNull.form at h
  same_object h as entries
  cases a; cases b
  simp_all

@[simp] theorem Null.form_inj {a b : Null} : a.form = b.form ↔ a = b := by
  refine ⟨fun h => ?_, (· ▸ rfl)⟩
  unfold Null.form at h
  same_object h as entries
  obtain ⟨k, m, v⟩ := a
  obtain ⟨k', m', v'⟩ := b
  simp only [Model.form_inj, Form.str.injEq, map_rat] at entries
  obtain ⟨rfl, hk, rfl⟩ := entries
  rw [Generated.NullKey.key_inj hk]

@[simp] theorem scopeForm_inj {a b : Interface.Scope} : scopeForm a = scopeForm b ↔ a = b := by
  cases a <;> cases b <;> simp [scopeForm]

@[simp] theorem Stages.form_inj {a b : Stages} : a.form = b.form ↔ a = b := by
  refine ⟨fun h => ?_, (· ▸ rfl)⟩
  unfold Stages.form at h
  same_object h as entries
  cases a; cases b
  simp_all

@[simp] theorem StageRule.form_inj {a b : StageRule} : a.form = b.form ↔ a = b := by
  refine ⟨fun h => ?_, (· ▸ rfl)⟩
  cases a <;> cases b <;> simp only [StageRule.form] at h
  · same_object h as entries; simp_all
  · separate h ["kind"]
  · separate h ["kind"]
  · same_object h as entries; simp_all

@[simp] theorem oneArmForm_inj {a b : ℕ} : oneArmForm a = oneArmForm b ↔ a = b := by
  refine ⟨fun h => ?_, (· ▸ rfl)⟩
  unfold oneArmForm at h
  same_object h as entries
  simp_all

/-- The text a form gives a key. -/
def Form.text (key : String) (f : Form) : Option String :=
  match f.get key with
  | some (.str s) => some s
  | _ => none

end StatClaim.Semantics
