import SungmaCheck.Finite
import SungmaCheck.Guarantees

/-!
# The reference evaluator

An evaluator that follows `docs/check-assume-guarantee.md` step by step, to compare
others with, and the proofs that its calls meet the guarantees. It follows the
subjectsets the question's leads to, judging which stored facts count, then takes
the document's bounds over them.
-/

namespace SungmaCheck

/-- What one read gave. -/
inductive Read (α : Type) where
  | ok (value : α)
  | failed
  | bad

/-- What reading each subjectset at `R` gives, whether or not it is read: its
relation's rewrite and epoch, and the subjects stored under it, each with the
revision its fact was written at. -/
structure Store where
  rule : Subjectset → Read (Option (Rewrite × Nat))
  facts : Subjectset → Read (List (Subject × Nat))

def Read.known {α : Type} : Read α → Option α
  | .ok value => some value
  | _ => none

def Read.isFailed {α : Type} : Read α → Bool
  | .failed => true
  | _ => false

def Read.isBad {α : Type} : Read α → Bool
  | .bad => true
  | _ => false

def Subject.asSet : Subject → Option Subjectset
  | .set m => some m
  | _ => none

/-- The relations a fact under `n` refers to, each named by a subjectset of it. -/
def refersTo (n : Subjectset) (s : Subject) : List Subjectset := n :: s.asSet.toList

/-- The epoch test on one relation, for a fact written at `w`. `none` when the
relation couldn't be read. -/
def Store.passes (St : Store) (w : Nat) (r : Subjectset) : Option Bool :=
  (St.rule r).known.map fun a => a.any fun x => decide (x.2 ≤ w)

def Store.counts (St : Store) (n : Subjectset) (f : Subject × Nat) : Bool :=
  (refersTo n f.1).all fun r => St.passes f.2 r == some true

def Store.mayCount (St : Store) (n : Subjectset) (f : Subject × Nat) : Bool :=
  (refersTo n f.1).all fun r => St.passes f.2 r != some false

/-- The answers judged, `none` being one left unknown. `facts` leaves out the
orphaned ones, `unjudged` says which of the rest aren't known to count, and
`named` holds every subjectset stored, whose relation is read to judge. -/
structure Answers where
  rule : Subjectset → Option (Option Rewrite)
  facts : Subjectset → Option (List Subject)
  unjudged : Subjectset → Subject → Bool
  named : Subjectset → List Subjectset

def Store.answers (St : Store) : Answers where
  rule n := (St.rule n).known.map (·.map Prod.fst)
  facts n := (St.facts n).known.map fun l => (l.filter (St.mayCount n)).map Prod.fst
  unjudged n s :=
    let l := (St.facts n).known.getD []
    (l.filter (St.mayCount n)).any (·.1 == s) && !l.any fun f => f.1 == s && St.counts n f
  named n := ((St.facts n).known.getD []).filterMap (·.1.asSet)

def Answers.reads (A : Answers) : Reads :=
  ⟨A.rule, fun n => (A.facts n).map fun l s => s ∈ l, fun n s => A.unjudged n s = true⟩

/-- `n`'s rule, when the answer is known and there is one. -/
def Answers.rewrite (A : Answers) (n : Subjectset) : Option Rewrite := (A.rule n).join

/-- `A` with nothing behind an unknown answer or an unjudged fact. -/
def Answers.least (A : Answers) : Answers :=
  ⟨fun n => some (A.rewrite n),
    fun n => some (((A.facts n).getD []).filter (!A.unjudged n ·)), fun _ _ => false, A.named⟩

/-- `A` with only the facts in `g`. -/
def Answers.only (A : Answers) (g : List (Subjectset × Subject)) : Answers :=
  ⟨A.rule, fun n => (A.facts n).map (·.filter fun x => g.contains (n, x)), A.unjudged, A.named⟩

/-- A rewrite and everything inside it. -/
def Rewrite.parts : Rewrite → List Rewrite
  | .union a b => .union a b :: (a.parts ++ b.parts)
  | .inter a b => .inter a b :: (a.parts ++ b.parts)
  | .excl a b => .excl a b :: (a.parts ++ b.parts)
  | e => [e]

namespace Evaluator

open Guarantees Snapshot

/-! ## Following subjectsets -/

/-- The subjectsets one part of `m`'s rule leads to, by what was read. -/
def leads (A : Answers) (m : Subjectset) : Rewrite → List Subjectset
  | .this => ((A.facts m).getD []).filterMap Subject.asSet
  | .computed q => [⟨m.object, q⟩]
  | .via t q =>
    if A.rule ⟨m.object, t⟩ = some none then []
    else (((A.facts ⟨m.object, t⟩).getD []).filterMap Subject.names).map (⟨·, q⟩)
  | _ => []

def children (A : Answers) (m : Subjectset) : List Subjectset :=
  (A.rewrite m).toList.flatMap fun e => e.parts.flatMap (leads A m)

/-- The question's subjectset, and those led to by the ones in `V`. -/
def needed (A : Answers) (n : Subjectset) (V : List Subjectset) : List Subjectset :=
  n :: V.flatMap (children A)

/-- One that is needed and not yet followed. -/
def next (A : Answers) (n : Subjectset) (V : List Subjectset) : Option Subjectset :=
  (needed A n V).find? (!V.contains ·)

/-- Follows one subjectset at a time, never one twice. The flag says that one
more was needed with `limit` already followed. -/
def explore (A : Answers) (n : Subjectset) :
    Nat → List Subjectset → List Subjectset × Bool
  | 0, V => (V, (next A n V).isSome)
  | limit + 1, V =>
    match next A n V with
    | none => (V, false)
    | some m => explore A n limit (m :: V)

/-- The subjectsets read for their facts alone, as `parent` is by
`(parent, viewer)`. -/
def sources (A : Answers) (V : List Subjectset) : List Subjectset :=
  V.flatMap fun m => (A.rewrite m).toList.flatMap fun e => e.parts.filterMap fun
    | .via t _ => some ⟨m.object, t⟩
    | _ => none

/-- Facts are read where a followed rule has `this`, and under `t` in `(t, q)`
unless `t` has no rule. -/
def factReads (A : Answers) (V : List Subjectset) : List Subjectset :=
  V.filter (fun m => (A.rewrite m).any (·.parts.contains .this)) ++
    (sources A V).filter (A.rule · != some none)

def judgeReads (A : Answers) (V : List Subjectset) : List Subjectset :=
  (factReads A V).flatMap A.named

def ruleReads (A : Answers) (V : List Subjectset) : List Subjectset :=
  V ++ sources A V ++ judgeReads A V

/-! ## The bounds -/

section
variable {α : Type} [BEq α]

/-- Applies `next` until it changes nothing. -/
def iterate (next : List α → List α) : Nat → List α → List α
  | 0, H => H
  | k + 1, H =>
    let H' := next H
    if H' == H then H else iterate next k H'

/-- The least set of `U` that `step` keeps, when it is monotone. -/
def least (U : List α) (step : List α → α → Bool) : List α :=
  iterate (fun H => U.filter (step H)) (U.length + 1) []

end

abbrev Pair := Subjectset × Rewrite

/-- The rules of the followed subjectsets, with their parts. -/
def table (A : Answers) (V : List Subjectset) : List Pair :=
  V.flatMap fun m => (A.rewrite m).toList.flatMap fun e => e.parts.map (m, ·)

section
variable (A : Answers) (s : Subject) (high : Bool)

/-- Whether `s` is in `m`, by the pairs in `H`. An unknown rule puts it in for an
upper bound and not for a lower one. -/
def closureHas (H : List Pair) (m : Subjectset) : Bool :=
  match A.rule m with
  | none => high
  | some none => false
  | some (some e) => H.contains (m, e)

/-- Whether a fact under `m` passes `f`, unknown and unjudged facts counting as
above. -/
def anyFact (m : Subjectset) (f : Subject → Bool) : Bool :=
  match A.facts m with
  | none => high
  | some l => l.any fun u => (high || !A.unjudged m u) && f u

/-- One row of the document's table, with `H` for what is in so far and the
excluded side of a `!` read from `X`. -/
def row (X H : List Pair) : Pair → Bool
  | (n, .this) =>
    anyFact A high n fun u => u == s || u.asSet.any (closureHas A high H)
  | (n, .computed q) => closureHas A high H ⟨n.object, q⟩
  | (n, .via t q) =>
    (match A.rule ⟨n.object, t⟩ with | none => high | some r => r.isSome) &&
      anyFact A high ⟨n.object, t⟩ fun u => u.names.any fun p => closureHas A high H ⟨p, q⟩
  | (n, .union a b) => H.contains (n, a) || H.contains (n, b)
  | (n, .inter a b) => H.contains (n, a) && H.contains (n, b)
  | (n, .excl a b) => H.contains (n, a) && !X.contains (n, b)

/-- Γ: the smallest sets that satisfy the table under the guess `X`. -/
def bound (U X : List Pair) : List Pair := least U (row A s high X)

/-- The last lower bounds, guessing again from each until neither changes. -/
def lowers (U : List Pair) : List Pair :=
  iterate (fun L =>
    let lower := bound A s false U (bound A s true U L)
    U.filter lower.contains) (U.length + 1) []

def uppers (U : List Pair) : List Pair := bound A s true U (lowers A s U)

end

/-! ## Grounds -/

abbrev FactList := List (Subjectset × Subject)

/-- The facts the reads returned that count. -/
def returned (A : Answers) (V : List Subjectset) : FactList :=
  ((factReads A V).flatMap fun m =>
    if (A.rewrite m).isSome then
      (((A.facts m).getD []).filter (!A.unjudged m ·)).map (m, ·)
    else []).eraseDups

/-- Whether the facts `g` alone put `s` in `n`, excluded sides read from the
upper bounds `H`. -/
def derives (A : Answers) (s : Subject) (U H : List Pair) (n : Subjectset) (g : FactList) : Bool :=
  closureHas A false (bound (A.only g) s false U H) n

/-- Leaves out, one at a time, each fact that `s` can be derived without. -/
def prune (keeps : FactList → Bool) (g : FactList) : FactList :=
  g.foldl (fun kept f =>
    let fewer := kept.filter (· != f)
    if keeps fewer then fewer else kept) g

/-! ## The evaluator -/

structure Outcome where
  result : Result
  /-- For the event of a member verdict. -/
  grounds : FactList
  /-- The subjectsets followed. -/
  followed : List Subjectset
  limited : Bool

def anyFailed (St : Store) (V : List Subjectset) : Bool :=
  (ruleReads St.answers V).any (fun n => (St.rule n).isFailed) ||
    (factReads St.answers V).any (fun n => (St.facts n).isFailed)

def anyBad (St : Store) (V : List Subjectset) : Bool :=
  (ruleReads St.answers V).any (fun n => (St.rule n).isBad) ||
    (factReads St.answers V).any (fun n => (St.facts n).isBad)

def ahead (q : Question) (R : Nat) : Bool := q.floor.any (R < ·)

/-- The subjectsets to follow, none for a floor ahead of `R`. -/
def search (St : Store) (limit : Nat) (q : Question) (R : Nat) : List Subjectset × Bool :=
  if ahead q R then ([], false) else explore St.answers q.set limit []

/-- The result of `q` at the revision `R`, given that the event can be
recorded. -/
def evaluate (St : Store) (limit : Nat) (q : Question) (R : Nat) : Outcome :=
  let A := St.answers
  let (V, limited) := search St limit q R
  let error : Outcome := ⟨.error (anyFailed St V), [], V, limited⟩
  if ahead q R then ⟨.error true, [], V, limited⟩
  else if limited then error
  else
    let U := table A V
    let L := lowers A q.subject U
    let H := bound A q.subject true U L
    if closureHas A false L q.set then
      let g := prune (derives A q.subject U H q.set) (returned A V)
      ⟨.member R, g, V, limited⟩
    else if !closureHas A true H q.set then ⟨.notMember R, [], V, limited⟩
    else error

/-! ## Proofs: the fixpoints -/

section
variable {α : Type} [BEq α] [LawfulBEq α] {U : List α} {step : List α → α → Bool}

def Monotone (step : List α → α → Bool) : Prop :=
  ∀ H K, (∀ x ∈ H, x ∈ K) → ∀ a, step H a = true → step K a = true

omit [LawfulBEq α] in
theorem iterate_le (mono : Monotone step) (K : List α)
    (closed : ∀ a ∈ U, step K a = true → a ∈ K) (k : Nat) (H : List α) (le : ∀ x ∈ H, x ∈ K) :
    ∀ x ∈ iterate (fun H => U.filter (step H)) k H, x ∈ K := by
  induction k generalizing H with
  | zero => exact le
  | succ k ih =>
    unfold iterate
    dsimp only
    split
    · exact le
    · refine ih _ fun x hx => ?_
      obtain ⟨hu, hs⟩ := List.mem_filter.1 hx
      exact closed x hu (mono _ _ le _ hs)

omit [LawfulBEq α] in
theorem least_le (mono : Monotone step) (K : List α)
    (closed : ∀ a ∈ U, step K a = true → a ∈ K) : ∀ x ∈ least U step, x ∈ K :=
  iterate_le mono K closed _ _ (by simp)

theorem iterate_fixed (mono : Monotone step) (k : Nat) (H : List α)
    (kept : H = U.filter (H.contains ·)) (rising : ∀ a ∈ H, step H a = true)
    (fuel : U.length < H.length + k) (a : α) :
    let out := iterate (fun H => U.filter (step H)) k H
    a ∈ out ↔ a ∈ U ∧ step out a = true := by
  induction k generalizing H with
  | zero =>
    have : H.length ≤ U.length := by
      rw [kept]
      exact List.length_filter_le _ _
    omega
  | succ k ih =>
    have below : ∀ a ∈ H, a ∈ U := fun a h => (List.mem_filter.1 (kept ▸ h)).1
    unfold iterate
    dsimp only
    split
    next same =>
      rw [← List.mem_filter, eq_of_beq same]
    next differs =>
      have grows : ∀ a ∈ H, a ∈ U.filter (step H) := fun a h =>
        List.mem_filter.2 ⟨below a h, rising a h⟩
      have again : H = (U.filter (step H)).filter (H.contains ·) := by
        refine kept.trans ?_
        rw [List.filter_filter]
        refine List.filter_congr fun a _ => ?_
        cases h : H.contains a with
        | false => rfl
        | true => simp [rising a (List.contains_iff_mem.1 h)]
      have sub : H.Sublist (U.filter (step H)) := by
        have h : (List.filter (H.contains ·) (U.filter (step H))).Sublist (U.filter (step H)) :=
          List.filter_sublist
        rwa [← again] at h
      have longer : H.length < (U.filter (step H)).length :=
        Nat.lt_of_le_of_ne sub.length_le fun eq =>
          differs (beq_iff_eq.2 (sub.eq_of_length eq).symm)
      refine ih _ ?_ (fun a h => mono _ _ grows _ (List.mem_filter.1 h).2) (by omega)
      refine List.filter_congr fun a ha => ?_
      rw [Bool.eq_iff_iff, List.contains_iff_mem, List.mem_filter]
      simp [ha]

theorem mem_least (mono : Monotone step) (a : α) :
    a ∈ least U step ↔ a ∈ U ∧ step (least U step) a = true :=
  iterate_fixed mono _ _ (by simp) (by simp) (by simp) a

end

section
variable {A : Answers} {s : Subject} {high : Bool}

theorem closureHas_mono {H K : List Pair} (le : ∀ x ∈ H, x ∈ K) {m : Subjectset}
    (h : closureHas A high H m = true) : closureHas A high K m = true := by
  unfold closureHas at *
  split <;> simp_all

theorem anyFact_mono {m : Subjectset} {f g : Subject → Bool} (le : ∀ u, f u = true → g u = true)
    (h : anyFact A high m f = true) : anyFact A high m g = true := by
  unfold anyFact at *
  split
  · simp_all
  · next known =>
    rw [known] at h
    obtain ⟨u, hu, hf⟩ := List.any_eq_true.1 h
    rw [Bool.and_eq_true] at hf
    exact List.any_eq_true.2 ⟨u, hu, Bool.and_eq_true_iff.2 ⟨hf.1, le u hf.2⟩⟩

theorem row_mono {X Y H K : List Pair} (guess : ∀ x ∈ Y, x ∈ X) (le : ∀ x ∈ H, x ∈ K)
    (a : Pair) (h : row A s high X H a = true) : row A s high Y K a = true := by
  obtain ⟨n, e⟩ := a
  cases e with
  | this =>
    refine anyFact_mono (fun u h => ?_) h
    simp only [Bool.or_eq_true] at h ⊢
    refine h.imp id fun h => ?_
    cases hu : u.asSet with
    | none => simp [hu] at h
    | some m =>
      rw [hu] at h
      exact closureHas_mono le h
  | computed q => exact closureHas_mono le h
  | via t q =>
    simp only [row, Bool.and_eq_true] at h ⊢
    refine ⟨h.1, anyFact_mono (fun u h => ?_) h.2⟩
    cases hu : u.names with
    | none => simp [hu] at h
    | some p =>
      rw [hu] at h
      exact closureHas_mono le h
  | union a b => simp only [row, Bool.or_eq_true, List.contains_iff_mem] at h ⊢; grind
  | inter a b => simp only [row, Bool.and_eq_true, List.contains_iff_mem] at h ⊢; grind
  | excl a b =>
    simp only [row, Bool.and_eq_true, Bool.not_eq_true',
      List.contains_eq_mem, decide_eq_true_eq, decide_eq_false_iff_not] at h ⊢
    exact ⟨le _ h.1, fun hb => h.2 (guess _ hb)⟩

theorem row_monotone (X : List Pair) : Monotone (row A s high X) :=
  fun _ _ le a h => row_mono (fun _ h => h) le a h

theorem mem_bound {U X : List Pair} (a : Pair) :
    a ∈ bound A s high U X ↔ a ∈ U ∧ row A s high X (bound A s high U X) a = true :=
  mem_least (row_monotone X) a

theorem bound_antitone {U X Y : List Pair} (le : ∀ x ∈ X, x ∈ Y) :
    ∀ x ∈ bound A s high U Y, x ∈ bound A s high U X :=
  least_le (row_monotone Y) _ fun a ha h =>
    (mem_bound a).2 ⟨ha, row_mono le (fun _ h => h) a h⟩

theorem lowers_monotone (U : List Pair) :
    Monotone fun L a => (bound A s false U (bound A s true U L)).contains a := by
  intro H K le a h
  rw [List.contains_iff_mem] at *
  exact bound_antitone (bound_antitone le) a h

theorem mem_lowers (U : List Pair) (a : Pair) :
    a ∈ lowers A s U ↔ a ∈ bound A s false U (uppers A s U) := by
  have h := mem_least (U := U) (lowers_monotone (A := A) (s := s) U) a
  change a ∈ lowers A s U ↔ a ∈ U ∧ (bound A s false U (uppers A s U)).contains a = true at h
  rw [List.contains_iff_mem] at h
  exact h.trans ⟨And.right, fun h => ⟨((mem_bound a).1 h).1, h⟩⟩

end

/-! ## Proofs: what was followed is enough -/

theorem self_mem_parts (e : Rewrite) : e ∈ e.parts := by
  cases e <;> simp [Rewrite.parts]

theorem parts_trans {a b r : Rewrite} (hb : b ∈ a.parts) (ha : a ∈ r.parts) : b ∈ r.parts := by
  induction r <;> grind [Rewrite.parts]

/-- `V` holds `n` and whatever its members lead to. -/
structure Closed (A : Answers) (n : Subjectset) (V : List Subjectset) : Prop where
  root : n ∈ V
  children : ∀ m ∈ V, ∀ x ∈ children A m, x ∈ V

/-- `Q` gives the answers `A` does to the reads made for `V`. -/
structure Agrees (Q : Reads) (A : Answers) (V : List Subjectset) : Prop where
  rule : ∀ m ∈ ruleReads A V, Q.rule m = A.rule m
  facts : ∀ m ∈ factReads A V, Q.facts m = A.reads.facts m
  unjudged : ∀ m ∈ factReads A V, Q.unjudged m = A.reads.unjudged m

theorem rewrite_eq_some {A : Answers} {n : Subjectset} {e : Rewrite} :
    A.rewrite n = some e ↔ A.rule n = some (some e) :=
  Option.join_eq_some_iff

theorem mem_table {A : Answers} {V : List Subjectset} {n : Subjectset} {e : Rewrite} :
    (n, e) ∈ table A V ↔ n ∈ V ∧ ∃ r, A.rewrite n = some r ∧ e ∈ r.parts := by
  simp only [table, List.mem_flatMap, List.mem_map, Option.mem_toList, Prod.mk.injEq]
  constructor
  · rintro ⟨m, hm, r, hr, _, he, rfl, rfl⟩
    exact ⟨hm, r, hr, he⟩
  · rintro ⟨hn, r, hr, he⟩
    exact ⟨n, hn, r, hr, e, he, rfl, rfl⟩

section
variable {A : Answers} {Q : Reads} {V : List Subjectset} {root : Subjectset}

theorem followed_read {m : Subjectset} (h : m ∈ V) : m ∈ ruleReads A V :=
  List.mem_append_left _ (List.mem_append_left _ h)

theorem source_read {m : Subjectset} (h : m ∈ sources A V) : m ∈ ruleReads A V :=
  List.mem_append_left _ (List.mem_append_right _ h)

theorem rule_read {m : Subjectset} (h : m ∈ factReads A V) : m ∈ ruleReads A V :=
  (List.mem_append.1 h).elim (fun h => followed_read (List.mem_filter.1 h).1)
    fun h => source_read (List.mem_filter.1 h).1

theorem table_part {n : Subjectset} {a b : Rewrite} (h : (n, a) ∈ table A V)
    (part : b ∈ a.parts) : (n, b) ∈ table A V := by
  obtain ⟨hn, r, hr, ha⟩ := mem_table.1 h
  exact mem_table.2 ⟨hn, r, hr, parts_trans part ha⟩

theorem table_rule {m : Subjectset} (hm : m ∈ V) {e : Rewrite}
    (h : A.rule m = some (some e)) : (m, e) ∈ table A V :=
  mem_table.2 ⟨hm, e, rewrite_eq_some.2 h, self_mem_parts e⟩

theorem table_leads (closed : Closed A root V) {n m : Subjectset} {e : Rewrite}
    (h : (n, e) ∈ table A V) (lead : m ∈ leads A n e) : m ∈ V := by
  obtain ⟨hn, r, hr, he⟩ := mem_table.1 h
  refine closed.children n hn m ?_
  simp only [children, hr, Option.toList_some, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]
  exact List.mem_flatMap.2 ⟨e, he, lead⟩

theorem table_this {n : Subjectset} (h : (n, .this) ∈ table A V) :
    n ∈ ruleReads A V ∧ n ∈ factReads A V ∧ ∃ r, A.rule n = some (some r) := by
  obtain ⟨hn, r, hr, he⟩ := mem_table.1 h
  refine ⟨followed_read hn, List.mem_append_left _ (List.mem_filter.2 ⟨hn, ?_⟩),
    r, rewrite_eq_some.1 hr⟩
  simpa [hr] using he

theorem table_via {n : Subjectset} {t q : String} (h : (n, .via t q) ∈ table A V) :
    ⟨n.object, t⟩ ∈ ruleReads A V ∧
      (A.rule ⟨n.object, t⟩ ≠ some none → ⟨n.object, t⟩ ∈ factReads A V) := by
  obtain ⟨hn, r, hr, he⟩ := mem_table.1 h
  have source : ⟨n.object, t⟩ ∈ sources A V :=
    List.mem_flatMap.2 ⟨n, hn, List.mem_flatMap.2
      ⟨r, by simpa using hr, List.mem_filterMap.2 ⟨_, he, rfl⟩⟩⟩
  exact ⟨source_read source,
    fun live => List.mem_append_right _ (List.mem_filter.2 ⟨source, by simpa using live⟩)⟩

theorem table_sides {n : Subjectset} {e a b : Rewrite} (h : (n, e) ∈ table A V)
    (split : e = .union a b ∨ e = .inter a b ∨ e = .excl a b) :
    (n, a) ∈ table A V ∧ (n, b) ∈ table A V := by
  rcases split with rfl | rfl | rfl <;>
    exact ⟨table_part h (by simp [Rewrite.parts, self_mem_parts]),
      table_part h (by simp [Rewrite.parts, self_mem_parts])⟩

variable (closed : Closed A root V) (agrees : Agrees Q A V)
include closed agrees

omit closed in
theorem followed_rule {m : Subjectset} (hm : m ∈ V) : Q.rule m = A.rule m :=
  agrees.rule m (followed_read hm)

omit closed in
theorem closureHas_iff {H : List Pair} {m : Subjectset} (hm : m ∈ V) :
    closureHas A true H m = true ↔
      Q.rule m = none ∨ ∃ e, Q.rule m = some (some e) ∧ (m, e) ∈ table A V ∧ (m, e) ∈ H := by
  rw [followed_rule agrees hm]
  unfold closureHas
  rcases h : A.rule m with _ | _ | r
  · simp
  · simp
  · simp [table_rule hm h]

omit closed in
theorem facts_eq {m : Subjectset} (hf : m ∈ factReads A V) :
    (A.facts m = none ∧ Q.facts m = none) ∨
      ∃ l, A.facts m = some l ∧ Q.facts m = some fun s => s ∈ l := by
  rw [agrees.facts m hf]
  cases h : A.facts m <;> simp [Answers.reads, h]

/-- What `row` asks of `this`, by `Q`'s answers. -/
theorem row_this {s : Subject} {X H : List Pair} {n : Subjectset} (h : (n, .this) ∈ table A V) :
    (row A s true X H (n, .this) = true ↔ Q.Maybe n s ∨
        ∃ m ∈ V, Q.Maybe n (.set m) ∧ closureHas A true H m = true) ∧
      ∀ m, Q.Maybe n (.set m) → Q.Maybe n s ∨ m ∈ V := by
  obtain ⟨hr, hf, r, rule⟩ := table_this h
  simp only [Reads.Maybe, agrees.rule n hr, rule, row, anyFact]
  rcases facts_eq agrees hf with ⟨known, facts⟩ | ⟨l, known, facts⟩ <;> simp only [known, facts]
  · simp
  have inside : ∀ m, .set m ∈ l → m ∈ V := fun m hm => table_leads closed h (by
    simp only [leads, known]
    exact List.mem_filterMap.2 ⟨_, hm, rfl⟩)
  simp only [List.any_eq_true, Bool.true_or, Bool.true_and, Bool.or_eq_true, beq_iff_eq]
  refine ⟨⟨?_, ?_⟩, fun m hm => .inr (inside m (by simpa using hm))⟩
  · rintro ⟨u, hu, rfl | hit⟩
    · simp [hu]
    · cases u with
      | set m => exact .inr ⟨m, inside m hu, by simpa using hu, hit⟩
      | identity _ => simp [Subject.asSet] at hit
      | resource _ => simp [Subject.asSet] at hit
  · rintro (hs | ⟨m, _, hm, hit⟩)
    · exact ⟨s, by simpa using hs, .inl rfl⟩
    · exact ⟨.set m, by simpa using hm, .inr hit⟩

/-- What `row` asks of `(t, q)`, by `Q`'s answers. -/
theorem row_via {s : Subject} {X H : List Pair} {n : Subjectset} {t q : String}
    (h : (n, .via t q) ∈ table A V) :
    (row A s true X H (n, .via t q) = true ↔ Q.rule ⟨n.object, t⟩ ≠ some none ∧
        (Q.facts ⟨n.object, t⟩ = none ∨ ∃ u p, Q.Maybe ⟨n.object, t⟩ u ∧ u.names = some p ∧
          ⟨p, q⟩ ∈ V ∧ closureHas A true H ⟨p, q⟩ = true)) ∧
      ∀ u p, Q.Maybe ⟨n.object, t⟩ u → u.names = some p →
        Q.facts ⟨n.object, t⟩ = none ∨ ⟨p, q⟩ ∈ V := by
  obtain ⟨hr, hf⟩ := table_via h
  have on : (match A.rule ⟨n.object, t⟩ with | none => true | some r => r.isSome) = true ↔
      A.rule ⟨n.object, t⟩ ≠ some none := by
    rcases A.rule ⟨n.object, t⟩ with _ | _ | r <;> simp
  simp only [Reads.Maybe, agrees.rule _ hr, row, Bool.and_eq_true, on, anyFact]
  by_cases live : A.rule ⟨n.object, t⟩ = some none
  · simp [live]
  rcases facts_eq agrees (hf live) with ⟨known, facts⟩ | ⟨l, known, facts⟩ <;>
    simp only [known, facts]
  · simp
  have inside : ∀ u ∈ l, ∀ p, u.names = some p → ⟨p, q⟩ ∈ V := fun u hu p hp =>
    table_leads closed h (by
      simp only [leads, ite_eq_right live, known]
      exact List.mem_map.2 ⟨p, List.mem_filterMap.2 ⟨u, hu, hp⟩, rfl⟩)
  simp only [List.any_eq_true, Bool.true_or, Bool.true_and]
  refine ⟨and_congr_right fun _ => ⟨?_, ?_⟩,
    fun u p hu hp => .inr (inside u (by simpa using hu.2) p hp)⟩
  · rintro ⟨u, hu, hit⟩
    cases hp : u.names with
    | none => simp [hp] at hit
    | some p => exact .inr ⟨u, p, by simp [live, hu], hp, inside u hu p hp, by simpa [hp] using hit⟩
  · rintro (no | ⟨u, p, hu, hp, _, hit⟩)
    · cases no
    · exact ⟨u, by simpa using hu.2, by simpa [hp] using hit⟩

/-- On what was followed, `bound` upwards is `Q`'s upper bound from the same
guess. -/
theorem high_iff (s : Subject) (Y : Guess) (X : List Pair)
    (same : ∀ n e, (n, e) ∈ table A V → ((n, e) ∈ X ↔ Y n e s)) {n : Subjectset}
    {e : Rewrite} (h : (n, e) ∈ table A V) :
    (n, e) ∈ bound A s true (table A V) X ↔ Q.high Y n e s := by
  constructor
  · intro inside
    classical
    let K := (table A V).filter fun p => decide (Q.HighHolds Y p.1 p.2 s)
    have mem : ∀ {m f}, (m, f) ∈ K → Q.HighHolds Y m f s := by simp [K]
    refine mem (least_le (row_monotone X) K ?_ _ inside)
    rintro ⟨m, f⟩ hu step
    refine List.mem_filter.2 ⟨hu, decide_eq_true ?_⟩
    cases f with
    | this =>
      rcases (row_this closed agrees hu).1.1 step with fact | ⟨x, hx, fact, hit⟩
      · exact .fact fact
      rcases (closureHas_iff agrees hx).1 hit with no | ⟨e, he, _, inK⟩
      · exact .nestedUnknown fact no
      · exact .nested fact he (mem inK)
    | computed q =>
      rcases (closureHas_iff agrees (table_leads closed hu (by simp [leads]))).1 step with
        no | ⟨e, he, _, inK⟩
      · exact .computedUnknown no
      · exact .computed he (mem inK)
    | via t q =>
      obtain ⟨live, no | ⟨u, p, fact, hp, hx, hit⟩⟩ := (row_via closed agrees hu).1.1 step
      · exact .viaUnknownFacts live no
      rcases (closureHas_iff agrees hx).1 hit with no | ⟨e, he, _, inK⟩
      · exact .viaUnknownRule fact hp no
      · exact .via fact hp he (mem inK)
    | union a b =>
      simp only [row, Bool.or_eq_true, List.contains_iff_mem] at step
      exact step.elim (.unionLeft <| mem ·) (.unionRight <| mem ·)
    | inter a b =>
      simp only [row, Bool.and_eq_true, List.contains_iff_mem] at step
      exact .inter (mem step.1) (mem step.2)
    | excl a b =>
      simp [row] at step
      exact .excl (mem step.1) fun y => step.2 ((same _ _ (table_sides hu (.inr (.inr rfl))).2).2 y)
  · intro holds
    change Q.HighHolds Y n e s at holds
    induction holds with
    | fact fact => exact (mem_bound _).2 ⟨h, (row_this closed agrees h).1.2 (.inl fact)⟩
    | @nested _ _ _ t fact hr _ ih =>
      have step := row_this closed agrees (s := t) (X := X) (H := bound A t true (table A V) X) h
      refine (mem_bound _).2 ⟨h, step.1.2 ((step.2 _ fact).imp_right fun hx => ⟨_, hx, fact, ?_⟩)⟩
      have next := table_rule hx ((followed_rule agrees hx).symm.trans hr)
      exact (closureHas_iff agrees hx).2 (.inr ⟨_, hr, next, ih same next⟩)
    | @nestedUnknown _ _ t fact hr =>
      have step := row_this closed agrees (s := t) (X := X) (H := bound A t true (table A V) X) h
      exact (mem_bound _).2 ⟨h, step.1.2 ((step.2 _ fact).imp_right fun hx =>
        ⟨_, hx, fact, (closureHas_iff agrees hx).2 (.inl hr)⟩)⟩
    | @computed m q _ _ hr _ ih =>
      have hx := table_leads closed h (m := ⟨m.object, q⟩) (by simp [leads])
      have next := table_rule hx ((followed_rule agrees hx).symm.trans hr)
      exact (mem_bound _).2 ⟨h, (closureHas_iff agrees hx).2 (.inr ⟨_, hr, next, ih same next⟩)⟩
    | @computedUnknown m q _ hr =>
      have hx := table_leads closed h (m := ⟨m.object, q⟩) (by simp [leads])
      exact (mem_bound _).2 ⟨h, (closureHas_iff agrees hx).2 (.inl hr)⟩
    | @via _ _ _ _ _ _ x fact hp hr _ ih =>
      have step := row_via closed agrees (s := x) (X := X) (H := bound A x true (table A V) X) h
      refine (mem_bound _).2 ⟨h, step.1.2 ⟨fact.1, (step.2 _ _ fact hp).imp_right fun hx =>
        ⟨_, _, fact, hp, hx, ?_⟩⟩⟩
      have next := table_rule hx ((followed_rule agrees hx).symm.trans hr)
      exact (closureHas_iff agrees hx).2 (.inr ⟨_, hr, next, ih same next⟩)
    | viaUnknownFacts live no =>
      exact (mem_bound _).2 ⟨h, (row_via closed agrees h).1.2 ⟨live, .inl no⟩⟩
    | @viaUnknownRule _ _ _ _ _ x fact hp hr =>
      have step := row_via closed agrees (s := x) (X := X) (H := bound A x true (table A V) X) h
      exact (mem_bound _).2 ⟨h, step.1.2 ⟨fact.1, (step.2 _ _ fact hp).imp_right fun hx =>
        ⟨_, _, fact, hp, hx, (closureHas_iff agrees hx).2 (.inl hr)⟩⟩⟩
    | unionLeft _ ih =>
      exact (mem_bound _).2 ⟨h, by simp [row, ih same (table_sides h (.inl rfl)).1]⟩
    | unionRight _ ih =>
      exact (mem_bound _).2 ⟨h, by simp [row, ih same (table_sides h (.inl rfl)).2]⟩
    | inter _ _ iha ihb =>
      have sides := table_sides h (.inr (.inl rfl))
      exact (mem_bound _).2 ⟨h, by simp [row, iha same sides.1, ihb same sides.2]⟩
    | excl _ no ih =>
      have sides := table_sides h (.inr (.inr rfl))
      exact (mem_bound _).2 ⟨h, by simp [row, ih same sides.1, mt (same _ _ sides.2).1 no]⟩

/-- On what was followed, `bound` downwards is `Q`'s lower bound from the same
guess: it is the upper one of answers with nothing behind an unknown one. -/
theorem low_iff (s : Subject) (Y : Guess) (X : List Pair)
    (same : ∀ n e, (n, e) ∈ table A V → ((n, e) ∈ X ↔ Y n e s)) {n : Subjectset}
    {e : Rewrite} (h : (n, e) ∈ table A V) :
    (n, e) ∈ bound A s false (table A V) X ↔ Q.low Y n e s := by
  have rows : row A s false X = row A.least s true X := by
    have has : closureHas A false = closureHas A.least true := by
      funext H m
      rcases h : A.rule m with _ | _ | r <;>
        simp [closureHas, Answers.least, Answers.rewrite, h]
    have any : anyFact A false = anyFact A.least true := by
      funext m f
      cases h : A.facts m <;> simp [anyFact, Answers.least, h, List.any_filter]
    funext H ⟨n, e⟩
    cases e <;> simp only [row, has, any]
    case via t q =>
      rcases h : A.rule ⟨n.object, t⟩ with _ | _ | r <;>
        simp [Answers.least, Answers.rewrite, h]
  have fewer : ∀ m x, x ∈ children A.least m → x ∈ children A m := by
    intro m x hx
    simp only [children, List.mem_flatMap] at hx ⊢
    obtain ⟨r, hr, e, he, lead⟩ := hx
    refine ⟨r, hr, e, he, ?_⟩
    have kept : ∀ n u, u ∈ (A.least.facts n).getD [] → u ∈ (A.facts n).getD [] :=
      fun _ _ h => (List.mem_filter.1 h).1
    cases e <;> simp only [leads] at lead ⊢ <;> try exact lead
    · simp only [List.mem_filterMap] at lead ⊢
      exact lead.imp fun _ h => ⟨kept _ _ h.1, h.2⟩
    case via t q =>
      split at lead
      · cases lead
      next no =>
        have : A.rule ⟨m.object, t⟩ ≠ some none := fun h =>
          no (by simp [Answers.least, Answers.rewrite, h])
        rw [ite_eq_right this]
        simp only [List.mem_map, List.mem_filterMap] at lead ⊢
        exact lead.imp fun _ h => ⟨h.1.imp fun _ h => ⟨kept _ _ h.1, h.2⟩, h.2⟩
  have same_sources : sources A.least V = sources A V := rfl
  have read : ∀ m ∈ factReads A.least V, m ∈ factReads A V := by
    refine fun m hm => (List.mem_append.1 hm).elim (List.mem_append_left _) fun h => ?_
    obtain ⟨source, live⟩ := List.mem_filter.1 h
    refine List.mem_append_right _ (List.mem_filter.2 ⟨source, ?_⟩)
    simp only [bne_iff_ne] at live ⊢
    exact fun no => live (by simp [Answers.least, Answers.rewrite, no])
  have agrees' : Agrees (.of Q.least) A.least V := by
    refine ⟨fun m hm => ?_, fun m hm => ?_, fun m _ => ?_⟩
    · have : m ∈ ruleReads A V := by
        rcases List.mem_append.1 hm with h | h
        · exact List.mem_append_left _ (same_sources ▸ h)
        · obtain ⟨x, hx, named⟩ := List.mem_flatMap.1 h
          exact List.mem_append_right _ (List.mem_flatMap.2 ⟨x, read x hx, named⟩)
      exact congrArg (some ·.join) (agrees.rule m this)
    · have hf := read m hm
      have judged := agrees.unjudged m hf
      rcases facts_eq agrees hf with ⟨known, facts⟩ | ⟨l, known, facts⟩ <;>
        simp [Reads.of, Reads.least, Answers.reads, Answers.least, known, facts, judged]
    · funext s
      simp [Reads.of, Answers.reads, Answers.least]
  have closed' : Closed A.least root V :=
    ⟨closed.root, fun m hm x hx => closed.children m hm x (fewer m x hx)⟩
  have := high_iff closed' agrees' s Y X same h
  rw [Snapshot.high_of] at this
  unfold bound
  rw [rows]
  exact this

/-- The computed bounds are `Q`'s, on what was followed. -/
theorem bounds_iff (s : Subject) {n : Subjectset} {e : Rewrite} (h : (n, e) ∈ table A V) :
    ((n, e) ∈ lowers A s (table A V) ↔ Q.lower n e s) ∧
      ((n, e) ∈ uppers A s (table A V) ↔ Q.upper n e s) := by
  let U := table A V
  have low : ∀ n e, (n, e) ∈ U → ((n, e) ∈ lowers A s U ↔ Q.lower n e s) := by
    intro n e h
    constructor
    · intro inside
      classical
      let K := U.filter fun p => decide (Q.lower p.1 p.2 s)
      have mem : ∀ {m f}, (m, f) ∈ K ↔ (m, f) ∈ U ∧ Q.lower m f s := by simp [K]
      refine (mem.1 (least_le (lowers_monotone U) K ?_ _ inside)).2
      rintro ⟨m, f⟩ hu step
      rw [List.contains_iff_mem] at step
      have upper : ∀ m f, (m, f) ∈ U → ((m, f) ∈ bound A s true U K ↔ Q.high Q.lower m f s) :=
        fun m f hu => high_iff closed agrees s _ K (fun _ _ hu => mem.trans (and_iff_right hu)) hu
      have := (low_iff closed agrees s _ _ upper hu).1 step
      exact mem.2 ⟨hu, Q.low_upper ▸ this⟩
    · intro holds
      let Z : Guess := fun m f t => t = s → (m, f) ∈ U → (m, f) ∈ lowers A s U
      have agree : ∀ m f, (m, f) ∈ U → ((m, f) ∈ lowers A s U ↔ Z m f s) :=
        fun _ _ hu => ⟨fun x _ _ => x, fun z => z rfl hu⟩
      have pre : Q.low (Q.high Z) ≤ Z := by
        intro m f t x ht hu
        subst ht
        refine (mem_lowers U _).2 ((low_iff closed agrees _ _ _ ?_ hu).2 x)
        exact fun _ _ hu => high_iff closed agrees _ _ _ agree hu
      exact Q.lower_least pre _ _ _ holds rfl h
  exact ⟨low n e h, high_iff closed agrees s _ _ low h⟩

/-- What the evaluator computes at its question's subjectset is what `Q` decides
there. -/
theorem decided_iff (s : Subject) :
    (closureHas A false (lowers A s (table A V)) root = true ↔ Q.DecidedIn root s) ∧
      (closureHas A true (uppers A s (table A V)) root = true ↔ Q.Upper root s) := by
  have rule := followed_rule agrees closed.root
  unfold closureHas Reads.DecidedIn Reads.Upper
  rw [rule]
  rcases h : A.rule root with _ | _ | r
  · simp
  · simp
  · have mem := table_rule closed.root h
    have bounds := bounds_iff closed agrees s mem
    simp [bounds.1, bounds.2]

/-! ## Proofs: grounds -/

/-- `Q` with only the facts in `g`. -/
def onlyReads (Q : Reads) (g : FactList) : Reads :=
  ⟨Q.rule, fun n => (Q.facts n).map fun f s => f s ∧ (n, s) ∈ g, Q.unjudged⟩

/-- What `derives` tests, by `Q`'s answers. -/
theorem derives_iff (s : Subject) (g : FactList) :
    derives A s (table A V) (uppers A s (table A V)) root g = true ↔
      ∃ e, Q.rule root = some (some e) ∧ (onlyReads Q g).low Q.upper root e s := by
  have closed' : Closed (A.only g) root V := by
    refine ⟨closed.root, fun m hm x hx => closed.children m hm x ?_⟩
    simp only [children, List.mem_flatMap] at hx ⊢
    obtain ⟨r, hr, e, he, lead⟩ := hx
    refine ⟨r, hr, e, he, ?_⟩
    have kept : ∀ n u, u ∈ ((A.only g).facts n).getD [] → u ∈ (A.facts n).getD [] := by
      intro n u
      cases h : A.facts n <;> simp +contextual [Answers.only, h]
    cases e <;> simp only [leads] at lead ⊢ <;> try exact lead
    · simp only [List.mem_filterMap] at lead ⊢
      exact lead.imp fun _ h => ⟨kept _ _ h.1, h.2⟩
    · split at lead
      · cases lead
      next no =>
        change ¬ A.rule _ = some none at no
        rw [ite_eq_right no]
        simp only [List.mem_map, List.mem_filterMap] at lead ⊢
        exact lead.imp fun _ h => ⟨h.1.imp fun _ h => ⟨kept _ _ h.1, h.2⟩, h.2⟩
  have agrees' : Agrees (onlyReads Q g) (A.only g) V := by
    refine ⟨agrees.rule, fun m hm => ?_, agrees.unjudged⟩
    rcases facts_eq agrees hm with ⟨known, facts⟩ | ⟨l, known, facts⟩ <;>
      simp [onlyReads, Answers.reads, Answers.only, known, facts]
  have low : ∀ e, (root, e) ∈ table A V → ((root, e) ∈ bound (A.only g) s false (table A V)
      (uppers A s (table A V)) ↔ (onlyReads Q g).low Q.upper root e s) := fun e h =>
    low_iff closed' agrees' s Q.upper _ (fun _ _ h => (bounds_iff closed agrees s h).2) h
  unfold derives closureHas
  rw [followed_rule agrees closed.root]
  change (match A.rule root with | none => _ | some none => _ | some (some e) => _) = true ↔ _
  rcases h : A.rule root with _ | _ | e
  · simp
  · simp
  · simp [low e (table_rule closed.root h)]

/-- Facts that `derives` the subject are grounds in every completion of `Q`. -/
theorem grounds_of_derives (s : Subject) (g : FactList) (sub : ∀ f ∈ g, f ∈ returned A V)
    (derived : derives A s (table A V) (uppers A s (table A V)) root g = true) :
    Q.Cites root s g := by
  have least : ∀ f ∈ g, Q.least.Counted f.1 f.2 := by
    intro f hf
    obtain ⟨m, hm, inM⟩ := List.mem_flatMap.1 (List.mem_eraseDups.1 (sub f hf))
    split at inM
    next on =>
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 inM
      obtain ⟨hu, judged⟩ := List.mem_filter.1 hu
      refine ⟨by simpa [Reads.least, agrees.rule m (rule_read hm), Answers.rewrite] using on, ?_⟩
      rcases facts_eq agrees hm with ⟨known, facts⟩ | ⟨l, known, facts⟩
      · simp [known] at hu
      · exact ⟨_, facts, by simpa [known] using hu,
          by simpa [agrees.unjudged m hm, Answers.reads] using judged⟩
    next => cases inM
  obtain ⟨e, hr, holds⟩ := (derives_iff closed agrees s g).1 derived
  refine ⟨fun f hf => (least f hf).2, fun S c => ?_⟩
  refine ⟨fun f hf => Reads.counted_of_least c (least f hf), e, c.rule _ _ hr, ?_⟩
  refine holds_mono (S := (onlyReads Q g).least) (T := S.restrict g)
    (fun _ _ => Reads.rule_of_least c) (fun m t h => ?_) (Reads.upper_le_upper c) holds
  obtain ⟨on, f, hf, inF⟩ := h
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 hf
  exact ⟨(Reads.counted_of_least c (least (m, t) inF.1.2)).1, inF.1.2⟩

omit closed agrees in
/-- All the returned facts that count `derives` what the reads decide. -/
theorem derives_returned (s : Subject)
    (isIn : closureHas A false (lowers A s (table A V)) root = true) :
    derives A s (table A V) (uppers A s (table A V)) root (returned A V) = true := by
  let U := table A V
  let H := uppers A s U
  let K := bound (A.only (returned A V)) s false U H
  have whole : ∀ m ∈ factReads A V, (A.rewrite m).isSome →
      ∀ f, anyFact (A.only (returned A V)) false m f = anyFact A false m f := by
    intro m hm on f
    cases hl : A.facts m with
    | none => simp [anyFact, Answers.only, hl]
    | some l =>
      simp only [anyFact, Answers.only, hl, Option.map_some, List.any_filter, Bool.false_or]
      rw [Bool.eq_iff_iff]
      simp only [List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true']
      refine exists_congr fun u => and_congr_right fun hu => and_iff_right_of_imp fun h => ?_
      refine List.contains_iff_mem.2 (List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨m, hm, ?_⟩))
      rw [ite_eq_left on, hl]
      exact List.mem_map.2 ⟨u, List.mem_filter.2 ⟨hu, by simpa using h.1⟩, rfl⟩
  have sub : ∀ x ∈ bound A s false U H, x ∈ K := by
    refine least_le (row_monotone H) K fun a ha step => (mem_bound a).2 ⟨ha, ?_⟩
    obtain ⟨m, f⟩ := a
    change row (A.only (returned A V)) s false H K (m, f) = true
    cases f with
    | this =>
      obtain ⟨_, hf, r, hr⟩ := table_this ha
      simp only [row, whole m hf (by simp [rewrite_eq_some.2 hr])] at step ⊢
      exact step
    | via t q =>
      simp only [row, Bool.and_eq_true] at step ⊢
      obtain ⟨on, step⟩ := step
      refine ⟨on, ?_⟩
      obtain ⟨r, rule⟩ : ∃ r, A.rule ⟨m.object, t⟩ = some (some r) := by
        rcases ha : A.rule ⟨m.object, t⟩ with _ | _ | r
        · simp [ha] at on
        · simp [ha] at on
        · exact ⟨r, rfl⟩
      rw [whole _ ((table_via ha).2 (by simp [rule])) (by simp [rewrite_eq_some.2 rule])]
      exact step
    | computed q => exact step
    | union a b => exact step
    | inter a b => exact step
    | excl a b => exact step
  unfold derives
  exact closureHas_mono (fun x hx => sub x ((mem_lowers U x).1 hx)) isIn

end

theorem prune_spec (keeps : FactList → Bool) (g : FactList) (all : keeps g = true) :
    keeps (prune keeps g) = true ∧ ∀ f ∈ prune keeps g, f ∈ g := by
  unfold prune
  refine List.foldlRecOn g _ (motive := fun kept => keeps kept = true ∧ ∀ f ∈ kept, f ∈ g)
    ⟨all, fun _ h => h⟩ fun kept ih f _ => ?_
  dsimp only
  split
  next h => exact ⟨h, fun x hx => ih.2 x (List.mem_filter.1 hx).1⟩
  next => exact ih

/-! ## Proofs: following -/

theorem nothing_new {A : Answers} {n : Subjectset} {V : List Subjectset}
    (h : next A n V = none) : Closed A n V := by
  have all := List.find?_eq_none.1 h
  simp only [needed, List.mem_cons, List.mem_flatMap, Bool.not_eq_true', Bool.not_eq_false,
    List.contains_iff_mem] at all
  exact ⟨all _ (.inl rfl), fun m hm x hx => all x (.inr ⟨m, hm, hx⟩)⟩

/-- What is found to follow next is new, and is in every closed set that holds
those followed. -/
theorem found_next {A : Answers} {n m : Subjectset} {V : List Subjectset}
    (h : next A n V = some m) :
    m ∉ V ∧ ∀ W, Closed A n W → (∀ x ∈ V, x ∈ W) → m ∈ W := by
  refine ⟨by simpa using List.find?_some h, fun W closed sub => ?_⟩
  rcases List.mem_cons.1 (List.mem_of_find?_eq_some h) with rfl | h
  · exact closed.root
  · obtain ⟨x, hx, hm⟩ := List.mem_flatMap.1 h
    exact closed.children x (sub x hx) m hm

theorem explore_spec (A : Answers) (n : Subjectset) (limit : Nat) (V : List Subjectset)
    (once : V.Nodup) (from_ : ∀ W, Closed A n W → ∀ x ∈ V, x ∈ W) :
    let out := explore A n limit V
    out.1.Nodup ∧ out.1.length ≤ V.length + limit ∧
      (out.2 = false → Closed A n out.1) ∧
      (out.2 = true → ∀ W, Closed A n W → V.length + limit < W.length) := by
  induction limit generalizing V with
  | zero =>
    refine ⟨once, Nat.le_refl _, fun done => ?_, fun more W closed => ?_⟩
    · exact nothing_new (Option.isSome_eq_false_iff.1 done |> Option.isNone_iff_eq_none.1)
    · obtain ⟨m, found⟩ := Option.isSome_iff_exists.1 more
      have next := found_next found
      have := (List.nodup_cons.2 ⟨next.1, once⟩).length_le_of_subset
        (List.cons_subset.2 ⟨next.2 W closed (from_ W closed), from_ W closed⟩)
      simp only [List.length_cons] at this
      show V.length + 0 < W.length
      omega
  | succ limit ih =>
    unfold explore
    split
    next found => exact ⟨once, Nat.le_add_right _ _, fun _ => nothing_new found, nofun⟩
    next m found =>
      have next := found_next found
      have := ih (m :: V) (List.nodup_cons.2 ⟨next.1, once⟩) fun W closed =>
        List.forall_mem_cons.2 ⟨next.2 W closed (from_ W closed), from_ W closed⟩
      simp only [List.length_cons, Nat.add_right_comm] at this
      exact this

/-- A search follows no subjectset twice and at most `limit` of them. When it
isn't limited it has followed all it needs, and when it is, more than `limit` are
needed. -/
theorem search_spec (St : Store) (limit : Nat) (q : Question) (R : Nat) :
    let out := search St limit q R
    out.1.Nodup ∧ out.1.length ≤ limit ∧
      (¬ ahead q R → out.2 = false → Closed St.answers q.set out.1) ∧
      (out.2 = true → ¬ ahead q R ∧ ∀ W, Closed St.answers q.set W → limit < W.length) := by
  unfold search
  dsimp only
  split
  next h => exact ⟨List.nodup_nil, Nat.zero_le _, fun no => (no h).elim, nofun⟩
  next h =>
    have := explore_spec St.answers q.set limit [] List.nodup_nil (by simp)
    simp only [List.length_nil, Nat.zero_add] at this
    exact ⟨this.1, this.2.1, fun _ => this.2.2.1, fun l => ⟨h, this.2.2.2 l⟩⟩

/-! ## Calls -/

/-- What the reads made gave. An answer is unknown when its read failed, returned
bad data or was skipped. -/
def made (St : Store) (V : List Subjectset) : Reads :=
  ⟨fun n => if n ∈ ruleReads St.answers V then St.answers.rule n else none,
    fun n => if n ∈ factReads St.answers V then St.answers.reads.facts n else none,
    St.answers.reads.unjudged⟩

theorem made_agrees (St : Store) (V : List Subjectset) : Agrees (made St V) St.answers V :=
  ⟨fun _ h => ite_eq_left h, fun _ h => ite_eq_left h, fun _ _ => rfl⟩

/-- `made`, with a skipped read counting as what it would have returned, `S`, as
`Call.got` has it. -/
def got (St : Store) (V : List Subjectset) (S : Snapshot) : Reads :=
  ⟨fun n => if n ∈ ruleReads St.answers V then St.answers.rule n else some (S.rule n),
    fun n => if n ∈ factReads St.answers V then St.answers.reads.facts n
      else some (S.facts n),
    fun n s => if n ∈ factReads St.answers V then St.answers.reads.unjudged n s
      else ∃ r ∈ refersTo n s, r ∈ ruleReads St.answers V ∧ St.answers.rule r = none⟩

theorem got_agrees (St : Store) (V : List Subjectset) (S : Snapshot) :
    Agrees (got St V S) St.answers V :=
  ⟨fun _ h => ite_eq_left h, fun _ h => ite_eq_left h,
    fun _ h => funext fun _ => ite_eq_left h⟩

/-- A fact the store's answers say counts refers only to relations they say are
live. -/
theorem judged_live {St : Store} {n : Subjectset} {s : Subject} {l : List Subject}
    (read : St.answers.facts n = some l) (mem : s ∈ l)
    (judged : St.answers.unjudged n s = false) :
    (∀ r ∈ refersTo n s, ∃ e, St.answers.rule r = some (some e)) ∧
      ∀ m ∈ s.asSet.toList, m ∈ St.answers.named n := by
  obtain ⟨stored, known, rfl⟩ := Option.map_eq_some_iff.1 read
  obtain ⟨f, hf, is⟩ := List.mem_map.1 mem
  have listed : (stored.filter (St.mayCount n)).any (·.1 == s) = true :=
    List.any_eq_true.2 ⟨f, hf, by simpa using is⟩
  have unjudged : St.answers.unjudged n s = !stored.any fun g => g.1 == s && St.counts n g := by
    simp only [Store.answers, known, Option.getD_some, listed, Bool.true_and]
  rw [unjudged] at judged
  simp only [Bool.not_eq_false', List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at judged
  obtain ⟨g, hg, is, counts⟩ := judged
  refine ⟨fun r refers => ?_, fun m subject => ?_⟩
  · have := List.all_eq_true.1 counts r (is ▸ refers)
    simp only [Store.passes, beq_iff_eq, Option.map_eq_some_iff] at this
    obtain ⟨a, read, passed⟩ := this
    cases a with
    | none => cases passed
    | some x => exact ⟨x.1, by simp [Store.answers, read]⟩
  · simp only [Store.answers, known, Option.getD_some]
    exact List.mem_filterMap.2 ⟨g, hg, is ▸ Option.mem_toList.1 subject⟩

/-- A subjectset's own relation and its subject's, one with no rule being one of
them. -/
theorem refers_unknown {α : Type} {rule : Subjectset → Option α} {n : Subjectset} {s : Subject}
    (unknown : rule n = none ∨ ∃ m, s = .set m ∧ rule m = none) :
    ∃ r ∈ refersTo n s, rule r = none := by
  rcases unknown with h | ⟨m, rfl, h⟩
  · exact ⟨n, List.mem_cons_self, h⟩
  · exact ⟨m, List.mem_cons_of_mem _ (List.mem_singleton_self _), h⟩

theorem made_judged (St : Store) (V : List Subjectset) : (made St V).Judged := by
  intro n f s h mem unknown
  obtain ⟨r, refers, none_⟩ := refers_unknown unknown
  simp only [made] at h
  split at h
  next read =>
    obtain ⟨l, known, rfl⟩ := Option.map_eq_some_iff.1 h
    refine Classical.not_not.1 fun judged => ?_
    have live := judged_live known mem (Bool.eq_false_iff.2 judged)
    obtain ⟨e, is⟩ := live.1 r refers
    have : r ∈ ruleReads St.answers V := by
      rcases List.mem_cons.1 refers with rfl | refers
      · exact rule_read read
      · exact List.mem_append_right _ (List.mem_flatMap.2
          ⟨n, read, live.2 r refers⟩)
    simp only [made, ite_eq_left this, is] at none_
    cases none_
  next => cases h

theorem got_judged (St : Store) (V : List Subjectset) (S : Snapshot) : (got St V S).Judged := by
  intro n f s h mem unknown
  by_cases read : n ∈ factReads St.answers V
  · have same : (got St V S).unjudged n s = (made St V).unjudged n s :=
      congrFun ((got_agrees St V S).unjudged n read) s
    rw [same]
    refine made_judged St V n f s ?_ mem ?_
    · simpa only [got, made, ite_eq_left read] using h
    · have rules : ∀ r, (got St V S).rule r = none → (made St V).rule r = none := by
        intro r none_
        simp only [got, made] at none_ ⊢
        split at none_
        next k => rwa [ite_eq_left k]
        next => cases none_
      exact unknown.imp (rules _) fun ⟨m, set, k⟩ => ⟨m, set, rules m k⟩
  · obtain ⟨r, refers, none_⟩ := refers_unknown unknown
    simp only [got, ite_eq_right read]
    refine ⟨r, refers, ?_⟩
    simp only [got] at none_
    split at none_
    next k => exact ⟨k, none_⟩
    next => cases none_

section
variable {St : Store} {V : List Subjectset} {S : Snapshot}

theorem completes_got (c : S.Completes (made St V)) : S.Completes (got St V S) := by
  refine ⟨fun n r h => ?_, fun n f h s => ?_, fun n m counted none_ => ?_⟩
  · simp only [got] at h
    split at h
    next read => exact c.rule n r (by simp only [made, ite_eq_left read, h])
    next => exact Option.some.inj h
  · simp only [got] at h
    split at h
    next read =>
      have := c.facts n f (by simp only [made, ite_eq_left read, h]) s
      exact ⟨this.1, fun k judged => this.2 k fun u => judged (by simpa only [got, ite_eq_left read])⟩
    next => cases h; exact ⟨id, fun k _ => k⟩
  · obtain ⟨f, h, mem, judged⟩ := c.live n m counted none_
    simp only [made] at h
    split at h
    next read =>
      exact ⟨f, by simp only [got, ite_eq_left read, h], mem,
        fun u => judged (by simp only [got, ite_eq_left read] at u; exact u)⟩
    next => cases h

/-- What the store's answers give, short of the reads not made. -/
theorem completes_of_reads (c : S.Completes St.answers.reads) (V : List Subjectset) :
    S.Completes (made St V) := by
  refine ⟨fun n r h => ?_, fun n f h s => ?_, fun n m counted none_ => ?_⟩
  · simp only [made] at h
    split at h
    · exact c.rule n r h
    · cases h
  · simp only [made] at h
    split at h
    · exact c.facts n f h s
    · cases h
  · obtain ⟨f, h, mem, judged⟩ := c.live n m counted none_
    obtain ⟨l, read, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨e, live⟩ := (judged_live read mem (Bool.eq_false_iff.2 judged)).1 m
      (List.mem_cons_of_mem _ (List.mem_singleton_self _))
    cases none_.symm.trans (c.rule m _ live)

/-- No completion of the reads made has a counted fact that refers to a relation
with no rule in it. -/
theorem completion_has_no_orphan (c : S.Completes (made St V)) {n m : Subjectset}
    (counted : S.Counted n (.set m)) : (S.rule m).isSome := by
  refine Option.isSome_iff_ne_none.2 fun none_ => ?_
  obtain ⟨f, h, mem, judged⟩ := c.live n m counted none_
  simp only [made] at h
  split at h
  next read =>
    obtain ⟨l, known, rfl⟩ := Option.map_eq_some_iff.1 h
    have judged := judged_live known mem (Bool.eq_false_iff.2 judged)
    obtain ⟨e, live⟩ := judged.1 m (List.mem_cons_of_mem _ (List.mem_singleton_self _))
    have : m ∈ ruleReads St.answers V :=
      List.mem_append_right _ (List.mem_flatMap.2 ⟨n, read, judged.2 m (List.mem_singleton_self _)⟩)
    cases none_.symm.trans (c.rule m (some e) (by simp only [made, ite_eq_left this, live]))
  next => cases h

theorem got_of_all_known (failed : anyFailed St V = false) (bad : anyBad St V = false)
    (c : S.Completes (made St V)) : got St V S = .of S := by
  simp only [anyFailed, anyBad, Bool.or_eq_false_iff, List.any_eq_false] at failed bad
  have known : ∀ {α : Type} (x : Read α), ¬ x.isFailed → ¬ x.isBad → ∃ v, x.known = some v := by
    intro α x f b
    cases x with
    | ok v => exact ⟨v, rfl⟩
    | failed => exact (f rfl).elim
    | bad => exact (b rfl).elim
  have judged : ∀ n ∈ factReads St.answers V, ∀ s, St.answers.unjudged n s = false := by
    intro n read s
    have all : ∀ f ∈ (St.facts n).known.getD [], St.mayCount n f = true →
        St.counts n f = true := by
      intro f hf may
      refine List.all_eq_true.2 fun r hr => ?_
      have rule : r ∈ ruleReads St.answers V := by
        rcases List.mem_cons.1 hr with rfl | hr
        · exact rule_read read
        refine List.mem_append_right _ (List.mem_flatMap.2 ⟨n, read, ?_⟩)
        exact List.mem_filterMap.2 ⟨f, hf, Option.mem_toList.1 hr⟩
      obtain ⟨a, h⟩ := known _ (failed.1 r rule) (bad.1 r rule)
      have := List.all_eq_true.1 may r hr
      simp only [Store.passes, h, Option.map_some] at this ⊢
      revert this
      cases a.any fun x => decide (x.2 ≤ f.2) <;> simp
    refine Bool.eq_false_iff.2 fun h => ?_
    simp only [Store.answers, Bool.and_eq_true, List.any_eq_true, Bool.not_eq_true',
      List.any_eq_false, List.mem_filter] at h
    obtain ⟨⟨f, ⟨hf, may⟩, is⟩, none_⟩ := h
    exact none_ f hf ⟨is, all f hf may⟩
  unfold got Reads.of
  congr 1
  · funext n
    split
    next read =>
      obtain ⟨v, h⟩ := known _ (failed.1 n read) (bad.1 n read)
      have : St.answers.rule n = some (v.map Prod.fst) := by simp [Store.answers, h]
      rw [this, c.rule n (v.map Prod.fst) (by simp only [made, ite_eq_left read, this])]
    next => rfl
  · funext n
    split
    next read =>
      obtain ⟨v, h⟩ := known _ (failed.2 n read) (bad.2 n read)
      obtain ⟨l, facts⟩ : ∃ l, St.answers.facts n = some l :=
        Option.isSome_iff_exists.1 (by simp [Store.answers, h])
      have : St.answers.reads.facts n = some fun s => s ∈ l := by simp [Answers.reads, facts]
      rw [this, c.facts_eq (n := n) (f := fun s => s ∈ l)
        (by simp only [made, ite_eq_left read, this])
        fun s => by simp [made, Answers.reads, judged n read s]]
    next => rfl
  · funext n s
    refine propext ⟨fun u => ?_, False.elim⟩
    split at u
    next read => simp [Answers.reads, judged n read s] at u
    next =>
      obtain ⟨r, _, read, none_⟩ := u
      obtain ⟨v, h⟩ := known _ (failed.1 r read) (bad.1 r read)
      simp [Store.answers, h] at none_

end

theorem accepts_iff (q : Question) (R : Nat) : q.Accepts R ↔ ¬ ahead q R = true := by
  unfold Question.Accepts ahead
  cases q.floor <;> simp

/-- What a result of `evaluate` says about the reads made, `Q` being any that
agree with the store on them. -/
structure Says (St : Store) (limit : Nat) (q : Question) (R : Nat) (Q : Reads) : Prop where
  member : ∀ T, (evaluate St limit q R).result = .member T →
    T = R ∧ q.Accepts R ∧ (evaluate St limit q R).limited = false ∧
      Q.DecidedIn q.set q.subject ∧ Q.Cites q.set q.subject (evaluate St limit q R).grounds
  notMember : ∀ T, (evaluate St limit q R).result = .notMember T →
    T = R ∧ q.Accepts R ∧ (evaluate St limit q R).limited = false ∧
      Q.DecidedOut q.set q.subject
  decides : Q.Decides q.set q.subject → q.Accepts R →
    (evaluate St limit q R).limited = false → (evaluate St limit q R).result.AnswersAt R
  retry : ∀ again, (evaluate St limit q R).result = .error again →
    (again = true ↔ anyFailed St (evaluate St limit q R).followed = true ∨ ¬ q.Accepts R)

theorem followed_eq (St : Store) (limit : Nat) (q : Question) (R : Nat) :
    (evaluate St limit q R).followed = (search St limit q R).1 ∧
      (evaluate St limit q R).limited = (search St limit q R).2 := by
  unfold evaluate
  dsimp only
  split
  · exact ⟨rfl, rfl⟩
  split
  · exact ⟨rfl, rfl⟩
  split
  · exact ⟨rfl, rfl⟩
  split <;> exact ⟨rfl, rfl⟩

theorem says (St : Store) (limit : Nat) (q : Question) (R : Nat) (Q : Reads)
    (agrees : Agrees Q St.answers (evaluate St limit q R).followed) : Says St limit q R Q := by
  rw [(followed_eq St limit q R).1] at agrees
  have spec := search_spec St limit q R
  simp only at spec
  obtain ⟨_, _, closes, limits⟩ := spec
  have accepts := accepts_iff q R
  by_cases late : ahead q R = true
  · have eq : evaluate St limit q R =
        ⟨.error true, [], (search St limit q R).1, (search St limit q R).2⟩ := by
      simp [evaluate, late]
    have no : ¬ q.Accepts R := fun h => accepts.1 h late
    refine ⟨fun T h => ?_, fun T h => ?_, fun _ h => (no h).elim, fun again h => ?_⟩
    · rw [eq] at h; cases h
    · rw [eq] at h; cases h
    · rw [eq] at h
      cases h
      exact ⟨fun _ => .inr no, fun _ => rfl⟩
  have yes : q.Accepts R := accepts.2 late
  have errorRetry : ∀ again, Result.error (anyFailed St (search St limit q R).1) = .error again →
      (again = true ↔ anyFailed St (search St limit q R).1 = true ∨ ¬ q.Accepts R) := by
    intro again h
    cases h
    exact ⟨.inl, fun h => h.resolve_right (· yes)⟩
  cases limited : (search St limit q R).2 with
  | true =>
    have eq : evaluate St limit q R = ⟨.error (anyFailed St (search St limit q R).1), [],
        (search St limit q R).1, true⟩ := by
      simp [evaluate, late, limited]
    refine ⟨fun T h => ?_, fun T h => ?_, fun _ _ h => ?_, fun again h => ?_⟩
    · rw [eq] at h; cases h
    · rw [eq] at h; cases h
    · rw [eq] at h; cases h
    · rw [eq] at h ⊢
      exact errorRetry again h
  | false =>
    have closed := closes late limited
    have decided := decided_iff closed agrees q.subject
    cases isIn : closureHas St.answers false (lowers St.answers q.subject
        (table St.answers (search St limit q R).1)) q.set with
    | true =>
      have eq : evaluate St limit q R = ⟨.member R,
          prune (derives St.answers q.subject (table St.answers (search St limit q R).1)
            (uppers St.answers q.subject (table St.answers (search St limit q R).1)) q.set)
            (returned St.answers (search St limit q R).1),
          (search St limit q R).1, false⟩ := by
        simp [evaluate, uppers, late, limited, isIn]
      have cites := prune_spec _ _ (derives_returned q.subject isIn)
      refine ⟨fun T h => ?_, fun T h => ?_, fun _ _ _ => ?_, fun again h => ?_⟩
      · rw [eq] at h ⊢
        cases h
        exact ⟨rfl, yes, rfl, decided.1.1 isIn,
          grounds_of_derives closed agrees _ _ cites.2 cites.1⟩
      · rw [eq] at h; cases h
      · rw [eq]; exact .inl rfl
      · rw [eq] at h; cases h
    | false =>
      have notIn : ¬ Q.DecidedIn q.set q.subject := fun h => by
        rw [decided.1.2 h] at isIn
        cases isIn
      cases isUp : closureHas St.answers true (uppers St.answers q.subject
          (table St.answers (search St limit q R).1)) q.set with
      | false =>
        have eq : evaluate St limit q R =
            ⟨.notMember R, [], (search St limit q R).1, false⟩ := by
          unfold uppers at isUp
          simp [evaluate, late, limited, isIn, isUp]
        refine ⟨fun T h => ?_, fun T h => ?_, fun _ _ _ => ?_, fun again h => ?_⟩
        · rw [eq] at h; cases h
        · rw [eq] at h ⊢
          cases h
          refine ⟨rfl, yes, rfl, fun up => ?_⟩
          rw [decided.2.2 up] at isUp
          cases isUp
        · rw [eq]; exact .inr rfl
        · rw [eq] at h; cases h
      | true =>
        have eq : evaluate St limit q R = ⟨.error (anyFailed St (search St limit q R).1), [],
            (search St limit q R).1, false⟩ := by
          simp [evaluate, late, limited, isIn, show closureHas St.answers true
              (bound St.answers q.subject true (table St.answers (search St limit q R).1)
                (lowers St.answers q.subject (table St.answers (search St limit q R).1))) q.set
              = _ from isUp]
        refine ⟨fun T h => ?_, fun T h => ?_, fun decides _ _ => ?_, fun again h => ?_⟩
        · rw [eq] at h; cases h
        · rw [eq] at h; cases h
        · rcases decides with h | h
          · exact (notIn h).elim
          · exact (h (decided.2.1 isUp)).elim
        · rw [eq] at h ⊢
          exact errorRetry again h

/-- The call an evaluation makes. `recorded` says whether the event was, and `S`
fills in what the reads not made, and those that gave no answer, would have
returned. -/
def call (St : Store) (limit : Nat) (q : Question) (R : Nat) (recorded : Bool) (S : Snapshot)
    (completes : S.Completes (made St (evaluate St limit q R).followed)) : Call where
  question := q
  revision := some R
  reads := S
  got := got St (evaluate St limit q R).followed S
  completes := completes_got completes
  judged := got_judged _ _ _
  failedRead := anyFailed St (evaluate St limit q R).followed = true
  badData := anyBad St (evaluate St limit q R).followed = true
  unknown failed bad :=
    got_of_all_known (Bool.eq_false_iff.2 failed) (Bool.eq_false_iff.2 bad) completes
  unread := fun none_ => (nomatch none_)
  limited := (evaluate St limit q R).limited = true
  recorded := recorded = true
  result := if recorded then (evaluate St limit q R).result else .error true
  grounds := (evaluate St limit q R).grounds

/-- Every call the evaluator can make, over every store. -/
def Calls (c : Call) : Prop :=
  ∃ St limit q R recorded S completes, c = call St limit q R recorded S completes

theorem call_accepts (St : Store) (limit : Nat) (q : Question) (R : Nat) (recorded : Bool)
    (S : Snapshot) (completes : S.Completes (made St (evaluate St limit q R).followed)) :
    (call St limit q R recorded S completes).Accepts ↔ q.Accepts R :=
  ⟨fun ⟨_, at_, accepts⟩ => by cases at_; exact accepts, fun accepts => ⟨R, rfl, accepts⟩⟩

theorem verdict_recorded {recorded : Bool} {r verdict : Result} {T : Nat}
    (v : verdict = .member T ∨ verdict = .notMember T)
    (h : (if recorded then r else .error true) = verdict) : recorded = true ∧ r = verdict := by
  cases recorded with
  | true => exact ⟨rfl, h⟩
  | false => rcases v with rfl | rfl <;> cases h

/-- What each verdict comes with gives G1, G2, G3, G4 and G6. -/
theorem meets_of_verdicts {C : Call → Prop}
    (facts : ∀ c, C c →
      (∀ T, c.result = .member T → (c.revision = some T ∧ c.question.Accepts T) ∧ ¬ c.limited ∧
        c.recorded ∧ c.got.DecidedIn c.question.set c.question.subject ∧ c.Cites) ∧
      (∀ T, c.result = .notMember T → (c.revision = some T ∧ c.question.Accepts T) ∧
        ¬ c.limited ∧ c.recorded ∧ c.got.DecidedOut c.question.set c.question.subject)) :
    Sound C ∧ Complete C ∧ Grounded C ∧ Latest C ∧ NoGuesses C := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c hc T h
    exact Reads.decidedIn_in c.completes ((facts c hc).1 T h).2.2.2.1
  · intro c hc T h
    exact Reads.decidedOut_out c.completes ((facts c hc).2 T h).2.2.2
  · intro c hc T h
    exact ((facts c hc).1 T h).2.2.2.2
  · intro c hc T h
    rcases h with h | h
    · exact ((facts c hc).1 T h).1
    · exact ((facts c hc).2 T h).1
  · intro c hc
    refine ⟨fun T h S hS => Reads.decidedIn_in hS ((facts c hc).1 T h).2.2.2.1,
      fun T h S hS => Reads.decidedOut_out hS ((facts c hc).2 T h).2.2.2, fun T h => ?_⟩
    rcases h with h | h
    · exact ⟨((facts c hc).1 T h).2.1, ((facts c hc).1 T h).2.2.1⟩
    · exact ⟨((facts c hc).2 T h).2.1, ((facts c hc).2 T h).2.2.1⟩

/-- The evaluator's calls meet G1, G2, G3, G4, G6, G9 and G14, over every store,
limit, question and revision. -/
theorem meets : Meets Calls := by
  have facts : ∀ c, Calls c →
      (∀ T, c.result = .member T → (c.revision = some T ∧ c.question.Accepts T) ∧ ¬ c.limited ∧
        c.recorded ∧ c.got.DecidedIn c.question.set c.question.subject ∧ c.Cites) ∧
      (∀ T, c.result = .notMember T → (c.revision = some T ∧ c.question.Accepts T) ∧
        ¬ c.limited ∧ c.recorded ∧ c.got.DecidedOut c.question.set c.question.subject) := by
    rintro _ ⟨St, limit, q, R, recorded, S, completes, rfl⟩
    have sound := says St limit q R (got St (evaluate St limit q R).followed S) (got_agrees _ _ _)
    refine ⟨fun T h => ?_, fun T h => ?_⟩
    · obtain ⟨rec, h⟩ := verdict_recorded (.inl rfl) h
      obtain ⟨rfl, accepts, limit, isIn, cites⟩ := sound.member T h
      exact ⟨⟨rfl, accepts⟩, Bool.eq_false_iff.1 limit, rec, isIn, cites⟩
    · obtain ⟨rec, h⟩ := verdict_recorded (.inr rfl) h
      obtain ⟨rfl, accepts, limit, isOut⟩ := sound.notMember T h
      exact ⟨⟨rfl, accepts⟩, Bool.eq_false_iff.1 limit, rec, isOut⟩
  obtain ⟨g1, g2, g3, g4, g6⟩ := meets_of_verdicts facts
  refine ⟨g1, g2, g3, g4, g6, ?_, ?_⟩
  · rintro _ ⟨St, limit, q, R, recorded, S, completes, rfl⟩ T decides at_ accepts unlimited rec
    cases at_
    have sound := says St limit q R (got St (evaluate St limit q R).followed S) (got_agrees _ _ _)
    change recorded = true at rec
    change (if recorded then (evaluate St limit q R).result else .error true).AnswersAt R
    rw [ite_eq_left rec]
    exact sound.decides decides accepts (Bool.eq_false_iff.2 unlimited)
  · rintro _ ⟨St, limit, q, R, recorded, S, completes, rfl⟩ again h
    have sound := says St limit q R (made St (evaluate St limit q R).followed) (made_agrees _ _)
    cases recorded with
    | false =>
      cases h
      exact ⟨fun _ => .inr (.inr Bool.false_ne_true), fun _ => rfl⟩
    | true =>
      rw [Call.ahead_iff (R := R) rfl]
      refine (sound.retry again h).trans ⟨fun x => x.imp id .inl, fun x => ?_⟩
      rcases x with x | x | x
      · exact .inl x
      · exact .inr x
      · exact (x rfl).elim

/-- Any store and question have a call, so `meets` leaves none out. -/
theorem has_call (St : Store) (limit : Nat) (q : Question) (R : Nat) (recorded : Bool) :
    ∃ S completes, Calls (call St limit q R recorded S completes) :=
  ⟨_, Reads.least_completes _, St, limit, q, R, recorded, _, _, rfl⟩

/-! ## Beyond `Meets` -/

/-- G3 and G6 on the reads actually made, with nothing supposed for a skipped
one: a member verdict's grounds are facts the reads made returned, and grounds
whatever any other read would return, and either verdict holds in every
completion of the reads made. -/
theorem verdicts_from_reads_made (St : Store) (limit : Nat) (q : Question) (R : Nat) :
    let out := evaluate St limit q R
    let Q := made St out.followed
    (∀ T, out.result = .member T → Q.Cites q.set q.subject out.grounds ∧
      ∀ S : Snapshot, S.Completes Q → S.In q.set q.subject) ∧
    (∀ T, out.result = .notMember T → ∀ S : Snapshot, S.Completes Q → S.Out q.set q.subject) := by
  have sound := says St limit q R (made St (evaluate St limit q R).followed) (made_agrees _ _)
  exact ⟨fun T h => ⟨(sound.member T h).2.2.2.2,
      fun _ c => Reads.decidedIn_in c (sound.member T h).2.2.2.1⟩,
    fun T h _ c => Reads.decidedOut_out c (sound.notMember T h).2.2.2⟩

/-- An error with no failed read, bad data, token ahead or passed limit is over a
subject that is contradictory in every completion of the reads made. -/
theorem contradictory_of_error {St : Store} {limit : Nat} {q : Question} {R : Nat} {S : Snapshot}
    {again : Bool} (error : (evaluate St limit q R).result = .error again)
    (failed : anyFailed St (evaluate St limit q R).followed = false)
    (bad : anyBad St (evaluate St limit q R).followed = false) (accepts : q.Accepts R)
    (limited : (evaluate St limit q R).limited = false)
    (c : S.Completes (made St (evaluate St limit q R).followed)) :
    S.Contradictory q.set q.subject := by
  refine Classical.not_not.1 fun no => ?_
  have sound := says St limit q R (got St (evaluate St limit q R).followed S) (got_agrees _ _ _)
  have answered := sound.decides (got_of_all_known failed bad c ▸ (S.decides_of _ _).2 no)
    accepts limited
  rcases answered with a | a <;> cases a.symm.trans error

/-- G7: at most `limit` subjectsets are followed, none twice. Following each
costs at most a read of its rule and one of its facts, and as many again for each
`(t, q)` in its rule. Judging adds at most a read of a rule for each subjectset in
the facts read. -/
theorem reads_bounded (St : Store) (limit : Nat) (q : Question) (R : Nat) (k : Nat)
    (vias : ∀ n ∈ (evaluate St limit q R).followed, (sources St.answers [n]).length ≤ k) :
    let V := (evaluate St limit q R).followed
    V.Nodup ∧ V.length ≤ limit ∧
      (ruleReads St.answers V).length ≤ limit * (k + 1) + (judgeReads St.answers V).length ∧
      (factReads St.answers V).length ≤ limit * (k + 1) := by
  have spec := search_spec St limit q R
  simp only at spec
  dsimp only
  rw [(followed_eq St limit q R).1] at vias ⊢
  generalize (search St limit q R).1 = V at spec vias ⊢
  have source : (sources St.answers V).length ≤ V.length * k := by
    clear spec
    induction V with
    | nil => simp [sources]
    | cons n V ih =>
      have head := vias n List.mem_cons_self
      have ih := ih fun m hm => vias m (List.mem_cons_of_mem _ hm)
      simp only [sources, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.length_append, List.length_cons] at head ih ⊢
      rw [Nat.succ_mul]
      omega
  have most : V.length * (k + 1) ≤ limit * (k + 1) := Nat.mul_le_mul_right _ spec.2.1
  have split : V.length * (k + 1) = V.length * k + V.length := Nat.mul_succ _ _
  refine ⟨spec.1, spec.2.1, ?_, ?_⟩
  · simp only [ruleReads, List.length_append]
    omega
  · have own := List.length_filter_le
      (fun m => (St.answers.rewrite m).any (·.parts.contains .this)) V
    have other := List.length_filter_le (St.answers.rule · != some none) (sources St.answers V)
    simp only [factReads, List.length_append]
    omega

/-- Judging reads no more rules under a subjectset than facts were read there. -/
theorem named_le (St : Store) {n : Subjectset} {l : List (Subject × Nat)}
    (read : St.facts n = .ok l) : (St.answers.named n).length ≤ l.length := by
  simp only [Store.answers, read, Read.known, Option.getD_some]
  exact List.length_filterMap_le _ _

/-- The limit is passed only if every closed set of subjectsets is larger. -/
theorem limited_only_when_passed (St : Store) (limit : Nat) (q : Question) (R : Nat)
    (h : (evaluate St limit q R).limited = true) (W : List Subjectset)
    (closed : Closed St.answers q.set W) : limit < W.length := by
  have spec := search_spec St limit q R
  rw [(followed_eq St limit q R).2] at h
  exact (spec.2.2.2 h).2 W closed

/-- With finitely many facts and relations, a limit of the number of subjectsets
`Finite.lean` lists as reachable is never passed. -/
theorem limit_never_passed (St : Store) (S : Snapshot) (L : S.Listing)
    (rules : ∀ n r, St.answers.rule n = some r → S.rule n = r)
    (stored : ∀ n l, St.answers.facts n = some l → ∀ u ∈ l, S.facts n u)
    (q : Question) (R : Nat) (limit : Nat)
    (enough : (L.reachable q.set).length ≤ limit) :
    (evaluate St limit q R).limited = false := by
  have step : ∀ m, m ∈ L.reachable q.set ∧ m.object ∈ q.set.object :: L.named →
      ∀ x ∈ children St.answers m,
        x ∈ L.reachable q.set ∧ x.object ∈ q.set.object :: L.named := by
    rintro m ⟨_, object⟩ x hx
    simp only [children, List.mem_flatMap, Option.mem_toList] at hx
    obtain ⟨r, hr, e, he, lead⟩ := hx
    have rule : S.rule m = some r := rules _ _ (rewrite_eq_some.1 hr)
    have facts : ∀ n l, St.answers.facts n = some l → ∀ u ∈ l, (n, u) ∈ L.facts := by
      intro n l hl u hu
      exact L.mem_facts n u (stored n l hl u hu)
    have dep : x ∈ L.dependencies m e ∧ x.object ∈ m.object :: L.named := by
      cases e with
      | this =>
        simp only [leads, List.mem_filterMap] at lead
        obtain ⟨u, hu, set⟩ := lead
        cases hl : St.answers.facts m with
        | none => simp [hl] at hu
        | some l =>
          have fact := facts m l hl u (by simpa [hl] using hu)
          cases u with
          | set y =>
            cases set
            exact ⟨List.mem_filterMap.2 ⟨_, fact, rfl⟩,
              List.mem_cons_of_mem _ (List.mem_filterMap.2 ⟨_, fact, rfl⟩)⟩
          | identity _ => cases set
          | resource _ => cases set
      | computed q =>
        simp only [leads, List.mem_singleton] at lead
        subst lead
        exact ⟨List.mem_singleton.2 rfl, List.mem_cons_self⟩
      | via t q =>
        simp only [leads] at lead
        split at lead
        · cases lead
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 lead
        obtain ⟨u, hu, names⟩ := List.mem_filterMap.1 hp
        cases hl : St.answers.facts ⟨m.object, t⟩ with
        | none => simp [hl] at hu
        | some l =>
          have named : p ∈ L.named := List.mem_filterMap.2
            ⟨_, facts _ l hl u (by simpa [hl] using hu), names⟩
          exact ⟨List.mem_map.2 ⟨p, named, rfl⟩, List.mem_cons_of_mem _ named⟩
      | union a b => cases lead
      | inter a b => cases lead
      | excl a b => cases lead
    have part : ∀ x, x ∈ L.dependencies m e → x ∈ L.dependencies m r := by
      intro x hx
      clear rule hr lead dep
      induction r with
      | this | computed _ | via _ _ =>
        simp only [Rewrite.parts, List.mem_singleton] at he
        exact he ▸ hx
      | union a b iha ihb | inter a b iha ihb | excl a b iha ihb =>
        simp only [Rewrite.parts, List.mem_cons, List.mem_append] at he
        rcases he with rfl | he | he
        · exact hx
        · exact List.mem_append_left _ (iha he)
        · exact List.mem_append_right _ (ihb he)
    refine ⟨List.mem_cons_of_mem _ (List.mem_flatMap.2
      ⟨m, L.mem_subjectsets object rule, by simpa [rule] using part x dep.1⟩), ?_⟩
    exact (List.mem_cons.1 dep.2).elim (· ▸ object) (List.mem_cons_of_mem _)
  let W := (L.reachable q.set).filter fun m => decide (m.object ∈ q.set.object :: L.named)
  have mem : ∀ {m}, m ∈ W ↔ m ∈ L.reachable q.set ∧ m.object ∈ q.set.object :: L.named := by
    simp [W]
  refine Bool.eq_false_iff.2 fun limited => ?_
  have larger := limited_only_when_passed St limit q R limited W
    ⟨mem.2 ⟨List.mem_cons_self, List.mem_cons_self⟩,
      fun m hm x hx => mem.2 (step m (mem.1 hm) x hx)⟩
  have : W.length ≤ (L.reachable q.set).length := List.length_filter_le _ _
  omega

/-! ## Only the reads made matter -/

/-- `B` gives the answers `A` does to the reads made for `V`. -/
structure Same (A B : Answers) (V : List Subjectset) : Prop where
  rule : ∀ m ∈ ruleReads A V, B.rule m = A.rule m
  facts : ∀ m ∈ factReads A V, B.facts m = A.facts m
  unjudged : ∀ m ∈ factReads A V, B.unjudged m = A.unjudged m
  named : ∀ m ∈ factReads A V, B.named m = A.named m

section
variable {A B : Answers} {V : List Subjectset}

theorem Same.rewrite (same : Same A B V) {m : Subjectset} (hm : m ∈ V) :
    B.rewrite m = A.rewrite m :=
  congrArg Option.join (same.rule m (followed_read hm))

theorem Same.children (same : Same A B V) {m : Subjectset} (hm : m ∈ V) :
    children B m = children A m := by
  unfold Evaluator.children
  rw [same.rewrite hm]
  cases hr : A.rewrite m with
  | none => rfl
  | some r =>
    simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine congrArg List.flatten (List.map_congr_left fun e he => ?_)
    have h : (m, e) ∈ table A V := mem_table.2 ⟨hm, r, hr, he⟩
    cases e with
    | this => simp only [leads, same.facts m (table_this h).2.1]
    | via t q =>
      simp only [leads, same.rule _ (table_via h).1]
      split
      · rfl
      next live => rw [same.facts _ ((table_via h).2 live)]
    | _ => rfl

theorem Same.sources (same : Same A B V) : sources B V = sources A V :=
  congrArg List.flatten (List.map_congr_left fun m hm => by rw [same.rewrite hm])

theorem Same.factReads (same : Same A B V) : factReads B V = factReads A V := by
  simp only [Evaluator.factReads, same.sources]
  congr 1
  · exact List.filter_congr fun m hm => by rw [same.rewrite hm]
  · exact List.filter_congr fun m hm => by rw [same.rule m (source_read hm)]

theorem Same.ruleReads (same : Same A B V) : ruleReads B V = ruleReads A V := by
  have judge : judgeReads B V = judgeReads A V := by
    unfold judgeReads
    rw [same.factReads]
    exact congrArg List.flatten (List.map_congr_left same.named)
  simp only [Evaluator.ruleReads, same.sources, judge]

theorem Same.table (same : Same A B V) : table B V = table A V :=
  congrArg List.flatten (List.map_congr_left fun m hm => by rw [same.rewrite hm])

theorem Same.returned (same : Same A B V) : returned B V = returned A V := by
  simp only [Evaluator.returned, same.factReads]
  refine congrArg (fun l : List FactList => l.flatten.eraseDups)
    (List.map_congr_left fun m hm => ?_)
  have rewrite : B.rewrite m = A.rewrite m := congrArg Option.join (same.rule m (rule_read hm))
  rw [rewrite, same.facts m hm, same.unjudged m hm]

theorem Same.of_cons {m : Subjectset} (same : Same A B (m :: V)) : Same A B V := by
  have source : ∀ x ∈ Evaluator.sources A V, x ∈ Evaluator.sources A (m :: V) := by
    intro x hx
    simp only [Evaluator.sources, List.flatMap_cons, List.mem_append]
    exact .inr hx
  have read : ∀ x ∈ Evaluator.factReads A V, x ∈ Evaluator.factReads A (m :: V) := by
    intro x hx
    simp only [Evaluator.factReads, List.mem_append, List.mem_filter] at hx ⊢
    exact hx.imp (fun h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩) fun h => ⟨source x h.1, h.2⟩
  refine ⟨fun x hx => same.rule x ?_, fun x hx => same.facts x (read x hx),
    fun x hx => same.unjudged x (read x hx), fun x hx => same.named x (read x hx)⟩
  simp only [Evaluator.ruleReads, Evaluator.judgeReads, List.mem_append, List.mem_flatMap] at hx ⊢
  rcases hx with (h | h) | ⟨y, hy, named⟩
  · exact .inl (.inl (List.mem_cons_of_mem _ h))
  · exact .inl (.inr (source x h))
  · exact .inr ⟨y, read y hy, named⟩

theorem Same.next (same : Same A B V) (n : Subjectset) : next B n V = next A n V := by
  unfold Evaluator.next needed
  rw [show V.flatMap (Evaluator.children B) = V.flatMap (Evaluator.children A) from
    congrArg List.flatten (List.map_congr_left fun m hm => same.children hm)]

theorem explore_same (n : Subjectset) (limit : Nat) (V : List Subjectset)
    (same : Same A B (explore A n limit V).1) :
    Same A B V ∧ explore B n limit V = explore A n limit V := by
  induction limit generalizing V with
  | zero => exact ⟨same, congrArg (V, Option.isSome ·) (Same.next same n)⟩
  | succ limit ih =>
    unfold explore at same ⊢
    cases found : next A n V with
    | none =>
      rw [found] at same
      exact ⟨same, by rw [Same.next same n, found]⟩
    | some m =>
      rw [found] at same
      have := ih (m :: V) same
      exact ⟨this.1.of_cons, by rw [this.1.of_cons.next n, found]; exact this.2⟩

end

/-- The outcome rests on the reads made alone: a store that gives the same to
each of them has the same outcome, whatever it gives to any other. -/
theorem only_reads_made (St Tt : Store) (limit : Nat) (q : Question) (R : Nat)
    (rule : ∀ n ∈ ruleReads St.answers (evaluate St limit q R).followed, Tt.rule n = St.rule n)
    (facts : ∀ n ∈ factReads St.answers (evaluate St limit q R).followed,
      Tt.facts n = St.facts n) :
    evaluate Tt limit q R = evaluate St limit q R := by
  have same : Same St.answers Tt.answers (evaluate St limit q R).followed := by
    have rules : ∀ n ∈ ruleReads St.answers (evaluate St limit q R).followed,
        ∀ w, Tt.passes w n = St.passes w n := by
      intro n h w
      simp only [Store.passes, rule n h]
    have judged : ∀ n ∈ factReads St.answers (evaluate St limit q R).followed,
        ∀ f ∈ (St.facts n).known.getD [],
          Tt.counts n f = St.counts n f ∧ Tt.mayCount n f = St.mayCount n f := by
      intro n h f hf
      have each : ∀ r ∈ refersTo n f.1, Tt.passes f.2 r = St.passes f.2 r := by
        intro r hr
        refine rules r ?_ _
        rcases List.mem_cons.1 hr with rfl | hr
        · exact rule_read h
        · exact List.mem_append_right _ (List.mem_flatMap.2
            ⟨n, h, List.mem_filterMap.2 ⟨f, hf, Option.mem_toList.1 hr⟩⟩)
      have every : ∀ test : Option Bool → Bool,
          ((refersTo n f.1).all fun r => test (Tt.passes f.2 r)) =
            (refersTo n f.1).all fun r => test (St.passes f.2 r) := by
        intro test
        rw [Bool.eq_iff_iff]
        simp only [List.all_eq_true]
        exact forall_congr' fun r => forall_congr' fun hr => by rw [each r hr]
      exact ⟨every (· == some true), every (· != some false)⟩
    have may : ∀ n ∈ factReads St.answers (evaluate St limit q R).followed,
        ((St.facts n).known.getD []).filter (Tt.mayCount n) =
          ((St.facts n).known.getD []).filter (St.mayCount n) :=
      fun n h => List.filter_congr fun f hf => (judged n h f hf).2
    refine ⟨fun n h => ?_, fun n h => ?_, fun n h => ?_, fun n h => ?_⟩
    · simp only [Store.answers, rule n h]
    · have eq := may n h
      simp only [Store.answers, facts n h]
      cases known : (St.facts n).known with
      | none => rfl
      | some l => simp only [known, Option.getD_some] at eq; simp only [Option.map_some, eq]
    · funext s
      have counted : (((St.facts n).known.getD []).any fun f => f.1 == s && Tt.counts n f) =
          ((St.facts n).known.getD []).any fun f => f.1 == s && St.counts n f := by
        rw [Bool.eq_iff_iff]
        simp only [List.any_eq_true]
        exact exists_congr fun f => and_congr_right fun hf => by rw [(judged n h f hf).1]
      simp only [Store.answers, facts n h, may n h, counted]
    · simp only [Store.answers, facts n h]
  have closes := (search_spec St limit q R).2.2.1
  rw [(followed_eq St limit q R).1] at rule facts same
  have searched : search Tt limit q R = search St limit q R := by
    unfold search at same ⊢
    split
    · rfl
    next late =>
      rw [ite_eq_right late] at same
      exact (explore_same _ _ _ same).2
  have failed : anyFailed Tt (search St limit q R).1 = anyFailed St (search St limit q R).1 := by
    unfold anyFailed
    rw [same.ruleReads, same.factReads, Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, List.any_eq_true]
    grind
  unfold evaluate
  simp only [searched, failed]
  split
  · rfl
  next late =>
  split
  · rfl
  next unlimited =>
  have closed := closes late (Bool.eq_false_iff.2 unlimited)
  generalize (search St limit q R).1 = V at same closed
  have closed' : Closed Tt.answers q.set V :=
    ⟨closed.root, fun m hm => same.children hm ▸ closed.children m hm⟩
  have agrees : Agrees St.answers.reads St.answers V :=
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have agrees' : Agrees St.answers.reads Tt.answers V :=
    ⟨fun m hm => (same.rule m (same.ruleReads ▸ hm)).symm, fun m hm => by
      simp only [Answers.reads, same.facts m (same.factReads ▸ hm)], fun m hm => by
      simp only [Answers.reads, same.unjudged m (same.factReads ▸ hm)]⟩
  have decided := decided_iff closed agrees q.subject
  have decided' := decided_iff closed' agrees' q.subject
  have isIn := Bool.eq_iff_iff.2 (decided'.1.trans decided.1.symm)
  have isUp := Bool.eq_iff_iff.2 (decided'.2.trans decided.2.symm)
  have derived := funext fun g => Bool.eq_iff_iff.2
    ((derives_iff closed' agrees' q.subject g).trans (derives_iff closed agrees q.subject g).symm)
  simp only [uppers, same.table] at isIn isUp derived
  simp only [same.table, same.returned, isIn, isUp, derived]

/-- G11, G9: a name with no rule gets not member, whether Sungma once had it or
never did. The result carries nothing else, by its type. -/
theorem no_rule_is_not_member (St : Store) (limit : Nat) (q : Question) (R : Nat)
    (none_ : St.rule q.set = .ok none) (accepts : q.Accepts R) (some_ : 0 < limit) :
    (evaluate St limit q R).result = .notMember R := by
  have rule : St.answers.rule q.set = some none := by simp [Store.answers, none_, Read.known]
  have late : ¬ ahead q R = true := (accepts_iff q R).1 accepts
  obtain ⟨more, rfl⟩ : ∃ k, limit = k + 1 := ⟨limit - 1, by omega⟩
  have rewrite : St.answers.rewrite q.set = none := by simp [Answers.rewrite, rule]
  have followed : search St (more + 1) q R = ([q.set], false) := by
    have step : explore St.answers q.set (more + 1) [] =
        explore St.answers q.set more [q.set] := by
      rw [explore]
      simp [next, needed]
    have done : explore St.answers q.set more [q.set] = ([q.set], false) := by
      cases more <;> simp [explore, next, needed, children, rewrite]
    simp [search, late, step, done]
  simp [evaluate, late, followed, closureHas, rule]

end Evaluator

end SungmaCheck
