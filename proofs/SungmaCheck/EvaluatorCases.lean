import SungmaCheck.Evaluator
import SungmaCheck.ReadsCases

/-!
# The evaluator on the edge cases

The evaluator run on the document's own rules and facts. Every question is at
revision 1 unless the case turns on revisions, with no floor, a limit of 10
unless the case is about the limit, and an event that is recorded.
-/

namespace SungmaCheck.Cases

open Guarantees Evaluator

deriving instance DecidableEq for Result

/-- A store with the rules of `rules`, each at epoch 0, and the facts `F`, each
written at 0, where reading the facts of a `lost` relation fails. -/
def store (rules : Subjectset → Option Rewrite) (F : Facts) (lost : String := "") : Store :=
  ⟨fun n => .ok ((rules n).map (·, 0)),
    fun n => if n.relation = lost then .failed
      else .ok ((F.filter (·.1 == n)).map fun f => (f.2, 0))⟩

def run (St : Store) (n : Subjectset) (s : Subject) (limit : Nat := 10) (R : Nat := 1) : Outcome :=
  evaluate St limit ⟨n, s, none⟩ R

/-- E2: both the subjectset and its member are members, with the facts that make
them so as grounds. -/
theorem e2_evaluated :
    (run (store rules e2) (viewers file) alice).result = .member 1 ∧
      (run (store rules e2) (viewers file) alice).grounds = e2.reverse ∧
      (run (store rules e2) (viewers file) (.set (members eng))).result = .member 1 ∧
      (run (store rules e2) (viewers file) (.set (members eng))).grounds =
        [(viewers file, .set (members eng))] := by
  decide

/-- E3: bob is out, and the subjectset he is in is still in. -/
theorem e3_evaluated :
    (run (store rules e3) (viewers file) bob).result = .notMember 1 ∧
      (run (store rules e3) (viewers file) (.set (members eng))).result = .member 1 := by
  decide

/-- E12: neither subjectset of a ring holds an identity, and each holds itself. -/
theorem e12_evaluated :
    (run (store rules ring) (members ga) alice).result = .notMember 1 ∧
      (run (store rules ring) (members gb) alice).result = .notMember 1 ∧
      (run (store rules ring) (members gb) (.set (members gb))).result = .member 1 ∧
      (run (store rules ring) (members ga) (.set (members ga))).result = .member 1 := by
  decide

/-- E12: once one subjectset of the ring holds alice, both do. -/
theorem e12_evaluated_with_a_member :
    (run (store rules ((members gb, alice) :: ring)) (members ga) alice).result = .member 1 ∧
      (run (store rules ((members gb, alice) :: ring)) (members gb) alice).result =
        .member 1 := by
  decide

/-- E15: an error for either, which says not to retry. -/
theorem e15_evaluated :
    (run (store rules e15) (viewers file) alice).result = .error false ∧
      (run (store rules e15) (banned file) alice).result = .error false := by
  decide

/-- E16: bob isn't touched by the cycle. -/
theorem e16_evaluated : (run (store rules e15) (viewers file) bob).result = .notMember 1 := by
  decide

/-- E23: a failed read that doesn't matter. -/
theorem e23_evaluated :
    (run (store (flatRules editorOrOwner) e23 "editor") (viewers file) alice).result =
        .member 1 ∧
      (run (store (flatRules editorAndOwner) e23 "editor") (viewers file) bob).result =
        .notMember 1 ∧
      (run (store (flatRules editorNotBanned) e23 "editor") (viewers file) alice).result =
        .notMember 1 := by
  decide

/-- E24: a failed read that does, so an error that says to retry. -/
theorem e24_evaluated :
    (run (store (flatRules ownerNotBanned) e24 "banned") (viewers file) alice).result =
      .error true := by
  decide

/-- The chain `team:eng#member`, `team:a#member`, `team:b#member`, with alice at
its end. -/
def chain : Facts :=
  [(members eng, .set (members ga)), (members ga, .set (members gb)), (members gb, alice)]

/-- E25: a chain longer than the limit gives an error, which says not to retry,
and a limit long enough gives the verdict. -/
theorem e25_evaluated :
    (run (store rules chain) (members eng) alice 2).result = .error false ∧
      (run (store rules chain) (members eng) alice 2).limited = true ∧
      (run (store rules chain) (members eng) alice 3).result = .member 1 := by
  decide

/-- E26: a fact settles the cycle, and Check answers both. -/
theorem e26_evaluated :
    (run (store rules e26) (viewers file) alice).result = .notMember 1 ∧
      (run (store rules e26) (banned file) alice).result = .member 1 := by
  decide

/-- `viewer` is `this ! (parent, q)`, and no resource has a `q`. -/
def noQ (n : Subjectset) : Option Rewrite := (noSuchParent.rule n).join

/-- E35: the reads don't decide alice, and this evaluator gives the error that
G6 allows. -/
theorem e35_evaluated :
    (run (store noQ [(viewers file, alice)] "parent") (viewers file) alice).result =
      .error true := by
  decide

/-- E36: a failed read that only seems not to matter, and with the fact it could
have returned, a contradictory subject. -/
theorem e36_evaluated :
    (run (store (flatRules editorOrOwnerNotEditor) e24 "editor") (viewers file) alice).result =
        .error true ∧
      (run (store (flatRules editorOrOwnerNotEditor) e36) (viewers file) alice).result =
        .error false := by
  decide

/-- E38: no grounds to cite without `parent`, and with what it could have
returned, a member on grounds that hold that fact. -/
theorem e38_evaluated :
    (run (store (flatRules eitherWay) e38 "parent") (viewers file) alice).result =
        .error true ∧
      (run (store (flatRules eitherWay) e38Led) (viewers file) alice).result = .member 1 ∧
      (parents file, .resource specs) ∈
        (run (store (flatRules eitherWay) e38Led) (viewers file) alice).grounds := by
  decide

/-! ## Judging what is stored -/

/-- What a read of one relation gives: it is retired, it couldn't be read, or it
is live with an epoch. -/
inductive Relation where
  | retired
  | unread
  | since (epoch : Nat)

/-- A store with the rules of `rules` at epoch 0, apart from the relation of
`varied`, and the facts `F`, each with the revision it was written at. -/
def judging (rules : Subjectset → Option Rewrite) (member : Relation)
    (F : List (Subjectset × Subject × Nat)) (varied : Subjectset := members eng) : Store :=
  ⟨fun n => if n = varied then
      match member with
      | .retired => .ok none
      | .unread => .failed
      | .since e => .ok (some (.this, e))
    else .ok ((rules n).map (·, 0)),
    fun n => .ok ((F.filter (·.1 == n)).map (·.2))⟩

def engMembers : Subject := .set (members eng)

def viewedByEng : List (Subjectset × Subject × Nat) := [(viewers file, engMembers, 12)]

/-- The failed read of `member` could have shown it retired, so the fact is
unknown and Check gives an error, which says to retry. -/
theorem unread_subject_relation_gives_error :
    (run (judging (flatRules .this) .unread viewedByEng) (viewers file) engMembers).result =
      .error true := by
  decide

/-- `viewer` is `owner ! banned`, and each binds the subjectset. -/
def ownedAndBanned : List (Subjectset × Subject × Nat) :=
  [(owners file, engMembers, 30), (banned file, engMembers, 12)]

/-- The same on both sides of a `!`. The fact on the excluded side is the older
one, so the unread relation could make it orphaned and the other count: an error.
With the relation read, its epoch or its retirement settles it. -/
theorem unread_on_both_sides_of_exclusion :
    let at_ (member : Relation) :=
      (run (judging (flatRules ownerNotBanned) member ownedAndBanned) (viewers file) engMembers
        (R := 40)).result
    at_ .unread = .error true ∧ at_ (.since 20) = .member 40 ∧
      at_ (.since 10) = .notMember 40 ∧ at_ .retired = .notMember 40 := by
  decide

/-- An orphaned fact never counts, and a live one in the same answer does. -/
theorem orphaned_beside_live :
    let St := judging (flatRules .this) .retired
      ((viewers file, alice, 12) :: viewedByEng)
    (run St (viewers file) alice).result = .member 1 ∧
      (run St (viewers file) alice).grounds = [(viewers file, alice)] ∧
      (run St (viewers file) engMembers).result = .notMember 1 ∧
      (run St (viewers file) alice).followed = [viewers file] := by
  decide

/-- A fact known to count still gives member beside an unjudged one, which leaves
others undecided. -/
theorem known_beside_unjudged :
    let St := judging (flatRules .this) .unread ((viewers file, alice, 12) :: viewedByEng)
    (run St (viewers file) alice).result = .member 1 ∧
      (run St (viewers file) alice).grounds = [(viewers file, alice)] ∧
      (run St (viewers file) bob).result = .error true := by
  decide

/-- E18: the fact written at 12 counts at 15, not at 25 where its relation is
retired, and not at 35 where another of the same name, introduced at 30, is
live. -/
theorem e18_evaluated :
    let at_ (R : Nat) (member : Relation) :=
      (run (judging (flatRules .this) member [(members eng, alice, 12)]) (members eng)
        alice (R := R)).result
    at_ 15 (.since 10) = .member 15 ∧ at_ 25 .retired = .notMember 25 ∧
      at_ 35 (.since 30) = .notMember 35 := by
  decide

/-- `member` was introduced at 30, and `team:eng#member@dave` written at 31.
`written` is when the fact binding the subjectset to `viewer` was. -/
def e29 (written : Nat) : Store :=
  judging (flatRules .this) (.since 30)
    [(viewers file, engMembers, written), (members eng, dave, 31)]

/-- E29: written at 12, the fact refers to the first `member`, so neither dave
nor the subjectset is in. Written again at 36, it refers to the second. -/
theorem e29_evaluated :
    (run (e29 12) (viewers file) dave (R := 35)).result = .notMember 35 ∧
      (run (e29 12) (viewers file) engMembers (R := 35)).result = .notMember 35 ∧
      (run (e29 36) (viewers file) dave (R := 40)).result = .member 40 ∧
      (run (e29 36) (viewers file) engMembers (R := 40)).result = .member 40 := by
  decide

/-- E29 on the excluded side of a `!`, where an orphaned fact adds members. -/
theorem e29_evaluated_excluded :
    let St (written : Nat) := judging (flatRules ownerNotBanned) (.since 30)
      [(owners file, dave, 12), (banned file, engMembers, written), (members eng, dave, 31)]
    (run (St 12) (viewers file) dave (R := 35)).result = .member 35 ∧
      (run (St 36) (viewers file) dave (R := 40)).result = .notMember 40 := by
  decide

/-- E7 with `viewer` as `(parent, q)`: the parent fact names
`folder:specs#owner`, so it counts only while that relation is the one it was
written for, though only the resource is used. -/
theorem parent_fact_judged :
    let St (owner : Relation) := judging (flatRules (.via "parent" "q")) owner
      [(parents file, .set (owners specs), 12), (⟨specs, "q"⟩, alice, 12)] (owners specs)
    let at_ (owner : Relation) := (run (St owner) (viewers file) alice (R := 40)).result
    at_ (.since 10) = .member 40 ∧ at_ .retired = .notMember 40 ∧
      at_ (.since 30) = .notMember 40 ∧ at_ .unread = .error true := by
  decide

end SungmaCheck.Cases
