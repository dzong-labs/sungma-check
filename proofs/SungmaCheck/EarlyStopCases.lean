import SungmaCheck.EarlyStop
import SungmaCheck.EvaluatorCases

/-!
# The evaluator that stops early, on the edge cases

The cases of `EvaluatorCases.lean`, and those that show what is read. A limit of
10 facts unless the case is about the limit, and fuel that doesn't run out.
-/

namespace SungmaCheck.Cases.Early

open Guarantees EarlyStop

def run (St : Store) (n : Subjectset) (s : Subject) (limit : Nat := 10) (R : Nat := 1) : Outcome :=
  evaluate St limit 20 ⟨n, s, none⟩ R

/-- E2, with the facts that make each a member as grounds. -/
theorem e2_evaluated :
    (run (store rules e2) (viewers file) alice).result = .member 1 ∧
      (run (store rules e2) (viewers file) alice).grounds =
        [(viewers file, .set (members eng)), (members eng, alice)] ∧
      (run (store rules e2) (viewers file) (.set (members eng))).result = .member 1 ∧
      (run (store rules e2) (viewers file) (.set (members eng))).grounds =
        [(viewers file, .set (members eng))] := by
  decide

theorem e3_evaluated :
    (run (store rules e3) (viewers file) bob).result = .notMember 1 ∧
      (run (store rules e3) (viewers file) (.set (members eng))).result = .member 1 := by
  decide

theorem e12_evaluated :
    (run (store rules ring) (members ga) alice).result = .notMember 1 ∧
      (run (store rules ring) (members gb) alice).result = .notMember 1 ∧
      (run (store rules ring) (members gb) (.set (members gb))).result = .member 1 ∧
      (run (store rules ring) (members ga) (.set (members ga))).result = .member 1 := by
  decide

theorem e12_evaluated_with_a_member :
    (run (store rules ((members gb, alice) :: ring)) (members ga) alice).result = .member 1 ∧
      (run (store rules ((members gb, alice) :: ring)) (members gb) alice).result =
        .member 1 := by
  decide

theorem e15_evaluated :
    (run (store rules e15) (viewers file) alice).result = .error false ∧
      (run (store rules e15) (banned file) alice).result = .error false := by
  decide

theorem e16_evaluated : (run (store rules e15) (viewers file) bob).result = .notMember 1 := by
  decide

theorem e23_evaluated :
    (run (store (flatRules editorOrOwner) e23 "editor") (viewers file) alice).result =
        .member 1 ∧
      (run (store (flatRules editorAndOwner) e23 "editor") (viewers file) bob).result =
        .notMember 1 ∧
      (run (store (flatRules editorNotBanned) e23 "editor") (viewers file) alice).result =
        .notMember 1 := by
  decide

theorem e24_evaluated :
    (run (store (flatRules ownerNotBanned) e24 "banned") (viewers file) alice).result =
      .error true := by
  decide

/-- E25: the limit is on facts followed, two along this chain. -/
theorem e25_evaluated :
    (run (store rules chain) (members eng) alice 1).result = .error false ∧
      (run (store rules chain) (members eng) alice 1).stopped = some .limit ∧
      (run (store rules chain) (members eng) alice 2).result = .member 1 := by
  decide

/-- A step to another relation on the same resource doesn't count. -/
theorem computed_steps_do_not_count :
    (run (store (flatRules (.computed "owner")) [(owners file, alice)]) (viewers file) alice
      0).result = .member 1 := by
  decide

theorem e26_evaluated :
    (run (store rules e26) (viewers file) alice).result = .notMember 1 ∧
      (run (store rules e26) (banned file) alice).result = .member 1 := by
  decide

theorem e35_evaluated :
    (run (store noQ [(viewers file, alice)] "parent") (viewers file) alice).result =
      .error true := by
  decide

theorem e36_evaluated :
    (run (store (flatRules editorOrOwnerNotEditor) e24 "editor") (viewers file) alice).result =
        .error true ∧
      (run (store (flatRules editorOrOwnerNotEditor) e36) (viewers file) alice).result =
        .error false := by
  decide

theorem e38_evaluated :
    (run (store (flatRules eitherWay) e38 "parent") (viewers file) alice).result =
        .error true ∧
      (run (store (flatRules eitherWay) e38Led) (viewers file) alice).result = .member 1 ∧
      (parents file, .resource specs) ∈
        (run (store (flatRules eitherWay) e38Led) (viewers file) alice).grounds := by
  decide

theorem unread_subject_relation_gives_error :
    (run (judging (flatRules .this) .unread viewedByEng) (viewers file) engMembers).result =
      .error true := by
  decide

theorem unread_on_both_sides_of_exclusion :
    let at_ (member : Relation) :=
      (run (judging (flatRules ownerNotBanned) member ownedAndBanned) (viewers file) engMembers
        (R := 40)).result
    at_ .unread = .error true ∧ at_ (.since 20) = .member 40 ∧
      at_ (.since 10) = .notMember 40 ∧ at_ .retired = .notMember 40 := by
  decide

theorem orphaned_beside_live :
    let St := judging (flatRules .this) .retired
      ((viewers file, alice, 12) :: viewedByEng)
    (run St (viewers file) alice).result = .member 1 ∧
      (run St (viewers file) alice).grounds = [(viewers file, alice)] ∧
      (run St (viewers file) engMembers).result = .notMember 1 ∧
      (run St (viewers file) alice).reads = [.rule (viewers file), .facts (viewers file)] := by
  decide

theorem known_beside_unjudged :
    let St := judging (flatRules .this) .unread ((viewers file, alice, 12) :: viewedByEng)
    (run St (viewers file) alice).result = .member 1 ∧
      (run St (viewers file) alice).grounds = [(viewers file, alice)] ∧
      (run St (viewers file) bob).result = .error true := by
  decide

theorem e18_evaluated :
    let at_ (R : Nat) (member : Relation) :=
      (run (judging (flatRules .this) member [(members eng, alice, 12)]) (members eng)
        alice (R := R)).result
    at_ 15 (.since 10) = .member 15 ∧ at_ 25 .retired = .notMember 25 ∧
      at_ 35 (.since 30) = .notMember 35 := by
  decide

theorem e29_evaluated :
    (run (e29 12) (viewers file) dave (R := 35)).result = .notMember 35 ∧
      (run (e29 12) (viewers file) engMembers (R := 35)).result = .notMember 35 ∧
      (run (e29 36) (viewers file) dave (R := 40)).result = .member 40 ∧
      (run (e29 36) (viewers file) engMembers (R := 40)).result = .member 40 := by
  decide

theorem e29_evaluated_excluded :
    let St (written : Nat) := judging (flatRules ownerNotBanned) (.since 30)
      [(owners file, dave, 12), (banned file, engMembers, written), (members eng, dave, 31)]
    (run (St 12) (viewers file) dave (R := 35)).result = .member 35 ∧
      (run (St 36) (viewers file) dave (R := 40)).result = .notMember 40 := by
  decide

theorem parent_fact_judged :
    let St (owner : Relation) := judging (flatRules (.via "parent" "q")) owner
      [(parents file, .set (owners specs), 12), (⟨specs, "q"⟩, alice, 12)] (owners specs)
    let at_ (owner : Relation) := (run (St owner) (viewers file) alice (R := 40)).result
    at_ (.since 10) = .member 40 ∧ at_ .retired = .notMember 40 ∧
      at_ (.since 30) = .notMember 40 ∧ at_ .unread = .error true := by
  decide

/-! ## What is read -/

/-- A union stops at its first member, an intersection at its first not member,
and an exclusion when its base is not member. -/
theorem stops_early :
    let at_ (body : Rewrite) (F : Facts) :=
      (run (store (flatRules body) F) (viewers file) alice).reads
    let owner : List ReadMade :=
      [.rule (viewers file), .rule (owners file), .facts (owners file)]
    at_ editorOrOwner [(editors file, alice)] =
        [.rule (viewers file), .rule (editors file), .facts (editors file)] ∧
      at_ (.inter (.computed "owner") (.computed "editor")) [] = owner ∧
      at_ ownerNotBanned [] = owner := by
  decide

/-- A failed read is followed by the operand that settles the answer. -/
theorem a_later_operand_settles :
    (run (store (flatRules editorOrOwner) [(owners file, alice)] "editor")
      (viewers file) alice).result = .member 1 := by
  decide

/-! ## Loops -/

/-- `team:eng#member`, `team:a#member` and `team:b#member`, each holding the
other two. -/
def dense : Facts :=
  [eng, ga, gb].flatMap fun o =>
    ([eng, ga, gb].filter (· != o)).map fun p => (members o, .set (members p))

/-- Each subjectset's rule is walked once however many paths lead to it. -/
theorem dense_walked_once :
    (run (store rules dense) (members eng) alice).result = .notMember 1 ∧
      (run (store rules dense) (members eng) alice).walked = [members eng, members ga, members gb] := by
  decide

/-- Met through two excluded sides, `viewer` still hangs on the loop: `viewer` is
`this ! banned`, and `banned` is `this ! viewer`. -/
theorem two_excluded_sides :
    let rules (n : Subjectset) : Option Rewrite :=
      some (if n.relation = "viewer" then .excl .this (.computed "banned")
        else .excl .this (.computed "viewer"))
    let St := store rules [(viewers file, alice), (banned file, alice)]
    (run St (viewers file) alice).result = .error false ∧
      (run St (banned file) alice).result = .error false := by
  decide

/-- A positive loop under a `!` holds nobody. -/
theorem loop_under_exclusion :
    (run (store (flatRules ownerNotBanned)
      [(owners file, alice), (banned file, .set (banned file))]) (viewers file) alice).result =
      .member 1 := by
  decide

/-- A loop whose value needs both operands of an intersection met inside it:
`viewer` is `(this ! banned) & owner`, and `owner` is `viewer`. -/
theorem loop_that_holds_nobody :
    let rules (n : Subjectset) : Option Rewrite :=
      some (if n.relation = "viewer" then
          .inter (.excl .this (.computed "banned")) (.computed "owner")
        else if n.relation = "banned" then .computed "viewer"
        else if n.relation = "owner" then .computed "viewer"
        else .this)
    (run (store rules [(viewers file, alice)]) (viewers file) alice).result = .notMember 1 := by
  decide

end SungmaCheck.Cases.Early
