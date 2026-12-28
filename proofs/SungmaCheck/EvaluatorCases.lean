import SungmaCheck.Evaluator
import SungmaCheck.ReadsCases

/-!
# The evaluator on the edge cases

The evaluator run on the document's own rules and facts. Every question is at
revision 1, with no floor, a limit of 10 unless the case is about the limit, and
an event that is recorded.
-/

namespace SungmaCheck.Cases

open Guarantees Evaluator

deriving instance DecidableEq for Result

/-- A store with the rules of `rules` and the facts `F`, where reading the facts
of a `lost` relation fails. -/
def store (rules : Subjectset → Option Rewrite) (F : Facts) (lost : String := "") : Store :=
  ⟨fun n => .ok (rules n),
    fun n => if n.relation = lost then .failed
      else .ok ((F.filter (·.1 == n)).map (·.2))⟩

def run (St : Store) (n : Subjectset) (s : Subject) (limit : Nat := 10) : Outcome :=
  evaluate St limit ⟨n, s, none⟩ 1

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

end SungmaCheck.Cases
