import SungmaCheck.EvaluatorCases
import SungmaCheck.Service
import SungmaCheck.TimelineCases

/-!
# The piece around the evaluator on the edge cases

E9, E15, E20, E21, E27, E28 and E31 of `docs/check-assume-guarantee.md`, with runs.
Those who may ask are the members of `team:eng#member`, and the limit is 10.
-/

namespace SungmaCheck.ServiceCases

open Guarantees Evaluator Service Snapshot Timeline TimelineCases Cases

deriving instance DecidableEq for Reply

def may : Question → Subjectset := fun _ => members eng

/-- A record of the document's names, and of any relation in `also`. -/
def names (also : List String := []) : Names :=
  ⟨["file", "folder", "team"].contains, fun ns r =>
    (rules ⟨⟨ns, ""⟩, r⟩).isSome || also.contains r⟩

/-- alice may ask, and bob views `file:x`. -/
def facts : Facts := [(members eng, alice), (viewers file, bob)]

def now (R : Nat := 1) : Moment := ⟨R, store rules facts, names⟩

def asks (n : Subjectset := viewers file) (s : Subject := bob) (token : Option Nat := none) :
    Request :=
  ⟨alice, ⟨n, s, token⟩⟩

def eventOf (r : Request) (m : Moment := now) (id : Nat := 100) (number : Nat := 0) : Event :=
  event may 10 m r id 0 number

/-! ## Runs: G10, E27 and E28 -/

def first : Event := eventOf asks

/-- The same request made again. -/
def second : Event := eventOf asks now 101 1

theorem first_reply : first.reply = .answer (.member 1) ∧ second.reply = first.reply := by
  decide

theorem events_differ : second ≠ first := fun h => absurd (congrArg Event.id h) (by decide)

theorem sends_first : Run may 10 0 [.attempt first] :=
  run_nil.snoc (a := .attempt first) ⟨now, asks, 100, by simp [events], rfl⟩

theorem sends_second {t : List Action} (only : events t = [first]) :
    Enabled may 10 0 t (.attempt second) :=
  ⟨now, asks, 101, by rw [only]; decide, by rw [only]; rfl⟩

/-- A verdict recorded and returned. -/
theorem verdict_run :
    Run may 10 0 [.attempt first, .acked first, .returned 0 asks (.member 1)] :=
  (sends_first.snoc (a := .acked first) ⟨by simp, by simp, by simp⟩).snoc
    ⟨by simp, first, (event_fixed ..).2.1, (event_fixed ..).2.2,
      .inl ⟨by simp, first_reply.1⟩⟩

/-- E28: Check stops with the event recorded and nothing returned. -/
theorem e28_recorded_not_returned : Run may 10 0 [.attempt first, .acked first] :=
  Run.stopped (u := [.returned 0 asks (.member 1)]) verdict_run

/-- A later event acknowledged while an earlier one is pending. If Check stops
there, number 0 may be a gap: its event was sent and never acknowledged. -/
theorem later_recorded_first :
    Run may 10 0 [.attempt first, .attempt second, .acked second] := by
  refine (sends_first.snoc (a := .attempt second) ?_).snoc ?_
  · exact sends_second rfl
  · exact ⟨by simp, by simp, by simp⟩

/-- E27: the event store is down, so the caller gets an error that says to
retry. -/
theorem e27_store_down :
    Run may 10 0 [.attempt first, .gaveUp first, .returned 0 asks (.error true)] :=
  (sends_first.snoc (a := .gaveUp first) ⟨by simp, by simp, by simp⟩).snoc
    ⟨by simp, first, (event_fixed ..).2.1, (event_fixed ..).2.2,
      .inr ⟨by simp, ⟨_, first_reply.1⟩, rfl⟩⟩

/-- E28: a retry makes a second event with its own id and the next number. -/
def retried : List Action :=
  [.attempt first, .gaveUp first, .returned 0 asks (.error true), .attempt second,
    .acked second, .returned 1 asks (.member 1)]

theorem e28_retry : Run may 10 0 retried := by
  refine ((e27_store_down.snoc (a := .attempt second) ?_).snoc (a := .acked second) ?_).snoc ?_
  · exact sends_second rfl
  · exact ⟨by simp, by simp, by simp [events_differ]⟩
  · exact ⟨by simp, second, (event_fixed ..).2.1, (event_fixed ..).2.2,
      .inl ⟨by simp, first_reply.2.trans first_reply.1⟩⟩

/-- E28: the event Check gave up on may be stored all the same, for a verdict
nobody received, and that meets A4. -/
theorem e28_stored_after_giving_up :
    Durable retried (fun e => e = first ∨ e = second) := by
  intro e mem
  simp [retried] at mem
  exact .inr mem

/-! ## G11 and E9 -/

/-- E9: `editor` has no live relation. Never recorded or retired, it gets the same
reply, and only the event says which it was. -/
theorem e9_no_live_relation :
    (eventOf (asks (editors file))).reply = .answer (.notMember 1) ∧
      (eventOf (asks (editors file)) { now with names := names ["editor"] }).reply =
        .answer (.notMember 1) ∧
      (eventOf (asks (editors file))).reasons = [.notDefined] ∧
      (eventOf (asks (editors file)) { now with names := names ["editor"] }).reasons = [] := by
  decide

/-- E15, G11: an error that says not to retry is not what a name with no live
relation gets. So it shows that the name has one, as here, or bad data. -/
theorem e15_error_shows_a_rule :
    (eventOf (asks (viewers file) alice)
      { now with store := store rules ((members eng, alice) :: e15) }).reply =
        .answer (.error false) ∧
    (eventOf (asks (viewers file) alice)
      { now with store := store rules ((members eng, alice) :: e15) }).reasons =
        [.contradictory] := by
  decide

/-- A failed read and bad data in one check: the event holds both. -/
theorem two_reasons :
    (eventOf (asks (viewers file) alice)
      { now with store :=
          ⟨fun n => .ok (rules n), fun n =>
            if n = viewers file then .failed
            else if n = owners file then .bad
            else .ok (if n = members eng then [alice] else [])⟩ }).reasons =
      [.failedRead, .badData] := by
  decide

/-! ## Tokens: E20 and E21 -/

/-- E20: a token ahead of the latest revision gets an error that says to retry. -/
theorem e20_token_ahead :
    (eventOf (asks (viewers file) bob (some 5))).reply = .answer (.error true) ∧
      (eventOf (asks (viewers file) bob (some 5))).reasons = [.tokenAhead] := by
  decide

/-- E21: the verdict is at the latest revision, with a token or without. -/
theorem e21_no_token :
    (eventOf (asks) (now 7)).reply = .answer (.member 7) ∧
      (eventOf (asks (viewers file) bob (some 3)) (now 7)).reply = .answer (.member 7) := by
  decide

/-! ## G12: a right to ask, lost -/

/-- The document's rules, in the namespaces the first write declares. -/
def declared (n : Subjectset) : Option Rewrite :=
  if n.object.ns ∈ ["file", "folder", "team"] then rules n else none

/-- A store whose reads give `F` agrees with a history's snapshot that holds `F`. -/
theorem store_agrees {W : List Write} (u : Unchanged W) {R : Nat} {F : Facts}
    (holds : ∀ n s, (snapshot (log W) R).facts n s ↔ (n, s) ∈ F) :
    (snapshot (log W) R).Completes (store declared F).answers.reads := by
  constructor
  · intro n r h
    obtain rfl : declared n = r := Option.some.inj h
    unfold declared
    split
    next known =>
      refine u.rule ?_ R
      simp at known
      rcases known with k | k | k <;> rw [k]
      · exact file_version
      · exact folder_version
      · exact team_version
    next unknown =>
      refine Option.eq_none_iff_forall_ne_some.2 fun x h => unknown ?_
      obtain ⟨_, _, _, ⟨⟨y, hy, _, m⟩, _⟩, _⟩ := declares_of_rule h
      obtain rfl := u.only y hy _ _ m
      simp [genesis] at m
      rcases m with ⟨k, _⟩ | ⟨k, _⟩ | ⟨k, _⟩ <;> simp [k]
  · intro n f h
    obtain ⟨l, read, rfl⟩ := Option.map_eq_some_iff.1 h
    simp only [Store.answers, store] at read
    split at read <;> cases read
    funext s
    refine propext ((holds n s).trans ?_)
    simp

/-- mallory may ask from 50 until 101, and bob is added at 102. -/
def e31 : List Write :=
  [genesis, ⟨50, [.add malloryMember]⟩, ⟨101, [.retire malloryMember]⟩, ⟨102, [.add bobViews]⟩]

theorem e31_unchanged : Unchanged e31 := unchanged_cons (by simp)

theorem e31_accepted : Accepted (log e31) := by
  refine e31_unchanged.accepted (by simp [e31, genesis]) fun x hx f m n refers => ?_
  simp [e31] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> simp [genesis] at m
  all_goals
    subst m
    rcases refers with rfl | k
    · first | exact ⟨team_version, rfl⟩ | exact ⟨file_version, rfl⟩
    · cases k

theorem e31_at_100 (n : Subjectset) (s : Subject) :
    (snapshot (log e31) 100).facts n s ↔ (n, s) ∈ [malloryMember] := by
  constructor
  · rintro ⟨w, ⟨⟨x, hx, rfl, m⟩, le, _⟩, _⟩
    simp [log, e31] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [genesis] at m le ⊢
    exact m
  · intro h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.1 h)
    refine facts_log (f := malloryMember) e31_unchanged.epochs (x := ⟨50, [.add malloryMember]⟩)
      (by simp [e31]) (.head _) (by decide) (fun y hy m => ?_) (fun y hy m => ?_)
      fun n refers r _ _ => ?_
    · simp [e31] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> simp [genesis] at m ⊢
    · simp [e31] at hy
      rcases hy with rfl | rfl | rfl | rfl <;>
        simp [genesis, malloryMember, bobViews, members, viewers] at m ⊢
    · rcases refers with rfl | k
      · exact e31_unchanged.declared team_version rfl r
      · cases k

theorem e31_at_102 (n : Subjectset) (s : Subject) :
    (snapshot (log e31) 102).facts n s ↔ (n, s) ∈ [bobViews] := by
  constructor
  · rintro ⟨w, ⟨⟨x, hx, rfl, m⟩, le, kept⟩, _⟩
    simp [log, e31] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [genesis] at m le kept ⊢
    · exact ((kept 101 (by omega) (by omega)).1
        (m ▸ stored_log (x := ⟨101, [.retire malloryMember]⟩) (by simp [e31]) (.head _))).elim
    · exact m
  · intro h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.1 h)
    refine facts_log_never (f := bobViews) e31_unchanged.epochs (fun y hy m => ?_)
      (x := ⟨102, [.add bobViews]⟩) (by simp [e31]) (.head _) (by decide) (fun y hy m => ?_)
      fun n refers r _ _ => ?_
    · simp [e31] at hy
      rcases hy with rfl | rfl | rfl | rfl <;>
        simp [genesis, malloryMember, bobViews, members, viewers] at m
    · simp [e31] at hy
      rcases hy with rfl | rfl | rfl | rfl <;>
        simp [genesis, malloryMember, bobViews, members, viewers] at m ⊢
    · rcases refers with rfl | k
      · exact e31_unchanged.declared file_version rfl r
      · cases k

def at100 : Store := store declared [malloryMember]

def at102 : Store := store declared [bobViews]

/-- mallory's question about bob. -/
def question : Request := ⟨mallory, ⟨viewers file, bob, none⟩⟩

/-- Both stores give what the history holds. -/
theorem e31_stores :
    (snapshot (log e31) 100).Completes at100.answers.reads ∧
      (snapshot (log e31) 102).Completes at102.answers.reads :=
  ⟨store_agrees e31_unchanged e31_at_100, store_agrees e31_unchanged e31_at_102⟩

/-- E31: at 100 mallory is answered, and bob is not yet a member. -/
theorem e31_answered_at_100 :
    (serve may 10 ⟨100, at100, names⟩ question).map (·.result) = some (.notMember 100) := by
  decide

/-- E31: at 102 she is refused, whatever a store that agrees with the history
there gives. -/
theorem e31_refused_at_102 (St : Store)
    (c : (snapshot (log e31) 102).Completes St.answers.reads) :
    serve may 10 ⟨102, St, names⟩ question = none := by
  refine not_in_is_refused c fun isIn => Snapshot.not_in_and_out _ _ _
    ⟨isIn, out_unbound (n := members eng) (fun e hr => ?_) fun u h => ?_⟩
  · exact (Option.some.inj (e31_unchanged.rules_of_rule (fun _ k => k) hr)).symm
  · have := List.mem_singleton.1 ((e31_at_102 _ _).1 h)
    simp [bobViews, members, viewers, eng, file] at this

/-- E31: the right at 100 and the question at 102 would tell her of bob, added
after she lost the right. -/
theorem e31_two_revisions_leak :
    (mayAsk may 10 ⟨100, at100, names⟩ question).result = .member 100 ∧
      (evaluate at102 10 question.question 102).result = .member 102 := by
  decide

/-- G12: a right to ask doesn't pass to a later relation of the same name. alice
could ask at 15, and by E18's history, `member` is retired and introduced again,
so at 35 she is refused. -/
theorem right_is_not_passed_on (St : Store)
    (c : (snapshot (log e18) 35).Completes St.answers.reads) (q : Question) :
    serve may 10 ⟨35, St, names⟩ ⟨alice, q⟩ = none :=
  not_in_is_refused c fun isIn =>
    Snapshot.not_in_and_out _ _ _ ⟨isIn, e18_refers_to_the_first_relation.2.2⟩

end SungmaCheck.ServiceCases
