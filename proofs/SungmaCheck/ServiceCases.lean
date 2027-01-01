import SungmaCheck.LibraryCases
import SungmaCheck.Refusals
import SungmaCheck.Service

/-!
# The service on the edge cases

E27, E28, E31, E41, E42, E47 to E49, E52 and E53 of
`docs/check-service-assume-guarantee.md`, with runs, and former checkers. The checkers of every relation are the members of
`team:eng#member` unless a case says otherwise, and the limit is 10.
-/

namespace SungmaCheck.ServiceCases

open Guarantees Evaluator Revision Library Runs Service Snapshot Timeline TimelineCases Cases
  LibraryCases

def _root_.SungmaCheck.Service.Moment.both (m : Library.Moment) : Service.Moment :=
  ⟨m.reply, m.store, m.names, m.store, m.names⟩

def checker : Question → Nat → Subjectset := fun _ _ => members eng

/-- alice is a checker, and bob views `file:x`. -/
def facts : Facts := [(members eng, alice), (viewers file, bob)]

def at_ (R : Nat) (St : Store) : Service.Moment := .both (moment R St)

def now : Service.Moment := at_ 1 (store rules facts)

def asks (n : Subjectset := viewers file) (s : Subject := bob) (floor : Option Nat := none) :
    Request :=
  ⟨alice, LibraryCases.asks n s floor⟩

deriving instance DecidableEq for Found, Filtered

/-- What the filter came to, when it doesn't let the caller through. -/
def refusedBecause (m : Service.Moment) (r : Request)
    (checkers : Question → Nat → Subjectset := checker) : Option Filtered :=
  (filtered checkers 10 m r).filter (!·.through)

/-- The filter's check returned not member: the caller isn't a checker. -/
def notChecker (R : Nat := 1) : Filtered := .checked ⟨.notMember R, some R, [], []⟩

/-- A failed read kept the filter's check from a verdict. -/
def unsettled : Filtered := .checked ⟨.error true, some 1, [], [.failedRead]⟩

/-- The result of the request's question, or `none` for a refusal. -/
def answer (m : Service.Moment) (r : Request)
    (checkers : Question → Nat → Subjectset := checker) : Option Result :=
  (serve checkers 10 m r).map (·.result)

/-! ## Who is let through: E42 and E48 -/

def checkOf (id relation : String) : Subjectset := ⟨⟨"sungma.check", id⟩, relation⟩

def relationCheckers : Question → Nat → Subjectset :=
  fun q _ => checkOf (q.set.object.ns ++ "/" ++ q.set.relation) "checker"

def withCheckers : Subjectset → Option Rewrite :=
  fun n => if n.object.ns = "sungma.check" then some .this else rules n

/-- E42: alice is a checker of `file/viewer` and of no other relation. She gets
answers about `file:x#viewer`, and is refused on `file:x#owner` and
`folder:specs#viewer`. -/
theorem e42_one_relation :
    let m := Service.Moment.both { moment 1 (store withCheckers
      [(relationCheckers LibraryCases.asks 0, alice), (viewers file, bob)]) with
      names := .ok (LibraryCases.names ["sungma.check", "checker", "file/viewer", "file/owner",
        "folder/viewer"]) }
    answer m asks relationCheckers = some (.member 1) ∧
      answer m (asks (owners file)) relationCheckers = none ∧
      answer m (asks (viewers specs)) relationCheckers = none := by
  decide

def withExclusion : Subjectset → Option Rewrite := fun n =>
  if n.object.ns = "sungma.check" then
    match n.relation with
    | "parent" => some .this
    | "excluded" => some (.union .this (.via "parent" "excluded"))
    | "checker" => some (.excl (.union .this (.via "parent" "checker")) (.computed "excluded"))
    | _ => none
  else rules n

/-- E49: alice is a checker of all of `file`, through `team:eng`. Excluded from
`file/owner`, she still gets answers about `file:x#viewer`. Excluded from `file`
or from all of Check, she is refused on both. -/
theorem e49_excluded :
    let linked : Facts :=
      [(checkOf "file/viewer" "parent", .resource ⟨"sungma.check", "file"⟩),
        (checkOf "file/owner" "parent", .resource ⟨"sungma.check", "file"⟩),
        (checkOf "file" "parent", .resource ⟨"sungma.check", "sungma"⟩),
        (checkOf "file" "checker", .set (members eng)), (members eng, alice),
        (viewers file, bob), (owners file, bob)]
    let m (also : Facts) := Service.Moment.both {
      moment 1 (store withExclusion (linked ++ also)) with
      names := .ok (LibraryCases.names ["sungma.check", "checker"]) }
    let answers (also : Facts) :=
      (answer (m also) asks relationCheckers,
        answer (m also) (asks (owners file)) relationCheckers)
    answers [] = (some (.member 1), some (.member 1)) ∧
      answers [(checkOf "file/owner" "excluded", alice)] = (some (.member 1), none) ∧
      answers [(checkOf "file" "excluded", alice)] = (none, none) ∧
      answers [(checkOf "sungma" "excluded", alice)] = (none, none) := by
  decide

/-- E48: a name Sungma has no record of has no live relation, so nobody is a
checker and the request is refused, as it is with a record of the name.
The event says that none is live, and at which revision. -/
theorem e48_unrecorded_name :
    let recorded := Service.Moment.both { moment 1 (store rules facts) with
      names := .ok (LibraryCases.names ["editor"]) }
    answer now (asks (editors file)) = none ∧
      answer recorded (asks (editors file)) = none ∧
      refusedBecause now (asks (editors file)) = some (.unasked 1 .notLive) ∧
      refusedBecause recorded (asks (editors file)) = some (.unasked 1 .notLive) := by
  decide

/-- G12: a lookup that fails in the filter's check refuses, as any error there
does, and one that fails in the question's check is the caller's error. -/
theorem lookup_fails_in_one_check :
    let filter : Service.Moment := { now with filterNames := .failed }
    let question : Service.Moment := { now with questionNames := .bad }
    answer filter asks = none ∧ refusedBecause filter asks = some unsettled ∧
      answer question asks = some (.error false) := by
  decide

/-! ## Two checks, each with its own reads -/

def opsTeam : Subjectset := ⟨⟨"team", "ops"⟩, "member"⟩

/-- The checkers take in `team:ops#member`, whose facts fail to read. `own` is
alice's own fact as a checker, if she has one. -/
def secondPath (own : Facts) : Store :=
  let St := store rules (own ++ (members eng, .set opsTeam) :: e15)
  ⟨St.rule, fun n => if n = opsTeam then .failed else St.facts n⟩

/-- A failed read in the filter's check is among the reasons of the filter's result,
and not of the question's. alice is let through by her own fact, and the question's
error says not to retry. Without it the filter's check gives an error, and there is
no question. -/
theorem failed_read_in_the_filter :
    let ask := asks (viewers file) alice
    let through := at_ 1 (secondPath [(members eng, alice)])
    let not := at_ 1 (secondPath [])
    let filters (m : Service.Moment) := found 10 m.filter (asksChecker checker ask 0)
    answer through ask = some (.error false) ∧
      (found 10 through.question ask.question).reasons = [.contradictory] ∧
      (filters through).result = .member 1 ∧
      (filters not).result = .error true ∧ (filters not).reasons = [.failedRead] ∧
      answer not ask = none ∧ refusedBecause not ask = some unsettled := by
  decide

/-! ## Runs: E27, E28, E47 and E53 -/

/-- mallory asks about one relation after another. -/
def probe (n : Subjectset) : Request := ⟨mallory, ⟨n, bob, none⟩⟩

def filterAsks (n : Subjectset) : Question := asksChecker checker (probe n) 0

def eventOf (r : Request) (id number : Nat) (m : Service.Moment := now) : Event :=
  event checker 10 m r id 0 number

def first : Event := eventOf asks 100 0

/-- The same request made again. -/
def second : Event := eventOf asks 101 1

def member : Found := found 10 now.question (LibraryCases.asks)

theorem member_result : member.result = .member 1 := by decide

theorem answered : serve checker 10 now asks = some member := by
  have through : (filtered checker 10 now asks).all Filtered.through = true := by decide
  unfold serve
  rw [through]
  rfl

/-- mallory is refused on both relations, as not a checker. -/
theorem probes_refused (n : Subjectset) (is : n = viewers file ∨ n = owners file) :
    serve checker 10 now (probe n) = none ∧
      refusedBecause now (probe n) = some notChecker := by
  rcases is with rfl | rfl
  · have no : answer now (probe (viewers file)) = none := by decide
    exact ⟨Option.map_eq_none_iff.1 no, by decide⟩
  · have no : answer now (probe (owners file)) = none := by decide
    exact ⟨Option.map_eq_none_iff.1 no, by decide⟩

/-- E53: one event holds both results, with their grounds: that alice is a checker,
and the verdict on bob. Of mallory it holds the filter's not member and nothing on
bob, and of a latest that can't be read, that error alone. -/
theorem e53_one_event_two_checks :
    (∃ f g, first.filter = some (.checked f) ∧ first.question = some g ∧
      f.result = .member 1 ∧ f.grounds = [(members eng, alice)] ∧
      g.result = .member 1 ∧ g.grounds = [(viewers file, bob)]) ∧
    (∃ f, (eventOf (probe (viewers file)) 100 0).filter = some (.checked f) ∧
      f.result = .notMember 1 ∧ (eventOf (probe (viewers file)) 100 0).question = none) ∧
    let unread := Service.Moment.both { moment 1 (store rules facts) with reply := .failed }
    (eventOf asks 100 0 unread).filter = none ∧
      ∃ g, (eventOf asks 100 0 unread).question = some g ∧ g.result = .error true ∧
        g.reasons = [.failedRead] := by
  refine ⟨⟨_, member, rfl, answered, ?_, ?_, member_result, ?_⟩, ⟨_, rfl, ?_, ?_⟩, rfl, _, rfl,
    rfl, rfl⟩
  · decide
  · decide
  · decide
  · decide
  · exact (probes_refused _ (.inl rfl)).1

theorem events_differ : second ≠ first := fun h => absurd (congrArg Event.id h) (by decide)

theorem told_member (recorded : Bool) :
    told recorded (serve checker 10 now asks) =
      .result (if recorded then .member 1 else .error true) := by
  rw [answered]
  cases recorded with
  | false => rfl
  | true => exact congrArg Answer.result member_result

theorem sends_first : (service checker 10 0).Run [.attempt first] :=
  run_nil.snoc (a := .attempt first) ⟨⟨now, asks, rfl⟩, rfl, by simp [events]⟩

theorem sends_second {t : List (Action Event Reply)} (only : events t = [first]) :
    (service checker 10 0).Enabled t (.attempt second) :=
  ⟨⟨now, asks, rfl⟩, by rw [only]; rfl, by rw [only]; decide⟩

/-- A verdict recorded and returned. -/
theorem verdict_run : (service checker 10 0).Run
    [.attempt first, .acked first, .reply ⟨0, asks, .result (.member 1)⟩] :=
  (sends_first.snoc (a := .acked first) ⟨by simp, by simp, by simp⟩).snoc
    ⟨by simp, first, rfl, rfl, .inl ⟨by simp, (told_member true).symm⟩⟩

/-- E28: the service stops with the event recorded and nothing returned. -/
theorem e28_recorded_not_returned :
    (service checker 10 0).Run [.attempt first, .acked first] :=
  Process.Run.stopped (u := [.reply ⟨0, asks, .result (.member 1)⟩]) verdict_run

/-- A later event acknowledged while an earlier one is pending. If the service stops
there, number 0 may be a gap: its event was sent and never acknowledged. -/
theorem later_recorded_first :
    (service checker 10 0).Run [.attempt first, .attempt second, .acked second] := by
  refine (sends_first.snoc (a := .attempt second) ?_).snoc ?_
  · exact sends_second rfl
  · exact ⟨by simp, by simp, by simp⟩

/-- E27: the event store is down, so the caller gets an error that says to
retry. -/
theorem e27_store_down : (service checker 10 0).Run
    [.attempt first, .gaveUp first, .reply ⟨0, asks, .result (.error true)⟩] :=
  (sends_first.snoc (a := .gaveUp first) ⟨by simp, by simp, by simp⟩).snoc
    ⟨by simp, first, rfl, rfl, .inr ⟨by simp, (told_member false).symm⟩⟩

/-- E28: a retry makes a second event with its own id and the next number. -/
def retried : List (Action Event Reply) :=
  [.attempt first, .gaveUp first, .reply ⟨0, asks, .result (.error true)⟩, .attempt second,
    .acked second, .reply ⟨1, asks, .result (.member 1)⟩]

theorem e28_retry : (service checker 10 0).Run retried := by
  refine ((e27_store_down.snoc (a := .attempt second) ?_).snoc (a := .acked second) ?_).snoc ?_
  · exact sends_second rfl
  · exact ⟨by simp, by simp, by simp [events_differ]⟩
  · exact ⟨by simp, second, rfl, rfl, .inl ⟨by simp, (told_member true).symm⟩⟩

/-- E28: the event the service gave up on may be stored all the same, for a verdict
nobody received, and that meets A4. -/
theorem e28_stored_after_giving_up :
    Durable retried (fun e => e = first ∨ e = second) := by
  intro e mem
  simp [retried] at mem
  exact .inr mem

/-- G19: the reply is the same, and the event says whether the caller was found not
to be a checker or that couldn't be settled. -/
theorem refusals_say_why :
    let unread := at_ 1 ⟨fun n => .ok ((rules n).map (·, 0)), fun _ => .failed⟩
    let unknown := at_ 1 ⟨fun _ => .failed, (store rules facts).facts⟩
    refusedBecause now (probe (viewers file)) = some notChecker ∧
      answer unread (probe (viewers file)) = none ∧
      refusedBecause unread (probe (viewers file)) = some unsettled ∧
      answer unknown (probe (viewers file)) = none ∧
      refusedBecause unknown (probe (viewers file)) = some (.unasked 1 .failedRead) := by
  decide

/-- One refused request: its event, recorded or given up on, and then the
refusal. -/
theorem refuses {t : List (Action Event Reply)} (run : (service checker 10 0).Run t)
    (n : Subjectset) (is : n = viewers file ∨ n = owners file) (i : Nat)
    (ids : ∀ e ∈ events t, e.id < i) (fate : Action Event Reply)
    (ends : fate = .acked (eventOf (probe n) i (events t).length) ∨
      fate = .gaveUp (eventOf (probe n) i (events t).length)) :
    (service checker 10 0).Run (t ++ [.attempt (eventOf (probe n) i (events t).length), fate,
      .reply ⟨(events t).length, probe n, .refused⟩]) := by
  generalize length : (events t).length = k at ends ⊢
  have new : ∀ a ∈ t, a ≠ .acked (eventOf (probe n) i k) ∧ a ≠ .gaveUp (eventOf (probe n) i k) := by
    intro a mem
    constructor <;> rintro rfl
    all_goals
      have sent := run.sent (e := eventOf (probe n) i k)
        (by first | exact .inl mem | exact .inr mem)
      have below := ids _ (mem_events.2 sent)
      change i < i at below
      omega
  have unreturned : ∀ b, .reply b ∈ t → b.number < k := by
    intro b mem
    obtain ⟨before, after, rfl, _, e, number, _, how⟩ := run.enabled mem
    have sent := run.stopped.sent (how.imp And.left And.left)
    have below := run.number_lt (mem_events.2 (List.mem_append_left _ sent))
    change e.number < _ at below
    omega
  have one := run.snoc (a := Action.attempt (eventOf (probe n) i k))
    ⟨⟨now, probe n, rfl⟩, length.symm, fun e mem same => by
      have below := ids e mem
      change e.id = i at same
      omega⟩
  have two := one.snoc (a := fate) (by
    have pending : Pending (t ++ [.attempt (eventOf (probe n) i k)]) (eventOf (probe n) i k) := by
      refine ⟨by simp, fun h => ?_, fun h => ?_⟩ <;> simp at h
      · exact (new _ h).1 rfl
      · exact (new _ h).2 rfl
    rcases ends with rfl | rfl <;> exact pending)
  have refused : ∀ recorded, Answer.refused = told recorded (eventOf (probe n) i k).question := by
    intro recorded
    change _ = told recorded (serve checker 10 now (probe n))
    rw [(probes_refused n is).1]
    rfl
  have three := two.snoc (a := Action.reply ⟨k, probe n, .refused⟩)
    ⟨fun b mem => by
      rcases ends with rfl | rfl <;> simp at mem <;> exact Nat.ne_of_lt (unreturned b mem),
    eventOf (probe n) i k, rfl, rfl, by
      rcases ends with rfl | rfl
      · exact .inl ⟨by simp, refused _⟩
      · exact .inr ⟨by simp, refused _⟩⟩
  simpa using three

/-- E47, E27: each refusal has an event that names who asked and what. The second
couldn't be recorded, and mallory is refused all the same. -/
theorem e47_refusals_recorded :
    (service checker 10 0).Run
      [.attempt (eventOf (probe (viewers file)) 100 0),
        .acked (eventOf (probe (viewers file)) 100 0),
        .reply ⟨0, probe (viewers file), .refused⟩,
        .attempt (eventOf (probe (owners file)) 101 1),
        .gaveUp (eventOf (probe (owners file)) 101 1),
        .reply ⟨1, probe (owners file), .refused⟩] := by
  have one := refuses (t := []) run_nil (viewers file) (.inl rfl) 100 (by simp [events]) _ (.inl rfl)
  refine refuses one (owners file) (.inr rfl) 101 (fun e mem => ?_) _ (.inr rfl)
  simp [events, Action.attempted] at mem
  subst mem
  change 100 < 101
  omega

/-- E52: alice is told the same of `stranger`, whom Sungma has no record of, and of
mallory, who isn't a member. -/
theorem e52_two_that_look_alike :
    let toldOf (s : Subject) := told true (serve checker 10 now (asks (viewers file) s))
    toldOf (.identity "stranger") = .result (.notMember 1) ∧
      toldOf mallory = toldOf (.identity "stranger") := by
  have is : ∀ s, answer now (asks (viewers file) s) = some (.notMember 1) →
      told true (serve checker 10 now (asks (viewers file) s)) = .result (.notMember 1) := by
    intro s h
    obtain ⟨f, served, result⟩ := Option.map_eq_some_iff.1 h
    rw [served]
    exact congrArg Answer.result result
  have stranger := is (.identity "stranger") (by decide)
  exact ⟨stranger, (is mallory (by decide)).trans stranger.symm⟩

/-! ## Attempts without a valid token: E41 -/

def tokenless (address : String) : Refusals.Attempt := ⟨0, address, .missing, none, .inl rfl⟩

/-- E41: of attempts that come too fast, some are counted, by address while there
is room and by cause alone after. They take none of the run's numbers. -/
theorem e41_partly_counted :
    (Refusals.after 1 [.record (tokenless "a"), .leaveOut (tokenless "a"),
      .leaveOut (tokenless "b"), .report]).sent.map (·.body.faults.length) = [1, 2] ∧
    ((Refusals.after 1 [.leaveOut (tokenless "a"), .leaveOut (tokenless "b")]).left =
      [(.missing, some "a"), (.missing, none)]) := by
  decide

/-! ## G12: a checker, removed -/

/-- mallory is a checker from 50 until 101, and bob is added at 102. -/
def e31 : List Write :=
  [genesis, ⟨50, [.add malloryMember]⟩, ⟨101, [.retire malloryMember]⟩, ⟨102, [.add bobViews]⟩]

theorem e31_unchanged : Unchanged e31 := unchanged_cons (by simp)

theorem e31_consistent : Consistent (log e31) := e31_unchanged.consistent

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

/-- Both stores give what the history holds. -/
theorem e31_stores :
    (snapshot (log e31) 100).Completes at100.answers.reads ∧
      (snapshot (log e31) 102).Completes at102.answers.reads :=
  ⟨store_agrees e31_unchanged e31_at_100, store_agrees e31_unchanged e31_at_102⟩

/-- E31: at 100 mallory is answered, and bob is not yet a member. -/
theorem e31_answered_at_100 :
    answer (at_ 100 at100) (probe (viewers file)) = some (.notMember 100) := by
  decide

/-- E31: at 102 she is refused, whatever a store that agrees with the history
there gives. -/
theorem e31_refused_at_102 (St : Store)
    (c : (snapshot (log e31) 102).Completes St.answers.reads) :
    serve checker 10 (at_ 102 St) (probe (viewers file)) = none := by
  refine not_a_checker_is_refused (R := 102) rfl c fun _ _ _ => not_in_of_this (fun e hr => ?_)
    fun u h => ?_
  · exact (Option.some.inj (e31_unchanged.rules_of_rule (fun _ k => k) hr)).symm
  · have := List.mem_singleton.1 ((e31_at_102 _ _).1 h)
    simp [checker, bobViews, members, viewers, eng, file] at this

/-- E31: membership read at 100 and the question at 102 would tell her of bob,
added after she stopped being a checker. -/
theorem e31_two_revisions_leak :
    (evaluate at100 10 (filterAsks (viewers file)) 100).result = .member 100 ∧
      (evaluate at102 10 (probe (viewers file)).question 102).result = .member 102 := by
  decide

/-- G13 on the relation that holds the checkers: alice is a member of
`team:eng#member` at 15, and by E18's history the namespace `team` is retired and
declared again, so at 35 she is refused. -/
theorem retired_team_membership_is_not_passed_on (St : Store)
    (c : (snapshot (log e18) 35).Completes St.answers.reads) (q : Question) (none_ : q.floor = none) :
    serve checker 10 (at_ 35 St) ⟨alice, q⟩ = none :=
  not_a_checker_is_refused (R := 35)
    (by simp [Service.chosen, choose, at_, Moment.both, moment, none_]) c fun _ _ _ isIn =>
    Snapshot.not_in_and_out _ _ _ ⟨isIn, e18_refers_to_the_first_relation.2.2⟩

/-! ## Checkers of a retired relation -/

/-- `sungma.check:file/viewer`, told apart by its epoch. -/
def viewerCheckers (p : Nat) : Subjectset :=
  checkOf (if p = 0 then "file/viewer@0" else "file/viewer@30") "checker"

def ofViewer : Question → Nat → Subjectset := fun _ p => viewerCheckers p

/-- `file` retires `viewer` at 20 and declares another at 30. The one fact makes
alice a checker of the first, written at 5. -/
def firstChecker (R : Nat) : Store :=
  ⟨fun n => .ok (if n = viewers file then
      if R < 20 then some (viewer, 0) else if R < 30 then none else some (viewer, 30)
    else (withCheckers n).map (·, 0)),
    fun n => .ok (if n = viewerCheckers 0 then [(alice, 5)] else [])⟩

def askedAt (R : Nat) : Service.Moment :=
  Service.Moment.both { moment R (firstChecker R) with
    names := .ok (LibraryCases.names
      ["sungma.check", "checker", "file/viewer@0", "file/viewer@30"]) }

/-- G12, E48: she is let through at 15, and refused once the relation is retired
and once another of its name is declared. -/
theorem retired_viewer_checker_is_refused :
    answer (askedAt 15) asks ofViewer = some (.notMember 15) ∧
      answer (askedAt 25) asks ofViewer = none ∧
      answer (askedAt 35) asks ofViewer = none ∧
      refusedBecause (askedAt 35) asks ofViewer = some (notChecker 35) := by
  decide

/-- The hypotheses of `retired_checkers_are_refused` hold together. -/
theorem retired_checkers_instance : serve ofViewer 10 (askedAt 35) asks = none := by
  refine retired_checkers_are_refused (p := 0) (k := 30) (x := viewer) (R := 35)
    (S := ⟨withCheckers, fun n s => n = viewerCheckers 0 ∧ s = alice⟩) rfl ⟨?_, ?_, ?_⟩ rfl
    (by decide) (fun _ _ h => h.1) fun e h => (Option.some.inj h).symm
  · intro n r h
    have : ((askedAt 35).filter.store 35).answers.rule n = some (withCheckers n) := by
      change (firstChecker 35).answers.rule n = _
      by_cases at_ : n = viewers file
      · subst at_
        decide
      · cases k : withCheckers n <;> simp [Store.answers, firstChecker, Read.known, at_, k]
    exact Option.some.inj (this.symm.trans h)
  · intro n f h s
    have all : ∀ g ∈ (if n = viewerCheckers 0 then [(alice, 5)] else []),
        (firstChecker 35).counts n g = true ∧ (firstChecker 35).mayCount n g = true := by
      intro g hg
      split at hg
      next eq =>
        cases List.mem_singleton.1 hg
        subst eq
        decide
      next => cases hg
    have listed : ((askedAt 35).filter.store 35).answers.facts n =
        some (if n = viewerCheckers 0 then [alice] else []) := by
      change (firstChecker 35).answers.facts n = _
      have : (firstChecker 35).facts n =
          .ok (if n = viewerCheckers 0 then [(alice, 5)] else []) := rfl
      simp only [Store.answers, this, Read.known, Option.map_some]
      rw [List.filter_eq_self.2 fun g hg => (all g hg).2]
      split <;> rfl
    change (((askedAt 35).filter.store 35).answers.facts n).map (fun l s => s ∈ l) = some f at h
    rw [listed] at h
    cases h
    have same : s ∈ (if n = viewerCheckers 0 then [alice] else []) ↔
        n = viewerCheckers 0 ∧ s = alice := by
      split <;> simp [*]
    exact ⟨same.2, fun k _ => same.1 k⟩
  · intro n m counted
    cases counted.2.2

/-! ## Former checkers, and A1 -/

/-- The hypotheses of `former_checker_is_refused` hold together: the removal of
mallory is acknowledged at instant 101, a check starts at 200, and the floor she
sends, 50, is one at which she was a checker. -/
theorem former_checker_instance :
    serve checker 10 (at_ 101 (store declared [(members eng, alice)]))
      ⟨mallory, ⟨viewers file, bob, some 50⟩⟩ = none := by
  refine former_checker_is_refused (acked := fun r t => r = 101 ∧ t = 101)
    (start := 200) (v := 101) (t := 101) (R := 101) (h := log stillAsks)
    (fun l h => ?_) rfl (store_agrees stillAsks_unchanged stillAsks_at_101) ⟨rfl, rfl⟩ (by decide)
    fun _ _ _ R' from_ to_ => ?_
  · cases h
    exact ⟨200, Nat.le_refl _, fun _ _ h _ => Nat.le_of_eq h.1⟩
  · obtain rfl : R' = 101 := Nat.le_antisymm to_ from_
    refine not_in_of_this (fun e hr => ?_) fun u h => ?_
    · exact (Option.some.inj (stillAsks_unchanged.rules_of_rule (fun _ k => k) hr)).symm
    · have := List.mem_singleton.1 ((stillAsks_at_101 _ _).1 h)
      obtain rfl := (Prod.mk.inj this).2
      simp [alice, mallory]

/-- A checker lost by namespace versions: `team` is retired at 20, which is
acknowledged at instant 20, and alice asks at 200. -/
theorem namespace_former_checker_is_refused :
    serve checker 10 (at_ 35 teamAt35) asks = none := by
  refine former_checker_is_refused (acked := fun r t => r = 20 ∧ t = 20)
    (start := 200) (v := 20) (t := 20) (R := 35) (h := log e18)
    (fun l h => ?_) rfl (teamAt35_reflects.completes e18_consistent.oneVersion) ⟨rfl, rfl⟩
    (by decide) fun _ _ _ R' from_ _ => ?_
  · cases h
    exact ⟨200, Nat.le_refl _, fun _ _ h _ => h.1 ▸ by decide⟩
  · refine not_in_of_this (fun e hr => ?_) fun u h => (e18_orphaned R' from_ u h).elim
    exact (Option.some.inj (e18_recreated.rules_of_rule hr)).symm

end SungmaCheck.ServiceCases
