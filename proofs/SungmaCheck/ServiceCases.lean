import SungmaCheck.LibraryCases
import SungmaCheck.Refusals
import SungmaCheck.Service

/-!
# The service on the edge cases

E27, E28, E31, E41, E42, E47 to E49, E52 to E54, E57 and E58 of
`docs/check-service-assume-guarantee.md`, with runs, and former checkers. The checkers of every relation are the members of
`team:eng#member` unless a case says otherwise, and the limit is 10.
-/

namespace SungmaCheck.ServiceCases

open Guarantees Evaluator Revision Library Runs Service Snapshot Timeline TimelineCases Cases
  LibraryCases

/-- What the filter finds looking for the live relation, then what each check finds. -/
def three (epoch filter question : Library.Moment) : Service.Moment :=
  ⟨epoch.reply, epoch.store, filter, question⟩

/-- Nothing changes during the request. -/
def _root_.SungmaCheck.Service.Moment.both (m : Library.Moment) : Service.Moment := three m m m

def checker : Subjectset → Nat → Subjectset := fun _ _ => members eng

/-- alice is a checker, and bob views `file:x`. -/
def facts : Facts := [(members eng, alice), (viewers file, bob)]

def at_ (R : Nat) (St : Store) : Service.Moment := .both (moment R St)

def now : Service.Moment := at_ 1 (store rules facts)

def asks (n : Subjectset := viewers file) (s : Subject := bob) (floor : Option Nat := none) :
    Request :=
  ⟨alice, LibraryCases.asks n s floor⟩

deriving instance DecidableEq for Found, Filtered, Answer

/-- What the filter came to, when it doesn't let the caller through. -/
def stoppedBy (m : Service.Moment) (r : Request)
    (checkers : Subjectset → Nat → Subjectset := checker) : Option Filtered :=
  let f := filter checkers 10 m r
  match f.result with
    | .member _ => none
    | _ => some f

/-- The filter's check returned not member: the caller isn't a checker. -/
def notChecker (R : Nat := 1) (p : Nat := 0) : Filtered := .checked p ⟨.notMember R, some R, [], []⟩

/-- A failed read kept the filter's check from a verdict. -/
def cannotTell : Filtered := .checked 0 ⟨.error true, some 1, [], [.failedRead]⟩

/-- What the caller is told once its event is recorded. -/
def answer (m : Service.Moment) (r : Request)
    (checkers : Subjectset → Nat → Subjectset := checker) : Answer :=
  toldOf checkers 10 true m r

/-- No fact can be read, and every rewrite can. -/
def unreadFacts : Service.Moment := at_ 1 ⟨(store rules facts).rule, fun _ => .failed⟩

/-! ## Who is let through: E42 and E48 -/

def checkOf (id relation : String) : Subjectset := ⟨⟨"sungma.check", id⟩, relation⟩

def relationCheckers : Subjectset → Nat → Subjectset :=
  fun n _ => checkOf (n.object.ns ++ "/" ++ n.relation) "checker"

def withCheckers : Subjectset → Option Rewrite :=
  fun n => if n.object.ns = "sungma.check" then some .this else rules n

/-- E42: alice is a checker of `file/viewer` and of no other relation. She gets
answers about `file:x#viewer`, and is refused on `file:x#owner` and
`folder:specs#viewer`. -/
theorem e42_one_relation :
    let m := Service.Moment.both { moment 1 (store withCheckers
      [(relationCheckers (viewers file) 0, alice), (viewers file, bob)]) with
      names := .ok (LibraryCases.names ["sungma.check", "checker", "file/viewer", "file/owner",
        "folder/viewer"]) }
    answer m asks relationCheckers = .result (.member 1) ∧
      answer m (asks (owners file)) relationCheckers = .refused ∧
      answer m (asks (viewers specs)) relationCheckers = .refused := by
  decide

def withExclusion : Subjectset → Option Rewrite := fun n =>
  if n.object.ns = "sungma.check" then
    match n.relation with
    | "parent" | "excluded" => some .this
    | "checker" => some (.excl (.union .this (.via "parent" "checker")) (.computed "excluded"))
    | _ => none
  else rules n

/-- E49: alice is a checker of all of `file`, through `team:eng`. Excluded from
`file/owner`, alice is refused on `file:x#owner`, even with a fact that names alice there, and
still gets answers about `file:x#viewer`. Excluded from `file`, alice is refused on both,
and with a fact that names alice for `file/viewer` gets answers about that one. -/
theorem e49_excluded :
    let linked : Facts :=
      [(checkOf "file/viewer" "parent", .resource ⟨"sungma.check", "file"⟩),
        (checkOf "file/owner" "parent", .resource ⟨"sungma.check", "file"⟩),
        (checkOf "file" "checker", .set (members eng)), (members eng, alice),
        (viewers file, bob), (owners file, bob)]
    let m (also : Facts) := Service.Moment.both {
      moment 1 (store withExclusion (linked ++ also)) with
      names := .ok (LibraryCases.names ["sungma.check", "checker"]) }
    let answers (also : Facts) :=
      (answer (m also) asks relationCheckers,
        answer (m also) (asks (owners file)) relationCheckers)
    answers [] = (.result (.member 1), .result (.member 1)) ∧
      answers [(checkOf "file/owner" "excluded", alice)] = (.result (.member 1), .refused) ∧
      answers [(checkOf "file/owner" "excluded", alice), (checkOf "file/owner" "checker", alice)] =
        (.result (.member 1), .refused) ∧
      answers [(checkOf "file" "excluded", alice)] = (.refused, .refused) ∧
      answers [(checkOf "file" "excluded", alice), (checkOf "file/viewer" "checker", alice)] =
        (.result (.member 1), .refused) := by
  decide

/-- E48: a name Sungma has no record of has no live relation, so nobody is a
checker and the request is refused, as it is with a record of the name.
The event says that none is live, and at which revision. -/
theorem e48_unrecorded_name :
    let recorded := Service.Moment.both { moment 1 (store rules facts) with
      names := .ok (LibraryCases.names ["editor"]) }
    answer now (asks (editors file)) = .refused ∧
      answer recorded (asks (editors file)) = .refused ∧
      stoppedBy now (asks (editors file)) = some (.notLive 1) ∧
      stoppedBy recorded (asks (editors file)) = some (.notLive 1) := by
  decide

/-- G12: a lookup that fails in either check is the caller's error. -/
theorem lookup_fails_in_one_check :
    let filter : Service.Moment := { now with filter := { now.filter with names := .failed } }
    let question : Service.Moment := { now with question := { now.question with names := .bad } }
    answer filter asks = .result (.error true) ∧ stoppedBy filter asks = some cannotTell ∧
      answer question asks = .result (.error false) := by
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
error says not to retry. Without it the filter can't tell, and that error says to
retry. -/
theorem failed_read_in_the_filter :
    let ask := asks (viewers file) alice
    let through := at_ 1 (secondPath [(members eng, alice)])
    let not := at_ 1 (secondPath [])
    let filters (m : Service.Moment) := found 10 m.filter (asksChecker checker ask 0)
    answer through ask = .result (.error false) ∧
      (found 10 through.question ask.question).reasons = [.contradictory] ∧
      (filters through).result = .member 1 ∧
      (filters not).result = .error true ∧ (filters not).reasons = [.failedRead] ∧
      answer not ask = .result (.error true) ∧ stoppedBy not ask = some cannotTell := by
  decide

/-! ## Runs: E27, E28, E47 and E53 -/

/-- mallory asks about one relation after another. -/
def probe (n : Subjectset) : Request := ⟨mallory, ⟨n, bob, none⟩⟩

def eventOf (r : Request) (id number : Nat) (m : Service.Moment := now) : Event :=
  event checker 10 m r id 0 number

def first : Event := eventOf asks 100 0

/-- The same request made again. -/
def second : Event := eventOf asks 101 1

def member : Found := found 10 now.question (LibraryCases.asks)

theorem member_result : member.result = .member 1 := by decide

theorem answered : serve checker 10 now asks = some member := by
  have is : (filter checker 10 now asks).result = .member 1 := by decide
  unfold serve
  rw [is]
  rfl

/-- mallory is refused on both relations, as not a checker. -/
theorem probes_refused (n : Subjectset) (is : n = viewers file ∨ n = owners file) :
    serve checker 10 now (probe n) = none ∧
      stoppedBy now (probe n) = some notChecker := by
  have refused : answer now (probe n) = .refused := by rcases is with rfl | rfl <;> decide
  exact ⟨(told_refused refused.symm).1, by rcases is with rfl | rfl <;> decide⟩

/-- E53: one event holds both results, with their grounds: that alice is a checker,
and the verdict on bob. Of mallory it holds the filter's not member and nothing on
bob, and of a latest that can't be read, the filter's error and nothing on bob. -/
theorem e53_one_event_two_checks :
    (∃ f g, first.filter = .checked 0 f ∧ first.question = some g ∧
      f.result = .member 1 ∧ f.grounds = [(members eng, alice)] ∧
      g.result = .member 1 ∧ g.grounds = [(viewers file, bob)]) ∧
    (∃ f, (eventOf (probe (viewers file)) 100 0).filter = .checked 0 f ∧
      f.result = .notMember 1 ∧ (eventOf (probe (viewers file)) 100 0).question = none) ∧
    let unread := Service.Moment.both { moment 1 (store rules facts) with reply := .failed }
    (eventOf asks 100 0 unread).filter = .unread none false ∧
      (eventOf asks 100 0 unread).question = none := by
  refine ⟨⟨_, member, rfl, answered, ?_, ?_, member_result, ?_⟩, ⟨_, rfl, ?_, ?_⟩, rfl, rfl⟩
  · decide
  · decide
  · decide
  · decide
  · exact (probes_refused _ (.inl rfl)).1

theorem events_differ : second ≠ first := fun h => absurd (congrArg Event.id h) (by decide)

theorem told_member (recorded : Bool) :
    toldOf checker 10 recorded now asks =
      .result (if recorded then .member 1 else .error true) := by
  unfold toldOf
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

/-- G12, G19: a caller found not to be a checker is refused, one the filter couldn't
tell about gets an error, and the event says which. -/
theorem refused_or_cannot_tell :
    let unknown := at_ 1 ⟨fun _ => .failed, (store rules facts).facts⟩
    stoppedBy now (probe (viewers file)) = some notChecker ∧
      answer unreadFacts (probe (viewers file)) = .result (.error true) ∧
      stoppedBy unreadFacts (probe (viewers file)) = some cannotTell ∧
      answer unknown (probe (viewers file)) = .result (.error true) ∧
      stoppedBy unknown (probe (viewers file)) = some (.unread (some 1) false) := by
  decide

/-- E54, and what G20 leaves open: with one store, whose facts about the checkers can't be
read, mallory gets an error for a live relation and a refusal for a name with none. -/
theorem error_shows_a_live_relation :
    answer unreadFacts (probe (viewers file)) = .result (.error true) ∧
      answer unreadFacts (probe (editors file)) = .refused := by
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
  have refused : ∀ recorded, .refused = toldOf checker 10 recorded now (probe n) := by
    intro recorded
    rcases is with rfl | rfl <;> cases recorded <;> decide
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
    answer now (asks (viewers file) (.identity "stranger")) = .result (.notMember 1) ∧
      answer now (asks (viewers file) mallory) =
        answer now (asks (viewers file) (.identity "stranger")) := by
  decide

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
    answer (at_ 100 at100) (probe (viewers file)) = .result (.notMember 100) := by
  decide

/-- E31: at 102 she is refused, whatever a store that agrees with the history
there gives. -/
theorem e31_refused_at_102 (St : Store)
    (c : (snapshot (log e31) 102).Completes St.answers.reads) :
    serve checker 10 (at_ 102 St) (probe (viewers file)) = none := by
  refine not_a_checker_is_not_let_through (T := 102) rfl c fun _ _ _ _ => not_in_of_this (fun e hr => ?_)
    fun u h => ?_
  · exact (Option.some.inj (e31_unchanged.rules_of_rule (fun _ k => k) hr)).symm
  · have := List.mem_singleton.1 ((e31_at_102 _ _).1 h)
    simp [checker, bobViews, members, viewers, eng, file] at this

/-- E31: removed while its request is being answered, after the filter's check read the
latest, mallory gets that one answer. It tells of bob, added after mallory's removal. Removed
before that check, mallory is refused. -/
theorem e31_removed_during_the_request :
    let before := moment 100 at100
    let after := moment 102 at102
    answer (three before before after) (probe (viewers file)) = .result (.member 102) ∧
      answer (three before after after) (probe (viewers file)) = .refused := by
  decide

/-- E58: a floor ahead of the latest is the error of the question's check, so only a
checker gets it. A latest that reaches the floor by then answers it. -/
theorem floor_reaches_only_the_question :
    let ahead := asks (floor := some 5)
    let caughtUp := { now with question := { now.question with reply := .ok 5 } }
    answer now ahead = .result (.error true) ∧
      answer now { ahead with caller := mallory } = .refused ∧
      answer caughtUp ahead = .result (.member 5) := by
  decide

/-- G13 on the relation that holds the checkers: alice is a member of
`team:eng#member` at 15, and by E18's history the namespace `team` is retired and
declared again, so at 35 she is refused. -/
theorem retired_team_membership_is_not_passed_on (St : Store)
    (c : (snapshot (log e18) 35).Completes St.answers.reads) (q : Question) :
    serve checker 10 (at_ 35 St) ⟨alice, q⟩ = none :=
  not_a_checker_is_not_let_through (T := 35) rfl c fun _ _ _ _ isIn =>
    Snapshot.not_in_and_out _ _ _ ⟨isIn, e18_refers_to_the_first_relation.2.2⟩

/-! ## Checkers of a retired relation -/

/-- `sungma.check:file/viewer`, told apart by its epoch. -/
def viewerCheckers (p : Nat) : Subjectset :=
  checkOf (if p = 0 then "file/viewer@0" else "file/viewer@30") "checker"

def ofViewer : Subjectset → Nat → Subjectset := fun _ p => viewerCheckers p

/-- `file` retires `viewer` at 20 and declares another at 30. The one fact makes
alice a checker of the first, written at 5. -/
def firstChecker (R : Nat) : Store :=
  ⟨fun n => .ok (if n = viewers file then
      if R < 20 then some (viewer, 0) else if R < 30 then none else some (viewer, 30)
    else (withCheckers n).map (·, 0)),
    fun n => .ok (if n = viewerCheckers 0 then [(alice, 5)] else [])⟩

def asked (R : Nat) (St : Store) : Library.Moment :=
  { moment R St with
    names := .ok (LibraryCases.names
      ["sungma.check", "checker", "file/viewer@0", "file/viewer@30"]) }

def askedAt (R : Nat) : Service.Moment := .both (asked R (firstChecker R))

/-- G12, E48: she is let through at 15, and refused once the relation is retired
and once another of its name is declared. -/
theorem retired_viewer_checker_is_refused :
    answer (askedAt 15) asks ofViewer = .result (.notMember 15) ∧
      answer (askedAt 25) asks ofViewer = .refused ∧
      answer (askedAt 35) asks ofViewer = .refused ∧
      stoppedBy (askedAt 35) asks ofViewer = some (notChecker 35 30) := by
  decide

/-- As `firstChecker`, with bob a viewer under the second relation, written at 31. -/
def thenBob (R : Nat) : Store :=
  ⟨(firstChecker R).rule, fun n =>
    if n = viewers file then .ok (if 31 ≤ R then [(bob, 31)] else []) else (firstChecker R).facts n⟩

/-- E57: `file/viewer` is replaced by another of its name while the request of its checker
is answered, and alice gets that one answer, on the second relation. If it is only retired
by then, the answer is not member. Once the filter finds the second one live, alice is
refused. -/
theorem replaced_during_the_request :
    let at_ (R : Nat) := asked R (thenBob R)
    let told (e f q : Nat) := answer (three (at_ e) (at_ f) (at_ q)) asks ofViewer
    told 15 15 35 = .result (.member 35) ∧ told 15 35 35 = .result (.member 35) ∧
      told 15 15 25 = .result (.notMember 25) ∧ told 15 25 25 = .result (.notMember 25) ∧
      told 25 35 35 = .refused ∧ told 35 35 35 = .refused := by
  decide

/-- E57: and the event then names the first relation, by its epoch 0, beside the revision 35
at which the second is live. -/
theorem replaced_event_names_the_first :
    let m := three (asked 15 (thenBob 15)) (asked 35 (thenBob 35)) (asked 35 (thenBob 35))
    ∃ f, (event ofViewer 10 m asks 100 0 0).filter = .checked 0 f ∧
      f.result = .member 35 ∧ f.revision = some 35 :=
  ⟨_, rfl, by decide, by decide⟩

/-- The hypotheses of `retired_checkers_are_not_let_through` hold together. -/
theorem retired_checkers_instance : serve ofViewer 10 (askedAt 35) asks = none := by
  refine retired_checkers_are_not_let_through (p := 0) (k := 30) (x := viewer) (R := 35) (T := 35)
    (S := ⟨withCheckers, fun n s => n = viewerCheckers 0 ∧ s = alice⟩) rfl ⟨?_, ?_, ?_⟩ ⟨rfl, rfl⟩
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

/-- The hypotheses of `former_checker_is_not_let_through` hold together: the removal of
mallory is acknowledged at instant 101, the request is received at 200, and the floor it
sends, 50, is one at which mallory was a checker. -/
theorem former_checker_instance :
    serve checker 10 (at_ 101 (store declared [(members eng, alice)]))
      ⟨mallory, ⟨viewers file, bob, some 50⟩⟩ = none := by
  have a5 : ∀ l, Read.ok 101 = .ok l →
      ∃ q, 200 ≤ q ∧ Covers (fun r t => r = 101 ∧ t = 101) l q := by
    rintro _ ⟨⟩
    exact ⟨200, Nat.le_refl _, fun _ _ h _ => Nat.le_of_eq h.1⟩
  refine former_checker_is_not_let_through (acked := fun r t => r = 101 ∧ t = 101)
    (start := 200) (v := 101) (t := 101) (T := 101) (h := log stillAsks)
    a5 a5 rfl (store_agrees stillAsks_unchanged stillAsks_at_101) ⟨rfl, rfl⟩ (by decide)
    fun _ _ _ _ _ R' from_ to_ => ?_
  · obtain rfl : R' = 101 := Nat.le_antisymm to_ from_
    refine not_in_of_this (fun e hr => ?_) fun u h => ?_
    · exact (Option.some.inj (stillAsks_unchanged.rules_of_rule (fun _ k => k) hr)).symm
    · have := List.mem_singleton.1 ((stillAsks_at_101 _ _).1 h)
      obtain rfl := (Prod.mk.inj this).2
      simp [alice, mallory]

/-- A checker lost by namespace versions: `team` is retired at 20, which is
acknowledged at instant 20, and alice asks at 200. -/
theorem namespace_former_checker_is_not_let_through :
    serve checker 10 (at_ 35 teamAt35) asks = none := by
  have a5 : ∀ l, Read.ok 35 = .ok l →
      ∃ q, 200 ≤ q ∧ Covers (fun r t => r = 20 ∧ t = 20) l q := by
    rintro _ ⟨⟩
    exact ⟨200, Nat.le_refl _, fun _ _ h _ => h.1 ▸ by decide⟩
  refine former_checker_is_not_let_through (acked := fun r t => r = 20 ∧ t = 20)
    (start := 200) (v := 20) (t := 20) (T := 35) (h := log e18)
    a5 a5 rfl (teamAt35_reflects.completes e18_consistent.oneVersion) ⟨rfl, rfl⟩
    (by decide) fun _ _ _ _ _ R' from_ _ => ?_
  · refine not_in_of_this (fun e hr => ?_) fun u h => (e18_orphaned R' from_ u h).elim
    exact (Option.some.inj (e18_recreated.rules_of_rule hr)).symm

end SungmaCheck.ServiceCases
