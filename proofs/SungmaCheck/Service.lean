import SungmaCheck.Library
import SungmaCheck.Runs

/-!
# The service

`docs/check-service-assume-guarantee.md` in front of the library. The filter asks
the library whether the caller is a checker of the relation in the question, and
only a member verdict lets the question through, to a check of its own, each at the
latest it reads for itself. Not member refuses the caller, and an error there is the
caller's error. Each request has one event, which holds what both checks returned
and is recorded before the caller is told anything.
-/

namespace SungmaCheck.Service

open Guarantees Evaluator Revision Snapshot Library Runs

/-- Who asks, and what. A request's own id, and when it was received, are in its
event too and bear on nothing here. -/
structure Request where
  caller : Subject
  question : Question

/-- What one request finds. The filter reads the latest to find the live relation of
the name, and each of the two checks reads it again, in that order. -/
structure Moment where
  epochReply : Read Nat
  epochStore : Nat → Store
  filter : Library.Moment
  question : Library.Moment

/-- At `R`, the latest the filter first read, the relation the request asks about is
live, with the rewrite `x` and the epoch `p`. -/
def Moment.Live (m : Moment) (r : Request) (R : Nat) (x : Rewrite) (p : Nat) : Prop :=
  m.epochReply = .ok R ∧ (m.epochStore R).rule r.question.set = .ok (some (x, p))

/-- What the filter came to. -/
inductive Filtered where
  /-- What the library returned on whether the caller is a checker of the relation whose
  epoch is `p`. -/
  | checked (p : Nat) (f : Found)
  /-- At `R` there was no live relation to ask about. -/
  | notLive (R : Nat)
  /-- Whether there was one couldn't be read, at `R` or for want of one. -/
  | unread (R : Option Nat) (bad : Bool)

/-- Whether the caller is a checker, as far as the filter could tell. Member lets it
through, not member refuses it, and an error is handed back to it. -/
def Filtered.result : Filtered → Result
  | .checked _ f => f.result
  | .notLive R => .notMember R
  | .unread _ bad => .error !bad

section
variable (checker : Subjectset → Nat → Subjectset) (limit : Nat)

/-- The filter's question: is the caller in the closure of
`sungma.check:N/r#checker`. `p` is the epoch of `N/r`, and `checker` says which
subjectset that relation's checkers are. It has no floor. -/
def asksChecker (r : Request) (p : Nat) : Question :=
  ⟨checker r.question.set p, r.caller, none⟩

def filter (m : Moment) (r : Request) : Filtered :=
  match m.epochReply with
  | .ok R => match (m.epochStore R).rule r.question.set with
    | .ok (some (_, p)) => .checked p (found limit m.filter (asksChecker checker r p))
    | .ok none => .notLive R
    | .failed => .unread (some R) false
    | .bad => .unread (some R) true
  | .failed => .unread none false
  | .bad => .unread none true

/-- What the library returned for the request's question, or `none` when the filter
didn't let it through. -/
def serve (m : Moment) (r : Request) : Option Found :=
  match (filter checker limit m r).result with
  | .member _ => some (found limit m.question r.question)
  | _ => none

end

/-! ## Events and answers -/

/-- The event of a request (G10, G19). -/
structure Event where
  id : Nat
  process : Nat
  number : Nat
  request : Request
  filter : Filtered
  /-- What the library returned for the question, or `none` when it wasn't put to
  the library. -/
  question : Option Found

/-- What the caller is told. -/
inductive Answer where
  | result (r : Result)
  | refused

/-- A result as the caller gets it: an error that says to retry when the event
wasn't recorded. -/
def handedBack (recorded : Bool) (r : Result) : Result :=
  if recorded then r else .error true

/-- G11, G12: what the caller is told, from what its event holds: the question's
result, an error when the filter couldn't tell, and otherwise a refusal. It holds no
grounds or reasons. -/
def told (recorded : Bool) (filter : Filtered) : Option Found → Answer
  | some f => .result (handedBack recorded f.result)
  | none => match filter.result with
    | .error again => .result (handedBack recorded (.error again))
    | _ => .refused

/-- What is sent back for the request whose event has this number. -/
structure Reply where
  number : Nat
  request : Request
  answer : Answer

section
variable (checker : Subjectset → Nat → Subjectset) (limit process : Nat)

/-- What the caller is told of a request. `recorded` says whether its event was. -/
def toldOf (recorded : Bool) (m : Moment) (r : Request) : Answer :=
  told recorded (filter checker limit m r) (serve checker limit m r)

def event (m : Moment) (r : Request) (id process number : Nat) : Event :=
  ⟨id, process, number, r, filter checker limit m r, serve checker limit m r⟩

/-- Each request has one event, sent once both its checks have returned, and
nothing is sent back until that was acknowledged or given up on. -/
def service : Process Event Reply where
  id := Event.id
  number := Event.number
  makes e := ∃ m r, e = event checker limit m r e.id process e.number
  replies t a := (∀ b, .reply b ∈ t → b.number ≠ a.number) ∧
    ∃ e, e.number = a.number ∧ e.request = a.request ∧
      (.acked e ∈ t ∧ a.answer = told true e.filter e.question ∨
        .gaveUp e ∈ t ∧ a.answer = told false e.filter e.question)

end

/-! ## Recording: G10 and G19 -/

section
variable {checker : Subjectset → Nat → Subjectset} {limit process : Nat}
  {t before after : List (Action Event Reply)} {r : Request} {k : Nat} {answer : Answer}
  {result : Result} {e : Event} {R : Nat}

theorem told_verdict {recorded : Bool} {g : Filtered} {o : Option Found}
    (h : .result result = told recorded g o) (verdict : result.AnswersAt R) :
    recorded = true ∧ ∃ f, o = some f ∧ f.result = result := by
  cases o with
  | none =>
    simp only [told] at h
    split at h
    next => cases h; cases recorded <;> rcases verdict with v | v <;> cases v
    next => cases h
  | some f =>
    cases h
    cases recorded with
    | true => exact ⟨rfl, f, rfl, rfl⟩
    | false => rcases verdict with v | v <;> cases v

theorem told_refused {recorded : Bool} {g : Filtered} {o : Option Found}
    (h : .refused = told recorded g o) :
    o = none ∧ ∀ again, g.result ≠ .error again := by
  cases o with
  | some f => cases h
  | none =>
    simp only [told] at h
    split at h
    next => cases h
    next no => exact ⟨rfl, no⟩

/-- G10, G19: the caller is told something only after the request's own event was
acknowledged, agreeing with it, or after recording failed. Then a refusal stays one,
and anything else is an error that says to retry. -/
theorem recorded_before_answered
    (run : (service checker limit process).Run (before ++ .reply ⟨k, r, answer⟩ :: after)) :
    ∃ e, .attempt e ∈ before ∧ e.number = k ∧ e.request = r ∧
      (.acked e ∈ before ∧ answer = told true e.filter e.question ∨
        .gaveUp e ∈ before ∧ answer = told false e.filter e.question) :=
  let ⟨_, e, number, request, how⟩ := run before _ after rfl
  ⟨e, run.stopped.sent (how.imp And.left And.left), number, request, how⟩

/-- G10: before a verdict is returned, an event that agrees with it has been
acknowledged. -/
theorem verdict_has_an_event
    (run : (service checker limit process).Run
      (before ++ .reply ⟨k, r, .result result⟩ :: after)) (verdict : result.AnswersAt R) :
    ∃ e f, .acked e ∈ before ∧ e.number = k ∧ e.request = r ∧ e.question = some f ∧
      f.result = result := by
  obtain ⟨e, _, number, request, ⟨acked, same⟩ | ⟨_, same⟩⟩ := recorded_before_answered run
  · obtain ⟨_, f, is, agrees⟩ := told_verdict same verdict
    exact ⟨e, f, acked, number, request, is, agrees⟩
  · cases (told_verdict same verdict).1

/-- G10 with A4: the event store holds that event. -/
theorem verdict_event_kept {kept : Event → Prop}
    (run : (service checker limit process).Run
      (before ++ .reply ⟨k, r, .result result⟩ :: after)) (verdict : result.AnswersAt R)
    (a4 : Durable (before ++ .reply ⟨k, r, .result result⟩ :: after) kept) :
    ∃ e f, kept e ∧ e.number = k ∧ e.request = r ∧ e.question = some f ∧ f.result = result :=
  let ⟨e, f, acked, rest⟩ := verdict_has_an_event run verdict
  ⟨e, f, a4 e (List.mem_append_left _ acked), rest⟩

/-- Each event is one that `event` makes. -/
theorem made_event (run : (service checker limit process).Run t) (mem : .attempt e ∈ t) :
    ∃ m, e = event checker limit m e.request e.id process e.number := by
  obtain ⟨_, _, _, ⟨⟨m, r, made_⟩, _⟩⟩ := run.enabled mem
  obtain rfl : e.request = r := (congrArg Event.request made_).trans rfl
  exact ⟨m, made_⟩

end

/-! ## The service's guarantees -/

section
variable {checker : Subjectset → Nat → Subjectset} {limit process : Nat} {m : Moment}
  {r : Request} {out : Found} {R T U : Nat} {S S' : Snapshot}

theorem filter_live {x : Rewrite} {p : Nat} (live : m.Live r R x p) :
    filter checker limit m r = .checked p (found limit m.filter (asksChecker checker r p)) := by
  simp [filter, live.1, live.2]

theorem filter_chosen (at_ : m.filter.reply = .ok T) (p : Nat) :
    Library.chosen m.filter (asksChecker checker r p) = .read T :=
  (congrArg (choose none) at_).trans latest_read

theorem found_revision {m : Library.Moment} {q : Question} (at_ : Library.chosen m q = .read R) :
    (found limit m q).revision = some R := by
  change (Library.chosen m q).revision = some R
  rw [at_]
  rfl

/-- What the filter came to, in each case it can come to. Each names the revision it
was at: the latest its own check read, or the one it looked for the relation at. -/
theorem filter_cases :
    (∃ R x p, m.Live r R x p ∧
        filter checker limit m r = .checked p (found limit m.filter (asksChecker checker r p))) ∨
      (∃ R, m.epochReply = .ok R ∧ (m.epochStore R).rule r.question.set = .ok none ∧
        filter checker limit m r = .notLive R) ∨
      ∃ bad, filter checker limit m r = .unread m.epochReply.known bad := by
  unfold filter Moment.Live
  cases reply : m.epochReply with
  | ok R =>
    cases rule : (m.epochStore R).rule r.question.set with
    | ok o =>
      cases o with
      | none => exact .inr (.inl ⟨R, rfl, rule, by simp [rule]⟩)
      | some y => exact .inl ⟨R, y.1, y.2, ⟨rfl, rule⟩, by simp [rule]⟩
    | _ => exact .inr (.inr ⟨_, by simp [rule, Read.known]; rfl⟩)
  | _ => exact .inr (.inr ⟨_, rfl⟩)

/-- G4, G12: a latest that can't be read, when the filter looks for the live relation
or when its check starts, lets nobody through. The caller gets an error, which says not
to retry only of bad data. -/
theorem unread_latest_lets_nobody_through (bad : Bool)
    (unread : m.epochReply = (if bad then .bad else .failed) ∨
      (∃ R x p, m.Live r R x p) ∧ m.filter.reply = (if bad then .bad else .failed)) :
    serve checker limit m r = none ∧
      toldOf checker limit true m r = .result (.error !bad) := by
  have is : (filter checker limit m r).result = .error !bad := by
    rcases unread with h | ⟨⟨R, x, p, live⟩, h⟩
    · cases bad <;> simp at h <;> simp [filter, h, Filtered.result]
    · rw [filter_live live]
      cases bad <;> simp at h <;>
        simp [Filtered.result, found, evaluation, Library.chosen, choose, h, Choice.retry]
  have none_ : serve checker limit m r = none := by simp [serve, is]
  exact ⟨none_, by simp [toldOf, none_, told, is, handedBack]⟩

/-- G12: a caller let through is a member of the checkers of a relation of the name
live at `R`, by a check of its own at the latest `T` that it read. -/
theorem let_through (h : (filter checker limit m r).result = .member T) :
    ∃ R x p, m.Live r R x p ∧
      filter checker limit m r = .checked p (found limit m.filter (asksChecker checker r p)) ∧
      m.filter.reply = .ok T ∧
      (found limit m.filter (asksChecker checker r p)).result = .member T ∧
      (evaluate (m.filter.store T) limit (asksChecker checker r p) T).result = .member T ∧
      ∃ N, m.filter.names = .ok N ∧ N.lookUp (asksChecker checker r p) = .ids := by
  rcases filter_cases (checker := checker) (limit := limit) (m := m) (r := r) with
    ⟨R, x, p, live, is⟩ | ⟨R, _, _, is⟩ | ⟨bad, is⟩
  · rw [is] at h
    have member : (found limit m.filter (asksChecker checker r p)).result = .member T := h
    have at_ := (Library.served_verdict_revision (limit := limit) (.inl member)).1
    have atT : (found limit m.filter (asksChecker checker r p)).result =
        (atRevision limit m.filter (asksChecker checker r p) T).result :=
      congrArg Outcome.result (evaluation_at at_)
    obtain ⟨N, read, covered, evaluated⟩ := member_was_evaluated (atT.symm.trans member)
    exact ⟨R, x, p, live, is, chosen_latest at_, member, evaluated, N, read, covered⟩
  · rw [is] at h
    cases h
  · rw [is] at h
    cases h

/-- What a request that isn't refused gets is what the library gives for its
question. -/
theorem served_is_the_librarys (h : serve checker limit m r = some out) :
    out = found limit m.question r.question := by
  unfold serve at h
  split at h
  next => exact (Option.some.inj h).symm
  next => cases h

/-- G12: the question is put to the library only for a checker. -/
theorem served_was_let_through (h : serve checker limit m r = some out) :
    ∃ T, (filter checker limit m r).result = .member T := by
  unfold serve at h
  split at h
  next T is => exact ⟨T, is⟩
  next => cases h

/-- G12: the filter comes to the same whatever floor the request has. -/
theorem filter_ignores_the_floor (floor : Option Nat) :
    filter checker limit m ⟨r.caller, r.question.set, r.question.subject, floor⟩ =
      filter checker limit m r := rfl

/-- G12: a filter whose lookup fails lets nobody through. -/
theorem failed_lookup_lets_nobody_through (failed : ∀ N, m.filter.names ≠ .ok N) :
    serve checker limit m r = none :=
  Option.eq_none_iff_forall_ne_some.2 fun _ h =>
    let ⟨_, through⟩ := served_was_let_through h
    let ⟨_, _, _, _, _, _, _, _, N, read, _⟩ := let_through through
    failed N read

/-- G12: a filter whose question holds a name, resource id or identity with no
record lets nobody through. -/
theorem unrecorded_name_lets_nobody_through
    (unrecorded : ∀ p N, m.filter.names = .ok N →
      N.lookUp (asksChecker checker r p) ≠ .ids) : serve checker limit m r = none :=
  Option.eq_none_iff_forall_ne_some.2 fun _ h =>
    let ⟨_, through⟩ := served_was_let_through h
    let ⟨_, _, p, _, _, _, _, _, N, read, covered⟩ := let_through through
    unrecorded p N read covered

/-- G4, G14: with nothing to read at when the question's check starts, a caller let
through gets the error before its question is evaluated, and it says not to retry only
of a latest that read as bad data. -/
theorem no_revision_evaluates_nothing (none_ : ∀ U, Library.chosen m.question r.question ≠ .read U)
    (h : serve checker limit m r = some out) :
    out.result = .error (Library.chosen m.question r.question).retry ∧ out.grounds = [] := by
  have same := Library.no_revision_evaluates_nothing (limit := limit) none_
  obtain rfl := served_is_the_librarys h
  exact ⟨congrArg Outcome.result same, congrArg Outcome.grounds same⟩

/-- G4: a served verdict is at the `U` its own check chose, which is at or after the
floor. -/
theorem served_verdict_revision (h : serve checker limit m r = some out)
    (verdict : out.result.AnswersAt U) :
    Library.chosen m.question r.question = .read U ∧ r.question.Accepts U := by
  obtain rfl := served_is_the_librarys h
  exact Library.served_verdict_revision (limit := limit) verdict

/-- G4: a served verdict is at what reading the latest gave its own check. -/
theorem served_verdict_at_latest (h : serve checker limit m r = some out)
    (verdict : out.result.AnswersAt U) : m.question.reply = .ok U :=
  chosen_latest (served_verdict_revision h verdict).1

/-- G12: a served verdict is at a revision no earlier than the one at which the caller
was found to be a checker. Rests on the latest never going back (A5). -/
theorem verdict_no_earlier_than_the_filters (a5 : Forward m.filter.reply m.question.reply)
    (h : serve checker limit m r = some out) (verdict : out.result.AnswersAt U) :
    ∃ T, (filter checker limit m r).result = .member T ∧ T ≤ U :=
  let ⟨T, through⟩ := served_was_let_through h
  let ⟨_, _, _, _, _, reply, _⟩ := let_through through
  ⟨T, through, a5 T U reply (served_verdict_at_latest h verdict)⟩

/-- G12: a caller let through is a checker in any snapshot that agrees with what
the filter's reads at `T` give. -/
theorem let_through_is_a_checker (through : (filter checker limit m r).result = .member T)
    (completes : S.Completes (m.filter.store T).answers.reads) :
    ∃ R x p, m.Live r R x p ∧ S.In (checker r.question.set p) r.caller := by
  obtain ⟨R, x, p, live, _, reply, member, _⟩ := let_through through
  exact ⟨R, x, p, live, member_holds (limit := limit) (filter_chosen reply p) completes member⟩

/-- G12: the caller is a checker in a snapshot at `T`, and the verdict holds in one at
`U`, any that agree with what each check's reads give. A1 makes the view at each
revision one. A not member from the lookup alone rests on A1's lookups. -/
theorem two_snapshots (through : (filter checker limit m r).result = .member T)
    (asked : Library.chosen m.question r.question = .read U)
    (h : serve checker limit m r = some out)
    (c : S.Completes (m.filter.store T).answers.reads)
    (c' : S'.Completes (m.question.store U).answers.reads) :
    (∃ R x p, m.Live r R x p ∧ S.In (checker r.question.set p) r.caller) ∧
      (∀ V, out.result = .member V → S'.In r.question.set r.question.subject) ∧
      (∀ V, out.result = .notMember V →
        (∀ N, m.question.names = .ok N → N.lookUp r.question ≠ .ids → N.Records S') →
        S'.Out r.question.set r.question.subject) := by
  obtain rfl := served_is_the_librarys h
  exact ⟨let_through_is_a_checker through c, verdict_holds (m := m.question) asked c'⟩

/-- G12: a caller that isn't a checker at `T`, by what the filter's reads give, isn't let
through. `refused_or_unsettled` says what it gets. -/
theorem not_a_checker_is_not_let_through (at_ : m.filter.reply = .ok T)
    (c : S.Completes (m.filter.store T).answers.reads)
    (no : ∀ R x p, m.Live r R x p → ¬ S.In (checker r.question.set p) r.caller) :
    serve checker limit m r = none := by
  refine Option.eq_none_iff_forall_ne_some.2 fun _ h => ?_
  obtain ⟨V, through⟩ := served_was_let_through h
  obtain ⟨_, _, _, _, _, reply, _⟩ := let_through through
  obtain rfl : T = V := Read.ok.inj (at_.symm.trans reply)
  obtain ⟨R, x, p, live, isIn⟩ := let_through_is_a_checker through c
  exact no R x p live isIn

/-- G12: when no relation of the name is live at the latest the filter first read, or
that can't be read, nobody is let through. -/
theorem nobody_through_unless_live (no : ∀ R x p, ¬ m.Live r R x p) :
    serve checker limit m r = none :=
  Option.eq_none_iff_forall_ne_some.2 fun _ h =>
    let ⟨_, through⟩ := served_was_let_through h
    let ⟨R, x, p, live, _⟩ := let_through through
    no R x p live

/-- G12: a fact on a retired relation's checkers makes nobody a checker of a later
one of the same name, once the filter has read the later one as live. `p` is the retired
relation's epoch and `k` the live one's. The two have different checker subjectsets, and
every fact is written for the retired one's. -/
theorem retired_checkers_are_not_let_through {p k : Nat} {x : Rewrite}
    (at_ : m.filter.reply = .ok T)
    (c : S.Completes (m.filter.store T).answers.reads)
    (live : m.Live r R x k)
    (apart : checker r.question.set p ≠ checker r.question.set k)
    (only : ∀ n s, S.facts n s → n = checker r.question.set p)
    (this : ∀ e, S.rule (checker r.question.set k) = some e → e = .this) :
    serve checker limit m r = none := by
  refine not_a_checker_is_not_let_through at_ c fun R' _ k' live' => ?_
  obtain rfl : R = R' := Read.ok.inj (live.1.symm.trans live'.1)
  obtain rfl : k = k' :=
    (Prod.mk.inj (Option.some.inj (Read.ok.inj (live.2.symm.trans live'.2)))).2
  exact not_in_of_this this fun u f => (apart (only _ _ f).symm).elim

/-- G12: somebody who stopped being a checker in a write acknowledged before the
request was received, at `start`, at revision `v`, and has not been one again up to
`T`, isn't let through, whatever floor it sends. It can be by any change: a retired
fact, a rewrite, a retired namespace or relation. The relation is the one live at an `R`
that takes that write in too. Rests on A1 and A5. -/
theorem former_checker_is_not_let_through {acked : Acks} {start v t : Nat} {h : Timeline.History}
    (a5 : ∀ l, m.epochReply = .ok l → ∃ q, start ≤ q ∧ Covers acked l q)
    (a5' : ∀ l, m.filter.reply = .ok l → ∃ q, start ≤ q ∧ Covers acked l q)
    (at_ : m.filter.reply = .ok T)
    (a1 : (Timeline.snapshot h T).Completes (m.filter.store T).answers.reads)
    (ack : acked v t) (before : t < start)
    (gone : ∀ R x p, v ≤ R → m.Live r R x p →
      ∀ T', v ≤ T' → T' ≤ T →
        ¬ (Timeline.snapshot h T').In (checker r.question.set p) r.caller) :
    serve checker limit m r = none := by
  have takes_in : ∀ {reply : Read Nat} {l : Nat},
      (∀ l, reply = .ok l → ∃ q, start ≤ q ∧ Covers acked l q) → reply = .ok l → v ≤ l :=
    fun a5 is => takes_in_all_before_start (floor := none) a5 ((congrArg (choose none) is).trans latest_read) ack before
  exact not_a_checker_is_not_let_through at_ a1 fun R x p live =>
    gone R x p (takes_in a5 live.1) live T (takes_in a5' at_) (Nat.le_refl _)

/-- G12: a caller not let through is refused when the filter came to not member,
whether or not the event was recorded. Otherwise the filter couldn't tell, and the
caller gets that error, or one that says to retry when the event wasn't recorded. -/
theorem refused_or_unsettled (recorded : Bool) (not : serve checker limit m r = none) :
    (toldOf checker limit recorded m r = .refused ∧
        ∃ T, (filter checker limit m r).result = .notMember T) ∨
      ∃ again, toldOf checker limit recorded m r = .result (handedBack recorded (.error again)) ∧
        (filter checker limit m r).result = .error again := by
  simp only [toldOf, not, told]
  cases is : (filter checker limit m r).result with
  | member T => simp [serve, is] at not
  | notMember T => exact .inl ⟨rfl, T, rfl⟩
  | error again => exact .inr ⟨again, rfl, rfl⟩

/-- G12: nobody is refused who is a checker. The filter came to not member, and when it
found a relation live, its check read a latest `T`. In any snapshot that agrees with what
its reads at `T` give, the caller is out of the checkers of that relation. A not member
from the lookup alone rests on A1's lookups. -/
theorem refused_is_no_checker {recorded : Bool}
    (refused : toldOf checker limit recorded m r = .refused) :
    (∃ T, (filter checker limit m r).result = .notMember T) ∧
      ∀ R x p, m.Live r R x p → ∃ T, m.filter.reply = .ok T ∧
        ∀ S : Snapshot, S.Completes (m.filter.store T).answers.reads →
          (∀ N, m.filter.names = .ok N → N.lookUp (asksChecker checker r p) ≠ .ids →
            N.Records S) → S.Out (checker r.question.set p) r.caller := by
  rcases refused_or_unsettled recorded (told_refused refused.symm).1 with
    ⟨_, T, out⟩ | ⟨_, error, _⟩
  · refine ⟨⟨T, out⟩, fun R x p live => ?_⟩
    rw [filter_live live] at out
    have at_ := (Library.served_verdict_revision (limit := limit) (.inr out)).1
    exact ⟨T, chosen_latest at_, fun S c a1 => (verdict_holds (limit := limit) at_ c).2 T out a1⟩
  · rw [error] at refused
    cases refused

/-- G20: a question about a name the store gives no live relation of is refused,
whatever record there is of the name. -/
theorem not_live_is_refused (recorded : Bool) (at_ : m.epochReply = .ok R)
    (none_ : (m.epochStore R).rule r.question.set = .ok none) :
    toldOf checker limit recorded m r = .refused := by
  have is : filter checker limit m r = .notLive R := by simp [filter, at_, none_]
  simp [toldOf, serve, is, told, Filtered.result]

/-- The same request with other records of names. -/
def Moment.withNames (m : Moment) (N M : Names) : Moment :=
  { m with filter := { m.filter with names := .ok N }, question := { m.question with names := .ok M } }

/-- G11: what the service makes of a request is the same under two pairs of records
when, for each check, the lookups of its question come to the same. -/
theorem reply_ignores_names {N N' M M' : Names}
    (filter_ : ∀ R x p, m.Live r R x p →
      N.lookUp (asksChecker checker r p) = N'.lookUp (asksChecker checker r p))
    (question : M.lookUp r.question = M'.lookUp r.question) :
    serve checker limit (m.withNames N M) r = serve checker limit (m.withNames N' M') r ∧
      filter checker limit (m.withNames N M) r = filter checker limit (m.withNames N' M') r := by
  have asked : found limit (m.withNames N M).question r.question =
      found limit (m.withNames N' M').question r.question :=
    found_ignores_names (m := m.question) question
  have one : filter checker limit (m.withNames N M) r =
      filter checker limit (m.withNames N' M') r := by
    unfold filter
    change (match m.epochReply with
      | .ok R => (match (m.epochStore R).rule r.question.set with
        | .ok (some (_, p)) => _ | .ok none => _ | .failed => _ | .bad => _)
      | .failed => _ | .bad => _) =
      (match m.epochReply with
      | .ok R => (match (m.epochStore R).rule r.question.set with
        | .ok (some (_, p)) => _ | .ok none => _ | .failed => _ | .bad => _)
      | .failed => _ | .bad => _)
    cases reply : m.epochReply with
    | ok R =>
      cases rule : (m.epochStore R).rule r.question.set with
      | ok o =>
        cases o with
        | none => simp [rule]
        | some y =>
          simp only [rule]
          exact congrArg (Filtered.checked _)
            (found_ignores_names (m := m.filter) (filter_ R _ _ ⟨reply, rule⟩))
      | _ => simp [rule]
    | _ => rfl
  exact ⟨by simp only [serve, one, asked], one⟩

/-- G19: the event of a request whose question wasn't put to the library holds what
the filter came to, which didn't let the caller through. It names the latest the
filter's check read, or the one the filter looked for a live relation at, when there was
one. -/
theorem unserved_event {e : Event} {t : List (Action Event Reply)}
    (run : (service checker limit process).Run t) (mem : .attempt e ∈ t)
    (unserved : e.question = none) :
    ∃ m, e.filter = filter checker limit m e.request ∧ (∀ T, e.filter.result ≠ .member T) ∧
      ((∃ p f, e.filter = .checked p f ∧ ∀ T, m.filter.reply = .ok T → f.revision = some T) ∨
        (∃ R, m.epochReply = .ok R ∧ e.filter = .notLive R) ∨
        ∃ bad, e.filter = .unread m.epochReply.known bad) := by
  obtain ⟨m, made_⟩ := made_event run mem
  have q : serve checker limit m e.request = none :=
    (congrArg Event.question made_).symm.trans unserved
  have f : e.filter = filter checker limit m e.request := congrArg Event.filter made_
  refine ⟨m, f, fun T is => by simp [serve, ← f, is] at q, ?_⟩
  rcases filter_cases (checker := checker) (limit := limit) (m := m) (r := e.request) with
    ⟨_, _, p, _, is⟩ | ⟨R, reply, _, is⟩ | ⟨bad, is⟩
  · exact .inl ⟨p, _, f.trans is, fun T at_ => found_revision (filter_chosen at_ p)⟩
  · exact .inr (.inl ⟨R, reply, f.trans is⟩)
  · exact .inr (.inr ⟨bad, f.trans is⟩)

/-- G19: a refusal is sent only after its own event was acknowledged, or after
recording failed, and that event holds that the filter came to not member. It is sent
all the same. -/
theorem recorded_before_refused {before after : List (Action Event Reply)} {k : Nat}
    (run : (service checker limit process).Run (before ++ .reply ⟨k, r, .refused⟩ :: after)) :
    ∃ e T, .attempt e ∈ before ∧ e.number = k ∧ e.request = r ∧ e.question = none ∧
      e.filter.result = .notMember T ∧ (.acked e ∈ before ∨ .gaveUp e ∈ before) := by
  obtain ⟨e, sent, number, request, how⟩ := recorded_before_answered run
  have ⟨_, same⟩ : ∃ recorded, .refused = told recorded e.filter e.question :=
    how.elim (fun h => ⟨true, h.2⟩) fun h => ⟨false, h.2⟩
  have ⟨unserved, no⟩ := told_refused same
  obtain ⟨_, _, out, _⟩ := unserved_event run.stopped sent unserved
  cases is : e.filter.result with
  | member T => exact (out T is).elim
  | error again => exact (no again is).elim
  | notMember T =>
    exact ⟨e, T, sent, number, request, unserved, is, how.imp And.left And.left⟩

/-- G12: in a run, an event that holds a result for its question holds that the
filter's check returned member, at the latest `T` it read. So nobody else is told a
result. -/
theorem question_only_for_a_checker {e : Event} {out : Found} {t : List (Action Event Reply)}
    (run : (service checker limit process).Run t) (mem : .attempt e ∈ t)
    (answered : e.question = some out) :
    ∃ (m : Moment) (T p : Nat) (f : Found), out = found limit m.question e.request.question ∧
      f = found limit m.filter (asksChecker checker e.request p) ∧
      e.filter = .checked p f ∧ f.result = .member T ∧ f.revision = some T := by
  obtain ⟨m, made_⟩ := made_event run mem
  have q : serve checker limit m e.request = some out :=
    (congrArg Event.question made_).symm.trans answered
  have is := served_is_the_librarys q
  obtain ⟨T, through⟩ := served_was_let_through q
  obtain ⟨_, _, p, _, checked, reply, member, _⟩ := let_through through
  have f : e.filter = filter checker limit m e.request := congrArg Event.filter made_
  exact ⟨m, T, p, _, is, rfl, f.trans checked, member, found_revision (filter_chosen reply p)⟩

/-- Every result told in a run is that of one of the library's calls, which meets
`Library.meets`, an error because the filter couldn't tell, or one that says to retry
because the event wasn't recorded. `recorded` says whether it was. The event holds the
call's revision and grounds. -/
theorem told_is_a_call {t : List (Action Event Reply)} {k : Nat} {result : Result}
    (run : (service checker limit process).Run t) (mem : .reply ⟨k, r, .result result⟩ ∈ t) :
    ∃ m e recorded, e = event checker limit m r e.id process k ∧ .attempt e ∈ t ∧
      (recorded = true ↔ .acked e ∈ t) ∧ (recorded = false → .gaveUp e ∈ t) ∧
      ((∃ f, e.question = some f ∧ result = handedBack recorded f.result ∧
        ∀ S : Snapshot, (∀ R, Library.chosen m.question r.question = .read R →
            S.Completes (made (m.question.store R)
              (evaluation limit m.question r.question).followed)) →
          (∀ N, m.question.names = .ok N → N.lookUp r.question ≠ .ids → N.Records S) →
          ∃ call, Library.Calls call ∧ call.question = r.question ∧ call.result = f.result ∧
            call.reads = S ∧ call.revision = f.revision ∧ call.grounds = f.grounds) ∨
        ∃ again, e.question = none ∧ e.filter.result = .error again ∧
          result = handedBack recorded (.error again)) := by
  obtain ⟨before, after, rfl⟩ := List.append_of_mem mem
  obtain ⟨e, sent, number, request, how⟩ := recorded_before_answered run
  have sent := List.mem_append_left (.reply ⟨k, r, .result result⟩ :: after) sent
  obtain ⟨m, made_⟩ := made_event run sent
  rw [request, number] at made_
  have fate : ∃ recorded, .result result = told recorded e.filter e.question ∧
      (recorded = true ↔ .acked e ∈ before ++ .reply ⟨k, r, .result result⟩ :: after) ∧
      (recorded = false → .gaveUp e ∈ before ++ .reply ⟨k, r, .result result⟩ :: after) := by
    rcases how with ⟨acked, same⟩ | ⟨gaveUp, same⟩
    · exact ⟨true, same, ⟨fun _ => List.mem_append_left _ acked, fun _ => rfl⟩, nofun⟩
    · exact ⟨false, same, ⟨nofun, fun acked =>
        (run.not_both acked (List.mem_append_left _ gaveUp)).elim⟩,
        fun _ => List.mem_append_left _ gaveUp⟩
  obtain ⟨recorded, same, iff, lost⟩ := fate
  refine ⟨m, e, recorded, made_, sent, iff, lost, ?_⟩
  cases is : e.question with
  | none =>
    rw [is] at same
    simp only [told] at same
    split at same
    next again unsettled =>
      exact .inr ⟨again, rfl, unsettled, Answer.result.inj same⟩
    next => cases same
  | some f =>
    rw [is] at same
    obtain rfl := served_is_the_librarys ((congrArg Event.question made_).symm.trans is)
    exact .inl ⟨_, rfl, Answer.result.inj same,
      fun S completes a1 => check_is_a_call limit m.question r.question S completes a1⟩

/-- What the filter's check returned is that of one of the library's calls too, on the
checkers of the relation the event names: the one the filter found live, by its epoch. -/
theorem filter_is_a_call {p : Nat} {f : Found}
    (checked : filter checker limit m r = .checked p f) :
    (∃ R x, m.Live r R x p) ∧ f = found limit m.filter (asksChecker checker r p) ∧
      ∀ S : Snapshot, (∀ R, Library.chosen m.filter (asksChecker checker r p) = .read R →
          S.Completes (made (m.filter.store R)
            (evaluation limit m.filter (asksChecker checker r p)).followed)) →
        (∀ N, m.filter.names = .ok N → N.lookUp (asksChecker checker r p) ≠ .ids →
          N.Records S) →
        ∃ call, Library.Calls call ∧ call.question = asksChecker checker r p ∧
          call.result = f.result ∧ call.reads = S ∧ call.revision = f.revision ∧
          call.grounds = f.grounds := by
  rcases filter_cases (checker := checker) (limit := limit) (m := m) (r := r) with
    ⟨R, x, _, live, is⟩ | ⟨_, _, _, is⟩ | ⟨_, is⟩ <;> rw [is] at checked <;> cases checked
  exact ⟨⟨R, x, live⟩, rfl, fun S c a1 => check_is_a_call limit m.filter _ S c a1⟩

/-- G10 with the library's G14: an error the caller is told says to retry exactly
when a read failed, the floor was ahead of the latest, or the event wasn't
recorded. -/
theorem told_error_says_when_to_retry {call : Call} {recorded again : Bool}
    (is : Library.Calls call) (error : handedBack recorded call.result = .error again) :
    again = true ↔ call.failedRead ∨ call.Ahead ∨ recorded = false := by
  cases recorded with
  | false =>
    cases error
    simp
  | true => simpa using Library.meets.saysWhenToRetry call is again error

/-- G10 with the library's G9: once its event is recorded, a caller let through is
told a verdict whenever the reads decide the subject and no limit was passed. -/
theorem told_verdict_when_decided {call : Call} {T : Nat} (is : Library.Calls call)
    (decides : call.got.Decides call.question.set call.question.subject)
    (at_ : call.revision = some T) (accepts : call.question.Accepts T)
    (limit : ¬ call.limited) : (handedBack true call.result).AnswersAt T :=
  Library.meets.decides call is T decides at_ accepts limit

end

end SungmaCheck.Service
