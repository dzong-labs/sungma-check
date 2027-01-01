import SungmaCheck.Library
import SungmaCheck.Runs

/-!
# The service

`docs/check-service-assume-guarantee.md` in front of the library. The filter asks
the library whether the caller is a checker of the relation in the question, and
only a member verdict lets the question through, to a check of its own. Not member
refuses the caller, and an error there is the caller's error. Each request has one
event, which holds what both checks returned and is recorded
before the caller is told anything.
-/

namespace SungmaCheck.Service

open Guarantees Evaluator Revision Snapshot Library Runs

/-- Who asks, and what. A request's own id, and when it was received, are in its
event too and bear on nothing here. -/
structure Request where
  caller : Subject
  question : Question

/-- What one request's two checks find. The service reads the latest once and gives
it to both (G12). The rest each check reads for itself. -/
structure Moment where
  reply : Read Nat
  filterStore : Nat → Store
  filterNames : Read Names
  questionStore : Nat → Store
  questionNames : Read Names

/-- What the filter's check finds. -/
def Moment.filter (m : Moment) : Library.Moment := ⟨m.reply, m.filterStore, m.filterNames⟩

/-- What the question's check finds. -/
def Moment.question (m : Moment) : Library.Moment := ⟨m.reply, m.questionStore, m.questionNames⟩

/-- Why the filter asked nothing. -/
inductive Unasked where
  | notLive
  | failedRead
  | badData
  deriving DecidableEq

/-- What the filter came to. -/
inductive Filtered where
  /-- What the library returned on whether the caller is a checker. -/
  | checked (f : Found)
  /-- At `R` there was no live relation to ask about, or it couldn't be read. -/
  | unasked (R : Nat) (why : Unasked)

/-- Whether the caller is a checker, as far as the filter could tell. Member lets it
through, not member refuses it, and an error is handed back to it. -/
def Filtered.result : Filtered → Result
  | .checked f => f.result
  | .unasked R .notLive => .notMember R
  | .unasked _ .failedRead => .error true
  | .unasked _ .badData => .error false

/-- The revision the filter came to that at. -/
def Filtered.revision : Filtered → Option Nat
  | .checked f => f.revision
  | .unasked R _ => some R

def chosen (m : Moment) (r : Request) : Choice := choose r.question.floor m.reply

section
variable (checker : Question → Nat → Subjectset) (limit : Nat)

/-- The filter's question: is the caller in the closure of
`sungma.check:N/r#checker`. `p` is the epoch of `N/r`, and `checker` says which
subjectset that relation's checkers are. -/
def asksChecker (r : Request) (p : Nat) : Question :=
  ⟨checker r.question p, r.caller, r.question.floor⟩

/-- What the filter comes to at `R`. -/
def filter (m : Moment) (r : Request) (R : Nat) : Filtered :=
  match (m.filter.store R).rule r.question.set with
  | .ok (some (_, p)) => .checked (found limit m.filter (asksChecker checker r p))
  | .ok none => .unasked R .notLive
  | .failed => .unasked R .failedRead
  | .bad => .unasked R .badData

/-- What the filter comes to, or `none` with nothing to read at, when it asks
nothing. -/
def filtered (m : Moment) (r : Request) : Option Filtered :=
  match chosen m r with
  | .read R => some (filter checker limit m r R)
  | _ => none

/-- What the library returned for the request's question, or `none` when the filter
didn't let it through. With nothing to read at, that is its error, and neither
question is evaluated. -/
def serve (m : Moment) (r : Request) : Option Found :=
  match (filtered checker limit m r).map Filtered.result with
  | none | some (.member _) => some (found limit m.question r.question)
  | _ => none

end

/-! ## Events and answers -/

/-- The event of a request (G10, G19). -/
structure Event where
  id : Nat
  process : Nat
  number : Nat
  request : Request
  /-- `none` when there was nothing to read at, so that the filter asked nothing. -/
  filter : Option Filtered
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
def told (recorded : Bool) (filter : Option Filtered) : Option Found → Answer
  | some f => .result (handedBack recorded f.result)
  | none => match filter.map Filtered.result with
    | some (.error again) => .result (handedBack recorded (.error again))
    | _ => .refused

/-- What is sent back for the request whose event has this number. -/
structure Reply where
  number : Nat
  request : Request
  answer : Answer

section
variable (checker : Question → Nat → Subjectset) (limit process : Nat)

/-- What the caller is told of a request. `recorded` says whether its event was. -/
def toldOf (recorded : Bool) (m : Moment) (r : Request) : Answer :=
  told recorded (filtered checker limit m r) (serve checker limit m r)

def event (m : Moment) (r : Request) (id process number : Nat) : Event :=
  ⟨id, process, number, r, filtered checker limit m r, serve checker limit m r⟩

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
variable {checker : Question → Nat → Subjectset} {limit process : Nat}
  {t before after : List (Action Event Reply)} {r : Request} {k : Nat} {answer : Answer}
  {result : Result} {e : Event} {R : Nat}

theorem told_verdict {recorded : Bool} {g : Option Filtered} {o : Option Found}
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

theorem told_refused {recorded : Bool} {g : Option Filtered} {o : Option Found}
    (h : .refused = told recorded g o) :
    o = none ∧ ∀ again, g.map Filtered.result ≠ some (.error again) := by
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
variable {checker : Question → Nat → Subjectset} {limit process : Nat} {m : Moment} {r : Request}
  {out : Found} {R : Nat} {S : Snapshot}

theorem filtered_at (at_ : chosen m r = .read R) :
    filtered checker limit m r = some (filter checker limit m r R) := by
  simp only [filtered, at_]

theorem filter_live {x : Rewrite} {p : Nat}
    (live : (m.filter.store R).rule r.question.set = .ok (some (x, p))) :
    filter checker limit m r R = .checked (found limit m.filter (asksChecker checker r p)) := by
  simp [filter, live]

theorem filter_chosen (at_ : chosen m r = .read R) (p : Nat) :
    Library.chosen m.filter (asksChecker checker r p) = .read R := at_

theorem found_revision {m : Library.Moment} {q : Question} (at_ : Library.chosen m q = .read R) :
    (found limit m q).revision = some R := by
  change (Library.chosen m q).revision = some R
  rw [at_]
  rfl

/-- What the filter comes to names the chosen `R`, whether or not it asked. -/
theorem filter_revision (at_ : chosen m r = .read R) :
    (filter checker limit m r R).revision = some R := by
  unfold filter
  split
  next p _ => exact found_revision (filter_chosen at_ p)
  all_goals rfl

/-- A member or a not member of the filter is at the chosen `R`. -/
theorem filter_answers_at (at_ : chosen m r = .read R) {T : Nat}
    (answers : (filter checker limit m r R).result.AnswersAt T) : T = R := by
  unfold filter at answers
  split at answers
  next p _ =>
    have same := (Library.served_verdict_revision (limit := limit) answers).1
    rw [filter_chosen at_] at same
    exact (Choice.read.inj same).symm
  all_goals rcases answers with h | h <;> cases h
  rfl

/-- With nothing to read at, the filter asks nothing and the library's error is
served. -/
theorem serve_unread (none_ : ∀ R, chosen m r ≠ .read R) :
    serve checker limit m r = some (found limit m.question r.question) := by
  have : filtered checker limit m r = none := by
    unfold filtered
    split
    next R at_ => exact (none_ R at_).elim
    next => rfl
  simp [serve, this]

/-- G12: a caller let through is a member of the checkers of the relation live at
`R`, by a check of its own. -/
theorem let_through (at_ : chosen m r = .read R) {T : Nat}
    (h : (filter checker limit m r R).result = .member T) :
    ∃ x p, (m.filter.store R).rule r.question.set = .ok (some (x, p)) ∧
      filter checker limit m r R = .checked (found limit m.filter (asksChecker checker r p)) ∧
      (found limit m.filter (asksChecker checker r p)).result = .member R ∧
      (evaluate (m.filter.store R) limit (asksChecker checker r p) R).result = .member R ∧
      ∃ N, m.filter.names = .ok N ∧ N.lookUp (asksChecker checker r p) = .ids := by
  obtain rfl := filter_answers_at at_ (.inl h)
  cases live : (m.filter.store T).rule r.question.set with
  | failed => simp [filter, live, Filtered.result] at h
  | bad => simp [filter, live, Filtered.result] at h
  | ok o =>
    cases o with
    | none => simp [filter, live, Filtered.result] at h
    | some y =>
      obtain ⟨x, p⟩ := y
      have is := filter_live (checker := checker) (limit := limit) live
      have member : (found limit m.filter (asksChecker checker r p)).result = .member T :=
        (congrArg Filtered.result is).symm.trans h
      have atR : (found limit m.filter (asksChecker checker r p)).result =
          (atRevision limit m.filter (asksChecker checker r p) T).result :=
        congrArg Outcome.result (evaluation_at (filter_chosen at_ p))
      obtain ⟨N, read, covered, evaluated⟩ := member_was_evaluated (atR.symm.trans member)
      exact ⟨x, p, rfl, is, member, evaluated, N, read, covered⟩

/-- What a request that isn't refused gets is what the library gives for its
question. -/
theorem served_is_the_librarys (h : serve checker limit m r = some out) :
    out = found limit m.question r.question := by
  unfold serve at h
  split at h
  next => exact (Option.some.inj h).symm
  next => exact (Option.some.inj h).symm
  next => cases h

/-- G12: the question is answered only for a checker, at the same revision, and is
evaluated when the lookup succeeds and has a record of each name, resource id and
identity in it. -/
theorem serve_at (at_ : chosen m r = .read R) (h : serve checker limit m r = some out) :
    (filter checker limit m r R).result = .member R ∧
      out.result = (atRevision limit m.question r.question R).result ∧
      out.grounds = (atRevision limit m.question r.question R).grounds ∧
      ∀ N, m.question.names = .ok N → N.lookUp r.question = .ids →
        out.result = (evaluate (m.question.store R) limit r.question R).result := by
  have is := evaluation_at (limit := limit) (m := m.question) (q := r.question) at_
  obtain rfl := served_is_the_librarys h
  have result : (found limit m.question r.question).result =
      (atRevision limit m.question r.question R).result := congrArg Outcome.result is
  have member : (filter checker limit m r R).result = .member R := by
    simp only [serve, filtered_at at_, Option.map_some] at h
    split at h
    next no => cases no
    next T is =>
      have is := Option.some.inj is
      exact filter_answers_at at_ (.inl is) ▸ is
    next => cases h
  exact ⟨member, result, congrArg Outcome.grounds is,
    fun N read covered => result.trans (congrArg Outcome.result (looked_up read covered).1)⟩

/-- G12: a filter whose lookup fails lets nobody through. -/
theorem failed_lookup_lets_nobody_through (at_ : chosen m r = .read R)
    (failed : ∀ N, m.filter.names ≠ .ok N) : serve checker limit m r = none :=
  Option.eq_none_iff_forall_ne_some.2 fun _ h =>
    let ⟨_, _, _, _, _, _, N, read, _⟩ := let_through at_ (serve_at at_ h).1
    failed N read

/-- G12: a filter whose question holds a name, resource id or identity with no
record lets nobody through. -/
theorem unrecorded_name_lets_nobody_through (at_ : chosen m r = .read R)
    (unrecorded : ∀ p N, m.filter.names = .ok N →
      N.lookUp (asksChecker checker r p) ≠ .ids) : serve checker limit m r = none :=
  Option.eq_none_iff_forall_ne_some.2 fun _ h =>
    let ⟨_, p, _, _, _, _, N, read, covered⟩ := let_through at_ (serve_at at_ h).1
    unrecorded p N read covered

/-- G4, G14: with nothing to read at, the error is given before anything is
evaluated, and says not to retry only of a latest that read as bad data. -/
theorem no_revision_evaluates_nothing (none_ : ∀ R, chosen m r ≠ .read R) :
    ∃ f, serve checker limit m r = some f ∧ f.result = .error (chosen m r).retry ∧
      f.grounds = [] := by
  have same := Library.no_revision_evaluates_nothing (limit := limit) (m := m.question)
    (q := r.question) none_
  exact ⟨_, serve_unread none_, congrArg Outcome.result same, congrArg Outcome.grounds same⟩

/-- G4: a served verdict is at the chosen `R`, which is at or after the floor. -/
theorem served_verdict_revision (h : serve checker limit m r = some out) {T : Nat}
    (verdict : out.result.AnswersAt T) : chosen m r = .read T ∧ r.question.Accepts T := by
  obtain rfl := served_is_the_librarys h
  exact Library.served_verdict_revision (limit := limit) verdict

/-- G4: a served verdict is at what reading the latest gave both checks. -/
theorem served_verdict_at_latest (h : serve checker limit m r = some out) {T : Nat}
    (verdict : out.result.AnswersAt T) : m.reply = .ok T :=
  chosen_latest (served_verdict_revision h verdict).1

/-- G12: a caller let through is a checker in any snapshot that agrees with what
the filter's reads at `R` give. -/
theorem let_through_is_a_checker (at_ : chosen m r = .read R)
    (through : (filter checker limit m r R).result = .member R)
    (completes : S.Completes (m.filter.store R).answers.reads) :
    ∃ x p, (m.filter.store R).rule r.question.set = .ok (some (x, p)) ∧
      S.In (checker r.question p) r.caller := by
  obtain ⟨x, p, live, _, member, _⟩ := let_through at_ through
  exact ⟨x, p, live, member_holds (limit := limit) (filter_chosen at_ p) completes member⟩

/-- G12: the caller is a checker and the verdict holds in one snapshot, any that
agrees with what the two checks' reads at `R` give. A1 makes the view at `R` one. A
not member from the lookup alone rests on A1's lookups. -/
theorem one_snapshot (at_ : chosen m r = .read R)
    (h : serve checker limit m r = some out)
    (c₁ : S.Completes (m.filter.store R).answers.reads)
    (c₂ : S.Completes (m.question.store R).answers.reads) :
    (∃ x p, (m.filter.store R).rule r.question.set = .ok (some (x, p)) ∧
        S.In (checker r.question p) r.caller) ∧
      (∀ T, out.result = .member T → S.In r.question.set r.question.subject) ∧
      (∀ T, out.result = .notMember T →
        (∀ N, m.question.names = .ok N → N.lookUp r.question ≠ .ids → N.Records S) →
        S.Out r.question.set r.question.subject) := by
  have through := (serve_at at_ h).1
  obtain rfl := served_is_the_librarys h
  exact ⟨let_through_is_a_checker at_ through c₁,
    verdict_holds (m := m.question) at_ c₂⟩

/-- G12: a caller that isn't a checker, by what the filter's reads give, isn't let
through. `refused_or_unsettled` says what it gets. -/
theorem not_a_checker_is_not_let_through (at_ : chosen m r = .read R)
    (c : S.Completes (m.filter.store R).answers.reads)
    (no : ∀ x p, (m.filter.store R).rule r.question.set = .ok (some (x, p)) →
      ¬ S.In (checker r.question p) r.caller) :
    serve checker limit m r = none := by
  refine Option.eq_none_iff_forall_ne_some.2 fun _ h => ?_
  obtain ⟨x, p, live, isIn⟩ := let_through_is_a_checker at_ (serve_at at_ h).1 c
  exact no x p live isIn

/-- G12: when no relation of the name is live at `R`, or that can't be read,
nobody is let through. -/
theorem nobody_through_unless_live (at_ : chosen m r = .read R)
    (no : ∀ x p, (m.filter.store R).rule r.question.set ≠ .ok (some (x, p))) :
    serve checker limit m r = none :=
  Option.eq_none_iff_forall_ne_some.2 fun _ h =>
    let ⟨x, p, live, _⟩ := let_through at_ (serve_at at_ h).1
    no x p live

/-- G12: a fact on a retired relation's checkers makes nobody a checker of a later
one of the same name. `p` is the retired relation's epoch and `k` the live one's. The two
have different checker subjectsets, and every fact is written for the retired
one's. -/
theorem retired_checkers_are_not_let_through {p k : Nat} {x : Rewrite} (at_ : chosen m r = .read R)
    (c : S.Completes (m.filter.store R).answers.reads)
    (live : (m.filter.store R).rule r.question.set = .ok (some (x, k)))
    (apart : checker r.question p ≠ checker r.question k)
    (only : ∀ n s, S.facts n s → n = checker r.question p)
    (this : ∀ e, S.rule (checker r.question k) = some e → e = .this) :
    serve checker limit m r = none := by
  refine not_a_checker_is_not_let_through at_ c fun _ k' live' => ?_
  obtain rfl : k = k' := by
    rw [live] at live'
    exact (Prod.mk.inj (Option.some.inj (Read.ok.inj live'))).2
  exact not_in_of_this this fun u f => (apart (only _ _ f).symm).elim

/-- G12: somebody who stopped being a checker in a write acknowledged before the
first of the two checks started, at revision `v`, and has not been one again up
to `R`, isn't let through, whatever floor it sends. It can be by any change: a retired
fact, a rewrite, a retired namespace or relation. Rests on A1 and A5. -/
theorem former_checker_is_not_let_through {acked : Acks} {start v t : Nat} {h : Timeline.History}
    (a5 : ∀ l, m.reply = .ok l → ∃ q, start ≤ q ∧ Covers acked l q)
    (at_ : chosen m r = .read R)
    (a1 : (Timeline.snapshot h R).Completes (m.filter.store R).answers.reads)
    (ack : acked v t) (before : t < start)
    (gone : ∀ x p, (m.filter.store R).rule r.question.set = .ok (some (x, p)) →
      ∀ R', v ≤ R' → R' ≤ R → ¬ (Timeline.snapshot h R').In (checker r.question p) r.caller) :
    serve checker limit m r = none :=
  not_a_checker_is_not_let_through at_ a1 fun x p live =>
    gone x p live R (takes_in_all_before_start a5 at_ ack before) (Nat.le_refl _)

/-- G12: a caller not let through is refused when the filter came to not member,
whether or not the event was recorded. Otherwise the filter couldn't tell, and the
caller gets that error, or one that says to retry when the event wasn't recorded. -/
theorem refused_or_unsettled (recorded : Bool) (at_ : chosen m r = .read R)
    (not : serve checker limit m r = none) :
    (toldOf checker limit recorded m r = .refused ∧
        (filter checker limit m r R).result = .notMember R) ∨
      ∃ again, toldOf checker limit recorded m r = .result (handedBack recorded (.error again)) ∧
        (filter checker limit m r R).result = .error again := by
  simp only [toldOf, not, told, filtered_at at_, Option.map_some]
  cases is : (filter checker limit m r R).result with
  | member T => simp [serve, filtered_at at_, is] at not
  | notMember T => exact .inl ⟨rfl, filter_answers_at at_ (.inr is) ▸ rfl⟩
  | error again => exact .inr ⟨again, rfl, rfl⟩

/-- G12: nobody is refused who is a checker. The filter came to not member, and in any
snapshot that agrees with what its reads at `R` give, the caller is out of the checkers
of the relation live there, if one is. A not member from the lookup alone rests on A1's
lookups. -/
theorem refused_is_no_checker {recorded : Bool} (at_ : chosen m r = .read R)
    (refused : toldOf checker limit recorded m r = .refused)
    (c : S.Completes (m.filter.store R).answers.reads)
    (a1 : ∀ p N, m.filter.names = .ok N → N.lookUp (asksChecker checker r p) ≠ .ids →
      N.Records S) :
    (filter checker limit m r R).result = .notMember R ∧
      ∀ x p, (m.filter.store R).rule r.question.set = .ok (some (x, p)) →
        S.Out (checker r.question p) r.caller := by
  rcases refused_or_unsettled recorded at_ (told_refused refused.symm).1 with
    ⟨_, out⟩ | ⟨_, error, _⟩
  · refine ⟨out, fun x p live => ?_⟩
    rw [filter_live live] at out
    exact (verdict_holds (limit := limit) (filter_chosen at_ p) c).2 R out (a1 p)
  · rw [error] at refused
    cases refused

/-- G20: a question about a name the store gives no live relation of is refused,
whatever record there is of the name. -/
theorem not_live_is_refused (recorded : Bool) (at_ : chosen m r = .read R)
    (none_ : (m.filter.store R).rule r.question.set = .ok none) :
    toldOf checker limit recorded m r = .refused := by
  have is : filter checker limit m r R = .unasked R .notLive := by simp [filter, none_]
  simp [toldOf, serve, filtered_at at_, is, told, Filtered.result]

/-- The same request with other records of names. -/
def Moment.withNames (m : Moment) (N M : Names) : Moment :=
  { m with filterNames := .ok N, questionNames := .ok M }

/-- G11: what the service makes of a request is the same under two pairs of records
when, for each check, the lookups of its question come to the same. -/
theorem reply_ignores_names {N N' M M' : Names}
    (filter_ : ∀ R x p, chosen m r = .read R →
      (m.filter.store R).rule r.question.set = .ok (some (x, p)) →
      N.lookUp (asksChecker checker r p) = N'.lookUp (asksChecker checker r p))
    (question : M.lookUp r.question = M'.lookUp r.question) :
    serve checker limit (m.withNames N M) r = serve checker limit (m.withNames N' M') r ∧
      filtered checker limit (m.withNames N M) r = filtered checker limit (m.withNames N' M') r := by
  have asked : found limit (m.withNames N M).question r.question =
      found limit (m.withNames N' M').question r.question :=
    found_ignores_names (m := m.question) question
  have same : ∀ R, chosen m r = .read R →
      filter checker limit (m.withNames N M) r R =
        filter checker limit (m.withNames N' M') r R := by
    intro R at_
    unfold filter
    change (match (m.filter.store R).rule r.question.set with
      | .ok (some (_, p)) => _ | .ok none => _ | .failed => _ | .bad => _) =
      (match (m.filter.store R).rule r.question.set with
      | .ok (some (_, p)) => _ | .ok none => _ | .failed => _ | .bad => _)
    cases live : (m.filter.store R).rule r.question.set with
    | ok o =>
      cases o with
      | none => rfl
      | some y =>
        exact congrArg Filtered.checked
          (found_ignores_names (m := m.filter) (filter_ R _ _ at_ live))
    | _ => rfl
  have one : filtered checker limit (m.withNames N M) r =
      filtered checker limit (m.withNames N' M') r := by
    cases at_ : chosen m r with
    | read R => rw [filtered_at (m := m.withNames N M) at_,
        filtered_at (m := m.withNames N' M') at_, same R at_]
    | _ =>
      have (L L' : Names) : chosen (m.withNames L L') r = chosen m r := rfl
      simp only [filtered, this, at_]
  exact ⟨by simp only [serve, one, asked], one⟩

/-- G19: the event of a request whose question wasn't put to the library holds what
the filter came to at a chosen `R`, which didn't let the caller through, and names
that `R`. -/
theorem unserved_event {e : Event} {t : List (Action Event Reply)}
    (run : (service checker limit process).Run t) (mem : .attempt e ∈ t)
    (unserved : e.question = none) :
    ∃ m R f, chosen m e.request = .read R ∧ f = filter checker limit m e.request R ∧
      e.filter = some f ∧ (∀ T, f.result ≠ .member T) ∧ f.revision = some R := by
  obtain ⟨m, made_⟩ := made_event run mem
  have q : serve checker limit m e.request = none :=
    (congrArg Event.question made_).symm.trans unserved
  have f : e.filter = filtered checker limit m e.request := congrArg Event.filter made_
  cases at_ : chosen m e.request with
  | read R =>
    rw [filtered_at at_] at f
    exact ⟨m, R, _, at_, rfl, f, fun T is => by simp [serve, filtered_at at_, is] at q,
      filter_revision at_⟩
  | _ =>
    rw [serve_unread (by simp [at_])] at q
    cases q

/-- G19: a refusal is sent only after its own event was acknowledged, or after
recording failed, and that event holds that the filter came to not member. It is sent
all the same. -/
theorem recorded_before_refused {before after : List (Action Event Reply)} {k : Nat}
    (run : (service checker limit process).Run (before ++ .reply ⟨k, r, .refused⟩ :: after)) :
    ∃ e f R, .attempt e ∈ before ∧ e.number = k ∧ e.request = r ∧ e.question = none ∧
      e.filter = some f ∧ f.result = .notMember R ∧ (.acked e ∈ before ∨ .gaveUp e ∈ before) := by
  obtain ⟨e, sent, number, request, how⟩ := recorded_before_answered run
  have ⟨_, same⟩ : ∃ recorded, .refused = told recorded e.filter e.question :=
    how.elim (fun h => ⟨true, h.2⟩) fun h => ⟨false, h.2⟩
  have ⟨unserved, no⟩ := told_refused same
  obtain ⟨_, _, f, _, _, held, out, _⟩ := unserved_event run.stopped sent unserved
  rw [held] at no
  cases is : f.result with
  | member T => exact (out T is).elim
  | error again => exact (no again (congrArg some is)).elim
  | notMember T =>
    exact ⟨e, f, T, sent, number, request, unserved, held, is, how.imp And.left And.left⟩

/-- G12: in a run, an event that holds a result for its question holds, when an `R`
was chosen, that the filter's check returned member at the same `R`. So nobody else
is told a result. -/
theorem question_only_for_a_checker {e : Event} {out : Found} {t : List (Action Event Reply)}
    (run : (service checker limit process).Run t) (mem : .attempt e ∈ t)
    (answered : e.question = some out) :
    ∃ m, out = found limit m.question e.request.question ∧
      ∀ R, chosen m e.request = .read R → ∃ p f,
        f = found limit m.filter (asksChecker checker e.request p) ∧
        e.filter = some (.checked f) ∧ f.result = .member R ∧ f.revision = some R ∧
        out.revision = some R := by
  obtain ⟨m, made_⟩ := made_event run mem
  have q : serve checker limit m e.request = some out :=
    (congrArg Event.question made_).symm.trans answered
  have is := served_is_the_librarys q
  refine ⟨m, is, fun R at_ => ?_⟩
  obtain ⟨_, p, _, checked, member, _⟩ := let_through at_ (serve_at at_ q).1
  have f : e.filter = filtered checker limit m e.request := congrArg Event.filter made_
  rw [filtered_at at_, checked] at f
  exact ⟨p, _, rfl, f, member, found_revision (filter_chosen at_ p), is ▸ found_revision at_⟩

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
        ∃ f again, e.question = none ∧ e.filter = some f ∧ f.result = .error again ∧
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
      obtain ⟨f, held, says⟩ := Option.map_eq_some_iff.1 unsettled
      exact .inr ⟨f, again, rfl, held, says, Answer.result.inj same⟩
    next => cases same
  | some f =>
    rw [is] at same
    obtain rfl := served_is_the_librarys ((congrArg Event.question made_).symm.trans is)
    exact .inl ⟨_, rfl, Answer.result.inj same,
      fun S completes a1 => check_is_a_call limit m.question r.question S completes a1⟩

/-- What the filter's check returned is that of one of the library's calls too. -/
theorem filter_is_a_call {R : Nat} {f : Found}
    (checked : filter checker limit m r R = .checked f) :
    ∃ p, f = found limit m.filter (asksChecker checker r p) ∧
      ∀ S : Snapshot, (∀ R, Library.chosen m.filter (asksChecker checker r p) = .read R →
          S.Completes (made (m.filter.store R)
            (evaluation limit m.filter (asksChecker checker r p)).followed)) →
        (∀ N, m.filter.names = .ok N → N.lookUp (asksChecker checker r p) ≠ .ids →
          N.Records S) →
        ∃ call, Library.Calls call ∧ call.question = asksChecker checker r p ∧
          call.result = f.result ∧ call.reads = S ∧ call.revision = f.revision ∧
          call.grounds = f.grounds := by
  unfold filter at checked
  split at checked <;> cases checked
  next p _ => exact ⟨p, rfl, fun S c a1 => check_is_a_call limit m.filter _ S c a1⟩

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
