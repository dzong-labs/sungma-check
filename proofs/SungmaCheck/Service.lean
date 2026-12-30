import SungmaCheck.Library

/-!
# The service

`docs/check-service-assume-guarantee.md` in front of the library. The filter asks
the library whether the caller is a checker of the relation in the question, and
only a member verdict lets the question through, to a check of its own. A refusal
has an event of its own. Both kinds of event take the process's next number.
-/

namespace SungmaCheck.Service

open Guarantees Evaluator Revision Snapshot Library

/-- What one request's two checks find. Each has its own reads. -/
structure Moment where
  filter : Library.Moment
  question : Library.Moment
  /-- G12 promises both checks at one `R`. The service reads the latest once and
  gives it to both. -/
  one_latest : question.reply = filter.reply

/-- Why a request was refused. -/
inductive Why where
  /-- The caller was found not to be a checker. -/
  | notChecker
  /-- That couldn't be settled, with each cause. -/
  | unsettled (causes : List Reason)
  /-- The filter's check couldn't be recorded, so it gave the filter an error. -/
  | unrecorded
  deriving DecidableEq

def chosen (m : Moment) (r : Check) : Choice := Library.chosen m.filter r

theorem chosen_question (m : Moment) (r : Check) : Library.chosen m.question r = chosen m r := by
  unfold chosen Library.chosen
  rw [m.one_latest]

section
variable (checker : Question → Nat → Subjectset) (limit : Nat)

/-- The filter's question: is the caller in the closure of
`sungma.check:N/r#checker`. `p` is the epoch of `N/r`, and `checker` says which
subjectset that relation's checkers are. -/
def asksChecker (r : Check) (p : Nat) : Check :=
  ⟨r.caller, ⟨checker r.question p, r.caller, r.question.floor⟩⟩

/-- The check the filter makes at `R`, or why it refuses without making one. -/
def filterCheck (m : Moment) (r : Check) (R : Nat) : Except Why Check :=
  match (m.filter.store R).rule r.question.set with
  | .ok (some (_, p)) => .ok (asksChecker checker r p)
  | .ok none => .error .notChecker
  | .failed => .error (.unsettled [.failedRead])
  | .bad => .error (.unsettled [.badData])

/-- The filter's check that lets the caller through at `R`, or why it isn't let
through. `recorded` says whether that check's event was. -/
def admit (m : Moment) (r : Check) (R : Nat) (recorded : Bool) : Except Why Check :=
  match filterCheck checker m r R with
  | .error why => .error why
  | .ok c =>
    match handedBack recorded (atRevision limit m.filter c R).result with
    | .member _ => .ok c
    | .notMember _ => .error .notChecker
    | .error _ => .error (if recorded then
        .unsettled (reasonsAt limit m.filter c R) else .unrecorded)

/-- What the question's check finds, or `none` for a refusal. With nothing to
read at, the caller gets that error, and neither question is evaluated. -/
def serve (m : Moment) (r : Check) (recorded : Bool) : Option Outcome :=
  match chosen m r with
  | .read R =>
    match admit checker limit m r R recorded with
    | .ok _ => some (evaluation limit m.question r)
    | .error _ => none
  | _ => some (evaluation limit m.question r)

end

/-! ## Runs -/

/-- The event of a refusal (G19). -/
structure Refusal where
  id : Nat
  process : Nat
  number : Nat
  /-- Who asked, and what. -/
  request : Check
  why : Why
  revision : Nat

inductive Entry where
  | filter (e : Event)
  | question (e : Event)
  | refusal (e : Refusal)

def Entry.id : Entry → Nat
  | .filter e => e.id
  | .question e => e.id
  | .refusal e => e.id

def Entry.number : Entry → Nat
  | .filter e => e.number
  | .question e => e.number
  | .refusal e => e.number

/-- What is sent back: by the library to the filter or the handler, which passes a
question's result on as it is, and by the service when it refuses. -/
inductive Reply where
  | result (a : Returned)
  /-- For the request whose refusal has this number. -/
  | refused (number : Nat) (request : Check)

section
variable (checker : Question → Nat → Subjectset) (limit process : Nat)

/-- The filter made its check for this request, if it made one, and has its
result. -/
def Filtered (t : List (Action Entry Reply)) (m : Moment) (r : Check) (R : Nat)
    (recorded : Bool) : Prop :=
  ∀ c, filterCheck checker m r R = .ok c →
    ∃ e, e = Library.event limit m.filter c e.id process e.number ∧ .attempt (.filter e) ∈ t ∧
      (recorded = true ↔ .acked (.filter e) ∈ t) ∧
      .reply (.result ⟨e.number, c, handedBack recorded e.result⟩) ∈ t

/-- The events the service and its checks may send after `t`. -/
def Makes (t : List (Action Entry Reply)) : Entry → Prop
  | .filter e => ∃ m r R c, chosen m r = .read R ∧ filterCheck checker m r R = .ok c ∧
      e = Library.event limit m.filter c e.id process e.number
  | .question e => ∃ m r, e = Library.event limit m.question r e.id process e.number ∧
      ∀ R, chosen m r = .read R → ∃ recorded c, admit checker limit m r R recorded = .ok c ∧
        Filtered checker limit process t m r R recorded
  | .refusal e => ∃ m recorded, chosen m e.request = .read e.revision ∧
      admit checker limit m e.request e.revision recorded = .error e.why ∧
      Filtered checker limit process t m e.request e.revision recorded ∧ e.process = process

def Replies (t : List (Action Entry Reply)) : Reply → Prop
  | .result a => (∀ b, .reply (.result b) ∈ t → b.number ≠ a.number) ∧
      ∃ e found, (e = .filter found ∨ e = .question found) ∧ Returns t e found a
  | .refused k r => (∀ r', .reply (.refused k r') ∉ t) ∧
      ∃ e, e.number = k ∧ e.request = r ∧
        (.acked (.refusal e) ∈ t ∨ .gaveUp (.refusal e) ∈ t)

def service : Process Entry Reply where
  id := Entry.id
  number := Entry.number
  makes := Makes checker limit process
  replies := Replies

end

/-! ## Proofs: runs -/

section
variable {checker : Question → Nat → Subjectset} {limit process : Nat}
  {t : List (Action Entry Reply)} {r c : Check} {k : Nat} {result : Result}

/-- G10: a check's result is returned only after its own event was acknowledged,
agreeing with it, or after recording failed, and then it is an error that says to
retry. -/
theorem recorded_before_returned {before after : List (Action Entry Reply)}
    (run : (service checker limit process).Run
      (before ++ .reply (.result ⟨k, c, result⟩) :: after)) :
    ∃ e found, (e = .filter found ∨ e = .question found) ∧ .attempt e ∈ before ∧
      found.number = k ∧ found.check = c ∧
      (.acked e ∈ before ∧ found.result = result ∨ .gaveUp e ∈ before ∧ result = .error true) :=
  let ⟨_, e, found, kind, how⟩ := run before _ after rfl
  ⟨e, found, kind, how.sent run.stopped, how⟩

/-- G10: before a verdict is returned, an event that agrees with it has been
acknowledged. -/
theorem verdict_has_an_event {before after : List (Action Entry Reply)} {R : Nat}
    (run : (service checker limit process).Run
      (before ++ .reply (.result ⟨k, c, result⟩) :: after))
    (verdict : result.AnswersAt R) :
    ∃ e found, (e = .filter found ∨ e = .question found) ∧ .acked e ∈ before ∧
      found.number = k ∧ found.check = c ∧ found.result = result :=
  let ⟨_, e, found, kind, how⟩ := run before _ after rfl
  let ⟨acked, same⟩ := how.verdict verdict
  ⟨e, found, kind, acked, how.1, how.2.1, same⟩

/-- G10 with A4: the event store holds that event. -/
theorem verdict_event_kept {before after : List (Action Entry Reply)} {R : Nat}
    {kept : Entry → Prop}
    (run : (service checker limit process).Run
      (before ++ .reply (.result ⟨k, c, result⟩) :: after))
    (verdict : result.AnswersAt R)
    (a4 : Durable (before ++ .reply (.result ⟨k, c, result⟩) :: after) kept) :
    ∃ e found, (e = .filter found ∨ e = .question found) ∧ kept e ∧
      found.number = k ∧ found.check = c ∧ found.result = result :=
  let ⟨e, found, kind, acked, number, check, same⟩ := verdict_has_an_event run verdict
  ⟨e, found, kind, a4 e (List.mem_append_left _ acked), number, check, same⟩

/-- G19: a refusal is sent only after its own event was acknowledged, or after
recording failed. It is sent all the same. -/
theorem recorded_before_refused {before after : List (Action Entry Reply)}
    (run : (service checker limit process).Run (before ++ .reply (.refused k r) :: after)) :
    ∃ e, .attempt (.refusal e) ∈ before ∧ e.number = k ∧ e.request = r ∧
      (.acked (.refusal e) ∈ before ∨ .gaveUp (.refusal e) ∈ before) :=
  let ⟨_, e, number, request, how⟩ := run before _ after rfl
  ⟨e, run.stopped.sent how, number, request, how⟩

end

/-! ## The service's guarantees -/

section
variable {checker : Question → Nat → Subjectset} {limit process : Nat} {m : Moment} {r c : Check}
  {out : Outcome} {R : Nat} {S : Snapshot} {recorded : Bool}

/-- G12: a caller let through is a member of the checkers of the relation live at
`R`, by a check of its own that was recorded. -/
theorem let_through (h : admit checker limit m r R recorded = .ok c) :
    ∃ x p, (m.filter.store R).rule r.question.set = .ok (some (x, p)) ∧
      filterCheck checker m r R = .ok c ∧ c = asksChecker checker r p ∧
      (evaluate (m.filter.store R) limit c.question R).result = .member R ∧ recorded = true ∧
      ∃ N, m.filter.names = .ok N ∧ N.coverAll c.question = true := by
  unfold admit at h
  split at h
  next => cases h
  next c' made_ =>
    split at h
    next T member =>
      cases h
      cases recorded with
      | false => cases member
      | true =>
        obtain ⟨N, read, covered, evaluated⟩ := member_was_evaluated member
        have := (says (m.filter.store R) limit _ R _ (made_agrees _ _)).member T evaluated
        have made' := made_
        unfold filterCheck at made'
        split at made'
        next x p live =>
          cases made'
          exact ⟨x, p, live, made_, rfl, this.1 ▸ evaluated, rfl, N, read, covered⟩
        next => cases made'
        next => cases made'
        next => cases made'
    next => cases h
    next => cases h

/-- What a request that isn't refused gets is what the library gives for its
question's check. -/
theorem served_is_the_librarys (h : serve checker limit m r recorded = some out) :
    out = evaluation limit m.question r := by
  unfold serve at h
  split at h
  next =>
    split at h
    next => exact (Option.some.inj h).symm
    next => cases h
  next => exact (Option.some.inj h).symm

/-- G12: the question reaches its check only for a checker, at the same revision,
and is evaluated when the lookup succeeds and has a record of each name, resource
id and identity in it. -/
theorem serve_at (at_ : chosen m r = .read R)
    (h : serve checker limit m r recorded = some out) :
    ∃ c, admit checker limit m r R recorded = .ok c ∧
      out = atRevision limit m.question r R ∧
      ∀ N, m.question.names = .ok N → N.coverAll r.question = true →
        out = evaluate (m.question.store R) limit r.question R := by
  have is := (served_is_the_librarys h).trans (evaluation_at ((chosen_question m r).trans at_))
  simp only [serve, at_] at h
  split at h
  next c through =>
    exact ⟨c, through, is, fun N read covered => is.trans (looked_up read covered).1⟩
  next => cases h

/-- G12: a filter whose lookup fails lets nobody through. -/
theorem failed_lookup_refuses (at_ : chosen m r = .read R)
    (failed : ∀ N, m.filter.names ≠ .ok N) : serve checker limit m r recorded = none :=
  Option.eq_none_iff_forall_ne_some.2 fun _ h =>
    let ⟨_, through, _⟩ := serve_at at_ h
    let ⟨_, _, _, _, _, _, _, N, read, _⟩ := let_through through
    failed N read

/-- G12: a filter whose question holds a name, resource id or identity with no
record lets nobody through. -/
theorem unrecorded_name_refuses (at_ : chosen m r = .read R)
    (unrecorded : ∀ c N, filterCheck checker m r R = .ok c → m.filter.names = .ok N →
      N.coverAll c.question = false) : serve checker limit m r recorded = none :=
  Option.eq_none_iff_forall_ne_some.2 fun _ h =>
    let ⟨c, through, _⟩ := serve_at at_ h
    let ⟨_, _, _, asked, _, _, _, N, read, covered⟩ := let_through through
    Bool.false_ne_true ((unrecorded c N asked read).symm.trans covered)

/-- G4, G14: with nothing to read at, the error is given before anything is
evaluated, and says not to retry only of a latest that read as bad data. -/
theorem no_revision_evaluates_nothing (none_ : ∀ R, chosen m r ≠ .read R) :
    serve checker limit m r recorded = some ⟨.error (chosen m r).retry, [], [], false⟩ := by
  have same : evaluation limit m.question r = ⟨.error (chosen m r).retry, [], [], false⟩ := by
    rw [← chosen_question]
    exact Library.no_revision_evaluates_nothing fun R => chosen_question m r ▸ none_ R
  unfold serve
  split
  next R at_ => exact (none_ R at_).elim
  next => rw [same]

/-- G4: a served verdict is at the chosen `R`, which is at or after the floor. -/
theorem served_verdict_revision (h : serve checker limit m r recorded = some out) {T : Nat}
    (verdict : out.result.AnswersAt T) : chosen m r = .read T ∧ r.question.Accepts T := by
  obtain rfl := served_is_the_librarys h
  exact (chosen_question m r ▸ Library.served_verdict_revision verdict :)

/-- G4: a served verdict is at what reading the latest gave both checks. -/
theorem served_verdict_at_latest (h : serve checker limit m r recorded = some out) {T : Nat}
    (verdict : out.result.AnswersAt T) : m.filter.reply = .ok T ∧ m.question.reply = .ok T :=
  have at_ := chosen_latest (served_verdict_revision h verdict).1
  ⟨at_, m.one_latest.trans at_⟩

/-- G12: a caller let through is a checker in any snapshot that agrees with what
the filter's reads at `R` give. -/
theorem let_through_is_a_checker (at_ : chosen m r = .read R)
    (through : admit checker limit m r R recorded = .ok c)
    (completes : S.Completes (m.filter.store R).answers.reads) :
    ∃ x p, (m.filter.store R).rule r.question.set = .ok (some (x, p)) ∧
      S.In (checker r.question p) r.caller := by
  obtain ⟨x, p, live, _, rfl, member, _, N, read, covered⟩ := let_through through
  have asked : Library.chosen m.filter (asksChecker checker r p) = .read R := at_
  exact ⟨x, p, live, member_holds (limit := limit) asked completes
    ((congrArg Outcome.result ((evaluation_at asked).trans (looked_up read covered).1)).trans
      member)⟩

/-- G12: the caller is a checker and the verdict holds in one snapshot, any that
agrees with what the two checks' reads at `R` give. A1 makes the view at `R` one. A
not member from the lookup alone rests on A1's lookups. -/
theorem one_snapshot (at_ : chosen m r = .read R)
    (h : serve checker limit m r recorded = some out)
    (c₁ : S.Completes (m.filter.store R).answers.reads)
    (c₂ : S.Completes (m.question.store R).answers.reads) :
    (∃ x p, (m.filter.store R).rule r.question.set = .ok (some (x, p)) ∧
        S.In (checker r.question p) r.caller) ∧
      (∀ T, out.result = .member T → S.In r.question.set r.question.subject) ∧
      (∀ T, out.result = .notMember T →
        (∀ N, m.question.names = .ok N → N.coverAll r.question = false → N.Records S) →
        S.Out r.question.set r.question.subject) := by
  obtain ⟨_, through, _⟩ := serve_at at_ h
  obtain rfl := served_is_the_librarys h
  exact ⟨let_through_is_a_checker at_ through c₁,
    verdict_holds ((chosen_question m r).trans at_) c₂⟩

/-- G12: a caller that isn't a checker, by what the filter's reads give, is
refused. -/
theorem not_a_checker_is_refused (at_ : chosen m r = .read R)
    (c : S.Completes (m.filter.store R).answers.reads)
    (no : ∀ x p, (m.filter.store R).rule r.question.set = .ok (some (x, p)) →
      ¬ S.In (checker r.question p) r.caller) :
    serve checker limit m r recorded = none := by
  refine Option.eq_none_iff_forall_ne_some.2 fun _ h => ?_
  obtain ⟨_, through, _⟩ := serve_at at_ h
  obtain ⟨x, p, live, isIn⟩ := let_through_is_a_checker at_ through c
  exact no x p live isIn

/-- G12: when no relation of the name is live at `R`, or that can't be read,
nobody is let through. -/
theorem refused_unless_live (at_ : chosen m r = .read R)
    (no : ∀ x p, (m.filter.store R).rule r.question.set ≠ .ok (some (x, p))) :
    serve checker limit m r recorded = none :=
  Option.eq_none_iff_forall_ne_some.2 fun _ h =>
    let ⟨_, through, _⟩ := serve_at at_ h
    let ⟨x, p, live, _⟩ := let_through through
    no x p live

/-- G12: a fact on a retired relation's checkers makes nobody a checker of a later
one of the same name. `p` is the retired relation's epoch and `k` the live one's. The two
have different checker subjectsets, and every fact is written for the retired
one's. -/
theorem retired_checkers_are_refused {p k : Nat} {x : Rewrite} (at_ : chosen m r = .read R)
    (c : S.Completes (m.filter.store R).answers.reads)
    (live : (m.filter.store R).rule r.question.set = .ok (some (x, k)))
    (apart : checker r.question p ≠ checker r.question k)
    (only : ∀ n s, S.facts n s → n = checker r.question p)
    (this : ∀ e, S.rule (checker r.question k) = some e → e = .this) :
    serve checker limit m r recorded = none := by
  refine not_a_checker_is_refused at_ c fun _ k' live' => ?_
  obtain rfl : k = k' := by
    rw [live] at live'
    exact (Prod.mk.inj (Option.some.inj (Read.ok.inj live'))).2
  exact not_in_of_this this fun u f => (apart (only _ _ f).symm).elim

/-- G12: somebody who stopped being a checker in a write acknowledged before the
first of the two checks started, at revision `v`, and has not been one again up
to `R`, is refused, whatever floor it sends. It can be by any change: a retired
fact, a rewrite, a retired namespace or relation. Rests on A1 and A5. -/
theorem former_checker_is_refused {acked : Acks} {start v t : Nat} {h : Timeline.History}
    (a5 : ∀ l, m.filter.reply = .ok l → ∃ q, start ≤ q ∧ Covers acked l q)
    (at_ : chosen m r = .read R)
    (a1 : (Timeline.snapshot h R).Completes (m.filter.store R).answers.reads)
    (ack : acked v t) (before : t < start)
    (gone : ∀ x p, (m.filter.store R).rule r.question.set = .ok (some (x, p)) →
      ∀ R', v ≤ R' → R' ≤ R → ¬ (Timeline.snapshot h R').In (checker r.question p) r.caller) :
    serve checker limit m r recorded = none :=
  not_a_checker_is_refused at_ a1 fun x p live =>
    gone x p live R (takes_in_all_before_start a5 at_ ack before) (Nat.le_refl _)

/-- The same request with other records of names. -/
def Moment.withNames (m : Moment) (N M : Names) : Moment :=
  ⟨{ m.filter with names := .ok N }, { m.question with names := .ok M }, m.one_latest⟩

/-- G11: what the service makes of a request is the same under two pairs of records
when, for each check, both have or both lack a name of its question, and the same
of its resource ids and identities. -/
theorem reply_ignores_names {N N' M M' : Names}
    (filter : ∀ R c, chosen m r = .read R → filterCheck checker m r R = .ok c →
      N.cover c.question = N'.cover c.question ∧
        N.coverTexts c.question = N'.coverTexts c.question)
    (question : M.cover r.question = M'.cover r.question ∧
      M.coverTexts r.question = M'.coverTexts r.question) :
    serve checker limit (m.withNames N M) r recorded =
      serve checker limit (m.withNames N' M') r recorded := by
  have asked : (evaluation limit (m.withNames N M).question r) =
      evaluation limit (m.withNames N' M').question r := by
    unfold evaluation
    rw [show Library.chosen (m.withNames N M).question r =
      Library.chosen (m.withNames N' M').question r from rfl]
    split
    next R _ => exact (atRevision_names (m := m.question) question.1 question.2).1
    next => rfl
  have same : ∀ R, chosen m r = .read R →
      admit checker limit (m.withNames N M) r R recorded =
        admit checker limit (m.withNames N' M') r R recorded := by
    intro R at_
    unfold admit
    rw [show filterCheck checker (m.withNames N M) r R = filterCheck checker m r R from rfl,
      show filterCheck checker (m.withNames N' M') r R = filterCheck checker m r R from rfl]
    cases made_ : filterCheck checker m r R with
    | error why => rfl
    | ok c =>
      have same := filter R c at_ made_
      have both := atRevision_names (limit := limit) (m := m.filter) (R := R) same.1 same.2
      simp only [Moment.withNames, both.1, both.2]
  unfold serve
  rw [show chosen (m.withNames N M) r = chosen m r from rfl,
    show chosen (m.withNames N' M') r = chosen m r from rfl, asked]
  split
  next R at_ => rw [same R at_]
  next => rfl

/-- G19: a refusal's event is of a caller not let through at a chosen `R`, and
says why. -/
theorem refused_event {e : Refusal} {t : List (Action Entry Reply)}
    (run : (service checker limit process).Run t) (mem : .attempt (.refusal e) ∈ t) :
    ∃ m recorded, chosen m e.request = .read e.revision ∧
      serve checker limit m e.request recorded = none ∧
      admit checker limit m e.request e.revision recorded = .error e.why := by
  obtain ⟨_, _, _, ⟨⟨m, recorded, at_, refused, _⟩, _⟩⟩ := run.enabled mem
  exact ⟨m, recorded, at_, by simp [serve, at_, refused], refused⟩

/-- G12: in a run, when an `R` is chosen, a question's check comes only after the filter's check of its
request was recorded and returned member at the same `R`. -/
theorem question_only_for_a_checker {e : Event} {before after : List (Action Entry Reply)}
    (run : (service checker limit process).Run
      (before ++ .attempt (.question e) :: after)) :
    ∃ m, e = Library.event limit m.question e.check e.id process e.number ∧
      ∀ R, chosen m e.check = .read R → ∃ c f, admit checker limit m e.check R true = .ok c ∧
        f = Library.event limit m.filter c f.id process f.number ∧ .acked (.filter f) ∈ before ∧
        .reply (.result ⟨f.number, c, .member R⟩) ∈ before := by
  obtain ⟨⟨m, r, made_, through⟩, _⟩ := run before _ after rfl
  obtain rfl := event_check made_
  refine ⟨m, made_, fun R at_ => ?_⟩
  obtain ⟨recorded, c, admitted, filtered⟩ := through R at_
  obtain ⟨_, _, _, asked, is, member, rfl, N, read, covered⟩ := let_through admitted
  have floor : Library.chosen m.filter c = .read R := is ▸ at_
  obtain ⟨f, own, _, acked, returned⟩ := filtered c asked
  have found : f.result = .member R := by
    have agrees := (event_agrees (limit := limit) (m := m.filter) (c := c) (id := f.id)
      (process := process) (number := f.number)).1
    rw [← own] at agrees
    exact agrees.trans ((congrArg Outcome.result
      ((evaluation_at floor).trans (looked_up read covered).1)).trans member)
  refine ⟨c, f, admitted, own, acked.1 rfl, ?_⟩
  change .reply (.result ⟨f.number, c, f.result⟩) ∈ before at returned
  exact found ▸ returned

/-- Every result a check in a run returns is that of one of the library's calls,
so it meets `Meets`, as `Library.returned_is_a_call` says of a run of checks
alone. -/
theorem returned_is_a_call {t : List (Action Entry Reply)}
    (run : (service checker limit process).Run t) (mem : .reply (.result ⟨k, c, result⟩) ∈ t) :
    ∃ m e f recorded, (e = .filter f ∨ e = .question f) ∧
      f = Library.event limit m c f.id process k ∧ .attempt e ∈ t ∧
      (recorded = true ↔ .acked e ∈ t) ∧ (recorded = false → .gaveUp e ∈ t) ∧
      ∀ S : Snapshot, (∀ R, Library.chosen m c = .read R →
          S.Completes (made (m.store R) (evaluation limit m c).followed)) →
        (∀ N, m.names = .ok N → N.coverAll c.question = false → N.Records S) →
        ∃ call, Library.Calls call ∧ call.question = c.question ∧ call.result = result ∧
          call.reads = S ∧ call.recorded = (recorded = true) ∧ call.revision = f.revision ∧
          call.grounds = f.grounds := by
  obtain ⟨before, after, rfl⟩ := List.append_of_mem mem
  obtain ⟨_, e, f, kind, how⟩ := run before _ after rfl
  have sent := how.sent run.stopped
  obtain ⟨_, _, _, enabled⟩ := run.stopped.enabled sent
  have made_ : ∃ m c', f = Library.event limit m c' f.id process f.number := by
    rcases kind with rfl | rfl
    · obtain ⟨⟨m, _, _, c', _, _, made_⟩, _⟩ := enabled
      exact ⟨_, _, made_⟩
    · obtain ⟨⟨m, r, made_, _⟩, _⟩ := enabled
      exact ⟨_, _, made_⟩
  obtain ⟨m, recorded, made_, iff, lost, calls⟩ :=
    how.is_a_call run (fun _ => List.mem_append_left _) made_
  exact ⟨m, e, f, recorded, kind, made_, List.mem_append_left _ sent, iff, lost, calls⟩

end

end SungmaCheck.Service
