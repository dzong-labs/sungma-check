import SungmaCheck.Evaluator
import SungmaCheck.Revision
import SungmaCheck.Timeline

/-!
# Around the evaluator

The piece of `docs/check-assume-guarantee.md` around the evaluator. It chooses `R`,
asks whether the caller is a reader of the relation asked about, and records the event before it returns the
result or the refusal. One process serves many requests, whose steps may
interleave, and may stop after any step. A run is what it did, in order.
-/

namespace SungmaCheck.Service

open Guarantees Evaluator Revision Snapshot

/-- A question, and who asks it. -/
structure Request where
  asker : Subject
  question : Question

/-- What the caller gets. A refusal is not a result, and carries nothing. -/
inductive Reply where
  | refused
  | answer (result : Result)

/-- The reasons an event can hold. -/
inductive Reason where
  | failedRead
  | contradictory
  | badData
  | tokenAhead
  | limit
  | notDefined
  /-- Only a refusal holds it: the caller was found not to be a reader. -/
  | notReader
  deriving DecidableEq

/-- The namespace and relation names Sungma has a record of, retired or not. -/
structure Names where
  ns : String → Bool
  relation : String → String → Bool

/-- `n`'s namespace and relation names are both on record. -/
def Names.has (N : Names) (n : Subjectset) : Bool :=
  N.ns n.object.ns && N.relation n.object.ns n.relation

/-- Sungma has a record of every namespace and relation name the question holds. -/
def Names.cover (N : Names) (q : Question) : Bool :=
  N.has q.set && match q.subject with
    | .identity _ => true
    | .set m => N.has m
    | .resource o => N.ns o.ns

/-- A reason for each cause that holds. -/
def causeList (failed bad late limited : Bool) : List Reason :=
  (if failed then [.failedRead] else []) ++ (if bad then [.badData] else []) ++
    (if late then [.tokenAhead] else []) ++ (if limited then [.limit] else [])

/-- What could have prevented a verdict, apart from a contradictory subject. -/
def causes (St : Store) (q : Question) (R : Nat) (out : Outcome) : List Reason :=
  causeList (anyFailed St out.followed) (anyBad St out.followed) (ahead q R) out.limited

/-- An error holds every cause there was, and `contradictory` when there was no
other. A failed read or bad data counts even where the rest settled that part. -/
def reasons (N : Names) (St : Store) (q : Question) (R : Nat) (out : Outcome) : List Reason :=
  match out.result with
  | .error _ => if (causes St q R out).isEmpty then [.contradictory] else causes St q R out
  | _ => if N.cover q then [] else [.notDefined]

/-- What an event holds. -/
structure Event where
  id : Nat
  process : Nat
  number : Nat
  /-- Who asked, and the question. -/
  request : Request
  reply : Reply
  /-- `R`, when one was chosen. -/
  revision : Option Nat
  grounds : FactList
  reasons : List Reason

/-- What one request finds. -/
structure Moment where
  /-- What Check's timer reads. -/
  now : Nat
  memory : Memory
  /-- What the store answers if asked for its latest, `none` if it can't be. -/
  reply : Option Nat
  /-- What reads at each revision give. -/
  store : Nat → Store
  /-- What a read at each revision gives of the relation of a namespace and
  relation name that is live then: its epoch, or `none` when none is. -/
  live : Nat → String → String → Read (Option Nat)
  names : Names

/-! ## The endpoint -/

/-- G4: `R`, chosen before anything is evaluated. -/
def chosen (Δ : Nat) (m : Moment) (r : Request) : Choice :=
  choose Δ m.now r.question.floor m.memory m.reply

/-- With no `R`, an error before anything is evaluated, whether the caller is a reader included. -/
def unevaluated : Outcome := ⟨.error true, [], [], false⟩

section
variable (reader : Question → Nat → Subjectset) (Δ limit : Nat)

/-- G12: is the caller in the closure of `sungma.relation:N/r#reader`, a question
of its own at the same revision from the same store, with no floor. `p` is the
epoch of `N/r`, and `reader` says which subjectset that relation's readers are. -/
def readerCheck (m : Moment) (r : Request) (R p : Nat) : Outcome :=
  evaluate (m.store R) limit ⟨reader r.question p, r.asker, none⟩ R

/-- Why the caller isn't let through at `R`, or `none` if it is: it was found not
to be a reader, or that couldn't be settled, and then each cause. -/
def refusal (m : Moment) (r : Request) (R : Nat) : Option (List Reason) :=
  match m.live R r.question.set.object.ns r.question.set.relation with
  | .ok (some p) =>
    match (readerCheck reader limit m r R p).result with
    | .member _ => none
    | .notMember _ => some [.notReader]
    | .error _ => some (reasons m.names (m.store R) ⟨reader r.question p, r.asker, none⟩ R
        (readerCheck reader limit m r R p))
  | .ok none => some [.notReader]
  | .failed => some [.failedRead]
  | .bad => some [.badData]

/-- The question's outcome, or `none` for a refusal. -/
def serve (m : Moment) (r : Request) : Option Outcome :=
  match chosen Δ m r with
  | .read R =>
    match refusal reader limit m r R with
    | none => some (evaluate (m.store R) limit r.question R)
    | some _ => none
  | _ => some unevaluated

/-- The event of a request, a refused one included (G10). -/
def event (m : Moment) (r : Request) (id process number : Nat) : Event :=
  match chosen Δ m r with
  | .read R =>
    match refusal reader limit m r R with
    | some because => ⟨id, process, number, r, .refused, some R, [], because⟩
    | none =>
      let out := evaluate (m.store R) limit r.question R
      ⟨id, process, number, r, .answer out.result, some R, out.grounds,
        reasons m.names (m.store R) r.question R out⟩
  | .ahead => ⟨id, process, number, r, .answer (.error true), none, [], [.tokenAhead]⟩
  | .unreachable => ⟨id, process, number, r, .answer (.error true), none, [], [.failedRead]⟩

/-- What an event holds whatever the request's outcome. -/
theorem event_fixed (m : Moment) (r : Request) (id process number : Nat) :
    (event reader Δ limit m r id process number).id = id ∧
      (event reader Δ limit m r id process number).number = number ∧
      (event reader Δ limit m r id process number).request = r := by
  unfold event
  split
  · split <;> exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

end

/-! ## Runs -/

/-- One thing the process did. -/
inductive Action where
  /-- An event, with the next number, is sent to the event store. -/
  | attempt (e : Event)
  | acked (e : Event)
  /-- Recording failed, or Check gave up. The event reader be stored all the same. -/
  | gaveUp (e : Event)
  /-- A result goes to the caller, for the request whose event has this number. -/
  | returned (number : Nat) (request : Request) (result : Result)
  /-- A refusal goes to the caller. -/
  | refused (number : Nat) (request : Request)

/-- The event an action sends to the event store, if it does. -/
def Action.attempted : Action → Option Event
  | .attempt e => some e
  | _ => none

/-- The events the process tried to record, in order. -/
def events (t : List Action) : List Event := t.filterMap Action.attempted

/-- `e` was sent, and neither acknowledged nor given up on. -/
def Pending (t : List Action) (e : Event) : Prop :=
  .attempt e ∈ t ∧ .acked e ∉ t ∧ .gaveUp e ∉ t

section
variable (reader : Question → Nat → Subjectset) (Δ limit process : Nat)

/-- What the process may do after `t`. -/
def Enabled (t : List Action) : Action → Prop
  | .attempt e => ∃ m r id, (∀ e' ∈ events t, e'.id ≠ id) ∧
      e = event reader Δ limit m r id process (events t).length
  | .acked e => Pending t e
  | .gaveUp e => Pending t e
  | .returned k r result => (∀ r' result', .returned k r' result' ∉ t) ∧
      ∃ e, e.number = k ∧ e.request = r ∧
        (.acked e ∈ t ∧ e.reply = .answer result ∨
          .gaveUp e ∈ t ∧ (∃ found, e.reply = .answer found) ∧ result = .error true)
  | .refused k r => (∀ r', .refused k r' ∉ t) ∧
      ∃ e, e.number = k ∧ e.request = r ∧ e.reply = .refused ∧ (.acked e ∈ t ∨ .gaveUp e ∈ t)

/-- Each action was enabled by those before it. -/
def Run (t : List Action) : Prop :=
  ∀ before a after, t = before ++ a :: after → Enabled reader Δ limit process before a

end

/-- A4, for the run `t`: `kept`, what the event store holds later, has every event
it acknowledged, unchanged. -/
def Durable (t : List Action) (kept : Event → Prop) : Prop := ∀ e, .acked e ∈ t → kept e

/-! ## Proofs: runs -/

section
variable {reader : Question → Nat → Subjectset} {Δ limit process : Nat} {t u : List Action} {a : Action}
  {e : Event} {r : Request} {k : Nat} {result : Result}

theorem run_nil : Run reader Δ limit process [] := by
  intro before a after h
  simp at h

/-- The process can stop after any action. -/
theorem Run.stopped (run : Run reader Δ limit process (t ++ u)) : Run reader Δ limit process t :=
  fun before a after h => run before a (after ++ u) (by simp [h])

theorem Run.snoc (run : Run reader Δ limit process t) (next : Enabled reader Δ limit process t a) :
    Run reader Δ limit process (t ++ [a]) := by
  intro before b after h
  rcases List.eq_nil_or_concat after with rfl | ⟨init, last, rfl⟩
  · obtain ⟨rfl, same⟩ := List.append_inj' h rfl
    cases same
    exact next
  · have h : t ++ [a] = (before ++ b :: init) ++ [last] := by simp [h]
    exact run before b init (List.append_inj' h rfl).1

theorem Run.enabled (run : Run reader Δ limit process t) (mem : a ∈ t) :
    ∃ before after, t = before ++ a :: after ∧ Enabled reader Δ limit process before a :=
  let ⟨before, after, h⟩ := List.append_of_mem mem
  ⟨before, after, h, run before a after h⟩

/-- An event acknowledged or given up on was sent before that. -/
theorem Run.sent (run : Run reader Δ limit process t) (mem : .acked e ∈ t ∨ .gaveUp e ∈ t) :
    .attempt e ∈ t := by
  rcases mem with mem | mem <;> obtain ⟨before, after, h, enabled⟩ := run.enabled mem <;>
    exact h ▸ List.mem_append_left _ enabled.1

/-- No event is both acknowledged and given up on. -/
theorem Run.not_both (run : Run reader Δ limit process t) (acked : .acked e ∈ t)
    (gaveUp : .gaveUp e ∈ t) : False := by
  obtain ⟨before, after, rfl, pending⟩ := run.enabled acked
  rcases List.mem_append.1 gaveUp with h | h
  · exact pending.2.2 h
  · obtain ⟨first, rest, rfl⟩ := List.append_of_mem ((List.mem_cons.1 h).resolve_left nofun)
    have := run (before ++ .acked e :: first) (.gaveUp e) rest (by simp)
    exact this.2.1 (by simp)

/-- An event sent is that of its request, at some moment. -/
theorem Run.made (run : Run reader Δ limit process t) (mem : .attempt e ∈ t) :
    ∃ m, e = event reader Δ limit m e.request e.id process e.number := by
  obtain ⟨_, _, _, m, r, id, _, made⟩ := run.enabled mem
  obtain ⟨own, number, request⟩ := made ▸ event_fixed reader Δ limit m r id process _
  exact ⟨m, by rw [own, number, request]; exact made⟩

theorem mem_events : e ∈ events t ↔ .attempt e ∈ t := by
  simp only [events, List.mem_filterMap]
  constructor
  · rintro ⟨a, mem, h⟩
    cases a <;> cases h
    exact mem
  · exact fun mem => ⟨_, mem, rfl⟩

/-- Numbers count the attempts from zero, and no id is used twice. -/
theorem Run.numbered (run : Run reader Δ limit process t) :
    (events t).map Event.number = List.range (events t).length ∧
      ((events t).map Event.id).Nodup := by
  suffices ∀ l : List Action, Run reader Δ limit process l.reverse →
      (events l.reverse).map Event.number = List.range (events l.reverse).length ∧
        ((events l.reverse).map Event.id).Nodup by
    simpa using this t.reverse (by simpa using run)
  intro l
  induction l with
  | nil => simp [events]
  | cons a l ih =>
    intro run
    rw [List.reverse_cons] at run ⊢
    obtain ⟨numbers, ids⟩ := ih run.stopped
    have last := run l.reverse a [] rfl
    cases a with
    | attempt e =>
      obtain ⟨m, r, id, fresh, made⟩ := last
      have number : e.number = (events l.reverse).length :=
        made ▸ (event_fixed _ _ _ _ _ _ _ _).2.1
      have own : e.id = id := made ▸ (event_fixed _ _ _ _ _ _ _ _).1
      have more : events (l.reverse ++ [.attempt e]) = events l.reverse ++ [e] := by
        simp [events, Action.attempted]
      rw [more]
      refine ⟨by simp [numbers, number, List.range_succ], ?_⟩
      rw [List.map_append, List.nodup_append]
      refine ⟨ids, by simp, fun x hx y hy same => ?_⟩
      obtain ⟨e', mem, rfl⟩ := List.mem_map.1 hx
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
      exact fresh e' mem (same.trans (hy.trans own))
    | _ =>
      simp only [events, List.filterMap_append, List.filterMap_cons, Action.attempted,
        List.filterMap_nil, List.append_nil] at numbers ids ⊢
      exact ⟨numbers, ids⟩

/-! ## G10 -/

/-- G10: a result is returned only after its own event was acknowledged, agreeing
with it, or after recording failed, and then it is an error that says to retry. -/
theorem recorded_before_returned {before after : List Action}
    (run : Run reader Δ limit process (before ++ .returned k r result :: after)) :
    ∃ e, .attempt e ∈ before ∧ e.number = k ∧ e.request = r ∧
      (.acked e ∈ before ∧ e.reply = .answer result ∨
        .gaveUp e ∈ before ∧ (∃ found, e.reply = .answer found) ∧ result = .error true) :=
  let ⟨_, e, number, request, how⟩ := run before _ after rfl
  ⟨e, run.stopped.sent (how.imp And.left And.left), number, request, how⟩

/-- G10: before a verdict is returned, an event that agrees with it has been
acknowledged. -/
theorem verdict_has_an_event {before after : List Action} {R : Nat}
    (run : Run reader Δ limit process (before ++ .returned k r result :: after))
    (verdict : result.AnswersAt R) :
    ∃ e, .acked e ∈ before ∧ e.number = k ∧ e.request = r ∧ e.reply = .answer result := by
  obtain ⟨e, _, number, request, how⟩ := recorded_before_returned run
  rcases how with ⟨acked, reply⟩ | ⟨_, _, error⟩
  · exact ⟨e, acked, number, request, reply⟩
  · rcases verdict with h | h <;> cases h.symm.trans error

/-- G10: a refusal is sent only after its own event was acknowledged, or after
recording failed. It is sent all the same. -/
theorem recorded_before_refused {before after : List Action}
    (run : Run reader Δ limit process (before ++ .refused k r :: after)) :
    ∃ e, .attempt e ∈ before ∧ e.number = k ∧ e.request = r ∧ e.reply = .refused ∧
      (.acked e ∈ before ∨ .gaveUp e ∈ before) :=
  let ⟨_, e, number, request, reply, how⟩ := run before _ after rfl
  ⟨e, run.stopped.sent how, number, request, reply, how⟩

/-- G10 with A4: the event store holds that event. -/
theorem verdict_event_kept {before after : List Action} {R : Nat} {kept : Event → Prop}
    (run : Run reader Δ limit process (before ++ .returned k r result :: after))
    (verdict : result.AnswersAt R)
    (a4 : Durable (before ++ .returned k r result :: after) kept) :
    ∃ e, kept e ∧ e.number = k ∧ e.request = r ∧ e.reply = .answer result :=
  let ⟨e, acked, number, request, reply⟩ := verdict_has_an_event run verdict
  ⟨e, a4 e (List.mem_append_left _ acked), number, request, reply⟩

/-- G10: one number belongs to one event. -/
theorem number_names_one_event {e₁ e₂ : Event} (run : Run reader Δ limit process t)
    (h₁ : e₁ ∈ events t) (h₂ : e₂ ∈ events t) (same : e₁.number = e₂.number) : e₁ = e₂ := by
  have at_ : ∀ i (hi : i < (events t).length), (events t)[i].number = i := fun i hi => by
    have := List.getElem_of_eq run.numbered.1 (i := i) (by simpa using hi)
    rwa [List.getElem_map, List.getElem_range] at this
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h₁
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h₂
  rw [at_ i hi, at_ j hj] at same
  subst same
  rfl

/-- G10 with A4: every number below one the process used was used for an event,
and if the event store doesn't hold that event, recording it was given up on or
hadn't ended. -/
theorem gap_is_unrecorded {kept : Event → Prop} (run : Run reader Δ limit process t)
    (a4 : Durable t kept) (later : e ∈ events t) (below : k < e.number) :
    ∃ e₀, e₀ ∈ events t ∧ e₀.number = k ∧ (¬ kept e₀ → .gaveUp e₀ ∈ t ∨ Pending t e₀) := by
  have used : k ∈ (events t).map Event.number := by
    have : e.number ∈ (events t).map Event.number := List.mem_map_of_mem later
    rw [run.numbered.1, List.mem_range] at this ⊢
    omega
  obtain ⟨e₀, mem, number⟩ := List.mem_map.1 used
  refine ⟨e₀, mem, number, fun missing => Classical.or_iff_not_imp_left.2 fun trying => ?_⟩
  exact ⟨mem_events.1 mem, fun acked => missing (a4 _ acked), trying⟩

end

/-! ## The endpoint's guarantees -/

/-- Under a rewrite that is only `this`, a subject listed by no fact, with no
subjectset listed either, isn't in. -/
theorem not_in_of_this {S : Snapshot} {n : Subjectset} {s : Subject}
    (this : ∀ e, S.rule n = some e → e = .this)
    (none_ : ∀ u, S.facts n u → u ≠ s ∧ ∀ q, u ≠ .set q) : ¬ S.In n s := by
  rintro ⟨e, hr, low⟩
  cases this e hr
  rcases (S.lower_iff _ _ _).1 low with c | ⟨q, c, _⟩
  · exact (none_ _ c.2).1 rfl
  · exact (none_ _ c.2).2 q rfl

section
variable {reader : Question → Nat → Subjectset} {Δ limit process : Nat} {m : Moment} {r : Request}
  {out : Outcome} {R : Nat} {S : Snapshot}

/-- G12: a caller let through is a member of the readers of the relation live at
`R`. -/
theorem let_through (h : refusal reader limit m r R = none) :
    ∃ p, m.live R r.question.set.object.ns r.question.set.relation = .ok (some p) ∧
      (readerCheck reader limit m r R p).result = .member R := by
  unfold refusal at h
  split at h
  next p live =>
    split at h
    next T member =>
      have := (says (m.store R) limit _ R _ (made_agrees _ _)).member T member
      exact ⟨p, live, this.1 ▸ member⟩
    next => cases h
    next => cases h
  next => cases h
  next => cases h
  next => cases h

/-- G12: the question is evaluated only for a reader, at the same revision from
the same store. -/
theorem serve_at (at_ : chosen Δ m r = .read R) (h : serve reader Δ limit m r = some out) :
    out = evaluate (m.store R) limit r.question R ∧ refusal reader limit m r R = none := by
  simp only [serve, at_] at h
  split at h
  next through => exact ⟨(Option.some.inj h).symm, through⟩
  next => cases h

/-- G4: with no `R`, the error is given before anything is evaluated. -/
theorem no_revision_evaluates_nothing (none_ : ∀ R, chosen Δ m r ≠ .read R) :
    serve reader Δ limit m r = some unevaluated := by
  unfold serve
  split
  next R at_ => exact (none_ R at_).elim
  next => rfl

/-- G10: a refusal's event is of a caller not let through at a chosen `R`, and
says why. -/
theorem refused_event {id number : Nat}
    (h : (event reader Δ limit m r id process number).reply = .refused) :
    ∃ R, chosen Δ m r = .read R ∧ serve reader Δ limit m r = none ∧
      refusal reader limit m r R =
        some (event reader Δ limit m r id process number).reasons := by
  unfold event at h ⊢
  split at h
  next R at_ =>
    split at h
    next because why => exact ⟨R, at_, by simp [serve, at_, why], by simp [why]⟩
    next => cases h
  next => cases h
  next => cases h

/-- G4: a served verdict is at the chosen `R`, which is at or after the floor. -/
theorem served_verdict_revision (h : serve reader Δ limit m r = some out) {T : Nat}
    (verdict : out.result.AnswersAt T) : chosen Δ m r = .read T ∧ r.question.Accepts T := by
  cases at_ : chosen Δ m r with
  | read R =>
    obtain ⟨rfl, _⟩ := serve_at at_ h
    have sound := says (m.store R) limit r.question R _ (made_agrees _ _)
    rcases verdict with v | v
    · obtain ⟨rfl, accepts, _⟩ := sound.member T v
      exact ⟨rfl, accepts⟩
    · obtain ⟨rfl, accepts, _⟩ := sound.notMember T v
      exact ⟨rfl, accepts⟩
  | ahead =>
    simp only [serve, at_] at h
    cases h
    rcases verdict with v | v <;> cases v
  | unreachable =>
    simp only [serve, at_] at h
    cases h
    rcases verdict with v | v <;> cases v

/-- G4: a served verdict is at a revision the store has reported as its latest,
given that the newest one the process knows of was (`Revision.reported_fresh`,
`reported_hear` and `reported_answered`) and that what the store answers is. -/
theorem served_verdict_was_reported {Reported : Nat → Prop}
    (knew : Reported m.memory.newest) (answer : ∀ l, m.reply = some l → Reported l)
    (h : serve reader Δ limit m r = some out) {T : Nat} (verdict : out.result.AnswersAt T) :
    Reported T :=
  chosen_was_reported knew answer (served_verdict_revision h verdict).1

/-- G12: the caller is a reader and the verdict holds in one snapshot, any that
agrees with what the store's reads at `R` give. A1 makes the view at `R` one. -/
theorem one_snapshot (at_ : chosen Δ m r = .read R) (h : serve reader Δ limit m r = some out)
    (c : S.Completes (m.store R).answers.reads) :
    (∃ p, m.live R r.question.set.object.ns r.question.set.relation = .ok (some p) ∧
        S.In (reader r.question p) r.asker) ∧
      (∀ T, out.result = .member T → S.In r.question.set r.question.subject) ∧
      (∀ T, out.result = .notMember T → S.Out r.question.set r.question.subject) := by
  obtain ⟨rfl, through⟩ := serve_at at_ h
  obtain ⟨p, live, member⟩ := let_through through
  have asked := verdicts_from_reads_made (m.store R) limit ⟨reader r.question p, r.asker, none⟩ R
  have question := verdicts_from_reads_made (m.store R) limit r.question R
  exact ⟨⟨p, live, (asked.1 _ member).2 S (completes_of_reads c _)⟩,
    fun T h => (question.1 T h).2 S (completes_of_reads c _),
    fun T h => question.2 T h S (completes_of_reads c _)⟩

/-- G12: a caller that isn't a reader, by what the reads give, is refused. -/
theorem not_a_reader_is_refused (at_ : chosen Δ m r = .read R)
    (c : S.Completes (m.store R).answers.reads)
    (no : ∀ p, m.live R r.question.set.object.ns r.question.set.relation = .ok (some p) →
      ¬ S.In (reader r.question p) r.asker) :
    serve reader Δ limit m r = none :=
  Option.eq_none_iff_forall_ne_some.2 fun _ h =>
    let ⟨p, live, isIn⟩ := (one_snapshot at_ h c).1
    no p live isIn

/-- G12: when no relation of the name is live at `R`, or that can't be read,
nobody is let through. -/
theorem refused_unless_live (at_ : chosen Δ m r = .read R)
    (no : ∀ p, m.live R r.question.set.object.ns r.question.set.relation ≠ .ok (some p)) :
    serve reader Δ limit m r = none :=
  Option.eq_none_iff_forall_ne_some.2 fun _ h =>
    let ⟨p, live, _⟩ := let_through (serve_at at_ h).2
    no p live

/-- G12: the readers of a retired relation aren't readers of a later one of the
same name. `p` is the retired relation's epoch and `k` the live one's. The two
have different reader subjectsets, and every fact is written for the retired
one's. -/
theorem retired_readers_are_refused {p k : Nat} (at_ : chosen Δ m r = .read R)
    (c : S.Completes (m.store R).answers.reads)
    (live : m.live R r.question.set.object.ns r.question.set.relation = .ok (some k))
    (apart : reader r.question p ≠ reader r.question k)
    (only : ∀ n s, S.facts n s → n = reader r.question p)
    (this : ∀ e, S.rule (reader r.question k) = some e → e = .this) :
    serve reader Δ limit m r = none := by
  refine not_a_reader_is_refused at_ c fun k' live' => ?_
  obtain rfl : k = k' := by
    rw [live] at live'
    exact Option.some.inj (Read.ok.inj live')
  exact not_in_of_this this fun u f => (apart (only _ _ f).symm).elim

/-- G12: somebody who stopped being a reader in a write acknowledged more than `Δ`
before the check started, at revision `v`, and has not been one again up to `R`,
is refused, whatever floor the caller sends. It can be by any change: a retired
fact, a rewrite, a retired namespace or relation. Rests on A1, A5 and A9. -/
theorem former_reader_is_refused {acked : Acks} {timer : Nat → Nat} {start v t : Nat}
    {h : Timeline.History}
    (a9 : Steady timer) (honest : Honest acked timer m.memory)
    (a5 : ∀ l, m.reply = some l → ∃ q, start ≤ q ∧ Covers acked l q) (later : timer start ≤ m.now)
    (at_ : chosen Δ m r = .read R) (a1 : (Timeline.snapshot h R).Completes (m.store R).answers.reads)
    (ack : acked v t) (old : t + Δ < start)
    (gone : ∀ p, m.live R r.question.set.object.ns r.question.set.relation = .ok (some p) →
      ∀ R', v ≤ R' → R' ≤ R → ¬ (Timeline.snapshot h R').In (reader r.question p) r.asker) :
    serve reader Δ limit m r = none :=
  not_a_reader_is_refused at_ a1 fun p live =>
    gone p live R (takes_in_older_writes a9 honest a5 later at_ ack old) (Nat.le_refl _)

/-- Of a fact retired by such a write, and not added again up to `R`: the check
doesn't read it. Rests on A5 and A9. -/
theorem retired_fact_is_not_read {acked : Acks} {timer : Nat → Nat} {start t : Nat}
    {h : Timeline.History} {x : Timeline.Write} {b : Timeline.Fact}
    (a9 : Steady timer) (honest : Honest acked timer m.memory)
    (a5 : ∀ l, m.reply = some l → ∃ q, start ≤ q ∧ Covers acked l q) (later : timer start ≤ m.now)
    (at_ : chosen Δ m r = .read R) (stored : h x) (ack : acked x.rev t) (old : t + Δ < start)
    (retired : .retire b ∈ x.changes)
    (again : ∀ v, x.rev < v → v ≤ R → ¬ Timeline.Stored h v (.add b)) :
    ¬ (Timeline.snapshot h R).facts b.1 b.2 :=
  Timeline.retirement_holds stored (takes_in_older_writes a9 honest a5 later at_ ack old)
    retired again

/-- G11: the reply takes nothing from the record of names. This is so by
construction: the names reach only the reasons, which are the event's. -/
theorem reply_ignores_names (N : Names) (id number : Nat) :
    (event reader Δ limit { m with names := N } r id process number).reply =
      (event reader Δ limit m r id process number).reply := by
  have same : ∀ R, (refusal reader limit { m with names := N } r R).isSome =
      (refusal reader limit m r R).isSome := by
    intro R
    unfold refusal
    dsimp only
    split
    · rw [show readerCheck reader limit { m with names := N } r R =
          readerCheck reader limit m r R from rfl]
      funext
      split <;> rfl
    all_goals rfl
  unfold event
  rw [show chosen Δ { m with names := N } r = chosen Δ m r from rfl]
  split
  next R _ =>
    specialize same R
    cases a : refusal reader limit { m with names := N } r R <;>
      cases b : refusal reader limit m r R <;> simp [a, b] at same ⊢
  all_goals rfl

/-- G14: the event of an error the evaluator gave holds what its retry flag was
taken from. -/
theorem retry_by_reasons (N : Names) (St : Store) (q : Question) (R : Nat) {again : Bool}
    (h : (evaluate St limit q R).result = .error again) :
    again = true ↔ .failedRead ∈ reasons N St q R (evaluate St limit q R) ∨
      .tokenAhead ∈ reasons N St q R (evaluate St limit q R) := by
  rw [(says St limit q R _ (made_agrees _ _)).retry again h]
  have late : ¬ q.Accepts R ↔ ahead q R = true :=
    (not_congr (accepts_iff q R)).trans Classical.not_not
  have listed : ∀ failed bad late limited : Bool,
      let l := causeList failed bad late limited
      let held := if l.isEmpty then [.contradictory] else l
      failed = true ∨ late = true ↔ .failedRead ∈ held ∨ .tokenAhead ∈ held := by decide
  simp only [late, reasons, h]
  exact listed _ _ _ _

/-- An event says `contradictory` only of a subject that is, in every snapshot
that agrees with the reads made. -/
theorem contradictory_reason {N : Names} {St : Store} {q : Question} {R : Nat}
    (h : .contradictory ∈ reasons N St q R (evaluate St limit q R))
    (c : S.Completes (made St (evaluate St limit q R).followed)) :
    S.Contradictory q.set q.subject := by
  unfold reasons at h
  split at h
  next again error =>
    split at h
    next empty =>
      simp only [List.isEmpty_iff, causes, causeList, List.append_eq_nil_iff] at empty
      obtain ⟨⟨⟨failed, bad⟩, late⟩, limited⟩ := empty
      exact contradictory_of_error error (by simpa using failed) (by simpa using bad)
        ((accepts_iff q R).2 (by simpa using late)) (by simpa using limited) c
    next => simp [causes, causeList] at h
  next => split at h <;> simp at h

end

/-! ## The calls the piece makes -/

/-- The call made when there is no `R`: nothing is read. -/
def unevaluatedCall (q : Question) (unreachable recorded : Bool) (S : Snapshot) : Call where
  question := q
  revision := none
  reads := S
  got := .of S
  completes := S.completes_of
  failedRead := unreachable = true
  badData := False
  unknown _ _ := rfl
  limited := False
  recorded := recorded = true
  result := .error true
  grounds := []

/-- Every call the piece can make: the evaluator's, and those with no `R`. -/
def Calls (c : Call) : Prop :=
  Evaluator.Calls c ∨ ∃ q unreachable recorded S, c = unevaluatedCall q unreachable recorded S

/-- The piece's calls meet G1, G2, G3, G4, G6, G9 and G14. -/
theorem meets : Meets Calls := by
  have evaluator := Evaluator.meets
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro c (hc | ⟨q, u, rec, S, rfl⟩) R h
    · exact evaluator.sound c hc R h
    · cases h
  · rintro c (hc | ⟨q, u, rec, S, rfl⟩) R h
    · exact evaluator.complete c hc R h
    · cases h
  · rintro c (hc | ⟨q, u, rec, S, rfl⟩) R h
    · exact evaluator.grounded c hc R h
    · cases h
  · rintro c (hc | ⟨q, u, rec, S, rfl⟩) R h
    · exact evaluator.latest c hc R h
    · rcases h with h | h <;> cases h
  · rintro c (hc | ⟨q, u, rec, S, rfl⟩)
    · exact evaluator.noGuesses c hc
    · refine ⟨fun R h => (nomatch h), fun R h => (nomatch h), fun R h => ?_⟩
      rcases h with h | h <;> cases h
  · rintro c (hc | ⟨q, u, rec, S, rfl⟩) R decides at_
    · exact evaluator.decides c hc R decides at_
    · cases at_
  · rintro c (hc | ⟨q, u, rec, S, rfl⟩) again h
    · exact evaluator.saysWhenToRetry c hc again h
    · cases h
      exact ⟨fun _ => .inr (.inl fun ⟨_, at_, _⟩ => (nomatch at_)), fun _ => rfl⟩

section
variable {reader : Question → Nat → Subjectset} {Δ limit process : Nat} {t : List Action}
  {r : Request} {k : Nat} {result : Result}

/-- Every result a run returns is that of one of the piece's calls, so it meets
`Meets`, about any snapshot that completes the reads made. `recorded` says whether
this request's event was acknowledged. That event holds the call's revision and
grounds. -/
theorem returned_is_a_call (run : Run reader Δ limit process t) (mem : .returned k r result ∈ t) :
    ∃ m e recorded,
      (∃ out, serve reader Δ limit m r = some out) ∧
      e = event reader Δ limit m r e.id process k ∧ .attempt e ∈ t ∧
      (recorded = true ↔ .acked e ∈ t) ∧ (recorded = false → .gaveUp e ∈ t) ∧
      ∀ S : Snapshot, (∀ R, chosen Δ m r = .read R →
          S.Completes (made (m.store R) (evaluate (m.store R) limit r.question R).followed)) →
        ∃ c, Calls c ∧ c.question = r.question ∧ c.result = result ∧ c.reads = S ∧
          c.recorded = (recorded = true) ∧ c.revision = e.revision ∧ c.grounds = e.grounds := by
  obtain ⟨before, after, rfl⟩ := List.append_of_mem mem
  obtain ⟨e, sent, rfl, rfl, how⟩ := recorded_before_returned run
  obtain ⟨m, made_⟩ := run.stopped.made sent
  have inAll : ∀ {a}, a ∈ before → a ∈ before ++ .returned e.number e.request result :: after :=
    List.mem_append_left _
  obtain ⟨recorded, found, iff, lost⟩ :
      ∃ recorded : Bool, (∃ found, e.reply = .answer found ∧
          result = if recorded then found else .error true) ∧
        (recorded = true ↔ .acked e ∈ before ++ .returned e.number e.request result :: after) ∧
        (recorded = false → .gaveUp e ∈ before ++ .returned e.number e.request result :: after) := by
    rcases how with ⟨acked, reply⟩ | ⟨gaveUp, ⟨found, reply⟩, error⟩
    · exact ⟨true, ⟨_, reply, rfl⟩, ⟨fun _ => inAll acked, fun _ => rfl⟩, nofun⟩
    · exact ⟨false, ⟨_, reply, error⟩, ⟨nofun, fun acked => (run.not_both acked (inAll gaveUp)).elim⟩,
        fun _ => inAll gaveUp⟩
  obtain ⟨found, reply, rfl⟩ := found
  cases at_ : chosen Δ m e.request with
  | read R =>
    cases s : serve reader Δ limit m e.request with
    | none =>
      have refused : e.reply = .refused := by
        cases why : refusal reader limit m e.request R with
        | none => simp [serve, at_, why] at s
        | some because =>
          rw [made_]
          simp [event, at_, why]
      cases refused.symm.trans reply
    | some out =>
      obtain ⟨rfl, through⟩ := serve_at at_ s
      obtain ⟨own, revision, grounds⟩ :
          e.reply = .answer (evaluate (m.store R) limit e.request.question R).result ∧
            e.revision = some R ∧
            e.grounds = (evaluate (m.store R) limit e.request.question R).grounds := by
        rw [made_]
        simp [event, at_, through]
      cases own.symm.trans reply
      refine ⟨m, e, recorded, ⟨_, s⟩, made_, inAll sent, iff, lost, fun S c => ?_⟩
      exact ⟨call (m.store R) limit e.request.question R recorded S (c R at_),
        .inl ⟨_, _, _, _, _, S, _, rfl⟩, rfl, rfl, rfl, rfl, revision.symm, grounds.symm⟩
  | _ =>
    have none_ : ∀ R, chosen Δ m e.request ≠ .read R := by simp [at_]
    obtain ⟨own, revision, grounds⟩ :
        e.reply = .answer (.error true) ∧ e.revision = none ∧ e.grounds = [] := by
      rw [made_]
      simp [event, at_]
    cases own.symm.trans reply
    refine ⟨m, e, recorded, ⟨_, no_revision_evaluates_nothing none_⟩, made_, inAll sent, iff, lost,
      fun S _ => ⟨unevaluatedCall e.request.question (decide (chosen Δ m e.request = .unreachable))
        recorded S, .inr ⟨_, _, _, _, rfl⟩, rfl, by cases recorded <;> rfl, rfl, rfl,
        revision.symm, grounds.symm⟩⟩

end

end SungmaCheck.Service
