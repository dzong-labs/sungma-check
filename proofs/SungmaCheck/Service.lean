import SungmaCheck.Evaluator
import SungmaCheck.Timeline

/-!
# Around the evaluator

The piece of `docs/check-assume-guarantee.md` around the evaluator. It takes the latest
revision, asks whether the caller may ask, and records the event before it
returns the result. One process serves many requests, whose steps may
interleave, and may stop after any step. A run is what it did, in order.
-/

namespace SungmaCheck.Service

open Guarantees Evaluator Snapshot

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
  revision : Nat
  grounds : FactList
  reasons : List Reason

/-- What one request finds: the latest revision, what reads at it give, and the
names on record. A failed read of the latest revision isn't modelled. -/
structure Moment where
  latest : Nat
  store : Store
  names : Names

/-! ## The endpoint -/

section
variable (may : Question → Subjectset) (limit : Nat)

/-- "May they ask", a question of its own at the same revision from the same
store, with no token. `may` says which subjectset holds those who may. -/
def mayAsk (m : Moment) (r : Request) : Outcome :=
  evaluate m.store limit ⟨may r.question, r.asker, none⟩ m.latest

/-- The question's outcome, evaluated only for a member of `may`'s subjectset. -/
def serve (m : Moment) (r : Request) : Option Outcome :=
  match (mayAsk may limit m r).result with
  | .member _ => some (evaluate m.store limit r.question m.latest)
  | _ => none

/-- The event of a request. Whether a refused request leaves one is open, so a run
may record this for it or not, and what it then holds is left unsaid. -/
def event (m : Moment) (r : Request) (id process number : Nat) : Event :=
  match serve may limit m r with
  | none => ⟨id, process, number, r, .refused, m.latest, [], []⟩
  | some out => ⟨id, process, number, r, .answer out.result, m.latest, out.grounds,
      reasons m.names m.store r.question m.latest out⟩

/-- What an event holds whatever the request's outcome. -/
theorem event_fixed (m : Moment) (r : Request) (id process number : Nat) :
    (event may limit m r id process number).id = id ∧
      (event may limit m r id process number).number = number ∧
      (event may limit m r id process number).request = r := by
  unfold event
  split <;> exact ⟨rfl, rfl, rfl⟩

end

/-! ## Runs -/

/-- One thing the process did. -/
inductive Action where
  /-- An event, with the next number, is sent to the event store. -/
  | attempt (e : Event)
  | acked (e : Event)
  /-- Recording failed, or Check gave up. The event may be stored all the same. -/
  | gaveUp (e : Event)
  /-- A result goes to the caller, for the request whose event has this number. -/
  | returned (number : Nat) (request : Request) (result : Result)
  | refused (request : Request)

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
variable (may : Question → Subjectset) (limit process : Nat)

/-- What the process may do after `t`. -/
def Enabled (t : List Action) : Action → Prop
  | .attempt e => ∃ m r id, (∀ e' ∈ events t, e'.id ≠ id) ∧
      e = event may limit m r id process (events t).length
  | .acked e => Pending t e
  | .gaveUp e => Pending t e
  | .returned k r result => (∀ r' result', .returned k r' result' ∉ t) ∧
      ∃ e, e.number = k ∧ e.request = r ∧
        (.acked e ∈ t ∧ e.reply = .answer result ∨
          .gaveUp e ∈ t ∧ (∃ found, e.reply = .answer found) ∧ result = .error true)
  | .refused r => ∃ m, serve may limit m r = none

/-- Each action was enabled by those before it. -/
def Run (t : List Action) : Prop :=
  ∀ before a after, t = before ++ a :: after → Enabled may limit process before a

end

/-- A4, for the run `t`: `kept`, what the event store holds later, has every event
it acknowledged, unchanged. -/
def Durable (t : List Action) (kept : Event → Prop) : Prop := ∀ e, .acked e ∈ t → kept e

/-! ## Proofs: runs -/

section
variable {may : Question → Subjectset} {limit process : Nat} {t u : List Action} {a : Action}
  {e : Event} {r : Request} {k : Nat} {result : Result}

theorem run_nil : Run may limit process [] := by
  intro before a after h
  simp at h

/-- The process can stop after any action. -/
theorem Run.stopped (run : Run may limit process (t ++ u)) : Run may limit process t :=
  fun before a after h => run before a (after ++ u) (by simp [h])

theorem Run.snoc (run : Run may limit process t) (next : Enabled may limit process t a) :
    Run may limit process (t ++ [a]) := by
  intro before b after h
  rcases List.eq_nil_or_concat after with rfl | ⟨init, last, rfl⟩
  · obtain ⟨rfl, same⟩ := List.append_inj' h rfl
    cases same
    exact next
  · have h : t ++ [a] = (before ++ b :: init) ++ [last] := by simp [h]
    exact run before b init (List.append_inj' h rfl).1

theorem Run.enabled (run : Run may limit process t) (mem : a ∈ t) :
    ∃ before after, t = before ++ a :: after ∧ Enabled may limit process before a :=
  let ⟨before, after, h⟩ := List.append_of_mem mem
  ⟨before, after, h, run before a after h⟩

/-- An event acknowledged or given up on was sent before that. -/
theorem Run.sent (run : Run may limit process t) (mem : .acked e ∈ t ∨ .gaveUp e ∈ t) :
    .attempt e ∈ t := by
  rcases mem with mem | mem <;> obtain ⟨before, after, h, enabled⟩ := run.enabled mem <;>
    exact h ▸ List.mem_append_left _ enabled.1

/-- No event is both acknowledged and given up on. -/
theorem Run.not_both (run : Run may limit process t) (acked : .acked e ∈ t)
    (gaveUp : .gaveUp e ∈ t) : False := by
  obtain ⟨before, after, rfl, pending⟩ := run.enabled acked
  rcases List.mem_append.1 gaveUp with h | h
  · exact pending.2.2 h
  · obtain ⟨first, rest, rfl⟩ := List.append_of_mem ((List.mem_cons.1 h).resolve_left nofun)
    have := run (before ++ .acked e :: first) (.gaveUp e) rest (by simp)
    exact this.2.1 (by simp)

/-- An event sent is that of its request, at some moment. -/
theorem Run.made (run : Run may limit process t) (mem : .attempt e ∈ t) :
    ∃ m, e = event may limit m e.request e.id process e.number := by
  obtain ⟨_, _, _, m, r, id, _, made⟩ := run.enabled mem
  obtain ⟨own, number, request⟩ := made ▸ event_fixed may limit m r id process _
  exact ⟨m, by rw [own, number, request]; exact made⟩

theorem mem_events : e ∈ events t ↔ .attempt e ∈ t := by
  simp only [events, List.mem_filterMap]
  constructor
  · rintro ⟨a, mem, h⟩
    cases a <;> cases h
    exact mem
  · exact fun mem => ⟨_, mem, rfl⟩

/-- Numbers count the attempts from zero, and no id is used twice. -/
theorem Run.numbered (run : Run may limit process t) :
    (events t).map Event.number = List.range (events t).length ∧
      ((events t).map Event.id).Nodup := by
  suffices ∀ l : List Action, Run may limit process l.reverse →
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
        made ▸ (event_fixed _ _ _ _ _ _ _).2.1
      have own : e.id = id := made ▸ (event_fixed _ _ _ _ _ _ _).1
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
    (run : Run may limit process (before ++ .returned k r result :: after)) :
    ∃ e, .attempt e ∈ before ∧ e.number = k ∧ e.request = r ∧
      (.acked e ∈ before ∧ e.reply = .answer result ∨
        .gaveUp e ∈ before ∧ (∃ found, e.reply = .answer found) ∧ result = .error true) :=
  let ⟨_, e, number, request, how⟩ := run before _ after rfl
  ⟨e, run.stopped.sent (how.imp And.left And.left), number, request, how⟩

/-- G10: before a verdict is returned, an event that agrees with it has been
acknowledged. -/
theorem verdict_has_an_event {before after : List Action} {R : Nat}
    (run : Run may limit process (before ++ .returned k r result :: after))
    (verdict : result.AnswersAt R) :
    ∃ e, .acked e ∈ before ∧ e.number = k ∧ e.request = r ∧ e.reply = .answer result := by
  obtain ⟨e, _, number, request, how⟩ := recorded_before_returned run
  rcases how with ⟨acked, reply⟩ | ⟨_, _, error⟩
  · exact ⟨e, acked, number, request, reply⟩
  · rcases verdict with h | h <;> cases h.symm.trans error

/-- G10 with A4: the event store holds that event. -/
theorem verdict_event_kept {before after : List Action} {R : Nat} {kept : Event → Prop}
    (run : Run may limit process (before ++ .returned k r result :: after))
    (verdict : result.AnswersAt R)
    (a4 : Durable (before ++ .returned k r result :: after) kept) :
    ∃ e, kept e ∧ e.number = k ∧ e.request = r ∧ e.reply = .answer result :=
  let ⟨e, acked, number, request, reply⟩ := verdict_has_an_event run verdict
  ⟨e, a4 e (List.mem_append_left _ acked), number, request, reply⟩

/-- G10: one number belongs to one event. -/
theorem number_names_one_event {e₁ e₂ : Event} (run : Run may limit process t)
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
theorem gap_is_unrecorded {kept : Event → Prop} (run : Run may limit process t)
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

section
variable {may : Question → Subjectset} {limit process : Nat} {m : Moment} {r : Request}
  {out : Outcome} {S : Snapshot}

/-- G12: the question is evaluated only after "may they ask" got member, at the
same revision from the same store. -/
theorem serve_eq_some (h : serve may limit m r = some out) :
    out = evaluate m.store limit r.question m.latest ∧
      (mayAsk may limit m r).result = .member m.latest := by
  unfold serve at h
  split at h
  next T member =>
    have := (says m.store limit _ m.latest _ (made_agrees _ _)).member T member
    exact ⟨(Option.some.inj h).symm, this.1 ▸ member⟩
  next => cases h

/-- G12: the right to ask and the verdict hold in one snapshot, any that agrees
with what the store's reads give. -/
theorem one_snapshot (h : serve may limit m r = some out)
    (c : S.Completes m.store.answers.reads) :
    S.In (may r.question) r.asker ∧
      (∀ T, out.result = .member T → S.In r.question.set r.question.subject) ∧
      (∀ T, out.result = .notMember T → S.Out r.question.set r.question.subject) := by
  obtain ⟨rfl, right⟩ := serve_eq_some h
  have asked := verdicts_from_reads_made m.store limit ⟨may r.question, r.asker, none⟩ m.latest
  have question := verdicts_from_reads_made m.store limit r.question m.latest
  exact ⟨(asked.1 _ right).2 S (completes_of_reads c _),
    fun T h => (question.1 T h).2 S (completes_of_reads c _),
    fun T h => question.2 T h S (completes_of_reads c _)⟩

/-- G12: a caller who isn't in, by what the reads give, is refused. -/
theorem not_in_is_refused (c : S.Completes m.store.answers.reads)
    (no : ¬ S.In (may r.question) r.asker) : serve may limit m r = none :=
  Option.eq_none_iff_forall_ne_some.2 fun _ h => no (one_snapshot h c).1

/-- G12 over stored writes: at a settled revision, a question is evaluated only
for a caller who may ask at that revision, and both are about it. -/
theorem settled_serve {h acked seen : Timeline.History}
    (reads : Timeline.Reads h acked seen m.latest)
    (settled : ∀ w, h w → w.rev ≤ m.latest → seen w)
    (c : (Timeline.snapshot seen m.latest).Completes m.store.answers.reads)
    (answered : serve may limit m r = some out) :
    (Timeline.snapshot h m.latest).In (may r.question) r.asker ∧
      (∀ T, out.result = .member T →
        (Timeline.snapshot h m.latest).In r.question.set r.question.subject) ∧
      (∀ T, out.result = .notMember T →
        (Timeline.snapshot h m.latest).Out r.question.set r.question.subject) :=
  Timeline.settled_reads reads settled ▸ one_snapshot answered c

/-- G11: the reply takes nothing from the record of names. This is so by
construction, since `serve` isn't given it. The event does take from it. -/
theorem reply_ignores_names (N : Names) (id number : Nat) :
    (event may limit { m with names := N } r id process number).reply =
      (event may limit m r id process number).reply := by
  unfold event
  rw [show serve may limit { m with names := N } r = serve may limit m r from rfl]
  split <;> rfl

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

section
variable {may : Question → Subjectset} {limit process : Nat} {t : List Action} {r : Request}
  {k : Nat} {result : Result}

/-- Every result a run returns is that of one of the evaluator's calls, so it
meets `Meets`, about any snapshot that completes the reads made. `recorded` says
whether this request's event was acknowledged. That event cites the call's
revision and grounds. -/
theorem returned_is_a_call (run : Run may limit process t) (mem : .returned k r result ∈ t) :
    ∃ m e recorded,
      serve may limit m r = some (evaluate m.store limit r.question m.latest) ∧
      e = event may limit m r e.id process k ∧ .attempt e ∈ t ∧
      (recorded = true ↔ .acked e ∈ t) ∧ (recorded = false → .gaveUp e ∈ t) ∧
      ∀ S completes, let c := call m.store limit r.question m.latest recorded S completes
        Calls c ∧ c.result = result ∧ e.revision = c.latest ∧ e.grounds = c.grounds := by
  obtain ⟨before, after, rfl⟩ := List.append_of_mem mem
  obtain ⟨e, sent, rfl, rfl, how⟩ := recorded_before_returned run
  obtain ⟨m, made⟩ := run.stopped.made sent
  have inAll : ∀ {a}, a ∈ before → a ∈ before ++ .returned e.number e.request result :: after :=
    List.mem_append_left _
  cases s : serve may limit m e.request with
  | none =>
    have refused : e.reply = .refused := by
      rw [made]
      simp [event, s]
    rcases how with ⟨_, reply⟩ | ⟨_, ⟨_, reply⟩, _⟩ <;> cases refused.symm.trans reply
  | some out =>
    obtain ⟨rfl, _⟩ := serve_eq_some s
    obtain ⟨reply, revision, grounds⟩ :
        e.reply = .answer (evaluate m.store limit e.request.question m.latest).result ∧
          e.revision = m.latest ∧
          e.grounds = (evaluate m.store limit e.request.question m.latest).grounds := by
      rw [made]
      simp [event, s]
    rcases how with ⟨acked, found⟩ | ⟨gaveUp, _, rfl⟩
    · cases reply.symm.trans found
      exact ⟨m, e, true, s, made, inAll sent, ⟨fun _ => inAll acked, fun _ => rfl⟩, nofun,
        fun S c => ⟨⟨_, _, _, _, _, S, c, rfl⟩, rfl, revision, grounds⟩⟩
    · exact ⟨m, e, false, s, made, inAll sent,
        ⟨nofun, fun acked => (run.not_both acked (inAll gaveUp)).elim⟩,
        fun _ => inAll gaveUp, fun S c => ⟨⟨_, _, _, _, _, S, c, rfl⟩, rfl, revision, grounds⟩⟩

end

end SungmaCheck.Service
