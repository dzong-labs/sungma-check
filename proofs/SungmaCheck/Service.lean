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
  /-- `R`, when one was read. -/
  revision : Option Nat
  grounds : FactList
  reasons : List Reason

/-- What one request finds. -/
structure Moment where
  reply : Read Nat
  /-- What reads at each revision give. -/
  store : Nat → Store
  names : Names

/-! ## The endpoint -/

/-- G4: `R`, chosen before anything is evaluated. -/
def chosen (m : Moment) (r : Request) : Choice :=
  choose r.question.floor m.reply

/-- With nothing to read at, an error before anything is evaluated, the check of whether the
caller is a reader included. -/
def unevaluated (retry : Bool) : Outcome := ⟨.error retry, [], [], false⟩

theorem any_append (St : Store) (first own : List Subjectset) :
    anyFailed St (first ++ own) = (anyFailed St first || anyFailed St own) ∧
      anyBad St (first ++ own) = (anyBad St first || anyBad St own) := by
  constructor <;>
  · simp only [anyFailed, anyBad, ruleReads, judgeReads, factReads, sources, List.flatMap_append,
      List.filter_append, List.any_append]
    ac_rfl

/-- A1: one check's two evaluations together, `first` of who may ask and `out` of
the question. The verdict and its grounds are the question's. -/
def combined (St : Store) (first out : Outcome) : Outcome :=
  ⟨match out.result with
    | .error again => .error (again || anyFailed St first.followed)
    | verdict => verdict,
    out.grounds, first.followed ++ out.followed, first.limited || out.limited⟩

theorem combined_verdict {St : Store} {first out : Outcome} {verdict : Result} {T : Nat}
    (is : verdict = .member T ∨ verdict = .notMember T) :
    (combined St first out).result = verdict ↔ out.result = verdict := by
  unfold combined
  cases out.result <;> rcases is with rfl | rfl <;> simp

theorem combined_retry {St : Store} {limit : Nat} {q : Question} {R : Nat} {first : Outcome}
    {again : Bool} (h : (combined St first (evaluate St limit q R)).result = .error again) :
    again = true ↔
      anyFailed St (combined St first (evaluate St limit q R)).followed = true ∨
        ¬ q.Accepts R := by
  simp only [combined] at h
  split at h
  next b is =>
    cases h
    change _ ↔ anyFailed St (first.followed ++ (evaluate St limit q R).followed) = true ∨ _
    rw [(any_append _ _ _).1, Bool.or_eq_true, Bool.or_eq_true,
      (says St limit q R _ (made_agrees _ _)).retry b is, or_comm, or_assoc]
  next no => exact (no _ h).elim

section
variable (reader : Question → Nat → Subjectset) (limit : Nat)

/-- G12: is the caller in the closure of `sungma.relation:N/r#reader`, a question
of its own at the same revision from the same store, with no floor. `p` is the
epoch of `N/r`, and `reader` says which subjectset that relation's readers are. -/
def readerCheck (m : Moment) (r : Request) (R p : Nat) : Outcome :=
  evaluate (m.store R) limit ⟨reader r.question p, r.asker, none⟩ R

/-- The evaluation of who may ask that lets the caller through at `R`, or why it
isn't let through: it was found not to be a reader, or that couldn't be settled,
and then each cause. -/
def admit (m : Moment) (r : Request) (R : Nat) : Except (List Reason) Outcome :=
  match (m.store R).rule r.question.set with
  | .ok (some (_, p)) =>
    let first := readerCheck reader limit m r R p
    match first.result with
    | .member _ => .ok first
    | .notMember _ => .error [.notReader]
    | .error _ => .error (reasons m.names (m.store R) ⟨reader r.question p, r.asker, none⟩ R first)
  | .ok none => .error [.notReader]
  | .failed => .error [.failedRead]
  | .bad => .error [.badData]

def checked (m : Moment) (r : Request) (R : Nat) (first : Outcome) : Outcome :=
  combined (m.store R) first (evaluate (m.store R) limit r.question R)

/-- The question's outcome, or `none` for a refusal. -/
def serve (m : Moment) (r : Request) : Option Outcome :=
  match chosen m r with
  | .read R =>
    match admit reader limit m r R with
    | .ok first => some (checked limit m r R first)
    | .error _ => none
  | why => some (unevaluated why.retry)

/-- The event of a request, a refused one included (G10). -/
def event (m : Moment) (r : Request) (id process number : Nat) : Event :=
  match chosen m r with
  | .read R =>
    match admit reader limit m r R with
    | .error because => ⟨id, process, number, r, .refused, some R, [], because⟩
    | .ok first =>
      let out := checked limit m r R first
      ⟨id, process, number, r, .answer out.result, some R, out.grounds,
        reasons m.names (m.store R) r.question R out⟩
  | .ahead latest => ⟨id, process, number, r, .answer (.error true), some latest, [], [.tokenAhead]⟩
  | .unreachable => ⟨id, process, number, r, .answer (.error true), none, [], [.failedRead]⟩
  | .badData => ⟨id, process, number, r, .answer (.error false), none, [], [.badData]⟩

/-- What an event holds whatever the request's outcome. -/
theorem event_fixed (m : Moment) (r : Request) (id process number : Nat) :
    (event reader limit m r id process number).id = id ∧
      (event reader limit m r id process number).number = number ∧
      (event reader limit m r id process number).request = r := by
  unfold event
  split
  · split <;> exact ⟨rfl, rfl, rfl⟩
  all_goals exact ⟨rfl, rfl, rfl⟩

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
variable (reader : Question → Nat → Subjectset) (limit process : Nat)

/-- What the process may do after `t`. -/
def Enabled (t : List Action) : Action → Prop
  | .attempt e => ∃ m r id, (∀ e' ∈ events t, e'.id ≠ id) ∧
      e = event reader limit m r id process (events t).length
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
  ∀ before a after, t = before ++ a :: after → Enabled reader limit process before a

end

/-- A4, for the run `t`: `kept`, what the event store holds later, has every event
it acknowledged, unchanged. -/
def Durable (t : List Action) (kept : Event → Prop) : Prop := ∀ e, .acked e ∈ t → kept e

/-! ## Proofs: runs -/

section
variable {reader : Question → Nat → Subjectset} {limit process : Nat} {t u : List Action} {a : Action}
  {e : Event} {r : Request} {k : Nat} {result : Result}

theorem run_nil : Run reader limit process [] := by
  intro before a after h
  simp at h

/-- The process can stop after any action. -/
theorem Run.stopped (run : Run reader limit process (t ++ u)) : Run reader limit process t :=
  fun before a after h => run before a (after ++ u) (by simp [h])

theorem Run.snoc (run : Run reader limit process t) (next : Enabled reader limit process t a) :
    Run reader limit process (t ++ [a]) := by
  intro before b after h
  rcases List.eq_nil_or_concat after with rfl | ⟨init, last, rfl⟩
  · obtain ⟨rfl, same⟩ := List.append_inj' h rfl
    cases same
    exact next
  · have h : t ++ [a] = (before ++ b :: init) ++ [last] := by simp [h]
    exact run before b init (List.append_inj' h rfl).1

theorem Run.enabled (run : Run reader limit process t) (mem : a ∈ t) :
    ∃ before after, t = before ++ a :: after ∧ Enabled reader limit process before a :=
  let ⟨before, after, h⟩ := List.append_of_mem mem
  ⟨before, after, h, run before a after h⟩

/-- An event acknowledged or given up on was sent before that. -/
theorem Run.sent (run : Run reader limit process t) (mem : .acked e ∈ t ∨ .gaveUp e ∈ t) :
    .attempt e ∈ t := by
  rcases mem with mem | mem <;> obtain ⟨before, after, h, enabled⟩ := run.enabled mem <;>
    exact h ▸ List.mem_append_left _ enabled.1

/-- No event is both acknowledged and given up on. -/
theorem Run.not_both (run : Run reader limit process t) (acked : .acked e ∈ t)
    (gaveUp : .gaveUp e ∈ t) : False := by
  obtain ⟨before, after, rfl, pending⟩ := run.enabled acked
  rcases List.mem_append.1 gaveUp with h | h
  · exact pending.2.2 h
  · obtain ⟨first, rest, rfl⟩ := List.append_of_mem ((List.mem_cons.1 h).resolve_left nofun)
    have := run (before ++ .acked e :: first) (.gaveUp e) rest (by simp)
    exact this.2.1 (by simp)

/-- An event sent is that of its request, at some moment. -/
theorem Run.made (run : Run reader limit process t) (mem : .attempt e ∈ t) :
    ∃ m, e = event reader limit m e.request e.id process e.number := by
  obtain ⟨_, _, _, m, r, id, _, made⟩ := run.enabled mem
  obtain ⟨own, number, request⟩ := made ▸ event_fixed reader limit m r id process _
  exact ⟨m, by rw [own, number, request]; exact made⟩

theorem mem_events : e ∈ events t ↔ .attempt e ∈ t := by
  simp only [events, List.mem_filterMap]
  constructor
  · rintro ⟨a, mem, h⟩
    cases a <;> cases h
    exact mem
  · exact fun mem => ⟨_, mem, rfl⟩

/-- Numbers count the attempts from zero, and no id is used twice. -/
theorem Run.numbered (run : Run reader limit process t) :
    (events t).map Event.number = List.range (events t).length ∧
      ((events t).map Event.id).Nodup := by
  suffices ∀ l : List Action, Run reader limit process l.reverse →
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
    (run : Run reader limit process (before ++ .returned k r result :: after)) :
    ∃ e, .attempt e ∈ before ∧ e.number = k ∧ e.request = r ∧
      (.acked e ∈ before ∧ e.reply = .answer result ∨
        .gaveUp e ∈ before ∧ (∃ found, e.reply = .answer found) ∧ result = .error true) :=
  let ⟨_, e, number, request, how⟩ := run before _ after rfl
  ⟨e, run.stopped.sent (how.imp And.left And.left), number, request, how⟩

/-- G10: before a verdict is returned, an event that agrees with it has been
acknowledged. -/
theorem verdict_has_an_event {before after : List Action} {R : Nat}
    (run : Run reader limit process (before ++ .returned k r result :: after))
    (verdict : result.AnswersAt R) :
    ∃ e, .acked e ∈ before ∧ e.number = k ∧ e.request = r ∧ e.reply = .answer result := by
  obtain ⟨e, _, number, request, how⟩ := recorded_before_returned run
  rcases how with ⟨acked, reply⟩ | ⟨_, _, error⟩
  · exact ⟨e, acked, number, request, reply⟩
  · rcases verdict with h | h <;> cases h.symm.trans error

/-- G10: a refusal is sent only after its own event was acknowledged, or after
recording failed. It is sent all the same. -/
theorem recorded_before_refused {before after : List Action}
    (run : Run reader limit process (before ++ .refused k r :: after)) :
    ∃ e, .attempt e ∈ before ∧ e.number = k ∧ e.request = r ∧ e.reply = .refused ∧
      (.acked e ∈ before ∨ .gaveUp e ∈ before) :=
  let ⟨_, e, number, request, reply, how⟩ := run before _ after rfl
  ⟨e, run.stopped.sent how, number, request, reply, how⟩

/-- G10 with A4: the event store holds that event. -/
theorem verdict_event_kept {before after : List Action} {R : Nat} {kept : Event → Prop}
    (run : Run reader limit process (before ++ .returned k r result :: after))
    (verdict : result.AnswersAt R)
    (a4 : Durable (before ++ .returned k r result :: after) kept) :
    ∃ e, kept e ∧ e.number = k ∧ e.request = r ∧ e.reply = .answer result :=
  let ⟨e, acked, number, request, reply⟩ := verdict_has_an_event run verdict
  ⟨e, a4 e (List.mem_append_left _ acked), number, request, reply⟩

/-- G10: one number belongs to one event. -/
theorem number_names_one_event {e₁ e₂ : Event} (run : Run reader limit process t)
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
theorem gap_is_unrecorded {kept : Event → Prop} (run : Run reader limit process t)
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

/-! ## The store at a view -/

/-- A1: what `St` gives of a read that succeeds is what the view at `R` holds: the
relation with its rewrite and epoch, or the facts whose span covers `R`, each
with the revision it was written at. -/
structure Reflects (St : Store) (h : Timeline.History) (R : Nat) : Prop where
  rule : ∀ n a, St.rule n = .ok a → ∀ x p, a = some (x, p) ↔
    ∃ v rels, Timeline.Holding h n.object.ns R v rels ∧ rels n.relation = some (x, p)
  facts : ∀ n l, St.facts n = .ok l → ∀ s w, (s, w) ∈ l ↔ Timeline.Spans h (n, s) w R

section
variable {St : Store} {h : Timeline.History} {R : Nat}

theorem Read.known_eq {α : Type} {x : Read α} {a : α} (k : x.known = some a) : x = .ok a := by
  cases x <;> cases k
  rfl

theorem Reflects.rule_known (reflects : Reflects St h R)
    (one : ∀ r ns a b, Timeline.Stored h r (.version ns a) →
      Timeline.Stored h r (.version ns b) → a = b)
    {n : Subjectset} {r : Option Rewrite} (known : St.answers.rule n = some r) :
    (Timeline.snapshot h R).rule n = r := by
  obtain ⟨a, read, rfl⟩ := Option.map_eq_some_iff.1 known
  have gives := reflects.rule n a (Read.known_eq read)
  cases a with
  | some y =>
    obtain ⟨v, rels, holds, k⟩ := (gives y.1 y.2).1 rfl
    rw [Timeline.rule_of_holding one holds, k]
  | none =>
    refine Option.eq_none_iff_forall_ne_some.2 fun x rule => ?_
    obtain ⟨v, rels, p, holds, k⟩ := Timeline.declares_of_rule rule
    cases (gives x p).2 ⟨v, rels, holds, k⟩

theorem Reflects.passes (reflects : Reflects St h R) {w : Nat} {r : Subjectset} {b : Bool}
    (known : St.passes w r = some b) :
    b = true ↔ ∃ p, Timeline.Recorded h R r p ∧ p ≤ w := by
  obtain ⟨a, read, rfl⟩ := Option.map_eq_some_iff.1 known
  have gives := reflects.rule r a (Read.known_eq read)
  constructor
  · intro passed
    cases a with
    | none => cases passed
    | some y =>
      obtain ⟨v, rels, holds, k⟩ := (gives y.1 y.2).1 rfl
      exact ⟨y.2, ⟨v, rels, y.1, holds, k⟩, of_decide_eq_true passed⟩
  · rintro ⟨p, ⟨v, rels, x, holds, k⟩, early⟩
    rw [(gives x p).2 ⟨v, rels, holds, k⟩]
    exact decide_eq_true early

/-- A fact the store's answers say counts is in the snapshot at `R`. -/
theorem Reflects.counts (reflects : Reflects St h R) {n : Subjectset} {s : Subject} {w : Nat}
    (spans : Timeline.Spans h (n, s) w R) (counts : St.counts n (s, w) = true) :
    (Timeline.snapshot h R).facts n s := by
  refine ⟨w, spans, fun r refers => ?_⟩
  have listed : r ∈ refersTo n s := by
    rcases refers with rfl | set
    · exact List.mem_cons_self
    · change s = .set r at set
      subst set
      exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
  have := List.all_eq_true.1 counts r listed
  exact (reflects.passes (beq_iff_eq.1 this)).1 rfl

/-- A fact in the snapshot at `R` isn't known to be orphaned. -/
theorem Reflects.mayCount (reflects : Reflects St h R) {n : Subjectset} {s : Subject} {w : Nat}
    (passes : Timeline.Passes h (n, s) w R) : St.mayCount n (s, w) = true := by
  refine List.all_eq_true.2 fun r listed => ?_
  have refers : Timeline.Fact.RefersTo (n, s) r := by
    rcases List.mem_cons.1 listed with rfl | listed
    · exact .inl rfl
    · cases s <;> simp [Subject.asSet] at listed
      exact .inr (by rw [listed])
  cases known : St.passes w r with
  | none => rfl
  | some b => rw [(reflects.passes known).2 (passes.2 r refers)]; rfl

/-- The view at `R` completes the judged answers, whichever reads failed. -/
theorem Reflects.completes (reflects : Reflects St h R)
    (one : ∀ r ns a b, Timeline.Stored h r (.version ns a) →
      Timeline.Stored h r (.version ns b) → a = b) :
    (Timeline.snapshot h R).Completes St.answers.reads := by
  refine ⟨fun n r known => reflects.rule_known one known, fun n f known s => ?_,
    fun n m counted none_ => ?_⟩
  · obtain ⟨l, listed, rfl⟩ := Option.map_eq_some_iff.1 known
    obtain ⟨stored, read, rfl⟩ := Option.map_eq_some_iff.1 listed
    have gives := reflects.facts n stored (Read.known_eq read)
    constructor
    · rintro ⟨w, passes⟩
      exact List.mem_map.2 ⟨(s, w),
        List.mem_filter.2 ⟨(gives s w).2 passes.1, reflects.mayCount passes⟩, rfl⟩
    · intro mem judged
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 mem
      have may : (stored.filter (St.mayCount n)).any (·.1 == g.1) = true :=
        List.any_eq_true.2 ⟨g, hg, beq_self_eq_true _⟩
      have counted : stored.any (fun f => f.1 == g.1 && St.counts n f) = true := by
        refine Classical.not_not.1 fun no => judged ?_
        simp only [Store.answers, Answers.reads, read, Option.getD_some, may, Bool.true_and,
          Bool.not_eq_true']
        exact Bool.eq_false_iff.2 no
      obtain ⟨f, hf, counts⟩ := List.any_eq_true.1 counted
      obtain ⟨is, counts⟩ := Bool.and_eq_true_iff.1 counts
      rw [← eq_of_beq is]
      exact reflects.counts ((gives f.1 f.2).1 hf) counts
  · cases none_ ▸ Timeline.subject_live counted.2

/-- When every read succeeds, the judged facts are exactly `facts` of the
snapshot at `R`, with nothing left unjudged. -/
theorem Reflects.judged (reflects : Reflects St h R)
    (one : ∀ r ns a b, Timeline.Stored h r (.version ns a) →
      Timeline.Stored h r (.version ns b) → a = b)
    (rules : ∀ n, ∃ a, St.rule n = .ok a) (facts : ∀ n, ∃ l, St.facts n = .ok l) :
    St.answers.reads = .of (Timeline.snapshot h R) := by
  have known : ∀ w r, ∃ b, St.passes w r = some b := by
    intro w r
    obtain ⟨a, read⟩ := rules r
    exact Option.isSome_iff_exists.1 (by simp [Store.passes, read, Read.known])
  have same : ∀ n f, St.mayCount n f = St.counts n f := by
    intro n f
    unfold Store.mayCount Store.counts
    congr 1
    funext r
    obtain ⟨b, k⟩ := known f.2 r
    rw [k]
    cases b <;> rfl
  have judged : ∀ n s, St.answers.unjudged n s = false := by
    intro n s
    simp only [Store.answers, show St.mayCount n = St.counts n from funext (same n),
      List.any_filter, Bool.and_comm, Bool.and_not_self]
  unfold Answers.reads Reads.of
  congr 1
  · funext n
    obtain ⟨a, read⟩ := rules n
    have rule : St.answers.rule n = some (a.map Prod.fst) := by
      simp [Store.answers, read, Read.known]
    rw [rule, reflects.rule_known one rule]
  · funext n
    obtain ⟨stored, read⟩ := facts n
    have gives := reflects.facts n stored read
    have listed : St.answers.facts n = some ((stored.filter (St.mayCount n)).map Prod.fst) := by
      simp [Store.answers, read, Read.known]
    simp only [listed, Option.map_some]
    congr 1
    funext s
    refine propext ⟨fun mem => ?_, fun ⟨w, passes⟩ => ?_⟩
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 mem
      obtain ⟨hg, may⟩ := List.mem_filter.1 hg
      exact reflects.counts ((gives g.1 g.2).1 hg) (same n g ▸ may)
    · exact List.mem_map.2 ⟨(s, w),
        List.mem_filter.2 ⟨(gives s w).2 passes.1, reflects.mayCount passes⟩, rfl⟩
  · funext n s
    simp [judged]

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
variable {reader : Question → Nat → Subjectset} {limit process : Nat} {m : Moment} {r : Request}
  {out : Outcome} {R : Nat} {S : Snapshot}

/-- G12: a caller let through is a member of the readers of the relation live at
`R`. -/
theorem let_through {first : Outcome} (h : admit reader limit m r R = .ok first) :
    ∃ x p, (m.store R).rule r.question.set = .ok (some (x, p)) ∧
      first = readerCheck reader limit m r R p ∧ first.result = .member R := by
  unfold admit at h
  split at h
  next x p live =>
    dsimp only at h
    split at h
    next T member =>
      cases h
      have := (says (m.store R) limit _ R _ (made_agrees _ _)).member T member
      exact ⟨x, p, live, rfl, this.1 ▸ member⟩
    next => cases h
    next => cases h
  next => cases h
  next => cases h
  next => cases h

/-- G12: the question is evaluated only for a reader, at the same revision from
the same store. -/
theorem serve_at (at_ : chosen m r = .read R) (h : serve reader limit m r = some out) :
    ∃ first, admit reader limit m r R = .ok first ∧ out = checked limit m r R first := by
  simp only [serve, at_] at h
  split at h
  next first through => exact ⟨first, through, (Option.some.inj h).symm⟩
  next => cases h

/-- G4, G14: with nothing to read at, the error is given before anything is evaluated, and says
not to retry only of a latest that read as bad data. -/
theorem no_revision_evaluates_nothing (none_ : ∀ R, chosen m r ≠ .read R) :
    serve reader limit m r = some (unevaluated (chosen m r).retry) := by
  unfold serve
  cases at_ : chosen m r with
  | read R => exact (none_ R at_).elim
  | _ => rfl

/-- G10: a refusal's event is of a caller not let through at a chosen `R`, and
says why. -/
theorem refused_event {id number : Nat}
    (h : (event reader limit m r id process number).reply = .refused) :
    ∃ R, chosen m r = .read R ∧ serve reader limit m r = none ∧
      admit reader limit m r R =
        .error (event reader limit m r id process number).reasons := by
  unfold event at h ⊢
  split at h
  next R at_ =>
    split at h
    next because why => exact ⟨R, at_, by simp [serve, at_, why], by simp [why]⟩
    next => cases h
  all_goals cases h

/-- G4: a served verdict is at the chosen `R`, which is at or after the floor. -/
theorem served_verdict_revision (h : serve reader limit m r = some out) {T : Nat}
    (verdict : out.result.AnswersAt T) : chosen m r = .read T ∧ r.question.Accepts T := by
  cases at_ : chosen m r with
  | read R =>
    obtain ⟨_, _, rfl⟩ := serve_at at_ h
    have sound := says (m.store R) limit r.question R _ (made_agrees _ _)
    replace verdict : (evaluate (m.store R) limit r.question R).result.AnswersAt T :=
      verdict.imp (combined_verdict (.inl rfl)).1 (combined_verdict (.inr rfl)).1
    rcases verdict with v | v
    · obtain ⟨rfl, accepts, _⟩ := sound.member T v
      exact ⟨rfl, accepts⟩
    · obtain ⟨rfl, accepts, _⟩ := sound.notMember T v
      exact ⟨rfl, accepts⟩
  | _ =>
    simp only [serve, at_] at h
    cases h
    rcases verdict with v | v <;> cases v

/-- G4: a served verdict is at what reading the latest gave. -/
theorem served_verdict_at_latest (h : serve reader limit m r = some out) {T : Nat}
    (verdict : out.result.AnswersAt T) : m.reply = .ok T :=
  chosen_latest (served_verdict_revision h verdict).1

/-- G12: the caller is a reader and the verdict holds in one snapshot, any that
agrees with what the store's reads at `R` give. A1 makes the view at `R` one. -/
theorem one_snapshot (at_ : chosen m r = .read R) (h : serve reader limit m r = some out)
    (c : S.Completes (m.store R).answers.reads) :
    (∃ x p, (m.store R).rule r.question.set = .ok (some (x, p)) ∧
        S.In (reader r.question p) r.asker) ∧
      (∀ T, out.result = .member T → S.In r.question.set r.question.subject) ∧
      (∀ T, out.result = .notMember T → S.Out r.question.set r.question.subject) := by
  obtain ⟨_, through, rfl⟩ := serve_at at_ h
  obtain ⟨x, p, live, rfl, member⟩ := let_through through
  have asked := verdicts_from_reads_made (m.store R) limit ⟨reader r.question p, r.asker, none⟩ R
  have question := verdicts_from_reads_made (m.store R) limit r.question R
  exact ⟨⟨x, p, live, (asked.1 _ member).2 S (completes_of_reads c _)⟩,
    fun T h => (question.1 T ((combined_verdict (.inl rfl)).1 h)).2 S (completes_of_reads c _),
    fun T h => question.2 T ((combined_verdict (.inr rfl)).1 h) S (completes_of_reads c _)⟩

/-- G12: a caller that isn't a reader, by what the reads give, is refused. -/
theorem not_a_reader_is_refused (at_ : chosen m r = .read R)
    (c : S.Completes (m.store R).answers.reads)
    (no : ∀ x p, (m.store R).rule r.question.set = .ok (some (x, p)) →
      ¬ S.In (reader r.question p) r.asker) :
    serve reader limit m r = none :=
  Option.eq_none_iff_forall_ne_some.2 fun _ h =>
    let ⟨x, p, live, isIn⟩ := (one_snapshot at_ h c).1
    no x p live isIn

/-- G12: when no relation of the name is live at `R`, or that can't be read,
nobody is let through. -/
theorem refused_unless_live (at_ : chosen m r = .read R)
    (no : ∀ x p, (m.store R).rule r.question.set ≠ .ok (some (x, p))) :
    serve reader limit m r = none :=
  Option.eq_none_iff_forall_ne_some.2 fun _ h =>
    let ⟨_, through, _⟩ := serve_at at_ h
    let ⟨x, p, live, _⟩ := let_through through
    no x p live

/-- G12: the readers of a retired relation aren't readers of a later one of the
same name. `p` is the retired relation's epoch and `k` the live one's. The two
have different reader subjectsets, and every fact is written for the retired
one's. -/
theorem retired_readers_are_refused {p k : Nat} {x : Rewrite} (at_ : chosen m r = .read R)
    (c : S.Completes (m.store R).answers.reads)
    (live : (m.store R).rule r.question.set = .ok (some (x, k)))
    (apart : reader r.question p ≠ reader r.question k)
    (only : ∀ n s, S.facts n s → n = reader r.question p)
    (this : ∀ e, S.rule (reader r.question k) = some e → e = .this) :
    serve reader limit m r = none := by
  refine not_a_reader_is_refused at_ c fun _ k' live' => ?_
  obtain rfl : k = k' := by
    rw [live] at live'
    exact (Prod.mk.inj (Option.some.inj (Read.ok.inj live'))).2
  exact not_in_of_this this fun u f => (apart (only _ _ f).symm).elim

/-- G12: somebody who stopped being a reader in a write acknowledged before the
check started, at revision `v`, and has not been one again up to `R`, is refused,
whatever floor the caller sends. It can be by any change: a retired fact, a
rewrite, a retired namespace or relation. Rests on A1 and A5. -/
theorem former_reader_is_refused {acked : Acks} {start v t : Nat} {h : Timeline.History}
    (a5 : ∀ l, m.reply = .ok l → ∃ q, start ≤ q ∧ Covers acked l q)
    (at_ : chosen m r = .read R) (a1 : (Timeline.snapshot h R).Completes (m.store R).answers.reads)
    (ack : acked v t) (before : t < start)
    (gone : ∀ x p, (m.store R).rule r.question.set = .ok (some (x, p)) →
      ∀ R', v ≤ R' → R' ≤ R → ¬ (Timeline.snapshot h R').In (reader r.question p) r.asker) :
    serve reader limit m r = none :=
  not_a_reader_is_refused at_ a1 fun x p live =>
    gone x p live R (takes_in_all_before_start a5 at_ ack before) (Nat.le_refl _)

/-- Of a fact retired by such a write, and not added again up to `R`: the check
doesn't read it. Rests on A5. -/
theorem retired_fact_is_not_read {acked : Acks} {start t : Nat}
    {h : Timeline.History} {x : Timeline.Write} {b : Timeline.Fact}
    (a5 : ∀ l, m.reply = .ok l → ∃ q, start ≤ q ∧ Covers acked l q)
    (at_ : chosen m r = .read R) (stored : h x) (ack : acked x.rev t) (before : t < start)
    (retired : .retire b ∈ x.changes)
    (again : ∀ v, x.rev < v → v ≤ R → ¬ Timeline.Stored h v (.add b)) :
    ¬ (Timeline.snapshot h R).facts b.1 b.2 :=
  Timeline.retirement_holds stored (takes_in_all_before_start a5 at_ ack before) retired again

/-- G11: the reply takes nothing from the record of names. This is so by
construction: the names reach only the reasons, which are the event's. -/
theorem reply_ignores_names (N : Names) (id number : Nat) :
    (event reader limit { m with names := N } r id process number).reply =
      (event reader limit m r id process number).reply := by
  have same : ∀ R, (admit reader limit { m with names := N } r R).toOption =
      (admit reader limit m r R).toOption := by
    intro R
    unfold admit
    dsimp only
    split
    · rw [show readerCheck reader limit { m with names := N } r R =
          readerCheck reader limit m r R from rfl]
      funext
      split <;> rfl
    all_goals rfl
  unfold event
  rw [show chosen { m with names := N } r = chosen m r from rfl]
  split
  next R _ =>
    specialize same R
    cases a : admit reader limit { m with names := N } r R <;>
      cases b : admit reader limit m r R <;> simp [a, b, Except.toOption] at same ⊢
    subst same
    rfl
  all_goals rfl

theorem error_reasons {N : Names} {St : Store} {q : Question} {R : Nat} {out : Outcome}
    {again : Bool} (h : out.result = .error again) :
    (.failedRead ∈ reasons N St q R out ↔ anyFailed St out.followed = true) ∧
      (.badData ∈ reasons N St q R out ↔ anyBad St out.followed = true) ∧
      (.tokenAhead ∈ reasons N St q R out ↔ ahead q R = true) := by
  have listed : ∀ failed bad late limited : Bool,
      let l := causeList failed bad late limited
      let held := if l.isEmpty then [.contradictory] else l
      (.failedRead ∈ held ↔ failed = true) ∧ (.badData ∈ held ↔ bad = true) ∧
        (.tokenAhead ∈ held ↔ late = true) := by decide
  simp only [reasons, h, causes]
  exact listed _ _ _ _

theorem contradictory_causes {N : Names} {St : Store} {q : Question} {R : Nat} {out : Outcome}
    (h : .contradictory ∈ reasons N St q R out) :
    (∃ again, out.result = .error again) ∧ anyFailed St out.followed = false ∧
      anyBad St out.followed = false ∧ ahead q R = false ∧ out.limited = false := by
  unfold reasons at h
  split at h
  next again error =>
    split at h
    next empty =>
      simp only [List.isEmpty_iff, causes, causeList, List.append_eq_nil_iff] at empty
      obtain ⟨⟨⟨failed, bad⟩, late⟩, limited⟩ := empty
      exact ⟨⟨again, error⟩, by simpa using failed, by simpa using bad, by simpa using late,
        by simpa using limited⟩
    next => simp [causes, causeList] at h
  next => split at h <;> simp at h

/-- An event says `contradictory` only of a subject that is, in every snapshot
that agrees with the reads made. -/
theorem contradictory_reason {N : Names} {St : Store} {q : Question} {R : Nat}
    (h : .contradictory ∈ reasons N St q R (evaluate St limit q R))
    (c : S.Completes (made St (evaluate St limit q R).followed)) :
    S.Contradictory q.set q.subject :=
  let ⟨⟨_, error⟩, failed, bad, late, limited⟩ := contradictory_causes h
  contradictory_of_error error failed bad ((accepts_iff q R).2 (Bool.eq_false_iff.1 late)) limited c

theorem let_through_event {id number : Nat} {first : Outcome} (at_ : chosen m r = .read R)
    (through : admit reader limit m r R = .ok first) :
    let e := event reader limit m r id process number
    e.reply = .answer (checked limit m r R first).result ∧ e.revision = some R ∧
      e.grounds = (evaluate (m.store R) limit r.question R).grounds ∧
      e.reasons = reasons m.names (m.store R) r.question R (checked limit m r R first) := by
  simp [event, at_, through, checked, combined]

/-- G14: the event of an error holds a failed read, or bad data, exactly when
either evaluation met one. -/
theorem error_holds_both_evaluations {first : Outcome} {again : Bool}
    (h : (checked limit m r R first).result = .error again) :
    let held := reasons m.names (m.store R) r.question R (checked limit m r R first)
    let own := (evaluate (m.store R) limit r.question R).followed
    (.failedRead ∈ held ↔
        anyFailed (m.store R) first.followed = true ∨ anyFailed (m.store R) own = true) ∧
      (.badData ∈ held ↔
        anyBad (m.store R) first.followed = true ∨ anyBad (m.store R) own = true) := by
  intro held own
  have holds := error_reasons (N := m.names) (St := m.store R) (q := r.question) (R := R) h
  rw [← Bool.or_eq_true, ← Bool.or_eq_true, ← (any_append _ _ _).1, ← (any_append _ _ _).2]
  exact ⟨holds.1, holds.2.1⟩

/-- G14: the event of an error a caller let through gets holds what its retry
flag was taken from. -/
theorem checked_retry_by_reasons {first : Outcome} {again : Bool}
    (h : (checked limit m r R first).result = .error again) :
    let held := reasons m.names (m.store R) r.question R (checked limit m r R first)
    again = true ↔ .failedRead ∈ held ∨ .tokenAhead ∈ held := by
  intro held
  have holds := error_reasons (N := m.names) (St := m.store R) (q := r.question) (R := R) h
  rw [combined_retry h, holds.1, holds.2.2, accepts_iff, Classical.not_not]
  rfl

/-- An event of a caller let through says `contradictory` only of a subject that
is, in every snapshot that agrees with the question's reads. -/
theorem checked_contradictory_reason {first : Outcome}
    (h : .contradictory ∈
      reasons m.names (m.store R) r.question R (checked limit m r R first))
    (c : S.Completes (made (m.store R) (evaluate (m.store R) limit r.question R).followed)) :
    S.Contradictory r.question.set r.question.subject := by
  obtain ⟨⟨_, error⟩, failed, bad, late, limited⟩ := contradictory_causes h
  change anyFailed _ (first.followed ++ _) = false at failed
  change anyBad _ (first.followed ++ _) = false at bad
  rw [(any_append _ _ _).1, Bool.or_eq_false_iff] at failed
  rw [(any_append _ _ _).2, Bool.or_eq_false_iff] at bad
  simp only [checked, combined, Bool.or_eq_false_iff] at error limited
  split at error
  next _ is =>
    exact contradictory_of_error is failed.2 bad.2
      ((accepts_iff _ R).2 (Bool.eq_false_iff.1 late)) limited.2 c
  next no => exact (no _ error).elim

end

/-! ## The calls the piece makes -/

/-- The call made when there is nothing to read at. `why` is what choosing gave. -/
def unevaluatedCall (q : Question) (why : Choice) (recorded : Bool) (S : Snapshot) : Call where
  question := q
  revision := match why with
    | .read R => some R
    | .ahead latest => some latest
    | _ => none
  reads := S
  got := .of S
  completes := S.completes_of
  judged n _ _ _ _ unknown := by
    rcases unknown with h | ⟨_, _, h⟩ <;> cases h
  failedRead := why = .unreachable
  badData := why = .badData
  unknown _ _ := rfl
  unread none_ := by
    cases why with
    | unreachable => exact .inl rfl
    | badData => exact .inr rfl
    | _ => cases none_
  limited := False
  recorded := recorded = true
  result := if recorded then .error why.retry else .error true
  grounds := []

/-- The call of a check that lets the caller through: the evaluator's of the
question, with what the evaluation of `asked`, who may ask, met as well. -/
def checkedCall (St : Store) (limit : Nat) (asked q : Question) (R : Nat) (recorded : Bool)
    (S : Snapshot) (completes : S.Completes (made St (evaluate St limit q R).followed)) : Call :=
  let own := Evaluator.call St limit q R recorded S completes
  let out := combined St (evaluate St limit asked R) (evaluate St limit q R)
  { own with
    unread := fun none_ => (nomatch none_)
    failedRead := anyFailed St out.followed = true
    badData := anyBad St out.followed = true
    unknown := fun failed bad => own.unknown
      (fun h => failed ((any_append _ _ _).1.trans (Bool.or_eq_true _ _ ▸ .inr h)))
      (fun h => bad ((any_append _ _ _).2.trans (Bool.or_eq_true _ _ ▸ .inr h)))
    limited := out.limited = true
    result := if recorded then out.result else .error true }

def CheckedCalls (c : Call) : Prop :=
  ∃ St limit asked q R recorded S completes, (evaluate St limit asked R).result = .member R ∧
    c = checkedCall St limit asked q R recorded S completes

/-- Every call the piece can make: those that let the caller through, and those
with nothing to read at. -/
def Calls (c : Call) : Prop :=
  CheckedCalls c ∨ ∃ q reply recorded S, (∀ R, choose q.floor reply ≠ .read R) ∧
    c = unevaluatedCall q (choose q.floor reply) recorded S

/-- G1, G2, G3, G4, G6, G9 and G14 on the calls that let the caller through. -/
theorem checked_meets : Meets CheckedCalls := by
  have facts : ∀ c, CheckedCalls c →
      (∀ T, c.result = .member T → (c.revision = some T ∧ c.question.Accepts T) ∧ ¬ c.limited ∧
        c.recorded ∧ c.got.DecidedIn c.question.set c.question.subject ∧ c.Cites) ∧
      (∀ T, c.result = .notMember T → (c.revision = some T ∧ c.question.Accepts T) ∧
        ¬ c.limited ∧ c.recorded ∧ c.got.DecidedOut c.question.set c.question.subject) := by
    rintro _ ⟨St, limit, asked, q, R, recorded, S, completes, through, rfl⟩
    have sound := says St limit q R (got St (evaluate St limit q R).followed S) (got_agrees _ _ _)
    have first := ((says St limit asked R _ (made_agrees _ _)).member R through).2.2.1
    have within : (evaluate St limit q R).limited = false →
        ¬ (checkedCall St limit asked q R recorded S completes).limited := by
      intro own
      simp [checkedCall, combined, first, own]
    refine ⟨fun T h => ?_, fun T h => ?_⟩
    · obtain ⟨rec, h⟩ := verdict_recorded (.inl rfl) h
      obtain ⟨rfl, accepts, limit, isIn, cites⟩ :=
        sound.member T ((combined_verdict (.inl rfl)).1 h)
      exact ⟨⟨rfl, accepts⟩, within limit, rec, isIn, cites⟩
    · obtain ⟨rec, h⟩ := verdict_recorded (.inr rfl) h
      obtain ⟨rfl, accepts, limit, isOut⟩ := sound.notMember T ((combined_verdict (.inr rfl)).1 h)
      exact ⟨⟨rfl, accepts⟩, within limit, rec, isOut⟩
  obtain ⟨g1, g2, g3, g4, g6⟩ := meets_of_verdicts facts
  refine ⟨g1, g2, g3, g4, g6, ?_, ?_⟩
  · rintro _ ⟨St, limit, asked, q, R, recorded, S, completes, through, rfl⟩ T decides at_ accepts
      unlimited rec
    cases at_
    have sound := says St limit q R (got St (evaluate St limit q R).followed S) (got_agrees _ _ _)
    change recorded = true at rec
    subst rec
    exact (sound.decides decides accepts
      (Bool.eq_false_iff.2 fun own => unlimited (by simp [checkedCall, combined, own]))).imp
      (combined_verdict (.inl rfl)).2 (combined_verdict (.inr rfl)).2
  · rintro _ ⟨St, limit, asked, q, R, recorded, S, completes, through, rfl⟩ again h
    rw [Call.ahead_iff (R := R) rfl]
    cases recorded with
    | false =>
      cases h
      exact ⟨fun _ => .inr (.inr Bool.false_ne_true), fun _ => rfl⟩
    | true =>
      refine (combined_retry h).trans ⟨fun x => x.imp id .inl, fun x => ?_⟩
      rcases x with x | x | x
      · exact .inl x
      · exact .inr x
      · exact (x rfl).elim

theorem unevaluated_event {reader : Question → Nat → Subjectset} {limit process id number : Nat}
    {m : Moment} {r : Request} (none_ : ∀ R, chosen m r ≠ .read R) :
    let e := event reader limit m r id process number
    e.reply = .answer (.error (chosen m r).retry) ∧ e.grounds = [] ∧
      ∀ q recorded S, (unevaluatedCall q (chosen m r) recorded S).revision = e.revision := by
  unfold event
  cases at_ : chosen m r with
  | read R => exact (none_ R at_).elim
  | _ => exact ⟨rfl, rfl, fun _ _ _ => rfl⟩

/-- The piece's calls meet G1, G2, G3, G4, G6, G9 and G14. -/
theorem meets : Meets Calls := by
  have through := checked_meets
  have no : ∀ q reply rec S R,
      ¬ (unevaluatedCall q (choose q.floor reply) rec S).result.AnswersAt R := by
    intro q reply rec S R h
    cases rec <;> rcases h with h | h <;> cases h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro c (hc | ⟨q, reply, rec, S, none_, rfl⟩) R h
    · exact through.sound c hc R h
    · exact (no _ _ _ _ R (.inl h)).elim
  · rintro c (hc | ⟨q, reply, rec, S, none_, rfl⟩) R h
    · exact through.complete c hc R h
    · exact (no _ _ _ _ R (.inr h)).elim
  · rintro c (hc | ⟨q, reply, rec, S, none_, rfl⟩) R h
    · exact through.grounded c hc R h
    · exact (no _ _ _ _ R (.inl h)).elim
  · rintro c (hc | ⟨q, reply, rec, S, none_, rfl⟩) R h
    · exact through.latest c hc R h
    · exact (no _ _ _ _ R h).elim
  · rintro c (hc | ⟨q, reply, rec, S, none_, rfl⟩)
    · exact through.noGuesses c hc
    · exact ⟨fun R h => (no _ _ _ _ R (.inl h)).elim, fun R h => (no _ _ _ _ R (.inr h)).elim,
        fun R h => (no _ _ _ _ R h).elim⟩
  · rintro c (hc | ⟨q, reply, rec, S, none_, rfl⟩) R decides at_ accepts
    · exact through.decides c hc R decides at_ accepts
    · cases why : choose q.floor reply with
      | read T => exact (none_ T why).elim
      | ahead latest =>
        obtain ⟨_, z, floor, behind⟩ := ahead_latest why
        rw [why] at at_
        cases at_
        exact (Nat.not_le_of_lt behind (accepts z floor)).elim
      | _ =>
        rw [why] at at_
        cases at_
  · rintro c (hc | ⟨q, reply, rec, S, none_, rfl⟩) again h
    · exact through.saysWhenToRetry c hc again h
    · cases why : choose q.floor reply with
      | read T => exact (none_ T why).elim
      | ahead latest =>
        obtain ⟨_, z, floor, behind⟩ := ahead_latest why
        have late : (unevaluatedCall q (.ahead latest) rec S).Ahead :=
          ⟨latest, rfl, fun accepts => Nat.not_le_of_lt behind (accepts z floor)⟩
        rw [why] at h
        cases rec <;> cases h <;> exact ⟨fun _ => .inr (.inl late), fun _ => rfl⟩
      | unreachable =>
        rw [why] at h
        cases rec <;> cases h <;> exact ⟨fun _ => .inl rfl, fun _ => rfl⟩
      | badData =>
        rw [why] at h
        have ahead : ¬ (unevaluatedCall q .badData rec S).Ahead := fun ⟨_, at_, _⟩ => (nomatch at_)
        cases rec with
        | false =>
          cases h
          exact ⟨fun _ => .inr (.inr Bool.false_ne_true), fun _ => rfl⟩
        | true =>
          cases h
          refine ⟨fun x => (nomatch x), fun x => ?_⟩
          rcases x with x | x | x
          · cases x
          · exact (ahead x).elim
          · exact (x rfl).elim

section
variable {reader : Question → Nat → Subjectset} {limit process : Nat} {t : List Action}
  {r : Request} {k : Nat} {result : Result}

/-- Every result a run returns is that of one of the piece's calls, so it meets
`Meets`, about any snapshot that completes the reads made. `recorded` says whether
this request's event was acknowledged. That event holds the call's revision and
grounds. -/
theorem returned_is_a_call (run : Run reader limit process t) (mem : .returned k r result ∈ t) :
    ∃ m e recorded,
      (∃ out, serve reader limit m r = some out) ∧
      e = event reader limit m r e.id process k ∧ .attempt e ∈ t ∧
      (recorded = true ↔ .acked e ∈ t) ∧ (recorded = false → .gaveUp e ∈ t) ∧
      ∀ S : Snapshot, (∀ R, chosen m r = .read R →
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
  cases at_ : chosen m e.request with
  | read R =>
    cases s : serve reader limit m e.request with
    | none =>
      have refused : e.reply = .refused := by
        cases why : admit reader limit m e.request R with
        | ok first => simp [serve, at_, why] at s
        | error because =>
          rw [made_]
          simp [event, at_, why]
      cases refused.symm.trans reply
    | some out =>
      obtain ⟨first, through, rfl⟩ := serve_at at_ s
      have held := let_through_event (process := process) (id := e.id) (number := e.number) at_
        through
      simp only [← made_] at held
      obtain ⟨own, revision, grounds, _⟩ := held
      cases own.symm.trans reply
      refine ⟨m, e, recorded, ⟨_, s⟩, made_, inAll sent, iff, lost, fun S c => ?_⟩
      obtain ⟨x, p, live, rfl, member⟩ := let_through through
      exact ⟨checkedCall (m.store R) limit ⟨reader e.request.question p, e.request.asker, none⟩
          e.request.question R recorded S (c R at_),
        .inl ⟨_, _, _, _, _, _, S, _, member, rfl⟩, rfl, rfl, rfl, rfl, revision.symm,
        grounds.symm⟩
  | _ =>
    have none_ : ∀ R, chosen m e.request ≠ .read R := by simp [at_]
    have fixed := unevaluated_event (reader := reader) (limit := limit) (process := process)
      (id := e.id) (number := e.number) none_
    simp only [← made_] at fixed
    obtain ⟨own, grounds, revision⟩ := fixed
    cases own.symm.trans reply
    refine ⟨m, e, recorded, ⟨_, no_revision_evaluates_nothing none_⟩, made_, inAll sent, iff, lost,
      fun S _ => ⟨unevaluatedCall e.request.question (chosen m e.request) recorded S,
        .inr ⟨e.request.question, m.reply, recorded, S, none_, rfl⟩, rfl,
        rfl, rfl, rfl, revision _ _ _, grounds.symm⟩⟩

end

end SungmaCheck.Service
