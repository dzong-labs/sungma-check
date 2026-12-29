import SungmaCheck.Evaluator
import SungmaCheck.Revision
import SungmaCheck.Timeline

/-!
# Around the evaluator

The piece of `docs/check-assume-guarantee.md` around the evaluator. It chooses `R`,
evaluates the question at it and records the event before it returns the result.
One process makes many checks, whose steps may interleave, and may stop after any
step. A run is what it did, in order.
-/

namespace SungmaCheck.Library

open Guarantees Evaluator Revision Snapshot

/-- One call to the library: a question, and who makes it. -/
structure Check where
  caller : Subject
  question : Question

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
  /-- Who made the check, and its question. -/
  check : Check
  result : Result
  /-- `R`, when one was read. -/
  revision : Option Nat
  grounds : FactList
  reasons : List Reason

/-- What one check finds. -/
structure Moment where
  reply : Read Nat
  /-- What reads at each revision give. -/
  store : Nat → Store
  names : Names

/-! ## A check -/

/-- G4: `R`, chosen before anything is evaluated. -/
def chosen (m : Moment) (c : Check) : Choice :=
  choose c.question.floor m.reply

section
variable (limit : Nat)

/-- What a check finds. With nothing to read at, it is an error before anything is
evaluated. -/
def evaluation (m : Moment) (c : Check) : Outcome :=
  match chosen m c with
  | .read R => evaluate (m.store R) limit c.question R
  | why => ⟨.error why.retry, [], [], false⟩

/-- The event of a check (G10). -/
def event (m : Moment) (c : Check) (id process number : Nat) : Event :=
  let out := evaluation limit m c
  ⟨id, process, number, c, out.result, (chosen m c).revision, out.grounds,
    match chosen m c with
    | .read R => reasons m.names (m.store R) c.question R out
    | .ahead _ => [.tokenAhead]
    | .unreachable => [.failedRead]
    | .badData => [.badData]⟩

/-- What an event holds whatever the check finds. -/
theorem event_fixed (m : Moment) (c : Check) (id process number : Nat) :
    (event limit m c id process number).id = id ∧
      (event limit m c id process number).number = number ∧
      (event limit m c id process number).check = c :=
  ⟨rfl, rfl, rfl⟩

theorem event_check {limit : Nat} {m : Moment} {c : Check} {id process number : Nat} {e : Event}
    (made_ : e = event limit m c id process number) : e.check = c :=
  made_ ▸ rfl

end

/-! ## Runs -/

/-- One thing a process did. `E` is what it records and `A` what it sends back. -/
inductive Action (E A : Type) where
  /-- An event, with the next number, is sent to the event store. -/
  | attempt (e : E)
  | acked (e : E)
  /-- Recording failed, or Check gave up. The event may be stored all the same. -/
  | gaveUp (e : E)
  | reply (a : A)

/-- What a kind of process may record and send back. -/
structure Process (E A : Type) where
  id : E → Nat
  number : E → Nat
  /-- The events it may send after `t`, their ids and numbers aside. -/
  makes : List (Action E A) → E → Prop
  replies : List (Action E A) → A → Prop

variable {E A : Type}

/-- The event an action sends to the event store, if it does. -/
def Action.attempted : Action E A → Option E
  | .attempt e => some e
  | _ => none

/-- The events the process tried to record, in order. -/
def events (t : List (Action E A)) : List E := t.filterMap Action.attempted

/-- `e` was sent, and neither acknowledged nor given up on. -/
def Pending (t : List (Action E A)) (e : E) : Prop :=
  .attempt e ∈ t ∧ .acked e ∉ t ∧ .gaveUp e ∉ t

/-- What the process may do after `t`. -/
def Process.Enabled (P : Process E A) (t : List (Action E A)) : Action E A → Prop
  | .attempt e => P.makes t e ∧ P.number e = (events t).length ∧ ∀ e' ∈ events t, P.id e' ≠ P.id e
  | .acked e => Pending t e
  | .gaveUp e => Pending t e
  | .reply a => P.replies t a

/-- Each action was enabled by those before it. -/
def Process.Run (P : Process E A) (t : List (Action E A)) : Prop :=
  ∀ before a after, t = before ++ a :: after → P.Enabled before a

/-- A4, for the run `t`: `kept`, what the event store holds later, has every event
it acknowledged, unchanged. -/
def Durable (t : List (Action E A)) (kept : E → Prop) : Prop := ∀ e, .acked e ∈ t → kept e

/-! ## Proofs: runs -/

section
variable {P : Process E A} {t u : List (Action E A)} {a : Action E A} {e : E} {k : Nat}

theorem run_nil : P.Run [] := by
  intro before a after h
  simp at h

/-- The process can stop after any action. -/
theorem Process.Run.stopped (run : P.Run (t ++ u)) : P.Run t :=
  fun before a after h => run before a (after ++ u) (by simp [h])

theorem Process.Run.snoc (run : P.Run t) (next : P.Enabled t a) : P.Run (t ++ [a]) := by
  intro before b after h
  rcases List.eq_nil_or_concat after with rfl | ⟨init, last, rfl⟩
  · obtain ⟨rfl, same⟩ := List.append_inj' h rfl
    cases same
    exact next
  · have h : t ++ [a] = (before ++ b :: init) ++ [last] := by simp [h]
    exact run before b init (List.append_inj' h rfl).1

theorem Process.Run.enabled (run : P.Run t) (mem : a ∈ t) :
    ∃ before after, t = before ++ a :: after ∧ P.Enabled before a :=
  let ⟨before, after, h⟩ := List.append_of_mem mem
  ⟨before, after, h, run before a after h⟩

/-- An event acknowledged or given up on was sent before that. -/
theorem Process.Run.sent (run : P.Run t) (mem : .acked e ∈ t ∨ .gaveUp e ∈ t) :
    .attempt e ∈ t := by
  rcases mem with mem | mem <;> obtain ⟨before, after, h, enabled⟩ := run.enabled mem <;>
    exact h ▸ List.mem_append_left _ enabled.1

/-- No event is both acknowledged and given up on. -/
theorem Process.Run.not_both (run : P.Run t) (acked : .acked e ∈ t) (gaveUp : .gaveUp e ∈ t) :
    False := by
  obtain ⟨before, after, rfl, pending⟩ := run.enabled acked
  rcases List.mem_append.1 gaveUp with h | h
  · exact pending.2.2 h
  · obtain ⟨first, rest, rfl⟩ := List.append_of_mem ((List.mem_cons.1 h).resolve_left nofun)
    have := run (before ++ .acked e :: first) (.gaveUp e) rest (by simp)
    exact this.2.1 (by simp)

theorem mem_events : e ∈ events t ↔ .attempt e ∈ t := by
  simp only [events, List.mem_filterMap]
  constructor
  · rintro ⟨a, mem, h⟩
    cases a <;> cases h
    exact mem
  · exact fun mem => ⟨_, mem, rfl⟩

/-- Numbers count the attempts from zero, and no id is used twice. -/
theorem Process.Run.numbered (run : P.Run t) :
    (events t).map P.number = List.range (events t).length ∧ ((events t).map P.id).Nodup := by
  suffices ∀ l : List (Action E A), P.Run l.reverse →
      (events l.reverse).map P.number = List.range (events l.reverse).length ∧
        ((events l.reverse).map P.id).Nodup by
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
      obtain ⟨_, number, fresh⟩ := last
      have more : events (l.reverse ++ [.attempt e]) = events l.reverse ++ [e] := by
        simp [events, Action.attempted]
      rw [more]
      refine ⟨by simp [numbers, number, List.range_succ], ?_⟩
      rw [List.map_append, List.nodup_append]
      refine ⟨ids, by simp, fun x hx y hy same => ?_⟩
      obtain ⟨e', mem, rfl⟩ := List.mem_map.1 hx
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
      exact fresh e' mem (same.trans hy)
    | _ =>
      simp only [events, List.filterMap_append, List.filterMap_cons, Action.attempted,
        List.filterMap_nil, List.append_nil] at numbers ids ⊢
      exact ⟨numbers, ids⟩

theorem Process.Run.number_lt (run : P.Run t) (mem : e ∈ events t) :
    P.number e < (events t).length := by
  have := List.mem_map_of_mem (f := P.number) mem
  rwa [run.numbered.1, List.mem_range] at this

/-- G10: one number belongs to one event. -/
theorem number_names_one_event {e₁ e₂ : E} (run : P.Run t) (h₁ : e₁ ∈ events t)
    (h₂ : e₂ ∈ events t) (same : P.number e₁ = P.number e₂) : e₁ = e₂ := by
  have at_ : ∀ i (hi : i < (events t).length), P.number (events t)[i] = i := fun i hi => by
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
theorem gap_is_unrecorded {kept : E → Prop} (run : P.Run t) (a4 : Durable t kept)
    (later : e ∈ events t) (below : k < P.number e) :
    ∃ e₀, e₀ ∈ events t ∧ P.number e₀ = k ∧ (¬ kept e₀ → .gaveUp e₀ ∈ t ∨ Pending t e₀) := by
  have used : k ∈ (events t).map P.number := by
    have : P.number e ∈ (events t).map P.number := List.mem_map_of_mem later
    rw [run.numbered.1, List.mem_range] at this ⊢
    omega
  obtain ⟨e₀, mem, number⟩ := List.mem_map.1 used
  refine ⟨e₀, mem, number, fun missing => Classical.or_iff_not_imp_left.2 fun trying => ?_⟩
  exact ⟨mem_events.1 mem, fun acked => missing (a4 _ acked), trying⟩

end

/-! ## Returning a result -/

/-- A result goes back to the caller of the check whose event has this number. -/
structure Returned where
  number : Nat
  check : Check
  result : Result

/-- What the caller gets: an error that says to retry when the event wasn't
recorded. -/
def handedBack (recorded : Bool) (found : Result) : Result :=
  if recorded then found else .error true

/-- `a` may be returned for `found`, which was recorded as `e`. -/
def Returns (t : List (Action E A)) (e : E) (found : Event) (a : Returned) : Prop :=
  found.number = a.number ∧ found.check = a.check ∧
    (.acked e ∈ t ∧ found.result = a.result ∨ .gaveUp e ∈ t ∧ a.result = .error true)

/-- G10: the event of a returned result was sent first. -/
theorem Returns.sent {P : Process E A} {before : List (Action E A)} {e : E} {found : Event}
    {a : Returned} (h : Returns before e found a) (run : P.Run before) : .attempt e ∈ before :=
  run.sent (h.2.2.imp And.left And.left)

/-- G10: a returned verdict's event was acknowledged and agrees with it. -/
theorem Returns.verdict {before : List (Action E A)} {e : E} {found : Event} {a : Returned}
    {R : Nat} (h : Returns before e found a) (verdict : a.result.AnswersAt R) :
    .acked e ∈ before ∧ found.result = a.result := by
  rcases h.2.2 with both | ⟨_, error⟩
  · exact both
  · rcases verdict with v | v <;> cases v.symm.trans error

/-- What became of the event of a returned result. -/
theorem Returns.fate {P : Process E A} {t before : List (Action E A)} {e : E} {found : Event}
    {a : Returned} (h : Returns before e found a) (run : P.Run t) (inAll : ∀ x ∈ before, x ∈ t) :
    ∃ recorded : Bool, a.result = handedBack recorded found.result ∧
      (recorded = true ↔ .acked e ∈ t) ∧ (recorded = false → .gaveUp e ∈ t) := by
  rcases h.2.2 with ⟨acked, same⟩ | ⟨gaveUp, error⟩
  · exact ⟨true, same.symm, ⟨fun _ => inAll _ acked, fun _ => rfl⟩, nofun⟩
  · exact ⟨false, error, ⟨nofun, fun acked => (run.not_both acked (inAll _ gaveUp)).elim⟩,
      fun _ => inAll _ gaveUp⟩

/-- The process that only makes checks. -/
def checks (limit process : Nat) : Process Event Returned where
  id := Event.id
  number := Event.number
  makes _ e := ∃ m c, e = event limit m c e.id process e.number
  replies t a := (∀ b, .reply b ∈ t → b.number ≠ a.number) ∧ ∃ e, Returns t e e a

/-! ## G10 -/

section
variable {limit process : Nat} {t : List (Action Event Returned)} {c : Check} {k : Nat}
  {result : Result}

/-- G10: a result is returned only after its own event was acknowledged, agreeing
with it, or after recording failed, and then it is an error that says to retry. -/
theorem recorded_before_returned {before after : List (Action Event Returned)}
    (run : (checks limit process).Run (before ++ .reply ⟨k, c, result⟩ :: after)) :
    ∃ e, .attempt e ∈ before ∧ e.number = k ∧ e.check = c ∧
      (.acked e ∈ before ∧ e.result = result ∨ .gaveUp e ∈ before ∧ result = .error true) :=
  let ⟨_, e, how⟩ := run before _ after rfl
  ⟨e, how.sent run.stopped, how⟩

/-- G10: before a verdict is returned, an event that agrees with it has been
acknowledged. -/
theorem verdict_has_an_event {before after : List (Action Event Returned)} {R : Nat}
    (run : (checks limit process).Run (before ++ .reply ⟨k, c, result⟩ :: after))
    (verdict : result.AnswersAt R) :
    ∃ e, .acked e ∈ before ∧ e.number = k ∧ e.check = c ∧ e.result = result :=
  let ⟨_, e, how⟩ := run before _ after rfl
  let ⟨acked, same⟩ := how.verdict verdict
  ⟨e, acked, how.1, how.2.1, same⟩

/-- G10 with A4: the event store holds that event. -/
theorem verdict_event_kept {before after : List (Action Event Returned)} {R : Nat}
    {kept : Event → Prop}
    (run : (checks limit process).Run (before ++ .reply ⟨k, c, result⟩ :: after))
    (verdict : result.AnswersAt R)
    (a4 : Durable (before ++ .reply ⟨k, c, result⟩ :: after) kept) :
    ∃ e, kept e ∧ e.number = k ∧ e.check = c ∧ e.result = result :=
  let ⟨e, acked, number, check, same⟩ := verdict_has_an_event run verdict
  ⟨e, a4 e (List.mem_append_left _ acked), number, check, same⟩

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

/-! ## The guarantees of a check -/

section
variable {limit : Nat} {m : Moment} {c : Check} {R : Nat}

theorem evaluation_at (at_ : chosen m c = .read R) :
    evaluation limit m c = evaluate (m.store R) limit c.question R := by
  simp only [evaluation, at_]

/-- G4, G14: with nothing to read at, the error is given before anything is evaluated, and says
not to retry only of a latest that read as bad data. -/
theorem no_revision_evaluates_nothing (none_ : ∀ R, chosen m c ≠ .read R) :
    evaluation limit m c = ⟨.error (chosen m c).retry, [], [], false⟩ := by
  unfold evaluation
  cases at_ : chosen m c with
  | read R => exact (none_ R at_).elim
  | _ => rfl

/-- The event agrees with what the check finds. -/
theorem event_agrees {id process number : Nat} :
    (event limit m c id process number).result = (evaluation limit m c).result ∧
      (event limit m c id process number).grounds = (evaluation limit m c).grounds :=
  ⟨rfl, rfl⟩

/-- G4: a verdict is at the chosen `R`, which is at or after the floor. -/
theorem served_verdict_revision {T : Nat} (verdict : (evaluation limit m c).result.AnswersAt T) :
    chosen m c = .read T ∧ c.question.Accepts T := by
  cases at_ : chosen m c with
  | read R =>
    rw [evaluation_at at_] at verdict
    have sound := says (m.store R) limit c.question R _ (made_agrees _ _)
    rcases verdict with v | v
    · obtain ⟨rfl, accepts, _⟩ := sound.member T v
      exact ⟨rfl, accepts⟩
    · obtain ⟨rfl, accepts, _⟩ := sound.notMember T v
      exact ⟨rfl, accepts⟩
  | _ =>
    simp only [evaluation, at_] at verdict
    rcases verdict with v | v <;> cases v

/-- G4: a verdict is at what reading the latest gave. -/
theorem served_verdict_at_latest {T : Nat}
    (verdict : (evaluation limit m c).result.AnswersAt T) : m.reply = .ok T :=
  chosen_latest (served_verdict_revision verdict).1

/-- A verdict holds in any snapshot that agrees with what the store's reads at `R`
give. -/
theorem verdict_holds {S : Snapshot} (at_ : chosen m c = .read R)
    (completes : S.Completes (m.store R).answers.reads) :
    (∀ T, (evaluation limit m c).result = .member T → S.In c.question.set c.question.subject) ∧
      (∀ T, (evaluation limit m c).result = .notMember T →
        S.Out c.question.set c.question.subject) := by
  have question := verdicts_from_reads_made (m.store R) limit c.question R
  rw [evaluation_at at_]
  exact ⟨fun T h => (question.1 T h).2 S (completes_of_reads completes _),
    fun T h => question.2 T h S (completes_of_reads completes _)⟩

/-- Of a fact retired by a write acknowledged before the check started, and not
added again up to `R`: the check doesn't read it. Rests on A5. -/
theorem retired_fact_is_not_read {acked : Acks} {start t : Nat}
    {h : Timeline.History} {x : Timeline.Write} {b : Timeline.Fact}
    (a5 : ∀ l, m.reply = .ok l → ∃ q, start ≤ q ∧ Covers acked l q)
    (at_ : chosen m c = .read R) (stored : h x) (ack : acked x.rev t) (before : t < start)
    (retired : .retire b ∈ x.changes)
    (again : ∀ v, x.rev < v → v ≤ R → ¬ Timeline.Stored h v (.add b)) :
    ¬ (Timeline.snapshot h R).facts b.1 b.2 :=
  Timeline.retirement_holds stored (takes_in_all_before_start a5 at_ ack before) retired again

/-- G11: the result takes nothing from the record of names. This is so by
construction: the names reach only the reasons, which are the event's. -/
theorem reply_ignores_names (N : Names) (id process number : Nat) :
    (event limit { m with names := N } c id process number).result =
      (event limit m c id process number).result := by
  rfl

end

section
variable {limit : Nat} {S : Snapshot}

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

/-- G14: the event of an error holds what its retry flag was taken from. -/
theorem retry_by_reasons (N : Names) (St : Store) (q : Question) (R : Nat) {again : Bool}
    (h : (evaluate St limit q R).result = .error again) :
    again = true ↔ .failedRead ∈ reasons N St q R (evaluate St limit q R) ∨
      .tokenAhead ∈ reasons N St q R (evaluate St limit q R) := by
  have holds := error_reasons (N := N) (St := St) (q := q) (R := R) h
  rw [(says St limit q R _ (made_agrees _ _)).retry again h, holds.1, holds.2.2, accepts_iff,
    Classical.not_not]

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

end

/-! ## The calls a check makes -/

/-- The call made when there is nothing to read at. `why` is what choosing gave. -/
def unevaluatedCall (q : Question) (why : Choice) (recorded : Bool) (S : Snapshot) : Call where
  question := q
  revision := why.revision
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
  result := handedBack recorded (.error why.retry)
  grounds := []

/-- Every call a check can make: the evaluator's, and those with nothing to read
at. -/
def Calls (c : Call) : Prop :=
  Evaluator.Calls c ∨ ∃ q reply recorded S, (∀ R, choose q.floor reply ≠ .read R) ∧
    c = unevaluatedCall q (choose q.floor reply) recorded S

/-- A check's calls meet G1, G2, G3, G4, G6, G9 and G14. -/
theorem meets : Meets Calls := by
  have evaluator := Evaluator.meets
  have no : ∀ q reply rec S R,
      ¬ (unevaluatedCall q (choose q.floor reply) rec S).result.AnswersAt R := by
    intro q reply rec S R h
    cases rec <;> rcases h with h | h <;> cases h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro c (hc | ⟨q, reply, rec, S, none_, rfl⟩) R h
    · exact evaluator.sound c hc R h
    · exact (no _ _ _ _ R (.inl h)).elim
  · rintro c (hc | ⟨q, reply, rec, S, none_, rfl⟩) R h
    · exact evaluator.complete c hc R h
    · exact (no _ _ _ _ R (.inr h)).elim
  · rintro c (hc | ⟨q, reply, rec, S, none_, rfl⟩) R h
    · exact evaluator.grounded c hc R h
    · exact (no _ _ _ _ R (.inl h)).elim
  · rintro c (hc | ⟨q, reply, rec, S, none_, rfl⟩) R h
    · exact evaluator.latest c hc R h
    · exact (no _ _ _ _ R h).elim
  · rintro c (hc | ⟨q, reply, rec, S, none_, rfl⟩)
    · exact evaluator.noGuesses c hc
    · exact ⟨fun R h => (no _ _ _ _ R (.inl h)).elim, fun R h => (no _ _ _ _ R (.inr h)).elim,
        fun R h => (no _ _ _ _ R h).elim⟩
  · rintro c (hc | ⟨q, reply, rec, S, none_, rfl⟩) R decides at_ accepts
    · exact evaluator.decides c hc R decides at_ accepts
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
    · exact evaluator.saysWhenToRetry c hc again h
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

/-- What one check returns is the result of one of the calls, about any snapshot
that completes the reads made. -/
theorem check_is_a_call (limit : Nat) (m : Moment) (c : Check) (id process number : Nat)
    (recorded : Bool) (S : Snapshot) (completes : ∀ R, chosen m c = .read R →
      S.Completes (made (m.store R) (evaluate (m.store R) limit c.question R).followed)) :
    let e := event limit m c id process number
    ∃ call, Calls call ∧ call.question = c.question ∧
      call.result = handedBack recorded e.result ∧ call.reads = S ∧
      call.recorded = (recorded = true) ∧ call.revision = e.revision ∧ call.grounds = e.grounds := by
  cases at_ : chosen m c with
  | read R =>
    refine ⟨Evaluator.call (m.store R) limit c.question R recorded S (completes R at_),
      .inl ⟨_, _, _, _, _, S, _, rfl⟩, rfl, ?_, rfl, rfl, ?_, ?_⟩ <;>
    simp only [event, evaluation_at at_, at_] <;> rfl
  | _ =>
    have none_ : ∀ R, chosen m c ≠ .read R := by simp [at_]
    refine ⟨unevaluatedCall c.question (chosen m c) recorded S,
      .inr ⟨c.question, m.reply, recorded, S, none_, rfl⟩, rfl, ?_, rfl, rfl, rfl, ?_⟩ <;>
    simp only [event, no_revision_evaluates_nothing (limit := limit) none_] <;> rfl

/-- What a returned result is, about the event it was recorded as. -/
theorem Returns.is_a_call {E A : Type} {P : Process E A} {t before : List (Action E A)} {e : E}
    {found : Event} {a : Returned} {limit process : Nat} (h : Returns before e found a)
    (run : P.Run t) (inAll : ∀ x ∈ before, x ∈ t)
    (made_ : ∃ m c', found = event limit m c' found.id process found.number) :
    ∃ m recorded, found = event limit m a.check found.id process a.number ∧
      (recorded = true ↔ .acked e ∈ t) ∧ (recorded = false → .gaveUp e ∈ t) ∧
      ∀ S : Snapshot, (∀ R, chosen m a.check = .read R →
          S.Completes (made (m.store R) (evaluate (m.store R) limit a.check.question R).followed)) →
        ∃ call, Calls call ∧ call.question = a.check.question ∧ call.result = a.result ∧
          call.reads = S ∧ call.recorded = (recorded = true) ∧ call.revision = found.revision ∧
          call.grounds = found.grounds := by
  obtain ⟨recorded, same, iff, lost⟩ := h.fate run inAll
  obtain ⟨m, c', made_⟩ := made_
  obtain rfl : c' = a.check := (event_check made_).symm.trans h.2.1
  have made_ : found = event limit m a.check found.id process a.number := h.1 ▸ made_
  refine ⟨m, recorded, made_, iff, lost, fun S completes => ?_⟩
  have held := check_is_a_call limit m a.check found.id process a.number recorded S completes
  simp only [← made_] at held
  rw [same]
  exact held

/-- Every result a run returns is that of one of the calls, so it meets `Meets`,
about any snapshot that completes the reads made. `recorded` says whether this
check's event was acknowledged. That event holds the call's revision and grounds. -/
theorem returned_is_a_call {limit process : Nat} {t : List (Action Event Returned)} {c : Check}
    {k : Nat} {result : Result} (run : (checks limit process).Run t)
    (mem : .reply ⟨k, c, result⟩ ∈ t) :
    ∃ m e recorded,
      e = event limit m c e.id process k ∧ .attempt e ∈ t ∧
      (recorded = true ↔ .acked e ∈ t) ∧ (recorded = false → .gaveUp e ∈ t) ∧
      ∀ S : Snapshot, (∀ R, chosen m c = .read R →
          S.Completes (made (m.store R) (evaluate (m.store R) limit c.question R).followed)) →
        ∃ call, Calls call ∧ call.question = c.question ∧ call.result = result ∧
          call.reads = S ∧ call.recorded = (recorded = true) ∧ call.revision = e.revision ∧
          call.grounds = e.grounds := by
  obtain ⟨before, after, rfl⟩ := List.append_of_mem mem
  obtain ⟨_, e, how⟩ := run before _ after rfl
  have sent := how.sent run.stopped
  obtain ⟨_, _, _, ⟨made_, _⟩⟩ := run.stopped.enabled sent
  obtain ⟨m, recorded, made_, iff, lost, calls⟩ :=
    how.is_a_call run (fun _ => List.mem_append_left _) made_
  exact ⟨m, e, recorded, made_, List.mem_append_left _ sent, iff, lost, calls⟩

end SungmaCheck.Library
