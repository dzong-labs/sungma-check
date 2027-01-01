import SungmaCheck.Evaluator
import SungmaCheck.Revision
import SungmaCheck.Timeline

/-!
# Around the evaluator

The piece of `docs/check-assume-guarantee.md` around the evaluator. It chooses `R`,
looks up the question's names, resource ids and identities, evaluates the question
at `R` unless one has no record.
-/

namespace SungmaCheck.Library

open Guarantees Evaluator Revision Snapshot

/-- The reasons a result can hold. -/
inductive Reason where
  | failedRead
  | contradictory
  | badData
  | tokenAhead
  | limit
  | notDefined
  deriving DecidableEq

/-- What Sungma has a record of, in three tables: names, whatever each names,
resource ids, whatever their namespace, and identities. -/
structure Names where
  name : String → Bool
  resource : String → Bool
  identity : String → Bool

/-- `n`'s namespace and relation names are both on record. -/
def Names.has (N : Names) (n : Subjectset) : Bool := N.name n.object.ns && N.name n.relation

/-- Each name the subject holds is on record. An identity and a resource id are
not names. -/
def Names.hasSubject (N : Names) : Subject → Bool
  | .identity _ => true
  | .set m => N.has m
  | .resource o => N.name o.ns

/-- The resource id or identity the subject holds is on record. -/
def Names.hasSubjectText (N : Names) : Subject → Bool
  | .identity name => N.identity name
  | .set m => N.resource m.object.id
  | .resource o => N.resource o.id

/-- What a lookup of a question comes to. -/
inductive LookedUp where
  /-- There is an id for all it is asked. -/
  | ids
  /-- A namespace or relation name has no record. -/
  | notDefined
  /-- Each name has a record, and a resource id or identity has none. -/
  | unused
  deriving DecidableEq

def Names.lookUp (N : Names) (q : Question) : LookedUp :=
  if N.has q.set && N.hasSubject q.subject then
    if N.resource q.set.object.id && N.hasSubjectText q.subject then .ids else .unused
  else .notDefined

/-- What is used of A1's lookups: in `S`, a name with no record is in no
subjectset that has a rule, and in no fact's subject. A resource id with no
record, or an identity with none, is in no fact. -/
structure Names.Records (N : Names) (S : Snapshot) : Prop where
  rule : ∀ n e, S.rule n = some e → N.has n = true
  under : ∀ n s, S.facts n s → N.resource n.object.id = true
  facts : ∀ n s, S.facts n s → N.hasSubject s = true ∧ N.hasSubjectText s = true

/-- A1: a question that holds a name, resource id or identity with no record has
its subject out, exclusions or not. -/
theorem Names.out_of_uncovered {N : Names} {S : Snapshot} {q : Question} (a1 : N.Records S)
    (uncovered : N.lookUp q ≠ .ids) : S.Out q.set q.subject := by
  rintro ⟨e, rule, upper⟩
  obtain ⟨⟨n, fact⟩, _, _, stored⟩ := upper.has_facts
  have subject := a1.facts _ _ fact
  have object := a1.under _ _ stored
  exact uncovered (by simp [Names.lookUp, a1.rule _ _ rule, object, subject.1, subject.2])

/-- A reason for each cause that holds. -/
def causeList (failed bad late limited : Bool) : List Reason :=
  (if failed then [.failedRead] else []) ++ (if bad then [.badData] else []) ++
    (if late then [.tokenAhead] else []) ++ (if limited then [.limit] else [])

/-- What could have prevented a verdict, apart from a contradictory subject. -/
def causes (St : Store) (q : Question) (R : Nat) (out : Outcome) : List Reason :=
  causeList (anyFailed St out.followed) (anyBad St out.followed) (ahead q R) out.limited

/-- An error holds every cause there was, and `contradictory` when there was no
other. A failed read or bad data counts even where the rest settled that part. -/
def reasons (St : Store) (q : Question) (R : Nat) (out : Outcome) : List Reason :=
  match out.result with
  | .error _ => if (causes St q R out).isEmpty then [.contradictory] else causes St q R out
  | _ => []

/-- What the library returns. It is a decision when `result` is a verdict, and an
error otherwise. -/
structure Found where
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
  /-- What looking the question's names, resource ids and identities up gave: the
  record, or why there is no answer. -/
  names : Read Names

/-! ## A check -/

/-- G4: `R`, chosen before anything is evaluated. -/
def chosen (m : Moment) (q : Question) : Choice :=
  choose q.floor m.reply

section
variable (limit : Nat)

/-- What a check finds at `R`. The lookup comes first, and the question is
evaluated only when it succeeds and has a record of all it was asked. -/
def atRevision (m : Moment) (q : Question) (R : Nat) : Outcome :=
  match m.names with
  | .ok N => match N.lookUp q with
    | .ids => evaluate (m.store R) limit q R
    | .notDefined | .unused => ⟨.notMember R, [], [], false⟩
  | .failed => ⟨.error true, [], [], false⟩
  | .bad => ⟨.error false, [], [], false⟩

/-- The reasons of what a check finds at `R`. -/
def reasonsAt (m : Moment) (q : Question) (R : Nat) : List Reason :=
  match m.names with
  | .ok N => match N.lookUp q with
    | .ids => reasons (m.store R) q R (evaluate (m.store R) limit q R)
    | .notDefined => [.notDefined]
    | .unused => []
  | .failed => [.failedRead]
  | .bad => [.badData]

/-- What a check finds. With nothing to read at, it is an error before anything is
looked up or evaluated. -/
def evaluation (m : Moment) (q : Question) : Outcome :=
  match chosen m q with
  | .read R => atRevision limit m q R
  | why => ⟨.error why.retry, [], [], false⟩

/-- What a check returns. -/
def found (m : Moment) (q : Question) : Found :=
  let out := evaluation limit m q
  ⟨out.result, (chosen m q).revision, out.grounds,
    match chosen m q with
    | .read R => reasonsAt limit m q R
    | .ahead _ => [.tokenAhead]
    | .unreachable => [.failedRead]
    | .badData => [.badData]⟩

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
variable {limit : Nat} {m : Moment} {q : Question} {R : Nat}

theorem evaluation_at (at_ : chosen m q = .read R) :
    evaluation limit m q = atRevision limit m q R := by
  simp only [evaluation, at_]

/-- With all of it on record, the question is evaluated. -/
theorem looked_up {N : Names} (read : m.names = .ok N)
    (found : N.lookUp q = .ids) :
    atRevision limit m q R = evaluate (m.store R) limit q R ∧
      reasonsAt limit m q R =
        reasons (m.store R) q R (evaluate (m.store R) limit q R) := by
  simp [atRevision, reasonsAt, read, found]

/-- G9: with a record missing, the check is not member from the lookup alone. -/
theorem answered_by_lookup {N : Names} (read : m.names = .ok N)
    (uncovered : N.lookUp q ≠ .ids) :
    atRevision limit m q R = ⟨.notMember R, [], [], false⟩ := by
  cases found : N.lookUp q <;> simp_all [atRevision]

/-- G14: a failed read of the names is an error that says to retry, with that one
reason, and nothing is evaluated. -/
theorem lookup_failed (read : m.names = .failed) :
    atRevision limit m q R = ⟨.error true, [], [], false⟩ ∧
      reasonsAt limit m q R = [.failedRead] := by
  simp [atRevision, reasonsAt, read]

/-- G14: bad data in the lookup is an error that says not to retry. -/
theorem lookup_bad (read : m.names = .bad) :
    atRevision limit m q R = ⟨.error false, [], [], false⟩ ∧
      reasonsAt limit m q R = [.badData] := by
  simp [atRevision, reasonsAt, read]

/-- G9: a name with no record gets not member from the lookup alone, whatever the
store's reads would give. -/
theorem unrecorded_is_not_member {N : Names} (read : m.names = .ok N)
    (undefined : N.lookUp q = .notDefined) :
    atRevision limit m q R = ⟨.notMember R, [], [], false⟩ ∧
      reasonsAt limit m q R = [.notDefined] := by
  simp [atRevision, reasonsAt, read, undefined]

/-- G9: with every name on record, a resource id or identity with none gets not
member with no reason, whatever the store's reads would give. -/
theorem unused_is_not_member {N : Names} (read : m.names = .ok N)
    (unused : N.lookUp q = .unused) :
    atRevision limit m q R = ⟨.notMember R, [], [], false⟩ ∧ reasonsAt limit m q R = [] := by
  simp [atRevision, reasonsAt, read, unused]

/-- A member verdict comes only of an evaluation. -/
theorem member_was_evaluated {T : Nat} (member : (atRevision limit m q R).result = .member T) :
    ∃ N, m.names = .ok N ∧ N.lookUp q = .ids ∧
      (evaluate (m.store R) limit q R).result = .member T := by
  unfold atRevision at member
  split at member
  next N read =>
    split at member
    next found => exact ⟨N, read, found, member⟩
    all_goals cases member
  next => cases member
  next => cases member

/-- G11: an error after the lookup succeeded shows that every name, resource id
and identity in the question has a record. -/
theorem error_shows_every_name {N : Names} {again : Bool} (read : m.names = .ok N)
    (error : (atRevision limit m q R).result = .error again) : N.lookUp q = .ids :=
  Decidable.byContradiction fun uncovered => by
    rw [answered_by_lookup (limit := limit) read uncovered] at error
    cases error

/-- G11: the record reaches what a check finds only through what the lookup of the
question comes to. -/
theorem atRevision_names {N M : Names} (same : N.lookUp q = M.lookUp q) :
    atRevision limit { m with names := .ok N } q R =
        atRevision limit { m with names := .ok M } q R ∧
      reasonsAt limit { m with names := .ok N } q R =
        reasonsAt limit { m with names := .ok M } q R := by
  simp [atRevision, reasonsAt, same]

theorem accepts_of_read (at_ : chosen m q = .read R) : q.Accepts R :=
  fun _ floor => floor_held (reply := m.reply) (floor ▸ at_)

/-- G4, G14: with nothing to read at, the error is given before anything is evaluated, and says
not to retry only of a latest that read as bad data. -/
theorem no_revision_evaluates_nothing (none_ : ∀ R, chosen m q ≠ .read R) :
    evaluation limit m q = ⟨.error (chosen m q).retry, [], [], false⟩ := by
  unfold evaluation
  cases at_ : chosen m q with
  | read R => exact (none_ R at_).elim
  | _ => rfl

/-- G4: a verdict is at the chosen `R`, which is at or after the floor. -/
theorem served_verdict_revision {T : Nat} (verdict : (evaluation limit m q).result.AnswersAt T) :
    chosen m q = .read T ∧ q.Accepts T := by
  cases at_ : chosen m q with
  | read R =>
    rw [evaluation_at at_] at verdict
    have same : T = R := by
      unfold atRevision at verdict
      split at verdict
      next =>
        split at verdict
        next =>
          have sound := says (m.store R) limit q R _ (made_agrees _ _)
          rcases verdict with v | v
          · exact (sound.member T v).1
          · exact (sound.notMember T v).1
        all_goals rcases verdict with v | v <;> cases v <;> rfl
      next => rcases verdict with v | v <;> cases v
      next => rcases verdict with v | v <;> cases v
    subst same
    exact ⟨rfl, accepts_of_read at_⟩
  | _ =>
    simp only [evaluation, at_] at verdict
    rcases verdict with v | v <;> cases v

/-- G4: a verdict is at what reading the latest gave. -/
theorem served_verdict_at_latest {T : Nat}
    (verdict : (evaluation limit m q).result.AnswersAt T) : m.reply = .ok T :=
  chosen_latest (served_verdict_revision verdict).1

/-- A member verdict holds in any snapshot that agrees with what the store's reads
at `R` give. -/
theorem member_holds {S : Snapshot} {T : Nat} (at_ : chosen m q = .read R)
    (completes : S.Completes (m.store R).answers.reads)
    (member : (evaluation limit m q).result = .member T) :
    S.In q.set q.subject := by
  rw [evaluation_at at_] at member
  obtain ⟨_, _, _, evaluated⟩ := member_was_evaluated member
  exact ((verdicts_from_reads_made (m.store R) limit q R).1 T evaluated).2 S
    (completes_of_reads completes _)

/-- A verdict holds in any snapshot that agrees with what the store's reads at `R`
give. A not member from the lookup alone rests on A1's names. -/
theorem verdict_holds {S : Snapshot} (at_ : chosen m q = .read R)
    (completes : S.Completes (m.store R).answers.reads) :
    (∀ T, (evaluation limit m q).result = .member T → S.In q.set q.subject) ∧
      (∀ T, (evaluation limit m q).result = .notMember T →
        (∀ N, m.names = .ok N → N.lookUp q ≠ .ids → N.Records S) →
        S.Out q.set q.subject) := by
  refine ⟨fun T h => member_holds at_ completes h, fun T h a1 => ?_⟩
  rw [evaluation_at at_] at h
  unfold atRevision at h
  split at h
  next N read =>
    split at h
    next =>
      exact (verdicts_from_reads_made (m.store R) limit q R).2 T h S
        (completes_of_reads completes _)
    all_goals
      have uncovered : N.lookUp q ≠ .ids := by simp [*]
      exact Names.out_of_uncovered (a1 N read uncovered) uncovered
  next => cases h
  next => cases h

/-- Of a fact retired by a write acknowledged before the check started, and not
added again up to `R`: the check doesn't read it. Rests on A5. -/
theorem retired_fact_is_not_read {acked : Acks} {start t : Nat}
    {h : Timeline.History} {x : Timeline.Write} {b : Timeline.Fact}
    (a5 : ∀ l, m.reply = .ok l → ∃ q, start ≤ q ∧ Covers acked l q)
    (at_ : chosen m q = .read R) (stored : h x) (ack : acked x.rev t) (before : t < start)
    (retired : .retire b ∈ x.changes)
    (again : ∀ v, x.rev < v → v ≤ R → ¬ Timeline.Stored h v (.add b)) :
    ¬ (Timeline.snapshot h R).facts b.1 b.2 :=
  Timeline.retirement_holds stored (takes_in_all_before_start a5 at_ ack before) retired again

/-- G11: two records whose lookups of the question come to the same give one
result. -/
theorem found_ignores_names {N M : Names} (same : N.lookUp q = M.lookUp q) :
    found limit { m with names := .ok N } q = found limit { m with names := .ok M } q := by
  unfold found evaluation
  rw [show chosen { m with names := .ok N } q = chosen m q from rfl,
    show chosen { m with names := .ok M } q = chosen m q from rfl]
  cases chosen m q with
  | read R => simp only [(atRevision_names (m := m) (limit := limit) (R := R) same).1,
      (atRevision_names (m := m) (limit := limit) (R := R) same).2]
  | _ => rfl

end

section
variable {limit : Nat} {S : Snapshot}

theorem error_reasons {St : Store} {q : Question} {R : Nat} {out : Outcome}
    {again : Bool} (h : out.result = .error again) :
    (.failedRead ∈ reasons St q R out ↔ anyFailed St out.followed = true) ∧
      (.badData ∈ reasons St q R out ↔ anyBad St out.followed = true) ∧
      (.tokenAhead ∈ reasons St q R out ↔ ahead q R = true) := by
  have listed : ∀ failed bad late limited : Bool,
      let l := causeList failed bad late limited
      let held := if l.isEmpty then [.contradictory] else l
      (.failedRead ∈ held ↔ failed = true) ∧ (.badData ∈ held ↔ bad = true) ∧
        (.tokenAhead ∈ held ↔ late = true) := by decide
  simp only [reasons, h, causes]
  exact listed _ _ _ _

/-- G14: an error's reasons hold what its retry flag was taken from. -/
theorem retry_by_reasons (St : Store) (q : Question) (R : Nat) {again : Bool}
    (h : (evaluate St limit q R).result = .error again) :
    again = true ↔ .failedRead ∈ reasons St q R (evaluate St limit q R) ∨
      .tokenAhead ∈ reasons St q R (evaluate St limit q R) := by
  have holds := error_reasons (St := St) (q := q) (R := R) h
  rw [(says St limit q R _ (made_agrees _ _)).retry again h, holds.1, holds.2.2, accepts_iff,
    Classical.not_not]

theorem contradictory_causes {St : Store} {q : Question} {R : Nat} {out : Outcome}
    (h : .contradictory ∈ reasons St q R out) :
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
  next => simp at h

/-- The reasons say `contradictory` only of a subject that is, in every snapshot
that agrees with the reads made. -/
theorem contradictory_reason {St : Store} {q : Question} {R : Nat}
    (h : .contradictory ∈ reasons St q R (evaluate St limit q R))
    (c : S.Completes (made St (evaluate St limit q R).followed)) :
    S.Contradictory q.set q.subject :=
  let ⟨⟨_, error⟩, failed, bad, late, limited⟩ := contradictory_causes h
  contradictory_of_error error failed bad ((accepts_iff q R).2 (Bool.eq_false_iff.1 late)) limited c

end

/-! ## The calls a check makes -/

/-- The call made when there is nothing to read at. `why` is what choosing gave. -/
def unevaluatedCall (q : Question) (why : Choice) (S : Snapshot) : Call where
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
  result := .error why.retry
  grounds := []

/-- The call made when the lookup of the names fails at `R`. Nothing is read, so no
answer is known, and the reads decide nothing (G9). -/
def unlookedCall (St : Store) (q : Question) (R : Nat) (bad : Bool) (S : Snapshot)
    (completes : S.Completes (made St [])) : Call where
  question := q
  revision := some R
  reads := S
  got := made St []
  completes := completes
  judged n f s h := by simp [made, factReads, sources] at h
  failedRead := bad = false
  badData := bad = true
  unknown failed data := by cases bad <;> simp at failed data
  unread := fun none_ => (nomatch none_)
  limited := False
  result := .error (!bad)
  grounds := []

/-- The call made when a name in the question has no record. The reads skipped
count as giving what they would have. -/
def unrecordedCall (q : Question) (R : Nat) (S : Snapshot) : Call where
  question := q
  revision := some R
  reads := S
  got := .of S
  completes := S.completes_of
  judged n _ _ _ _ unknown := by
    rcases unknown with h | ⟨_, _, h⟩ <;> cases h
  failedRead := False
  badData := False
  unknown _ _ := rfl
  unread := fun none_ => (nomatch none_)
  limited := False
  result := .notMember R
  grounds := []

/-- The calls with nothing to read at. -/
def Unevaluated (c : Call) : Prop :=
  ∃ q reply S, (∀ R, choose q.floor reply ≠ .read R) ∧
    c = unevaluatedCall q (choose q.floor reply) S

/-- The calls whose lookup failed. -/
def Unlooked (c : Call) : Prop :=
  ∃ St q R bad S completes, q.Accepts R ∧
    c = unlookedCall St q R bad S completes

/-- The calls answered by the lookup alone. -/
def Unrecorded (c : Call) : Prop :=
  ∃ (N : Names) (q : Question) (R : Nat) (S : Snapshot), q.Accepts R ∧
    N.Records S ∧ N.lookUp q ≠ .ids ∧ c = unrecordedCall q R S

/-- Every call a check can make. -/
def Calls (c : Call) : Prop :=
  Evaluator.Calls c ∨ Unevaluated c ∨ Unlooked c ∨ Unrecorded c

theorem meets_or {A B : Call → Prop} (a : Meets A) (b : Meets B) : Meets fun c => A c ∨ B c :=
  ⟨fun c h => h.elim (a.sound c) (b.sound c), fun c h => h.elim (a.complete c) (b.complete c),
    fun c h => h.elim (a.grounded c) (b.grounded c), fun c h => h.elim (a.latest c) (b.latest c),
    fun c h => h.elim (a.noGuesses c) (b.noGuesses c),
    fun c h => h.elim (a.decides c) (b.decides c),
    fun c h => h.elim (a.saysWhenToRetry c) (b.saysWhenToRetry c)⟩

theorem unevaluated_meets : Meets Unevaluated := by
  have no : ∀ q reply S R,
      ¬ (unevaluatedCall q (choose q.floor reply) S).result.AnswersAt R := by
    intro q reply S R h
    rcases h with h | h <;> cases h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro c ⟨q, reply, S, none_, rfl⟩ R h
    exact (no _ _ _ R (.inl h)).elim
  · rintro c ⟨q, reply, S, none_, rfl⟩ R h
    exact (no _ _ _ R (.inr h)).elim
  · rintro c ⟨q, reply, S, none_, rfl⟩ R h
    exact (no _ _ _ R (.inl h)).elim
  · rintro c ⟨q, reply, S, none_, rfl⟩ R h
    exact (no _ _ _ R h).elim
  · rintro c ⟨q, reply, S, none_, rfl⟩
    exact ⟨fun R h => (no _ _ _ R (.inl h)).elim, fun R h => (no _ _ _ R (.inr h)).elim,
      fun R h => (no _ _ _ R h).elim⟩
  · rintro c ⟨q, reply, S, none_, rfl⟩ R decides at_ accepts
    cases why : choose q.floor reply with
    | read T => exact (none_ T why).elim
    | ahead latest =>
      obtain ⟨_, z, floor, behind⟩ := ahead_latest why
      rw [why] at at_
      cases at_
      exact (Nat.not_le_of_lt behind (accepts z floor)).elim
    | _ =>
      rw [why] at at_
      cases at_
  · rintro c ⟨q, reply, S, none_, rfl⟩ again h
    cases why : choose q.floor reply with
    | read T => exact (none_ T why).elim
    | ahead latest =>
      obtain ⟨_, z, floor, behind⟩ := ahead_latest why
      have late : (unevaluatedCall q (.ahead latest) S).Ahead :=
        ⟨latest, rfl, fun accepts => Nat.not_le_of_lt behind (accepts z floor)⟩
      rw [why] at h
      cases h
      exact ⟨fun _ => .inr late, fun _ => rfl⟩
    | unreachable =>
      rw [why] at h
      cases h
      exact ⟨fun _ => .inl rfl, fun _ => rfl⟩
    | badData =>
      rw [why] at h
      have ahead : ¬ (unevaluatedCall q .badData S).Ahead := fun ⟨_, at_, _⟩ => (nomatch at_)
      cases h
      refine ⟨fun x => (nomatch x), fun x => ?_⟩
      rcases x with x | x
      · cases x
      · exact (ahead x).elim

theorem unlooked_meets : Meets Unlooked := by
  have no : ∀ St q R bad S completes T,
      ¬ (unlookedCall St q R bad S completes).result.AnswersAt T := by
    intro St q R bad S completes T h
    rcases h with h | h <;> cases h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro c ⟨St, q, R, bad, S, completes, accepts, rfl⟩ T h
    exact (no _ _ _ _ _ _ T (.inl h)).elim
  · rintro c ⟨St, q, R, bad, S, completes, accepts, rfl⟩ T h
    exact (no _ _ _ _ _ _ T (.inr h)).elim
  · rintro c ⟨St, q, R, bad, S, completes, accepts, rfl⟩ T h
    exact (no _ _ _ _ _ _ T (.inl h)).elim
  · rintro c ⟨St, q, R, bad, S, completes, accepts, rfl⟩ T h
    exact (no _ _ _ _ _ _ T h).elim
  · rintro c ⟨St, q, R, bad, S, completes, accepts, rfl⟩
    exact ⟨fun T h => (no _ _ _ _ _ _ T (.inl h)).elim,
      fun T h => (no _ _ _ _ _ _ T (.inr h)).elim, fun T h => (no _ _ _ _ _ _ T h).elim⟩
  · rintro c ⟨St, q, R, bad, S, completes, accepts, rfl⟩ T decides
    have unknown : (made St []).rule q.set = none := by simp [made, ruleReads, judgeReads, factReads, sources]
    rcases decides with ⟨_, known, _⟩ | out
    · cases unknown.symm.trans known
    · exact (out (.inl unknown)).elim
  · rintro c ⟨St, q, R, bad, S, completes, accepts, rfl⟩ again h
    have timely : ¬ (unlookedCall St q R bad S completes).Ahead :=
      fun ahead => (Call.ahead_iff rfl).1 ahead accepts
    cases h
    cases bad with
    | false => exact ⟨fun _ => .inl rfl, fun _ => rfl⟩
    | true =>
      refine ⟨fun x => (nomatch x), fun x => ?_⟩
      rcases x with x | x
      · cases x
      · exact (timely x).elim

theorem unrecorded_meets : Meets Unrecorded := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro c ⟨N, q, R, S, accepts, a1, uncovered, rfl⟩ T h
    cases h
  · rintro c ⟨N, q, R, S, accepts, a1, uncovered, rfl⟩ T h
    exact Names.out_of_uncovered a1 uncovered
  · rintro c ⟨N, q, R, S, accepts, a1, uncovered, rfl⟩ T h
    cases h
  · rintro c ⟨N, q, R, S, accepts, a1, uncovered, rfl⟩ T h
    rcases h with h | h <;> cases h
    exact ⟨rfl, accepts⟩
  · rintro c ⟨N, q, R, S, accepts, a1, uncovered, rfl⟩
    refine ⟨fun T h => (nomatch h), fun T h S' completes => ?_, fun T h => not_false⟩
    exact Reads.decidedOut_out completes
      ((S.decidedOut_of _ _).2 (Names.out_of_uncovered a1 uncovered))
  · rintro c ⟨N, q, R, S, accepts, a1, uncovered, rfl⟩ T _ at_ _ _
    cases at_
    exact .inr rfl
  · rintro c ⟨N, q, R, S, accepts, a1, uncovered, rfl⟩ again h
    cases h

/-- A check's calls meet G1, G2, G3, G4, G6, G9 and G14. -/
theorem meets : Meets Calls :=
  meets_or Evaluator.meets (meets_or unevaluated_meets (meets_or unlooked_meets unrecorded_meets))

/-- What one check returns is the result of one of the calls, about any snapshot
that completes the reads made, so it meets `Meets`. When the lookup lacks a record,
the snapshot is one that A1's lookups hold of. -/
theorem check_is_a_call (limit : Nat) (m : Moment) (q : Question) (S : Snapshot)
    (completes : ∀ R, chosen m q = .read R →
      S.Completes (made (m.store R) (evaluation limit m q).followed))
    (a1 : ∀ N, m.names = .ok N → N.lookUp q ≠ .ids → N.Records S) :
    ∃ call, Calls call ∧ call.question = q ∧
      call.result = (found limit m q).result ∧ call.reads = S ∧
      call.revision = (found limit m q).revision ∧ call.grounds = (found limit m q).grounds := by
  cases at_ : chosen m q with
  | read R =>
    have accepts := accepts_of_read at_
    have held := completes R at_
    rw [evaluation_at at_] at held
    cases read : m.names with
    | ok N =>
      by_cases covered : N.lookUp q = .ids
      · have is := (looked_up (limit := limit) (R := R) read covered).1
        rw [is] at held
        refine ⟨Evaluator.call (m.store R) limit q R S held,
          .inl ⟨_, _, _, _, S, _, rfl⟩, rfl, ?_, rfl, ?_, ?_⟩ <;>
        simp only [found, evaluation_at at_, is, at_] <;> rfl
      · have is := answered_by_lookup (limit := limit) (R := R) read covered
        refine ⟨unrecordedCall q R S, .inr (.inr (.inr
          ⟨N, _, _, _, accepts, a1 N read covered, covered, rfl⟩)), rfl, ?_, rfl, ?_, ?_⟩ <;>
        simp only [found, evaluation_at at_, is, at_] <;> rfl
    | failed =>
      have is := (lookup_failed (limit := limit) (q := q) (R := R) read).1
      rw [is] at held
      refine ⟨unlookedCall (m.store R) q R false S held,
        .inr (.inr (.inl ⟨_, _, _, _, _, _, accepts, rfl⟩)), rfl, ?_, rfl, ?_, ?_⟩ <;>
      simp only [found, evaluation_at at_, is, at_] <;> rfl
    | bad =>
      have is := (lookup_bad (limit := limit) (q := q) (R := R) read).1
      rw [is] at held
      refine ⟨unlookedCall (m.store R) q R true S held,
        .inr (.inr (.inl ⟨_, _, _, _, _, _, accepts, rfl⟩)), rfl, ?_, rfl, ?_, ?_⟩ <;>
      simp only [found, evaluation_at at_, is, at_] <;> rfl
  | _ =>
    have none_ : ∀ R, chosen m q ≠ .read R := by simp [at_]
    refine ⟨unevaluatedCall q (chosen m q) S,
      .inr (.inl ⟨q, m.reply, S, none_, rfl⟩), rfl, ?_, rfl, rfl, ?_⟩ <;>
    simp only [found, no_revision_evaluates_nothing (limit := limit) none_] <;> rfl

end SungmaCheck.Library
