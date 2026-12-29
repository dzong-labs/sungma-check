import SungmaCheck.Grounds

/-!
# Guarantees

The guarantees of `docs/check-assume-guarantee.md`, stated over calls with no
evaluator in sight. A call is judged against what it read, which by A1 is the view
at its revision, `OneView`.
-/

namespace SungmaCheck.Guarantees

structure Question where
  set : Subjectset
  subject : Subject
  /-- The oldest revision the caller accepts. -/
  floor : Option Nat

/-- The floor, if there is one, isn't ahead of `R`. -/
def Question.Accepts (q : Question) (R : Nat) : Prop := ∀ z, q.floor = some z → z ≤ R

inductive Result where
  | member (R : Nat)
  | notMember (R : Nat)
  | error (retry : Bool)

def Result.AnswersAt (r : Result) (R : Nat) : Prop := r = .member R ∨ r = .notMember R

theorem Result.error_of_unanswered {r : Result} (never : ∀ R, ¬ r.AnswersAt R) :
    ∃ retry, r = .error retry := by
  cases r with
  | member R => exact (never R (.inl rfl)).elim
  | notMember R => exact (never R (.inr rfl)).elim
  | error retry => exact ⟨retry, rfl⟩

structure Call where
  question : Question
  /-- `R`, the latest the check read, even when the floor is ahead of it. -/
  revision : Option Nat
  /-- The snapshot the check's reads are of. A read that failed or was skipped
  counts as what it would have returned, so an empty `reads` says the view was
  empty. -/
  reads : Snapshot
  /-- What each read gave, or would have given if it was skipped. An answer is
  unknown when its read failed or returned bad data. -/
  got : Reads
  completes : reads.Completes got
  judged : got.Judged
  /-- A read failed, the one for the latest revision included. -/
  failedRead : Prop
  badData : Prop
  /-- Only a failed read or bad data leaves an answer unknown. -/
  unknown : ¬ failedRead → ¬ badData → got = .of reads
  unread : revision = none → failedRead ∨ badData
  /-- Check passed a limit before reaching a verdict. -/
  limited : Prop
  recorded : Prop
  result : Result
  /-- The grounds the event cites for a member verdict. -/
  grounds : List (Subjectset × Subject)

/-- Nothing failed: no read fails, Check detects no bad data, it passes no
limit, and the event is recorded. -/
def Call.clear (c : Call) : Prop := ¬ c.failedRead ∧ ¬ c.badData ∧ ¬ c.limited ∧ c.recorded

/-- There is an `R` to read at, at or after the floor. -/
def Call.Accepts (c : Call) : Prop := ∃ R, c.revision = some R ∧ c.question.Accepts R

def Call.Ahead (c : Call) : Prop := ∃ R, c.revision = some R ∧ ¬ c.question.Accepts R

theorem Call.ahead_iff {c : Call} {R : Nat} (at_ : c.revision = some R) :
    c.Ahead ↔ ¬ c.question.Accepts R := by
  refine ⟨fun ⟨T, atT, no⟩ => ?_, fun no => ⟨R, at_, no⟩⟩
  cases at_.symm.trans atT
  exact no

theorem Call.Ahead.not_accepts {c : Call} (ahead : c.Ahead) : ¬ c.Accepts :=
  fun ⟨_, at_, accepts⟩ => (Call.ahead_iff at_).1 ahead accepts

theorem Call.Accepts.not_ahead {c : Call} (accepts : c.Accepts) : ¬ c.Ahead :=
  fun ahead => ahead.not_accepts accepts

/-- What the check read completes `got`, so the event's grounds are grounds in it
too. -/
def Call.Cites (c : Call) : Prop :=
  c.got.Cites c.question.set c.question.subject c.grounds

variable (calls : Call → Prop)

/-- G1. -/
def Sound : Prop :=
  ∀ c, calls c → ∀ R, c.result = .member R → c.reads.In c.question.set c.question.subject

/-- G2. -/
def Complete : Prop :=
  ∀ c, calls c → ∀ R, c.result = .notMember R → c.reads.Out c.question.set c.question.subject

/-- G3. That the caller isn't given the grounds is G11. -/
def Grounded : Prop := ∀ c, calls c → ∀ R, c.result = .member R → c.Cites

/-- G4: a verdict is at the chosen `R`, never before the floor. What `R` takes in
is a property of choosing it, in `Revision.lean`. -/
def Latest : Prop :=
  ∀ c, calls c → ∀ R, c.result.AnswersAt R → c.revision = some R ∧ c.question.Accepts R

/-- G6: a verdict is the one the check would give whatever the unknown answers
are, and there is none after a limit or without a recorded event. -/
def NoGuesses : Prop :=
  ∀ c, calls c →
    (∀ R, c.result = .member R → ∀ S : Snapshot, S.Completes c.got →
      S.In c.question.set c.question.subject) ∧
    (∀ R, c.result = .notMember R → ∀ S : Snapshot, S.Completes c.got →
      S.Out c.question.set c.question.subject) ∧
    ∀ R, c.result.AnswersAt R → ¬ c.limited ∧ c.recorded

/-- G9. -/
def Decides : Prop :=
  ∀ c, calls c → ∀ R, c.got.Decides c.question.set c.question.subject →
    c.revision = some R → c.question.Accepts R → ¬ c.limited → c.recorded → c.result.AnswersAt R

/-- G14. -/
def SaysWhenToRetry : Prop :=
  ∀ c, calls c → ∀ retry, c.result = .error retry →
    (retry = true ↔ c.failedRead ∨ c.Ahead ∨ ¬ c.recorded)

/-- The guarantees stated on calls. G5, G8 and what gets an error follow from
them. G10 and G11 are in `Library.lean`. -/
structure Meets : Prop where
  sound : Sound calls
  complete : Complete calls
  grounded : Grounded calls
  latest : Latest calls
  noGuesses : NoGuesses calls
  decides : Decides calls
  saysWhenToRetry : SaysWhenToRetry calls

variable {calls}

/-- From G1 and G2: no verdict is given on a subject that is contradictory in
what the check read. -/
theorem contradictory_not_answered (g1 : Sound calls) (g2 : Complete calls) {c : Call}
    (hc : calls c) {R : Nat} (h : c.reads.Contradictory c.question.set c.question.subject) :
    ¬ c.result.AnswersAt R := by
  rintro (member | notMember)
  · exact h.2 (g1 c hc R member)
  · exact g2 c hc R notMember h.1

/-- From G1 and G2: a contradictory subject gets an error. -/
theorem contradictory_gets_error (g1 : Sound calls) (g2 : Complete calls) {c : Call}
    (hc : calls c) (h : c.reads.Contradictory c.question.set c.question.subject) :
    ∃ retry, c.result = .error retry :=
  Result.error_of_unanswered fun _ => contradictory_not_answered g1 g2 hc h

/-- From G4: with no `R` at or after the floor, the check gets an error. -/
theorem token_ahead_gets_error (g4 : Latest calls) {c : Call} (hc : calls c)
    (ahead : ¬ c.Accepts) : ∃ retry, c.result = .error retry :=
  Result.error_of_unanswered fun R a => ahead ⟨R, g4 c hc R a⟩

/-- A1: every check at `R` reads the one view `S R`. -/
def OneView (calls : Call → Prop) (S : Nat → Snapshot) : Prop :=
  ∀ c, calls c → ∀ R, c.revision = some R → c.reads = S R

/-- From G1, G2, G4 and A1: a verdict is about the closure at its revision. -/
theorem view_verdict {S : Nat → Snapshot} (a1 : OneView calls S) (g1 : Sound calls)
    (g2 : Complete calls) (g4 : Latest calls) {c : Call} (hc : calls c) {R : Nat} :
    (c.result = .member R → (S R).In c.question.set c.question.subject) ∧
      (c.result = .notMember R → (S R).Out c.question.set c.question.subject) :=
  ⟨fun h => a1 c hc R (g4 c hc R (.inl h)).1 ▸ g1 c hc R h,
    fun h => a1 c hc R (g4 c hc R (.inr h)).1 ▸ g2 c hc R h⟩

/-- From G3, G4 and A1: the grounds are grounds at the verdict's revision. -/
theorem view_grounds {S : Nat → Snapshot} (a1 : OneView calls S) (g3 : Grounded calls)
    (g4 : Latest calls) {c : Call} (hc : calls c) {R : Nat} (member : c.result = .member R) :
    (S R).Grounds c.question.set c.question.subject c.grounds :=
  a1 c hc R (g4 c hc R (.inl member)).1 ▸ (g3 c hc R member).2 _ c.completes

/-- G5: two verdicts on one subjectset and subject at one revision are equal. -/
theorem repeatable {S : Nat → Snapshot} (a1 : OneView calls S) (g1 : Sound calls)
    (g2 : Complete calls) (g4 : Latest calls)
    {c₁ c₂ : Call} (h₁ : calls c₁) (h₂ : calls c₂)
    (set : c₁.question.set = c₂.question.set)
    (subject : c₁.question.subject = c₂.question.subject) {R : Nat}
    (a₁ : c₁.result.AnswersAt R) (a₂ : c₂.result.AnswersAt R) : c₁.result = c₂.result := by
  have v₁ := view_verdict a1 g1 g2 g4 h₁ (R := R)
  have v₂ := view_verdict a1 g1 g2 g4 h₂ (R := R)
  rw [set, subject] at v₁
  rcases a₁ with a₁ | a₁ <;> rcases a₂ with a₂ | a₂
  · rw [a₁, a₂]
  · exact ((S R).not_in_and_out _ _ ⟨v₁.1 a₁, v₂.2 a₂⟩).elim
  · exact ((S R).not_in_and_out _ _ ⟨v₂.1 a₂, v₁.2 a₁⟩).elim
  · rw [a₁, a₂]

/-- G8: a verdict on a question whose floor is a write's revision `w` is given at
some revision from `w` on, and is true of what the check read. What the view there
holds of the write is in `Timeline.lean`. -/
theorem takes_write_into_account (g1 : Sound calls) (g2 : Complete calls)
    (g4 : Latest calls) {c : Call} (hc : calls c) {w : Nat} (z : c.question.floor = some w)
    {R : Nat} (a : c.result.AnswersAt R) :
    w ≤ R ∧ (c.result = .member R ∧ c.reads.In c.question.set c.question.subject ∨
      c.result = .notMember R ∧ c.reads.Out c.question.set c.question.subject) := by
  refine ⟨(g4 c hc R a).2 w z, ?_⟩
  rcases a with a | a
  · exact .inl ⟨a, g1 c hc R a⟩
  · exact .inr ⟨a, g2 c hc R a⟩

/-- From G2 and G3: a subject that is in gets an error when no facts the reads
returned are grounds in every completion. -/
theorem ungrounded_gets_error (g2 : Complete calls) (g3 : Grounded calls) {c : Call}
    (hc : calls c) (isIn : c.reads.In c.question.set c.question.subject)
    (ungrounded : ¬ ∃ g, c.got.Cites c.question.set c.question.subject g) :
    ∃ retry, c.result = .error retry := by
  refine Result.error_of_unanswered fun R a => ?_
  rcases a with a | a
  · exact ungrounded ⟨_, g3 c hc R a⟩
  · exact c.reads.not_in_and_out _ _ ⟨isIn, g2 c hc R a⟩

/-- From G6: when two completions of what the reads gave disagree, the check
gets an error. -/
theorem differing_completions_get_error (g6 : NoGuesses calls) {c : Call} (hc : calls c)
    {S T : Snapshot} (hS : S.Completes c.got) (hT : T.Completes c.got)
    (isIn : S.In c.question.set c.question.subject)
    (isOut : T.Out c.question.set c.question.subject) : ∃ retry, c.result = .error retry := by
  refine Result.error_of_unanswered fun R a => ?_
  rcases a with a | a
  · exact T.not_in_and_out _ _ ⟨(g6 c hc).1 R a T hT, isOut⟩
  · exact S.not_in_and_out _ _ ⟨isIn, (g6 c hc).2.1 R a S hS⟩

/-- From G6: when the subject is contradictory in some completion of what the
reads gave, the check gets an error. -/
theorem contradictory_completion_gets_error (g6 : NoGuesses calls) {c : Call} (hc : calls c)
    {S : Snapshot} (hS : S.Completes c.got)
    (h : S.Contradictory c.question.set c.question.subject) : ∃ retry, c.result = .error retry := by
  refine Result.error_of_unanswered fun R a => ?_
  rcases a with a | a
  · exact h.2 ((g6 c hc).1 R a S hS)
  · exact (g6 c hc).2.1 R a S hS h.1

/-- From G6: a limit passed before a verdict gets an error. -/
theorem limit_gets_error (g6 : NoGuesses calls) {c : Call} (hc : calls c)
    (limited : c.limited) : ∃ retry, c.result = .error retry :=
  Result.error_of_unanswered fun R a => ((g6 c hc).2.2 R a).1 limited

/-- From G6 and G14: an event that can't be recorded gets an error that says to
retry. -/
theorem unrecorded_says_retry (g6 : NoGuesses calls) (g14 : SaysWhenToRetry calls) {c : Call}
    (hc : calls c) (unrecorded : ¬ c.recorded) : c.result = .error true := by
  obtain ⟨retry, h⟩ := Result.error_of_unanswered fun R a =>
    unrecorded ((g6 c hc).2.2 R a).2
  rw [h, (g14 c hc retry h).2 (.inr (.inr unrecorded))]

/-- From G4 and G14: with the floor ahead of the latest, the error says to
retry. -/
theorem token_ahead_says_retry (g4 : Latest calls) (g14 : SaysWhenToRetry calls) {c : Call}
    (hc : calls c) (ahead : c.Ahead) : c.result = .error true := by
  obtain ⟨retry, h⟩ := token_ahead_gets_error g4 hc ahead.not_accepts
  rw [h, (g14 c hc retry h).2 (.inr (.inl ahead))]

/-- From G14: with no failed read, no floor ahead of the latest and the event
recorded, an error says not to retry, one for a latest that read as bad data
included. -/
theorem lasting_error_says_no_retry (g14 : SaysWhenToRetry calls) {c : Call} (hc : calls c)
    (reads : ¬ c.failedRead) (ahead : ¬ c.Ahead) (recorded : c.recorded)
    {retry : Bool} (h : c.result = .error retry) : retry = false := by
  refine Bool.eq_false_iff.2 fun yes => ?_
  rcases (g14 c hc retry h).1 yes with failed | late | unrecorded
  · exact reads failed
  · exact ahead late
  · exact unrecorded recorded

/-- From G2 and G9: a subject the reads decide is in gets member, whatever
failed besides. -/
theorem decided_in_answers_member (g2 : Complete calls) (g9 : Decides calls) {c : Call}
    (hc : calls c) {R : Nat} (at_ : c.revision = some R)
    (accepts : c.question.Accepts R) (limit : ¬ c.limited) (recorded : c.recorded)
    (h : c.got.DecidedIn c.question.set c.question.subject) :
    c.result = .member R := by
  rcases g9 c hc R (.inl h) at_ accepts limit recorded with a | a
  · exact a
  · exact absurd (c.reads.in_upper (Reads.decidedIn_in c.completes h)) (g2 c hc _ a)

/-- From G1 and G9: a subject the reads decide is out gets not member,
whatever failed besides. -/
theorem decided_out_answers_not_member (g1 : Sound calls) (g9 : Decides calls) {c : Call}
    (hc : calls c) {R : Nat} (at_ : c.revision = some R)
    (accepts : c.question.Accepts R) (limit : ¬ c.limited) (recorded : c.recorded)
    (h : c.got.DecidedOut c.question.set c.question.subject) :
    c.result = .notMember R := by
  rcases g9 c hc R (.inr h) at_ accepts limit recorded with a | a
  · exact absurd (c.reads.in_upper (g1 c hc _ a)) (Reads.decidedOut_out c.completes h)
  · exact a

/-- From G2 and G9: when nothing fails and there is an `R` at or after the floor,
a subject that is in gets member. -/
theorem answers_member (g2 : Complete calls) (g9 : Decides calls) {c : Call}
    (hc : calls c) (clear : c.clear) {R : Nat} (at_ : c.revision = some R)
    (accepts : c.question.Accepts R)
    (h : c.reads.In c.question.set c.question.subject) :
    c.result = .member R := by
  obtain ⟨reads, data, limit, recorded⟩ := clear
  refine decided_in_answers_member g2 g9 hc at_ accepts limit recorded ?_
  rw [c.unknown reads data]
  exact (c.reads.decidedIn_of _ _).2 h

/-- From G1 and G9: when nothing fails and there is an `R` at or after the floor,
a subject that is out gets not member. -/
theorem answers_not_member (g1 : Sound calls) (g9 : Decides calls) {c : Call}
    (hc : calls c) (clear : c.clear) {R : Nat} (at_ : c.revision = some R)
    (accepts : c.question.Accepts R)
    (h : c.reads.Out c.question.set c.question.subject) :
    c.result = .notMember R := by
  obtain ⟨reads, data, limit, recorded⟩ := clear
  refine decided_out_answers_not_member g1 g9 hc at_ accepts limit recorded ?_
  rw [c.unknown reads data]
  exact (c.reads.decidedOut_of _ _).2 h

/-- When a read failed and the subject is in under every completion, though the
reads don't decide it, the guarantees allow member, citing grounds, and an
error that says to retry, and nothing else. -/
theorem member_or_retry {c : Call}
    (isIn : ∀ S : Snapshot, S.Completes c.got → S.In c.question.set c.question.subject)
    (undecided : ¬ c.got.Decides c.question.set c.question.subject) (failed : c.failedRead)
    {R : Nat} (at_ : c.revision = some R)
    (accepts : c.question.Accepts R) (limit : ¬ c.limited) (recorded : c.recorded) :
    Meets (· = c) ↔ c.result = .member R ∧ c.Cites ∨ c.result = .error true := by
  constructor
  · intro meets
    cases h : c.result with
    | member T =>
      obtain rfl : T = R := Option.some.inj ((meets.latest c rfl T (.inl h)).1.symm.trans at_)
      exact .inl ⟨rfl, meets.grounded c rfl T h⟩
    | notMember T =>
      exact (c.reads.not_in_and_out _ _ ⟨isIn _ c.completes, meets.complete c rfl T h⟩).elim
    | error retry => exact .inr (by rw [(meets.saysWhenToRetry c rfl retry h).2 (.inl failed)])
  · intro h
    have cites : ∀ T, c.result = .member T → c.Cites := by
      intro T member
      rcases h with h | h
      · exact h.2
      · cases h.symm.trans member
    replace h := h.imp_left And.left
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro c rfl
    · exact fun _ _ => isIn _ c.completes
    · intro T no
      rcases h with h | h <;> cases h.symm.trans no
    · exact cites
    · intro T a
      rcases h with h | h <;> rcases a with a | a <;> cases h.symm.trans a
      exact ⟨at_, accepts⟩
    · refine ⟨fun _ _ => isIn, fun T no => ?_, fun _ _ => ⟨limit, recorded⟩⟩
      rcases h with h | h <;> cases h.symm.trans no
    · exact fun _ decides => absurd decides undecided
    · intro retry e
      rcases h with h | h <;> cases h.symm.trans e
      exact ⟨fun _ => .inl failed, fun _ => rfl⟩

open Classical in
/-- The result that meets the guarantees in the circumstances of `c`, whose own
result is ignored. -/
noncomputable def answer (c : Call) : Result :=
  if c.got.Decides c.question.set c.question.subject ∧ c.Accepts ∧ ¬ c.limited ∧ c.recorded then
    if c.got.DecidedIn c.question.set c.question.subject then .member (c.revision.getD 0)
    else .notMember (c.revision.getD 0)
  else .error (decide (c.failedRead ∨ c.Ahead ∨ ¬ c.recorded))

open Classical in
/-- The grounds that go with `answer c`, among the facts the reads returned. -/
noncomputable def cited (c : Call) : List (Subjectset × Subject) :=
  if h : c.got.DecidedIn c.question.set c.question.subject then
    Classical.choose (Reads.grounds_of_decidedIn h)
  else []

theorem cited_spec (c : Call) (isIn : c.got.DecidedIn c.question.set c.question.subject) :
    c.got.Cites c.question.set c.question.subject (cited c) := by
  rw [cited, dite_eq_left isIn]
  exact Classical.choose_spec (Reads.grounds_of_decidedIn isIn)

open Classical in
/-- The guarantees can be met together, by calls in every circumstance: any
question, revision, reads and failures. -/
theorem can_be_met : ∃ calls, Meets calls ∧
    ∀ c : Call, ∃ r g, calls { c with result := r, grounds := g } := by
  refine ⟨fun c => c.result = answer c ∧ c.grounds = cited c, ?_,
    fun c => ⟨answer c, cited c, rfl, rfl⟩⟩
  have verdict : ∀ c : Call, c.result = answer c → ∀ R, c.result.AnswersAt R →
      (c.revision = some R ∧ c.question.Accepts R) ∧ ¬ c.limited ∧ c.recorded ∧
        (c.result = .member R → c.got.DecidedIn c.question.set c.question.subject) ∧
        (c.result = .notMember R → c.got.DecidedOut c.question.set c.question.subject) := by
    intro c h R a
    unfold answer at h
    split at h
    next ok =>
      obtain ⟨decides, ⟨T, at_, accepts⟩, limit, recorded⟩ := ok
      rw [at_] at h
      simp only [Option.getD_some] at h
      split at h
      next isIn =>
        rw [h] at a ⊢
        rcases a with a | a <;> cases a
        exact ⟨⟨at_, accepts⟩, limit, recorded, fun _ => isIn, nofun⟩
      next notIn =>
        rw [h] at a ⊢
        rcases a with a | a <;> cases a
        exact ⟨⟨at_, accepts⟩, limit, recorded, nofun, fun _ => decides.resolve_left notIn⟩
    next => rcases a with a | a <;> cases h.symm.trans a
  have noGuesses : NoGuesses fun c => c.result = answer c ∧ c.grounds = cited c := fun c h =>
    ⟨fun R a S hS => Reads.decidedIn_in hS ((verdict c h.1 R (.inl a)).2.2.2.1 a),
      fun R a S hS => Reads.decidedOut_out hS ((verdict c h.1 R (.inr a)).2.2.2.2 a),
      fun R a => ⟨(verdict c h.1 R a).2.1, (verdict c h.1 R a).2.2.1⟩⟩
  refine ⟨fun c h R a => (noGuesses c h).1 R a _ c.completes,
    fun c h R a => (noGuesses c h).2.1 R a _ c.completes,
    fun c h R a => ?_, fun c h R a => (verdict c h.1 R a).1, noGuesses,
    fun c ⟨h, _⟩ R decides at_ accepts limit recorded => ?_, fun c ⟨h, _⟩ retry e => ?_⟩
  · have isIn := (verdict c h.1 R (.inl a)).2.2.2.1 a
    unfold Call.Cites
    rw [h.2]
    exact cited_spec c isIn
  · change c.result = answer c at h
    rw [h, answer, ite_eq_left ⟨decides, ⟨R, at_, accepts⟩, limit, recorded⟩, at_]
    simp only [Option.getD_some]
    split
    · exact .inl rfl
    · exact .inr rfl
  · change c.result = answer c at h
    unfold answer at h
    split at h
    next => split at h <;> cases h.symm.trans e
    next =>
      cases h.symm.trans e
      exact decide_eq_true_iff

end SungmaCheck.Guarantees
