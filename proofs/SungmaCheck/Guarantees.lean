import SungmaCheck.Closure

/-!
# Guarantees

The guarantees of `docs/assume-guarantee.md`, stated over calls with no
evaluator in sight. A call is judged against what it read. That is the snapshot
at its revision once the revision is settled. A guarantee about a settled revision
takes that as given, as `c.reads = S R`.
-/

namespace SungmaCheck.Guarantees

structure Question where
  set : Subjectset
  subject : Subject
  token : Option Nat

/-- The token, if there is one, isn't ahead of `R`. -/
def Question.Accepts (q : Question) (R : Nat) : Prop := ∀ z, q.token = some z → z ≤ R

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
  /-- The latest revision the store reported when the check started. -/
  latest : Nat
  /-- The snapshot of the writes the check's reads saw. A write that overlaps
  the check may be missing from it. A read that failed or was skipped counts as
  what it would have returned, so an empty `reads` says the store was empty. -/
  reads : Snapshot
  /-- Nothing failed: no read fails, Check detects no bad data, it passes no
  limit, and the event is recorded. -/
  clear : Prop
  result : Result

variable (calls : Call → Prop)

/-- G1. -/
def Sound : Prop :=
  ∀ c, calls c → ∀ R, c.result = .member R → c.reads.In c.question.set c.question.subject

/-- G2. -/
def Complete : Prop :=
  ∀ c, calls c → ∀ R, c.result = .notMember R → c.reads.Out c.question.set c.question.subject

/-- G4. -/
def Latest : Prop :=
  ∀ c, calls c → ∀ R, c.result.AnswersAt R → R = c.latest ∧ c.question.Accepts R

/-- G9. -/
def Decides : Prop :=
  ∀ c, calls c → c.clear → c.question.Accepts c.latest →
    ¬ c.reads.Contradictory c.question.set c.question.subject →
      c.result.AnswersAt c.latest

/-- The guarantees modelled so far. An evaluator also owes G3, G6, G7 and
G11, which aren't stated here. -/
def Meets : Prop := Sound calls ∧ Complete calls ∧ Latest calls ∧ Decides calls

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

/-- From G4: a token ahead of the latest revision gets an error. -/
theorem token_ahead_gets_error (g4 : Latest calls) {c : Call} (hc : calls c)
    (ahead : ¬ c.question.Accepts c.latest) : ∃ retry, c.result = .error retry := by
  refine Result.error_of_unanswered fun R a => ?_
  obtain ⟨rfl, accepts⟩ := g4 c hc R a
  exact ahead accepts

/-- From G1 and G2: at a settled revision, a verdict is about the closure at
that revision. -/
theorem settled_verdict {S : Nat → Snapshot} (g1 : Sound calls) (g2 : Complete calls)
    {c : Call} (hc : calls c) {R : Nat} (settled : c.reads = S R) :
    (c.result = .member R → (S R).In c.question.set c.question.subject) ∧
      (c.result = .notMember R → (S R).Out c.question.set c.question.subject) :=
  settled ▸ ⟨g1 c hc R, g2 c hc R⟩

/-- G5: two verdicts on one subjectset and subject at one settled revision are
equal. -/
theorem repeatable {S : Nat → Snapshot} (g1 : Sound calls) (g2 : Complete calls)
    {c₁ c₂ : Call} (h₁ : calls c₁) (h₂ : calls c₂)
    (set : c₁.question.set = c₂.question.set)
    (subject : c₁.question.subject = c₂.question.subject) {R : Nat}
    (settled₁ : c₁.reads = S R) (settled₂ : c₂.reads = S R)
    (a₁ : c₁.result.AnswersAt R) (a₂ : c₂.result.AnswersAt R) : c₁.result = c₂.result := by
  have v₁ := settled_verdict g1 g2 h₁ settled₁
  have v₂ := settled_verdict g1 g2 h₂ settled₂
  rw [set, subject] at v₁
  rcases a₁ with a₁ | a₁ <;> rcases a₂ with a₂ | a₂
  · rw [a₁, a₂]
  · exact ((S R).not_in_and_out _ _ ⟨v₁.1 a₁, v₂.2 a₂⟩).elim
  · exact ((S R).not_in_and_out _ _ ⟨v₂.1 a₂, v₁.2 a₁⟩).elim
  · rw [a₁, a₂]

/-- G8: a verdict on a question carrying a write's revision `w` as its token is
given at some revision from `w` on, and is true of what the check read. That
what it read includes the write is A1 and P5, which `Timeline.lean` models
apart from calls. -/
theorem takes_write_into_account (g1 : Sound calls) (g2 : Complete calls)
    (g4 : Latest calls) {c : Call} (hc : calls c) {w : Nat} (z : c.question.token = some w)
    {R : Nat} (a : c.result.AnswersAt R) :
    w ≤ R ∧ (c.result = .member R ∧ c.reads.In c.question.set c.question.subject ∨
      c.result = .notMember R ∧ c.reads.Out c.question.set c.question.subject) := by
  refine ⟨(g4 c hc R a).2 w z, ?_⟩
  rcases a with a | a
  · exact .inl ⟨a, g1 c hc R a⟩
  · exact .inr ⟨a, g2 c hc R a⟩

/-- From G1 and G9: when nothing fails and the token isn't ahead, a subject
that is in gets member. -/
theorem answers_member (meets : Meets calls) {c : Call} (hc : calls c) (clear : c.clear)
    (accepts : c.question.Accepts c.latest)
    (h : c.reads.In c.question.set c.question.subject) :
    c.result = .member c.latest := by
  rcases meets.2.2.2 c hc clear accepts (fun no => no.2 h) with a | a
  · exact a
  · exact absurd (c.reads.in_upper h) (meets.2.1 c hc _ a)

/-- From G1, G2 and G9: when nothing fails and the token isn't ahead, a subject
that is out gets not member. -/
theorem answers_not_member (meets : Meets calls) {c : Call} (hc : calls c) (clear : c.clear)
    (accepts : c.question.Accepts c.latest)
    (h : c.reads.Out c.question.set c.question.subject) :
    c.result = .notMember c.latest := by
  rcases meets.2.2.2 c hc clear accepts (fun no => h no.1) with a | a
  · exact absurd (c.reads.in_upper (meets.1 c hc _ a)) h
  · exact a

open Classical in
noncomputable def answer (q : Question) (latest : Nat) (reads : Snapshot) (clear : Prop) : Call :=
  { question := q
    latest := latest
    reads := reads
    clear := clear
    result :=
      if clear ∧ q.Accepts latest ∧ ¬ reads.Contradictory q.set q.subject then
        if reads.In q.set q.subject then .member latest else .notMember latest
      else .error true }

/-- The guarantees can be met together, whatever the latest revision and what
the check read, by calls that give a verdict on every question whose subject
isn't contradictory, when nothing fails and the token isn't ahead. -/
theorem can_be_met :
    ∃ calls, Meets calls ∧
      ∀ q latest reads, ∃ c, calls c ∧ c.question = q ∧ c.latest = latest ∧
        c.reads = reads ∧ c.clear := by
  refine ⟨fun c => ∃ q latest reads clear, c = answer q latest reads clear, ⟨?_, ?_, ?_, ?_⟩,
    fun q latest reads => ⟨answer q latest reads True, ⟨q, latest, reads, True, rfl⟩, rfl, rfl,
      rfl, trivial⟩⟩
  · rintro _ ⟨q, latest, reads, clear, rfl⟩ R h
    simp only [answer] at h ⊢
    (repeat' split at h) <;> cases h
    assumption
  · rintro _ ⟨q, latest, reads, clear, rfl⟩ R h
    simp only [answer] at h ⊢
    (repeat' split at h) <;> cases h
    rename_i settled no
    exact fun up => settled.2.2 ⟨up, no⟩
  · rintro _ ⟨q, latest, reads, clear, rfl⟩ R h
    simp only [answer, Result.AnswersAt] at h ⊢
    (repeat' split at h) <;> rcases h with h | h <;> cases h <;>
      exact ⟨rfl, (‹_ ∧ q.Accepts _ ∧ _›).2.1⟩
  · rintro _ ⟨q, latest, reads, clear, rfl⟩ h accepts settled
    simp only [answer] at h accepts settled ⊢
    rw [ite_eq_left ⟨h, accepts, settled⟩]
    split
    · exact .inl rfl
    · exact .inr rfl

end SungmaCheck.Guarantees
