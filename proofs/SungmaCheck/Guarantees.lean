import SungmaCheck.Closure

/-!
# Guarantees

The guarantees of `docs/assume-guarantee.md`, stated over calls with no
evaluator in sight. `S` gives the snapshot at each revision, which takes P1–P4,
A1 and A2 as given.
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
  /-- The latest revision when the check started. -/
  latest : Nat
  /-- Nothing failed: no read fails, Check detects no bad data, it passes no
  limit, and the event is recorded. -/
  clear : Prop
  result : Result

variable (S : Nat → Snapshot) (calls : Call → Prop)

/-- G1. -/
def Sound : Prop :=
  ∀ c, calls c → ∀ R, c.result = .member R → (S R).In c.question.set c.question.subject

/-- G2. -/
def Complete : Prop :=
  ∀ c, calls c → ∀ R, c.result = .notMember R → (S R).Out c.question.set c.question.subject

/-- G4. -/
def Latest : Prop :=
  ∀ c, calls c → ∀ R, c.result.AnswersAt R → R = c.latest ∧ c.question.Accepts R

/-- G9. -/
def Decides : Prop :=
  ∀ c, calls c → c.clear → c.question.Accepts c.latest →
    ¬ (S c.latest).Contradictory c.question.set c.question.subject →
      c.result.AnswersAt c.latest

/-- The guarantees modelled so far. An evaluator also owes G3, G6, G7 and
G11, which aren't stated here. -/
def Meets : Prop := Sound S calls ∧ Complete S calls ∧ Latest calls ∧ Decides S calls

variable {S calls}

/-- From G1 and G2: no answer is given at a revision where the subject is
contradictory. -/
theorem contradictory_not_answered (g1 : Sound S calls) (g2 : Complete S calls) {c : Call}
    (hc : calls c) {R : Nat} (h : (S R).Contradictory c.question.set c.question.subject) :
    ¬ c.result.AnswersAt R := by
  rintro (member | notMember)
  · exact h.2 (g1 c hc R member)
  · exact g2 c hc R notMember h.1

/-- From G1, G2 and G4: a subject that is contradictory at the latest revision
gets an error. -/
theorem contradictory_gets_error (g1 : Sound S calls) (g2 : Complete S calls)
    (g4 : Latest calls) {c : Call} (hc : calls c)
    (h : (S c.latest).Contradictory c.question.set c.question.subject) :
    ∃ retry, c.result = .error retry := by
  refine Result.error_of_unanswered fun R a => ?_
  cases (g4 c hc R a).1
  exact contradictory_not_answered g1 g2 hc h a

/-- From G4: a token ahead of the latest revision gets an error. -/
theorem token_ahead_gets_error (g4 : Latest calls) {c : Call} (hc : calls c)
    (ahead : ¬ c.question.Accepts c.latest) : ∃ retry, c.result = .error retry := by
  refine Result.error_of_unanswered fun R a => ?_
  obtain ⟨rfl, accepts⟩ := g4 c hc R a
  exact ahead accepts

/-- G5: two answers to one subjectset and subject at one revision are equal. -/
theorem repeatable (g1 : Sound S calls) (g2 : Complete S calls) {c₁ c₂ : Call}
    (h₁ : calls c₁) (h₂ : calls c₂) (set : c₁.question.set = c₂.question.set)
    (subject : c₁.question.subject = c₂.question.subject) {R : Nat}
    (a₁ : c₁.result.AnswersAt R) (a₂ : c₂.result.AnswersAt R) : c₁.result = c₂.result := by
  have differ : ∀ c d, calls c → calls d → c.question.set = d.question.set →
      c.question.subject = d.question.subject → c.result = .member R →
      d.result = .notMember R → False := by
    intro c d hc hd set subject member notMember
    have inside := g1 c hc R member
    rw [set, subject] at inside
    exact (S R).not_in_and_out _ _ ⟨inside, g2 d hd R notMember⟩
  rcases a₁ with a₁ | a₁ <;> rcases a₂ with a₂ | a₂
  · rw [a₁, a₂]
  · exact (differ _ _ h₁ h₂ set subject a₁ a₂).elim
  · exact (differ _ _ h₂ h₁ set.symm subject.symm a₂ a₁).elim
  · rw [a₁, a₂]

/-- G8: an answer to a question carrying a write's revision `w` as its token
is the membership at some revision from `w` on. -/
theorem takes_write_into_account (g1 : Sound S calls) (g2 : Complete S calls)
    (g4 : Latest calls) {c : Call} (hc : calls c) {w : Nat} (z : c.question.token = some w)
    {R : Nat} (a : c.result.AnswersAt R) :
    w ≤ R ∧ (c.result = .member R ∧ (S R).In c.question.set c.question.subject ∨
      c.result = .notMember R ∧ (S R).Out c.question.set c.question.subject) := by
  refine ⟨(g4 c hc R a).2 w z, ?_⟩
  rcases a with a | a
  · exact .inl ⟨a, g1 c hc R a⟩
  · exact .inr ⟨a, g2 c hc R a⟩

/-- From G1 and G9: when nothing fails and the token isn't ahead, a subject
that is in is answered member. -/
theorem answers_member (meets : Meets S calls) {c : Call} (hc : calls c) (clear : c.clear)
    (accepts : c.question.Accepts c.latest)
    (h : (S c.latest).In c.question.set c.question.subject) :
    c.result = .member c.latest := by
  rcases meets.2.2.2 c hc clear accepts (fun no => no.2 h) with a | a
  · exact a
  · exact absurd ((S c.latest).in_upper h) (meets.2.1 c hc _ a)

/-- From G1, G2 and G9: when nothing fails and the token isn't ahead, a subject
that is out is answered not member. -/
theorem answers_not_member (meets : Meets S calls) {c : Call} (hc : calls c) (clear : c.clear)
    (accepts : c.question.Accepts c.latest)
    (h : (S c.latest).Out c.question.set c.question.subject) :
    c.result = .notMember c.latest := by
  rcases meets.2.2.2 c hc clear accepts (fun no => h no.1) with a | a
  · exact absurd ((S c.latest).in_upper (meets.1 c hc _ a)) h
  · exact a

open Classical in
noncomputable def answer (S : Nat → Snapshot) (q : Question) (latest : Nat) (clear : Prop) : Call :=
  { question := q
    latest := latest
    clear := clear
    result :=
      if clear ∧ q.Accepts latest ∧ ¬ (S latest).Contradictory q.set q.subject then
        if (S latest).In q.set q.subject then .member latest else .notMember latest
      else .error true }

/-- The guarantees can be met together, whatever the latest revision, by calls
that, when nothing fails and the token isn't ahead, answer every question whose
subject isn't contradictory. -/
theorem can_be_met (S : Nat → Snapshot) :
    ∃ calls, Meets S calls ∧
      ∀ q latest, ∃ c, calls c ∧ c.question = q ∧ c.latest = latest ∧ c.clear := by
  refine ⟨fun c => ∃ q latest clear, c = answer S q latest clear, ⟨?_, ?_, ?_, ?_⟩,
    fun q latest => ⟨answer S q latest True, ⟨q, latest, True, rfl⟩, rfl, rfl, trivial⟩⟩
  · rintro _ ⟨q, latest, clear, rfl⟩ R h
    simp only [answer] at h ⊢
    (repeat' split at h) <;> cases h
    assumption
  · rintro _ ⟨q, latest, clear, rfl⟩ R h
    simp only [answer] at h ⊢
    (repeat' split at h) <;> cases h
    rename_i settled no
    exact fun up => settled.2.2 ⟨up, no⟩
  · rintro _ ⟨q, latest, clear, rfl⟩ R h
    simp only [answer, Result.AnswersAt] at h ⊢
    (repeat' split at h) <;> rcases h with h | h <;> cases h <;>
      exact ⟨rfl, (‹_ ∧ q.Accepts _ ∧ _›).2.1⟩
  · rintro _ ⟨q, latest, clear, rfl⟩ h accepts settled
    simp only [answer] at h accepts settled ⊢
    rw [ite_eq_left ⟨h, accepts, settled⟩]
    split
    · exact .inl rfl
    · exact .inr rfl

end SungmaCheck.Guarantees
