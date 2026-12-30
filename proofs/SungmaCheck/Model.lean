/-!
# Model

The closure of `docs/check-assume-guarantee.md` at one revision.
-/

namespace SungmaCheck

structure Resource where
  ns : String
  id : String
  deriving DecidableEq

structure Subjectset where
  object : Resource
  relation : String
  deriving DecidableEq

inductive Subject where
  | identity (name : String)
  | set (n : Subjectset)
  | resource (o : Resource)
  deriving DecidableEq

def Subject.names : Subject → Option Resource
  | .identity _ => none
  | .set n => some n.object
  | .resource o => some o

inductive Rewrite where
  | this
  | computed (q : String)
  | via (t q : String)
  | union (a b : Rewrite)
  | inter (a b : Rewrite)
  | excl (a b : Rewrite)
  deriving DecidableEq

/-- `rule R` and `facts R` at one revision `R`. -/
structure Snapshot where
  rule : Subjectset → Option Rewrite
  facts : Subjectset → Subject → Prop

/-- A value for every rewrite at every subjectset. As a guess, only its values
at the excluded sides of a `!` are read. -/
def Guess := Subjectset → Rewrite → Subject → Prop

instance : LE Guess := ⟨fun X Y => ∀ n e s, X n e s → Y n e s⟩

namespace Snapshot

variable (S : Snapshot)

def Counted (n : Subjectset) (s : Subject) : Prop := (S.rule n).isSome ∧ S.facts n s

/-- `s` is in the meaning of `e` at `n`, when each excluded side of a `!` is read
from the guess `X`. Being inductive, it is the smallest such meaning. -/
inductive Holds (X : Guess) : Subjectset → Rewrite → Subject → Prop where
  | fact {n s} : S.Counted n s → Holds X n .this s
  | nested {n m e s} : S.Counted n (.set m) → S.rule m = some e → Holds X m e s →
      Holds X n .this s
  | computed {n q e s} : S.rule ⟨n.object, q⟩ = some e → Holds X ⟨n.object, q⟩ e s →
      Holds X n (.computed q) s
  | via {n t q u p e s} : S.Counted ⟨n.object, t⟩ u → u.names = some p →
      S.rule ⟨p, q⟩ = some e → Holds X ⟨p, q⟩ e s → Holds X n (.via t q) s
  | unionLeft {n a b s} : Holds X n a s → Holds X n (.union a b) s
  | unionRight {n a b s} : Holds X n b s → Holds X n (.union a b) s
  | inter {n a b s} : Holds X n a s → Holds X n b s → Holds X n (.inter a b) s
  | excl {n a b s} : Holds X n a s → ¬ X n b s → Holds X n (.excl a b) s

/-- What holds at `n` rests on a fact about `s` and on one under `n`'s own resource. -/
theorem Holds.has_facts {S : Snapshot} {X : Guess} {n : Subjectset} {e : Rewrite} {s : Subject}
    (h : S.Holds X n e s) : (∃ m, S.facts m s) ∧ ∃ r u, S.facts ⟨n.object, r⟩ u := by
  induction h with
  | fact h => exact ⟨⟨_, h.2⟩, _, _, h.2⟩
  | nested h _ _ ih => exact ⟨ih.1, _, _, h.2⟩
  | computed _ _ ih => exact ih
  | via h _ _ _ ih => exact ⟨ih.1, _, _, h.2⟩
  | unionLeft _ ih => exact ih
  | unionRight _ ih => exact ih
  | inter _ _ ih _ => exact ih
  | excl _ _ ih => exact ih

/-- Γ: the sets that result from the guess `X`, excluded sides included. -/
def gamma (X : Guess) : Guess := fun n e s => S.Holds X n e s

/-- The least fixpoint of Γ∘Γ, as the meet of its pre-fixpoints. -/
def lower : Guess := fun n e s => ∀ X : Guess, S.gamma (S.gamma X) ≤ X → X n e s

def upper : Guess := S.gamma S.lower

/-- `s` is in the value `X` gives `n`'s own rewrite. -/
def Member (X : Guess) (n : Subjectset) (s : Subject) : Prop :=
  ∃ e, S.rule n = some e ∧ X n e s

def In (n : Subjectset) (s : Subject) : Prop := S.Member S.lower n s

def Upper (n : Subjectset) (s : Subject) : Prop := S.Member S.upper n s

def Out (n : Subjectset) (s : Subject) : Prop := ¬ S.Upper n s

def Contradictory (n : Subjectset) (s : Subject) : Prop := S.Upper n s ∧ ¬ S.In n s

/-- The document's table, read from a candidate set for every subjectset. -/
def Table (T : Subjectset → Subject → Prop) (n : Subjectset) (s : Subject) : Rewrite → Prop
  | .this => S.Counted n s ∨ ∃ m, S.Counted n (.set m) ∧ T m s
  | .computed q => T ⟨n.object, q⟩ s
  | .via t q => ∃ u p, S.Counted ⟨n.object, t⟩ u ∧ u.names = some p ∧ T ⟨p, q⟩ s
  | .union a b => Table T n s a ∨ Table T n s b
  | .inter a b => Table T n s a ∧ Table T n s b
  | .excl a b => Table T n s a ∧ ¬ Table T n s b

def Solves (T : Subjectset → Subject → Prop) : Prop :=
  ∀ n s, T n s ↔ ∃ e, S.rule n = some e ∧ S.Table T n s e

end Snapshot

end SungmaCheck
