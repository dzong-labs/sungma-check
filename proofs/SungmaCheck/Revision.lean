import SungmaCheck.Evaluator

/-!
# Choosing `R`

The step before any read in `docs/check-assume-guarantee.md`: Check asks the store
for its latest revision once the check has started, and reads at that. Instants are
of actual time.
-/

namespace SungmaCheck.Revision

inductive Choice where
  | read (R : Nat)
  | ahead (latest : Nat)
  | unreachable
  | badData
  deriving DecidableEq

def Choice.revision : Choice → Option Nat
  | .read R => some R
  | .ahead latest => some latest
  | _ => none

/-- G14: whether the error given with nothing to read at says to retry. -/
def Choice.retry : Choice → Bool
  | .badData => false
  | _ => true

def choose (floor : Option Nat) : Read Nat → Choice
  | .ok latest => if floor.any (latest < ·) then .ahead latest else .read latest
  | .failed => .unreachable
  | .bad => .badData

/-! ## Assumptions -/

/-- `acked r t`: a write at revision `r` was acknowledged at `t`. -/
abbrev Acks := Nat → Nat → Prop

/-- A5: `l`, the answer to an ask made at `q`, is at or after every write
acknowledged before it. -/
def Covers (acked : Acks) (l q : Nat) : Prop := ∀ r t, acked r t → t < q → r ≤ l

/-- A5: the latest never goes back, so the answer to a later ask is at or after that
to an earlier one. -/
def Forward (earlier later : Read Nat) : Prop := ∀ l k, earlier = .ok l → later = .ok k → l ≤ k

/-! ## G4 -/

variable {acked : Acks} {start R l : Nat} {floor : Option Nat} {reply : Read Nat}

/-- G4: `R` is what the store reported. -/
theorem chosen_latest (h : choose floor reply = .read R) : reply = .ok R := by
  cases reply with
  | ok latest =>
    simp only [choose] at h
    split at h <;> cases h
    rfl
  | failed => cases h
  | bad => cases h

/-- G4: never before the floor. -/
theorem floor_held {z : Nat} (h : choose (some z) reply = .read R) : z ≤ R := by
  cases chosen_latest h
  simp only [choose] at h
  split at h
  next => cases h
  next no => simpa using no

/-- G4: `R` takes in every write acknowledged before the check started, at `start`,
with a floor or without one. Rests on A5 alone. -/
theorem takes_in_all_before_start (a5 : ∀ l, reply = .ok l → ∃ q, start ≤ q ∧ Covers acked l q)
    (h : choose floor reply = .read R) {r t : Nat} (ack : acked r t) (before : t < start) :
    r ≤ R := by
  obtain ⟨q, order, covers⟩ := a5 R (chosen_latest h)
  exact covers r t ack (Nat.lt_of_lt_of_le before order)

theorem latest_read : choose none (.ok l) = .read l := rfl

/-- G4: a floor ahead of what the store reports gets no revision to read at. -/
theorem floor_ahead {z : Nat} (behind : l < z) : choose (some z) (.ok l) = .ahead l := by
  simp [choose, behind]

/-- G4: and only such a floor does. -/
theorem ahead_latest (h : choose floor reply = .ahead l) :
    reply = .ok l ∧ ∃ z, floor = some z ∧ l < z := by
  cases reply with
  | ok latest =>
    simp only [choose] at h
    split at h <;> cases h
    next yes =>
      cases floor with
      | none => cases yes
      | some z => exact ⟨rfl, z, rfl, by simpa using yes⟩
  | failed => cases h
  | bad => cases h

/-- G4: nor does a latest that can't be read. -/
theorem latest_unread : choose floor .failed = .unreachable := rfl

/-- G4: nor one that reads as bad data. -/
theorem latest_bad : choose floor .bad = .badData := rfl

end SungmaCheck.Revision
