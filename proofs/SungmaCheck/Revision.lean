/-!
# Choosing `R`

The step before any read in `docs/check-assume-guarantee.md`: the floor, `Δ`, and
when Check asks the store for its latest revision. Instants are of actual time.
-/

namespace SungmaCheck.Revision

/-- The last ask that got an answer: what Check's timer read before it asked, and
the answer. -/
structure Asked where
  mark : Nat
  answer : Nat

structure Memory where
  /-- The newest revision it knows of, zero before the first write. -/
  newest : Nat
  asked : Option Asked

def Memory.fresh : Memory := ⟨0, none⟩

/-- The age of the last ask stands: hearing of a revision some other way isn't
asking. -/
def Memory.hear (m : Memory) (r : Nat) : Memory := { m with newest := max m.newest r }

/-- The store answers `l` to an ask made after the timer read `mark`. Checks may ask
at once, so an answer can come after one to a later ask, whose age then stands. -/
def Memory.answered (m : Memory) (mark l : Nat) : Memory :=
  ⟨max m.newest l, some (match m.asked with
    | some a => if mark ≤ a.mark then a else ⟨mark, l⟩
    | none => ⟨mark, l⟩)⟩

inductive Choice where
  | read (R : Nat)
  | ahead
  | unreachable
  deriving DecidableEq

def mustAsk (Δ now : Nat) (floor : Option Nat) (m : Memory) : Bool :=
  match floor, m.asked with
  | some z, some a => m.newest < z || Δ < now - a.mark
  | _, _ => true

/-- `reply` is what the store answers if asked, `none` if it can't be. -/
def choose (Δ now : Nat) (floor : Option Nat) (m : Memory) (reply : Option Nat) : Choice :=
  if mustAsk Δ now floor m then
    match reply with
    | none => .unreachable
    | some l => if floor.any (max m.newest l < ·) then .ahead else .read (max m.newest l)
  else .read m.newest

/-! ## Assumptions -/

/-- `acked r t`: a write at revision `r` was acknowledged at `t`. -/
abbrev Acks := Nat → Nat → Prop

/-- A5: `l`, the answer to an ask made at `q`, is at or after every write
acknowledged before it. -/
def Covers (acked : Acks) (l q : Nat) : Prop := ∀ r t, acked r t → t < q → r ≤ l

/-- A9: `timer t` is what Check's timer reads at `t`. It doesn't run slow. -/
def Steady (timer : Nat → Nat) : Prop := ∀ s t, s ≤ t → t - s ≤ timer t - timer s

/-- What the memory holds of its last ask: the timer was read at or before the ask,
and the answer covers what was acknowledged by then (A5). -/
def Honest (acked : Acks) (timer : Nat → Nat) (m : Memory) : Prop :=
  ∀ a, m.asked = some a →
    a.answer ≤ m.newest ∧ ∃ marked q, a.mark = timer marked ∧ marked ≤ q ∧ Covers acked a.answer q

/-! ## The memory stays honest -/

variable {acked : Acks} {timer : Nat → Nat} {Δ now start R l : Nat} {floor reply : Option Nat}
  {m : Memory}

theorem honest_fresh : Honest acked timer .fresh := fun _ h => by cases h

theorem honest_hear (honest : Honest acked timer m) (r : Nat) : Honest acked timer (m.hear r) :=
  fun a h =>
    let ⟨le, rest⟩ := honest a h
    ⟨Nat.le_trans le (Nat.le_max_left _ _), rest⟩

theorem honest_answered {marked q : Nat} (honest : Honest acked timer m) (order : marked ≤ q)
    (a5 : Covers acked l q) : Honest acked timer (m.answered (timer marked) l) := by
  have new : l ≤ max m.newest l ∧ ∃ marked' q, timer marked = timer marked' ∧ marked' ≤ q ∧
      Covers acked l q := ⟨Nat.le_max_right _ _, marked, q, rfl, order, a5⟩
  intro a h
  unfold Memory.answered at h
  cases last : m.asked with
  | none => simp [last] at h; subst h; exact new
  | some b =>
    simp only [last, Option.some.injEq] at h
    split at h <;> subst h
    · exact ⟨Nat.le_trans (honest b last).1 (Nat.le_max_left _ _), (honest b last).2⟩
    · exact new

/-! ## What it knows of was reported -/

theorem reported_max {Reported : Nat → Prop} {a b : Nat} (ha : Reported a) (hb : Reported b) :
    Reported (max a b) := by
  rcases Nat.le_total a b with le | le
  · rwa [Nat.max_eq_right le]
  · rwa [Nat.max_eq_left le]

/-- Zero, before the first write, counts as reported. -/
theorem reported_fresh {Reported : Nat → Prop} (zero : Reported 0) :
    Reported Memory.fresh.newest :=
  zero

theorem reported_hear {Reported : Nat → Prop} (knew : Reported m.newest) {r : Nat}
    (heard : Reported r) : Reported (m.hear r).newest :=
  reported_max knew heard

theorem reported_answered {Reported : Nat → Prop} (knew : Reported m.newest) (mark : Nat)
    (heard : Reported l) : Reported (m.answered mark l).newest :=
  reported_max knew heard

/-! ## G4 -/

theorem chosen_cases (h : choose Δ now floor m reply = .read R) :
    mustAsk Δ now floor m = false ∧ R = m.newest ∨
      mustAsk Δ now floor m = true ∧ ∃ l, reply = some l ∧ R = max m.newest l := by
  unfold choose at h
  split at h
  next ask =>
    split at h
    next => cases h
    next l =>
      split at h <;> cases h
      exact .inr ⟨ask, l, rfl, rfl⟩
  next ask =>
    cases h
    exact .inl ⟨Bool.eq_false_iff.2 ask, rfl⟩

theorem newest_le (h : choose Δ now floor m reply = .read R) : m.newest ≤ R := by
  rcases chosen_cases h with ⟨_, rfl⟩ | ⟨_, l, _, rfl⟩
  · exact Nat.le_refl _
  · exact Nat.le_max_left _ _

/-- G4: `R` is a revision the store has reported, given that the newest one the
process knows of is. -/
theorem chosen_was_reported {Reported : Nat → Prop} (knew : Reported m.newest)
    (answer : ∀ l, reply = some l → Reported l) (h : choose Δ now floor m reply = .read R) :
    Reported R := by
  rcases chosen_cases h with ⟨_, rfl⟩ | ⟨_, l, asked, rfl⟩
  · exact knew
  · exact reported_max knew (answer l asked)

/-- G4: never before the floor. -/
theorem floor_held {z : Nat} (h : choose Δ now (some z) m reply = .read R) : z ≤ R := by
  unfold choose at h
  split at h
  next =>
    split at h
    next => cases h
    next =>
      split at h <;> cases h
      next no => simpa using no
  next ask =>
    cases h
    unfold mustAsk at ask
    cases last : m.asked with
    | none => simp [last] at ask
    | some a =>
      simp [last] at ask
      exact ask.1

/-- G4 with a floor: `R` takes in every write acknowledged more than `Δ` before
the check started, at `start`. Rests on A5 and A9. -/
theorem takes_in_older_writes (a9 : Steady timer) (honest : Honest acked timer m)
    (a5 : ∀ l, reply = some l → ∃ q, start ≤ q ∧ Covers acked l q) (later : timer start ≤ now)
    (h : choose Δ now floor m reply = .read R) {r t : Nat} (ack : acked r t)
    (old : t + Δ < start) : r ≤ R := by
  rcases chosen_cases h with ⟨fresh, rfl⟩ | ⟨_, l, asked, rfl⟩
  · unfold mustAsk at fresh
    cases floor with
    | none => simp at fresh
    | some z =>
      cases last : m.asked with
      | none => simp [last] at fresh
      | some a =>
        simp [last] at fresh
        obtain ⟨le, marked, q, mark, order, covers⟩ := honest a last
        refine Nat.le_trans (covers r t ack ?_) le
        by_cases before : marked ≤ start
        · have := a9 marked start before
          omega
        · omega
  · obtain ⟨q, order, covers⟩ := a5 l asked
    exact Nat.le_trans (covers r t ack (by omega)) (Nat.le_max_right _ _)

/-- G4 with no floor: `R` takes in every write acknowledged before the check
started. Rests on A5 alone. -/
theorem takes_in_all_before_start (a5 : ∀ l, reply = some l → ∃ q, start ≤ q ∧ Covers acked l q)
    (h : choose Δ now none m reply = .read R) {r t : Nat} (ack : acked r t) (before : t < start) :
    r ≤ R := by
  rcases chosen_cases h with ⟨fresh, _⟩ | ⟨_, l, asked, rfl⟩
  · cases fresh
  · obtain ⟨q, order, covers⟩ := a5 l asked
    exact Nat.le_trans (covers r t ack (by omega)) (Nat.le_max_right _ _)

/-- G4: a floor ahead of what the store reports gets no revision to read at. -/
theorem floor_ahead {z : Nat} (known : m.newest < z) (behind : l < z) :
    choose Δ now (some z) m (some l) = .ahead := by
  have ask : mustAsk Δ now (some z) m = true := by
    unfold mustAsk
    cases m.asked <;> simp [known]
  have : max m.newest l < z := by omega
  simp [choose, ask, this]

/-- G4: a store that has to be asked and can't be gets no revision to read at. -/
theorem store_down (ask : mustAsk Δ now floor m = true) :
    choose Δ now floor m none = .unreachable := by
  simp [choose, ask]

/-- G4: otherwise the store isn't asked, and whether it can be changes nothing. -/
theorem not_asked (fresh : mustAsk Δ now floor m = false) :
    choose Δ now floor m reply = .read m.newest := by
  simp [choose, fresh]

/-- G4: Check asks only with no floor, a floor ahead of what it knows, or a last
ask more than `Δ` old or never made. -/
theorem asks_only_when : mustAsk Δ now floor m = true ↔
    floor = none ∨ m.asked = none ∨ (∃ z, floor = some z ∧ m.newest < z) ∨
      ∃ a, m.asked = some a ∧ Δ < now - a.mark := by
  unfold mustAsk
  cases floor with
  | none => simp
  | some z =>
    cases h : m.asked with
    | none => simp
    | some a => simp

end SungmaCheck.Revision
