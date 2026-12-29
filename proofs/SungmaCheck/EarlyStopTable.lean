import SungmaCheck.Evaluator

/-!
# The bounds as a table

Each bound of `Reads.lean` is the smallest set that one row per rewrite keeps.
The row is read with the members of other subjectsets, and those of each excluded
side, as given.
-/

namespace SungmaCheck.EarlyStop

open Evaluator

variable (Q : Reads) (s : Subject)

/-- `u` is stored under `m`: maybe, for an upper bound, and known to count, for a
lower one. -/
def Has (up : Bool) (m : Subjectset) (u : Subject) : Prop :=
  match up with
  | true => Q.Maybe m u
  | false => Q.least.Counted m u

/-- What `e` at `n` holds, `P` saying which other subjectsets hold `s` and `M`
which excluded sides do. -/
def Row (up : Bool) (n : Subjectset) (P : Subjectset → Prop) (M : Rewrite → Prop) :
    Rewrite → Prop
  | .this => Has Q up n s ∨ ∃ m, Has Q up n (.set m) ∧ P m
  | .computed q => P ⟨n.object, q⟩
  | .via t q =>
    (up = true ∧ Q.rule ⟨n.object, t⟩ ≠ some none ∧ Q.facts ⟨n.object, t⟩ = none) ∨
      ∃ u p, Has Q up ⟨n.object, t⟩ u ∧ u.names = some p ∧ P ⟨p, q⟩
  | .union a b => Row up n P M a ∨ Row up n P M b
  | .inter a b => Row up n P M a ∧ Row up n P M b
  | .excl a b => Row up n P M a ∧ ¬ M b

/-- One bound from the guess `X`. -/
def Side (up : Bool) (X : Guess) : Guess := if up then Q.high X else Q.low X

/-- `m` holds `s`, `Z` giving its rule's value. An unknown rule puts it in for an
upper bound. -/
def Node (up : Bool) (Z : Guess) (m : Subjectset) : Prop :=
  (up = true ∧ Q.rule m = none) ∨ ∃ e, Q.rule m = some (some e) ∧ Z m e s

variable {Q s}

theorem row_mono {up : Bool} {n : Subjectset} {P P' : Subjectset → Prop} {M M' : Rewrite → Prop}
    (nodes : ∀ m, P m → P' m) (sides : ∀ b, M' b → M b) {e : Rewrite}
    (h : Row Q s up n P M e) : Row Q s up n P' M' e := by
  induction e with
  | this => exact h.imp id fun ⟨m, a, b⟩ => ⟨m, a, nodes m b⟩
  | computed q => exact nodes _ h
  | via t q => exact h.imp id fun ⟨u, p, a, b, c⟩ => ⟨u, p, a, b, nodes _ c⟩
  | union a b iha ihb => exact h.imp iha ihb
  | inter a b iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | excl a b iha => exact ⟨iha h.1, fun no => h.2 (sides _ no)⟩

theorem node_mono {up : Bool} {Z Z' : Guess} (le : ∀ m e, Z m e s → Z' m e s) {m : Subjectset}
    (h : Node Q s up Z m) : Node Q s up Z' m :=
  h.imp id fun ⟨e, hr, z⟩ => ⟨e, hr, le _ _ z⟩

theorem row_false {n : Subjectset} {P : Subjectset → Prop} {X : Guess} {e : Rewrite} :
    Row Q s false n P (fun b => X n b s) e ↔ Q.least.Reading s P X n e := by
  induction e <;> simp_all [Row, Snapshot.Reading, Has]

theorem node_false {Z : Guess} {m : Subjectset} :
    Node Q s false Z m ↔ Q.least.Member Z m s := by
  simp [Node, Snapshot.Member, Reads.least, Option.join_eq_some_iff]

/-- A set that holds whatever each row gives from it holds the bound. -/
theorem side_least {up : Bool} {X : Guess} {Z : Subjectset → Rewrite → Prop}
    (keeps : ∀ n e, Row Q s up n
      (fun m => (up = true ∧ Q.rule m = none) ∨ ∃ e, Q.rule m = some (some e) ∧ Z m e)
      (fun b => X n b s) e → Z n e)
    {n : Subjectset} {e : Rewrite} (h : Side Q up X n e s) : Z n e := by
  refine keeps n e ?_
  cases up with
  | false =>
    change Q.least.Holds X n e s at h
    exact row_false.2 (Q.least.holds_reading (fun m f hr row =>
      .inr ⟨f, Option.join_eq_some_iff.1 hr, keeps m f (row_false.2 row)⟩) h)
  | true =>
    change Q.HighHolds X n e s at h
    induction h with
    | fact h => exact .inl h
    | nested h hr _ ih => exact .inr ⟨_, h, .inr ⟨_, hr, keeps _ _ (ih keeps)⟩⟩
    | nestedUnknown h hr => exact .inr ⟨_, h, .inl ⟨rfl, hr⟩⟩
    | computed hr _ ih => exact .inr ⟨_, hr, keeps _ _ (ih keeps)⟩
    | computedUnknown hr => exact .inl ⟨rfl, hr⟩
    | via h hp hr _ ih => exact .inr ⟨_, _, h, hp, .inr ⟨_, hr, keeps _ _ (ih keeps)⟩⟩
    | viaUnknownFacts live lost => exact .inl ⟨rfl, live, lost⟩
    | viaUnknownRule h hp hr => exact .inr ⟨_, _, h, hp, .inl ⟨rfl, hr⟩⟩
    | unionLeft _ ih => exact .inl (ih keeps)
    | unionRight _ ih => exact .inr (ih keeps)
    | inter _ _ iha ihb => exact ⟨iha keeps, ihb keeps⟩
    | excl _ no ih => exact ⟨ih keeps, no⟩

/-- A bound keeps its own rows. -/
theorem side_of_row {up : Bool} {X : Guess} {n : Subjectset} {e : Rewrite}
    (h : Row Q s up n (Node Q s up (Side Q up X)) (fun b => X n b s) e) :
    Side Q up X n e s := by
  cases up with
  | false =>
    exact (Q.least.holds_iff X n e s).2 (row_false.1 (row_mono (fun _ => node_false.1) (fun _ => id) h))
  | true =>
  induction e with
  | this =>
    rcases h with h | ⟨m, h, ⟨_, lost⟩ | ⟨f, hr, hm⟩⟩
    · exact Reads.HighHolds.fact h
    · exact Reads.HighHolds.nestedUnknown h lost
    · exact Reads.HighHolds.nested h hr hm
  | computed q =>
    rcases h with ⟨_, lost⟩ | ⟨f, hr, hm⟩
    · exact Reads.HighHolds.computedUnknown lost
    · exact Reads.HighHolds.computed hr hm
  | via t q =>
    rcases h with ⟨_, live, lost⟩ | ⟨u, p, h, hp, ⟨_, lost⟩ | ⟨f, hr, hm⟩⟩
    · exact Reads.HighHolds.viaUnknownFacts live lost
    · exact Reads.HighHolds.viaUnknownRule h hp lost
    · exact Reads.HighHolds.via h hp hr hm
  | union a b iha ihb => exact h.elim (fun h => .unionLeft (iha h)) (fun h => .unionRight (ihb h))
  | inter a b iha ihb => exact Reads.HighHolds.inter (iha h.1) (ihb h.2)
  | excl a b iha => exact Reads.HighHolds.excl (iha h.1) h.2

theorem row_of_side {up : Bool} {X : Guess} {n : Subjectset} {e : Rewrite}
    (h : Side Q up X n e s) : Row Q s up n (Node Q s up (Side Q up X)) (fun b => X n b s) e :=
  side_least (Z := fun n e => Row Q s up n (Node Q s up (Side Q up X)) (fun b => X n b s) e)
    (fun _ _ row => row_mono (fun _ k => k.imp id fun ⟨e, hr, z⟩ => ⟨e, hr, side_of_row z⟩)
      (fun _ x => x) row) h

variable (Q s)

/-- The last bounds. -/
def bounds (up : Bool) : Guess := if up then Q.upper else Q.lower

variable {Q s}

theorem side_bounds (up : Bool) : Side Q up (bounds Q (!up)) = bounds Q up := by
  cases up with
  | false => exact Q.low_upper
  | true => rfl

theorem row_bounds {up : Bool} {n : Subjectset} {e : Rewrite}
    (h : Row Q s up n (Node Q s up (bounds Q up)) (fun b => bounds Q (!up) n b s) e) :
    bounds Q up n e s := by
  rw [← side_bounds up]
  rw [← side_bounds up] at h
  exact side_of_row h

end SungmaCheck.EarlyStop
