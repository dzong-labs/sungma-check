import SungmaCheck.Closure

/-!
# Failed reads

The bounds of `docs/check-assume-guarantee.md` when some reads fail or return bad
data. An answer can be unknown whole, or fact by fact, when a fact was read and a
relation it refers to wasn't.
-/

namespace SungmaCheck

/-- What a check's reads gave at one revision. `none` is an answer left unknown,
by a read that failed or returned bad data. `facts` are those read and not known
to be orphaned, and `unjudged` those of them not known to count. -/
structure Reads where
  rule : Subjectset → Option (Option Rewrite)
  facts : Subjectset → Option (Subject → Prop)
  unjudged : Subjectset → Subject → Prop := fun _ _ => False

/-- The reads that gave all of `S`. -/
def Reads.of (S : Snapshot) : Reads :=
  { rule := fun n => some (S.rule n), facts := fun n => some (S.facts n) }

/-- `S` agrees with every answer that is known, and supposes no orphaned fact:
a counted subjectset whose relation has no rule is one the reads say counts. -/
structure Snapshot.Completes (S : Snapshot) (P : Reads) : Prop where
  rule : ∀ n r, P.rule n = some r → S.rule n = r
  facts : ∀ n f, P.facts n = some f → ∀ s, (S.facts n s → f s) ∧ (f s → ¬ P.unjudged n s → S.facts n s)
  live : ∀ n m, S.Counted n (.set m) → S.rule m = none →
    ∃ f, P.facts n = some f ∧ f (.set m) ∧ ¬ P.unjudged n (.set m)

/-- An answer with nothing left to judge is what `S` holds. -/
theorem Snapshot.Completes.facts_eq {S : Snapshot} {P : Reads} (c : S.Completes P)
    {n : Subjectset} {f : Subject → Prop} (h : P.facts n = some f) (judged : ∀ s, ¬ P.unjudged n s) :
    S.facts n = f :=
  funext fun s => propext ⟨(c.facts n f h s).1, fun k => (c.facts n f h s).2 k (judged s)⟩

/-- `Holds` carries over to a snapshot with more rules and counted facts, and to a
smaller guess. -/
theorem Snapshot.holds_mono {S T : Snapshot}
    (rule : ∀ n e, S.rule n = some e → T.rule n = some e)
    (counted : ∀ n s, S.Counted n s → T.Counted n s) {X Y : Guess} (le : Y ≤ X) {n : Subjectset}
    {e : Rewrite} {s : Subject} (h : S.Holds X n e s) : T.Holds Y n e s := by
  induction h with
  | fact h => exact .fact (counted _ _ h)
  | nested h hr _ ih => exact .nested (counted _ _ h) (rule _ _ hr) ih
  | computed hr _ ih => exact .computed (rule _ _ hr) ih
  | via h hp hr _ ih => exact .via (counted _ _ h) hp (rule _ _ hr) ih
  | unionLeft _ ih => exact .unionLeft ih
  | unionRight _ ih => exact .unionRight ih
  | inter _ _ iha ihb => exact .inter iha ihb
  | excl _ hx ih => exact .excl ih fun h => hx (le _ _ _ h)

namespace Reads

open Snapshot

variable (P : Reads)

/-- No known answer says the fact doesn't count. -/
def Maybe (n : Subjectset) (s : Subject) : Prop :=
  P.rule n ≠ some none ∧ ∀ f, P.facts n = some f → f s

/-- `Snapshot.Holds` for an upper bound: an unknown answer puts everybody in. -/
inductive HighHolds (X : Guess) : Subjectset → Rewrite → Subject → Prop where
  | fact {n s} : P.Maybe n s → HighHolds X n .this s
  | nested {n m e s} : P.Maybe n (.set m) → P.rule m = some (some e) → HighHolds X m e s →
      HighHolds X n .this s
  | nestedUnknown {n m s} : P.Maybe n (.set m) → P.rule m = none → HighHolds X n .this s
  | computed {n q e s} : P.rule ⟨n.object, q⟩ = some (some e) → HighHolds X ⟨n.object, q⟩ e s →
      HighHolds X n (.computed q) s
  | computedUnknown {n q s} : P.rule ⟨n.object, q⟩ = none → HighHolds X n (.computed q) s
  | via {n t q u p e s} : P.Maybe ⟨n.object, t⟩ u → u.names = some p →
      P.rule ⟨p, q⟩ = some (some e) → HighHolds X ⟨p, q⟩ e s → HighHolds X n (.via t q) s
  | viaUnknownFacts {n t q s} : P.rule ⟨n.object, t⟩ ≠ some none →
      P.facts ⟨n.object, t⟩ = none → HighHolds X n (.via t q) s
  | viaUnknownRule {n t q u p s} : P.Maybe ⟨n.object, t⟩ u → u.names = some p →
      P.rule ⟨p, q⟩ = none → HighHolds X n (.via t q) s
  | unionLeft {n a b s} : HighHolds X n a s → HighHolds X n (.union a b) s
  | unionRight {n a b s} : HighHolds X n b s → HighHolds X n (.union a b) s
  | inter {n a b s} : HighHolds X n a s → HighHolds X n b s → HighHolds X n (.inter a b) s
  | excl {n a b s} : HighHolds X n a s → ¬ X n b s → HighHolds X n (.excl a b) s

/-- A fact that refers to a relation whose rule is unknown is unjudged. -/
def Judged : Prop :=
  ∀ n f s, P.facts n = some f → f s →
    (P.rule n = none ∨ ∃ m, s = .set m ∧ P.rule m = none) → P.unjudged n s

/-- The completion that puts nobody behind an unknown answer or an unjudged
fact. -/
def least : Snapshot :=
  ⟨fun n => (P.rule n).join, fun n s => ∃ f, P.facts n = some f ∧ f s ∧ ¬ P.unjudged n s⟩

/-- A read gave the fact, and it is known to count if its subjectset is live. A
skipped read counts as giving what it would have. -/
def Returned (n : Subjectset) (s : Subject) : Prop := P.least.facts n s

def low (X : Guess) : Guess := P.least.gamma X

def high (X : Guess) : Guess := fun n e s => P.HighHolds X n e s

/-- The last lower bounds: the least fixpoint of `low ∘ high`. -/
def lower : Guess := fun n e s => ∀ X : Guess, P.low (P.high X) ≤ X → X n e s

def upper : Guess := P.high P.lower

theorem low_antitone {X Y : Guess} (le : X ≤ Y) : P.low Y ≤ P.low X :=
  P.least.gamma_antitone le

theorem least_completes : P.least.Completes P :=
  ⟨fun _ _ h => by simp [least, h], fun _ _ h _ => by simp +contextual [least, h],
    fun _ _ h _ => h.2⟩

theorem high_antitone {X Y : Guess} (le : X ≤ Y) : P.high Y ≤ P.high X := by
  intro n e s h
  change P.HighHolds Y n e s at h
  change P.HighHolds X n e s
  induction h with
  | fact h => exact .fact h
  | nested h hr _ ih => exact .nested h hr ih
  | nestedUnknown h hr => exact .nestedUnknown h hr
  | computed hr _ ih => exact .computed hr ih
  | computedUnknown hr => exact .computedUnknown hr
  | via h hp hr _ ih => exact .via h hp hr ih
  | viaUnknownFacts hr hf => exact .viaUnknownFacts hr hf
  | viaUnknownRule h hp hr => exact .viaUnknownRule h hp hr
  | unionLeft _ ih => exact .unionLeft ih
  | unionRight _ ih => exact .unionRight ih
  | inter _ _ iha ihb => exact .inter iha ihb
  | excl _ hx ih => exact .excl ih fun h => hx (le _ _ _ h)

theorem lower_least {X : Guess} (pre : P.low (P.high X) ≤ X) : P.lower ≤ X :=
  fun _ _ _ h => h X pre

/-- The two bounds are each a step from the other; this is the half that isn't
the definition of `upper`. -/
theorem low_upper : P.low P.upper = P.lower := by
  have monotone : ∀ {X Y : Guess}, X ≤ Y → P.low (P.high X) ≤ P.low (P.high Y) :=
    fun le => P.low_antitone (P.high_antitone le)
  have le : P.low (P.high P.lower) ≤ P.lower :=
    fun n e s h _ pre => pre n e s (monotone (P.lower_least pre) n e s h)
  funext n e s
  exact propext ⟨le n e s, P.lower_least (monotone le) n e s⟩

/-- `s` is surely in: it is in the last lower bound. -/
def DecidedIn (n : Subjectset) (s : Subject) : Prop :=
  ∃ e, P.rule n = some (some e) ∧ P.lower n e s

/-- `s` is in the last upper bound. -/
def Upper (n : Subjectset) (s : Subject) : Prop :=
  P.rule n = none ∨ ∃ e, P.rule n = some (some e) ∧ P.upper n e s

def DecidedOut (n : Subjectset) (s : Subject) : Prop := ¬ P.Upper n s

def Decides (n : Subjectset) (s : Subject) : Prop := P.DecidedIn n s ∨ P.DecidedOut n s

theorem not_upper_excl {n : Subjectset} {a b : Rewrite} {s : Subject} (h : P.lower n b s) :
    ¬ P.upper n (.excl a b) s :=
  fun (up : P.HighHolds P.lower n (.excl a b) s) => by
    cases up with | excl _ no => exact no h

section
variable {P} {S : Snapshot}

theorem rule_of_least (c : S.Completes P) {n : Subjectset} {e : Rewrite}
    (h : P.least.rule n = some e) : S.rule n = some e :=
  c.rule _ _ (Option.join_eq_some_iff.1 h)

theorem counted_of_least (c : S.Completes P) {n : Subjectset} {s : Subject}
    (h : P.least.Counted n s) : S.Counted n s := by
  obtain ⟨hr, f, hf, h⟩ := h
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 hr
  exact ⟨by rw [rule_of_least c he]; rfl, (c.facts _ _ hf _).2 h.1 h.2⟩

theorem low_le_gamma (c : S.Completes P) {X Y : Guess} (le : Y ≤ X) : P.low X ≤ S.gamma Y :=
  fun _ _ _ h =>
    holds_mono (S := P.least) (fun _ _ => rule_of_least c) (fun _ _ => counted_of_least c) le h

theorem gamma_le_high (c : S.Completes P) {X Y : Guess} (le : X ≤ Y) : S.gamma Y ≤ P.high X := by
  have counted : ∀ n s, S.Counted n s → P.Maybe n s := by
    intro n s h
    refine ⟨fun hr => ?_, fun f hf => (c.facts _ _ hf _).1 h.2⟩
    have := h.1
    rw [c.rule _ _ hr] at this
    cases this
  intro n e s h
  change S.Holds Y n e s at h
  change P.HighHolds X n e s
  induction h with
  | fact h => exact .fact (counted _ _ h)
  | @nested n m e s h hr _ ih =>
    cases known : P.rule m with
    | none => exact .nestedUnknown (counted _ _ h) known
    | some r => exact .nested (counted _ _ h) (known.trans (by rw [← c.rule _ _ known, hr])) ih
  | @computed n q e s hr _ ih =>
    cases known : P.rule ⟨n.object, q⟩ with
    | none => exact .computedUnknown known
    | some r => exact .computed (known.trans (by rw [← c.rule _ _ known, hr])) ih
  | @via n t q u p e s h hp hr _ ih =>
    cases known : P.rule ⟨p, q⟩ with
    | none => exact .viaUnknownRule (counted _ _ h) hp known
    | some r => exact .via (counted _ _ h) hp (known.trans (by rw [← c.rule _ _ known, hr])) ih
  | unionLeft _ ih => exact .unionLeft ih
  | unionRight _ ih => exact .unionRight ih
  | inter _ _ iha ihb => exact .inter iha ihb
  | excl _ hx ih => exact .excl ih fun h => hx (le _ _ _ h)

theorem lower_le_lower (c : S.Completes P) : P.lower ≤ S.lower := by
  refine P.lower_least fun n e s h => ?_
  rw [← S.gamma_upper]
  exact low_le_gamma c (gamma_le_high c fun _ _ _ h => h) n e s h

theorem upper_le_upper (c : S.Completes P) : S.upper ≤ P.upper :=
  gamma_le_high c (lower_le_lower c)

/-- Decided in is in, whatever the unknown answers are. -/
theorem decidedIn_in (c : S.Completes P) {n : Subjectset} {s : Subject} (h : P.DecidedIn n s) :
    S.In n s := by
  obtain ⟨e, hr, h⟩ := h
  exact ⟨e, c.rule _ _ hr, lower_le_lower c _ _ _ h⟩

theorem upper_of_completion (c : S.Completes P) {n : Subjectset} {s : Subject}
    (h : S.Upper n s) : P.Upper n s := by
  obtain ⟨e, hr, h⟩ := h
  cases known : P.rule n with
  | none => exact .inl known
  | some r =>
    exact .inr ⟨e, known.trans (by rw [← c.rule _ _ known, hr]), upper_le_upper c _ _ _ h⟩

/-- Decided out is out, whatever the unknown answers are. -/
theorem decidedOut_out (c : S.Completes P) {n : Subjectset} {s : Subject}
    (h : P.DecidedOut n s) : S.Out n s :=
  fun up => h (upper_of_completion c up)

/-- One completion with `s` in and one with `s` out leave it undecided. -/
theorem not_decides {T : Snapshot} (c : S.Completes P) (d : T.Completes P) {n : Subjectset}
    {s : Subject} (isIn : S.In n s) (isOut : T.Out n s) : ¬ P.Decides n s
  | .inl h => T.not_in_and_out n s ⟨decidedIn_in d h, isOut⟩
  | .inr h => S.not_in_and_out n s ⟨isIn, decidedOut_out c h⟩

end

theorem not_decided_in_and_out (n : Subjectset) (s : Subject) :
    ¬ (P.DecidedIn n s ∧ P.DecidedOut n s) := by
  intro h
  exact P.least.not_in_and_out n s
    ⟨decidedIn_in P.least_completes h.1, decidedOut_out P.least_completes h.2⟩

end Reads

namespace Snapshot

variable (S : Snapshot)

theorem completes_of : S.Completes (.of S) :=
  ⟨fun _ _ h => Option.some.inj h, fun _ _ h _ => by cases h; exact ⟨id, fun k _ => k⟩,
    fun _ _ h _ => ⟨_, rfl, h.2, id⟩⟩

theorem low_of (X : Guess) : (Reads.of S).low X = S.gamma X := by
  have : (Reads.of S).least = S := by
    unfold Reads.least Reads.of
    simp
  rw [Reads.low, this]

theorem high_of (X : Guess) : (Reads.of S).high X = S.gamma X := by
  have counted : ∀ n s, (Reads.of S).Maybe n s → S.Counted n s := by
    intro n s h
    exact ⟨Option.isSome_iff_ne_none.2 fun no => h.1 (congrArg some no), h.2 _ rfl⟩
  funext n e s
  refine propext ⟨fun h => ?_, Reads.gamma_le_high S.completes_of (fun _ _ _ h => h) n e s⟩
  change (Reads.of S).HighHolds X n e s at h
  change S.Holds X n e s
  induction h with
  | fact h => exact .fact (counted _ _ h)
  | nested h hr _ ih => exact .nested (counted _ _ h) (Option.some.inj hr) ih
  | computed hr _ ih => exact .computed (Option.some.inj hr) ih
  | via h hp hr _ ih => exact .via (counted _ _ h) hp (Option.some.inj hr) ih
  | nestedUnknown _ hr => cases hr
  | computedUnknown hr => cases hr
  | viaUnknownFacts _ hf => cases hf
  | viaUnknownRule _ _ hr => cases hr
  | unionLeft _ ih => exact .unionLeft ih
  | unionRight _ ih => exact .unionRight ih
  | inter _ _ iha ihb => exact .inter iha ihb
  | excl _ hx ih => exact .excl ih hx

/-- With nothing unknown, the bounds are `lower` and `upper`. -/
theorem bounds_of : (Reads.of S).lower = S.lower ∧ (Reads.of S).upper = S.upper := by
  have eq : (Reads.of S).lower = S.lower := by
    unfold Reads.lower Snapshot.lower
    simp only [low_of, high_of]
    rfl
  exact ⟨eq, by rw [Reads.upper, eq, high_of]; rfl⟩

theorem decidedIn_of (n : Subjectset) (s : Subject) : (Reads.of S).DecidedIn n s ↔ S.In n s := by
  unfold Reads.DecidedIn In Member
  rw [S.bounds_of.1]
  simp [Reads.of]

theorem decidedOut_of (n : Subjectset) (s : Subject) :
    (Reads.of S).DecidedOut n s ↔ S.Out n s := by
  unfold Reads.DecidedOut Reads.Upper Out Snapshot.Upper Member
  rw [S.bounds_of.2]
  simp [Reads.of]

/-- With nothing unknown, the reads decide exactly the subjects that aren't
contradictory. -/
theorem decides_of (n : Subjectset) (s : Subject) :
    (Reads.of S).Decides n s ↔ ¬ S.Contradictory n s := by
  unfold Reads.Decides
  rw [decidedIn_of, decidedOut_of]
  constructor
  · rintro (h | h) no
    · exact no.2 h
    · exact h no.1
  · intro h
    exact Classical.byCases .inl fun no => .inr fun up => h ⟨up, no⟩

end Snapshot

end SungmaCheck
