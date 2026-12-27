import SungmaCheck.Model

/-!
# The closure
-/

namespace SungmaCheck.Snapshot

variable (S : Snapshot)

/-- One row of the table, with the subjectsets `s` is in given by `T` and the
excluded sides read from `X`. -/
def Reading (s : Subject) (T : Subjectset → Prop) (X : Guess) (n : Subjectset) : Rewrite → Prop
  | .this => S.Counted n s ∨ ∃ m, S.Counted n (.set m) ∧ T m
  | .computed q => T ⟨n.object, q⟩
  | .via t q => ∃ u p, S.Counted ⟨n.object, t⟩ u ∧ u.names = some p ∧ T ⟨p, q⟩
  | .union a b => Reading s T X n a ∨ Reading s T X n b
  | .inter a b => Reading s T X n a ∧ Reading s T X n b
  | .excl a b => Reading s T X n a ∧ ¬ X n b s

/-- Whatever is closed under the rules holds everything `Holds` does. -/
theorem holds_reading {s : Subject} {T : Subjectset → Prop} {X : Guess}
    (closed : ∀ m e, S.rule m = some e → S.Reading s T X m e → T m)
    {n : Subjectset} {e : Rewrite} (h : S.Holds X n e s) : S.Reading s T X n e := by
  induction h with
  | fact h => exact .inl h
  | nested h hr _ ih => exact .inr ⟨_, h, closed _ _ hr (ih closed)⟩
  | computed hr _ ih => exact closed _ _ hr (ih closed)
  | via h hp hr _ ih => exact ⟨_, _, h, hp, closed _ _ hr (ih closed)⟩
  | unionLeft _ ih => exact .inl (ih closed)
  | unionRight _ ih => exact .inr (ih closed)
  | inter _ _ iha ihb => exact ⟨iha closed, ihb closed⟩
  | excl _ hx ih => exact ⟨ih closed, hx⟩

theorem holds_iff (X : Guess) (n : Subjectset) (e : Rewrite) (s : Subject) :
    S.Holds X n e s ↔ S.Reading s (fun m => S.Member (S.gamma X) m s) X n e := by
  have back : ∀ e n, S.Reading s (fun m => S.Member (S.gamma X) m s) X n e → S.Holds X n e s := by
    intro e
    induction e with
    | this =>
      intro n h
      rcases h with h | ⟨m, h, _, hr, hm⟩
      · exact .fact h
      · exact .nested h hr hm
    | computed q =>
      intro n h
      obtain ⟨_, hr, hm⟩ := h
      exact .computed hr hm
    | via t q =>
      intro n h
      obtain ⟨u, p, h, hp, _, hr, hm⟩ := h
      exact .via h hp hr hm
    | union a b iha ihb =>
      intro n h
      rcases h with h | h
      · exact .unionLeft (iha n h)
      · exact .unionRight (ihb n h)
    | inter a b iha ihb =>
      intro n h
      exact .inter (iha n h.1) (ihb n h.2)
    | excl a b iha _ =>
      intro n h
      exact .excl (iha n h.1) h.2
  exact ⟨S.holds_reading fun m e hr h => ⟨e, hr, back e m h⟩, back e n⟩

theorem gamma_antitone {X Y : Guess} (le : X ≤ Y) : S.gamma Y ≤ S.gamma X := by
  intro n e s h
  change S.Holds Y n e s at h
  change S.Holds X n e s
  induction h with
  | fact h => exact .fact h
  | nested h hr _ ih => exact .nested h hr ih
  | computed hr _ ih => exact .computed hr ih
  | via h hp hr _ ih => exact .via h hp hr ih
  | unionLeft _ ih => exact .unionLeft ih
  | unionRight _ ih => exact .unionRight ih
  | inter _ _ iha ihb => exact .inter iha ihb
  | excl _ hx ih => exact .excl ih fun h => hx (le _ _ _ h)

theorem gamma_gamma_monotone {X Y : Guess} (le : X ≤ Y) :
    S.gamma (S.gamma X) ≤ S.gamma (S.gamma Y) :=
  S.gamma_antitone (S.gamma_antitone le)

theorem lower_least {X : Guess} (pre : S.gamma (S.gamma X) ≤ X) : S.lower ≤ X :=
  fun _ _ _ h => h X pre

theorem gamma_gamma_lower_le : S.gamma (S.gamma S.lower) ≤ S.lower :=
  fun n e s h _ pre => pre n e s (S.gamma_gamma_monotone (S.lower_least pre) n e s h)

theorem lower_le_gamma_gamma_lower : S.lower ≤ S.gamma (S.gamma S.lower) :=
  S.lower_least (S.gamma_gamma_monotone S.gamma_gamma_lower_le)

/-- The two bounds are each Γ of the other; this is the half that isn't the
definition of `upper`. -/
theorem gamma_upper : S.gamma S.upper = S.lower := by
  funext n e s
  exact propext ⟨S.gamma_gamma_lower_le n e s, S.lower_le_gamma_gamma_lower n e s⟩

theorem lower_le_upper : S.lower ≤ S.upper := by
  refine S.lower_least ?_
  show S.gamma (S.gamma (S.gamma S.lower)) ≤ S.gamma S.lower
  exact S.gamma_antitone S.lower_le_gamma_gamma_lower

theorem in_upper {n : Subjectset} {s : Subject} (h : S.In n s) : S.Upper n s := by
  obtain ⟨e, hr, h⟩ := h
  exact ⟨e, hr, S.lower_le_upper _ _ _ h⟩

theorem not_in_and_out (n : Subjectset) (s : Subject) : ¬ (S.In n s ∧ S.Out n s) :=
  fun h => h.2 (S.in_upper h.1)

theorem lower_iff (n : Subjectset) (e : Rewrite) (s : Subject) :
    S.lower n e s ↔ S.Reading s (fun m => S.In m s) S.upper n e := by
  have h := S.holds_iff S.upper n e s
  rw [S.gamma_upper] at h
  rw [← S.gamma_upper]
  exact h

theorem upper_iff (n : Subjectset) (e : Rewrite) (s : Subject) :
    S.upper n e s ↔ S.Reading s (fun m => S.Upper m s) S.lower n e :=
  S.holds_iff S.lower n e s

section
variable {S : Snapshot}

theorem lower_of_holds {n : Subjectset} {e : Rewrite} {s : Subject}
    (h : S.Holds S.upper n e s) : S.lower n e s := by
  rw [← S.gamma_upper]
  exact h

theorem in_of_holds {n : Subjectset} {e : Rewrite} {s : Subject} (hr : S.rule n = some e)
    (h : S.Holds S.upper n e s) : S.In n s :=
  ⟨e, hr, lower_of_holds h⟩

theorem not_upper_of_closed {s : Subject} {T : Subjectset → Prop} {n : Subjectset} {e : Rewrite}
    (closed : ∀ m e, S.rule m = some e → S.Reading s T S.lower m e → T m)
    (h : ¬ S.Reading s T S.lower n e) : ¬ S.upper n e s :=
  fun up => h (S.holds_reading closed up)

theorem out_of_closed {s : Subject} {T : Subjectset → Prop} {n : Subjectset}
    (closed : ∀ m e, S.rule m = some e → S.Reading s T S.lower m e → T m) (h : ¬ T n) :
    S.Out n s :=
  fun ⟨e, hr, up⟩ => h (closed n e hr (S.holds_reading closed up))

/-- What the excluded side of a `!` surely holds, the whole doesn't. -/
theorem not_upper_excl {n : Subjectset} {a b : Rewrite} {s : Subject} (h : S.lower n b s) :
    ¬ S.upper n (.excl a b) s :=
  fun up => ((S.upper_iff _ _ _).1 up).2 h

theorem out_of_excluded {n : Subjectset} {a b : Rewrite} {s : Subject}
    (hr : S.rule n = some (.excl a b)) (h : S.lower n b s) : S.Out n s := by
  rintro ⟨e, he, up⟩
  cases hr.symm.trans he
  exact not_upper_excl h up

end

/-- The subjectsets the value of `e` at `n` is read from. -/
def DependsOn (n : Subjectset) : Rewrite → Subjectset → Prop
  | .this, m => S.Counted n (.set m)
  | .computed q, m => m = ⟨n.object, q⟩
  | .via t q, m => ∃ u p, S.Counted ⟨n.object, t⟩ u ∧ u.names = some p ∧ m = ⟨p, q⟩
  | .union a b, m => DependsOn n a m ∨ DependsOn n b m
  | .inter a b, m => DependsOn n a m ∨ DependsOn n b m
  | .excl a b, m => DependsOn n a m ∨ DependsOn n b m

/-- The subjectsets `e` at `n` reads under the excluded side of a `!`. -/
def DependsOnRight (n : Subjectset) : Rewrite → Subjectset → Prop
  | .this, _ | .computed _, _ | .via _ _, _ => False
  | .union a b, m | .inter a b, m => DependsOnRight n a m ∨ DependsOnRight n b m
  | .excl a b, m => DependsOnRight n a m ∨ S.DependsOn n b m

/-- `rank` never rises along a dependency and falls through an exclusion. -/
def Stratifies (rank : Subjectset → Nat) : Prop :=
  ∀ n e m, S.rule n = some e →
    (S.DependsOn n e m → rank m ≤ rank n) ∧ (S.DependsOnRight n e m → rank m < rank n)

theorem dependsOn_of_right {n m : Subjectset} {e : Rewrite} (h : S.DependsOnRight n e m) :
    S.DependsOn n e m := by
  induction e with
  | this | computed _ | via _ _ => exact h.elim
  | union a b iha ihb | inter a b iha ihb => exact h.imp iha ihb
  | excl a b iha _ => exact h.imp iha id

/-- What is read from `In` below lands in `lower` when the bounds meet on all
that is read under a `!`. -/
theorem lower_of_reading {n : Subjectset} {e : Rewrite} {s : Subject} {T : Subjectset → Prop}
    (known : ∀ m, S.DependsOn n e m → T m → S.In m s)
    (meet : ∀ m, S.DependsOnRight n e m → S.Upper m s → S.In m s)
    (h : S.Reading s T S.lower n e) : S.lower n e s := by
  rw [S.lower_iff]
  induction e generalizing T with
  | this =>
    rcases h with h | ⟨m, h, hm⟩
    · exact .inl h
    · exact .inr ⟨m, h, known m h hm⟩
  | computed q => exact known _ rfl h
  | via t q =>
    obtain ⟨u, p, h, hp, hm⟩ := h
    exact ⟨u, p, h, hp, known _ ⟨u, p, h, hp, rfl⟩ hm⟩
  | union a b iha ihb =>
    rcases h with h | h
    · exact .inl (iha (fun m d => known m (.inl d)) (fun m d => meet m (.inl d)) h)
    · exact .inr (ihb (fun m d => known m (.inr d)) (fun m d => meet m (.inr d)) h)
  | inter a b iha ihb =>
    exact ⟨iha (fun m d => known m (.inl d)) (fun m d => meet m (.inl d)) h.1,
      ihb (fun m d => known m (.inr d)) (fun m d => meet m (.inr d)) h.2⟩
  | excl a b iha ihb =>
    refine ⟨iha (fun m d => known m (.inl d)) (fun m d => meet m (.inl d)) h.1, fun up => h.2 ?_⟩
    rw [S.lower_iff]
    exact ihb (fun m d => meet m (.inr d))
      (fun m d => meet m (.inr (S.dependsOn_of_right d))) ((S.upper_iff _ _ _).1 up)

/-- The bounds meet on a rewrite when they meet on all it is read from. -/
theorem upper_le_lower_of_dependencies {n : Subjectset} {e : Rewrite} {s : Subject}
    (meet : ∀ m, S.DependsOn n e m → S.Upper m s → S.In m s) (h : S.upper n e s) :
    S.lower n e s :=
  S.lower_of_reading meet (fun m d => meet m (S.dependsOn_of_right d)) ((S.upper_iff _ _ _).1 h)

/-- When `s` is contradictory nowhere, `In` satisfies the table for `s`. -/
theorem in_solves_at (s : Subject) (settled : ∀ n, ¬ S.Contradictory n s) (n : Subjectset) :
    S.In n s ↔ ∃ e, S.rule n = some e ∧ S.Table S.In n s e := by
  have meet : ∀ m, S.Upper m s → S.In m s := fun m h =>
    Classical.byContradiction fun no => settled m ⟨h, no⟩
  have row : ∀ e n, S.lower n e s ↔ S.Table S.In n s e := by
    intro e
    induction e with
    | this | computed _ | via _ _ => intro n; exact S.lower_iff _ _ _
    | union a b iha ihb | inter a b iha ihb =>
      intro n
      rw [S.lower_iff]
      simp only [Reading, Table, ← S.lower_iff, iha, ihb]
    | excl a b iha ihb =>
      intro n
      have same : S.upper n b s ↔ S.Table S.In n s b :=
        ⟨fun h => (ihb n).1 (S.upper_le_lower_of_dependencies (fun m _ => meet m) h),
          fun h => S.lower_le_upper _ _ _ ((ihb n).2 h)⟩
      rw [S.lower_iff]
      simp only [Reading, Table, ← S.lower_iff, iha, same]
  exact exists_congr fun e => and_congr_right fun _ => row e n

/-- When nobody is contradictory, `In` satisfies the table. -/
theorem in_solves (settled : ∀ n s, ¬ S.Contradictory n s) : S.Solves S.In :=
  fun n s => S.in_solves_at s (fun m => settled m s) n

/-- In a stratified snapshot nobody is contradictory, so `in_solves` applies. -/
theorem settled_of_stratified {rank : Subjectset → Nat} (strat : S.Stratifies rank)
    (n : Subjectset) (s : Subject) : ¬ S.Contradictory n s := by
  have meet : ∀ k n, rank n ≤ k → S.Upper n s → S.In n s := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k below =>
      intro n le ⟨e, hr, h⟩
      have closed : ∀ m e, S.rule m = some e →
          S.Reading s (fun m => rank m ≤ k → S.In m s) S.lower m e → rank m ≤ k → S.In m s :=
        fun m e hr h le => ⟨e, hr, S.lower_of_reading
          (fun x d t => t (Nat.le_trans ((strat _ _ x hr).1 d) le))
          (fun x d => below _ (Nat.lt_of_lt_of_le ((strat _ _ x hr).2 d) le) x (Nat.le_refl _)) h⟩
      exact closed n e hr (S.holds_reading closed h) le
  exact fun h => h.2 (meet _ n (Nat.le_refl _) h.1)

def ExclusionFree : Rewrite → Prop
  | .this | .computed _ | .via _ _ => True
  | .union a b | .inter a b => ExclusionFree a ∧ ExclusionFree b
  | .excl _ _ => False

theorem not_dependsOnRight_of_exclusionFree {n m : Subjectset} {e : Rewrite}
    (free : ExclusionFree e) : ¬ S.DependsOnRight n e m := by
  induction e with
  | this | computed _ | via _ _ => exact id
  | union a b iha ihb | inter a b iha ihb => exact fun h => h.elim (iha free.1) (ihb free.2)
  | excl => exact free.elim

/-- With no `!` in any rule, nobody is contradictory. -/
theorem settled_of_exclusionFree (free : ∀ n e, S.rule n = some e → ExclusionFree e)
    (n : Subjectset) (s : Subject) : ¬ S.Contradictory n s :=
  S.settled_of_stratified (rank := fun _ => 0) (fun _ _ _ hr =>
    ⟨fun _ => Nat.le_refl 0,
      fun d => (S.not_dependsOnRight_of_exclusionFree (free _ _ hr) d).elim⟩) n s

theorem reading_iff_table {T : Subjectset → Subject → Prop} {X : Guess} {n : Subjectset}
    {e : Rewrite} {s : Subject} (free : ExclusionFree e) :
    S.Reading s (fun m => T m s) X n e ↔ S.Table T n s e := by
  induction e with
  | this | computed _ | via _ _ => exact Iff.rfl
  | union a b iha ihb => exact or_congr (iha free.1) (ihb free.2)
  | inter a b iha ihb => exact and_congr (iha free.1) (ihb free.2)
  | excl => exact free.elim

/-- With no `!` in any rule, `In` is inside every solution of the table. -/
theorem in_smallest (free : ∀ n e, S.rule n = some e → ExclusionFree e)
    {T : Subjectset → Subject → Prop} (solves : S.Solves T) {n : Subjectset} {s : Subject}
    (h : S.In n s) : T n s := by
  have closed : ∀ m e, S.rule m = some e → S.Reading s (fun m => T m s) S.upper m e → T m s :=
    fun _ _ hr h => (solves _ _).2 ⟨_, hr, (S.reading_iff_table (free _ _ hr)).1 h⟩
  obtain ⟨e, hr, h⟩ := h
  rw [← S.gamma_upper] at h
  exact closed n e hr (S.holds_reading closed h)

/-- The document's lower bounds: `lowerStep 0` is the empty guess, and each
step takes upper bounds from the last lower bounds and lower bounds from
those. `gamma (lowerStep k)` is the upper bound that follows it. -/
def lowerStep : Nat → Guess
  | 0 => fun _ _ _ => False
  | k + 1 => S.gamma (S.gamma (lowerStep k))

theorem lowerStep_le_succ (k : Nat) : S.lowerStep k ≤ S.lowerStep (k + 1) := by
  induction k with
  | zero => exact fun _ _ _ h => h.elim
  | succ k ih => exact S.gamma_gamma_monotone ih

theorem lowerStep_mono {i j : Nat} (le : i ≤ j) : S.lowerStep i ≤ S.lowerStep j := by
  induction le with
  | refl => exact fun _ _ _ h => h
  | step _ ih => exact fun n e s h => S.lowerStep_le_succ _ n e s (ih n e s h)

/-- Every lower bound of the iteration holds nobody outside `lower`. -/
theorem lowerStep_le_lower (k : Nat) : S.lowerStep k ≤ S.lower := by
  induction k with
  | zero => exact fun _ _ _ h => h.elim
  | succ k ih => exact fun n e s h => S.gamma_gamma_lower_le n e s (S.gamma_gamma_monotone ih n e s h)

/-- Every upper bound of the iteration leaves nobody of `upper` out. -/
theorem upper_le_gamma_lowerStep (k : Nat) : S.upper ≤ S.gamma (S.lowerStep k) :=
  S.gamma_antitone (S.lowerStep_le_lower k)

/-- Where the iteration stops changing, it has reached the two bounds. -/
theorem lowerStep_fixed {k : Nat} (stop : S.lowerStep (k + 1) ≤ S.lowerStep k) :
    S.lowerStep k = S.lower ∧ S.gamma (S.lowerStep k) = S.upper := by
  have eq : S.lowerStep k = S.lower := by
    funext n e s
    exact propext ⟨S.lowerStep_le_lower k n e s, S.lower_least stop n e s⟩
  exact ⟨eq, congrArg S.gamma eq⟩

end SungmaCheck.Snapshot
