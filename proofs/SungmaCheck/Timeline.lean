import SungmaCheck.Model

/-!
# Revisions

The snapshot at `R` of `docs/check-assume-guarantee.md`, derived from what was written:
namespace versions and the spans of facts.
-/

namespace SungmaCheck.Timeline

abbrev Fact := Subjectset × Subject

/-- The fact refers to `n`'s relation: it is bound to `n`, or binds `n` as its subject. -/
def Fact.RefersTo (f : Fact) (n : Subjectset) : Prop := n = f.1 ∨ f.2 = .set n

inductive Change where
  /-- A namespace version: each relation it declares, with its rewrite and the
  epoch it records. -/
  | version (ns : String) (rels : String → Option (Rewrite × Nat))
  | add (f : Fact)
  | retire (f : Fact)

/-- Retiring a namespace is a version that declares nothing. -/
def Change.retireNamespace (ns : String) : Change := .version ns fun _ => none

/-- One write: every change in it is stored at `rev` or none is (P4). -/
structure Write where
  rev : Nat
  changes : List Change

/-- A set of writes: those stored, or those a check's reads saw. -/
abbrev History := Write → Prop

def Stored (h : History) (r : Nat) (c : Change) : Prop := ∃ w, h w ∧ w.rev = r ∧ c ∈ w.changes

/-- `v` is the version of `ns` whose span covers `R`. -/
def Holding (h : History) (ns : String) (R v : Nat) (rels : String → Option (Rewrite × Nat)) :
    Prop :=
  Stored h v (.version ns rels) ∧ v ≤ R ∧
    ∀ v' rels', Stored h v' (.version ns rels') → v' ≤ R → v' ≤ v

def Declares (h : History) (R : Nat) (n : Subjectset) (x : Rewrite) : Prop :=
  ∃ v rels p, Holding h n.object.ns R v rels ∧ rels n.relation = some (x, p)

/-- The version holding at `R` records epoch `p` for `n`'s relation. -/
def Recorded (h : History) (R : Nat) (n : Subjectset) (p : Nat) : Prop :=
  ∃ v rels x, Holding h n.object.ns R v rels ∧ rels n.relation = some (x, p)

/-- `n`'s relation is live at `R`. -/
def Declared (h : History) (R : Nat) (n : Subjectset) : Prop := ∃ e, Declares h R n e

/-- `n`'s relation is live at every revision from `a` to `b`, so it is the same relation. -/
def Throughout (h : History) (n : Subjectset) (a b : Nat) : Prop :=
  ∀ r, a ≤ r → r ≤ b → Declared h r n

/-- The span of `f` that starts at `w` covers `R`. It ends at a retirement or at
the next writing. -/
def Spans (h : History) (f : Fact) (w R : Nat) : Prop :=
  Stored h w (.add f) ∧ w ≤ R ∧
    ∀ r, w < r → r ≤ R → ¬ Stored h r (.retire f) ∧ ¬ Stored h r (.add f)

/-- `f`, as written at `w`, counts at `R`: what it refers to is the same, still live. -/
def Counts (h : History) (f : Fact) (w R : Nat) : Prop :=
  Spans h f w R ∧ ∀ n, f.RefersTo n → Throughout h n w R

/-- The epoch test a check makes, on the epochs recorded in the versions it read. -/
def Passes (h : History) (f : Fact) (w R : Nat) : Prop :=
  Spans h f w R ∧ ∀ n, f.RefersTo n → ∃ p, Recorded h R n p ∧ p ≤ w

/-- `e` is the revision that introduced the relation `n` names at `R`. -/
def Epoch (h : History) (R : Nat) (n : Subjectset) (e : Nat) : Prop :=
  e ≤ R ∧ Throughout h n e R ∧ ∀ p, p + 1 = e → ¬ Declared h p n

open Classical in
/-- A value `P` holds of, if there is one. -/
noncomputable def pick (P : Rewrite → Prop) : Option Rewrite :=
  if d : ∃ e, P e then some (choose d) else none

/-- `rule R` and `facts R`. -/
noncomputable def snapshot (h : History) (R : Nat) : Snapshot :=
  ⟨fun n => pick (Declares h R n),
    fun n s => ∃ w, Passes h (n, s) w R⟩

/-- The preconditions on stored writes that the proofs use. -/
structure Accepted (h : History) : Prop where
  /-- P4: one revision holds at most one version of a namespace. -/
  oneVersion : ∀ r ns a b, Stored h r (.version ns a) → Stored h r (.version ns b) → a = b
  /-- P4: no revision both writes and retires a fact. -/
  oneChange : ∀ r f, Stored h r (.add f) → ¬ Stored h r (.retire f)
  /-- P1: each recorded epoch is where the relation's unbroken run starts. -/
  epochs : ∀ r n p, Recorded h r n p → Epoch h r n p
  /-- P3: everything a fact refers to was live at the revision it was written at. -/
  live : ∀ w f n, Stored h w (.add f) → f.RefersTo n → Declared h w n

/-- A1 and P5: what a check's reads at `R` saw is stored, and holds every
acknowledged write up to `R`. -/
structure Reads (h acked seen : History) (R : Nat) : Prop where
  stored : ∀ w, seen w → h w
  acknowledged : ∀ w, acked w → w.rev ≤ R → seen w
  /-- P5: and, for each relation its facts refer to, a version it stayed live from. -/
  declaring : ∀ w, acked w → w.rev ≤ R → ∀ f, .add f ∈ w.changes → ∀ n, f.RefersTo n →
    ∃ v rels, Stored seen v (.version n.object.ns rels) ∧ v ≤ w.rev ∧ Throughout h n v w.rev

variable {h h' acked seen : History} {R r w e : Nat} {n : Subjectset} {f : Fact}
  {ns : String}
  {rels : String → Option (Rewrite × Nat)}

theorem Stored.mono {c : Change} (sub : ∀ x, h x → h' x) (s : Stored h r c) : Stored h' r c :=
  let ⟨w, k, rest⟩ := s
  ⟨w, sub w k, rest⟩

theorem Holding.self (s : Stored h r (.version ns rels)) : Holding h ns r r rels :=
  ⟨s, Nat.le_refl _, fun _ _ _ le => le⟩

theorem Holding.earlier {v : Nat} (holds : Holding h ns R v rels) (lo : v ≤ r) (hi : r ≤ R) :
    Holding h ns r v rels :=
  ⟨holds.1, lo, fun v' rels' s le => holds.2.2 v' rels' s (Nat.le_trans le hi)⟩

theorem Holding.throughout {v : Nat} (holds : Holding h n.object.ns R v rels)
    (d : (rels n.relation).isSome) : Throughout h n v R :=
  let ⟨(x, p), gives⟩ := Option.isSome_iff_exists.1 d
  fun _ lo hi => ⟨x, v, rels, p, holds.earlier lo hi, gives⟩

/-- P4 gives P3: a fact at `w` was checked against the version holding among the
writes stored `before` it, and any other version comes after `w`. So that version
still holds at `w`, and by `Holding.throughout` it is one P5 can name. -/
theorem checked_version_holds {before : History} {v : Nat} (sub : ∀ x, before x → h x)
    (ordered : ∀ v' rels', Stored h v' (.version ns rels') → v' ≤ w →
      Stored before v' (.version ns rels'))
    (checked : Holding before ns w v rels) : Holding h ns w v rels :=
  ⟨checked.1.mono sub, checked.2.1, fun v' rels' s le =>
    checked.2.2 v' rels' (ordered v' rels' s le) le⟩

/-! ## Epochs -/

theorem epoch_exists (d : Declared h R n) : ∃ e, Epoch h R n e := by
  induction R with
  | zero => exact ⟨0, Nat.le_refl 0, fun r _ le => Nat.le_zero.1 le ▸ d, fun p k => by omega⟩
  | succ R ih =>
    by_cases before : Declared h R n
    · obtain ⟨e, le, all, first⟩ := ih before
      refine ⟨e, by omega, fun r a b => ?_, first⟩
      by_cases last : r = R + 1
      · exact last ▸ d
      · exact all r a (by omega)
    · refine ⟨R + 1, Nat.le_refl _, fun r a b => ?_, fun p k => ?_⟩
      · exact (show r = R + 1 by omega) ▸ d
      · exact (show p = R by omega) ▸ before

theorem epoch_unique {e' : Nat} (a : Epoch h R n e) (b : Epoch h R n e') : e = e' := by
  have later : ∀ {x y}, Epoch h R n x → Epoch h R n y → ¬ x < y := by
    intro x y a b lt
    have := b.1
    exact b.2.2 (y - 1) (by omega) (a.2.1 _ (by omega) (by omega))
  have := later a b
  have := later b a
  omega

/-- The epoch is the revision of a namespace version that declares the relation. -/
theorem epoch_is_a_version (ep : Epoch h R n e) :
    ∃ rels, Stored h e (.version n.object.ns rels) ∧ (rels n.relation).isSome := by
  obtain ⟨_, v, rels, _, ⟨stored, le, last⟩, gives⟩ := ep.2.1 e (Nat.le_refl _) ep.1
  by_cases same : v = e
  · exact ⟨rels, same ▸ stored, by simp [gives]⟩
  · refine (ep.2.2 (e - 1) (by omega) ?_).elim
    exact ⟨_, v, rels, _,
      ⟨stored, by omega, fun v' rels' s _ => last v' rels' s (by omega)⟩, gives⟩

/-- The epoch test: live from `w` to `R` is declared at `R` with an epoch at or
before `w`. -/
theorem throughout_iff_epoch (le : w ≤ R) :
    Throughout h n w R ↔ ∃ e, Epoch h R n e ∧ e ≤ w := by
  constructor
  · intro all
    obtain ⟨e, ep⟩ := epoch_exists (all R le (Nat.le_refl _))
    refine ⟨e, ep, Nat.le_of_not_lt fun lt => ?_⟩
    have := ep.1
    exact ep.2.2 (e - 1) (by omega) (all _ (by omega) (by omega))
  · rintro ⟨e, ep, early⟩ r a b
    exact ep.2.1 r (Nat.le_trans early a) b

/-- A relation live at `w` is still that relation at `R` when the two epochs are
one. P3 gives that it was live at `w`. -/
theorem throughout_iff_same_epoch (le : w ≤ R) (d : Declared h w n) :
    Throughout h n w R ↔ ∃ e, Epoch h w n e ∧ Epoch h R n e := by
  constructor
  · intro all
    obtain ⟨e, ep⟩ := epoch_exists d
    have := ep.1
    refine ⟨e, ep, by omega, fun r a b => ?_, ep.2.2⟩
    by_cases early : r ≤ w
    · exact ep.2.1 r a early
    · exact all r (by omega) b
  · rintro ⟨e, a, b⟩ r lo hi
    exact b.2.1 r (Nat.le_trans a.1 lo) hi

/-! ## The snapshot -/

theorem gives_of_holding {v : Nat}
    (one : ∀ r ns a b, Stored h r (.version ns a) → Stored h r (.version ns b) → a = b)
    (holds : Holding h n.object.ns R v rels) {v' : Nat} {rels' : String → Option (Rewrite × Nat)}
    (holds' : Holding h n.object.ns R v' rels') : rels = rels' := by
  have : v = v' := Nat.le_antisymm (holds'.2.2 _ _ holds.1 holds.2.1)
    (holds.2.2 _ _ holds'.1 holds'.2.1)
  subst this
  exact one _ _ _ _ holds.1 holds'.1

theorem declares_iff_of_holding {v : Nat} {x : Rewrite}
    (one : ∀ r ns a b, Stored h r (.version ns a) → Stored h r (.version ns b) → a = b)
    (holds : Holding h n.object.ns R v rels) :
    Declares h R n x ↔ (rels n.relation).map Prod.fst = some x := by
  constructor
  · rintro ⟨v', rels', p, holds', gives⟩
    rw [gives_of_holding one holds holds', gives]
    rfl
  · intro gives
    obtain ⟨⟨y, p⟩, k, rfl⟩ := Option.map_eq_some_iff.1 gives
    exact ⟨v, rels, p, holds, k⟩

theorem rule_of_holding {v : Nat}
    (one : ∀ r ns a b, Stored h r (.version ns a) → Stored h r (.version ns b) → a = b)
    (holds : Holding h n.object.ns R v rels) :
    (snapshot h R).rule n = (rels n.relation).map Prod.fst := by
  simp only [snapshot, pick]
  split
  next d => exact ((declares_iff_of_holding one holds).1 (Classical.choose_spec d)).symm
  next d =>
    cases gives : (rels n.relation).map Prod.fst with
    | none => rfl
    | some x => exact (d ⟨x, (declares_iff_of_holding one holds).2 gives⟩).elim

theorem declared_of_recorded {p : Nat} (k : Recorded h R n p) : Declared h R n :=
  let ⟨v, rels, x, holds, gives⟩ := k
  ⟨x, v, rels, p, holds, gives⟩

theorem declares_of_rule {x : Rewrite} (hr : (snapshot h R).rule n = some x) :
    Declares h R n x := by
  simp only [snapshot, pick] at hr
  split at hr
  next d => exact Option.some.inj hr ▸ Classical.choose_spec d
  next => cases hr

theorem rule_isSome_iff : ((snapshot h R).rule n).isSome ↔ Declared h R n := by
  simp only [snapshot, pick, Declared]
  split <;> simp [*]

theorem counted_iff {s : Subject} :
    (snapshot h R).Counted n s ↔ ∃ w, Passes h (n, s) w R := by
  refine ⟨fun c => c.2, fun c => ⟨rule_isSome_iff.2 ?_, c⟩⟩
  obtain ⟨w, _, test⟩ := c
  obtain ⟨p, k, _⟩ := test n (.inl rfl)
  exact declared_of_recorded k

/-- Spans of one fact don't overlap: at most one writing of it covers `R`, so at
most one counts. -/
theorem one_writing_counts {w' : Nat} (a : Spans h f w R) (b : Spans h f w' R) : w = w' := by
  have later : ∀ {x y}, Spans h f x R → Spans h f y R → ¬ x < y :=
    fun a b lt => (a.2.2 _ lt b.2.1).2 b.1
  have := later a b
  have := later b a
  omega

/-! ## Recorded epochs -/

theorem throughout_iff_recorded
    (right : ∀ r n p, Recorded h r n p → Epoch h r n p) (le : w ≤ R) :
    Throughout h n w R ↔ ∃ p, Recorded h R n p ∧ p ≤ w := by
  constructor
  · intro all
    obtain ⟨x, v, rels, p, holds, gives⟩ := all R le (Nat.le_refl _)
    have k : Recorded h R n p := ⟨v, rels, x, holds, gives⟩
    obtain ⟨e, ep, early⟩ := (throughout_iff_epoch le).1 all
    exact ⟨p, k, epoch_unique ep (right _ _ _ k) ▸ early⟩
  · rintro ⟨p, k, early⟩
    exact (throughout_iff_epoch le).2 ⟨p, right _ _ _ k, early⟩

/-- P1 need only be checked at each version's own revision. -/
theorem epochs_of_versions
    (each : ∀ v (n : Subjectset) rels x p, Stored h v (.version n.object.ns rels) →
      rels n.relation = some (x, p) → Epoch h v n p) :
    ∀ r n p, Recorded h r n p → Epoch h r n p := by
  rintro r n p ⟨v, rels, x, holds, gives⟩
  obtain ⟨le, all, first⟩ := each v n rels x p holds.1 gives
  refine ⟨Nat.le_trans le holds.2.1, fun r' lo hi => ?_, first⟩
  by_cases early : r' ≤ v
  · exact all r' lo early
  · exact ⟨x, v, rels, p, holds.earlier (by omega) hi, gives⟩

/-- Under P1, the test on recorded epochs is exactly "still the same relation". -/
theorem counts_iff_epoch_test (right : ∀ r n p, Recorded h r n p → Epoch h r n p) :
    Counts h f w R ↔ Passes h f w R :=
  and_congr_right fun s => forall_congr' fun _ => imp_congr_right fun _ =>
    throughout_iff_recorded right s.2.1

theorem facts_iff_counts (ok : Accepted h) {s : Subject} :
    (snapshot h R).facts n s ↔ ∃ w, Counts h (n, s) w R :=
  exists_congr fun _ => (counts_iff_epoch_test ok.epochs).symm

/-- Writes stamped after `R` don't change the snapshot at `R`. -/
theorem snapshot_unchanged (same : ∀ w, w.rev ≤ R → (h w ↔ h' w)) :
    snapshot h R = snapshot h' R := by
  have stored : ∀ r c, r ≤ R → (Stored h r c ↔ Stored h' r c) := by
    refine fun r c le => exists_congr fun w => and_congr_left fun k => same w ?_
    exact k.1 ▸ le
  have holding : ∀ r ns v rels, r ≤ R → (Holding h ns r v rels ↔ Holding h' ns r v rels) := by
    intro r ns v rels le
    have at_ : ∀ v c, v ≤ r → (Stored h v c ↔ Stored h' v c) :=
      fun v c lv => stored v c (Nat.le_trans lv le)
    exact ⟨fun ⟨s, lv, last⟩ => ⟨(at_ _ _ lv).1 s, lv,
        fun v' rels' s' lv' => last v' rels' ((at_ _ _ lv').2 s') lv'⟩,
      fun ⟨s, lv, last⟩ => ⟨(at_ _ _ lv).2 s, lv,
        fun v' rels' s' lv' => last v' rels' ((at_ _ _ lv').1 s') lv'⟩⟩
  have declares : ∀ r, r ≤ R → Declares h r = Declares h' r := by
    intro r le
    funext n x
    exact propext (exists_congr fun v => exists_congr fun rels => exists_congr fun _ =>
      and_congr_left' (holding r _ v rels le))
  have recorded : ∀ n p, Recorded h R n p ↔ Recorded h' R n p :=
    fun n p => exists_congr fun v => exists_congr fun rels => exists_congr fun _ =>
      and_congr_left' (holding R _ v rels (Nat.le_refl _))
  have passes : ∀ f w, Passes h f w R ↔ Passes h' f w R := by
    intro f w
    have spans : Spans h f w R ↔ Spans h' f w R := by
      have kept : (∀ r, w < r → r ≤ R → ¬ Stored h r (.retire f) ∧ ¬ Stored h r (.add f)) ↔
          ∀ r, w < r → r ≤ R → ¬ Stored h' r (.retire f) ∧ ¬ Stored h' r (.add f) :=
        forall_congr' fun r => forall_congr' fun _ => forall_congr' fun le =>
          and_congr (not_congr (stored _ _ le)) (not_congr (stored _ _ le))
      exact ⟨fun ⟨s, le, k⟩ => ⟨(stored _ _ le).1 s, le, kept.1 k⟩,
        fun ⟨s, le, k⟩ => ⟨(stored _ _ le).2 s, le, kept.2 k⟩⟩
    exact and_congr spans (forall_congr' fun n => imp_congr_right fun _ =>
      exists_congr fun p => and_congr_left' (recorded n p))
  have rule : (snapshot h R).rule = (snapshot h' R).rule := by
    funext n
    exact congrArg (fun d => pick (d n)) (declares R (Nat.le_refl _))
  have facts : (snapshot h R).facts = (snapshot h' R).facts := by
    funext n s
    exact propext (exists_congr fun w => passes _ w)
  exact (congr (congrArg Snapshot.mk rule) facts :)

/-- Once `R` is settled, what a check reads is the snapshot at `R`. -/
theorem settled_reads (reads : Reads h acked seen R) (all : ∀ w, h w → w.rev ≤ R → seen w) :
    snapshot seen R = snapshot h R :=
  snapshot_unchanged fun w le => ⟨reads.stored w, fun k => all w k le⟩

/-! ## G13 -/

/-- A relation the version holding at `R` leaves out isn't live there. -/
theorem not_declared_of_holding {v : Nat}
    (one : ∀ r ns a b, Stored h r (.version ns a) → Stored h r (.version ns b) → a = b)
    (holds : Holding h n.object.ns R v rels) (out : rels n.relation = none) :
    ¬ Declared h R n := by
  rintro ⟨x, gives⟩
  rw [declares_iff_of_holding one holds, out] at gives
  cases gives

/-- G13: once a relation a fact refers to is retired, what was written before
counts at no later revision. -/
theorem retired_for_good (refers : f.RefersTo n) (gone : ¬ Declared h r n) (before : w ≤ r)
    (later : r ≤ R) : ¬ Counts h f w R :=
  fun c => gone (c.2 n refers r before later)

/-- G13 on the snapshot: whatever is written after `r`, short of the fact itself
again, the fact isn't among `facts R`. -/
theorem retired_fact_never_returns (ok : Accepted h) (refers : f.RefersTo n)
    (gone : ¬ Declared h r n) (later : r ≤ R)
    (again : ∀ w, Stored h w (.add f) → w ≤ R → w ≤ r) : ¬ (snapshot h R).facts f.1 f.2 :=
  fun k =>
    let ⟨_, c⟩ := (facts_iff_counts ok).1 k
    retired_for_good refers gone (again _ c.1.1 c.1.2.1) later c

/-- A fact a check counts, settled or not, refers to a relation live from its write
to every version of the namespace the check saw. -/
theorem live_to_version_read {v : Nat} (ok : Accepted h) (sub : ∀ x, seen x → h x)
    (passes : Passes seen f w R) (refers : f.RefersTo n)
    (saw : Stored seen v (.version n.object.ns rels)) (le : v ≤ R) : Throughout h n w v := by
  obtain ⟨p, ⟨v', rels', x, holds, gives⟩, early⟩ := passes.2 n refers
  have := holds.2.2 v rels saw le
  have ep := ok.epochs v' n p ⟨v', rels', x, .self (holds.1.mono sub), gives⟩
  exact fun r lo hi => ep.2.1 r (by omega) (by omega)

/-- G13 for one writing of a fact, on what a check read, settled or not. -/
theorem retired_writing_not_read {v : Nat} (ok : Accepted h) (sub : ∀ x, seen x → h x)
    (refers : f.RefersTo n) (gone : ¬ Declared h r n)
    (saw : Stored seen v (.version n.object.ns rels)) (after : r ≤ v) (le : v ≤ R)
    (before : w ≤ r) : ¬ Passes seen f w R :=
  fun passes => gone (live_to_version_read ok sub passes refers saw le r before after)

/-- G13 for what a check read, settled or not: if the reads saw any version of the
namespace stamped from the retirement on, the fact doesn't count. -/
theorem retired_fact_not_read {v : Nat} (ok : Accepted h) (sub : ∀ x, seen x → h x)
    (refers : f.RefersTo n) (gone : ¬ Declared h r n)
    (saw : Stored seen v (.version n.object.ns rels)) (after : r ≤ v) (le : v ≤ R)
    (again : ∀ w, Stored seen w (.add f) → w ≤ R → w ≤ r) : ¬ (snapshot seen R).facts f.1 f.2 := by
  rintro ⟨w, passes⟩
  exact retired_writing_not_read ok sub refers gone saw after le
    (again w passes.1.1 passes.1.2.1) passes

/-- G13 and P5: once a fact that refers to a later relation of the name is
acknowledged, a fact written before the retirement doesn't count. -/
theorem retired_before_acknowledged_fact {x : Write} {g : Fact} (ok : Accepted h)
    (reads : Reads h acked seen R) (ack : acked x) (le : x.rev ≤ R) (mem : .add g ∈ x.changes)
    (refersG : g.RefersTo n) (refers : f.RefersTo n) (gone : ¬ Declared h r n)
    (later : r ≤ x.rev) (before : w ≤ r) : ¬ Passes seen f w R := by
  obtain ⟨v, rels, saw, early, live⟩ := reads.declaring x ack le g mem n refersG
  exact retired_writing_not_read ok reads.stored refers gone saw
    (Nat.le_of_not_lt fun lt => gone (live r (by omega) later)) (by omega) before

/-! ## G8 -/

theorem declaring_of_holding (ok : Accepted h) {x : Write} (stored : h x)
    (mem : .add f ∈ x.changes) (refers : f.RefersTo n)
    (saw : ∀ v rels, Holding h n.object.ns x.rev v rels →
      Stored seen v (.version n.object.ns rels)) :
    ∃ v rels, Stored seen v (.version n.object.ns rels) ∧ v ≤ x.rev ∧
      Throughout h n v x.rev :=
  let ⟨_, v, rels, _, holds, gives⟩ := ok.live _ f n ⟨x, stored, rfl, mem⟩ refers
  ⟨v, rels, saw v rels holds, holds.2.1, holds.throughout (Option.isSome_of_eq_some gives)⟩

theorem stored_of_acknowledged {x : Write} {c : Change} (reads : Reads h acked seen R)
    (ack : acked x) (le : x.rev ≤ R) (mem : c ∈ x.changes) : Stored seen x.rev c :=
  ⟨x, reads.acknowledged x ack le, rfl, mem⟩

theorem exists_latest {P : Nat → Prop} {a R : Nat} (at_ : P a) (le : a ≤ R) :
    ∃ m, P m ∧ a ≤ m ∧ m ≤ R ∧ ∀ k, P k → k ≤ R → k ≤ m := by
  induction R with
  | zero => exact ⟨a, at_, Nat.le_refl _, le, fun _ _ k => by omega⟩
  | succ R ih =>
    by_cases top : P (R + 1)
    · exact ⟨R + 1, top, le, Nat.le_refl _, fun _ _ k => k⟩
    have : a ≠ R + 1 := fun k => top (k ▸ at_)
    obtain ⟨m, pm, lo, hi, last⟩ := ih (by omega)
    refine ⟨m, pm, lo, by omega, fun k pk le' => last k pk ?_⟩
    have : k ≠ R + 1 := fun e => top (e ▸ pk)
    omega

/-- G8: a fact an acknowledged write retired doesn't count, unless a later write
up to `R` wrote it again. -/
theorem acknowledged_retirement_holds {x : Write} (ok : Accepted h) (reads : Reads h acked seen R)
    (ack : acked x) (le : x.rev ≤ R) (mem : .retire f ∈ x.changes)
    (again : ∀ r, x.rev < r → r ≤ R → ¬ Stored seen r (.add f)) :
    ¬ (snapshot seen R).facts f.1 f.2 := by
  rintro ⟨w, ⟨added, early, kept⟩, _⟩
  have retired := stored_of_acknowledged reads ack le mem
  rcases Nat.lt_trichotomy w x.rev with lt | eq | gt
  · exact (kept _ lt le).1 retired
  · exact ok.oneChange _ _ ((eq ▸ added).mono reads.stored) (retired.mono reads.stored)
  · exact again w gt early added

/-- G8: an acknowledged write's namespace version holds, unless a later write up
to `R` replaced it. -/
theorem acknowledged_version_holds {x : Write} (ok : Accepted h) (reads : Reads h acked seen R)
    (ack : acked x) (le : x.rev ≤ R) (mem : .version n.object.ns rels ∈ x.changes)
    (again : ∀ r rels', x.rev < r → r ≤ R → ¬ Stored seen r (.version n.object.ns rels')) :
    (snapshot seen R).rule n = (rels n.relation).map Prod.fst := by
  refine rule_of_holding (v := x.rev) (fun r ns a b s t => ?_)
    ⟨stored_of_acknowledged reads ack le mem, le, fun v rels' s lv => ?_⟩
  · exact ok.oneVersion r ns a b (s.mono reads.stored) (t.mono reads.stored)
  · exact Nat.le_of_not_lt fun lt => again v rels' lt lv s

/-- G8: a fact an acknowledged write added counts, settled or not, unless a later
write up to `R` that the check saw retired it, or one it may have missed retired a
relation it refers to. -/
theorem acknowledged_fact_counts {x : Write} (ok : Accepted h) (reads : Reads h acked seen R)
    (ack : acked x) (le : x.rev ≤ R) (mem : .add f ∈ x.changes)
    (kept : ∀ r, x.rev < r → r ≤ R → ¬ Stored seen r (.retire f))
    (declared : ∀ n r, f.RefersTo n → x.rev < r → r ≤ R → Declared h r n) :
    (snapshot seen R).facts f.1 f.2 := by
  obtain ⟨w, written, after, early, last⟩ :=
    exists_latest (P := fun r => Stored seen r (.add f))
      (stored_of_acknowledged reads ack le mem) le
  refine ⟨w, ⟨written, early, fun r lo hi => ⟨kept r (by omega) hi, fun s => ?_⟩⟩,
    fun n refers => ?_⟩
  · have := last r s hi
    omega
  obtain ⟨v₀, rels₀, s₀, le₀, live₀⟩ := reads.declaring x ack le f mem n refers
  obtain ⟨v, ⟨rels, stored⟩, lo, hi, newest⟩ :=
    exists_latest (P := fun v => ∃ rels, Stored seen v (.version n.object.ns rels))
      ⟨rels₀, s₀⟩ (Nat.le_trans le₀ le)
  have atV := Holding.self (stored.mono reads.stored)
  have run : Throughout h n v₀ v := fun r a b => by
    by_cases k : r ≤ x.rev
    · exact live₀ r a k
    · exact declared n r refers (by omega) (by omega)
  obtain ⟨p, ⟨v', rels', z, holds', gives⟩, start⟩ := (throughout_iff_recorded ok.epochs lo).1 run
  obtain rfl := gives_of_holding ok.oneVersion atV holds'
  exact ⟨p, ⟨v, rels, z, ⟨stored, hi, fun v' rels' s k => newest v' ⟨rels', s⟩ k⟩, gives⟩,
    by omega⟩

end SungmaCheck.Timeline
