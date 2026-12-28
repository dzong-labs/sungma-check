import SungmaCheck.Cases
import SungmaCheck.Timeline

/-!
# Edge cases over revisions

The cases of `docs/check-assume-guarantee.md` that turn on spans, retirement and
revisions, each over a history of writes.
-/

namespace SungmaCheck.TimelineCases

open Snapshot Timeline Cases

def log (W : List Write) : History := (· ∈ W)

def nsRules (ns : String) : String → Option Rewrite := fun r => rules ⟨⟨ns, ""⟩, r⟩

def record (e : Nat) (rels : String → Option Rewrite) : String → Option (Rewrite × Nat) :=
  fun r => (rels r).map (·, e)

def genesis : Write :=
  ⟨0, [.version "file" (record 0 (nsRules "file")),
    .version "folder" (record 0 (nsRules "folder")), .version "team" (record 0 (nsRules "team"))]⟩

theorem record_fst (e : Nat) (rels : String → Option Rewrite) (r : String) :
    (record e rels r).map Prod.fst = rels r := by
  cases k : rels r <;> simp [record, k]

theorem record_eq {e p : Nat} {rels : String → Option Rewrite} {r : String} {x : Rewrite}
    (k : record e rels r = some (x, p)) : rels r = some x ∧ p = e := by
  simp [record] at k
  obtain ⟨y, h, rfl, rfl⟩ := k
  exact ⟨h, rfl⟩

/-! ## Histories -/

theorem stored_log {W : List Write} {x : Write} {c : Change} (hx : x ∈ W) (m : c ∈ x.changes) :
    Stored (log W) x.rev c :=
  ⟨x, hx, rfl, m⟩

theorem facts_log {W : List Write} {x : Write} {f : Fact} {R : Nat}
    (right : ∀ r n p, Recorded (log W) r n p → Epoch (log W) r n p) (hx : x ∈ W)
    (m : .add f ∈ x.changes) (le : x.rev ≤ R)
    (kept : ∀ y ∈ W, .retire f ∈ y.changes → y.rev < x.rev ∨ R < y.rev)
    (again : ∀ y ∈ W, .add f ∈ y.changes → y.rev ≤ x.rev ∨ R < y.rev)
    (live : ∀ n, f.RefersTo n → Throughout (log W) n x.rev R) :
    (snapshot (log W) R).facts f.1 f.2 := by
  refine ⟨x.rev, (counts_iff_epoch_test right).1
    ⟨⟨stored_log hx m, le, fun r lo hi => ⟨?_, fun gt => ?_⟩⟩, live⟩⟩
  · rintro ⟨y, hy, e, my⟩
    rcases kept y hy my with k | k <;> omega
  · rintro ⟨y, hy, e, my⟩
    rcases again y hy my with k | k <;> omega

theorem facts_log_never {W : List Write} {x : Write} {f : Fact} {R : Nat}
    (right : ∀ r n p, Recorded (log W) r n p → Epoch (log W) r n p)
    (never : ∀ y ∈ W, .retire f ∉ y.changes) (hx : x ∈ W) (m : .add f ∈ x.changes) (le : x.rev ≤ R)
    (again : ∀ y ∈ W, .add f ∈ y.changes → y.rev ≤ x.rev ∨ R < y.rev)
    (live : ∀ n, f.RefersTo n → Throughout (log W) n x.rev R) :
    (snapshot (log W) R).facts f.1 f.2 :=
  facts_log right hx m le (fun y hy k => (never y hy k).elim) again live

theorem holding_log {W : List Write} {x : Write} {ns : String}
    {rels : String → Option (Rewrite × Nat)} {r : Nat} (hx : x ∈ W)
    (m : .version ns rels ∈ x.changes) (le : x.rev ≤ r)
    (last : ∀ y ∈ W, ∀ rels', .version ns rels' ∈ y.changes → y.rev ≤ r → y.rev ≤ x.rev) :
    Holding (log W) ns r x.rev rels :=
  ⟨stored_log hx m, le, fun _ rels' ⟨y, hy, e, my⟩ le => e ▸ last y hy rels' my (e ▸ le)⟩

theorem declared_log {W : List Write} {x : Write} {n : Subjectset}
    {rels : String → Option (Rewrite × Nat)} {r : Nat}
    (hx : x ∈ W)
    (m : .version n.object.ns rels ∈ x.changes) (some_ : (rels n.relation).isSome)
    (le : x.rev ≤ r)
    (last : ∀ y ∈ W, ∀ rels', .version n.object.ns rels' ∈ y.changes → y.rev ≤ r → y.rev ≤ x.rev) :
    Declared (log W) r n :=
  let ⟨(e, _), gives⟩ := Option.isSome_iff_exists.1 some_
  ⟨e, _, _, _, holding_log hx m le last, gives⟩

theorem oneVersion_log {W : List Write} (f : Nat → String → String → Option (Rewrite × Nat))
    (each : ∀ x ∈ W, ∀ ns rels, .version ns rels ∈ x.changes → rels = f x.rev ns) :
    ∀ r ns a b, Stored (log W) r (.version ns a) → Stored (log W) r (.version ns b) → a = b := by
  rintro r ns a b ⟨x, hx, rfl, mx⟩ ⟨y, hy, e, my⟩
  rw [each x hx ns a mx, each y hy ns b my, e]

theorem genesis_rels {ns : String} {rels : String → Option (Rewrite × Nat)}
    (m : .version ns rels ∈ genesis.changes) : rels = record 0 (nsRules ns) := by
  simp [genesis] at m
  rcases m with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

theorem file_version : .version "file" (record 0 (nsRules "file")) ∈ genesis.changes := .head _

theorem folder_version : .version "folder" (record 0 (nsRules "folder")) ∈ genesis.changes :=
  .tail _ (.head _)

theorem team_version : .version "team" (record 0 (nsRules "team")) ∈ genesis.changes :=
  .tail _ (.tail _ (.head _))

/-- No namespace changes after the first write. -/
structure Unchanged (W : List Write) : Prop where
  first : genesis ∈ W
  only : ∀ x ∈ W, ∀ ns rels, .version ns rels ∈ x.changes → x = genesis

theorem unchanged_cons {W : List Write} (none_ : ∀ x ∈ W, ∀ ns rels, .version ns rels ∉ x.changes) :
    Unchanged (genesis :: W) :=
  ⟨.head _, fun x hx ns rels m => (List.mem_cons.1 hx).resolve_right fun k => none_ x k ns rels m⟩

namespace Unchanged

variable {W : List Write} (u : Unchanged W) {n : Subjectset} {r : Nat}
include u

theorem oneVersion :
    ∀ r ns a b, Stored (log W) r (.version ns a) → Stored (log W) r (.version ns b) → a = b :=
  oneVersion_log (fun _ ns => record 0 (nsRules ns)) fun x hx ns rels m => by
    obtain rfl := u.only x hx ns rels m
    exact genesis_rels m

theorem rule (m : .version n.object.ns (record 0 (nsRules n.object.ns)) ∈ genesis.changes)
    (r : Nat) : (snapshot (log W) r).rule n = rules n := by
  refine (rule_of_holding u.oneVersion <| holding_log u.first m (Nat.zero_le r)
    fun y hy rels' my _ => u.only y hy _ rels' my ▸ Nat.le_refl _).trans ?_
  exact record_fst _ _ _

theorem declared (m : .version n.object.ns (record 0 (nsRules n.object.ns)) ∈ genesis.changes)
    (some_ : (rules n).isSome) (r : Nat) : Declared (log W) r n := by
  rw [← rule_isSome_iff, u.rule m]
  exact some_

/-- A reading of some of the writes gives no rule beyond the document's. -/
theorem rules_of_rule {h : History} (sub : ∀ x, h x → x ∈ W) {e : Rewrite}
    (hr : (snapshot h r).rule n = some e) : rules n = some e := by
  obtain ⟨_, _, _, ⟨⟨x, hx, _, m⟩, _⟩, gives⟩ := declares_of_rule hr
  obtain rfl := u.only x (sub x hx) _ _ m
  rw [genesis_rels m] at gives
  exact (record_eq gives).1

theorem epochs : ∀ r n p, Recorded (log W) r n p → Epoch (log W) r n p := by
  refine epochs_of_versions fun v n rels x p ⟨y, hy, _, m⟩ gives => ?_
  obtain rfl := u.only y hy _ _ m
  obtain ⟨some_, rfl⟩ := record_eq (genesis_rels m ▸ gives)
  exact ⟨Nat.zero_le v, fun r' _ _ => u.declared (genesis_rels m ▸ m)
    (Option.isSome_of_eq_some some_) r', fun p k => by omega⟩

theorem consistent : Consistent (log W) := ⟨u.oneVersion, u.epochs⟩

end Unchanged

/-! ## Narrowing to the facts that count -/

/-- A snapshot with no rule or fact beyond the document's rules and `F`. -/
structure Within (S : Snapshot) (F : Facts) : Prop where
  rule : ∀ n e, S.rule n = some e → rules n = some e
  facts : ∀ n u, S.facts n u → (n, u) ∈ F

theorem Within.counted {S : Snapshot} {F : Facts} (w : Within S F) {n : Subjectset} {u : Subject}
    (c : S.Counted n u) : (doc F).Counted n u := by
  obtain ⟨e, hr⟩ := Option.isSome_iff_exists.1 c.1
  exact ⟨Option.isSome_iff_exists.2 ⟨e, w.rule n e hr⟩, w.facts n u c.2⟩

theorem Within.reading {S : Snapshot} {F : Facts} (w : Within S F) {s : Subject}
    {T : Subjectset → Prop} {X : Guess} {n : Subjectset} {e : Rewrite}
    (h : S.Reading s T X n e) : (doc F).Reading s T X n e := by
  induction e with
  | this => exact h.imp w.counted fun ⟨m, c, t⟩ => ⟨m, w.counted c, t⟩
  | computed => exact h
  | via =>
    obtain ⟨u, p, c, hp, t⟩ := h
    exact ⟨u, p, w.counted c, hp, t⟩
  | union a b iha ihb => exact h.imp iha ihb
  | inter a b iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | excl a b iha _ => exact ⟨iha h.1, h.2⟩

/-- What is closed under the document's rules and `F` holds everyone who could
be in. -/
theorem Within.out {S : Snapshot} {F : Facts} (w : Within S F) {s : Subject}
    {T : Subjectset → Prop} {n : Subjectset}
    (closed : ∀ m e, (doc F).rule m = some e → (doc F).Reading s T S.lower m e → T m)
    (h : ¬ T n) : S.Out n s :=
  out_of_closed (fun m e hr k => closed m e (w.rule m e hr) (w.reading k)) h

/-- A `this` relation with no facts holds nobody. -/
theorem out_unbound {S : Snapshot} {n : Subjectset} {s : Subject}
    (this : ∀ e, S.rule n = some e → e = .this) (none_ : ∀ u, ¬ S.facts n u) : S.Out n s := by
  rintro ⟨e, hr, up⟩
  cases this e hr
  rcases (S.upper_iff _ _ _).1 up with c | ⟨m, c, _⟩
  · exact none_ _ c.2
  · exact none_ _ c.2

theorem Within.nothing_banned {S : Snapshot} {F : Facts} (w : Within S F) {o : Resource}
    {s : Subject} (none_ : ∀ f ∈ F, f.1.relation ≠ "banned") :
    ¬ S.upper (viewers o) right s := by
  refine fun up => out_unbound (n := banned o) (fun e hr => ?_)
    (fun u f => none_ _ (w.facts _ _ f) rfl) ((S.upper_iff _ _ _).1 up)
  rcases rules_cases (w.rule _ _ hr) with rfl | ⟨rel, _⟩
  · rfl
  · simp [banned] at rel

/-- A member of `team:eng#member` is in `file:x#viewer` through a fact that binds it. -/
theorem in_through_eng {S : Snapshot} {s : Subject}
    (viewerRule : S.rule (viewers file) = some viewer)
    (memberRule : S.rule (members eng) = some .this)
    (views : S.Counted (viewers file) (.set (members eng))) (member : S.Counted (members eng) s)
    (free : ¬ S.upper (viewers file) right s) : S.In (viewers file) s :=
  in_of_holds viewerRule
    (.excl (.unionLeft (.unionLeft (.nested views memberRule (.fact member)))) free)

/-! ## E17: the ends of a span -/

def carolOwns : Fact := (owners file, carol)

def e17 : List Write := [genesis, ⟨10, [.add carolOwns]⟩, ⟨20, [.retire carolOwns]⟩]

theorem e17_unchanged : Unchanged e17 := by
  exact unchanged_cons (by simp)

theorem e17_consistent : Consistent (log e17) :=
  e17_unchanged.consistent

/-- E17: a fact written at 10 and retired at 20 counts from 10 through 19. -/
theorem e17_ends_of_a_span (R : Nat) :
    (10 ≤ R → R < 20 → (snapshot (log e17) R).In (owners file) carol) ∧
      (R < 10 ∨ 20 ≤ R → (snapshot (log e17) R).Out (owners file) carol) := by
  have ownersThis : (snapshot (log e17) R).rule (owners file) = some .this :=
    e17_unchanged.rule (n := owners file) file_version R
  constructor
  · intro lo hi
    refine in_of_holds ownersThis (.fact (counted_iff.2 (facts_log (f := carolOwns)
      e17_unchanged.epochs (x := ⟨10, [.add carolOwns]⟩) (by simp [e17]) (.head _) lo
      (fun y hy m => ?_)
      (fun y hy m => ?_) fun n refers r _ _ => ?_)))
    · simp [e17] at hy
      rcases hy with rfl | rfl | rfl <;> simp [genesis] at m
      exact .inr hi
    · simp [e17] at hy
      rcases hy with rfl | rfl | rfl <;> simp [genesis] at m
      exact .inl (Nat.le_refl _)
    · rcases refers with rfl | k
      · exact e17_unchanged.declared file_version rfl r
      · cases k
  · intro outside
    refine out_unbound (fun e hr => Option.some.inj (hr.symm.trans ownersThis)) ?_
    rintro u ⟨w, ⟨⟨x, hx, rfl, m⟩, le, kept⟩, _⟩
    simp [log, e17] at hx
    rcases hx with rfl | rfl | rfl <;> simp [genesis] at m le kept
    rcases outside with early | late
    · omega
    · exact (kept 20 (by omega) late).1
        (m ▸ stored_log (x := ⟨20, [.retire carolOwns]⟩) (by simp [e17]) (.head _))

/-! ## A namespace retired at 20 and created again at 30 -/

def gone (ns : String) : Write := ⟨20, [.retireNamespace ns]⟩

def back (ns : String) : Write := ⟨30, [.version ns (record 30 (nsRules ns))]⟩

structure Recreated (ns : String) (W : List Write) : Prop where
  known : .version ns (record 0 (nsRules ns)) ∈ genesis.changes
  first : genesis ∈ W
  retired : gone ns ∈ W
  created : back ns ∈ W
  only : ∀ x ∈ W, ∀ ns' rels, .version ns' rels ∈ x.changes →
    x = genesis ∨ x = gone ns ∨ x = back ns

namespace Recreated

variable {ns : String} {W : List Write} (c : Recreated ns W) {n : Subjectset} {r : Nat}
include c

theorem oneVersion :
    ∀ r ns a b, Stored (log W) r (.version ns a) → Stored (log W) r (.version ns b) → a = b := by
  refine oneVersion_log
    (fun r ns => if r = 20 then fun _ => none else record r (nsRules ns))
    fun x hx ns' rels m => ?_
  rcases c.only x hx ns' rels m with rfl | rfl | rfl
  · exact genesis_rels m
  · simp [gone, Change.retireNamespace] at m
    exact m.2
  · simp [back] at m
    obtain ⟨rfl, rfl⟩ := m
    rfl

theorem holding_first
    (m : .version n.object.ns (record 0 (nsRules n.object.ns)) ∈ genesis.changes)
    (before : n.object.ns = ns → r < 20) :
    Holding (log W) n.object.ns r 0 (record 0 (nsRules n.object.ns)) := by
  refine holding_log c.first m (Nat.zero_le r) fun y hy rels' my le => ?_
  rcases c.only y hy _ _ my with rfl | rfl | rfl
  · exact Nat.le_refl _
  · simp [gone, Change.retireNamespace] at my le
    have := before my.1
    omega
  · simp [back] at my le
    have := before my.1
    omega

theorem holding_gone (lo : 20 ≤ r) (hi : r < 30) :
    Holding (log W) ns r 20 (fun _ => none) := by
  refine holding_log (x := gone ns) c.retired (.head _) lo fun y hy rels' my le => ?_
  rcases c.only y hy _ _ my with rfl | rfl | rfl <;> simp [gone, back, genesis] at le ⊢ <;> omega

theorem holding_back (lo : 30 ≤ r) : Holding (log W) ns r 30 (record 30 (nsRules ns)) := by
  refine holding_log (x := back ns) c.created (.head _) lo fun y hy rels' my _ => ?_
  rcases c.only y hy _ _ my with rfl | rfl | rfl <;> simp [gone, back, genesis]

theorem rule (m : .version n.object.ns (record 0 (nsRules n.object.ns)) ∈ genesis.changes)
    (r : Nat) : (snapshot (log W) r).rule n =
      if n.object.ns = ns ∧ 20 ≤ r ∧ r < 30 then none else rules n := by
  by_cases mine : n.object.ns = ns ∧ 20 ≤ r
  · obtain ⟨mine, lo⟩ := mine
    by_cases late : r < 30
    · rw [ite_eq_left ⟨mine, lo, late⟩]
      exact rule_of_holding c.oneVersion (mine ▸ c.holding_gone lo late)
    · rw [ite_eq_right (by omega)]
      exact (rule_of_holding c.oneVersion (mine ▸ c.holding_back (by omega))).trans
        (record_fst _ _ _)
  · rw [ite_eq_right fun k => mine ⟨k.1, k.2.1⟩]
    exact (rule_of_holding c.oneVersion (c.holding_first m fun k =>
      Nat.lt_of_not_le fun l => mine ⟨k, l⟩)).trans (record_fst _ _ _)

theorem declared (m : .version n.object.ns (record 0 (nsRules n.object.ns)) ∈ genesis.changes)
    (some_ : (rules n).isSome) (live : n.object.ns = ns → r < 20 ∨ 30 ≤ r) :
    Declared (log W) r n := by
  rw [← rule_isSome_iff, c.rule m, ite_eq_right fun k => by have := live k.1; omega]
  exact some_

theorem not_declared
    (m : .version n.object.ns (record 0 (nsRules n.object.ns)) ∈ genesis.changes)
    (mine : n.object.ns = ns) (lo : 20 ≤ r) (hi : r < 30) : ¬ Declared (log W) r n := by
  rw [← rule_isSome_iff, c.rule m, ite_eq_left ⟨mine, lo, hi⟩]
  simp

theorem rules_of_rule {e : Rewrite} (hr : (snapshot (log W) r).rule n = some e) :
    rules n = some e := by
  obtain ⟨_, _, _, ⟨⟨x, hx, _, m⟩, _⟩, gives⟩ := declares_of_rule hr
  rcases c.only x hx _ _ m with rfl | rfl | rfl
  · rw [genesis_rels m] at gives
    exact (record_eq gives).1
  · simp [gone, Change.retireNamespace] at m
    simp [m.2] at gives
  · simp [back] at m
    rw [m.2] at gives
    have k := (record_eq gives).1
    rw [← m.1] at k
    exact k

theorem epochs : ∀ r n p, Recorded (log W) r n p → Epoch (log W) r n p := by
  refine epochs_of_versions fun v n rels x p ⟨y, hy, e, m⟩ gives => ?_
  rcases c.only y hy _ _ m with rfl | rfl | rfl
  · obtain ⟨some_, rfl⟩ := record_eq (genesis_rels m ▸ gives)
    exact ⟨Nat.zero_le v, fun r' _ hi => c.declared (genesis_rels m ▸ m)
      (Option.isSome_of_eq_some some_) fun _ => .inl (by simp [genesis] at e; omega),
      fun p k => by omega⟩
  · simp [gone, Change.retireNamespace] at m
    simp [m.2] at gives
  · simp [back] at m
    obtain ⟨some_, rfl⟩ := record_eq (m.2 ▸ gives)
    have known : .version n.object.ns (record 0 (nsRules n.object.ns)) ∈ genesis.changes :=
      m.1.symm ▸ c.known
    exact ⟨Nat.le_of_eq e, fun r' lo _ => c.declared known
      (Option.isSome_of_eq_some (m.1 ▸ some_)) fun _ => .inr lo,
      fun q k => c.not_declared known m.1 (by omega) (by omega)⟩

theorem consistent : Consistent (log W) := ⟨c.oneVersion, c.epochs⟩

end Recreated

/-! ## E18: a retired relation and a later one of the same name -/

def aliceMember : Fact := (members eng, alice)

def e18 : List Write := [genesis, ⟨12, [.add aliceMember]⟩, gone "team", back "team"]

theorem e18_recreated : Recreated "team" e18 := by
  refine ⟨team_version, by simp [e18], by simp [e18], by simp [e18], fun x hx ns rels m => ?_⟩
  simp [e18] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> simp at m ⊢

theorem e18_consistent : Consistent (log e18) :=
  e18_recreated.consistent

theorem e18_orphaned (R : Nat) (late : 20 ≤ R) (u : Subject) :
    ¬ (snapshot (log e18) R).facts (members eng) u := by
  rintro ⟨w, c⟩
  obtain ⟨x, hx, rfl, m⟩ := c.1.1
  simp [log, e18] at hx
  rcases hx with rfl | rfl | rfl | rfl <;>
    simp [genesis, gone, back, Change.retireNamespace] at m
  exact retired_for_good (.inl rfl)
    (e18_recreated.not_declared team_version rfl (Nat.le_refl 20) (by omega))
    (by decide) late ((counts_iff_epoch_test e18_recreated.epochs).2 c)

/-- E18: the fact counts at 15, and not at 25 or 35, though the name is back. -/
theorem e18_refers_to_the_first_relation :
    (snapshot (log e18) 15).In (members eng) alice ∧
      (snapshot (log e18) 25).Out (members eng) alice ∧
      (snapshot (log e18) 35).Out (members eng) alice := by
  have this_ : ∀ R e, (snapshot (log e18) R).rule (members eng) = some e → e = .this :=
    fun R e hr => (Option.some.inj (e18_recreated.rules_of_rule hr)).symm
  refine ⟨?_, out_unbound (this_ 25) (e18_orphaned 25 (by omega)),
    out_unbound (this_ 35) (e18_orphaned 35 (by omega))⟩
  refine in_of_holds (e := .this) (e18_recreated.rule team_version 15) (.fact (counted_iff.2
    (facts_log (f := aliceMember) e18_recreated.epochs (x := ⟨12, [.add aliceMember]⟩)
      (by simp [e18]) (.head _) (by decide) (fun y hy m => ?_) (fun y hy m => ?_)
      fun n refers r _ hi => ?_)))
  · simp [e18] at hy
    rcases hy with rfl | rfl | rfl | rfl <;>
      simp [genesis, gone, back, Change.retireNamespace] at m
  · simp [e18] at hy
    rcases hy with rfl | rfl | rfl | rfl <;>
      simp [genesis, gone, back, Change.retireNamespace] at m ⊢
  · rcases refers with rfl | k
    · exact e18_recreated.declared team_version rfl fun _ => .inl (by omega)
    · cases k

/-! ## E29: a subject whose relation is retired -/

def engViews : Fact := (viewers file, .set (members eng))

def mallory : Subject := .identity "mallory"

def malloryMember : Fact := (members eng, mallory)

def e29 : List Write :=
  [genesis, ⟨12, [.add engViews]⟩, gone "team", back "team", ⟨31, [.add malloryMember]⟩,
    ⟨36, [.add engViews]⟩]

theorem e29_recreated : Recreated "team" e29 := by
  refine ⟨team_version, by simp [e29], by simp [e29], by simp [e29], fun x hx ns rels m => ?_⟩
  simp [e29] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at m ⊢

theorem e29_consistent : Consistent (log e29) :=
  e29_recreated.consistent

theorem e29_member_counts (R : Nat) (late : 31 ≤ R) :
    (snapshot (log e29) R).facts (members eng) mallory := by
  refine facts_log (f := malloryMember) e29_recreated.epochs
    (x := ⟨31, [.add malloryMember]⟩) (by simp [e29])
    (.head _) late (fun y hy m => ?_) (fun y hy m => ?_) fun n refers r lo _ => ?_
  · simp [e29] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [genesis, gone, back, Change.retireNamespace] at m
  · simp [e29] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [genesis, gone, back, Change.retireNamespace, engViews, malloryMember, viewers,
        members, file, eng] at m ⊢
  · rcases refers with rfl | k
    · exact e29_recreated.declared team_version rfl fun _ => .inr (Nat.le_trans (by decide) lo)
    · cases k

theorem e29_file_throughout (a b : Nat) : Throughout (log e29) (viewers file) a b :=
  fun _ _ _ => e29_recreated.declared file_version rfl fun k => by simp [viewers, file] at k

theorem e29_viewer_fact_spans (R : Nat) (late : 12 ≤ R) (before : R < 36) :
    Spans (log e29) engViews 12 R := by
  refine ⟨stored_log (x := ⟨12, [.add engViews]⟩) (by simp [e29]) (.head _), late,
    fun r lo hi => ⟨?_, fun gt => ?_⟩⟩
  all_goals
    rintro ⟨x, hx, ex, m⟩
    simp [log, e29] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [genesis, gone, back, Change.retireNamespace, engViews, malloryMember, viewers,
        members, file, eng] at m ex
  all_goals omega

theorem e29_within_35 : Within (snapshot (log e29) 35) [malloryMember] := by
  refine ⟨fun n e => e29_recreated.rules_of_rule, fun n u ⟨w, c⟩ => ?_⟩
  obtain ⟨x, hx, rfl, m⟩ := c.1.1
  have le := c.1.2.1
  simp [log, e29] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [genesis, gone, back, Change.retireNamespace] at m le
  · exact (retired_for_good (n := members eng) (.inr (congrArg Prod.snd m))
      (e29_recreated.not_declared team_version rfl (Nat.le_refl 20) (by omega))
      (by decide) (by omega) ((counts_iff_epoch_test e29_recreated.epochs).2 c)).elim
  · simp [m]

/-- E29: at 35 the fact bound to the first `member` is orphaned. -/
theorem e29_orphaned_subject :
    (snapshot (log e29) 35).Out (viewers file) mallory ∧
      (snapshot (log e29) 35).Out (viewers file) (.set (members eng)) ∧
      (snapshot (log e29) 35).In (members eng) mallory := by
  have out : ∀ s, s = mallory ∨ s = .set (members eng) →
      (snapshot (log e29) 35).Out (viewers file) s := by
    intro s hs
    refine e29_within_35.out (T := fun m => m = members eng) (Cases.closed ?_ ?_)
      (by simp [members, viewers, file, eng])
    · intro n u h _ _
      simp [malloryMember] at h
      exact h.1
    · rintro o (⟨u, h, _⟩ | h | ⟨u, p, h, _⟩) _
      · simp [malloryMember, viewers, members] at h
      · simp [owners, members] at h
      · simp [malloryMember, parents, members] at h
  refine ⟨out _ (.inl rfl), out _ (.inr rfl), ?_⟩
  exact in_of_holds (e := .this) (e29_recreated.rule team_version 35)
    (.fact (counted_iff.2 (e29_member_counts 35 (by omega))))

/-- E29: written again at 36, the fact refers to the second `member` and counts. -/
theorem e29_written_again :
    (snapshot (log e29) 36).In (viewers file) mallory ∧
      (snapshot (log e29) 36).In (viewers file) (.set (members eng)) := by
  have within : Within (snapshot (log e29) 36) [malloryMember, engViews] := by
    refine ⟨fun n e => e29_recreated.rules_of_rule, fun n u ⟨w, c⟩ => ?_⟩
    obtain ⟨x, hx, rfl, m⟩ := c.1.1
    simp [log, e29] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [genesis, gone, back, Change.retireNamespace] at m <;> simp [m]
  have no : ∀ s, ¬ (snapshot (log e29) 36).upper (viewers file) right s := fun _ =>
    within.nothing_banned (by decide)
  have views : (snapshot (log e29) 36).Counted (viewers file) (.set (members eng)) := by
    refine counted_iff.2 (facts_log (f := engViews) e29_recreated.epochs
      (x := ⟨36, [.add engViews]⟩) (by simp [e29])
      (.head _) (Nat.le_refl _) (by simp [e29, genesis, gone, back, Change.retireNamespace])
      (by simp [e29, genesis, gone, back, Change.retireNamespace, engViews, malloryMember,
        viewers, members, file, eng])
      fun n refers r lo hi => ?_)
    · rcases refers with rfl | k
      · exact e29_file_throughout r r r (Nat.le_refl _) (Nat.le_refl _)
      · cases k
        exact e29_recreated.declared team_version rfl fun _ => .inr (Nat.le_trans (by decide) lo)
  have viewerRule := e29_recreated.rule (n := viewers file) file_version 36
  refine ⟨in_through_eng viewerRule (e29_recreated.rule team_version 36) views
      (counted_iff.2 (e29_member_counts 36 (by omega))) (no _),
    in_of_holds (e := viewer) viewerRule (.excl (.unionLeft (.unionLeft (.fact views))) (no _))⟩

/-- The snapshot had the epoch test been made on the subjectset's relation
alone. -/
noncomputable def subjectsetOnly (h : History) (R : Nat) : Snapshot :=
  ⟨(snapshot h R).rule,
    fun n s => ∃ w, Spans h (n, s) w R ∧ ∃ p, Recorded h R n p ∧ p ≤ w⟩

/-- Testing only the subjectset's relation is wrong: on E29's facts it makes
mallory a member. -/
theorem subjectset_relation_alone_is_not_enough :
    (subjectsetOnly (log e29) 35).In (viewers file) mallory ∧
      (snapshot (log e29) 35).Out (viewers file) mallory := by
  refine ⟨?_, e29_orphaned_subject.1⟩
  have within : Within (subjectsetOnly (log e29) 35) [malloryMember, engViews] := by
    refine ⟨fun n e => e29_recreated.rules_of_rule, fun n u ⟨w, spans, _⟩ => ?_⟩
    obtain ⟨x, hx, rfl, m⟩ := spans.1
    simp [log, e29] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [genesis, gone, back, Change.retireNamespace] at m <;> simp [m]
  have views : (subjectsetOnly (log e29) 35).Counted (viewers file) (.set (members eng)) :=
    ⟨rule_isSome_iff.2 (e29_file_throughout 35 35 35 (Nat.le_refl _) (Nat.le_refl _)),
      12, e29_viewer_fact_spans 35 (by omega) (by omega),
      (throughout_iff_recorded e29_recreated.epochs (by omega)).1 (e29_file_throughout 12 35)⟩
  have member : (subjectsetOnly (log e29) 35).Counted (members eng) mallory := by
    obtain ⟨w, spans, test⟩ := e29_member_counts 35 (by omega)
    obtain ⟨p, k, early⟩ := test _ (.inl rfl)
    exact ⟨rule_isSome_iff.2 (declared_of_recorded k), w, spans, p, k, early⟩
  refine in_through_eng (e29_recreated.rule file_version 35) (e29_recreated.rule team_version 35)
    views member (within.nothing_banned (by decide))

/-! ## E39: a retirement stored late -/

/-- E39: a check at 35 doesn't count the first fact. -/
theorem e39_not_counted {seen : History} (view : View (log e29) seen 35) :
    ¬ (snapshot seen 35).facts engViews.1 engViews.2 := by
  rw [view.snapshot_eq]
  intro h
  have := e29_within_35.facts _ _ h
  simp [engViews, malloryMember, viewers, members, file, eng] at this

def e39Stored : List Write := [genesis, ⟨12, [.add engViews]⟩]

/-- E39 without A1: before the writes at 20, 30 and 31 are stored, a check at 35
would count the first fact. -/
theorem e39_without_A1 :
    (∀ w, log e39Stored w → log e29 w) ∧ ¬ View (log e29) (log e39Stored) 35 ∧
      (snapshot (log e39Stored) 35).facts engViews.1 engViews.2 := by
  have u : Unchanged e39Stored := unchanged_cons (by simp)
  have sub : ∀ w, log e39Stored w → log e29 w := by
    intro w hw
    simp [log, e39Stored] at hw
    rcases hw with rfl | rfl <;> simp [log, e29]
  have counted : (snapshot (log e39Stored) 35).facts engViews.1 engViews.2 := by
    refine facts_log (f := engViews) u.epochs (x := ⟨12, [.add engViews]⟩)
      (by simp [e39Stored]) (.head _) (by decide) (by simp [e39Stored, genesis])
      (by simp [e39Stored, genesis]) fun n refers r _ _ => ?_
    rcases refers with rfl | k
    · exact u.declared file_version rfl r
    · cases k
      exact u.declared team_version rfl r
  exact ⟨sub, fun view => e39_not_counted view counted, counted⟩

/-! ### A fact that counts for an earlier relation -/

def bobMember : Fact := (members eng, bob)

def earlierRelation : List Write :=
  [genesis, ⟨10, [.add bobMember]⟩, gone "team", back "team", ⟨36, [.add engViews]⟩]

theorem earlierRelation_recreated : Recreated "team" earlierRelation := by
  refine ⟨team_version, by simp [earlierRelation], by simp [earlierRelation],
    by simp [earlierRelation], fun x hx ns rels m => ?_⟩
  simp [earlierRelation] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp at m ⊢

theorem earlierRelation_consistent : Consistent (log earlierRelation) :=
  earlierRelation_recreated.consistent

/-- Without A1: a view that holds the fact written at 36, but neither version of
`team` under it, counts it for the first `member`, so bob is in `viewer`. The two
facts count together at no revision. -/
theorem counts_for_an_earlier_relation :
    ∃ seen : History, (∀ w, seen w → log earlierRelation w) ∧
      (snapshot seen 36).In (viewers file) bob ∧
      ∀ R, ¬ ((snapshot (log earlierRelation) R).facts engViews.1 engViews.2 ∧
        (snapshot (log earlierRelation) R).facts bobMember.1 bobMember.2) := by
  let W : List Write := [genesis, ⟨10, [.add bobMember]⟩, ⟨36, [.add engViews]⟩]
  have u : Unchanged W := unchanged_cons (by simp)
  have sub : ∀ w, log W w → log earlierRelation w := by
    intro w hw
    simp [log, W] at hw
    rcases hw with rfl | rfl | rfl <;> simp [log, earlierRelation]
  refine ⟨log W, sub, ?_, ?_⟩
  · have within : Within (snapshot (log W) 36) [bobMember, engViews] := by
      refine ⟨fun n e => u.rules_of_rule fun _ k => k, fun n a ⟨w, c⟩ => ?_⟩
      obtain ⟨x, hx, rfl, m⟩ := c.1.1
      simp [log, W] at hx
      rcases hx with rfl | rfl | rfl <;> simp [genesis] at m <;> simp [m]
    refine in_through_eng (u.rule file_version 36) (u.rule team_version 36)
      (counted_iff.2 (facts_log (f := engViews) u.epochs (x := ⟨36, [.add engViews]⟩)
        (by simp [W]) (.head _) (by decide) (by simp [W, genesis]) (by simp [W, genesis])
        fun n refers r _ _ => ?_))
      (counted_iff.2 (facts_log (f := bobMember) u.epochs (x := ⟨10, [.add bobMember]⟩)
        (by simp [W]) (.head _) (by decide) (by simp [W, genesis])
        (by simp [W, genesis, engViews, bobMember, viewers, members])
        fun n refers r _ _ => ?_)) (within.nothing_banned (by decide))
    · rcases refers with rfl | k
      · exact u.declared file_version rfl r
      · cases k
        exact u.declared team_version rfl r
    · rcases refers with rfl | k
      · exact u.declared team_version rfl r
      · cases k
  · rintro R ⟨⟨w, c⟩, k⟩
    obtain ⟨x, hx, rfl, m⟩ := c.1.1
    have le := c.1.2.1
    simp [log, earlierRelation] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;>
      simp [genesis, gone, back, Change.retireNamespace, engViews, bobMember, viewers,
        members] at m le
    refine retired_fact_never_returns (n := members eng) (r := 20) earlierRelation_consistent
      (.inl rfl) (earlierRelation_recreated.not_declared team_version rfl (Nat.le_refl 20)
        (by omega)) (by omega) (fun w ⟨y, hy, e, my⟩ _ => ?_) k
    simp [log, earlierRelation] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl <;>
      simp [genesis, gone, back, Change.retireNamespace, engViews, bobMember, viewers,
        members] at my e
    omega

def bobViews : Fact := (viewers file, bob)

def engBanned : Fact := (banned file, .set (members eng))

def e29Excluded : List Write :=
  [genesis, ⟨10, [.add bobMember, .add bobViews]⟩, ⟨12, [.add engBanned]⟩, gone "team",
    back "team", ⟨31, [.add bobMember]⟩]

theorem e29Excluded_recreated : Recreated "team" e29Excluded := by
  refine ⟨team_version, by simp [e29Excluded], by simp [e29Excluded], by simp [e29Excluded],
    fun x hx ns rels m => ?_⟩
  simp [e29Excluded] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at m ⊢

theorem e29Excluded_consistent : Consistent (log e29Excluded) :=
  e29Excluded_recreated.consistent

/-- E29 on the excluded side: the orphaned ban stops excluding bob, so he is
added. -/
theorem e29_orphaned_on_the_excluded_side :
    (snapshot (log e29Excluded) 15).Out (viewers file) bob ∧
      (snapshot (log e29Excluded) 35).In (viewers file) bob := by
  have counts := fun (x : Write) (f : Fact) (R : Nat) =>
    facts_log_never (W := e29Excluded) (x := x) (f := f) (R := R) e29Excluded_recreated.epochs
      (by simp [e29Excluded, genesis, gone, back, Change.retireNamespace])
  have viewerRule := fun R => e29Excluded_recreated.rule (n := viewers file) file_version R
  have fileLive : ∀ r o, o = viewers file ∨ o = banned file →
      Declared (log e29Excluded) r o := by
    rintro r o (rfl | rfl) <;>
      exact e29Excluded_recreated.declared file_version rfl fun k => by
        simp [viewers, banned, file] at k
  constructor
  · have member : (snapshot (log e29Excluded) 15).Counted (members eng) bob := by
      refine counted_iff.2 (counts ⟨10, [.add bobMember, .add bobViews]⟩ bobMember 15
        (by simp [e29Excluded]) (.head _) (by decide) (fun y hy m => ?_) ?_)
      · simp [e29Excluded] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [genesis, gone, back, Change.retireNamespace, bobMember, bobViews, engBanned,
            viewers, banned, members, file, eng] at m ⊢
      rintro n (rfl | k) r _ hi
      · exact e29Excluded_recreated.declared team_version rfl fun _ => .inl (by omega)
      · cases k
    have ban : (snapshot (log e29Excluded) 15).Counted (banned file) (.set (members eng)) := by
      refine counted_iff.2 (counts ⟨12, [.add engBanned]⟩ engBanned 15
        (by simp [e29Excluded]) (.head _) (by decide) (fun y hy m => ?_) ?_)
      · simp [e29Excluded] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [genesis, gone, back, Change.retireNamespace, bobMember, bobViews, engBanned,
            viewers, banned, members, file, eng] at m ⊢
      rintro n (rfl | k) r _ hi
      · exact fileLive _ _ (.inr rfl)
      · cases k
        exact e29Excluded_recreated.declared team_version rfl fun _ => .inl (by omega)
    exact out_of_excluded (viewerRule 15) (lower_of_holds (.computed (q := "banned")
      (e29Excluded_recreated.rule (n := banned file) file_version 15)
      (.nested (m := members eng) ban (e29Excluded_recreated.rule team_version 15)
        (.fact member))))
  · have within : Within (snapshot (log e29Excluded) 35) [bobMember, bobViews] := by
      refine ⟨fun n e => e29Excluded_recreated.rules_of_rule, fun n u ⟨w, c⟩ => ?_⟩
      obtain ⟨x, hx, rfl, m⟩ := c.1.1
      simp [log, e29Excluded] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [genesis, gone, back, Change.retireNamespace] at m
      · rcases m with m | m <;> simp [m]
      · exact (retired_for_good (n := members eng) (.inr (congrArg Prod.snd m))
          (e29Excluded_recreated.not_declared team_version rfl (Nat.le_refl 20) (by omega))
          (by decide) (by omega)
          ((counts_iff_epoch_test e29Excluded_recreated.epochs).2 c)).elim
      · simp [m]
    have views : (snapshot (log e29Excluded) 35).Counted (viewers file) bob := by
      refine counted_iff.2 (counts ⟨10, [.add bobMember, .add bobViews]⟩ bobViews 35
        (by simp [e29Excluded]) (.tail _ (.head _)) (by decide) (fun y hy m => ?_) ?_)
      · simp [e29Excluded] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [genesis, gone, back, Change.retireNamespace, bobMember, bobViews, engBanned,
            viewers, banned, members, file, eng] at m ⊢
      rintro n (rfl | k) r _ _
      · exact fileLive _ _ (.inl rfl)
      · cases k
    refine in_of_holds (e := viewer) (viewerRule 35)
      (.excl (.unionLeft (.unionLeft (.fact views))) (within.nothing_banned (by decide)))

/-! ### Both relations in one namespace -/

def both : String → Option Rewrite :=
  fun r => if r = "reader" ∨ r = "group" then some .this else none

def readerOnly : String → Option Rewrite := fun r => if r = "reader" then some .this else none

def note : Resource := ⟨"note", "x"⟩

def groupReads : Fact := (⟨note, "reader"⟩, .set ⟨note, "group"⟩)

/-- `group` retired and declared again at 30: it records 30, `reader` still 0. -/
def rejoined : String → Option (Rewrite × Nat) :=
  fun r => if r = "reader" then some (.this, 0) else if r = "group" then some (.this, 30) else none

def oneNamespace : List Write :=
  [⟨0, [.version "note" (record 0 both)]⟩, ⟨12, [.add groupReads]⟩,
    ⟨20, [.version "note" (record 0 readerOnly)]⟩, ⟨30, [.version "note" rejoined]⟩]

theorem oneNamespace_oneVersion :
    ∀ r ns a b, Stored (log oneNamespace) r (.version ns a) →
      Stored (log oneNamespace) r (.version ns b) → a = b := by
  refine oneVersion_log (fun r _ => if r = 0 then record 0 both
    else if r = 20 then record 0 readerOnly else rejoined) fun x hx ns rels m => ?_
  simp [oneNamespace] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> simp at m ⊢ <;> exact m.2

theorem oneNamespace_declared (r : Nat) (id q : String)
    (live : q = "reader" ∨ q = "group" ∧ (r < 20 ∨ 30 ≤ r)) :
    Declared (log oneNamespace) r ⟨⟨"note", id⟩, q⟩ := by
  by_cases first : r < 20
  · refine declared_log (x := ⟨0, [.version "note" (record 0 both)]⟩) (rels := record 0 both)
      (by simp [oneNamespace]) (.head _) ?_ (Nat.zero_le r) fun y hy rels' my le => ?_
    · rcases live with rfl | ⟨rfl, _⟩ <;> rfl
    simp [oneNamespace] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> simp at my le ⊢ <;> omega
  by_cases second : r < 30
  · refine declared_log (x := ⟨20, [.version "note" (record 0 readerOnly)]⟩)
      (rels := record 0 readerOnly) (by simp [oneNamespace]) (.head _) ?_
      (show 20 ≤ r by omega) fun y hy rels' my le => ?_
    · rcases live with rfl | ⟨_, k⟩
      · rfl
      · omega
    simp [oneNamespace] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> simp at my le ⊢ <;> omega
  · refine declared_log (x := ⟨30, [.version "note" rejoined]⟩) (rels := rejoined)
      (by simp [oneNamespace]) (.head _) ?_ (show 30 ≤ r by omega) fun y hy rels' my _ => ?_
    · rcases live with rfl | ⟨rfl, _⟩ <;> rfl
    simp [oneNamespace] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> simp at my ⊢

theorem oneNamespace_epochs : ∀ r n p, Recorded (log oneNamespace) r n p →
    Epoch (log oneNamespace) r n p := by
  refine epochs_of_versions fun v ⟨⟨ns, id⟩, q⟩ rels x p ⟨y, hy, e, m⟩ gives => ?_
  simp [log, oneNamespace] at hy
  rcases hy with rfl | rfl | rfl | rfl <;> simp at m e <;> obtain ⟨rfl, rfl⟩ := m <;> subst e
  · obtain ⟨k, rfl⟩ := record_eq gives
    simp [both] at k
    exact ⟨Nat.le_refl _, fun r' _ hi => oneNamespace_declared r' id q
      (k.1.imp_right fun g => ⟨g, .inl (by omega)⟩), fun k k' => by omega⟩
  · obtain ⟨k, rfl⟩ := record_eq gives
    simp [readerOnly] at k
    exact ⟨Nat.zero_le _, fun r' _ _ => oneNamespace_declared r' id q (.inl k.1),
      fun k k' => by omega⟩
  · simp only [rejoined] at gives
    split at gives
    next reader =>
      cases gives
      exact ⟨Nat.zero_le _, fun r' _ _ => oneNamespace_declared r' id q (.inl reader),
        fun k k' => by omega⟩
    split at gives
    next group =>
      cases gives
      refine ⟨Nat.le_refl _, fun r' lo _ => oneNamespace_declared r' id q (.inr ⟨group, .inr lo⟩),
        fun k k' => ?_⟩
      obtain rfl : k = 29 := by omega
      refine not_declared_of_holding (v := 20) (rels := record 0 readerOnly)
        oneNamespace_oneVersion (holding_log
          (x := ⟨20, [.version "note" (record 0 readerOnly)]⟩) (by simp [oneNamespace])
          (.head _) (by decide) fun y hy rels' my le => ?_) (by simp [record, readerOnly, group])
      simp [oneNamespace] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> simp at my le ⊢
    next => cases gives

theorem oneNamespace_consistent : Consistent (log oneNamespace) :=
  ⟨oneNamespace_oneVersion, oneNamespace_epochs⟩

/-- E29 in one namespace: `note` retires `group`, keeps `reader`, and brings
`group` back. -/
theorem e29_one_namespace : ¬ (snapshot (log oneNamespace) 35).facts groupReads.1 groupReads.2 := by
  refine retired_fact_never_returns (n := ⟨note, "group"⟩) (r := 20) oneNamespace_consistent
    (.inr rfl) ?_ (by omega) fun w ⟨x, hx, e, m⟩ _ => ?_
  · exact not_declared_of_holding oneNamespace_oneVersion (rels := record 0 readerOnly)
      (.self (stored_log (x := ⟨20, [.version "note" (record 0 readerOnly)]⟩)
        (by simp [oneNamespace]) (.head _))) rfl
  · simp [log, oneNamespace] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp at m e <;> omega

/-! ## E30: a parent's namespace is retired -/

def parentOfFile : Fact := (parents file, .resource specs)

def bobViewsSpecs : Fact := (viewers specs, bob)

def aliceViewsSpecs : Fact := (viewers specs, alice)

def e30 : List Write :=
  [genesis, ⟨12, [.add parentOfFile, .add bobViewsSpecs]⟩, gone "folder", back "folder",
    ⟨31, [.add aliceViewsSpecs]⟩]

theorem e30_recreated : Recreated "folder" e30 := by
  refine ⟨folder_version, by simp [e30], by simp [e30], by simp [e30], fun x hx ns rels m => ?_⟩
  simp [e30] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp at m ⊢

theorem e30_consistent : Consistent (log e30) :=
  e30_recreated.consistent

/-- E30: a resource member refers to no relation, so the `parent` fact counts
throughout. -/
theorem e30_parent_fact_counts (R : Nat) (late : 12 ≤ R) :
    (snapshot (log e30) R).Counted (parents file) (.resource specs) := by
  refine counted_iff.2 (facts_log_never (f := parentOfFile)
      (x := ⟨12, [.add parentOfFile, .add bobViewsSpecs]⟩) (R := R) e30_recreated.epochs
    (by simp [e30, genesis, gone, back, Change.retireNamespace])
    (by simp [e30]) (.head _) late (fun y hy m => ?_) ?_)
  · simp [e30] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl <;>
      simp [genesis, gone, back, Change.retireNamespace, parentOfFile, bobViewsSpecs,
        aliceViewsSpecs, parents, viewers, file, specs, alice, bob] at m ⊢
  rintro n (rfl | k) r _ _
  · exact e30_recreated.declared file_version rfl fun k => by
      simp [parentOfFile, parents, file] at k
  · cases k

theorem e30_added (R : Nat) (n : Subjectset) (u : Subject)
    (h : (snapshot (log e30) R).facts n u) :
    (n, u) = parentOfFile ∨ ((n, u) = bobViewsSpecs ∧ R < 20) ∨
      ((n, u) = aliceViewsSpecs ∧ 31 ≤ R) := by
  obtain ⟨w, c⟩ := h
  obtain ⟨x, hx, rfl, m⟩ := c.1.1
  have le := c.1.2.1
  simp [log, e30] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;>
    simp [genesis, gone, back, Change.retireNamespace] at m le
  · rcases m with m | m
    · exact .inl m
    · refine .inr (.inl ⟨m, Nat.lt_of_not_le fun late => ?_⟩)
      exact retired_for_good (n := viewers specs) (.inl (congrArg Prod.fst m).symm)
        (e30_recreated.not_declared folder_version rfl (Nat.le_refl 20) (by omega))
        (by decide) late ((counts_iff_epoch_test e30_recreated.epochs).2 c)
  · exact .inr (.inr ⟨m, le⟩)

theorem e30_within (R : Nat) (F : Facts) (holds : ∀ n u,
    (n, u) = parentOfFile ∨ ((n, u) = bobViewsSpecs ∧ R < 20) ∨
      ((n, u) = aliceViewsSpecs ∧ 31 ≤ R) → (n, u) ∈ F) : Within (snapshot (log e30) R) F :=
  ⟨fun _ _ => e30_recreated.rules_of_rule, fun n u h => holds n u (e30_added R n u h)⟩

/-- E30: a fact under `viewer` at the parent leads from the file to it. -/
theorem e30_in_through_parent (R : Nat) (s : Subject) (parent : 12 ≤ R)
    (folderLive : R < 20 ∨ 30 ≤ R) (child : (snapshot (log e30) R).Counted (viewers specs) s)
    (none_ : ∀ o, ¬ (snapshot (log e30) R).upper (viewers o) right s) :
    (snapshot (log e30) R).In (viewers file) s := by
  have fileRule : (snapshot (log e30) R).rule (viewers file) = some viewer := by
    rw [e30_recreated.rule file_version, ite_eq_right fun k => by simp [viewers, file] at k]
    rfl
  have specsRule : (snapshot (log e30) R).rule (viewers specs) = some viewer := by
    rw [e30_recreated.rule folder_version, ite_eq_right fun k => by have := k.2; omega]
    rfl
  exact in_of_holds fileRule (.excl (.unionRight (.via (u := .resource specs) (p := specs)
    (e30_parent_fact_counts R parent) rfl specsRule
    (.excl (.unionLeft (.unionLeft (.fact child))) (none_ _)))) (none_ _))

/-- E30: before the namespace is retired, the parent leads to its `viewer`. -/
theorem e30_at_15 : (snapshot (log e30) 15).In (viewers file) bob := by
  have within := e30_within 15 [parentOfFile, bobViewsSpecs] fun n u h => by
    rcases h with h | h | h
    · simp [h]
    · simp [h.1]
    · omega
  refine e30_in_through_parent 15 bob (by omega) (.inl (by omega)) ?_ fun o =>
    within.nothing_banned (by decide)
  refine counted_iff.2 (facts_log_never (f := bobViewsSpecs)
      (x := ⟨12, [.add parentOfFile, .add bobViewsSpecs]⟩) (R := 15) e30_recreated.epochs
    (by simp [e30, genesis, gone, back, Change.retireNamespace])
    (by simp [e30]) (.tail _ (.head _)) (by decide) (fun y hy m => ?_) ?_)
  · simp [e30] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl <;>
      simp [genesis, gone, back, Change.retireNamespace, parentOfFile, bobViewsSpecs,
        aliceViewsSpecs, parents, viewers, file, specs, alice, bob] at m ⊢
  rintro n (rfl | k) r _ hi
  · exact e30_recreated.declared folder_version rfl fun _ => .inl (by omega)
  · cases k

/-- E30: at 25 the parent leads nowhere, because `folder` has no `viewer`. -/
theorem e30_at_25 (s : Subject) : (snapshot (log e30) 25).Out (viewers file) s := by
  have within := e30_within 25 [parentOfFile] fun n u h => by
    rcases h with h | h | h
    · simp [h]
    · omega
    · omega
  refine within.out (T := fun m => m = parents file) (Cases.closed ?_ ?_)
    (by simp [parents, viewers])
  · intro n u h _ _
    simp [parentOfFile] at h
    exact h.1
  · rintro o (⟨u, h, _⟩ | h | ⟨u, p, h, hp, hx⟩) _
    · simp [parentOfFile, viewers, parents] at h
    · simp [owners, parents] at h
    · simp [viewers, parents] at hx

/-- E30: at 35 the parent leads to the new `viewer`, and not to what the old one
held. -/
theorem e30_at_35 :
    (snapshot (log e30) 35).In (viewers file) alice ∧
      (snapshot (log e30) 35).Out (viewers file) bob := by
  have within := e30_within 35 [parentOfFile, aliceViewsSpecs] fun n u h => by
    rcases h with h | h | h
    · simp [h]
    · omega
    · simp [h.1]
  constructor
  · refine e30_in_through_parent 35 alice (by omega) (.inr (by omega)) ?_ fun o =>
      within.nothing_banned (by decide)
    refine counted_iff.2 (facts_log_never (f := aliceViewsSpecs) (x := ⟨31, [.add aliceViewsSpecs]⟩)
        (R := 35) e30_recreated.epochs
    (by simp [e30, genesis, gone, back, Change.retireNamespace])
      (by simp [e30]) (.head _) (by decide) (fun y hy m => ?_) ?_)
    · simp [e30] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl <;>
        simp [genesis, gone, back, Change.retireNamespace, parentOfFile, bobViewsSpecs,
          aliceViewsSpecs, parents, viewers, file, specs, alice, bob] at m ⊢
    rintro n (rfl | k) r lo _
    · exact e30_recreated.declared folder_version rfl fun _ => .inr (Nat.le_trans (by decide) lo)
    · cases k
  · refine within.out (T := fun _ => False) (Cases.closed ?_ ?_) id
    · intro n u h _ hu
      simp [parentOfFile, aliceViewsSpecs] at h
      rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [alice, bob] at hu
    · rintro o (⟨u, h, hu⟩ | h | ⟨u, p, _, _, h⟩) _
      · simp [parentOfFile, aliceViewsSpecs] at h
        rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [alice, bob] at hu
      · exact h
      · exact h

/-! ## E32: `this`, removed and brought back -/

def viewerIs (e : Rewrite) : String → Option Rewrite :=
  fun r => if r = "viewer" then some e else if r = "owner" then some .this else none

def malloryViews : Fact := (viewers file, mallory)

def e32 : List Write :=
  [⟨0, [.version "file" (record 0 (viewerIs .this))]⟩, ⟨12, [.add malloryViews]⟩,
    ⟨20, [.version "file" (record 0 (viewerIs (.computed "owner")))]⟩,
    ⟨30, [.version "file" (record 0 (viewerIs (.union .this (.computed "owner"))))]⟩]

theorem e32_oneVersion :
    ∀ r ns a b, Stored (log e32) r (.version ns a) → Stored (log e32) r (.version ns b) →
      a = b := by
  refine oneVersion_log (fun r _ => record 0 (viewerIs
      (if r = 0 then .this else if r = 20 then .computed "owner"
        else .union .this (.computed "owner")))) fun x hx ns rels m => ?_
  simp [e32] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> simp at m ⊢ <;> exact m.2

/-- The version of `file` that holds at `R`. -/
def e32Viewer (R : Nat) : Rewrite :=
  if R < 20 then .this else if R < 30 then .computed "owner" else .union .this (.computed "owner")

theorem e32_rule (R : Nat) (id q : String) :
    (snapshot (log e32) R).rule ⟨⟨"file", id⟩, q⟩ = viewerIs (e32Viewer R) q := by
  unfold e32Viewer
  split
  next early =>
    refine (rule_of_holding (n := ⟨⟨"file", id⟩, q⟩) e32_oneVersion (holding_log
      (x := ⟨0, [.version "file" (record 0 (viewerIs .this))]⟩) (by simp [e32]) (.head _)
      (Nat.zero_le R) ?_)).trans (record_fst _ _ _)
    intro y hy rels' my le
    simp [e32] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> simp at my le ⊢ <;> omega
  next =>
    split
    next before =>
      refine (rule_of_holding (n := ⟨⟨"file", id⟩, q⟩) (v := 20) e32_oneVersion (holding_log
        (x := ⟨20, [.version "file" (record 0 (viewerIs (.computed "owner")))]⟩) (by simp [e32])
        (.head _) (show 20 ≤ R by omega) ?_)).trans (record_fst _ _ _)
      intro y hy rels' my le
      simp [e32] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> simp at my le ⊢ <;> omega
    next =>
      refine (rule_of_holding (n := ⟨⟨"file", id⟩, q⟩) (v := 30) e32_oneVersion (holding_log
        (x := ⟨30, [.version "file" (record 0 (viewerIs (.union .this (.computed "owner"))))]⟩)
        (by simp [e32]) (.head _) (show 30 ≤ R by omega) ?_)).trans (record_fst _ _ _)
      intro y hy rels' my le
      simp [e32] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> simp at my le ⊢

theorem e32_epochs : ∀ r n p, Recorded (log e32) r n p → Epoch (log e32) r n p := by
  rintro r ⟨⟨ns, id⟩, q⟩ p ⟨v, rels, x, ⟨⟨y, hy, _, m⟩, _⟩, gives⟩
  have shape : ns = "file" ∧ p = 0 ∧ (q = "viewer" ∨ q = "owner") := by
    have any : ∀ e, record 0 (viewerIs e) q = some (x, p) →
        p = 0 ∧ (q = "viewer" ∨ q = "owner") := by
      intro e k
      obtain ⟨k', rfl⟩ := record_eq k
      refine ⟨rfl, ?_⟩
      unfold viewerIs at k'
      split at k'
      next h => exact .inl h
      next =>
        split at k'
        next h => exact .inr h
        next => cases k'
    simp [log, e32] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> simp at m <;>
      exact ⟨m.1, any _ (m.2 ▸ gives)⟩
  obtain ⟨rfl, rfl, which⟩ := shape
  refine ⟨Nat.zero_le r, fun r' _ _ => rule_isSome_iff.1 ?_, fun k k' => by omega⟩
  rw [e32_rule]
  rcases which with rfl | rfl <;> rfl

theorem e32_consistent : Consistent (log e32) := ⟨e32_oneVersion, e32_epochs⟩

/-- E32: mallory is in at 15, out at 25, and in again at 35. -/
theorem e32_this_removed_and_brought_back :
    (snapshot (log e32) 15).In (viewers file) mallory ∧
      (snapshot (log e32) 25).Out (viewers file) mallory ∧
      (snapshot (log e32) 35).In (viewers file) mallory := by
  have counts : ∀ R, 12 ≤ R → (snapshot (log e32) R).Counted (viewers file) mallory := by
    intro R late
    refine counted_iff.2 (facts_log (f := malloryViews) e32_epochs (x := ⟨12, [.add malloryViews]⟩)
      (by simp [e32]) (.head _) late (by simp [e32]) (by simp [e32])
      fun n refers r _ _ => ?_)
    · rcases refers with rfl | k
      · exact rule_isSome_iff.1 ((e32_rule r "x" "viewer").symm ▸ rfl)
      · cases k
  refine ⟨in_of_holds (e := .this) (e32_rule 15 "x" "viewer") (.fact (counts 15 (by omega))), ?_,
    in_of_holds (e := .union .this (.computed "owner")) (e32_rule 35 "x" "viewer")
      (.unionLeft (.fact (counts 35 (by omega))))⟩
  rintro ⟨e, hr, up⟩
  cases hr.symm.trans (e32_rule 25 "x" "viewer")
  refine out_unbound (n := owners file) (s := mallory) (fun e hr => ?_) (fun u h => ?_)
    (((snapshot (log e32) 25).upper_iff _ _ _).1 up)
  · exact Option.some.inj (hr.symm.trans (e32_rule 25 "x" "owner"))
  · obtain ⟨w, c⟩ := h
    obtain ⟨x, hx, rfl, m⟩ := c.1.1
    simp [log, e32] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [malloryViews, owners, viewers] at m

/-! ## E19: two moments in one check -/

def engViewsLate : Write := ⟨11, [.add engViews]⟩

def aliceRemoved : Write := ⟨10, [.retire aliceMember]⟩

def e19 : List Write := [genesis, ⟨1, [.add aliceMember]⟩, aliceRemoved, engViewsLate]

theorem e19_unchanged : Unchanged e19 := by
  exact unchanged_cons (by simp [aliceRemoved, engViewsLate])

theorem e19_consistent : Consistent (log e19) :=
  e19_unchanged.consistent

/-- With the fact binding `team:eng#member` as the only one, or none, alice isn't
in `viewer`. -/
theorem out_without_alice {S : Snapshot} (w : Within S [engViews]) :
    S.Out (viewers file) alice := by
  refine w.out (T := fun _ => False) (Cases.closed ?_ ?_) id
  · intro n u h _ hu
    simp [engViews] at h
    obtain ⟨_, rfl⟩ := h
    simp [alice] at hu
  · rintro o (⟨u, h, hu⟩ | h | ⟨u, p, _, _, h⟩) _
    · simp [engViews] at h
      obtain ⟨_, rfl⟩ := h
      simp [alice] at hu
    · exact h
    · exact h

/-- E19: alice is in `viewer` at no revision. -/
theorem e19_never_a_member (R : Nat) : (snapshot (log e19) R).Out (viewers file) alice := by
  have added : ∀ n u, (snapshot (log e19) R).facts n u →
      (n, u) = aliceMember ∧ R < 10 ∨ (n, u) = engViews ∧ 11 ≤ R := by
    rintro n u ⟨w, ⟨⟨x, hx, rfl, m⟩, le, kept⟩, _⟩
    simp [log, e19] at hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      simp [genesis, aliceRemoved, engViewsLate] at m le kept
    · refine .inl ⟨m, Nat.lt_of_not_le fun late => ?_⟩
      exact (kept 10 (by omega) late).1
        (m ▸ stored_log (x := aliceRemoved) (by simp [e19]) (.head _))
    · exact .inr ⟨m, le⟩
  have rules_ : ∀ n e, (snapshot (log e19) R).rule n = some e → rules n = some e :=
    fun n e => e19_unchanged.rules_of_rule fun _ k => k
  by_cases early : R < 10
  · have within : Within (snapshot (log e19) R) [aliceMember] := by
      refine ⟨rules_, fun n u h => ?_⟩
      rcases added n u h with ⟨h, _⟩ | ⟨_, h⟩
      · simp [h]
      · omega
    refine within.out (T := fun m => m = members eng) (Cases.closed ?_ ?_)
      (by simp [members, viewers, file, eng])
    · intro n u h _ _
      simp [aliceMember] at h
      exact h.1
    · rintro o (⟨u, h, _⟩ | h | ⟨u, p, h, _⟩) _
      · simp [aliceMember, viewers, members] at h
      · simp [owners, members] at h
      · simp [aliceMember, parents, members] at h
  · refine out_without_alice ⟨rules_, fun n u h => ?_⟩
    rcases added n u h with ⟨_, h⟩ | ⟨h, _⟩
    · omega
    · simp [h]

/-- `team:eng#member` as it was at 9, everything else at 11. -/
noncomputable def mixed : Snapshot :=
  ⟨(snapshot (log e19) 11).rule, fun n s =>
    (n.object.ns = "team" ∧ (snapshot (log e19) 9).facts n s) ∨
      (n.object.ns ≠ "team" ∧ (snapshot (log e19) 11).facts n s)⟩

/-- What a check that reads `log W` at 11 counts, when the removal isn't in it. -/
theorem e19_views_counts {W : List Write} (u : Unchanged W) (mem : engViewsLate ∈ W)
    (sub : ∀ x ∈ W, x ∈ e19) :
    (snapshot (log W) 11).facts (viewers file) (.set (members eng)) := by
  have only : ∀ y ∈ W, .retire engViews ∉ y.changes ∧
      (.add engViews ∈ y.changes → y.rev ≤ 11) := by
    intro y hy
    have k := sub y hy
    simp [e19] at k
    rcases k with rfl | rfl | rfl | rfl <;>
      simp [genesis, aliceRemoved, engViewsLate, engViews, aliceMember, viewers, members]
  refine facts_log (f := engViews) u.epochs (x := engViewsLate) mem (.head _) (Nat.le_refl _)
    (fun y hy m => ((only y hy).1 m).elim) (fun y hy m => .inl ((only y hy).2 m))
    fun n refers r _ _ => ?_
  rcases refers with rfl | k
  · exact u.declared file_version rfl r
  · cases k
    exact u.declared team_version rfl r

/-- E19: mixing two moments answers member, true at no revision. -/
theorem e19_mixed_snapshot_is_true_at_no_revision :
    mixed.In (viewers file) alice ∧ ∀ R, (snapshot (log e19) R).Out (viewers file) alice := by
  refine ⟨?_, e19_never_a_member⟩
  have views : mixed.Counted (viewers file) (.set (members eng)) :=
    ⟨rule_isSome_iff.2 (e19_unchanged.declared file_version rfl 11),
      .inr ⟨by simp [viewers, file], e19_views_counts e19_unchanged (by simp [e19])
        fun _ k => k⟩⟩
  have member : mixed.Counted (members eng) alice := by
    refine ⟨rule_isSome_iff.2 (e19_unchanged.declared team_version rfl 11), .inl ⟨rfl, ?_⟩⟩
    refine facts_log (f := aliceMember) e19_unchanged.epochs (x := ⟨1, [.add aliceMember]⟩)
      (by simp [e19]) (.head _) (by decide) (fun y hy m => ?_) (fun y hy m => ?_)
      fun n refers r _ _ => ?_
    · simp [e19] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> simp [genesis, aliceRemoved, engViewsLate] at m
      exact .inr (by decide)
    · simp [e19] at hy
      rcases hy with rfl | rfl | rfl | rfl <;>
        simp [genesis, aliceRemoved, engViewsLate, aliceMember, engViews, members, viewers] at m ⊢
    · rcases refers with rfl | k
      · exact e19_unchanged.declared team_version rfl r
      · cases k
  have within : Within mixed [aliceMember, engViews] := by
    refine ⟨fun n e => e19_unchanged.rules_of_rule fun _ k => k, fun n u h => ?_⟩
    have added : ∀ R, (snapshot (log e19) R).facts n u → (n, u) ∈ [aliceMember, engViews] := by
      rintro R ⟨w, c⟩
      obtain ⟨x, hx, rfl, m⟩ := c.1.1
      simp [log, e19] at hx
      rcases hx with rfl | rfl | rfl | rfl <;>
        simp [genesis, aliceRemoved, engViewsLate] at m <;> simp [m]
    exact h.elim (fun h => added _ h.2) fun h => added _ h.2
  have none_ : ∀ o, ¬ mixed.upper (viewers o) right alice := fun o =>
    within.nothing_banned (by decide)
  exact in_through_eng (e19_unchanged.rule file_version 11) (e19_unchanged.rule team_version 11)
    views member (none_ _)

/-- E19: A1 rules the mixed snapshot out: a check at 11 reads alice out. -/
theorem e19_view_rules_it_out {seen : History} (view : View (log e19) seen 11) :
    (snapshot seen 11).Out (viewers file) alice :=
  view.snapshot_eq ▸ e19_never_a_member 11

/-- Without A1: a view at 11 that lacks the removal answers member. -/
theorem e19_missed_removal :
    ∃ seen : History, (∀ w, seen w → log e19 w) ∧ ¬ View (log e19) seen 11 ∧
      (snapshot seen 11).In (viewers file) alice := by
  let W : List Write := [genesis, ⟨1, [.add aliceMember]⟩, engViewsLate]
  have u : Unchanged W := by
    exact unchanged_cons (by simp [engViewsLate])
  have sub : ∀ x, x ∈ W → x ∈ e19 := by
    intro x hx
    simp [W] at hx
    rcases hx with rfl | rfl | rfl <;> simp [e19]
  have none_ : ∀ y ∈ W, ∀ f, .retire f ∉ y.changes := by
    intro y hy f m
    simp [W] at hy
    rcases hy with rfl | rfl | rfl <;> simp [genesis, engViewsLate] at m
  have views : (snapshot (log W) 11).Counted (viewers file) (.set (members eng)) :=
    counted_iff.2 (e19_views_counts u (by simp [W]) sub)
  have member : (snapshot (log W) 11).Counted (members eng) alice := by
    refine counted_iff.2 (facts_log (f := aliceMember) u.epochs (x := ⟨1, [.add aliceMember]⟩)
      (by simp [W]) (.head _) (by decide) (fun y hy m => (none_ y hy _ m).elim)
      (fun y hy m => ?_) fun n refers r _ _ => ?_)
    · simp [W] at hy
      rcases hy with rfl | rfl | rfl <;>
        simp [genesis, engViewsLate, aliceMember, engViews, members, viewers] at m ⊢
    rcases refers with rfl | k
    · exact u.declared team_version rfl r
    · cases k
  have within : Within (snapshot (log W) 11) [aliceMember, engViews] := by
    refine ⟨fun n e => u.rules_of_rule fun _ k => k, fun n a ⟨w, c⟩ => ?_⟩
    obtain ⟨x, hx, rfl, m⟩ := c.1.1
    simp [log, W] at hx
    rcases hx with rfl | rfl | rfl <;> simp [genesis, engViewsLate] at m <;> simp [m]
  have isIn : (snapshot (log W) 11).In (viewers file) alice :=
    in_through_eng (u.rule file_version 11) (u.rule team_version 11) views member
      (within.nothing_banned (by decide))
  exact ⟨log W, sub, fun view => e19_view_rules_it_out view (Snapshot.in_upper _ isIn), isIn⟩

/-! ## E22: a write during a check -/

def bobOwns : Fact := (owners file, bob)

def aliceOwns : Fact := (owners file, alice)

def handOver : Write := ⟨5, [.retire bobOwns, .add aliceOwns]⟩

def e22 : List Write := [genesis, ⟨1, [.add bobOwns]⟩, handOver]

theorem e22_unchanged : Unchanged e22 := by
  exact unchanged_cons (by simp [handOver])

theorem e22_consistent : Consistent (log e22) :=
  e22_unchanged.consistent

/-- E22: a check sees all of a write or none of it. Whichever of the writes a
check at 5 or later saw, exactly one of the two owns the file. -/
theorem e22_all_or_none {seen : History} {R : Nat} (stored : ∀ w, seen w → log e22 w)
    (first : seen genesis) (early : seen ⟨1, [.add bobOwns]⟩) (late : 5 ≤ R) :
    (snapshot seen R).facts (owners file) alice ↔ ¬ (snapshot seen R).facts (owners file) bob := by
  have only : ∀ x, seen x → ∀ ns rels, .version ns rels ∈ x.changes → x = genesis :=
    fun x k => e22_unchanged.only x (stored x k)
  have live : Recorded seen R (owners file) 0 := by
    refine ⟨0, record 0 (nsRules "file"), .this, ⟨⟨genesis, first, rfl, file_version⟩,
      Nat.zero_le _, fun v rels ⟨x, hx, e, m⟩ _ => ?_⟩, rfl⟩
    obtain rfl := only x hx _ _ m
    exact e ▸ Nat.le_refl _
  have refs : ∀ (s : Subject), (∀ m, s ≠ .set m) → ∀ w n,
      Fact.RefersTo (owners file, s) n → ∃ p, Recorded seen R n p ∧ p ≤ w := by
    rintro s no w n (rfl | k)
    · exact ⟨0, live, Nat.zero_le _⟩
    · exact (no _ k).elim
  have writes : ∀ x, seen x → x = genesis ∨ x = ⟨1, [.add bobOwns]⟩ ∨ x = handOver :=
    fun x k => by simpa [log, e22] using stored x k
  by_cases saw : seen handOver
  · refine iff_of_true ⟨5, ⟨⟨handOver, saw, rfl, .tail _ (.head _)⟩, late,
        fun r lo _ => ⟨fun s => ?_, ?_⟩⟩,
      refs _ (fun _ => by simp [alice]) _⟩ fun ⟨w, ⟨⟨x, hx, e, m⟩, _, kept⟩, _⟩ => ?_
    · obtain ⟨x, hx, rfl, m⟩ := s
      rcases writes x hx with rfl | rfl | rfl <;>
        simp [genesis, handOver, aliceOwns, bobOwns, alice, bob] at m lo
    · intro gt s
      obtain ⟨x, hx, rfl, m⟩ := s
      rcases writes x hx with rfl | rfl | rfl <;>
        simp [genesis, handOver, aliceOwns, bobOwns, alice, bob] at m gt
    · rcases writes x hx with rfl | rfl | rfl <;>
        simp [genesis, handOver, aliceOwns, bobOwns, alice, bob] at m
      exact (kept 5 (by simp at e; omega) late).1 ⟨handOver, saw, rfl, .head _⟩
  · have bobCounts : (snapshot seen R).facts (owners file) bob := by
      refine ⟨1, ⟨⟨_, early, rfl, .head _⟩, by omega,
        fun r lo _ => ⟨fun ⟨x, hx, _, m⟩ => ?_, fun _ ⟨x, hx, e, m⟩ => ?_⟩⟩,
        refs _ (fun _ => by simp [bob]) _⟩
      · rcases writes x hx with rfl | rfl | rfl
        · simp [genesis] at m
        · simp at m
        · exact saw hx
      · rcases writes x hx with rfl | rfl | rfl
        · simp [genesis] at m
        · simp at e
          omega
        · exact saw hx
    refine iff_of_false (fun ⟨w, c⟩ => ?_) (not_not_intro bobCounts)
    obtain ⟨x, hx, _, m⟩ := c.1.1
    rcases writes x hx with rfl | rfl | rfl
    · simp [genesis] at m
    · simp [bobOwns, alice, bob] at m
    · exact saw hx

/-- E22: a write stamped after `R` doesn't show at `R`. -/
theorem e22_later_write_unseen :
    snapshot (log e22) 4 = snapshot (log [genesis, ⟨1, [.add bobOwns]⟩]) 4 := by
  refine snapshot_unchanged fun w le => ?_
  simp only [log, e22, List.mem_cons, List.not_mem_nil, or_false]
  refine ⟨fun h => ?_, fun h => h.imp_right .inl⟩
  rcases h with h | h | rfl
  · exact .inl h
  · exact .inr h
  · simp [handOver] at le

/-! ## E33: a write that is stored late -/

def bobRemoved : Write := ⟨5, [.retire bobMember]⟩

def e33 : List Write :=
  [genesis, ⟨1, [.add bobMember]⟩, bobRemoved, ⟨7, [.add aliceMember]⟩]

theorem e33_unchanged : Unchanged e33 := by
  exact unchanged_cons (by simp [bobRemoved])

theorem e33_consistent : Consistent (log e33) :=
  e33_unchanged.consistent

theorem e33_out : (snapshot (log e33) 7).Out (members eng) bob := by
  have within : Within (snapshot (log e33) 7) [aliceMember] := by
    refine ⟨fun n e => e33_unchanged.rules_of_rule fun _ k => k,
      fun n a ⟨w, ⟨⟨x, hx, ex, m⟩, le, kept⟩, _⟩ => ?_⟩
    simp [log, e33] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [genesis, bobRemoved] at m ex
    · exact ((kept 5 (by omega) (by omega)).1
        (m ▸ stored_log (x := bobRemoved) (by simp [e33]) (.head _))).elim
    · simp [m]
  refine within.out (T := fun _ => False) (Cases.closed ?_ ?_) id
  · intro n a h _ ha
    simp [aliceMember] at h
    obtain ⟨_, rfl⟩ := h
    simp [alice, bob] at ha
  · rintro o (⟨a, h, _⟩ | h | ⟨a, p, h, _⟩) _
    · simp [aliceMember, viewers, members] at h
    · exact h
    · simp [aliceMember, parents, members] at h

/-- E33: every check at 7 finds bob out. -/
theorem e33_checks_at_7 {seen : History} (view : View (log e33) seen 7) :
    (snapshot seen 7).Out (members eng) bob :=
  view.snapshot_eq ▸ e33_out

/-- E33 without A1: a check at 7 before the write at 5 is stored would find bob a
member, and one after it wouldn't. -/
theorem e33_without_A1 :
    ∃ early : History, (∀ w, early w → log e33 w) ∧ ¬ View (log e33) early 7 ∧
      (snapshot early 7).In (members eng) bob ∧ (snapshot (log e33) 7).Out (members eng) bob := by
  let W : List Write := [genesis, ⟨1, [.add bobMember]⟩, ⟨7, [.add aliceMember]⟩]
  have u : Unchanged W := by
    exact unchanged_cons (by simp)
  have sub : ∀ x, x ∈ W → x ∈ e33 := by
    intro x hx
    simp [W] at hx
    rcases hx with rfl | rfl | rfl <;> simp [e33]
  have isIn : (snapshot (log W) 7).In (members eng) bob := by
    refine in_of_holds (e := .this) (u.rule team_version 7) (.fact (counted_iff.2 ?_))
    refine facts_log (f := bobMember) u.epochs (x := ⟨1, [.add bobMember]⟩) (by simp [W])
      (.head _) (by decide) (by simp [W, genesis])
      (by simp [W, genesis, aliceMember, bobMember, alice, bob]) fun n refers r _ _ => ?_
    rcases refers with rfl | k
    · exact u.declared team_version rfl r
    · cases k
  exact ⟨log W, sub, fun view => e33_checks_at_7 view (Snapshot.in_upper _ isIn), isIn, e33_out⟩

/-! ## E34: two writes at one revision -/

def e34 : List Write := [genesis, ⟨7, [.add aliceMember]⟩, ⟨7, [.add bobMember]⟩]

theorem e34_unchanged : Unchanged e34 := by
  exact unchanged_cons (by simp)

theorem e34_consistent : Consistent (log e34) :=
  e34_unchanged.consistent

/-- E34: both writes stamped 7 hold in the view at 7. -/
theorem e34_both_hold {seen : History} (view : View (log e34) seen 7) :
    (snapshot seen 7).In (members eng) alice ∧ (snapshot seen 7).In (members eng) bob := by
  rw [view.snapshot_eq]
  have holds : ∀ s, (∀ m, s ≠ .set m) → (⟨7, [.add (members eng, s)]⟩ : Write) ∈ e34 →
      (snapshot (log e34) 7).In (members eng) s := by
    intro s plain mem
    refine in_of_holds (e := .this) (e34_unchanged.rule (n := members eng) team_version 7)
      (.fact (counted_iff.2 ?_))
    refine facts_log (f := (members eng, s)) e34_unchanged.epochs mem (.head _) (Nat.le_refl _)
      (fun y hy m => ?_) (fun y hy _ => ?_) fun n refers r _ _ => ?_
    · simp [e34] at hy
      rcases hy with rfl | rfl | rfl <;> simp [genesis] at m
    · simp [e34] at hy
      rcases hy with rfl | rfl | rfl <;> simp [genesis]
    · rcases refers with rfl | k
      · exact e34_unchanged.declared team_version rfl r
      · exact (plain _ k).elim
  exact ⟨holds alice (by simp [alice]) (by simp [e34, aliceMember]),
    holds bob (by simp [bob]) (by simp [e34, bobMember])⟩

/-! ## E37: a fact stored before its relation -/

def teamVersion : Write := ⟨5, [.version "team" (record 5 (nsRules "team"))]⟩

def aliceAdded : Write := ⟨7, [.add aliceMember]⟩

def e37 : List Write := [teamVersion, aliceAdded]

theorem e37_oneVersion :
    ∀ r ns a b, Stored (log e37) r (.version ns a) → Stored (log e37) r (.version ns b) →
      a = b := by
  refine oneVersion_log (fun _ _ => record 5 (nsRules "team")) fun x hx ns rels m => ?_
  simp [e37] at hx
  rcases hx with rfl | rfl <;> simp [teamVersion, aliceAdded] at m
  exact m.2

theorem e37_declared (r : Nat) (late : 5 ≤ r) : Declared (log e37) r (members eng) := by
  refine declared_log (x := teamVersion) (rels := record 5 (nsRules "team")) (by simp [e37])
    (.head _) rfl late fun y hy rels' my _ => ?_
  simp [e37] at hy
  rcases hy with rfl | rfl <;> simp [teamVersion, aliceAdded] at my ⊢

theorem e37_consistent : Consistent (log e37) := by
  refine ⟨e37_oneVersion, ?_⟩
  refine epochs_of_versions fun v ⟨⟨ns, id⟩, q⟩ rels x p ⟨y, hy, hv, m⟩ gives => ?_
  subst hv
  simp [log, e37] at hy
  rcases hy with rfl | rfl <;> simp [teamVersion, aliceAdded] at m
  obtain ⟨rfl, rfl⟩ := m
  obtain ⟨k, rfl⟩ := record_eq gives
  obtain rfl : q = "member" := by
    simp only [nsRules, rules] at k
    split at k <;> simp_all
  refine ⟨Nat.le_refl _, fun r' lo _ => e37_declared r' lo, fun j j' => ?_⟩
  rintro ⟨_, v, rels, _, ⟨⟨z, hz, rfl, mz⟩, early, _⟩, _⟩
  simp [log, e37] at hz
  rcases hz with rfl | rfl <;> simp [teamVersion, aliceAdded] at mz early
  omega

/-- E37: a check at 7 finds alice a member. -/
theorem e37_fact_is_found {seen : History} (view : View (log e37) seen 7) :
    (snapshot seen 7).In (members eng) alice := by
  rw [view.snapshot_eq]
  have found : (snapshot (log e37) 7).facts (members eng) alice := by
    refine written_fact_counts (f := aliceMember) (x := aliceAdded) e37_consistent
      (by simp [log, e37]) (by decide) (.head _) (fun r lo _ ⟨x, hx, _, m⟩ => ?_)
      fun n refers r lo _ => ?_
    · simp [log, e37] at hx
      rcases hx with rfl | rfl <;> simp [teamVersion, aliceAdded] at m
    · rcases refers with rfl | k
      · exact e37_declared r (Nat.le_trans (by decide) lo)
      · cases k
  have rule : (snapshot (log e37) 7).rule (members eng) = some .this := by
    refine (rule_of_holding (v := 5) (rels := record 5 (nsRules "team")) e37_oneVersion
      (holding_log (x := teamVersion) (by simp [e37]) (.head _) (by decide)
        fun y hy rels' my _ => ?_)).trans (record_fst _ _ _)
    simp [e37] at hy
    rcases hy with rfl | rfl <;> simp [teamVersion, aliceAdded] at my ⊢
  exact in_of_holds rule (.fact (counted_iff.2 found))

/-- Without A1: a view at 7 that lacks the version at 5 leaves alice out. -/
theorem e37_without_A1 :
    ∃ seen : History, (∀ w, seen w → log e37 w) ∧ seen aliceAdded ∧
      (snapshot seen 7).Out (members eng) alice := by
  refine ⟨log [aliceAdded], fun w k => ?_, by simp [log], fun ⟨e, hr, _⟩ => ?_⟩
  · simp [log, e37] at k ⊢
    exact .inr k
  · obtain ⟨_, _, _, ⟨⟨x, hx, _, m⟩, _⟩, _⟩ := declares_of_rule hr
    simp [log] at hx
    subst hx
    simp [aliceAdded] at m

/-! ## Writes that overlap -/

def addedAndRetired : List Write :=
  [genesis, ⟨7, [.add aliceMember]⟩, ⟨7, [.retire aliceMember]⟩]

theorem addedAndRetired_unchanged : Unchanged addedAndRetired := unchanged_cons (by simp)

/-- One write adds a fact and another at the same revision retires it: the fact is
retired, at that revision and after. -/
theorem retired_at_its_revision_never_counts (R : Nat) :
    (snapshot (log addedAndRetired) R).Out (members eng) alice := by
  refine out_unbound (fun e hr => ?_) fun u ⟨w, ⟨⟨x, hx, ex, m⟩, le, kept⟩, _⟩ => ?_
  · exact (Option.some.inj (addedAndRetired_unchanged.rules_of_rule (fun _ k => k) hr)).symm
  · simp [log, addedAndRetired] at hx
    rcases hx with rfl | rfl | rfl <;> simp [genesis] at m ex
    subst ex
    exact (kept 7 (Nat.le_refl _) le).1
      (m ▸ stored_log (x := ⟨7, [.retire aliceMember]⟩) (by simp [addedAndRetired]) (.head _))

/-- The order writes are stored in changes nothing. -/
theorem stored_order_changes_nothing {W V : List Write} (order : W.Perm V) (R : Nat) :
    snapshot (log W) R = snapshot (log V) R := by
  have : log W = log V := funext fun _ => propext order.mem_iff
  rw [this]

def olderStoredLater : List Write :=
  [genesis, ⟨50, [.add bobMember]⟩, ⟨100, [.add bobMember]⟩, ⟨95, [.retire bobMember]⟩]

theorem olderStoredLater_unchanged : Unchanged olderStoredLater := unchanged_cons (by simp)

/-- A write stamped 100 adds bob again, and is stored before one stamped 95 that
retires him. He isn't a member at 95, and is at 100. -/
theorem older_write_stored_later :
    (snapshot (log olderStoredLater) 95).Out (members eng) bob ∧
      (snapshot (log olderStoredLater) 100).In (members eng) bob := by
  have this_ : ∀ R e, (snapshot (log olderStoredLater) R).rule (members eng) = some e → e = .this :=
    fun R e hr =>
      (Option.some.inj (olderStoredLater_unchanged.rules_of_rule (fun _ k => k) hr)).symm
  constructor
  · refine out_unbound (this_ 95) fun u ⟨w, ⟨⟨x, hx, ex, m⟩, le, kept⟩, _⟩ => ?_
    simp [log, olderStoredLater] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [genesis] at m ex
    all_goals subst ex
    all_goals first | omega | skip
    exact (kept 95 (by omega) (Nat.le_refl _)).1
      (m ▸ stored_log (x := ⟨95, [.retire bobMember]⟩) (by simp [olderStoredLater]) (.head _))
  · refine in_of_holds (e := .this)
      (olderStoredLater_unchanged.rule (n := members eng) team_version 100)
      (.fact (counted_iff.2 ?_))
    refine facts_log (f := bobMember) olderStoredLater_unchanged.epochs
      (x := ⟨100, [.add bobMember]⟩) (by simp [olderStoredLater]) (.head _) (Nat.le_refl _)
      (fun y hy m => ?_) (fun y hy m => ?_) fun n refers r _ _ => ?_
    · simp [olderStoredLater] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> simp [genesis] at m ⊢
    · simp [olderStoredLater] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> simp [genesis] at m ⊢
    · rcases refers with rfl | k
      · exact olderStoredLater_unchanged.declared team_version rfl r
      · cases k

/-! ## A relation retired before the fact's revision -/

/-- `team:eng#member@alice` is stamped 25, after `member` was retired at 20 by a
write that overlapped. -/
def writtenWhileRetired : List Write :=
  [genesis, ⟨25, [.add aliceMember]⟩, gone "team", back "team"]

theorem writtenWhileRetired_recreated : Recreated "team" writtenWhileRetired := by
  refine ⟨team_version, by simp [writtenWhileRetired], by simp [writtenWhileRetired],
    by simp [writtenWhileRetired], fun x hx ns rels m => ?_⟩
  simp [writtenWhileRetired] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> simp at m ⊢

/-- Such a fact counts at no revision, the later `member`'s included. -/
theorem retired_before_written_never_counts (R : Nat) :
    (snapshot (log writtenWhileRetired) R).Out (members eng) alice := by
  refine out_unbound (fun e hr => ?_) fun u ⟨w, c⟩ => ?_
  · exact (Option.some.inj (writtenWhileRetired_recreated.rules_of_rule hr)).symm
  obtain ⟨x, hx, rfl, m⟩ := c.1.1
  simp [log, writtenWhileRetired] at hx
  rcases hx with rfl | rfl | rfl | rfl <;>
    simp [genesis, gone, back, Change.retireNamespace] at m
  exact written_while_retired_never_counts (.inl rfl)
    (writtenWhileRetired_recreated.not_declared team_version rfl (by decide) (by decide))
    ((counts_iff_epoch_test writtenWhileRetired_recreated.epochs).2 c)

/-- `team:eng#member@alice` is stamped 31, after another `member` was introduced
at 30. What Write judged it by is not part of the view. -/
def writtenAfterReplaced : List Write :=
  [genesis, gone "team", back "team", ⟨31, [.add aliceMember]⟩]

theorem writtenAfterReplaced_recreated : Recreated "team" writtenAfterReplaced := by
  refine ⟨team_version, by simp [writtenAfterReplaced], by simp [writtenAfterReplaced],
    by simp [writtenAfterReplaced], fun x hx ns rels m => ?_⟩
  simp [writtenAfterReplaced] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> simp at m ⊢

/-- Such a fact refers to the later `member`, and counts. -/
theorem replaced_before_written_counts_for_the_later :
    (snapshot (log writtenAfterReplaced) 35).In (members eng) alice ∧
      Epoch (log writtenAfterReplaced) 31 (members eng) 30 := by
  refine ⟨in_of_holds (e := .this) (writtenAfterReplaced_recreated.rule team_version 35)
    (.fact (counted_iff.2 ?_)), writtenAfterReplaced_recreated.epochs _ _ _
      ⟨30, _, .this, writtenAfterReplaced_recreated.holding_back (by omega), rfl⟩⟩
  refine facts_log (f := aliceMember) writtenAfterReplaced_recreated.epochs
    (x := ⟨31, [.add aliceMember]⟩) (by simp [writtenAfterReplaced]) (.head _) (by decide)
    (fun y hy m => ?_) (fun y hy m => ?_) fun n refers r lo _ => ?_
  · simp [writtenAfterReplaced] at hy
    rcases hy with rfl | rfl | rfl | rfl <;>
      simp [genesis, gone, back, Change.retireNamespace] at m
  · simp [writtenAfterReplaced] at hy
    rcases hy with rfl | rfl | rfl | rfl <;>
      simp [genesis, gone, back, Change.retireNamespace] at m ⊢
  · rcases refers with rfl | k
    · exact writtenAfterReplaced_recreated.declared team_version rfl
        fun _ => .inr (Nat.le_trans (by decide) lo)
    · cases k

end SungmaCheck.TimelineCases
