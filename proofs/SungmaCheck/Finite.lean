import SungmaCheck.Closure

/-!
# Finitely many facts

The document's iteration stops, and a walk along dependencies runs out of
subjectsets, when the facts and the relation names with a rule are listed.
-/

namespace SungmaCheck

/-- The excluded sides of every `!` in a rewrite, nested ones included. -/
def Rewrite.excluded : Rewrite → List Rewrite
  | .this | .computed _ | .via _ _ => []
  | .union a b | .inter a b => a.excluded ++ b.excluded
  | .excl a b => b :: (a.excluded ++ b.excluded)

theorem Rewrite.excluded_trans {e b c : Rewrite} (hb : b ∈ e.excluded) (hc : c ∈ b.excluded) :
    c ∈ e.excluded := by
  induction e <;> grind [excluded]

namespace Snapshot

/-- A finite snapshot: lists that cover its facts and the relation names of the
subjectsets that have a rule. -/
structure Listing (S : Snapshot) where
  facts : List (Subjectset × Subject)
  mem_facts : ∀ n s, S.facts n s → (n, s) ∈ facts
  relations : List String
  mem_relations : ∀ n e, S.rule n = some e → n.relation ∈ relations

/-- Every excluded side in `e` is one of those in `n`'s rule, as when `e` is the
rule or a part of it. -/
def ExcludesWithin (S : Snapshot) (n : Subjectset) (e : Rewrite) : Prop :=
  ∀ b ∈ e.excluded, ∃ r, S.rule n = some r ∧ b ∈ r.excluded

theorem excludesWithin_rule {S : Snapshot} {n : Subjectset} {e : Rewrite}
    (hr : S.rule n = some e) : S.ExcludesWithin n e :=
  fun _ hb => ⟨e, hr, hb⟩

/-- `m` is `n`, or is reached from it along dependencies. -/
inductive Reaches (S : Snapshot) (n : Subjectset) : Subjectset → Prop where
  | refl : Reaches S n n
  | step {m e m'} : Reaches S n m → S.rule m = some e → S.DependsOn m e m' → Reaches S n m'

/-- The subjectsets after `n` on a walk along dependencies. -/
inductive Walk (S : Snapshot) : Subjectset → List Subjectset → Prop where
  | nil {n} : Walk S n []
  | cons {n e m path} : S.rule n = some e → S.DependsOn n e m → Walk S m path →
      Walk S n (m :: path)

theorem Walk.reaches {S : Snapshot} {n a : Subjectset} {path : List Subjectset}
    (walk : S.Walk a path) (ha : S.Reaches n a) : ∀ m ∈ path, S.Reaches n m := by
  induction walk with
  | nil => simp
  | cons hr d _ ih =>
    intro m hm
    rcases List.mem_cons.1 hm with rfl | hm
    · exact .step ha hr d
    · exact ih (.step ha hr d) m hm

namespace Listing

variable {S : Snapshot} (L : S.Listing)

def subjectsets (objects : List Resource) : List Subjectset :=
  objects.flatMap fun o => L.relations.map (Subjectset.mk o)

theorem mem_subjectsets {objects : List Resource} {m : Subjectset} {e : Rewrite}
    (object : m.object ∈ objects) (hr : S.rule m = some e) : m ∈ L.subjectsets objects :=
  List.mem_flatMap.2 ⟨_, object, List.mem_map.2 ⟨_, L.mem_relations _ _ hr, rfl⟩⟩

/-! ## Reachable subjectsets -/

def named : List Resource := L.facts.filterMap fun f => f.2.names

def nested : List Subjectset :=
  L.facts.filterMap fun f => match f.2 with | .set m => some m | _ => none

/-- At least the subjectsets `e` at `n` depends on. -/
def dependencies (n : Subjectset) : Rewrite → List Subjectset
  | .this => L.nested
  | .computed q => [⟨n.object, q⟩]
  | .via _ q => L.named.map fun p => ⟨p, q⟩
  | .union a b | .inter a b | .excl a b => dependencies n a ++ dependencies n b

theorem mem_dependencies {n m : Subjectset} {e : Rewrite} (h : S.DependsOn n e m) :
    m ∈ L.dependencies n e ∧ m.object ∈ n.object :: L.named := by
  induction e with
  | this =>
    have fact := L.mem_facts _ _ h.2
    exact ⟨List.mem_filterMap.2 ⟨_, fact, rfl⟩,
      List.mem_cons_of_mem _ (List.mem_filterMap.2 ⟨_, fact, rfl⟩)⟩
  | computed q =>
    cases h
    exact ⟨List.mem_singleton.2 rfl, List.mem_cons_self⟩
  | via t q =>
    obtain ⟨u, p, h, hp, rfl⟩ := h
    have named : p ∈ L.named := List.mem_filterMap.2 ⟨_, L.mem_facts _ _ h.2, hp⟩
    exact ⟨List.mem_map.2 ⟨p, named, rfl⟩, List.mem_cons_of_mem _ named⟩
  | union a b iha ihb | inter a b iha ihb | excl a b iha ihb =>
    rcases h with h | h
    · exact ⟨List.mem_append_left _ (iha h).1, (iha h).2⟩
    · exact ⟨List.mem_append_right _ (ihb h).1, (ihb h).2⟩

def reachable (n : Subjectset) : List Subjectset :=
  n :: (L.subjectsets (n.object :: L.named)).flatMap fun m =>
    (S.rule m).toList.flatMap (L.dependencies m)

theorem mem_reachable {n m : Subjectset} (h : S.Reaches n m) : m ∈ L.reachable n := by
  suffices m ∈ L.reachable n ∧ m.object ∈ n.object :: L.named from this.1
  induction h with
  | refl => exact ⟨List.mem_cons_self, List.mem_cons_self⟩
  | @step m e m' _ hr d ih =>
    obtain ⟨dep, object⟩ := L.mem_dependencies d
    refine ⟨List.mem_cons_of_mem _ (List.mem_flatMap.2
      ⟨m, L.mem_subjectsets ih.2 hr, by simpa [hr] using dep⟩), ?_⟩
    exact (List.mem_cons.1 object).elim (· ▸ ih.2) (List.mem_cons_of_mem _)

/-- A walk that follows no subjectset twice is shorter than the list of those
reachable from its start. -/
theorem walk_length_lt {n : Subjectset} {path : List Subjectset} (walk : S.Walk n path)
    (once : (n :: path).Nodup) : path.length < (L.reachable n).length := by
  refine once.length_le_of_subset fun m hm => L.mem_reachable ?_
  rcases List.mem_cons.1 hm with rfl | hm
  · exact .refl
  · exact walk.reaches .refl m hm

/-! ## The iteration stops -/

def objects : List Resource := L.facts.map fun f => f.1.object

/-- The excluded sides whose guessed values the iteration can depend on. -/
def sides : List (Subjectset × Rewrite) :=
  (L.subjectsets L.objects).flatMap fun m =>
    ((S.rule m).toList.flatMap Rewrite.excluded).map (Prod.mk m)

/-- A number of rounds that is enough for every question. -/
def fuel : Nat := L.sides.length + 1

theorem excludesWithin_of_mem_sides {m : Subjectset} {b : Rewrite} (h : (m, b) ∈ L.sides) :
    S.ExcludesWithin m b := by
  obtain ⟨n, _, h⟩ := List.mem_flatMap.1 h
  obtain ⟨c, hc, same⟩ := List.mem_map.1 h
  cases same
  simp only [List.mem_flatMap, Option.mem_toList] at hc
  obtain ⟨r, hr, hc⟩ := hc
  exact fun _ hb => ⟨r, hr, Rewrite.excluded_trans hc hb⟩

/-- A meaning that holds anyone is at a resource some fact is about. -/
theorem mem_objects_of_holds {X : Guess} {n : Subjectset} {e : Rewrite} {s : Subject}
    (h : S.Holds X n e s) : n.object ∈ L.objects := by
  induction h with
  | fact h | nested h | via h => exact List.mem_map.2 ⟨_, L.mem_facts _ _ h.2, rfl⟩
  | computed _ _ ih | unionLeft _ ih | unionRight _ ih | inter _ _ ih _ | excl _ _ ih => exact ih

/-- Only the guesses at `sides` matter. -/
theorem holds_of_sides {X Y : Guess} {s : Subject}
    (le : ∀ m b, (m, b) ∈ L.sides → X m b s → Y m b s) {n : Subjectset} {e : Rewrite}
    (h : S.Holds Y n e s) (within : S.ExcludesWithin n e) : S.Holds X n e s := by
  induction h with
  | fact h => exact .fact h
  | nested h hr _ ih => exact .nested h hr (ih le (excludesWithin_rule hr))
  | computed hr _ ih => exact .computed hr (ih le (excludesWithin_rule hr))
  | via h hp hr _ ih => exact .via h hp hr (ih le (excludesWithin_rule hr))
  | unionLeft _ ih => exact .unionLeft (ih le fun c hc => within c (List.mem_append_left _ hc))
  | unionRight _ ih => exact .unionRight (ih le fun c hc => within c (List.mem_append_right _ hc))
  | inter _ _ iha ihb =>
    exact .inter (iha le fun c hc => within c (List.mem_append_left _ hc))
      (ihb le fun c hc => within c (List.mem_append_right _ hc))
  | @excl n a b _ ha no ih =>
    obtain ⟨r, hr, hb⟩ := within b List.mem_cons_self
    have side : (n, b) ∈ L.sides := List.mem_flatMap.2
      ⟨n, L.mem_subjectsets (L.mem_objects_of_holds ha) hr,
        List.mem_map.2 ⟨b, by simpa [hr] using hb, rfl⟩⟩
    exact .excl
      (ih le fun c hc => within c (List.mem_cons_of_mem _ (List.mem_append_left _ hc)))
      fun x => no (le _ _ side x)

theorem gamma_congr {X Y : Guess} {s : Subject}
    (same : ∀ m b, (m, b) ∈ L.sides → (X m b s ↔ Y m b s)) {n : Subjectset} {e : Rewrite}
    (within : S.ExcludesWithin n e) : S.gamma X n e s ↔ S.gamma Y n e s :=
  ⟨fun h => L.holds_of_sides (fun m b p => (same m b p).2) h within,
    fun h => L.holds_of_sides (fun m b p => (same m b p).1) h within⟩

private theorem countP_lt {α} {p q : α → Bool} {l : List α} (le : ∀ x ∈ l, p x → q x)
    (more : ∃ x ∈ l, q x ∧ p x = false) : l.countP p < l.countP q := by
  obtain ⟨x, hx, hq, hp⟩ := more
  obtain ⟨front, back, rfl⟩ := List.append_of_mem hx
  have f := List.countP_mono_left (l := front) fun y hy => le y (by simp [hy])
  have b := List.countP_mono_left (l := back) fun y hy => le y (by simp [hy])
  simp [hq, hp]
  omega

/-- Some round adds nobody at any of `sides`, since each earlier one adds to
them. -/
theorem exists_stable (s : Subject) : ∃ k, k ≤ L.sides.length ∧
    ∀ m b, (m, b) ∈ L.sides → S.lowerStep (k + 1) m b s → S.lowerStep k m b s := by
  classical
  refine Classical.byContradiction fun no => ?_
  let count k := L.sides.countP fun p => decide (S.lowerStep k p.1 p.2 s)
  have grows : ∀ k, k ≤ L.sides.length → count k < count (k + 1) := by
    intro k le
    refine countP_lt (fun p _ h => ?_) (Classical.byContradiction fun none => no ⟨k, le, ?_⟩)
    · exact decide_eq_true (S.lowerStep_le_succ k _ _ _ (of_decide_eq_true h))
    · intro m b side next
      refine Classical.byContradiction fun now => none ⟨(m, b), side, ?_⟩
      exact ⟨decide_eq_true next, decide_eq_false now⟩
  have many : ∀ k, k ≤ L.sides.length + 1 → k ≤ count k := by
    intro k
    induction k with
    | zero => exact fun _ => Nat.zero_le _
    | succ k ih =>
      intro le
      exact Nat.lt_of_le_of_lt (ih (by omega)) (grows k (by omega))
  have all : count (L.sides.length + 1) ≤ L.sides.length := List.countP_le_length
  have := many _ (Nat.le_refl _)
  omega

/-- A round that adds `s` at none of `sides` has reached `lower` there. -/
theorem lowerStep_sides_of_stable {k : Nat} {s : Subject}
    (stable : ∀ m b, (m, b) ∈ L.sides → S.lowerStep (k + 1) m b s → S.lowerStep k m b s)
    (m : Subjectset) (b : Rewrite) (side : (m, b) ∈ L.sides) :
    S.lowerStep k m b s ↔ S.lower m b s := by
  refine ⟨S.lowerStep_le_lower k _ _ _, fun low => ?_⟩
  let Z : Guess := fun n e t => t = s → (n, e) ∈ L.sides → S.lowerStep k n e s
  have agree : ∀ n e, (n, e) ∈ L.sides → (Z n e s ↔ S.lowerStep k n e s) :=
    fun _ _ p => ⟨fun z => z rfl p, fun h _ _ => h⟩
  have pre : S.gamma (S.gamma Z) ≤ Z := by
    rintro n e t h rfl p
    refine stable n e p ?_
    exact (L.gamma_congr (fun _ _ q => L.gamma_congr agree (L.excludesWithin_of_mem_sides q))
      (L.excludesWithin_of_mem_sides p)).1 h
  exact S.lower_least pre _ _ _ low rfl side

/-- When a round adds `s` at none of `sides`, the iteration has reached both
bounds for `s`, on every rule and its parts, so an evaluator can stop there. -/
theorem bounds_of_stable {k : Nat} {s : Subject}
    (stable : ∀ m b, (m, b) ∈ L.sides → S.lowerStep (k + 1) m b s → S.lowerStep k m b s)
    {n : Subjectset} {e : Rewrite} (within : S.ExcludesWithin n e) :
    (S.lowerStep (k + 1) n e s ↔ S.lower n e s) ∧
      (S.gamma (S.lowerStep k) n e s ↔ S.upper n e s) := by
  have reached := L.lowerStep_sides_of_stable stable
  refine ⟨?_, L.gamma_congr reached within⟩
  rw [← S.gamma_upper]
  exact L.gamma_congr (fun _ _ p => L.gamma_congr reached (L.excludesWithin_of_mem_sides p)) within

/-- After `fuel` rounds the iteration has reached both bounds, on every rule and
its parts, for every subjectset and subject at once. -/
theorem lowerStep_settles {k : Nat} (enough : L.fuel ≤ k) {n : Subjectset} {e : Rewrite}
    (within : S.ExcludesWithin n e) (s : Subject) :
    (S.lowerStep k n e s ↔ S.lower n e s) ∧
      (S.gamma (S.lowerStep k) n e s ↔ S.upper n e s) := by
  obtain ⟨j, le, stable⟩ := L.exists_stable s
  have ⟨low, up⟩ := L.bounds_of_stable stable within
  have later : j + 1 ≤ k := Nat.le_trans (Nat.succ_le_succ le) enough
  exact ⟨⟨S.lowerStep_le_lower k _ _ _, fun h => S.lowerStep_mono later _ _ _ (low.2 h)⟩,
    ⟨fun h => up.1 (S.gamma_antitone (S.lowerStep_mono (Nat.le_of_succ_le later)) _ _ _ h),
      S.upper_le_gamma_lowerStep k _ _ _⟩⟩

/-- After `fuel` rounds, the last lower and upper bounds answer any question as
in and upper do. -/
theorem answers_at_fuel (n : Subjectset) (s : Subject) :
    (S.Member (S.lowerStep L.fuel) n s ↔ S.In n s) ∧
      (S.Member (S.gamma (S.lowerStep L.fuel)) n s ↔ S.Upper n s) := by
  have at_rule := fun e (hr : S.rule n = some e) =>
    L.lowerStep_settles (Nat.le_refl _) (excludesWithin_rule hr) s
  exact ⟨exists_congr fun e => and_congr_right fun hr => (at_rule e hr).1,
    exists_congr fun e => and_congr_right fun hr => (at_rule e hr).2⟩

end Listing

/-! ## Over all rewrites it doesn't -/

/-- `this ! (this ! (… this))`, with `d` exclusions. No rule has to hold it. -/
def nest : Nat → Rewrite
  | 0 => .this
  | d + 1 => .excl .this (nest d)

/-- Over all rewrites the iteration never stops once a fact counts: ever deeper
exclusions take ever more rounds. So `lowerStep_settles` is about rules and
their parts. -/
theorem lowerStep_never_stops {S : Snapshot} {n : Subjectset} {s : Subject}
    (counted : S.Counted n s) (k : Nat) : ¬ S.lowerStep (k + 1) ≤ S.lowerStep k := by
  have not : ∀ X r, S.gamma X n (.excl .this r) s ↔ ¬ X n r s :=
    fun _ _ => ⟨fun (.excl _ no) => no, .excl (.fact counted)⟩
  have two : ∀ k d, S.lowerStep (k + 1) n (nest (d + 2)) s ↔ S.lowerStep k n (nest d) s := by
    intro k d
    simp only [lowerStep, nest, not, Classical.not_not]
  have behind : ∀ k, ¬ S.lowerStep k n (nest (2 * k)) s ∧
      S.lowerStep (k + 1) n (nest (2 * k)) s := by
    intro k
    induction k with
    | zero => exact ⟨id, .fact counted⟩
    | succ k ih => exact ⟨fun h => ih.1 ((two _ _).1 h), (two _ _).2 ih.2⟩
  exact fun stop => (behind k).1 (stop _ _ _ (behind k).2)

end Snapshot

end SungmaCheck
