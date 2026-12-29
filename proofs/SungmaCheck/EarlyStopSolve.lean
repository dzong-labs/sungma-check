import SungmaCheck.EarlyStopTerm

/-!
# Solving a loop

`solve` gives the bounds of `Reads.lean` to the subjectsets of a loop, from terms
that represent their rules and exact values for all else they refer to.
-/

namespace SungmaCheck.EarlyStop

open Evaluator

/-! ## Bounds as lists -/

theorem mem_of_lookup {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {k : α} {b : β}
    (h : l.lookup k = some b) : (k, b) ∈ l := by
  obtain ⟨_, _, rfl, _⟩ := List.lookup_eq_some_iff.1 h
  simp

def Bound.Holds (H : Bound) (k : Term) : Prop := (H.find k).isSome

theorem holds_iff {H : Bound} {k : Term} : H.Holds k ↔ k ∈ H.map Prod.fst := by
  simp only [Bound.Holds, Bound.find, List.lookup_isSome_iff, List.mem_map, beq_iff_eq]
  exact exists_congr fun _ => and_congr_right fun _ => eq_comm

theorem holds_of_mem {H : Bound} {e : Term × FactList} (h : e ∈ H) : H.Holds e.1 :=
  holds_iff.2 (List.mem_map.2 ⟨e, h, rfl⟩)

/-- `H ⊆ H'`, by what they hold. -/
def Bound.Le (H H' : Bound) : Prop := ∀ k, H.Holds k → H'.Holds k

theorem holds_sem {up : Bool} {H X : Bound} {P : Subjectset → Prop} {N : Term → Prop} {t : Term}
    (vars : ∀ m ∈ t.vars, H.Holds (.var m) → P m)
    (sides : ∀ b ∈ t.excluded, N b → X.Holds b)
    (h : (t.holds up H X).isSome) : t.Sem up P N := by
  induction t with
  | lit v =>
    cases v with
    | no => cases h
    | unknown =>
      cases up with
      | false => cases h
      | true => exact rfl
    | yes g => trivial
  | var n => exact vars n (List.mem_singleton_self _) h
  | or a b iha ihb =>
    simp only [Term.holds, Option.isSome_or, Bool.or_eq_true] at h
    exact h.imp
      (iha (fun m hm => vars m (List.mem_append_left _ hm))
        (fun c hc => sides c (List.mem_append_left _ hc)))
      (ihb (fun m hm => vars m (List.mem_append_right _ hm))
        (fun c hc => sides c (List.mem_append_right _ hc)))
  | and a b iha ihb =>
    simp only [Term.holds, Option.isSome_bind, Option.any_eq_true, Option.isSome_map] at h
    obtain ⟨x, ha, hb⟩ := h
    exact ⟨iha (fun m hm => vars m (List.mem_append_left _ hm))
        (fun c hc => sides c (List.mem_append_left _ hc)) (by simp [ha]),
      ihb (fun m hm => vars m (List.mem_append_right _ hm))
        (fun c hc => sides c (List.mem_append_right _ hc)) hb⟩
  | diff a b iha =>
    simp only [Term.holds] at h
    split at h
    · cases h
    next absent =>
      exact ⟨iha (fun m hm => vars m (List.mem_append_left _ hm))
          (fun c hc => sides c (List.mem_cons_of_mem _ (List.mem_append_left _ hc))) h,
        fun k => absent (sides b List.mem_cons_self k)⟩
  | cite f t ih =>
    simp only [Term.holds, Option.isSome_map] at h
    exact ih vars sides h

theorem sem_holds {up : Bool} {H X : Bound} {P : Subjectset → Prop} {N : Term → Prop} {t : Term}
    (vars : ∀ m ∈ t.vars, P m → H.Holds (.var m))
    (sides : ∀ b ∈ t.excluded, X.Holds b → N b)
    (h : t.Sem up P N) : (t.holds up H X).isSome := by
  induction t with
  | lit v =>
    cases v with
    | no => exact h.elim
    | unknown =>
      cases up with
      | false => cases (show false = true from h)
      | true => rfl
    | yes g => rfl
  | var n => exact vars n (List.mem_singleton_self _) h
  | or a b iha ihb =>
    simp only [Term.holds, Option.isSome_or, Bool.or_eq_true]
    exact h.imp
      (iha (fun m hm => vars m (List.mem_append_left _ hm))
        (fun c hc => sides c (List.mem_append_left _ hc)))
      (ihb (fun m hm => vars m (List.mem_append_right _ hm))
        (fun c hc => sides c (List.mem_append_right _ hc)))
  | and a b iha ihb =>
    have ha := iha (fun m hm => vars m (List.mem_append_left _ hm))
      (fun c hc => sides c (List.mem_append_left _ hc)) h.1
    have hb := ihb (fun m hm => vars m (List.mem_append_right _ hm))
      (fun c hc => sides c (List.mem_append_right _ hc)) h.2
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 ha
    simp only [Term.holds, hx, Option.bind_some, Option.isSome_map]
    exact hb
  | diff a b iha =>
    have : ¬ (X.find b).isSome := fun k => h.2 (sides b List.mem_cons_self k)
    simp only [Term.holds, ite_eq_right this]
    exact iha (fun m hm => vars m (List.mem_append_left _ hm))
      (fun c hc => sides c (List.mem_cons_of_mem _ (List.mem_append_left _ hc))) h.1
  | cite f t ih =>
    simp only [Term.holds, Option.isSome_map]
    exact ih vars sides h

theorem holds_le {upper : Bool} {H H' X X' : Bound} (le : H.Le H') (anti : X'.Le X) {t : Term}
    (h : (t.holds upper H X).isSome) : (t.holds upper H' X').isSome :=
  sem_holds (P := fun m => H.Holds (.var m)) (N := X.Holds) (fun _ _ => le _) (fun b _ => anti b)
    (holds_sem (fun _ _ => id) (fun _ _ => id) h)

/-! ## One pass, and passes until nothing changes -/

section
variable (upper : Bool) (X : Bound)

theorem pass_cons (p : Term × Term) (sets : List (Term × Term)) (H : Bound) :
    pass upper X (p :: sets) H = pass upper X sets
      (if (H.find p.1).isSome then H
      else match p.2.holds upper H X with
        | some g => (p.1, g) :: H
        | none => H) := rfl

/-- `R` is `H` with more of `sets`, none twice. -/
structure Extends (sets : List (Term × Term)) (H R : Bound) : Prop where
  more : ∃ A, R = A ++ H ∧ (A.map Prod.fst).Nodup ∧
    ∀ k ∈ A.map Prod.fst, ¬ H.Holds k ∧ k ∈ sets.map Prod.fst

theorem Extends.refl (sets : List (Term × Term)) (H : Bound) : Extends sets H H :=
  ⟨[], rfl, List.nodup_nil, by simp⟩

theorem Extends.le {sets : List (Term × Term)} {H R : Bound} (h : Extends sets H R) : H.Le R := by
  obtain ⟨A, rfl, _⟩ := h
  intro k hk
  rw [holds_iff] at hk ⊢
  rw [List.map_append]
  exact List.mem_append_right _ hk

theorem Extends.compare {sets : List (Term × Term)} {H R T : Bound} (h : Extends sets H R)
    (k : Extends sets H T) (le : R.Le T) :
    R.length ≤ T.length ∧ (T.length ≤ R.length → T.Le R) := by
  obtain ⟨A, rfl, once, new⟩ := h
  obtain ⟨B, rfl, _⟩ := k
  have sub : ∀ x ∈ A.map Prod.fst, x ∈ B.map Prod.fst := by
    intro x hx
    have := holds_iff.1 (le x (holds_iff.2 (by simp only [List.map_append, List.mem_append, hx, true_or])))
    rw [List.map_append] at this
    exact (List.mem_append.1 this).resolve_right fun h => (new x hx).1 (holds_iff.2 h)
  have less := once.length_le_of_subset sub
  simp only [List.length_append, List.length_map] at less ⊢
  refine ⟨by omega, fun short x hx => ?_⟩
  rw [holds_iff, List.map_append] at hx ⊢
  refine List.mem_append.2 ((List.mem_append.1 hx).imp_left fun hx => Classical.not_not.1 fun no => ?_)
  have := (List.nodup_cons.2 ⟨no, once⟩).length_le_of_subset (List.cons_subset.2 ⟨hx, sub⟩)
  simp only [List.length_cons, List.length_map] at this
  omega

theorem Extends.trans {sets : List (Term × Term)} {H R T : Bound} (h : Extends sets H R)
    (k : Extends sets R T) : Extends sets H T := by
  have le := h.le
  obtain ⟨A, rfl, once, new⟩ := h
  obtain ⟨B, rfl, once', new'⟩ := k
  refine ⟨B ++ A, (List.append_assoc _ _ _).symm, ?_, ?_⟩
  · rw [List.map_append]
    refine List.nodup_append.2 ⟨once', once, fun x hx y hy same => ?_⟩
    refine (new' x hx).1 (holds_iff.2 ?_)
    rw [List.map_append]
    exact List.mem_append_left _ (same ▸ hy)
  · intro x hx
    rw [List.map_append] at hx
    rcases List.mem_append.1 hx with hx | hx
    · exact ⟨fun h => (new' x hx).1 (le x h), (new' x hx).2⟩
    · exact new x hx

theorem Extends.cons {sets : List (Term × Term)} {p : Term × Term} {H R : Bound}
    (h : Extends sets H R) : Extends (p :: sets) H R := by
  obtain ⟨A, rfl, once, new⟩ := h
  exact ⟨A, rfl, once, fun k hk => ⟨(new k hk).1, List.mem_cons_of_mem _ (new k hk).2⟩⟩

theorem pass_extends (sets : List (Term × Term)) (H : Bound) :
    Extends sets H (pass upper X sets H) := by
  induction sets generalizing H with
  | nil => exact .refl _ _
  | cons p sets ih =>
    rw [pass_cons]
    split
    · exact (ih H).cons
    next absent =>
      split
      next g _ =>
        have one : Extends (p :: sets) H ((p.1, g) :: H) :=
          ⟨[(p.1, g)], rfl, by simp, by
            intro k hk
            simp only [List.map_cons, List.map_nil, List.mem_singleton] at hk
            exact hk ▸ ⟨absent, List.mem_cons_self⟩⟩
        exact one.trans (ih _).cons
      · exact (ih H).cons

theorem pass_induct (Φ : Term → FactList → Prop) (sets : List (Term × Term))
    (step : ∀ p ∈ sets, ∀ H : Bound, (∀ e ∈ H, Φ e.1 e.2) → ∀ g,
      p.2.holds upper H X = some g → Φ p.1 g)
    (H : Bound) (start : ∀ e ∈ H, Φ e.1 e.2) : ∀ e ∈ pass upper X sets H, Φ e.1 e.2 := by
  induction sets generalizing H with
  | nil => exact start
  | cons p sets ih =>
    rw [pass_cons]
    refine ih (fun q hq => step q (List.mem_cons_of_mem _ hq)) _ ?_
    split
    · exact start
    split
    next g holds =>
      exact List.forall_mem_cons.2 ⟨step p List.mem_cons_self H start g holds, start⟩
    · exact start

theorem pass_closed (sets : List (Term × Term)) (H : Bound)
    (same : (pass upper X sets H).length = H.length) :
    pass upper X sets H = H ∧
      ∀ p ∈ sets, (p.2.holds upper H X).isSome → H.Holds p.1 := by
  have eq : pass upper X sets H = H := by
    obtain ⟨A, h, _⟩ := pass_extends upper X sets H
    rw [h] at same ⊢
    simp only [List.length_append] at same
    rw [List.eq_nil_of_length_eq_zero (show A.length = 0 by omega)]
    rfl
  refine ⟨eq, ?_⟩
  clear same
  induction sets with
  | nil => simp
  | cons p sets ih =>
    rw [pass_cons] at eq
    intro q hq holds
    by_cases present : (H.find p.1).isSome
    · rw [ite_eq_left present] at eq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact present
      · exact ih eq q hq holds
    rw [ite_eq_right present] at eq
    cases found : p.2.holds upper H X with
    | none =>
      simp only [found] at eq
      rcases List.mem_cons.1 hq with rfl | hq
      · rw [found] at holds
        cases holds
      · exact ih eq q hq holds
    | some g =>
      simp only [found] at eq
      obtain ⟨A, h, _⟩ := pass_extends upper X sets ((p.1, g) :: H)
      rw [h] at eq
      have := congrArg List.length eq
      simp only [List.length_append, List.length_cons] at this
      omega

/-- How many of `sets` aren't in `H`. -/
def missing (sets : List (Term × Term)) (H : Bound) : Nat :=
  sets.countP fun p => (H.find p.1).isNone

theorem missing_lt {sets : List (Term × Term)} {H R : Bound} (le : H.Le R) {p : Term × Term}
    (listed : p ∈ sets) (old : ¬ H.Holds p.1) (new : R.Holds p.1) :
    missing sets R < missing sets H := by
  refine Snapshot.Listing.countP_lt (fun q _ h => ?_) ⟨p, listed, by simpa [Bound.Holds] using old,
    by simpa [Bound.Holds] using new⟩
  have := le q.1
  simp only [Bound.Holds] at this
  cases h' : H.find q.1 <;> simp_all

/-- With enough passes, `saturate` adds until nothing more holds. -/
theorem saturate_spec (sets : List (Term × Term)) (k : Nat) (H : Bound) (enough : missing sets H < k) :
    Extends sets H (saturate upper X sets k H) ∧
      ∀ p ∈ sets, (p.2.holds upper (saturate upper X sets k H) X).isSome →
        (saturate upper X sets k H).Holds p.1 := by
  induction k generalizing H with
  | zero => omega
  | succ k ih =>
    unfold saturate
    dsimp only
    split
    next same =>
      exact ⟨.refl _ _, (pass_closed upper X sets H (beq_iff_eq.1 same)).2⟩
    next differs =>
      have ext := pass_extends upper X sets H
      have fewer : missing sets (pass upper X sets H) < missing sets H := by
        have le := ext.le
        obtain ⟨A, h, _, new⟩ := ext
        cases A with
        | nil => exact (differs (by simp [h])).elim
        | cons e A =>
          have := new e.1 (by simp)
          obtain ⟨p, hp, same⟩ := List.mem_map.1 this.2
          refine missing_lt le hp (same ▸ this.1) (same ▸ holds_of_mem (e := e) ?_)
          rw [h]
          exact List.mem_append_left _ List.mem_cons_self
      have := ih (pass upper X sets H) (by omega)
      exact ⟨ext.trans this.1, this.2⟩

theorem saturate_induct (Φ : Term → FactList → Prop) (sets : List (Term × Term))
    (step : ∀ p ∈ sets, ∀ H : Bound, (∀ e ∈ H, Φ e.1 e.2) → ∀ g,
      p.2.holds upper H X = some g → Φ p.1 g)
    (k : Nat) (H : Bound) (start : ∀ e ∈ H, Φ e.1 e.2) :
    ∀ e ∈ saturate upper X sets k H, Φ e.1 e.2 := by
  induction k generalizing H with
  | zero => exact start
  | succ k ih =>
    unfold saturate
    dsimp only
    split
    · exact start
    · exact ih _ (pass_induct upper X Φ sets step H start)

end

/-! ## Alternating -/

section
variable (sets : List (Term × Term)) (low high : Bound)

theorem missing_le (H : Bound) : missing sets H < sets.length + 1 :=
  Nat.lt_succ_of_le (List.countP_le_length)

theorem settle_spec (upper : Bool) (init X : Bound) :
    Extends sets init (settle upper sets init X) ∧
      ∀ p ∈ sets, (p.2.holds upper (settle upper sets init X) X).isSome →
        (settle upper sets init X).Holds p.1 :=
  saturate_spec upper X sets _ _ (missing_le sets _)

theorem settle_anti (upper : Bool) (init : Bound) {X X' : Bound} (le : X.Le X') :
    (settle upper sets init X').Le (settle upper sets init X) := by
  have ⟨ext, closed⟩ := settle_spec sets upper init X
  have : ∀ e ∈ settle upper sets init X', (settle upper sets init X).Holds e.1 := by
    refine saturate_induct upper X' (fun k _ => (settle upper sets init X).Holds k) sets
      (fun p hp H all g holds => closed p hp ?_) _ _ fun e he => ext.le _ (holds_of_mem he)
    refine holds_le (H := H) (X := X') (fun k hk => ?_) le (by simp [holds])
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 (holds_iff.1 hk)
    exact all e he
  intro k hk
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 (holds_iff.1 hk)
  exact this e he

/-- `alternate` stops at bounds that are each Γ of the other, keeping whatever a
step of Γ∘Γ keeps. -/
theorem alternate_spec (J : Bound → Prop)
    (step : ∀ L, J L → J (settle false sets low (settle true sets high L)))
    (k : Nat) (L : Bound) (ext : Extends sets low L)
    (rising : L.Le (settle false sets low (settle true sets high L))) (enough : missing sets L < k) (j : J L) :
    let out := alternate sets low high k L
    J out.1 ∧ out.2 = settle true sets high out.1 ∧ (settle false sets low out.2).Le out.1 ∧
      out.1.Le (settle false sets low out.2) := by
  induction k generalizing L with
  | zero => omega
  | succ k ih =>
    unfold alternate
    dsimp only
    change (fun out : Bound × Bound => J out.1 ∧ out.2 = settle true sets high out.1 ∧
        (settle false sets low out.2).Le out.1 ∧ out.1.Le (settle false sets low out.2))
      (if (settle false sets low (settle true sets high L)).length == L.length then (L, settle true sets high L)
        else alternate sets low high k (settle false sets low (settle true sets high L)))
    have next := (settle_spec sets false low (settle true sets high L)).1
    split
    next same =>
      exact ⟨j, rfl, (ext.compare next rising).2 (Nat.le_of_eq (beq_iff_eq.1 same)), rising⟩
    next differs =>
      have fewer : missing sets (settle false sets low (settle true sets high L)) < missing sets L := by
        refine Classical.byContradiction fun no => differs (beq_iff_eq.2 ?_)
        have back : (settle false sets low (settle true sets high L)).Le L := by
          intro x held
          refine Classical.not_not.1 fun absent => no ?_
          obtain ⟨B, hB, _, new⟩ := next
          rcases List.mem_append.1 (List.map_append ▸ holds_iff.1 (hB ▸ held)) with h | h
          · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (new x h).2
            exact missing_lt rising hp absent held
          · exact (absent (ext.le _ (holds_iff.2 h))).elim
        exact Nat.le_antisymm (next.compare ext back).1 (ext.compare next rising).1
      refine ih _ next ?_ (by omega) (step L j)
      exact settle_anti sets false low (settle_anti sets true high rising)

end

/-! ## A loop -/

variable (Q : Reads) (s : Subject)

variable {Q s}

theorem lower_node_upper {m : Subjectset} (h : Node Q s false Q.lower m) :
    Node Q s true Q.upper m := by
  obtain no | ⟨e, hr, h⟩ := h
  · cases no.1
  have isIn : Q.least.In m s := Reads.decidedIn_in Q.least_completes ⟨e, hr, h⟩
  exact (Reads.upper_of_completion Q.least_completes (Q.least.in_upper isIn)).imp
    (fun h => ⟨rfl, h⟩) id

/-- The loop's terms stand for its rules, and refer to nothing but the loop and
what is remembered. -/
structure Loop (K : Memo) (loop : List (Subjectset × Term)) : Prop where
  sound : Sound Q s K
  rep : ∀ x ∈ loop, ∃ e, Q.rule x.1 = some (some e) ∧ Rep Q s K x.1 e x.2
  closed : ∀ x ∈ loop, ∀ m ∈ x.2.vars, m ∈ loop.map Prod.fst ∨ ∃ v, (m, v) ∈ K
  fresh : ∀ x ∈ loop, ∀ v, (x.1, v) ∉ K

/-! ## The bounds of a loop -/

theorem mem_under {loop : List (Subjectset × Term)} {b : Term} {x : Subjectset × Term}
    (mem : x ∈ loop) (excluded : b ∈ x.2.excluded) : (b, b) ∈ sets loop :=
  List.mem_append_right _ (List.mem_map.2 ⟨b,
    List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨x, mem, excluded⟩), rfl⟩)

theorem mem_sets {loop : List (Subjectset × Term)} {p : Term × Term} (h : p ∈ sets loop) :
    (∃ n, p.1 = .var n ∧ (n, p.2) ∈ loop) ∨
      (p.1 = p.2 ∧ ∃ x ∈ loop, p.2 ∈ x.2.excluded) := by
  rcases List.mem_append.1 h with h | h
  · obtain ⟨⟨n, t⟩, mem, rfl⟩ := List.mem_map.1 h
    exact .inl ⟨n, rfl, mem⟩
  · obtain ⟨b, mem, rfl⟩ := List.mem_map.1 h
    exact .inr ⟨rfl, List.mem_flatMap.1 (List.mem_eraseDups.1 mem)⟩

/-- Whether an excluded term holds in the bound `X`, the upper one when `upper`.
A literal holds by what it is. -/
def Sides (upper : Bool) (X : Bound) : Term → Prop
  | .lit v => den upper v
  | b => X.Holds b

theorem litN_sides (up : Bool) (X : Bound) : LitN up (Sides (!up) X) := fun _ => Iff.rfl

/-- `X` holds the literals excluded in the loop as the bound it is should. -/
def Lits (upper : Bool) (loop : List (Subjectset × Term)) (X : Bound) : Prop :=
  ∀ x ∈ loop, ∀ v, .lit v ∈ x.2.excluded → (X.Holds (.lit v) ↔ den upper v)

theorem sides_iff {upper : Bool} {loop : List (Subjectset × Term)} {X : Bound}
    (lits : Lits upper loop X) {x : Subjectset × Term} (mem : x ∈ loop) {b : Term}
    (excluded : b ∈ x.2.excluded) : Sides upper X b ↔ X.Holds b := by
  cases b with
  | lit v => exact (lits x mem v excluded).symm
  | _ => exact Iff.rfl

/-- A subjectset's rule, the term the walk left for it, and how its excluded
sides are tied. -/
structure Entry (K : Memo) (loop : List (Subjectset × Term)) (n : Subjectset) (t : Term)
    (e : Rewrite) (C : List (Rewrite × Term)) : Prop where
  mem : (n, t) ∈ loop
  rule : Q.rule n = some (some e)
  top : Represents Q s K n C e t
  pairs : ∀ p ∈ C, Represents Q s K n C p.1 p.2
  listed : ∀ p ∈ C, (∃ v, p.2 = .lit v) ∨ p.2 ∈ t.excluded
  lits : ∀ v, .lit v ∈ t.excluded → v = .unknown
  literal : ∀ p ∈ C, ∀ v, p.2 = .lit v → ∀ up, bounds Q up n p.1 s ↔ den up v

/-- `b'` stands for the excluded side `b` at `n`. -/
def Tied (K : Memo) (loop : List (Subjectset × Term)) (n : Subjectset) (b : Rewrite)
    (b' : Term) : Prop :=
  ∃ t e C, Entry (Q := Q) (s := s) K loop n t e C ∧ (b, b') ∈ C

section
variable {K : Memo} {loop : List (Subjectset × Term)} (h : Loop (Q := Q) (s := s) K loop)
include h

theorem exists_entry {n : Subjectset} {t : Term} (mem : (n, t) ∈ loop) :
    ∃ e C, Entry (Q := Q) (s := s) K loop n t e C := by
  obtain ⟨e, rule, C, top, pairs, listed, lits, literal⟩ := h.rep _ mem
  exact ⟨e, C, mem, rule, top, pairs, listed, lits, literal⟩

theorem excluded_unknown {x : Subjectset × Term} (mem : x ∈ loop) {v : Value}
    (excluded : .lit v ∈ x.2.excluded) : v = .unknown := by
  obtain ⟨_, _, entry⟩ := exists_entry h (n := x.1) (t := x.2) mem
  exact entry.lits v excluded

theorem find_memo {m : Subjectset} {v : Value} (mem : (m, v) ∈ K) (up : Bool) :
    Node Q s up (bounds Q up) m ↔ den up v :=
  (h.sound m v mem).1 up

/-- What `R`, a step of Γ from `X`, can be shown to hold: nothing outside the
bound that `M` as a guess gives. -/
theorem sound_step (up : Bool) (M : Guess) (X R : Bound) (init : Bound)
    (initial : ∀ e ∈ init, ∃ m v, (m, v) ∈ K ∧ e.1 = .var m ∧ den up v)
    (step : ∀ Φ : Term → FactList → Prop, (∀ p ∈ sets loop, ∀ H : Bound,
      (∀ e ∈ H, Φ e.1 e.2) → ∀ g, p.2.holds up H X = some g → Φ p.1 g) →
      (∀ e ∈ init, Φ e.1 e.2) → ∀ e ∈ R, Φ e.1 e.2)
    (external : ∀ m v, (m, v) ∈ K → den up v → Node Q s up (Side Q up M) m)
    (negated : ∀ n b b', Tied (Q := Q) (s := s) K loop n b b' → M n b s → Sides (!up) X b')
    (lits : Lits (!up) loop X) :
    (∀ m, R.Holds (.var m) → Node Q s up (Side Q up M) m ∨ Node Q s up (bounds Q up) m ∧
        ∃ v, (m, v) ∈ K) ∧
      (∀ x ∈ loop, ∀ v, .lit v ∈ x.2.excluded → R.Holds (.lit v) → den up v) ∧
      ∀ n b b', Tied (Q := Q) (s := s) K loop n b b' → Sides up R b' → Side Q up M n b s := by
  classical
  let P : Subjectset → Prop := fun m =>
    if ∃ v, (m, v) ∈ K then Node Q s up (bounds Q up) m else Node Q s up (Side Q up M) m
  have known : ∀ m v, (m, v) ∈ K → (P m ↔ den up v) := by
    intro m v mem
    simp only [P, ite_eq_left (show ∃ v, (m, v) ∈ K from ⟨v, mem⟩)]
    exact find_memo h mem up
  have below : ∀ m, P m → Node Q s up (Side Q up M) m := by
    intro m
    simp only [P]
    split
    next is =>
      obtain ⟨v, mem⟩ := is
      exact fun k => external m v mem ((find_memo h mem up).1 k)
    · exact id
  have tied : ∀ n b b', Tied (Q := Q) (s := s) K loop n b b' → b'.Sem up P (Sides (!up) X) →
      Side Q up M n b s := by
    rintro n b b' ⟨t, e, C, entry, pair⟩ sem
    have row := (entry.pairs _ pair).over up P (Sides (!up) X) (fun c => M n c s) known
      (litN_sides up X) (fun p hp => negated n _ _ ⟨t, e, C, entry, hp⟩) sem
    exact side_of_row (row_mono below (fun _ x => x) row)
  have reads : ∀ H : Bound, (∀ m, H.Holds (.var m) → P m) → ∀ x ∈ loop, ∀ b : Term,
      (∀ c ∈ b.excluded, c ∈ x.2.excluded) →
      (b.holds up H X).isSome → b.Sem up P (Sides (!up) X) := by
    intro H vars x mem b sides holds
    exact holds_sem (fun m _ => vars m)
      (fun c hc => (sides_iff lits mem (sides c hc)).1) holds
  let Φ : Term → FactList → Prop := fun k _ =>
    (∀ m, k = .var m → P m) ∧ (∀ v, k = .lit v → den up v) ∧
      ∀ n b, Tied (Q := Q) (s := s) K loop n b k → Side Q up M n b s
  have all : ∀ e ∈ R, Φ e.1 e.2 := by
    refine step Φ (fun p hp H held g holds => ?_) fun e he => ?_
    · have vars : ∀ m, H.Holds (.var m) → P m := by
        intro m hm
        obtain ⟨e, he, is⟩ := List.mem_map.1 (holds_iff.1 hm)
        exact (held e he).1 m is
      have some_ : (p.2.holds up H X).isSome := by simp [holds]
      rcases mem_sets hp with ⟨n, key, mem⟩ | ⟨key, x, mem, excluded⟩
      · have sem : p.2.Sem up P (Sides (!up) X) :=
          reads H vars _ mem p.2 (fun _ x => x) some_
        obtain ⟨e, C, entry⟩ := exists_entry h mem
        have fresh : ¬ ∃ v, (n, v) ∈ K := fun ⟨v, k⟩ => h.fresh _ mem v k
        have row := entry.top.over up P (Sides (!up) X) (fun c => M n c s) known
          (litN_sides up X) (fun p hp => negated n _ _ ⟨_, _, _, entry, hp⟩) sem
        have node : P n := by
          simp only [P, ite_eq_right fresh]
          exact .inr ⟨e, entry.rule, side_of_row (row_mono below (fun _ x => x) row)⟩
        refine ⟨fun m is => ?_, fun v is => ?_, fun n' b t => ?_⟩
        · rw [key] at is; cases is; exact node
        · rw [key] at is; cases is
        · rw [key] at t; exact tied n' b _ t node
      · have sem : p.2.Sem up P (Sides (!up) X) :=
          reads H vars x mem p.2 (excluded_sub excluded).1 some_
        refine ⟨fun m is => ?_, fun v is => ?_, fun n' b t => ?_⟩
        · rw [← key, is] at sem; exact sem
        · rw [← key, is] at sem; exact sem
        · exact tied n' b _ (key ▸ t) sem
    · obtain ⟨m, v, mem, is, holds⟩ := initial e he
      have node : P m := (known m v mem).2 holds
      refine ⟨fun m' k => ?_, fun v' k => ?_, fun n b t => ?_⟩
      · rw [is] at k; cases k; exact node
      · rw [is] at k; cases k
      · rw [is] at t; exact tied n b _ t node
  have entry : ∀ k, R.Holds k → ∃ g, Φ k g := by
    intro k hk
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 (holds_iff.1 hk)
    exact ⟨e.2, all e he⟩
  refine ⟨fun m hm => ?_, fun x mem v excluded held => ?_, fun n b b' t sides => ?_⟩
  · obtain ⟨g, k⟩ := entry _ hm
    have := k.1 m rfl
    simp only [P] at this
    split at this
    next is => exact .inr ⟨this, is⟩
    · exact .inl this
  · obtain ⟨g, k⟩ := entry _ held
    exact k.2.1 v rfl
  · cases b' with
    | lit v => exact tied n b _ t sides
    | var m =>
      obtain ⟨g, k⟩ := entry _ sides
      exact tied n b _ t (k.1 m rfl)
    | _ =>
      obtain ⟨g, k⟩ := entry _ sides
      exact k.2.2 n b t

/-- What `R`, closed under Γ from `X`, must hold: all of the bound that `M` as a
guess gives. -/
theorem complete_step (up : Bool) (M : Guess) (X R : Bound)
    (initial : ∀ m v, (m, v) ∈ K → den up v → R.Holds (.var m))
    (closed : ∀ p ∈ sets loop, (p.2.holds up R X).isSome → R.Holds p.1)
    (external : ∀ m v, (m, v) ∈ K → Node Q s up (Side Q up M) m → den up v)
    (negated : ∀ n b b', Tied (Q := Q) (s := s) K loop n b b' → Sides (!up) X b' → M n b s)
    (lits : Lits (!up) loop X) :
    (∀ n b b', Tied (Q := Q) (s := s) K loop n b b' → Side Q up M n b s → Sides up R b') ∧
      ∀ n t, (n, t) ∈ loop → Node Q s up (Side Q up M) n → R.Holds (.var n) := by
  classical
  let Z : Subjectset → Rewrite → Prop := fun n e =>
    Side Q up M n e s ∧ (∀ b', Tied (Q := Q) (s := s) K loop n e b' → Sides up R b') ∧
      ∀ t, (n, t) ∈ loop → Q.rule n = some (some e) → R.Holds (.var n)
  have keeps : ∀ n e, Row Q s up n
      (fun m => (up = true ∧ Q.rule m = none) ∨ ∃ e, Q.rule m = some (some e) ∧ Z m e)
      (fun b => M n b s) e → Z n e := by
    intro n e row
    let NodeZ : Subjectset → Prop := fun m =>
      (up = true ∧ Q.rule m = none) ∨ ∃ e, Q.rule m = some (some e) ∧ Z m e
    have nodeZ : ∀ m, NodeZ m → Node Q s up (Side Q up M) m := fun m k =>
      k.imp id fun ⟨e, hr, z⟩ => ⟨e, hr, z.1⟩
    let P : Subjectset → Prop := fun m =>
      if ∃ v, (m, v) ∈ K then Node Q s up (bounds Q up) m
      else if m ∈ loop.map Prod.fst then R.Holds (.var m) else NodeZ m
    have known : ∀ m v, (m, v) ∈ K → (P m ↔ den up v) := by
      intro m v mem
      simp only [P, ite_eq_left (show ∃ v, (m, v) ∈ K from ⟨v, mem⟩)]
      exact find_memo h mem up
    have above : ∀ m, NodeZ m → P m := by
      intro m k
      simp only [P]
      split
      next is =>
        obtain ⟨v, mem⟩ := is
        exact (find_memo h mem up).2 (external m v mem (nodeZ m k))
      next =>
        split
        next looped =>
          obtain ⟨⟨_, t⟩, mem, rfl⟩ := List.mem_map.1 looped
          obtain ⟨_, _, entry⟩ := exists_entry h mem
          rcases k with ⟨_, lost⟩ | ⟨e, hr, z⟩
          · cases lost.symm.trans entry.rule
          · exact z.2.2 t mem hr
        · exact k
    have rowP : Row Q s up n P (fun b => M n b s) e := row_mono above (fun _ x => x) row
    have holds : ∀ x ∈ loop, ∀ b : Term, (∀ m ∈ b.vars, m ∈ x.2.vars) →
        (∀ c ∈ b.excluded, c ∈ x.2.excluded) → b.Sem up P (Sides (!up) X) →
        (b.holds up R X).isSome := by
      intro x mem b vars sides sem
      refine sem_holds (fun m hm k => ?_)
        (fun c hc => (sides_iff lits mem (sides c hc)).2) sem
      simp only [P] at k
      split at k
      next is =>
        obtain ⟨v, known⟩ := is
        exact initial m v known ((find_memo h known up).1 k)
      next absent =>
        split at k
        · exact k
        next outside =>
          exact ((h.closed x mem m (vars m hm)).elim outside absent).elim
    refine ⟨side_of_row (row_mono nodeZ (fun _ x => x) row), ?_, ?_⟩
    · rintro b' ⟨t, f, C, entry, pair⟩
      have sem := (entry.pairs _ pair).under up P (Sides (!up) X) (fun c => M n c s) known
        (litN_sides up X) (fun p hp => negated n _ _ ⟨t, f, C, entry, hp⟩) rowP
      cases b' with
      | lit v => exact sem
      | _ =>
        rcases entry.listed _ pair with ⟨v, is⟩ | excluded
        · cases is
        exact closed _ (mem_under entry.mem excluded)
          (holds _ entry.mem _ (excluded_sub excluded).2 (excluded_sub excluded).1 sem)
    · intro t mem rule
      obtain ⟨f, C, entry⟩ := exists_entry h mem
      cases rule.symm.trans entry.rule
      have sem := entry.top.under up P (Sides (!up) X) (fun c => M n c s) known
        (litN_sides up X) (fun p hp => negated n _ _ ⟨_, _, _, entry, hp⟩) rowP
      exact closed (.var n, t) (List.mem_append_left _ (List.mem_map.2 ⟨_, mem, rfl⟩))
        (holds _ mem t (fun _ x => x) (fun _ x => x) sem)
  refine ⟨fun n b b' tied side => ?_, fun n t mem node => ?_⟩
  · exact (side_least (Z := Z) keeps side).2.1 b' tied
  · obtain ⟨e, _, entry⟩ := exists_entry h mem
    rcases node with ⟨_, lost⟩ | ⟨f, hr, side⟩
    · cases lost.symm.trans entry.rule
    · exact (side_least (Z := Z) keeps side).2.2 t mem hr

omit h in
theorem lowInit_mem {K : Memo} {e : Term × FactList} (he : e ∈ lowInit K) :
    ∃ m, (m, Value.yes e.2) ∈ K ∧ e.1 = .var m := by
  obtain ⟨⟨m, v⟩, mem, is⟩ := List.mem_filterMap.1 he
  cases v <;> cases is
  exact ⟨m, mem, rfl⟩

omit h in
theorem highInit_mem {K : Memo} {e : Term × FactList} (he : e ∈ highInit K) :
    ∃ m v, (m, v) ∈ K ∧ e.1 = .var m ∧ den true v := by
  obtain ⟨⟨m, v⟩, mem, is⟩ := List.mem_filterMap.1 he
  cases v <;> cases is <;> exact ⟨m, _, mem, rfl, by simp [den]⟩

omit h in
theorem lowInit_holds {K : Memo} {m : Subjectset} {v : Value} (mem : (m, v) ∈ K)
    (holds : den false v) : (lowInit K).Holds (.var m) := by
  cases v with
  | no => exact holds.elim
  | unknown => cases (show false = true from holds)
  | yes g =>
    exact holds_of_mem (e := (.var m, g)) (List.mem_filterMap.2 ⟨_, mem, rfl⟩)

omit h in
theorem highInit_holds {K : Memo} {m : Subjectset} {v : Value} (mem : (m, v) ∈ K)
    (holds : den true v) : (highInit K).Holds (.var m) := by
  cases v with
  | no => exact holds.elim
  | unknown => exact holds_of_mem (e := (.var m, [])) (List.mem_filterMap.2 ⟨_, mem, rfl⟩)
  | yes g => exact holds_of_mem (e := (.var m, [])) (List.mem_filterMap.2 ⟨_, mem, rfl⟩)

theorem upper_lits (L : Bound) : Lits true loop (settle true (sets loop) (highInit K) L) := by
  intro x mem v excluded
  obtain rfl := excluded_unknown h mem excluded
  refine ⟨fun _ => rfl, fun _ => ?_⟩
  exact (settle_spec _ true _ L).2 _ (mem_under mem excluded) rfl

/-- What holds of every lower bound `alternate` passes through. -/
structure Lower (L : Bound) : Prop where
  node : ∀ m, L.Holds (.var m) → Node Q s false Q.lower m
  lits : Lits false loop L
  tied : ∀ n b b', Tied (Q := Q) (s := s) K loop n b b' → Sides false L b' → Q.lower n b s
  cert : ∀ e ∈ L, ∀ m, e.1 = .var m → Cert Q s m e.2

theorem upper_holds {L : Bound} (lower : Lower (Q := Q) (s := s) (K := K) (loop := loop) L) :
    (∀ n b b', Tied (Q := Q) (s := s) K loop n b b' → Q.upper n b s →
        Sides true (settle true (sets loop) (highInit K) L) b') ∧
      ∀ n t, (n, t) ∈ loop → Node Q s true Q.upper n →
        (settle true (sets loop) (highInit K) L).Holds (.var n) := by
  have spec := settle_spec (sets loop) true (highInit K) L
  exact complete_step h true Q.lower L _
    (fun m v mem holds => spec.1.le _ (highInit_holds mem holds)) spec.2
    (fun m v mem node => (find_memo h mem true).1 node) lower.tied
    lower.lits

theorem lower_low : Lower (Q := Q) (s := s) (K := K) (loop := loop) (lowInit K) := by
  have vars : ∀ m, (lowInit K).Holds (.var m) → Node Q s false Q.lower m ∧ ∃ v, (m, v) ∈ K := by
    intro m hm
    obtain ⟨e, he, is⟩ := List.mem_map.1 (holds_iff.1 hm)
    obtain ⟨m', mem, key⟩ := lowInit_mem he
    cases key.symm.trans is
    exact ⟨(find_memo h mem false).2 trivial, _, mem⟩
  have absent : ∀ k : Term, (∀ m, k ≠ .var m) → ¬ (lowInit K).Holds k := by
    intro k other held
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 (holds_iff.1 held)
    obtain ⟨m, _, key⟩ := lowInit_mem he
    exact other m key
  refine ⟨fun m hm => (vars m hm).1, fun x mem v excluded => ?_, ?_, ?_⟩
  · obtain rfl := excluded_unknown h mem excluded
    exact iff_of_false (absent _ fun _ => Term.noConfusion) Bool.false_ne_true
  · rintro n b b' ⟨t, e, C, entry, pair⟩ sides
    cases b' with
    | lit v => exact (entry.literal _ pair v rfl false).2 sides
    | var m =>
      have row := (entry.pairs _ pair).over false (fun m => Node Q s false Q.lower m)
        (fun c => match c with | .lit v => den true v | _ => True) (fun c => Q.upper n c s)
        (fun m v mem => find_memo h mem false) (fun _ => Iff.rfl) (fun p hp up => ?_)
        (vars m sides).1
      · exact row_bounds (up := false) row
      · split
        next v is => exact (entry.literal p hp v is true).1 up
        · trivial
    | _ => exact (absent _ (fun _ => Term.noConfusion) sides).elim
  · intro e he m is
    obtain ⟨m', mem, key⟩ := lowInit_mem he
    cases key.symm.trans is
    exact (h.sound _ _ mem).2 _ rfl

/-- A step of Γ∘Γ keeps `Lower`. -/
theorem lower_step {L : Bound} (lower : Lower (Q := Q) (s := s) (K := K) (loop := loop) L) :
    Lower (Q := Q) (s := s) (K := K) (loop := loop)
      (settle false (sets loop) (lowInit K) (settle true (sets loop) (highInit K) L)) := by
  have upper := upper_holds h lower
  have spec := settle_spec (sets loop) false (lowInit K) (settle true (sets loop) (highInit K) L)
  have sound := sound_step h false Q.upper (settle true (sets loop) (highInit K) L)
    (settle false (sets loop) (lowInit K) (settle true (sets loop) (highInit K) L)) (lowInit K)
    (fun e he => by
      obtain ⟨m, mem, is⟩ := lowInit_mem he
      exact ⟨m, _, mem, is, trivial⟩)
    (fun Φ step start => saturate_induct false _ Φ _ step _ _ start)
    (fun m v mem holds => by
      change Node Q s false (Q.low Q.upper) m
      rw [Q.low_upper]
      exact (find_memo h mem false).2 holds)
    upper.1 (upper_lits h L)
  have low : Side Q false Q.upper = Q.lower := side_bounds false
  rw [low] at sound
  refine ⟨fun m hm => ?_, fun x mem v excluded => ?_, sound.2.2, ?_⟩
  · exact (sound.1 m hm).elim id And.left
  · obtain rfl := excluded_unknown h mem excluded
    exact iff_of_false (fun held => Bool.false_ne_true (sound.2.1 x mem _ excluded held)) Bool.false_ne_true
  · refine saturate_induct false _ (fun k g => ∀ m, k = .var m → Cert Q s m g) _
      (fun p hp H held g holds m key => ?_) _ _ fun e he m is => ?_
    · rcases mem_sets hp with ⟨n, is, mem⟩ | ⟨is, _⟩
      · rw [is] at key
        cases key
        obtain ⟨e, C, entry⟩ := exists_entry h mem
        have looked : ∀ m h', H.find (.var m) = some h' →
            (∀ f ∈ h', Cnt Q f) ∧ ∀ g', (∀ f ∈ h', f ∈ g') → Gr Q s g' m :=
          fun m h' found => held _ (mem_of_lookup found) m rfl
        have lits := upper_lits (Q := Q) (s := s) h L
        have cert := entry.top.cert H (settle true (sets loop) (highInit K) L)
          (Sides true (settle true (sets loop) (highInit K) L)) (fun g m => Gr Q s g m) g looked
          (fun m h' mem => (h.sound m _ mem).2 h' rfl) (fun _ => Iff.rfl)
          (fun c hc => (sides_iff lits mem hc).1) (fun p hp => upper.1 m _ _ ⟨_, _, _, entry, hp⟩)
          holds
        refine ⟨cert.1, fun g' le => .inr ⟨e, entry.rule, ?_⟩⟩
        exact side_of_row (Q := onlyReads Q g') (up := false) (X := Q.upper) (cert.2 g' le)
      · rw [← is, key] at holds
        exact held _ (mem_of_lookup holds) m rfl
    · obtain ⟨m', mem, key⟩ := lowInit_mem he
      cases key.symm.trans is
      exact (h.sound _ _ mem).2 _ rfl

/-- `solve` gives each subjectset of the loop what the bounds do, and facts that
are enough. -/
theorem solve_sound : Sound Q s (solve K loop) := by
  let U := settle true (sets loop) (highInit K)
  have out := alternate_spec (sets loop) (lowInit K) (highInit K)
    (Lower (Q := Q) (s := s) (K := K) (loop := loop)) (fun L lower => lower_step h lower)
    ((sets loop).length + 1) (lowInit K) (.refl _ _)
    (settle_spec _ false _ _).1.le (missing_le _ _) (lower_low h)
  unfold solve
  dsimp only
  generalize alternate (sets loop) (lowInit K) (highInit K) ((sets loop).length + 1)
    (lowInit K) = bounds_ at out ⊢
  obtain ⟨L, H⟩ := bounds_
  obtain ⟨lower, eq, below, above⟩ := out
  dsimp only at lower eq below above ⊢
  subst eq
  change (settle false (sets loop) (lowInit K) (U L)).Le L at below
  change L.Le (settle false (sets loop) (lowInit K) (U L)) at above
  -- The guess that keeps an excluded side out unless `L` holds its term.
  let Z : Guess := fun n b t => Q.lower n b t ∧
    (t = s → ∀ b', Tied (Q := Q) (s := s) K loop n b b' → Sides false L b')
  have Zle : Z ≤ Q.lower := fun _ _ _ z => z.1
  have over : Q.upper ≤ Q.high Z := Q.high_antitone Zle
  have first := sound_step h true Z L (U L) (highInit K) (fun e he => highInit_mem he)
    (fun Φ step start => saturate_induct true _ Φ _ step _ _ start)
    (fun m v mem holds => by
      have := (find_memo h mem true).2 holds
      exact node_mono (fun m e k => over m e s k) this)
    (fun n b b' tied z => z.2 rfl b' tied) lower.lits
  change _ ∧ _ ∧ (∀ n b b', _ → Sides true (U L) b' → Q.high Z n b s) at first
  have under : Q.low (Q.high Z) ≤ Q.lower := by
    have := Q.low_antitone over
    rwa [Q.low_upper] at this
  have second := complete_step h false (Q.high Z) (U L)
    (settle false (sets loop) (lowInit K) (U L)) (fun m v mem holds =>
      (settle_spec _ false _ _).1.le _ (lowInit_holds mem holds)) (settle_spec _ false _ _).2
    (fun m v mem node => (find_memo h mem false).1 (node_mono (fun m e k => under m e s k) node))
    first.2.2 (upper_lits h L)
  have pre : Q.low (Q.high Z) ≤ Z := by
    refine fun n b t k => ⟨under n b t k, fun same b' tied => ?_⟩
    subst same
    have sides := second.1 n b b' tied k
    cases b' with
    | lit v => exact sides
    | var m => exact below _ sides
    | _ => exact below _ sides
  have isZ : Q.lower ≤ Z := Q.lower_least pre
  have high : Q.high Z = Q.upper := by
    have : Z = Q.lower := by
      funext n b t
      exact propext ⟨Zle n b t, isZ n b t⟩
    rw [this]
    rfl
  have lowNode : ∀ n t, (n, t) ∈ loop → (L.Holds (.var n) ↔ Node Q s false Q.lower n) := by
    refine fun n t mem => ⟨lower.node n, fun node => below _ (second.2 n t mem ?_)⟩
    change Node Q s false (Q.low (Q.high Z)) n
    rw [high, Q.low_upper]
    exact node
  have highNode : ∀ n t, (n, t) ∈ loop → ((U L).Holds (.var n) ↔ Node Q s true Q.upper n) := by
    refine fun n t mem => ⟨fun held => ?_, (upper_holds h lower).2 n t mem⟩
    rcases first.1 n held with node | ⟨node, _⟩
    · change Node Q s true (Q.high Z) n at node
      rwa [high] at node
    · exact node
  intro m v mem
  obtain ⟨⟨n, t⟩, looped, is⟩ := List.mem_map.1 mem
  cases is
  have low := lowNode n t looped
  have upp := highNode n t looped
  cases found : L.find (.var n) with
  | some g =>
    have node := low.1 (by simp [Bound.Holds, found])
    refine ⟨fun side => ?_, fun g' is => ?_⟩
    · cases side with
      | false => exact iff_of_true node trivial
      | true => exact iff_of_true (lower_node_upper node) trivial
    · cases is
      exact lower.cert _ (mem_of_lookup found) n rfl
  | none =>
    have no : ¬ Node Q s false Q.lower n := fun k => by
      have := low.2 k
      simp [Bound.Holds, found] at this
    change Exact Q s n (if ((U L).find (.var n)).isSome then .unknown else .no) ∧
      ∀ g, (if ((U L).find (.var n)).isSome then Value.unknown else .no) = .yes g → Cert Q s n g
    refine ⟨fun side => ?_, fun g is => by split at is <;> cases is⟩
    split
    next held =>
      cases side with
      | false => exact iff_of_false no Bool.false_ne_true
      | true => exact iff_of_true (upp.1 held) rfl
    next absent =>
      cases side with
      | false => exact iff_of_false no id
      | true => exact iff_of_false (fun k => absent (upp.2 k)) id

end

end SungmaCheck.EarlyStop
