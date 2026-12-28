import SungmaCheck.Reads

/-!
# Grounds

The facts a member verdict is reached from (G3 of `docs/check-assume-guarantee.md`).
-/

namespace SungmaCheck

namespace Snapshot

variable (S : Snapshot)

/-- `S`'s rules, with `g` as its only facts. -/
def restrict (g : List (Subjectset × Subject)) : Snapshot := ⟨S.rule, fun n s => (n, s) ∈ g⟩

/-- Every fact of `g` counts in `S`, and they alone put `s` in the closure of `n`.
Excluded sides are read from all of `S`: fewer facts would leave more subjects
out of them. -/
structure Grounds (n : Subjectset) (s : Subject) (g : List (Subjectset × Subject)) : Prop where
  counted : ∀ f ∈ g, S.Counted f.1 f.2
  holds : ∃ e, S.rule n = some e ∧ (S.restrict g).Holds S.upper n e s

variable {S}

theorem holds_restrict_mono {g h : List (Subjectset × Subject)} (sub : ∀ f ∈ g, f ∈ h)
    {X : Guess} {n : Subjectset} {e : Rewrite} {s : Subject}
    (holds : (S.restrict g).Holds X n e s) : (S.restrict h).Holds X n e s :=
  holds_mono (S := S.restrict g) (T := S.restrict h) (fun _ _ hr => hr)
    (fun _ _ c => ⟨c.1, sub _ c.2⟩) (fun _ _ _ x => x) holds

/-- What `Holds` rests on is finitely many facts. -/
theorem exists_facts {X : Guess} {n : Subjectset} {e : Rewrite} {s : Subject}
    (h : S.Holds X n e s) :
    ∃ g, (∀ f ∈ g, S.Counted f.1 f.2) ∧ (S.restrict g).Holds X n e s := by
  induction h with
  | @fact n s h => exact ⟨[(n, s)], by simpa using h, .fact ⟨h.1, List.mem_singleton_self _⟩⟩
  | nested h hr _ ih =>
    obtain ⟨g, counted, holds⟩ := ih
    exact ⟨_ :: g, List.forall_mem_cons.2 ⟨h, counted⟩,
      .nested ⟨h.1, List.mem_cons_self⟩ hr
        (holds_restrict_mono (fun _ => List.mem_cons_of_mem _) holds)⟩
  | computed hr _ ih => exact ih.imp fun _ h => ⟨h.1, .computed hr h.2⟩
  | via h hp hr _ ih =>
    obtain ⟨g, counted, holds⟩ := ih
    exact ⟨_ :: g, List.forall_mem_cons.2 ⟨h, counted⟩,
      .via ⟨h.1, List.mem_cons_self⟩ hp hr
        (holds_restrict_mono (fun _ => List.mem_cons_of_mem _) holds)⟩
  | unionLeft _ ih => exact ih.imp fun _ h => ⟨h.1, .unionLeft h.2⟩
  | unionRight _ ih => exact ih.imp fun _ h => ⟨h.1, .unionRight h.2⟩
  | inter _ _ iha ihb =>
    obtain ⟨g, gc, gh⟩ := iha
    obtain ⟨h, hc, hh⟩ := ihb
    exact ⟨g ++ h, List.forall_mem_append.2 ⟨gc, hc⟩,
      .inter (holds_restrict_mono (fun _ => List.mem_append_left _) gh)
        (holds_restrict_mono (fun _ => List.mem_append_right _) hh)⟩
  | excl _ hx ih => exact ih.imp fun _ h => ⟨h.1, .excl h.2 hx⟩

/-- Grounds are at least one fact. -/
theorem Grounds.ne_nil {n : Subjectset} {s : Subject} {g : List (Subjectset × Subject)}
    (grounds : S.Grounds n s g) : g ≠ [] := by
  rintro rfl
  obtain ⟨-, e, -, h⟩ := grounds
  induction h with
  | fact h | nested h | via h => exact List.not_mem_nil h.2
  | computed _ _ ih | unionLeft _ ih | unionRight _ ih | inter _ _ ih | excl _ _ ih => exact ih

/-- Grounds needn't be the fewest facts: more that count are grounds too. -/
theorem Grounds.mono {n : Subjectset} {s : Subject} {g h : List (Subjectset × Subject)}
    (grounds : S.Grounds n s g) (sub : ∀ f ∈ g, f ∈ h) (counted : ∀ f ∈ h, S.Counted f.1 f.2) :
    S.Grounds n s h :=
  ⟨counted, grounds.holds.imp fun _ h => ⟨h.1, holds_restrict_mono sub h.2⟩⟩

theorem Grounds.isIn {n : Subjectset} {s : Subject} {g : List (Subjectset × Subject)}
    (grounds : S.Grounds n s g) : S.In n s := by
  obtain ⟨e, hr, h⟩ := grounds.holds
  exact in_of_holds hr (holds_mono (S := S.restrict g) (T := S) (fun _ _ hr => hr)
    (fun n s c => grounds.counted (n, s) c.2) (fun _ _ _ x => x) h)

theorem exists_grounds {n : Subjectset} {s : Subject} (h : S.In n s) : ∃ g, S.Grounds n s g := by
  obtain ⟨e, hr, h⟩ := h
  rw [← S.gamma_upper] at h
  obtain ⟨g, counted, holds⟩ := exists_facts h
  exact ⟨g, counted, e, hr, holds⟩

/-- Grounds are a finite certificate of membership. -/
theorem in_iff_grounds {n : Subjectset} {s : Subject} : S.In n s ↔ ∃ g, S.Grounds n s g :=
  ⟨exists_grounds, fun ⟨_, h⟩ => h.isIn⟩

end Snapshot

namespace Reads

open Snapshot

/-- The facts of `g` are ones the reads returned, and are grounds whatever the
unknown answers are. -/
def Cites (P : Reads) (n : Subjectset) (s : Subject) (g : List (Subjectset × Subject)) : Prop :=
  (∀ f ∈ g, P.Returned f.1 f.2) ∧ ∀ S : Snapshot, S.Completes P → S.Grounds n s g

variable {P : Reads}

/-- A subject decided in has grounds among the facts the reads returned, and
they are its grounds whatever the unknown answers are. -/
theorem grounds_of_decidedIn {n : Subjectset} {s : Subject} (h : P.DecidedIn n s) :
    ∃ g, P.Cites n s g := by
  obtain ⟨e, hr, h⟩ := h
  rw [← low_upper] at h
  obtain ⟨g, counted, holds⟩ := exists_facts (S := P.least) h
  refine ⟨g, fun f hf => (counted f hf).2, fun S c => ?_⟩
  refine ⟨fun f hf => counted_of_least c (counted f hf), e, c.rule _ _ hr, ?_⟩
  exact holds_mono (S := P.least.restrict g) (T := S.restrict g) (fun _ _ => rule_of_least c)
    (fun m t h => ⟨(counted_of_least c (counted (m, t) h.2)).1, h.2⟩) (upper_le_upper c) holds

end Reads

end SungmaCheck
