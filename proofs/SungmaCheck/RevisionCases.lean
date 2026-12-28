import SungmaCheck.Revision
import SungmaCheck.TimelineCases

/-!
# Choosing `R` on the edge cases

E21, E40 and E46 of `docs/check-assume-guarantee.md`, and what goes wrong without
A5, without A9, and with the age of an ask counted from too late. `Δ` is 60, and
the timer, where it meets A9, reads actual time.
-/

namespace SungmaCheck.RevisionCases

open Snapshot Timeline TimelineCases Cases Revision

def removed : List Write := [genesis, ⟨10, [.add bobViews]⟩, ⟨20, [.retire bobViews]⟩]

theorem removed_unchanged : Unchanged removed := unchanged_cons (by simp)

theorem member_at_10 : (snapshot (log removed) 10).In (viewers file) bob := by
  have within : Within (snapshot (log removed) 10) [bobViews] := by
    refine ⟨fun n e => removed_unchanged.rules_of_rule fun _ k => k, fun n u ⟨w, c⟩ => ?_⟩
    obtain ⟨x, hx, rfl, m⟩ := c.1.1
    simp [log, removed] at hx
    rcases hx with rfl | rfl | rfl <;> simp [genesis] at m
    simp [m]
  have views : (snapshot (log removed) 10).Counted (viewers file) bob := by
    refine counted_iff.2 (facts_log (f := bobViews) removed_unchanged.epochs
      (x := ⟨10, [.add bobViews]⟩) (by simp [removed]) (.head _) (Nat.le_refl _)
      (fun y hy m => ?_) (fun y hy m => ?_) fun n refers r _ _ => ?_)
    · simp [removed] at hy
      rcases hy with rfl | rfl | rfl <;> simp [genesis] at m ⊢
    · simp [removed] at hy
      rcases hy with rfl | rfl | rfl <;> simp [genesis] at m ⊢
    · rcases refers with rfl | k
      · exact removed_unchanged.declared file_version rfl r
      · cases k
  exact in_of_holds (e := viewer) (removed_unchanged.rule (n := viewers file) file_version 10)
    (.excl (.unionLeft (.unionLeft (.fact views))) (within.nothing_banned (by decide)))

theorem out_from_20 {R : Nat} (late : 20 ≤ R) :
    (snapshot (log removed) R).Out (viewers file) bob := by
  have within : Within (snapshot (log removed) R) [] := by
    refine ⟨fun n e => removed_unchanged.rules_of_rule fun _ k => k, fun n u ⟨w, c⟩ => ?_⟩
    obtain ⟨x, hx, rfl, m⟩ := c.1.1
    have le := c.1.2.1
    simp [log, removed] at hx
    rcases hx with rfl | rfl | rfl <;> simp [genesis] at m le
    exact ((c.1.2.2 20 (by decide) late).1
      (m ▸ stored_log (x := ⟨20, [.retire bobViews]⟩) (by simp [removed]) (.head _))).elim
  refine within.out (T := fun _ => False) (Cases.closed (fun _ _ h => (nomatch h)) ?_) id
  rintro o (⟨u, h, _⟩ | h | ⟨u, p, h, _⟩) _
  · cases h
  · exact h
  · cases h

/-! ## E40: a floor kept with a file -/

/-- E40: a process that has heard of 30 answers a floor of 10 at 30 or later: not
member. Taken as exact, the token would answer member. -/
theorem e40_floor_kept_with_a_file {Δ now R : Nat} {m : Memory} {reply : Option Nat}
    (heard : m.newest = 30) (h : choose Δ now (some 10) m reply = .read R) :
    (snapshot (log removed) R).Out (viewers file) bob ∧
      (snapshot (log removed) 10).In (viewers file) bob := by
  have := newest_le h
  exact ⟨out_from_20 (by omega), member_at_10⟩

theorem e40_chosen :
    choose 60 5 (some 10) ⟨30, some ⟨0, 30⟩⟩ (some 30) = .read 30 := by
  decide

/-! ## E46: a process that stopped hearing -/

/-- Asked at noon, instant 0, and got 10. -/
def noon : Memory := ⟨10, some ⟨0, 10⟩⟩

def removal : Acks := fun r t => r = 20 ∧ t = 100

theorem covers_removal : Covers removal 20 3600 := fun _ _ h _ => Nat.le_of_eq h.1

theorem steady_id : Steady id := fun _ _ _ => Nat.le_refl _

theorem noon_honest : Honest removal id noon := by
  intro a h
  cases h
  exact ⟨Nat.le_refl _, 0, 0, rfl, Nat.le_refl _, fun _ _ _ lt => (nomatch lt)⟩

/-- E46: an hour later the floor of 10 doesn't spare the ask. Whatever a store
that meets A5 answers, the check is at 20 or later: not member. -/
theorem e46_asks_first {reply : Option Nat} {R : Nat}
    (a5 : ∀ l, reply = some l → ∃ q, 3600 ≤ q ∧ Covers removal l q)
    (h : choose 60 3600 (some 10) noon reply = .read R) :
    (snapshot (log removed) R).Out (viewers file) bob :=
  out_from_20 (takes_in_older_writes (timer := id) steady_id noon_honest a5 (Nat.le_refl _) h
    (r := 20) (t := 100) ⟨rfl, rfl⟩ (by decide))

/-- E46: a store that meets A5 answers 20, and one that can't be asked gets no
revision to read at. -/
theorem e46_answered_at_20 :
    Covers removal 20 3600 ∧ choose 60 3600 (some 10) noon (some 20) = .read 20 ∧
      choose 60 3600 (some 10) noon none = .unreachable :=
  ⟨covers_removal, by decide, by decide⟩

/-- Without A9: a timer that reads 30 an hour later leaves the store unasked, and
bob a member. -/
theorem without_a9 :
    ¬ Steady (· / 120) ∧ choose 60 (3600 / 120) (some 10) noon (some 20) = .read 10 ∧
      (snapshot (log removed) 10).In (viewers file) bob :=
  ⟨fun h => absurd (h 0 3600 (by omega)) (by decide), by decide, member_at_10⟩

/-- An age counted from later than the ask, as from when the answer came or from
when a revision was heard of: a check at 3600 whose mark is 3590 doesn't ask, and
misses the removal. -/
theorem age_counted_from_too_late :
    choose 60 3600 (some 10) ⟨10, some ⟨3590, 10⟩⟩ (some 20) = .read 10 ∧
      (snapshot (log removed) 10).In (viewers file) bob :=
  ⟨by decide, member_at_10⟩

/-- Without A5: a store that answers 10 after the removal was acknowledged. -/
theorem without_a5 :
    ¬ Covers removal 10 3600 ∧ choose 60 3600 (some 10) noon (some 10) = .read 10 ∧
      (snapshot (log removed) 10).In (viewers file) bob :=
  ⟨fun h => absurd (h 20 100 ⟨rfl, rfl⟩ (by omega)) (by decide), by decide, member_at_10⟩

/-! ## E21: no floor -/

/-- E21: bob's removal is acknowledged before the check starts, and the check
finds him gone, though its caller never saw a token for it. -/
theorem e21_removal_seen {Δ now start R : Nat} {m : Memory} {reply : Option Nat}
    (a5 : ∀ l, reply = some l → ∃ q, start ≤ q ∧ Covers removal l q) (after : 100 < start)
    (h : choose Δ now none m reply = .read R) :
    (snapshot (log removed) R).Out (viewers file) bob :=
  out_from_20 (takes_in_all_before_start a5 h (r := 20) (t := 100) ⟨rfl, rfl⟩ after)

theorem e21_chosen :
    Covers removal 20 3600 ∧ choose 60 3600 none .fresh (some 20) = .read 20 :=
  ⟨covers_removal, by decide⟩

end SungmaCheck.RevisionCases
