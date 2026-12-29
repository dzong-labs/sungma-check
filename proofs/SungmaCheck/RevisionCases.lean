import SungmaCheck.Revision
import SungmaCheck.TimelineCases

/-!
# Choosing `R` on the edge cases

E21 and E40 of `docs/check-assume-guarantee.md`, and what goes wrong without
A5.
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

/-- E40: with the latest at 30, a floor of 10 is answered at 30: not member. Taken
as exact, the token would answer member. -/
theorem e40_floor_kept_with_a_file :
    choose (some 10) (.ok 30) = .read 30 ∧ (snapshot (log removed) 30).Out (viewers file) bob ∧
      (snapshot (log removed) 10).In (viewers file) bob :=
  ⟨by decide, out_from_20 (by omega), member_at_10⟩

/-! ## Without A5 -/

def removal : Acks := fun r t => r = 20 ∧ t = 100

/-- Without A5: a store that answers 10 after the removal was acknowledged. -/
theorem without_a5 :
    ¬ Covers removal 10 101 ∧ choose (some 10) (.ok 10) = .read 10 ∧
      (snapshot (log removed) 10).In (viewers file) bob :=
  ⟨fun h => absurd (h 20 100 ⟨rfl, rfl⟩ (by omega)) (by decide), by decide, member_at_10⟩

/-! ## E21: no floor -/

/-- E21: bob's removal is acknowledged before the check starts, and the check
finds him gone, though its caller never saw a token for it. -/
theorem e21_removal_seen {start R : Nat} {reply : Read Nat}
    (a5 : ∀ l, reply = .ok l → ∃ q, start ≤ q ∧ Covers removal l q) (after : 100 < start)
    (h : choose none reply = .read R) : (snapshot (log removed) R).Out (viewers file) bob :=
  out_from_20 (takes_in_all_before_start a5 h (r := 20) (t := 100) ⟨rfl, rfl⟩ after)

theorem e21_chosen : Covers removal 20 101 ∧ choose none (.ok 20) = .read 20 :=
  ⟨fun _ _ h _ => Nat.le_of_eq h.1, by decide⟩

end SungmaCheck.RevisionCases
