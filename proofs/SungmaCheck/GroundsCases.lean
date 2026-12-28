import SungmaCheck.Cases

/-!
# Edge cases about grounds

The cases of `docs/check-assume-guarantee.md` about which facts a verdict rests on.
-/

namespace SungmaCheck.Cases

open Snapshot

/-- Alice's path to `file:x#viewer` through the members of `o`. -/
def path (o : Resource) : Facts := [(viewers file, .set (members o)), (members o, alice)]

def e6 : Facts := path eng ++ path ga

/-- With nobody banned, a path is grounds wherever its facts count. -/
theorem path_grounds {F : Facts} {o : Resource} (rule : rules (members o) = some .this)
    (sub : ∀ f ∈ path o, f ∈ F) (none_ : ∀ n u, (n, u) ∈ F → n.relation ≠ "banned") :
    (doc F).Grounds (viewers file) alice (path o) := by
  have counted : ∀ f ∈ path o, (doc F).Counted f.1 f.2 := by
    intro f h
    refine ⟨?_, sub f h⟩
    simp [path] at h
    rcases h with rfl | rfl
    · rfl
    · simp [doc, rule]
  have kept : ∀ f ∈ path o, ((doc F).restrict (path o)).Counted f.1 f.2 :=
    fun f h => ⟨(counted f h).1, h⟩
  exact ⟨counted, viewer, rfl, .excl (.unionLeft (.unionLeft (.nested (m := members o)
    (kept _ List.mem_cons_self) rule
    (.fact (kept _ (List.mem_cons_of_mem _ List.mem_cons_self)))))) (nothing_banned none_)⟩

theorem e6_nobody_banned {F : Facts} (sub : ∀ f ∈ F, f ∈ e6) :
    ∀ n u, (n, u) ∈ F → n.relation ≠ "banned" := by
  have all : ∀ f ∈ e6, f.1.relation ≠ "banned" := by simp [e6, path, viewers, members]
  exact fun _ _ h => all _ (sub _ h)

/-- E6: each of the two paths alone is grounds. -/
theorem e6_each_path_is_grounds :
    (doc e6).Grounds (viewers file) alice (path eng) ∧
      (doc e6).Grounds (viewers file) alice (path ga) :=
  ⟨path_grounds rfl (fun _ => List.mem_append_left _) (e6_nobody_banned fun _ h => h),
    path_grounds rfl (fun _ => List.mem_append_right _) (e6_nobody_banned fun _ h => h)⟩

/-- E6: alice is a member, still is after either path's fact on `viewer` is
retired, and isn't after both are. -/
theorem e6_several_paths :
    (doc e6).In (viewers file) alice ∧
      (doc ((members eng, alice) :: path ga)).In (viewers file) alice ∧
      (doc (path eng ++ [(members ga, alice)])).In (viewers file) alice ∧
      (doc [(members eng, alice), (members ga, alice)]).Out (viewers file) alice := by
  refine ⟨e6_each_path_is_grounds.1.isIn, ?_, ?_, ?_⟩
  · exact (path_grounds (o := ga) rfl (fun _ => List.mem_cons_of_mem _)
      (e6_nobody_banned (by simp [e6, path]))).isIn
  · exact (path_grounds (o := eng) rfl (fun _ => List.mem_append_left _)
      (e6_nobody_banned (by simp [e6, path]))).isIn
  · refine out_of_closed (T := fun m => m.relation = "member") (closed ?_ ?_) (by simp [viewers])
    · intro n u h _ _
      simp at h
      rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
    · intro o h _
      rcases h with ⟨u, h, _⟩ | h | ⟨u, p, h, _⟩
      · simp [viewers, members] at h
      · simp [owners] at h
      · simp [parents, members] at h

end SungmaCheck.Cases
