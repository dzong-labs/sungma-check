import SungmaCheck.Guarantees

/-!
# Edge cases

The cases of `docs/check-assume-guarantee.md`, with its rules and facts unless a
case defines its own.
-/

namespace SungmaCheck.Cases

open Snapshot Guarantees

def file : Resource := ⟨"file", "x"⟩
def specs : Resource := ⟨"folder", "specs"⟩
def other : Resource := ⟨"folder", "other"⟩
def eng : Resource := ⟨"team", "eng"⟩
def ga : Resource := ⟨"team", "a"⟩
def gb : Resource := ⟨"team", "b"⟩

def alice : Subject := .identity "alice"
def bob : Subject := .identity "bob"
def carol : Subject := .identity "carol"
def dave : Subject := .identity "dave"

def members (o : Resource) : Subjectset := ⟨o, "member"⟩
def viewers (o : Resource) : Subjectset := ⟨o, "viewer"⟩
def owners (o : Resource) : Subjectset := ⟨o, "owner"⟩
def banned (o : Resource) : Subjectset := ⟨o, "banned"⟩
def parents (o : Resource) : Subjectset := ⟨o, "parent"⟩

def right : Rewrite := .computed "banned"

def viewer : Rewrite :=
  .excl (.union (.union .this (.computed "owner")) (.via "parent" "viewer")) right

def rules (n : Subjectset) : Option Rewrite :=
  match n.object.ns, n.relation with
  | "team", "member" => some .this
  | "team", _ => none
  | _, "viewer" => some viewer
  | _, "owner" | _, "banned" | _, "parent" => some .this
  | _, _ => none

abbrev Facts := List (Subjectset × Subject)

def doc (F : Facts) : Snapshot := ⟨rules, fun n s => (n, s) ∈ F⟩

theorem rules_cases {n : Subjectset} {e : Rewrite} (h : rules n = some e) :
    e = .this ∨ n.relation = "viewer" ∧ e = viewer := by
  unfold rules at h
  split at h <;> simp_all

/-- What has to be checked for `T` to be closed under the document's rules. -/
theorem closed {F : Facts} {s : Subject} {T : Subjectset → Prop} {X : Guess}
    (direct : ∀ n u, (n, u) ∈ F → rules n = some .this → (u = s ∨ ∃ m, u = .set m ∧ T m) → T n)
    (view : ∀ o, ((∃ u, (viewers o, u) ∈ F ∧ (u = s ∨ ∃ m, u = .set m ∧ T m)) ∨ T (owners o) ∨
        ∃ u p, (parents o, u) ∈ F ∧ u.names = some p ∧ T (viewers p)) →
      ¬ X (viewers o) right s → T (viewers o)) :
    ∀ m e, (doc F).rule m = some e → (doc F).Reading s T X m e → T m := by
  intro m e hr h
  rcases rules_cases hr with rfl | ⟨rel, rfl⟩
  · rcases h with h | ⟨x, h, hx⟩
    · exact direct m s h.2 hr (.inl rfl)
    · exact direct m _ h.2 hr (.inr ⟨x, rfl, hx⟩)
  · obtain ⟨o, r⟩ := m
    subst rel
    obtain ⟨h, no⟩ := h
    refine view o ?_ no
    rcases h with ((h | ⟨x, h, hx⟩) | h) | ⟨u, p, h, hp, hx⟩
    · exact .inl ⟨s, h.2, .inl rfl⟩
    · exact .inl ⟨_, h.2, .inr ⟨x, rfl, hx⟩⟩
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨u, p, h.2, hp, hx⟩)

/-- With no fact under any `banned`, the excluded side is empty. -/
theorem nothing_banned {F : Facts} {s : Subject} {o : Resource}
    (none_ : ∀ n u, (n, u) ∈ F → n.relation ≠ "banned") :
    ¬ (doc F).upper (viewers o) right s := by
  refine not_upper_of_closed (T := fun m => m.relation ≠ "banned")
    (closed (fun n u h _ _ => none_ n u h) (fun _ _ _ => by simp [viewers])) ?_
  simp [Reading, right, viewers]

def e2 : Facts := [(viewers file, .set (members eng)), (members eng, alice)]

/-- E2: both the subjectset and its member are members of `viewer`. -/
theorem e2_subjectset_and_member_are_in :
    (doc e2).In (viewers file) alice ∧ (doc e2).In (viewers file) (.set (members eng)) := by
  have none_ : ∀ n u, (n, u) ∈ e2 → n.relation ≠ "banned" := by
    intro n u h
    simp [e2] at h
    rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [viewers, members]
  constructor
  · exact in_of_holds rfl (.excl (.unionLeft (.unionLeft
      (.nested (m := members eng) ⟨rfl, by simp [doc, e2]⟩ rfl
        (.fact ⟨rfl, by simp [doc, e2]⟩)))) (nothing_banned none_))
  · exact in_of_holds rfl (.excl (.unionLeft (.unionLeft (.fact ⟨rfl, by simp [doc, e2]⟩)))
      (nothing_banned none_))

/-- E5: with no facts leading back, a set isn't a member of its own closure. -/
theorem e5_set_not_in_itself : (doc e2).Out (members eng) (.set (members eng)) := by
  refine out_of_closed (T := fun m => m = viewers file) (closed ?_ ?_)
    (by simp [members, viewers, file, eng])
  · intro n u h hr hu
    simp [e2] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases hr
    · simp [alice, members, viewers, file, eng] at hu
  · intro o h _
    rcases h with ⟨u, h, _⟩ | h | ⟨u, p, h, _⟩
    · simp [e2, viewers, members] at h
      simp [viewers, h.1]
    · simp [owners, viewers] at h
    · simp [e2, parents, viewers, members] at h

def e3 : Facts :=
  [(viewers file, .set (members eng)), (members eng, alice), (members eng, bob),
    (banned file, bob)]

/-- E3: a member of the subjectset is out, and the subjectset is still in. -/
theorem e3_subjectset_in_member_out :
    (doc e3).Out (viewers file) bob ∧ (doc e3).In (viewers file) (.set (members eng)) := by
  constructor
  · exact out_of_excluded rfl
      (lower_of_holds (.computed (q := "banned") rfl (.fact ⟨rfl, by simp [doc, e3, banned, viewers]⟩)))
  · refine in_of_holds rfl (.excl (.unionLeft (.unionLeft (.fact ⟨rfl, by simp [doc, e3]⟩))) ?_)
    refine not_upper_of_closed (T := fun m => m = viewers file) (closed ?_ ?_)
      (by simp [Reading, right, viewers, file])
    · intro n u h hr hu
      simp [e3] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · cases hr
      all_goals simp [alice, bob, viewers, members, file, eng] at hu
    · intro o h _
      rcases h with ⟨u, h, _⟩ | h | ⟨u, p, h, _⟩
      · simp [e3, viewers, members, banned] at h
        simp [viewers, h.1]
      · simp [owners, viewers] at h
      · simp [e3, parents, viewers, members, banned] at h

def e4 : Facts :=
  [(viewers file, .set (members eng)), (members eng, alice), (members eng, bob),
    (banned file, .set (members eng))]

theorem e4_banned_subjectset {s : Subject} (h : s = .set (members eng) ∨ s = alice ∨ s = bob) :
    (doc e4).Out (viewers file) s := by
  have out : (doc e4).lower (viewers file) right s := by
    refine lower_of_holds (.computed (q := "banned") rfl ?_)
    rcases h with rfl | h
    · exact .fact ⟨rfl, by simp [doc, e4, banned, viewers]⟩
    · refine .nested (m := members eng) ⟨rfl, by simp [doc, e4, banned, viewers]⟩ rfl
        (.fact ⟨rfl, ?_⟩)
      rcases h with rfl | rfl <;> simp [doc, e4]
  exact out_of_excluded rfl out

theorem e4_closure_of_subjectset {s : Subject} (h : (doc e4).In (members eng) s) :
    s = alice ∨ s = bob := by
  obtain ⟨_, hr, h⟩ := h
  cases hr
  rcases ((doc e4).lower_iff _ _ _).1 h with ⟨_, h⟩ | ⟨m, ⟨_, h⟩, _⟩
  · simpa [doc, e4, members, viewers, banned, file, eng] using h
  · simp [doc, e4, members, viewers, banned, file, eng, alice, bob] at h

/-- E4: neither a subjectset on the excluded side nor anyone in it is a member. -/
theorem e4_subjectset_on_the_excluded_side {s : Subject}
    (h : s = .set (members eng) ∨ (doc e4).In (members eng) s) :
    (doc e4).Out (viewers file) s :=
  e4_banned_subjectset (h.imp id e4_closure_of_subjectset)

def e7 : Facts :=
  [(parents file, .set (owners specs)), (parents file, carol), (viewers specs, alice),
    (owners specs, .resource other), (viewers other, dave)]

/-- E7: `(parent, viewer)` follows the resources the facts under `parent` name,
here `folder:specs`, and not those in the closure of `parent`, here
`folder:other`. -/
theorem e7_parents_are_read_from_facts :
    (doc e7).In (viewers file) alice ∧ (doc e7).In (parents file) (.resource other) ∧
      (doc e7).Out (viewers file) dave := by
  have none_ : ∀ n u, (n, u) ∈ e7 → n.relation ≠ "banned" := by
    intro n u h
    simp [e7] at h
    rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
      simp [parents, viewers, owners]
  refine ⟨?_, ?_, ?_⟩
  · exact in_of_holds rfl (.excl (.unionRight (.via (u := .set (owners specs)) (p := specs)
      ⟨rfl, by simp [doc, e7, parents, viewers]⟩ rfl rfl
      (.excl (.unionLeft (.unionLeft (.fact ⟨rfl, by simp [doc, e7, viewers]⟩)))
        (nothing_banned none_)))) (nothing_banned none_))
  · exact in_of_holds rfl (.nested (m := owners specs) ⟨rfl, by simp [doc, e7]⟩ rfl
      (.fact ⟨rfl, by simp [doc, e7]⟩))
  · refine out_of_closed (T := fun m => m = viewers other) (closed ?_ ?_)
      (by simp [viewers, file, other])
    · intro n u h hr hu
      simp [e7] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [dave, viewers, owners, specs, other] at hu
      · simp [dave, carol] at hu
      · cases hr
      · simp [dave] at hu
      · cases hr
    · intro o h _
      rcases h with ⟨u, h, hu⟩ | h | ⟨u, p, h, hp, hv⟩
      · simp [e7, viewers, parents, owners] at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp [alice, dave] at hu
        · rfl
      · simp [owners, viewers] at h
      · simp [e7, viewers, parents, owners] at h
        rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · cases hp
          simp [viewers, specs, other] at hv
        · cases hp

/-- E7: an identity under `parent` names no resource and leads nowhere. -/
theorem e7_identity_parent_leads_nowhere :
    (doc [(parents file, .identity "folder:specs"), (viewers specs, alice)]).Out
      (viewers file) alice := by
  refine out_of_closed (T := fun m => m = viewers specs) (closed ?_ ?_)
    (by simp [viewers, file, specs])
  · intro n u h hr hu
    simp at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [alice] at hu
    · cases hr
  · intro o h _
    rcases h with ⟨u, h, _⟩ | h | ⟨u, p, h, hp, _⟩
    · simp [viewers, parents] at h
      simp [viewers, h.1]
    · simp [owners, viewers] at h
    · simp [viewers, parents] at h
      cases h.2 ▸ hp

def a : Rewrite := .computed "a"
def b : Rewrite := .computed "b"
def c : Rewrite := .computed "c"

/-- alice is in `a`, `b` and `c`; bob in `a` and `b`; carol in `a` and `c`;
dave in `a` only. -/
def e8Facts : Facts :=
  [(⟨file, "a"⟩, alice), (⟨file, "b"⟩, alice), (⟨file, "c"⟩, alice), (⟨file, "a"⟩, bob),
    (⟨file, "b"⟩, bob), (⟨file, "a"⟩, carol), (⟨file, "c"⟩, carol), (⟨file, "a"⟩, dave)]

def e8 (body : Rewrite) : Snapshot :=
  ⟨fun n => if n.relation = "viewer" then some body else some .this,
    fun n s => (n, s) ∈ e8Facts⟩

def Listed (s : Subject) (m : Subjectset) : Prop := m.relation ≠ "viewer" ∧ (m, s) ∈ e8Facts

theorem e8_listed (body : Rewrite) {s : Subject} {r : String} (ne : r ≠ "viewer")
    (h : (⟨file, r⟩, s) ∈ e8Facts) :
    (e8 body).Holds (e8 body).upper (viewers file) (.computed r) s := by
  have hr : (e8 body).rule ⟨file, r⟩ = some .this := by simp [e8, ne]
  have counted : (e8 body).Counted ⟨file, r⟩ s := ⟨by rw [hr]; rfl, h⟩
  exact .computed hr (.fact counted)

/-- For a body that starts from `a`, the sets listing `s`, and `viewer`, are
closed under the rules. -/
theorem e8_closed_over {body : Rewrite} {s : Subject}
    (from_a : ∀ T X m, (e8 body).Reading s T X m body → T ⟨m.object, "a"⟩) :
    ∀ m e, (e8 body).rule m = some e →
      (e8 body).Reading s (fun m => Listed s m ∨ m = viewers file) (e8 body).lower m e →
      Listed s m ∨ m = viewers file := by
  intro m e hr h
  simp only [e8] at hr
  split at hr
  next rel =>
    cases hr
    obtain ⟨o, r⟩ := m
    simp only at rel
    rcases from_a _ _ _ h with listed | listed
    · have listed := listed.2
      simp [e8Facts] at listed
      rcases listed with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
        exact .inr (by simp [viewers, rel])
    · simp [viewers] at listed
  next rel =>
    cases hr
    rcases h with h | ⟨x, h, _⟩
    · exact .inl ⟨rel, h.2⟩
    · have : (m, Subject.set x) ∈ e8Facts := h.2
      simp [e8Facts, alice, bob, carol, dave] at this

/-- E8: `a ! b ! c` is `(a ! b) ! c`, so members of `b` and of `c` are out. -/
theorem e8_left_nested :
    let S := e8 (.excl (.excl a b) c)
    S.Out (viewers file) alice ∧ S.Out (viewers file) bob ∧ S.Out (viewers file) carol ∧
      S.In (viewers file) dave := by
  intro S
  have inside : ∀ s r, r ≠ "viewer" → (⟨file, r⟩, s) ∈ e8Facts →
      S.lower (viewers file) (.computed r) s :=
    fun _ _ ne h => lower_of_holds (e8_listed _ ne h)
  have inC : ∀ s, (⟨file, "c"⟩, s) ∈ e8Facts → S.Out (viewers file) s :=
    fun s h => out_of_excluded rfl (inside s "c" (by decide) h)
  refine ⟨inC _ (by simp [e8Facts]), ?_, inC _ (by simp [e8Facts]), ?_⟩
  · rintro ⟨_, hr, up⟩
    cases hr
    cases up with
    | excl up _ => exact not_upper_excl (inside _ "b" (by decide) (by simp [e8Facts])) up
  · have absent : ∀ r, (r = "b" ∨ r = "c") → ¬ S.upper (viewers file) (.computed r) dave := by
      intro r hr
      refine not_upper_of_closed (e8_closed_over fun _ _ _ h => h.1.1) ?_
      rcases hr with rfl | rfl <;>
        simp [Reading, Listed, e8Facts, viewers, alice, bob, carol, dave]
    exact in_of_holds (S := S) (e := .excl (.excl a b) c) rfl
      (.excl (.excl (e8_listed _ (by decide : ("a" : String) ≠ "viewer") (by simp [e8Facts]))
        (absent "b" (.inl rfl))) (absent "c" (.inr rfl)))

/-- E8: in `a ! (b ! c)`, a subject in all three is in, and one in `a` and `b`
only is out. -/
theorem e8_right_nested :
    let S := e8 (.excl a (.excl b c))
    S.In (viewers file) alice ∧ S.Out (viewers file) bob := by
  intro S
  constructor
  · have inC : S.lower (viewers file) c alice :=
      lower_of_holds (e8_listed (r := "c") _ (by decide) (by simp [e8Facts]))
    have no : ¬ S.upper (viewers file) (.excl b c) alice :=
      not_upper_of_closed (e8_closed_over fun _ _ _ h => h.1) fun h => h.2 inC
    exact in_of_holds (S := S) (e := .excl a (.excl b c)) rfl
      (.excl (e8_listed (r := "a") _ (by decide) (by simp [e8Facts])) no)
  · have notC : ¬ S.upper (viewers file) c bob :=
      not_upper_of_closed (e8_closed_over fun _ _ _ h => h.1)
        (by simp [Reading, c, Listed, e8Facts, viewers, alice, bob, carol, dave])
    exact out_of_excluded rfl
      (lower_of_holds (.excl (e8_listed (r := "b") _ (by decide) (by simp [e8Facts])) notC))

/-- E7: a parent named as a plain resource is followed too. -/
theorem e7_parent_named_as_resource :
    (doc [(parents file, .resource specs), (viewers specs, alice)]).In (viewers file) alice := by
  have none_ : ∀ n u, (n, u) ∈ [(parents file, Subject.resource specs), (viewers specs, alice)] →
      n.relation ≠ "banned" := by
    intro n u h
    simp at h
    rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [parents, viewers]
  exact in_of_holds rfl (.excl (.unionRight (.via (u := .resource specs) (p := specs)
    ⟨rfl, by simp [doc, parents, viewers]⟩ rfl rfl
    (.excl (.unionLeft (.unionLeft (.fact ⟨rfl, by simp [doc, viewers]⟩)))
      (nothing_banned none_)))) (nothing_banned none_))

/-- With `&`, a subject in both sides is in, and one in only one of them is
out. -/
theorem inter_takes_both :
    let S := e8 (.inter b c)
    S.In (viewers file) alice ∧ S.Out (viewers file) bob ∧ S.Out (viewers file) carol := by
  intro S
  have out : ∀ s, (∀ o, ¬ (Listed s ⟨o, "b"⟩ ∧ Listed s ⟨o, "c"⟩)) → S.Out (viewers file) s := by
    intro s one
    refine out_of_closed (T := Listed s) ?_ (by simp [Listed, viewers])
    intro m e hr h
    simp only [S, e8] at hr
    split at hr
    next =>
      cases hr
      exact (one m.object h).elim
    next rel =>
      cases hr
      rcases h with h | ⟨x, h, _⟩
      · exact ⟨rel, h.2⟩
      · have : (m, Subject.set x) ∈ e8Facts := h.2
        simp [e8Facts, alice, bob, carol, dave] at this
  refine ⟨?_, out bob ?_, out carol ?_⟩
  · exact in_of_holds (S := S) (e := .inter b c) rfl
      (.inter (e8_listed (r := "b") _ (by decide) (by simp [e8Facts]))
        (e8_listed (r := "c") _ (by decide) (by simp [e8Facts])))
  · intro o h
    simpa [Listed, e8Facts, alice, bob, carol, dave] using h.2.2
  · intro o h
    simpa [Listed, e8Facts, alice, bob, carol, dave] using h.1.2

def e10 : Facts :=
  [(viewers file, bob), (banned file, .set (members eng)), (members eng, bob)]

def retiredRules (n : Subjectset) : Option Rewrite :=
  if n.object.ns = "team" then none else rules n

/-- The document's rules after `team` retires `member`. A fact that refers to a
retired relation is orphaned. -/
def retired (F : Facts) : Snapshot :=
  ⟨retiredRules, fun n s => (n, s) ∈ F ∧ ∀ m, s = .set m → (retiredRules m).isSome⟩

/-- E10: retiring a relation the excluded side draws on leaves that set empty, so
it takes nothing away and bob becomes a member. -/
theorem e10_no_relation_on_the_excluded_side :
    (doc e10).Out (viewers file) bob ∧ (∀ s, ¬ (retired e10).In (members eng) s) ∧
      (retired e10).In (viewers file) bob := by
  refine ⟨?_, ?_, ?_⟩
  · exact out_of_excluded rfl (lower_of_holds (.computed (q := "banned") rfl
      (.nested (m := members eng) ⟨rfl, by simp [doc, e10, banned, viewers]⟩ rfl
        (.fact ⟨rfl, by simp [doc, e10]⟩))))
  · rintro s ⟨e, hr, _⟩
    cases hr
  · refine in_of_holds rfl (.excl (.unionLeft (.unionLeft
      (.fact ⟨rfl, by simp [retired, e10, bob]⟩))) fun up => ?_)
    change (retired e10).Holds (retired e10).lower (viewers file) (.computed "banned") bob at up
    cases up with
    | computed hr h =>
      cases hr
      cases h with
      | fact h =>
        have := h.2.1
        simp [e10, bob, viewers, members, banned] at this
      | nested h hr _ =>
        have := h.2.1
        simp [e10, viewers, members, banned] at this
        subst this
        cases hr

def viaRight (declared : Bool) : Snapshot :=
  ⟨fun n => if n.relation = "viewer" then some (.excl .this (.via "parent" "q"))
      else if n.relation = "q" ∧ declared = false then none else some .this,
    fun n s => (n, s) ∈
      [(viewers file, bob), (parents file, .resource specs), (⟨specs, "q"⟩, bob)]⟩

/-- E10: an excluded side with no live relation, `(parent, q)` where the
parent has no `q`, takes nothing away. -/
theorem e10_no_relation_through_a_parent :
    (viaRight true).Out (viewers file) bob ∧ (viaRight false).In (viewers file) bob := by
  constructor
  · exact out_of_excluded rfl (lower_of_holds (.via (u := .resource specs) (p := specs)
      ⟨rfl, by simp [viaRight, parents, viewers]⟩ rfl rfl (.fact ⟨rfl, by simp [viaRight]⟩)))
  · refine in_of_holds (e := .excl .this (.via "parent" "q")) rfl
      (.excl (.fact ⟨rfl, by simp [viaRight]⟩) fun up => ?_)
    change (viaRight false).Holds (viaRight false).lower (viewers file) (.via "parent" "q") bob at up
    cases up with
    | via h hp hr _ =>
      have := h.2
      simp [viaRight, viewers, parents, file, specs] at this
      subst this
      cases hp
      cases hr

def parted : Snapshot :=
  ⟨fun n => if n.relation = "viewer" then some (.excl .this right)
      else if n.relation = "member" then some (.union .this (.computed "part")) else some .this,
    fun n s => (n, s) ∈ [(viewers file, .set ⟨eng, "part"⟩), (banned file, .set (members eng)),
      (⟨eng, "part"⟩, alice)]⟩

/-- Not one of the document's numbered cases, though it follows from them: a
part of an excluded subjectset is still in as a subject, while everyone in that part
is out. -/
theorem part_of_excluded_subjectset_is_in :
    parted.In (viewers file) (.set ⟨eng, "part"⟩) ∧ parted.In ⟨eng, "part"⟩ alice ∧
      ∀ s, parted.In ⟨eng, "part"⟩ s → parted.Out (viewers file) s := by
  have inPart : parted.Holds parted.upper ⟨eng, "part"⟩ .this alice :=
    .fact ⟨rfl, by simp [parted]⟩
  refine ⟨?_, in_of_holds rfl inPart, fun s h => ?_⟩
  · refine in_of_holds (e := .excl .this right) rfl (.excl (.fact ⟨rfl, by simp [parted]⟩) ?_)
    refine not_upper_of_closed (T := fun m => m = viewers file) ?_
      (by simp [Reading, right, viewers])
    intro m e hr h
    refine Classical.byContradiction fun other => ?_
    simp only [parted] at hr
    split at hr
    next rel =>
      cases hr
      obtain ⟨h | ⟨x, h, _⟩, _⟩ := h <;>
      · have := h.2
        simp [parted, viewers, banned, members, eng, alice] at this
        rcases this with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp_all [viewers]
    next rel =>
      split at hr
      next member =>
        cases hr
        rcases h with (h | ⟨x, h, hx⟩) | h
        · have := h.2
          simp [parted, viewers, banned, members, alice] at this
          rcases this with ⟨rfl, _⟩ | ⟨_, k⟩
          · exact rel rfl
        · have := h.2
          simp [parted, viewers, banned, members, alice] at this
          rcases this with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact rel rfl
          · simp at member
        · simp [Reading, viewers] at h
      next member =>
        cases hr
        rcases h with h | ⟨x, h, hx⟩
        · have := h.2
          simp [parted, viewers, banned, members, alice] at this
          rcases this with ⟨rfl, _⟩ | ⟨_, k⟩
          · exact rel rfl
        · subst hx
          have := h.2
          simp [parted, viewers, banned, members, alice] at this
  · obtain ⟨e, hr, h⟩ := h
    cases hr
    have only : s = alice := by
      rcases (parted.lower_iff _ _ _).1 h with h | ⟨x, h, _⟩
      · have := h.2
        simp [parted, viewers, banned, members, eng] at this
        exact this
      · have := h.2
        simp [parted, viewers, banned, members, eng, alice] at this
    subst only
    exact out_of_excluded rfl (lower_of_holds (.computed (q := "banned") rfl
      (.nested (m := members eng) ⟨rfl, by simp [parted, banned, viewers]⟩ rfl
        (.unionRight (.computed (q := "part") rfl inPart)))))

def omitting : Snapshot :=
  ⟨fun n => if n.relation = "parent" then some (.excl .this (.computed "omitted"))
      else if n.object.ns = "file" ∧ n.relation = "viewer" then some (.via "parent" "viewer")
      else some .this,
    fun n s => (n, s) ∈ [(parents file, .resource specs), (⟨file, "omitted"⟩, .resource specs),
      (viewers specs, alice)]⟩

/-- Not one of the document's numbered cases, though it follows from them:
`(parent, viewer)` follows the facts under `parent` even when `parent`'s own
rewrite excludes what they name. -/
theorem parent_fact_followed_though_excluded :
    omitting.Out (parents file) (.resource specs) ∧ omitting.In (viewers file) alice := by
  constructor
  · exact out_of_excluded rfl (lower_of_holds (.computed (q := "omitted") rfl
      (.fact ⟨rfl, by simp [omitting, parents]⟩)))
  · exact in_of_holds (e := .via "parent" "viewer") rfl
      (.via (u := .resource specs) (p := specs) ⟨rfl, by simp [omitting, parents, viewers]⟩ rfl rfl
        (.fact ⟨rfl, by simp [omitting, viewers]⟩))

def ring : Facts := [(members ga, .set (members gb)), (members gb, .set (members ga))]

/-- E12: no identity is in either subjectset of a ring, and each one
is in its own closure, the facts leading back to it. -/
theorem e12_empty_ring (name : String) :
    (doc ring).Out (members ga) (.identity name) ∧
      (doc ring).Out (members gb) (.identity name) ∧
      (doc ring).In (members ga) (.set (members ga)) ∧
      (doc ring).In (members gb) (.set (members gb)) := by
  have none_ : ∀ n, (doc ring).Out n (.identity name) := by
    intro n
    refine out_of_closed (T := fun _ => False) (closed ?_ ?_) id
    · intro n u h _ hu
      simp [ring] at h
      rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp at hu
    · intro o h _
      rcases h with ⟨u, h, _⟩ | h | ⟨u, p, h, _⟩
      · simp [ring, viewers, members] at h
      · exact h
      · simp [ring, parents, members] at h
  exact ⟨none_ _, none_ _,
    in_of_holds rfl (.nested (m := members gb) ⟨rfl, by simp [doc, ring]⟩ rfl
      (.fact ⟨rfl, by simp [doc, ring]⟩)),
    in_of_holds rfl (.nested (m := members ga) ⟨rfl, by simp [doc, ring]⟩ rfl
      (.fact ⟨rfl, by simp [doc, ring]⟩))⟩

/-- E12: once one subjectset of the ring holds alice, both do. -/
theorem e12_ring_with_a_member :
    let S := doc ((members gb, alice) :: ring)
    S.In (members ga) alice ∧ S.In (members gb) alice := by
  intro S
  have inB : (members gb, alice) ∈ (members gb, alice) :: ring := by simp
  exact ⟨in_of_holds rfl (.nested (m := members gb) ⟨rfl, by simp [S, doc, ring]⟩ rfl
    (.fact ⟨rfl, inB⟩)), in_of_holds rfl (.fact ⟨rfl, inB⟩)⟩

/-- With no `viewer` subjectset among the subjects, the document's rules are
stratified, `viewer` above everything else. -/
theorem stratified {F : Facts} (h : ∀ n m, (n, .set m) ∈ F → m.relation ≠ "viewer") :
    (doc F).Stratifies (fun n => if n.relation = "viewer" then 1 else 0) := by
  intro n e m hr
  rcases rules_cases hr with rfl | ⟨rel, rfl⟩
  · refine ⟨fun d => ?_, fun d => d.elim⟩
    simp [h n m d.2]
  · refine ⟨fun _ => ?_, fun d => ?_⟩
    · simp only [rel, ↓reduceIte]
      split <;> omega
    · rcases d with ((d | d) | d) | d
      · exact d.elim
      · exact d.elim
      · exact d.elim
      · cases d
        simp [rel]

def e14 : Facts := (banned file, .set (members ga)) :: (viewers file, alice) :: ring

/-- E14: a ring on the excluded side is defined, holds no identity and so
excludes none. -/
theorem e14_ring_on_the_excluded_side :
    (∀ s, ¬ (doc e14).Contradictory (members ga) s) ∧
      (∀ s, ¬ (doc e14).Contradictory (members gb) s) ∧
      (∀ name, (doc e14).Out (members ga) (.identity name)) ∧
      (∀ name, (doc e14).Out (banned file) (.identity name)) ∧
      (doc e14).In (viewers file) alice := by
  have closed_ : ∀ name, ∀ m e, (doc e14).rule m = some e →
      (doc e14).Reading (.identity name) (fun m => m = viewers file) (doc e14).lower m e →
      m = viewers file := by
    intro name
    refine closed ?_ ?_
    · intro n u h hr hu
      simp [e14, ring] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [members, viewers, file, ga] at hu
      · cases hr
      · simp [members, viewers, file, gb] at hu
      · simp [members, viewers, file, ga] at hu
    · intro o h _
      rcases h with ⟨u, h, _⟩ | h | ⟨u, p, h, _⟩
      · simp [e14, ring, viewers, members, banned] at h
        simp [viewers, h.1]
      · simp [owners, viewers] at h
      · simp [e14, ring, parents, viewers, members, banned] at h
  have settled : ∀ n s, ¬ (doc e14).Contradictory n s := by
    refine (doc e14).settled_of_stratified (stratified fun n m h => ?_)
    simp [e14, ring, alice] at h
    rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [members]
  refine ⟨settled _, settled _, fun name => ?_, fun name => ?_, ?_⟩
  · exact out_of_closed (closed_ name) (by simp [members, viewers, file, ga])
  · exact out_of_closed (closed_ name) (by simp [banned, viewers])
  · refine in_of_holds rfl (.excl (.unionLeft (.unionLeft (.fact ⟨rfl, by simp [doc, e14]⟩)))
      (not_upper_of_closed (closed_ "alice") ?_))
    simp [Reading, right, viewers]

/-- A value that holds `s` exactly when the guess doesn't is left between the
bounds. -/
theorem bounds_of_flips {S : Snapshot} {n : Subjectset} {e : Rewrite} {s : Subject}
    (flips : ∀ X, S.gamma X n e s ↔ ¬ X n e s) : S.upper n e s ∧ ¬ S.lower n e s := by
  have low : ¬ S.lower n e s := fun h => (flips _).1 (S.lower_le_upper _ _ _ h) h
  exact ⟨(flips _).2 low, low⟩

def e15 : Facts := [(viewers file, alice), (banned file, .set (viewers file))]

/-- Under E15's facts alice is in the excluded side exactly when she isn't in it:
given a guess that leaves her out, the excluded side holds her. -/
theorem e15_right_of_not {X : Guess} (h : ¬ X (viewers file) right alice) :
    (doc e15).Holds X (viewers file) right alice :=
  .computed (q := "banned") rfl
    (.nested (m := viewers file) ⟨rfl, by simp [doc, e15, banned, viewers]⟩ rfl
      (.excl (.unionLeft (.unionLeft (.fact ⟨rfl, by simp [doc, e15]⟩))) h))

theorem e15_not_of_right {X : Guess} (h : (doc e15).Holds X (viewers file) right alice) :
    ¬ X (viewers file) right alice := by
  have := (doc e15).holds_reading (s := alice)
    (T := fun m => (m = viewers file ∨ m = banned file) ∧ ¬ X (viewers file) right alice)
    (closed (F := e15) ?_ ?_) h
  · exact this.2
  · intro n u h hr hu
    simp [e15] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases hr
    · rcases hu with hu | ⟨m, hm, _, no⟩
      · simp [alice] at hu
      · exact ⟨.inr rfl, no⟩
  · intro o h no
    rcases h with ⟨u, h, _⟩ | ⟨h, _⟩ | ⟨u, p, h, _⟩
    · simp [e15, viewers, banned] at h
      have : viewers o = viewers file := by simp [viewers, h.1]
      exact ⟨.inl this, this ▸ no⟩
    · simp [owners, viewers, banned] at h
    · simp [e15, parents, viewers, banned] at h

theorem e15_bounds :
    (doc e15).upper (viewers file) right alice ∧
      ¬ (doc e15).lower (viewers file) right alice :=
  bounds_of_flips fun _ => ⟨e15_not_of_right, e15_right_of_not⟩

/-- E15: a cycle through an exclusion leaves alice contradictory in `viewer`
and in `banned`. -/
theorem e15_contradictory :
    (doc e15).Contradictory (viewers file) alice ∧
      (doc e15).Contradictory (banned file) alice := by
  obtain ⟨up, low⟩ := e15_bounds
  have inViewers : (doc e15).Holds (doc e15).lower (viewers file) viewer alice :=
    .excl (.unionLeft (.unionLeft (.fact ⟨rfl, by simp [doc, e15]⟩))) low
  refine ⟨⟨⟨viewer, rfl, inViewers⟩, ?_⟩, ⟨⟨.this, rfl, ?_⟩, ?_⟩⟩
  · rintro ⟨e, hr, h⟩
    cases hr
    rw [← (doc e15).gamma_upper] at h
    cases h with
    | excl _ no => exact no up
  · exact .nested (m := viewers file) ⟨rfl, by simp [doc, e15, banned, viewers]⟩ rfl inViewers
  · rintro ⟨e, hr, h⟩
    cases hr
    rw [← (doc e15).gamma_upper] at h
    exact e15_not_of_right (.computed (q := "banned") rfl h) up

/-- E15: no set satisfies the table. -/
theorem e15_no_solution : ¬ ∃ T, (doc e15).Solves T := by
  rintro ⟨T, solves⟩
  have inBanned : T (banned file) alice ↔ T (viewers file) alice := by
    rw [solves]
    constructor
    · rintro ⟨e, hr, h⟩
      cases hr
      rcases h with h | ⟨m, h, hm⟩
      · have := h.2
        simp [doc, e15, alice, banned, viewers] at this
      · have := h.2
        simp [doc, e15, banned, viewers] at this
        subst this
        exact hm
    · intro h
      exact ⟨.this, rfl, .inr ⟨viewers file, ⟨rfl, by simp [doc, e15, banned, viewers]⟩, h⟩⟩
  have inViewers : T (viewers file) alice ↔ ¬ T (banned file) alice := by
    rw [solves (viewers file)]
    constructor
    · rintro ⟨e, hr, h⟩
      cases hr
      exact h.2
    · intro h
      exact ⟨viewer, rfl, .inl (.inl (.inl ⟨rfl, by simp [doc, e15]⟩)), h⟩
  have never : ¬ T (viewers file) alice := fun h => inViewers.1 h (inBanned.2 h)
  exact never (inViewers.2 fun h => never (inBanned.1 h))

/-- E15: Check gives an error for either, and with no failed read it says not to
retry. -/
theorem e15_gets_error {calls : Call → Prop} (g1 : Sound calls)
    (g2 : Complete calls) (g14 : SaysWhenToRetry calls) {c : Call} (hc : calls c)
    (facts : c.reads = doc e15)
    (set : c.question.set = viewers file ∨ c.question.set = banned file)
    (subject : c.question.subject = alice) :
    ∃ retry, c.result = .error retry ∧
      (¬ c.failedRead → c.recorded → c.Accepts → retry = false) := by
  suffices ∃ retry, c.result = .error retry by
    obtain ⟨retry, h⟩ := this
    exact ⟨retry, h, fun reads recorded accepts =>
      lasting_error_says_no_retry g14 hc reads accepts.not_ahead recorded h⟩
  refine contradictory_gets_error g1 g2 hc ?_
  rw [facts, subject]
  rcases set with set | set <;> rw [set]
  · exact e15_contradictory.1
  · exact e15_contradictory.2

/-- E16: under E15's facts, bob is out of `viewer` and the cycle doesn't touch
him. -/
theorem e16_another_subject :
    (doc e15).Out (viewers file) bob ∧ ¬ (doc e15).Contradictory (viewers file) bob := by
  have out : (doc e15).Out (viewers file) bob := by
    refine out_of_closed (T := fun _ => False) (closed ?_ ?_) id
    · intro n u h hr hu
      simp [e15] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · cases hr
      · simp [bob] at hu
    · intro o h _
      rcases h with ⟨u, h, hu⟩ | h | ⟨u, p, h, _⟩
      · simp [e15, viewers, banned] at h
        rcases h with ⟨_, rfl⟩
        simp [alice, bob] at hu
      · exact h
      · simp [e15, parents, viewers, banned] at h
  exact ⟨out, fun h => out h.1⟩

/-- E16: so Check, when nothing fails, answers not member. -/
theorem e16_answered {calls : Call → Prop} (meets : Meets calls)
    {c : Call} (hc : calls c) (clear : c.clear) {R : Nat} (at_ : c.revision = some R)
    (accepts : c.question.Accepts R)
    (facts : c.reads = doc e15) (set : c.question.set = viewers file)
    (subject : c.question.subject = bob) : c.result = .notMember R :=
  answers_not_member meets.sound meets.decides hc clear at_ accepts
    (by rw [facts, set, subject]; exact e16_another_subject.1)

def e26 : Facts := (banned file, alice) :: e15

/-- E26: a fact puts alice on the excluded side outright, which settles the cycle:
she is out of `viewer` and in `banned`. -/
theorem e26_fact_settles_the_cycle :
    (doc e26).Out (viewers file) alice ∧ (doc e26).In (banned file) alice := by
  have inBanned : (doc e26).Holds (doc e26).upper (banned file) .this alice :=
    .fact ⟨rfl, by simp [doc, e26]⟩
  exact ⟨out_of_excluded rfl (lower_of_holds (.computed (q := "banned") rfl inBanned)),
    in_of_holds rfl inBanned⟩

/-- E26: so Check, when nothing fails, answers both. -/
theorem e26_answered {calls : Call → Prop} (meets : Meets calls)
    {c : Call} (hc : calls c) (clear : c.clear) {R : Nat} (at_ : c.revision = some R)
    (accepts : c.question.Accepts R)
    (facts : c.reads = doc e26) (subject : c.question.subject = alice) :
    (c.question.set = viewers file → c.result = .notMember R) ∧
      (c.question.set = banned file → c.result = .member R) :=
  ⟨fun set => answers_not_member meets.sound meets.decides hc clear at_ accepts
      (by rw [facts, set, subject]; exact e26_fact_settles_the_cycle.1),
    fun set => answers_member meets.complete meets.decides hc clear at_ accepts
      (by rw [facts, set, subject]; exact e26_fact_settles_the_cycle.2)⟩

end SungmaCheck.Cases
