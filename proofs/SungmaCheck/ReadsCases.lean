import SungmaCheck.Cases

/-!
# Edge cases with failures

The cases of `docs/check-assume-guarantee.md` where something fails.
-/

namespace SungmaCheck.Cases

open Snapshot Guarantees Reads

def editors (o : Resource) : Subjectset := ⟨o, "editor"⟩

/-- `viewer` is `body`, and every other relation is `this`. -/
def flatRules (body : Rewrite) (n : Subjectset) : Option Rewrite :=
  some (if n.relation = "viewer" then body else .this)

def flat (body : Rewrite) (F : Facts) : Snapshot := ⟨flatRules body, fun n s => (n, s) ∈ F⟩

/-- The reads of `flat body F` when those of every `lost` subjectset's facts
fail. -/
def failing (body : Rewrite) (lost : String) (F : Facts) : Reads where
  rule n := some (flatRules body n)
  facts n := if n.relation = lost then none else some fun s => (n, s) ∈ F

/-- Whatever the lost reads would have returned, `G`, completes the rest. -/
theorem failing_completed {body : Rewrite} {lost : String} {F G : Facts}
    (only : ∀ x ∈ G, x.1.relation = lost) : (flat body (G ++ F)).Completes (failing body lost F) := by
  refine ⟨fun _ _ h => Option.some.inj h, fun n f h s => ?_, fun _ _ _ no => nomatch no⟩
  simp only [failing] at h
  split at h
  next => cases h
  next other =>
    cases h
    have same : (n, s) ∈ G ++ F ↔ (n, s) ∈ F :=
      List.mem_append.trans (or_iff_right fun h => other (only _ h))
    exact ⟨same.1, fun k _ => same.2 k⟩

def editorOrOwner : Rewrite := .union (.computed "editor") (.computed "owner")
def editorAndOwner : Rewrite := .inter (.computed "editor") (.computed "owner")
def editorNotBanned : Rewrite := .excl (.computed "editor") right

def e23 : Facts := [(owners file, alice), (banned file, alice)]

/-- E23: a failed read of `editor` doesn't matter when the other side of a `|`,
`&` or `!` settles the whole. -/
theorem e23_failed_read_that_does_not_matter :
    (failing editorOrOwner "editor" e23).DecidedIn (viewers file) alice ∧
      (failing editorAndOwner "editor" e23).DecidedOut (viewers file) bob ∧
      (failing editorNotBanned "editor" e23).DecidedOut (viewers file) alice := by
  refine ⟨⟨editorOrOwner, rfl, ?_⟩, ?_, ?_⟩
  · rw [← low_upper]
    exact .unionRight (.computed (q := "owner") rfl
      (.fact ⟨rfl, _, rfl, by simp [e23, owners, viewers], id⟩))
  · rintro (h | ⟨e, hr, up⟩)
    · cases h
    cases hr
    change (failing editorAndOwner "editor" e23).HighHolds _ (viewers file) editorAndOwner bob at up
    cases up with
    | inter _ owner =>
      cases owner with
      | computedUnknown h => cases h
      | computed hr h =>
        cases hr
        cases h with
        | fact h =>
          have := h.2 _ rfl
          simp [e23, viewers, owners, banned, alice, bob] at this
        | nested h | nestedUnknown h =>
          have := h.2 _ rfl
          simp [e23, viewers, owners, banned, alice] at this
  · rintro (h | ⟨e, hr, up⟩)
    · cases h
    cases hr
    refine not_upper_excl _ ?_ up
    rw [← low_upper]
    exact .computed (q := "banned") rfl
      (.fact ⟨rfl, _, rfl, by simp [e23, banned, viewers], id⟩)

/-- E23: so Check answers. -/
theorem e23_answered {calls : Call → Prop} (meets : Meets calls) {c : Call} (hc : calls c)
    {R : Nat} (at_ : c.revision = some R)
    (accepts : c.question.Accepts R) (limit : ¬ c.limited) (recorded : c.recorded)
    (set : c.question.set = viewers file) :
    (c.got = failing editorOrOwner "editor" e23 → c.question.subject = alice →
      c.result = .member R) ∧
    (c.got = failing editorAndOwner "editor" e23 → c.question.subject = bob →
      c.result = .notMember R) ∧
    (c.got = failing editorNotBanned "editor" e23 → c.question.subject = alice →
      c.result = .notMember R) := by
  obtain ⟨union, inter, excl⟩ := e23_failed_read_that_does_not_matter
  refine ⟨fun got subject =>
      decided_in_answers_member meets.complete meets.decides hc at_ accepts limit recorded ?_,
    fun got subject =>
      decided_out_answers_not_member meets.sound meets.decides hc at_ accepts limit recorded ?_,
    fun got subject =>
      decided_out_answers_not_member meets.sound meets.decides hc at_ accepts limit recorded ?_⟩ <;>
  rw [got, set, subject] <;> assumption

def ownerNotBanned : Rewrite := .excl (.computed "owner") right

def e24 : Facts := [(owners file, alice)]

/-- E24: the reads don't decide alice when the excluded side can't be read. -/
theorem e24_failed_read_that_does :
    ∃ S T : Snapshot, S.Completes (failing ownerNotBanned "banned" e24) ∧
      T.Completes (failing ownerNotBanned "banned" e24) ∧
      S.In (viewers file) alice ∧ T.Out (viewers file) alice ∧
      ¬ (failing ownerNotBanned "banned" e24).Decides (viewers file) alice := by
  have open_ : (flat ownerNotBanned e24).Completes (failing ownerNotBanned "banned" e24) :=
    failing_completed (G := []) (by simp)
  have shut : (flat ownerNotBanned ((banned file, alice) :: e24)).Completes
      (failing ownerNotBanned "banned" e24) :=
    failing_completed (G := [(banned file, alice)]) (by simp [banned])
  have isIn : (flat ownerNotBanned e24).In (viewers file) alice := by
    refine in_of_holds (e := ownerNotBanned) rfl
      (.excl (.computed (q := "owner") rfl (.fact ⟨rfl, by simp [flat, e24, owners, viewers]⟩))
        fun up => ?_)
    change (flat ownerNotBanned e24).Holds (flat ownerNotBanned e24).lower (viewers file)
      right alice at up
    cases up with
    | computed hr h =>
      cases hr
      cases h with
      | fact h | nested h =>
        have := h.2
        simp [flat, e24, viewers, owners] at this
  have isOut : (flat ownerNotBanned ((banned file, alice) :: e24)).Out (viewers file) alice :=
    out_of_excluded rfl (lower_of_holds (.computed (q := "banned") rfl
      (.fact ⟨rfl, by simp [flat, banned, viewers]⟩)))
  exact ⟨_, _, open_, shut, isIn, isOut, not_decides open_ shut isIn isOut⟩

/-- E24: so Check gives an error, not not member, and it says to retry. -/
theorem e24_gets_error {calls : Call → Prop} (g6 : NoGuesses calls) (g14 : SaysWhenToRetry calls)
    {c : Call} (hc : calls c) (failed : c.failedRead)
    (got : c.got = failing ownerNotBanned "banned" e24) (set : c.question.set = viewers file)
    (subject : c.question.subject = alice) : c.result = .error true := by
  obtain ⟨S, T, hS, hT, isIn, isOut, _⟩ := e24_failed_read_that_does
  rw [← got] at hS hT
  rw [← set, ← subject] at isIn isOut
  obtain ⟨retry, h⟩ := differing_completions_get_error g6 hc hS hT isIn isOut
  rw [h, (g14 c hc retry h).2 (.inl failed)]

/-- `viewer` is `this ! (parent, q)`, no resource has a `q`, and the read of the
`parent` facts fails. -/
def noSuchParent : Reads where
  rule n := some (if n.relation = "viewer" then some (.excl .this (.via "parent" "q"))
      else if n.relation = "q" then none else some .this)
  facts n := if n.relation = "parent" then none
      else some fun s => (n, s) ∈ [(viewers file, alice)]

/-- E35: her own fact, which was read, is her grounds in every completion. -/
theorem e35_grounds :
    noSuchParent.Cites (viewers file) alice [(viewers file, alice)] := by
  refine ⟨by simp [Returned, least, noSuchParent, viewers], fun S c => ?_⟩
  have rule : S.rule (viewers file) = some (.excl .this (.via "parent" "q")) := c.rule _ _ rfl
  have facts : S.facts (viewers file) = fun s => (viewers file, s) ∈ [(viewers file, alice)] :=
    c.facts_eq rfl fun _ => id
  have named : (S.rule (viewers file)).isSome := by rw [rule]; rfl
  refine ⟨?_, _, rule, .excl (.fact ⟨named, List.mem_singleton_self _⟩) fun up => ?_⟩
  · simp [Counted, rule, facts]
  change S.Holds S.lower (viewers file) (.via "parent" "q") alice at up
  cases up with
  | @via _ _ _ _ p _ _ _ _ hr =>
    have none_ : S.rule ⟨p, "q"⟩ = none := c.rule _ _ rfl
    cases none_.symm.trans hr

/-- E35: alice is a member whatever the failed read would have returned, and the
reads still don't decide her. -/
theorem e35_in_every_completion_but_undecided :
    (∀ S : Snapshot, S.Completes noSuchParent → S.In (viewers file) alice) ∧
      ¬ noSuchParent.Decides (viewers file) alice := by
  constructor
  · exact fun S c => (e35_grounds.2 S c).isIn
  · rintro (⟨e, hr, h⟩ | out)
    · cases hr
      rw [← low_upper] at h
      change noSuchParent.least.Holds _ (viewers file) (.excl .this (.via "parent" "q")) alice at h
      cases h with
      | excl _ no => exact no (.viaUnknownFacts (by simp [noSuchParent, viewers]) rfl)
    · refine out (.inr ⟨_, rfl, .excl (.fact ⟨by simp [noSuchParent, viewers], fun f h => by
        cases h
        simp⟩) fun h => ?_⟩)
      rw [← low_upper] at h
      change noSuchParent.least.Holds _ (viewers file) (.via "parent" "q") alice at h
      cases h with
      | via h =>
        obtain ⟨_, _, h, _⟩ := h
        cases h

/-- E35: so with nothing else wrong, Check may answer member, citing grounds, or
give an error that says to retry, and nothing else. -/
theorem e35_member_or_retry {c : Call} (failed : c.failedRead) (got : c.got = noSuchParent)
    (set : c.question.set = viewers file) (subject : c.question.subject = alice)
    {R : Nat} (at_ : c.revision = some R)
    (accepts : c.question.Accepts R) (limit : ¬ c.limited) (recorded : c.recorded) :
    Meets (· = c) ↔ c.result = .member R ∧ c.Cites ∨ c.result = .error true := by
  obtain ⟨isIn, undecided⟩ := e35_in_every_completion_but_undecided
  rw [← got, ← set, ← subject] at isIn undecided
  exact member_or_retry isIn undecided failed at_ accepts limit recorded

def editorOrOwnerNotEditor : Rewrite :=
  .union (.computed "editor") (.excl (.computed "owner") (.computed "editor"))

def e36 : Facts := (editors file, .set (viewers file)) :: e24

/-- E36: when the lost fact is `file:x#editor@file:x#viewer`, alice is
contradictory. -/
theorem e36_contradictory :
    (flat editorOrOwnerNotEditor e36).Contradictory (viewers file) alice := by
  let S := flat editorOrOwnerNotEditor e36
  have owner : ∀ X, S.Holds X (viewers file) (.computed "owner") alice := fun X =>
    .computed (q := "owner") rfl (.fact ⟨rfl, by simp [S, flat, e36, e24, owners, viewers]⟩)
  have flips : ∀ X, S.gamma X (viewers file) (.computed "editor") alice ↔
      ¬ X (viewers file) (.computed "editor") alice := by
    refine fun X => ⟨fun h x => ?_, fun no => .computed (q := "editor") rfl
      (.nested (m := viewers file) ⟨rfl, by simp [S, flat, e36, editors, viewers]⟩ rfl
        (.unionRight (.excl (owner X) no)))⟩
    have := S.holds_reading (T := (· = owners file)) ?_ h
    · simp [Reading, viewers, owners] at this
    · intro m e hr h
      simp only [S, flat, flatRules] at hr
      split at hr <;> cases hr
      next rel =>
        obtain ⟨o, r⟩ := m
        cases rel
        rcases h with h | ⟨h, no⟩
        · simp [Reading, owners] at h
        · cases h
          exact (no x).elim
      next =>
        rcases h with ⟨_, h⟩ | ⟨m, ⟨_, h⟩, rfl⟩
        · simpa [S, flat, e36, e24, alice] using h
        · simp [S, flat, e36, e24, alice, owners, viewers] at h
  obtain ⟨up, low⟩ := bounds_of_flips flips
  refine ⟨⟨_, rfl, .unionLeft up⟩, ?_⟩
  rintro ⟨e, hr, h⟩
  cases hr
  rw [← S.gamma_upper] at h low
  cases h with
  | unionLeft h => exact low h
  | unionRight h =>
    cases h with
    | excl _ no => exact no up

/-- E36: so Check gives an error, and it says to retry. -/
theorem e36_gets_error {calls : Call → Prop} (g6 : NoGuesses calls) (g14 : SaysWhenToRetry calls)
    {c : Call} (hc : calls c) (failed : c.failedRead)
    (got : c.got = failing editorOrOwnerNotEditor "editor" e24)
    (set : c.question.set = viewers file) (subject : c.question.subject = alice) :
    c.result = .error true := by
  have completes : (flat editorOrOwnerNotEditor e36).Completes c.got :=
    got ▸ failing_completed (G := [(editors file, .set (viewers file))]) (by simp [editors])
  obtain ⟨retry, h⟩ := contradictory_completion_gets_error g6 hc completes
    (by rw [set, subject]; exact e36_contradictory)
  rw [h, (g14 c hc retry h).2 (.inl failed)]

def eitherWay : Rewrite :=
  .union (.excl (.computed "editor") (.via "parent" "q"))
    (.inter (.computed "owner") (.via "parent" "q"))

def e38 : Facts := [(editors file, alice), (owners file, alice), (⟨specs, "q"⟩, alice)]

/-- What the lost read would have returned is `file:x#parent@folder:specs#...`. -/
def e38Led : Facts := (parents file, .resource specs) :: e38

theorem e38Led_completes : (flat eitherWay e38Led).Completes (failing eitherWay "parent" e38) :=
  failing_completed (G := [(parents file, .resource specs)]) (by simp [parents])

/-- E38: alice is a member whatever the failed read would have returned. -/
theorem e38_in_every_completion (S : Snapshot) (c : S.Completes (failing eitherWay "parent" e38)) :
    S.In (viewers file) alice := by
  have rule : ∀ n, S.rule n = flatRules eitherWay n := fun _ => c.rule _ _ rfl
  have facts : ∀ n, n.relation ≠ "parent" → S.facts n = fun s => (n, s) ∈ e38 :=
    fun _ h => c.facts_eq (ite_eq_right h) fun _ => id
  have direct : ∀ X q, ⟨file, q⟩ ∈ [editors file, owners file] →
      S.Holds X (viewers file) (.computed q) alice := by
    intro X q h
    simp [editors, owners] at h
    rcases h with rfl | rfl <;>
      refine .computed (rule _) (.fact ⟨(congrArg Option.isSome (rule _) :), ?_⟩) <;>
      rw [facts _ (by simp)] <;> simp [e38, editors, owners, viewers]
  refine in_of_holds (e := eitherWay) (rule _) ?_
  by_cases h : S.upper (viewers file) (.via "parent" "q") alice
  · refine .unionRight (.inter (direct _ _ (by simp [owners])) ?_)
    have meet : ∀ m, S.DependsOn (viewers file) (.via "parent" "q") m →
        S.Upper m alice → S.In m alice := by
      rintro m ⟨_, p, _, _, rfl⟩ ⟨e, hr, up⟩
      have this_ : S.rule ⟨p, "q"⟩ = some .this := rule _
      cases hr.symm.trans this_
      rcases (S.upper_iff _ _ _).1 up with counted | ⟨_, set, _⟩
      · exact in_of_holds hr (.fact counted)
      · have := set.2
        rw [facts _ (by simp)] at this
        simp [e38, editors, owners, alice] at this
    have low := S.upper_le_lower_of_dependencies meet h
    rw [← S.gamma_upper] at low
    exact low
  · exact .unionLeft (.excl (direct _ _ (by simp [editors])) h)

/-- E38: when the lost read would have returned that fact, no facts the reads
returned are grounds. -/
theorem e38_no_grounds_returned (g : Facts)
    (returned : ∀ f ∈ g, (failing eitherWay "parent" e38).Returned f.1 f.2) :
    ¬ (flat eitherWay e38Led).Grounds (viewers file) alice g := by
  intro grounds
  obtain ⟨e, hr, h⟩ := grounds.holds
  cases hr
  have led : (flat eitherWay e38Led).upper (viewers file) (.via "parent" "q") alice :=
    lower_le_upper _ _ _ _ (lower_of_holds (.via (u := .resource specs) (p := specs)
      ⟨rfl, List.mem_cons_self⟩ rfl rfl (.fact ⟨rfl, by simp [flat, e38Led, e38]⟩)))
  change ((flat eitherWay e38Led).restrict g).Holds _ (viewers file) eitherWay alice at h
  cases h with
  | unionLeft h => cases h with | excl _ no => exact no led
  | unionRight h =>
    cases h with
    | inter _ h =>
      cases h with
      | via h =>
        obtain ⟨f, read, mem⟩ := returned _ h.2
        simp only [failing] at read
        split at read
        next => cases read
        next other => exact other trivial

/-- E38: so no facts the reads returned are grounds in every completion, and Check
gives an error that says to retry. -/
theorem e38_gets_error {calls : Call → Prop} (g2 : Complete calls) (g3 : Grounded calls)
    (g14 : SaysWhenToRetry calls) {c : Call} (hc : calls c) (failed : c.failedRead)
    (got : c.got = failing eitherWay "parent" e38) (set : c.question.set = viewers file)
    (subject : c.question.subject = alice) : c.result = .error true := by
  obtain ⟨retry, h⟩ := ungrounded_gets_error g2 g3 hc
    (by rw [set, subject]; exact e38_in_every_completion _ (got ▸ c.completes))
    (by
      rw [set, subject, got]
      exact fun ⟨g, returned, all⟩ =>
        e38_no_grounds_returned g returned (all _ e38Led_completes))
  rw [h, (g14 c hc retry h).2 (.inl failed)]

/-- `file:x#viewer@team:eng#member` taken as counting, with the read of `member`
unknown. -/
def countedUnread : Reads where
  rule n := if n = members eng then none else flatRules .this n
  facts n := some fun s => (n, s) ∈ [(viewers file, .set (members eng))]

/-- No call has read that, so none answers member on it. -/
theorem counted_unread_is_no_call (c : Call) : c.got ≠ countedUnread := fun got =>
  (got ▸ c.judged) (viewers file) _ (.set (members eng)) rfl (List.mem_singleton_self _)
    (.inr ⟨_, rfl, rfl⟩)

/-- E15: under its facts, with nothing unknown, the reads don't decide alice. -/
theorem e15_undecided : ¬ (Reads.of (doc e15)).Decides (viewers file) alice :=
  fun h => ((doc e15).decides_of _ _).1 h e15_contradictory.1

/-- E20: a floor ahead of the latest the store reports gets an error that says to
retry, never a verdict at an older revision. -/
theorem e20_says_retry {calls : Call → Prop} (meets : Meets calls) {c : Call} (hc : calls c)
    {z R : Nat} (floor : c.question.floor = some z) (at_ : c.revision = some R) (behind : R < z) :
    c.result = .error true :=
  token_ahead_says_retry meets.latest meets.saysWhenToRetry hc
    ⟨R, at_, fun accepts => Nat.not_le_of_lt behind (accepts z floor)⟩

/-- E25: a limit passed gets an error, and with no failed read one that says not
to retry. -/
theorem e25_limit_passed {calls : Call → Prop} (meets : Meets calls) {c : Call} (hc : calls c)
    (limited : c.limited) : ∃ retry, c.result = .error retry ∧
      (¬ c.failedRead → c.Accepts → c.recorded → retry = false) := by
  obtain ⟨retry, h⟩ := limit_gets_error meets.noGuesses hc limited
  exact ⟨retry, h, fun reads accepts recorded =>
    lasting_error_says_no_retry meets.saysWhenToRetry hc reads accepts.not_ahead recorded h⟩

/-- E25: when the same question over the same reads gives a verdict twice, in
whatever order each was evaluated, the verdict is the same one. -/
theorem e25_same_verdict {calls : Call → Prop} (meets : Meets calls) {c₁ c₂ : Call}
    (h₁ : calls c₁) (h₂ : calls c₂) (question : c₁.question = c₂.question)
    (reads : c₁.reads = c₂.reads) {R : Nat} (a₁ : c₁.result.AnswersAt R)
    (a₂ : c₂.result.AnswersAt R) : c₁.result = c₂.result := by
  have one : OneView (fun c => c = c₁ ∨ c = c₂) fun _ => c₂.reads := by
    rintro c (rfl | rfl) _ _
    · exact reads
    · rfl
  refine repeatable one (fun c h => meets.sound c ?_) (fun c h => meets.complete c ?_)
    (fun c h => meets.latest c ?_) (.inl rfl) (.inr rfl) (by rw [question]) (by rw [question])
    a₁ a₂
  all_goals rcases h with rfl | rfl <;> assumption

/-- E27: with the event store down, the caller gets an error that says to
retry. -/
theorem e27_event_store_down {calls : Call → Prop} (meets : Meets calls) {c : Call}
    (hc : calls c) (down : ¬ c.recorded) : c.result = .error true :=
  unrecorded_says_retry meets.noGuesses meets.saysWhenToRetry hc down

end SungmaCheck.Cases
