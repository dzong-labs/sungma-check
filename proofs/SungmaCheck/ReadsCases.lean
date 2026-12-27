import SungmaCheck.Cases

/-!
# Edge cases with failures

The cases of `docs/assume-guarantee.md` where something fails.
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
def failing (body : Rewrite) (lost : String) (F : Facts) : Reads :=
  ⟨fun n => some (flatRules body n),
    fun n => if n.relation = lost then none else some fun s => (n, s) ∈ F⟩

/-- Whatever the lost reads would have returned, `G`, completes the rest. -/
theorem failing_completed {body : Rewrite} {lost : String} {F G : Facts}
    (only : ∀ x ∈ G, x.1.relation = lost) : (flat body (G ++ F)).Completes (failing body lost F) := by
  refine ⟨fun _ _ h => Option.some.inj h, fun n f h => ?_⟩
  simp only [failing] at h
  split at h
  next => cases h
  next other =>
    cases h
    funext s
    exact propext (List.mem_append.trans (or_iff_right fun h => other (only _ h)))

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
      (.fact ⟨rfl, _, rfl, by simp [e23, owners, viewers]⟩))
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
      (.fact ⟨rfl, _, rfl, by simp [e23, banned, viewers]⟩)

/-- E23: so Check answers. -/
theorem e23_answered {calls : Call → Prop} (meets : Meets calls) {c : Call} (hc : calls c)
    (accepts : c.question.Accepts c.latest) (limit : ¬ c.limited) (recorded : c.recorded)
    (set : c.question.set = viewers file) :
    (c.got = failing editorOrOwner "editor" e23 → c.question.subject = alice →
      c.result = .member c.latest) ∧
    (c.got = failing editorAndOwner "editor" e23 → c.question.subject = bob →
      c.result = .notMember c.latest) ∧
    (c.got = failing editorNotBanned "editor" e23 → c.question.subject = alice →
      c.result = .notMember c.latest) := by
  obtain ⟨union, inter, excl⟩ := e23_failed_read_that_does_not_matter
  refine ⟨fun got subject =>
      decided_in_answers_member meets.2.1 meets.2.2.2.2.1 hc accepts limit recorded ?_,
    fun got subject =>
      decided_out_answers_not_member meets.1 meets.2.2.2.2.1 hc accepts limit recorded ?_,
    fun got subject =>
      decided_out_answers_not_member meets.1 meets.2.2.2.2.1 hc accepts limit recorded ?_⟩ <;>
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
def noSuchParent : Reads :=
  ⟨fun n => some (if n.relation = "viewer" then some (.excl .this (.via "parent" "q"))
      else if n.relation = "q" then none else some .this),
    fun n => if n.relation = "parent" then none
      else some fun s => (n, s) ∈ [(viewers file, alice)]⟩

/-- E35: alice is a member whatever the failed read would have returned, and the
reads still don't decide her. -/
theorem e35_in_every_completion_but_undecided :
    (∀ S : Snapshot, S.Completes noSuchParent → S.In (viewers file) alice) ∧
      ¬ noSuchParent.Decides (viewers file) alice := by
  constructor
  · intro S c
    have rule : S.rule (viewers file) = some (.excl .this (.via "parent" "q")) := c.rule _ _ rfl
    have facts : S.facts (viewers file) = fun s => (viewers file, s) ∈ [(viewers file, alice)] :=
      c.facts _ _ rfl
    refine in_of_holds rule (.excl (.fact ⟨by rw [rule]; rfl, by simp [facts]⟩) fun up => ?_)
    change S.Holds S.lower (viewers file) (.via "parent" "q") alice at up
    cases up with
    | @via _ _ _ _ p _ _ _ _ hr =>
      have none_ : S.rule ⟨p, "q"⟩ = none := c.rule _ _ rfl
      cases none_.symm.trans hr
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

/-- E35: so with nothing else wrong, Check may answer member or give an error that
says to retry, and nothing else. -/
theorem e35_member_or_retry {c : Call} (failed : c.failedRead) (got : c.got = noSuchParent)
    (set : c.question.set = viewers file) (subject : c.question.subject = alice)
    (accepts : c.question.Accepts c.latest) (limit : ¬ c.limited) (recorded : c.recorded) :
    Meets (· = c) ↔ c.result = .member c.latest ∨ c.result = .error true := by
  obtain ⟨isIn, undecided⟩ := e35_in_every_completion_but_undecided
  rw [← got, ← set, ← subject] at isIn undecided
  exact member_or_retry isIn undecided failed accepts limit recorded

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

/-- E15: under its facts, with nothing unknown, the reads don't decide alice. -/
theorem e15_undecided : ¬ (Reads.of (doc e15)).Decides (viewers file) alice :=
  fun h => ((doc e15).decides_of _ _).1 h e15_contradictory.1

/-- E20: a token ahead of the latest revision gets an error that says to
retry. -/
theorem e20_says_retry {calls : Call → Prop} (meets : Meets calls) {c : Call} (hc : calls c)
    {z : Nat} (token : c.question.token = some z) (ahead : c.latest < z) :
    c.result = .error true :=
  token_ahead_says_retry meets.2.2.1 meets.2.2.2.2.2 hc
    fun accepts => Nat.not_le_of_lt ahead (accepts z token)

/-- E25: a limit passed gets an error, and with no failed read one that says not
to retry. -/
theorem e25_limit_passed {calls : Call → Prop} (meets : Meets calls) {c : Call} (hc : calls c)
    (limited : c.limited) : ∃ retry, c.result = .error retry ∧
      (¬ c.failedRead → c.question.Accepts c.latest → c.recorded → retry = false) := by
  obtain ⟨retry, h⟩ := limit_gets_error meets.2.2.2.1 hc limited
  exact ⟨retry, h, fun reads accepts recorded =>
    lasting_error_says_no_retry meets.2.2.2.2.2 hc reads accepts recorded h⟩

/-- E25: when the same question over the same reads gives a verdict twice, in
whatever order each was evaluated, the verdict is the same one. -/
theorem e25_same_verdict {calls : Call → Prop} (meets : Meets calls) {c₁ c₂ : Call}
    (h₁ : calls c₁) (h₂ : calls c₂) (question : c₁.question = c₂.question)
    (reads : c₁.reads = c₂.reads) {R : Nat} (a₁ : c₁.result.AnswersAt R)
    (a₂ : c₂.result.AnswersAt R) : c₁.result = c₂.result :=
  repeatable (S := fun _ => c₂.reads) meets.1 meets.2.1 h₁ h₂ (by rw [question])
    (by rw [question]) reads rfl a₁ a₂

/-- E27: with the event store down, the caller gets an error that says to
retry. -/
theorem e27_event_store_down {calls : Call → Prop} (meets : Meets calls) {c : Call}
    (hc : calls c) (down : ¬ c.recorded) : c.result = .error true :=
  unrecorded_says_retry meets.2.2.2.1 meets.2.2.2.2.2 hc down

end SungmaCheck.Cases
