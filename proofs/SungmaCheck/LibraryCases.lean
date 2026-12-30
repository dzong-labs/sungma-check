import SungmaCheck.EvaluatorCases
import SungmaCheck.Library
import SungmaCheck.TimelineCases

/-!
# The piece around the evaluator on the edge cases

E9, E15, E20, E21, E27, E28, E46 and E51 of `docs/check-assume-guarantee.md`, with runs,
and reads that show a retired fact or relation. The limit is 10.
-/

namespace SungmaCheck.LibraryCases

open Guarantees Evaluator Revision Library Snapshot Timeline TimelineCases Cases

/-- A record of the document's names, of any name in `also`, of every resource id
but `ghost` and of every identity but `stranger`. -/
def names (also : List String := []) : Names :=
  ⟨fun n => ["file", "folder", "team", "member", "viewer", "owner", "banned", "parent"].contains n ||
    also.contains n, fun r => r != "ghost", fun i => i != "stranger"⟩

/-- bob views `file:x`. -/
def facts : Facts := [(viewers file, bob)]

def moment (R : Nat) (St : Store) : Moment := ⟨.ok R, fun _ => St, .ok names⟩

def now (R : Nat := 1) : Moment := moment R (store rules facts)

def asks (n : Subjectset := viewers file) (s : Subject := bob) (floor : Option Nat := none) :
    Check :=
  ⟨alice, ⟨n, s, floor⟩⟩

def eventOf (c : Check) (m : Moment := now) (id : Nat := 100) (number : Nat := 0) : Event :=
  event 10 m c id 0 number

/-! ## Runs: G10, E27 and E28 -/

def first : Event := eventOf asks

/-- The same check made again. -/
def second : Event := eventOf asks now 101 1

theorem asks_member :
    (evaluate (store rules facts) 10 (asks).question 1).result = .member 1 := by
  decide

theorem first_result : first.result = .member 1 ∧ second.result = first.result :=
  ⟨asks_member, rfl⟩

theorem events_differ : second ≠ first := fun h => absurd (congrArg Event.id h) (by decide)

theorem sends_first : (checks 10 0).Run [.attempt first] :=
  run_nil.snoc (a := .attempt first) ⟨⟨now, asks, rfl⟩, rfl, by simp [events]⟩

theorem sends_second {t : List (Action Event Returned)} (only : events t = [first]) :
    (checks 10 0).Enabled t (.attempt second) :=
  ⟨⟨now, asks, rfl⟩, by rw [only]; rfl, by rw [only]; decide⟩

/-- A verdict recorded and returned. -/
theorem verdict_run :
    (checks 10 0).Run [.attempt first, .acked first, .reply ⟨0, asks, .member 1⟩] :=
  (sends_first.snoc (a := .acked first) ⟨by simp, by simp, by simp⟩).snoc
    ⟨by simp, first, (event_fixed ..).2.1, (event_fixed ..).2.2,
      .inl ⟨by simp, first_result.1⟩⟩

/-- E28: Check stops with the event recorded and nothing returned. -/
theorem e28_recorded_not_returned : (checks 10 0).Run [.attempt first, .acked first] :=
  Process.Run.stopped (u := [.reply ⟨0, asks, .member 1⟩]) verdict_run

/-- A later event acknowledged while an earlier one is pending. If Check stops
there, number 0 may be a gap: its event was sent and never acknowledged. -/
theorem later_recorded_first :
    (checks 10 0).Run [.attempt first, .attempt second, .acked second] := by
  refine (sends_first.snoc (a := .attempt second) ?_).snoc ?_
  · exact sends_second rfl
  · exact ⟨by simp, by simp, by simp⟩

/-- E27: the event store is down, so the caller gets an error that says to
retry. -/
theorem e27_store_down :
    (checks 10 0).Run [.attempt first, .gaveUp first, .reply ⟨0, asks, .error true⟩] :=
  (sends_first.snoc (a := .gaveUp first) ⟨by simp, by simp, by simp⟩).snoc
    ⟨by simp, first, (event_fixed ..).2.1, (event_fixed ..).2.2, .inr ⟨by simp, rfl⟩⟩

/-- E28: a retry makes a second event with its own id and the next number. -/
def retried : List (Action Event Returned) :=
  [.attempt first, .gaveUp first, .reply ⟨0, asks, .error true⟩, .attempt second,
    .acked second, .reply ⟨1, asks, .member 1⟩]

theorem e28_retry : (checks 10 0).Run retried := by
  refine ((e27_store_down.snoc (a := .attempt second) ?_).snoc (a := .acked second) ?_).snoc ?_
  · exact sends_second rfl
  · exact ⟨by simp, by simp, by simp [events_differ]⟩
  · exact ⟨by simp, second, (event_fixed ..).2.1, (event_fixed ..).2.2,
      .inl ⟨by simp, first_result.2.trans first_result.1⟩⟩

/-- E28: the event Check gave up on may be stored all the same, for a verdict
nobody received, and that meets A4. -/
theorem e28_stored_after_giving_up :
    Durable retried (fun e => e = first ∨ e = second) := by
  intro e mem
  simp [retried] at mem
  exact .inr mem

/-! ## G11 and E9 -/

/-- E9: `editor` has no live relation. It gets not member whether or not there is a
record of the name, and only the reasons say which it was. -/
theorem e9_no_live_relation :
    let recorded := { now with names := .ok (names ["editor"]) }
    (eventOf (asks (editors file))).result = .notMember 1 ∧
      (eventOf (asks (editors file))).reasons = [.notDefined] ∧
      (eventOf (asks (editors file)) recorded).result = .notMember 1 ∧
      (eventOf (asks (editors file)) recorded).reasons = [] := by
  decide

/-! ## Looking the names up -/

/-- A store whose every read fails. -/
def unreadable : Store := ⟨fun _ => .failed, fun _ => .failed⟩

/-- A lookup that fails is an error that says to retry, and one that reads as bad
data an error that says not to. Each is at the `R` read, with that one reason. -/
theorem lookup_unread :
    let failed := eventOf asks { now with names := .failed }
    let bad := eventOf asks { now with names := .bad }
    failed.result = .error true ∧ failed.reasons = [.failedRead] ∧ failed.revision = some 1 ∧
      bad.result = .error false ∧ bad.reasons = [.badData] ∧ bad.revision = some 1 := by
  decide

/-- G11: a name with no record, in the set or in the subject, gets not member while
every read would fail. -/
theorem unrecorded_while_reads_fail :
    let of (c : Check) := eventOf c { now with store := fun _ => unreadable }
    (of (asks (editors file))).result = .notMember 1 ∧
      (of (asks (viewers file) (.set ⟨eng, "guest"⟩))).result = .notMember 1 ∧
      (of (asks (viewers file) (.resource ⟨"drive", "d"⟩))).result = .notMember 1 ∧
      (of (asks (viewers file) (.set ⟨eng, "guest"⟩))).reasons = [.notDefined] ∧
      (of (asks (viewers file) (.set ⟨eng, "guest"⟩))).grounds = [] := by
  decide

/-- One table: `team`, a namespace's name, asked about as a relation has a record.
So the question is evaluated, and the verdict has no reason. -/
theorem recorded_as_something_else :
    (eventOf (asks ⟨file, "team"⟩)).result = .notMember 1 ∧
      (eventOf (asks ⟨file, "team"⟩)).reasons = [] ∧
      (eventOf (asks ⟨file, "team"⟩) { now with store := fun _ => unreadable }).result =
        .error true := by
  decide

/-- The document's rules in the namespaces on record, and these facts. -/
def recordedDoc : Snapshot :=
  ⟨fun n => if names.name n.object.ns then rules n else none, (doc facts).facts⟩

theorem names_record : names.Records recordedDoc := by
  refine ⟨fun n e h => ?_, fun n s h => ?_, fun n s h => ?_⟩
  · simp only [recordedDoc] at h
    split at h
    next namespace_ =>
      unfold rules at h
      split at h <;> first | cases h | skip
      all_goals simp [Names.has, namespace_]
      all_goals simp_all [names]
    next => cases h
  · change (n, s) ∈ facts at h
    simp [facts] at h
    obtain ⟨rfl, _⟩ := h
    rfl
  · change (n, s) ∈ facts at h
    simp [facts] at h
    obtain ⟨_, rfl⟩ := h
    exact ⟨rfl, rfl⟩

/-- So the hypothesis of the not member from the lookup alone can be met. -/
theorem unrecorded_is_out : recordedDoc.Out (editors file) bob :=
  Names.out_of_uncovered (q := (asks (editors file)).question) names_record (by decide)

/-! ## E51 -/

def ghost : Resource := ⟨"file", "ghost"⟩

/-- E51: a resource id or identity with no record, in the set or in the subject,
gets not member with no reason while every read would fail. A name with none as
well gets `not_defined`. -/
theorem e51_no_record_of_a_resource_or_identity :
    let of (c : Check) := eventOf c { now with store := fun _ => unreadable }
    let quiet (c : Check) :=
      (of c).result = .notMember 1 ∧ (of c).reasons = [] ∧ (of c).grounds = []
    quiet (asks (viewers ghost)) ∧ quiet (asks (viewers file) (.identity "stranger")) ∧
      quiet (asks (viewers file) (.set ⟨⟨"team", "ghost"⟩, "member"⟩)) ∧
      quiet (asks (viewers file) (.resource ⟨"folder", "ghost"⟩)) ∧
      (of (asks (viewers ghost) (.set ⟨eng, "guest"⟩))).reasons = [.notDefined] := by
  decide

/-- E51: `ghost` has a record as an identity and `stranger` as a resource id, so
each is evaluated as that, and the failed reads make an error. -/
theorem e51_one_text_has_two_records :
    let of (c : Check) := eventOf c { now with store := fun _ => unreadable }
    (of (asks (viewers file) (.identity "ghost"))).result = .error true ∧
      (of (asks (viewers ⟨"file", "stranger"⟩))).result = .error true := by
  decide

/-- E51: and not member is right, by A1. -/
theorem e51_is_out :
    recordedDoc.Out (viewers ghost) bob ∧
      recordedDoc.Out (viewers file) (.identity "stranger") :=
  ⟨Names.out_of_uncovered (q := (asks (viewers ghost)).question) names_record (by decide),
    Names.out_of_uncovered (q := (asks (viewers file) (.identity "stranger")).question)
      names_record (by decide)⟩

/-- E15, G11: an error that says not to retry is not what a name with no live
relation gets. So it shows that the name has one, as here, or bad data. -/
theorem e15_error_shows_a_rule :
    (eventOf (asks (viewers file) alice)
      { now with store := fun _ => store rules e15 }).result = .error false ∧
    (eventOf (asks (viewers file) alice)
      { now with store := fun _ => store rules e15 }).reasons = [.contradictory] := by
  decide

/-- A failed read and bad data in one check: the event holds both. -/
theorem two_reasons :
    (eventOf (asks (viewers file) alice)
      { now with store := fun _ =>
          ⟨fun n => .ok ((rules n).map (·, 0)), fun n =>
            if n = viewers file then .failed
            else if n = owners file then .bad
            else .ok []⟩ }).reasons =
      [.failedRead, .badData] := by
  decide

/-! ## Choosing `R`: E20 and E21 -/

/-- E20: a floor ahead of the latest revision gets an error that says to retry,
before anything is evaluated. -/
theorem e20_token_ahead :
    (eventOf (asks (viewers file) bob (some 5))).result = .error true ∧
      (eventOf (asks (viewers file) bob (some 5))).reasons = [.tokenAhead] ∧
      (eventOf (asks (viewers file) bob (some 5))).revision = some 1 := by
  decide

/-- E46: a latest that can't be read gets an error that says to retry, and one
that reads as bad data an error that says not to. Neither is evaluated. -/
theorem e46_latest_unread :
    let c := asks (viewers file) bob (some 10)
    (eventOf c { now with reply := .failed }).result = .error true ∧
      (eventOf c { now with reply := .failed }).reasons = [.failedRead] ∧
      (eventOf c { now with reply := .failed }).revision = none ∧
      (eventOf c { now with reply := .bad }).result = .error false ∧
      (eventOf c { now with reply := .bad }).reasons = [.badData] ∧
      (eventOf c { now with reply := .bad }).revision = none := by
  decide

/-- E21: with no floor, the verdict is at the latest revision the store reports,
and so it is with an older floor. -/
theorem e21_no_token :
    (eventOf (asks) (now 7)).result = .member 7 ∧
      (eventOf (asks (viewers file) bob (some 3)) (now 7)).result = .member 7 := by
  decide

/-! ## A1 -/

/-- The document's rules, in the namespaces the first write declares. -/
def declared (n : Subjectset) : Option Rewrite :=
  if n.object.ns ∈ ["file", "folder", "team"] then rules n else none

/-- The store of `rs` and `F` is completed by a snapshot with those rules and
facts, when every fact refers only to relations with a rule. -/
theorem store_completes {rs : Subjectset → Option Rewrite} {F : Facts} {S : Snapshot}
    (rule : ∀ n, S.rule n = rs n) (holds : ∀ n s, S.facts n s ↔ (n, s) ∈ F)
    (live : ∀ n s, (n, s) ∈ F → ∀ r ∈ refersTo n s, (rs r).isSome) :
    S.Completes (store rs F).answers.reads := by
  refine ⟨fun n r h => ?_, fun n f h s => ?_, fun n m counted none_ => ?_⟩
  · have : (store rs F).answers.rule n = some (rs n) := by
      cases k : rs n <;> simp [Store.answers, store, Read.known, k]
    exact (rule n).trans (Option.some.inj (this.symm.trans h))
  · obtain ⟨l, read, rfl⟩ := Option.map_eq_some_iff.1 h
    have all : ∀ g ∈ (F.filter (·.1 == n)).map fun f => (f.2, 0),
        (store rs F).mayCount n g = true := by
      intro g hg
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hg
      obtain ⟨hf, is⟩ := List.mem_filter.1 hf
      refine List.all_eq_true.2 fun r refers => ?_
      obtain ⟨x, k⟩ := Option.isSome_iff_exists.1 (live f.1 f.2 hf r (eq_of_beq is ▸ refers))
      simp [Store.passes, store, Read.known, k]
    have answered : n.relation ≠ "" := fun no => by
      simp [Store.answers, store, no, Read.known] at read
    have listed : (store rs F).answers.facts n = some ((F.filter (·.1 == n)).map (·.2)) := by
      have : (store rs F).facts n = .ok ((F.filter (·.1 == n)).map fun f => (f.2, 0)) := by
        simp [store, answered]
      simp only [Store.answers, this, Read.known, Option.map_some]
      rw [List.filter_eq_self.2 all, List.map_map]
      rfl
    cases listed.symm.trans read
    have same : s ∈ (F.filter (·.1 == n)).map (·.2) ↔ (n, s) ∈ F := by simp
    exact ⟨fun k => same.2 ((holds n s).1 k), fun k _ => (holds n s).2 (same.1 k)⟩
  · obtain ⟨x, k⟩ := Option.isSome_iff_exists.1
      (live _ _ ((holds _ _).1 counted.2) m (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
    cases none_.symm.trans ((rule m).trans k)

/-- A store whose reads give `F` agrees with a history's snapshot that holds `F`. -/
theorem store_agrees {W : List Write} (u : Unchanged W) {R : Nat} {F : Facts}
    (holds : ∀ n s, (snapshot (log W) R).facts n s ↔ (n, s) ∈ F) :
    (snapshot (log W) R).Completes (store declared F).answers.reads := by
  have rule : ∀ n, (snapshot (log W) R).rule n = declared n := by
    intro n
    unfold declared
    split
    next known =>
      refine u.rule ?_ R
      simp at known
      rcases known with k | k | k <;> rw [k]
      · exact file_version
      · exact folder_version
      · exact team_version
    next unknown =>
      refine Option.eq_none_iff_forall_ne_some.2 fun x h => unknown ?_
      obtain ⟨_, _, _, ⟨⟨y, hy, _, m⟩, _⟩, _⟩ := declares_of_rule h
      obtain rfl := u.only y hy _ _ m
      simp [genesis] at m
      rcases m with ⟨k, _⟩ | ⟨k, _⟩ | ⟨k, _⟩ <;> simp [k]
  refine store_completes rule holds fun n s mem r refers => ?_
  have fact := (holds n s).2 mem
  rw [← rule]
  rcases List.mem_cons.1 refers with rfl | refers
  · exact (counted_iff.2 fact).1
  · cases s <;> simp [Subject.asSet] at refers
    exact refers ▸ subject_live fact

/-! ## Retired facts and relations -/

/-- alice is a member of `team:eng#member`; mallory is one from 50 until 101. -/
def stillAsks : List Write :=
  [genesis, ⟨1, [.add (members eng, alice)]⟩, ⟨50, [.add malloryMember]⟩,
    ⟨101, [.retire malloryMember]⟩]

theorem stillAsks_unchanged : Unchanged stillAsks := unchanged_cons (by simp)

theorem stillAsks_at_101 (n : Subjectset) (s : Subject) :
    (snapshot (log stillAsks) 101).facts n s ↔ (n, s) ∈ [(members eng, alice)] := by
  constructor
  · rintro ⟨w, ⟨⟨x, hx, ex, m⟩, le, kept⟩, _⟩
    simp [log, stillAsks] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [genesis] at m ex ⊢
    all_goals first
      | exact m
      | (subst ex
         exact ((kept 101 (by omega) (Nat.le_refl _)).1
           (m ▸ stored_log (x := ⟨101, [.retire malloryMember]⟩) (by simp [stillAsks]) (.head _))).elim)
  · intro h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.1 h)
    refine facts_log (f := (members eng, alice)) stillAsks_unchanged.epochs
      (x := ⟨1, [.add (members eng, alice)]⟩) (by simp [stillAsks]) (.head _) (by decide)
      (fun y hy m => ?_) (fun y hy m => ?_) fun n refers r _ _ => ?_
    · simp [stillAsks] at hy
      rcases hy with rfl | rfl | rfl | rfl <;>
        simp [genesis, malloryMember, members, mallory, alice] at m ⊢
    · simp [stillAsks] at hy
      rcases hy with rfl | rfl | rfl | rfl <;>
        simp [genesis, malloryMember, members, mallory, alice] at m ⊢
    · rcases refers with rfl | k
      · exact stillAsks_unchanged.declared team_version rfl r
      · cases k

/-- The hypotheses of `retired_fact_is_not_read` hold together. -/
theorem retired_fact_instance :
    ¬ (snapshot (log stillAsks) 101).facts malloryMember.1 malloryMember.2 := by
  refine retired_fact_is_not_read (acked := fun r t => r = 101 ∧ t = 101)
    (start := 200) (x := ⟨101, [.retire malloryMember]⟩) (t := 101)
    (m := moment 101 (store declared [(members eng, alice)])) (c := asks)
    (R := 101) (fun l h => ?_) rfl
    (by simp [log, stillAsks]) ⟨rfl, rfl⟩ (by decide) (.head _)
    fun v later _ ⟨x, hx, e, m⟩ => ?_
  · cases h
    exact ⟨200, Nat.le_refl _, fun _ _ h _ => Nat.le_of_eq h.1⟩
  · simp [log, stillAsks] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [genesis] at m e <;>
      change 101 < v at later <;> omega

/-- What a store reads of `file:x#viewer` and `team:eng#member` once `team` is
declared again. alice's fact is stored still. -/
def teamAt35 : Store :=
  ⟨fun n => if n = members eng then .ok (some (.this, 30))
      else if n = viewers file then .ok (some (viewer, 0)) else .failed,
    fun n => if n = members eng then .ok [(alice, 12)] else .failed⟩

theorem teamAt35_reflects : Reflects teamAt35 (log e18) 35 := by
  have gives : ∀ (n : Subjectset) {v rels y}, Holding (log e18) n.object.ns 35 v rels →
      rels n.relation = some y → ∀ x p, some y = some (x, p) ↔
        ∃ v rels, Holding (log e18) n.object.ns 35 v rels ∧ rels n.relation = some (x, p) := by
    intro n v rels y holds k x p
    refine ⟨fun h => ⟨v, rels, holds, k.trans h⟩, fun ⟨_, _, holds', k'⟩ => ?_⟩
    rw [← gives_of_holding e18_consistent.oneVersion holds holds'] at k'
    exact k.symm.trans k'
  have team : Holding (log e18) "team" 35 30 (record 30 (nsRules "team")) := by
    refine ⟨stored_log (x := back "team") (by simp [e18]) (.head _), by omega,
      fun v _ ⟨x, hx, at_, _⟩ _ => ?_⟩
    simp [log, e18] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [genesis, gone, back] at at_ <;> omega
  have file_ : Holding (log e18) "file" 35 0 (record 0 (nsRules "file")) := by
    refine ⟨stored_log e18_recreated.first file_version, by omega,
      fun v _ ⟨x, hx, at_, m⟩ _ => ?_⟩
    simp [log, e18] at hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      simp [genesis, gone, back, Change.retireNamespace] at at_ m
    omega
  constructor
  · intro n a read
    simp only [teamAt35] at read
    split at read
    next eq =>
      cases read
      subst eq
      exact gives (members eng) team rfl
    next =>
      split at read <;> cases read
      next eq =>
        subst eq
        exact gives (viewers file) file_ rfl
  · intro n l read s w
    simp only [teamAt35] at read
    split at read <;> cases read
    next eq =>
      subst eq
      constructor
      · intro mem
        cases List.mem_singleton.1 mem
        refine ⟨stored_log (x := ⟨12, [.add aliceMember]⟩) (by simp [e18]) (.head _), by omega,
          fun r lo _ => ⟨fun ⟨x, hx, _, m⟩ => ?_, fun later ⟨x, hx, at_, m⟩ => ?_⟩⟩
        · simp [log, e18] at hx
          rcases hx with rfl | rfl | rfl | rfl <;>
            simp [genesis, gone, back, Change.retireNamespace] at m
        · simp [log, e18] at hx
          rcases hx with rfl | rfl | rfl | rfl <;>
            simp [genesis, gone, back, Change.retireNamespace] at m at_
          omega
      · rintro ⟨⟨x, hx, rfl, m⟩, _⟩
        simp [log, e18] at hx
        rcases hx with rfl | rfl | rfl | rfl <;>
          simp [genesis, gone, back, Change.retireNamespace, aliceMember] at m ⊢
        exact m

/-- A1 can be met along with the guarantees, by the calls of checks on a store that
reads one view, one of them a member verdict. -/
theorem one_view_is_met :
    ∃ calls, Meets calls ∧ OneView calls (fun _ => doc facts) ∧
      ∃ c, calls c ∧ c.result = .member 1 := by
  have m := Library.meets
  let calls : Call → Prop := fun c => Library.Calls c ∧ ∀ R, c.revision = some R → c.reads = doc facts
  have completes : (doc facts).Completes (store rules facts).answers.reads := by
    refine store_completes (fun _ => rfl) (fun _ _ => Iff.rfl) fun n s mem => ?_
    simp [facts] at mem
    rcases mem with ⟨rfl, rfl⟩
    decide
  let c := Evaluator.call (store rules facts) 10 (asks).question 1 true (doc facts)
    (completes_of_reads completes _)
  refine ⟨calls, ⟨fun c h => m.sound c h.1, fun c h => m.complete c h.1,
    fun c h => m.grounded c h.1, fun c h => m.latest c h.1, fun c h => m.noGuesses c h.1,
    fun c h => m.decides c h.1, fun c h => m.saysWhenToRetry c h.1⟩, fun c h => h.2, c,
    ⟨.inl ⟨_, _, _, _, _, _, _, rfl⟩, fun _ _ => rfl⟩, ?_⟩
  exact asks_member

end SungmaCheck.LibraryCases
