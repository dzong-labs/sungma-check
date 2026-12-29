import SungmaCheck.EvaluatorCases
import SungmaCheck.Refusals
import SungmaCheck.Service
import SungmaCheck.TimelineCases

/-!
# The piece around the evaluator on the edge cases

E9, E15, E20, E21, E27, E28, E31, E41, E46 and E47 of `docs/check-assume-guarantee.md`,
with runs. The readers of every relation are the members of `team:eng#member`, and
the limit is 10.
-/

namespace SungmaCheck.ServiceCases

open Guarantees Evaluator Revision Service Snapshot Timeline TimelineCases Cases

deriving instance DecidableEq for Reply

def reader : Question → Nat → Subjectset := fun _ _ => members eng

/-- A record of the document's names, and of any relation in `also`. -/
def names (also : List String := []) : Names :=
  ⟨["file", "folder", "team"].contains, fun ns r =>
    (rules ⟨⟨ns, ""⟩, r⟩).isSome || also.contains r⟩

/-- alice is a reader, and bob views `file:x`. -/
def facts : Facts := [(members eng, alice), (viewers file, bob)]

def moment (R : Nat) (St : Store) : Moment := ⟨.ok R, fun _ => St, names⟩

def now (R : Nat := 1) : Moment := moment R (store rules facts)

def asks (n : Subjectset := viewers file) (s : Subject := bob) (floor : Option Nat := none) :
    Request :=
  ⟨alice, ⟨n, s, floor⟩⟩

def eventOf (r : Request) (m : Moment := now) (id : Nat := 100) (number : Nat := 0) : Event :=
  event reader 10 m r id 0 number

/-! ## Runs: G10, E27 and E28 -/

def first : Event := eventOf asks

/-- The same request made again. -/
def second : Event := eventOf asks now 101 1

theorem first_reply : first.reply = .answer (.member 1) ∧ second.reply = first.reply := by
  decide

theorem events_differ : second ≠ first := fun h => absurd (congrArg Event.id h) (by decide)

theorem sends_first : Run reader 10 0 [.attempt first] :=
  run_nil.snoc (a := .attempt first) ⟨now, asks, 100, by simp [events], rfl⟩

theorem sends_second {t : List Action} (only : events t = [first]) :
    Enabled reader 10 0 t (.attempt second) :=
  ⟨now, asks, 101, by rw [only]; decide, by rw [only]; rfl⟩

/-- A verdict recorded and returned. -/
theorem verdict_run :
    Run reader 10 0 [.attempt first, .acked first, .returned 0 asks (.member 1)] :=
  (sends_first.snoc (a := .acked first) ⟨by simp, by simp, by simp⟩).snoc
    ⟨by simp, first, (event_fixed ..).2.1, (event_fixed ..).2.2,
      .inl ⟨by simp, first_reply.1⟩⟩

/-- E28: Check stops with the event recorded and nothing returned. -/
theorem e28_recorded_not_returned : Run reader 10 0 [.attempt first, .acked first] :=
  Run.stopped (u := [.returned 0 asks (.member 1)]) verdict_run

/-- A later event acknowledged while an earlier one is pending. If Check stops
there, number 0 may be a gap: its event was sent and never acknowledged. -/
theorem later_recorded_first :
    Run reader 10 0 [.attempt first, .attempt second, .acked second] := by
  refine (sends_first.snoc (a := .attempt second) ?_).snoc ?_
  · exact sends_second rfl
  · exact ⟨by simp, by simp, by simp⟩

/-- E27: the event store is down, so the caller gets an error that says to
retry. -/
theorem e27_store_down :
    Run reader 10 0 [.attempt first, .gaveUp first, .returned 0 asks (.error true)] :=
  (sends_first.snoc (a := .gaveUp first) ⟨by simp, by simp, by simp⟩).snoc
    ⟨by simp, first, (event_fixed ..).2.1, (event_fixed ..).2.2,
      .inr ⟨by simp, ⟨_, first_reply.1⟩, rfl⟩⟩

/-- E28: a retry makes a second event with its own id and the next number. -/
def retried : List Action :=
  [.attempt first, .gaveUp first, .returned 0 asks (.error true), .attempt second,
    .acked second, .returned 1 asks (.member 1)]

theorem e28_retry : Run reader 10 0 retried := by
  refine ((e27_store_down.snoc (a := .attempt second) ?_).snoc (a := .acked second) ?_).snoc ?_
  · exact sends_second rfl
  · exact ⟨by simp, by simp, by simp [events_differ]⟩
  · exact ⟨by simp, second, (event_fixed ..).2.1, (event_fixed ..).2.2,
      .inl ⟨by simp, first_reply.2.trans first_reply.1⟩⟩

/-- E28: the event Check gave up on may be stored all the same, for a verdict
nobody received, and that meets A4. -/
theorem e28_stored_after_giving_up :
    Durable retried (fun e => e = first ∨ e = second) := by
  intro e mem
  simp [retried] at mem
  exact .inr mem

/-! ## G11 and E9 -/

/-- E9: `editor` has no live relation. Evaluation gives not member whether or not
there is a record of the name, and only the reasons say which it was. -/
theorem e9_no_live_relation :
    let q := (asks (editors file)).question
    let out := evaluate (store rules facts) 10 q 1
    out.result = .notMember 1 ∧
      reasons names (store rules facts) q 1 out = [.notDefined] ∧
      reasons (names ["editor"]) (store rules facts) q 1 out = [] := by
  decide

/-- E9 at the endpoint: with no live relation nobody is a reader, so the request
is refused, whether or not there is a record of the name. -/
theorem e9_endpoint_refuses :
    (eventOf (asks (editors file))).reply = .refused ∧
      (eventOf (asks (editors file)) { now with names := names ["editor"] }).reply = .refused ∧
      (eventOf (asks (editors file))).reasons = [.notReader] := by
  decide

/-- E15, G11: an error that says not to retry is not what a name with no live
relation gets. So it shows that the name has one, as here, or bad data. -/
theorem e15_error_shows_a_rule :
    (eventOf (asks (viewers file) alice)
      { now with store := fun _ => store rules ((members eng, alice) :: e15) }).reply =
        .answer (.error false) ∧
    (eventOf (asks (viewers file) alice)
      { now with store := fun _ => store rules ((members eng, alice) :: e15) }).reasons =
        [.contradictory] := by
  decide

/-- A failed read and bad data in one check: the event holds both. -/
theorem two_reasons :
    (eventOf (asks (viewers file) alice)
      { now with store := fun _ =>
          ⟨fun n => .ok ((rules n).map (·, 0)), fun n =>
            if n = viewers file then .failed
            else if n = owners file then .bad
            else .ok (if n = members eng then [(alice, 0)] else [])⟩ }).reasons =
      [.failedRead, .badData] := by
  decide

/-! ## Trouble while asking who may ask -/

def opsTeam : Subjectset := ⟨⟨"team", "ops"⟩, "member"⟩

/-- alice is a reader by her own fact. The readers also take in `team:ops#member`,
whose facts read as `ops`, and `asked` is what the question is about. -/
def secondPath (asked : Facts) (ops : Read (List (Subject × Nat))) : Store :=
  let St := store rules ((members eng, alice) :: (members eng, .set opsTeam) :: asked)
  ⟨St.rule, fun n => if n = opsTeam then ops else St.facts n⟩

/-- A1, G14: alice is let through and is contradictory in what she asks about. A
failed read of the other path is in the event, and the error says to retry. Bad
data there is in it too, and doesn't. With neither, the reason is the
contradiction. -/
theorem failed_read_while_asking :
    let of (ops : Read (List (Subject × Nat))) : Event :=
      eventOf (asks (viewers file) alice) { now with store := fun _ => secondPath e15 ops }
    (of .failed).reply = .answer (.error true) ∧ (of .failed).reasons = [.failedRead] ∧
      (of .bad).reply = .answer (.error false) ∧ (of .bad).reasons = [.badData] ∧
      (of (.ok [])).reply = .answer (.error false) ∧ (of (.ok [])).reasons = [.contradictory] := by
  decide

/-- G9: the same failed read leaves a verdict the question's reads decide, and the
event holds no reason. -/
theorem verdict_despite_failed_read :
    let e := eventOf asks { now with store := fun _ => secondPath [(viewers file, bob)] .failed }
    e.reply = .answer (.member 1) ∧ e.reasons = [] := by
  decide

/-! ## Choosing `R`: E20 and E21 -/

/-- E20: a floor ahead of the latest revision gets an error that says to retry,
before anything is evaluated. -/
theorem e20_token_ahead :
    (eventOf (asks (viewers file) bob (some 5))).reply = .answer (.error true) ∧
      (eventOf (asks (viewers file) bob (some 5))).reasons = [.tokenAhead] ∧
      (eventOf (asks (viewers file) bob (some 5))).revision = some 1 := by
  decide

/-- E46: a latest that can't be read gets an error that says to retry, and one
that reads as bad data an error that says not to. Neither is evaluated, the reader
check included. -/
theorem e46_latest_unread :
    let r := asks (viewers file) bob (some 10)
    (eventOf r { now with reply := .failed }).reply = .answer (.error true) ∧
      (eventOf r { now with reply := .failed }).reasons = [.failedRead] ∧
      (eventOf r { now with reply := .failed }).revision = none ∧
      (eventOf r { now with reply := .bad }).reply = .answer (.error false) ∧
      (eventOf r { now with reply := .bad }).reasons = [.badData] ∧
      (eventOf r { now with reply := .bad }).revision = none := by
  decide

/-- E21: with no floor, the verdict is at the latest revision the store reports,
and so it is with an older floor. -/
theorem e21_no_token :
    (eventOf (asks) (now 7)).reply = .answer (.member 7) ∧
      (eventOf (asks (viewers file) bob (some 3)) (now 7)).reply = .answer (.member 7) := by
  decide

/-! ## Refusals: E47 and E41 -/

/-- mallory asks about one relation after another. -/
def probe (n : Subjectset) : Request := ⟨mallory, ⟨n, bob, none⟩⟩

def probed (n : Subjectset) (id number : Nat) : Event :=
  eventOf (probe n) now id number

theorem probes_refused :
    (probed (viewers file) 100 0).reply = .refused ∧
      (probed (owners file) 101 1).reply = .refused := by
  decide

/-- G10: the reply is the same, and the event says whether the caller was found
not to be a reader or that couldn't be settled. -/
theorem refusals_say_why :
    let unread : Moment :=
      { now with store := fun _ => ⟨fun n => .ok ((rules n).map (·, 0)), fun _ => .failed⟩ }
    let unknown : Moment :=
      { now with store := fun _ => ⟨fun _ => .failed, (store rules facts).facts⟩ }
    (probed (viewers file) 100 0).reasons = [.notReader] ∧
      (eventOf (probe (viewers file)) unread).reply = .refused ∧
      (eventOf (probe (viewers file)) unread).reasons = [.failedRead] ∧
      (eventOf (probe (viewers file)) unknown).reply = .refused ∧
      (eventOf (probe (viewers file)) unknown).reasons = [.failedRead] := by
  decide

/-- E47: each refusal has an event that names who asked and what. The second
couldn't be recorded, and mallory is refused all the same. -/
theorem e47_refusals_recorded :
    Run reader 10 0 [.attempt (probed (viewers file) 100 0), .acked (probed (viewers file) 100 0),
      .refused 0 (probe (viewers file)), .attempt (probed (owners file) 101 1),
      .gaveUp (probed (owners file) 101 1), .refused 1 (probe (owners file))] := by
  have differ : probed (owners file) 101 1 ≠ probed (viewers file) 100 0 :=
    fun h => absurd (congrArg Event.id h) (by decide)
  have one : Run reader 10 0 [.attempt (probed (viewers file) 100 0)] :=
    run_nil.snoc (a := .attempt (probed (viewers file) 100 0))
      ⟨now, probe (viewers file), 100, by simp [events], rfl⟩
  have three := (one.snoc (a := .acked (probed (viewers file) 100 0))
    ⟨by simp, by simp, by simp⟩).snoc (a := .refused 0 (probe (viewers file)))
    ⟨by simp, probed (viewers file) 100 0, (event_fixed ..).2.1, (event_fixed ..).2.2,
      probes_refused.1, .inl (by simp)⟩
  have only : events [.attempt (probed (viewers file) 100 0), .acked (probed (viewers file) 100 0),
      .refused 0 (probe (viewers file))] = [probed (viewers file) 100 0] := rfl
  have four := three.snoc (a := .attempt (probed (owners file) 101 1))
    ⟨now, probe (owners file), 101, by
      simp only [List.cons_append, List.nil_append]
      rw [only]; decide, by
      simp only [List.cons_append, List.nil_append]
      rw [only]; rfl⟩
  refine (four.snoc (a := .gaveUp (probed (owners file) 101 1))
    ⟨by simp, by simp [differ], by simp⟩).snoc (a := .refused 1 (probe (owners file))) ?_
  exact ⟨by simp, probed (owners file) 101 1, (event_fixed ..).2.1, (event_fixed ..).2.2, probes_refused.2,
    .inr (by simp)⟩

def tokenless (address : String) : Refusals.Attempt := ⟨0, address, .missing, none, .inl rfl⟩

/-- E41: of attempts that come too fast, some are counted, by address while there
is room and by cause alone after. They take none of the run's numbers. -/
theorem e41_partly_counted :
    (Refusals.after 1 [.record (tokenless "a"), .leaveOut (tokenless "a"),
      .leaveOut (tokenless "b"), .report]).sent.map (·.body.faults.length) = [1, 2] ∧
    ((Refusals.after 1 [.leaveOut (tokenless "a"), .leaveOut (tokenless "b")]).left =
      [(.missing, some "a"), (.missing, none)]) := by
  decide

/-! ## G12: a reader, removed -/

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

/-- mallory is a reader from 50 until 101, and bob is added at 102. -/
def e31 : List Write :=
  [genesis, ⟨50, [.add malloryMember]⟩, ⟨101, [.retire malloryMember]⟩, ⟨102, [.add bobViews]⟩]

theorem e31_unchanged : Unchanged e31 := unchanged_cons (by simp)

theorem e31_consistent : Consistent (log e31) := e31_unchanged.consistent

theorem e31_at_100 (n : Subjectset) (s : Subject) :
    (snapshot (log e31) 100).facts n s ↔ (n, s) ∈ [malloryMember] := by
  constructor
  · rintro ⟨w, ⟨⟨x, hx, rfl, m⟩, le, _⟩, _⟩
    simp [log, e31] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [genesis] at m le ⊢
    exact m
  · intro h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.1 h)
    refine facts_log (f := malloryMember) e31_unchanged.epochs (x := ⟨50, [.add malloryMember]⟩)
      (by simp [e31]) (.head _) (by decide) (fun y hy m => ?_) (fun y hy m => ?_)
      fun n refers r _ _ => ?_
    · simp [e31] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> simp [genesis] at m ⊢
    · simp [e31] at hy
      rcases hy with rfl | rfl | rfl | rfl <;>
        simp [genesis, malloryMember, bobViews, members, viewers] at m ⊢
    · rcases refers with rfl | k
      · exact e31_unchanged.declared team_version rfl r
      · cases k

theorem e31_at_102 (n : Subjectset) (s : Subject) :
    (snapshot (log e31) 102).facts n s ↔ (n, s) ∈ [bobViews] := by
  constructor
  · rintro ⟨w, ⟨⟨x, hx, rfl, m⟩, le, kept⟩, _⟩
    simp [log, e31] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [genesis] at m le kept ⊢
    · exact ((kept 101 (by omega) (by omega)).1
        (m ▸ stored_log (x := ⟨101, [.retire malloryMember]⟩) (by simp [e31]) (.head _))).elim
    · exact m
  · intro h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.1 h)
    refine facts_log_never (f := bobViews) e31_unchanged.epochs (fun y hy m => ?_)
      (x := ⟨102, [.add bobViews]⟩) (by simp [e31]) (.head _) (by decide) (fun y hy m => ?_)
      fun n refers r _ _ => ?_
    · simp [e31] at hy
      rcases hy with rfl | rfl | rfl | rfl <;>
        simp [genesis, malloryMember, bobViews, members, viewers] at m
    · simp [e31] at hy
      rcases hy with rfl | rfl | rfl | rfl <;>
        simp [genesis, malloryMember, bobViews, members, viewers] at m ⊢
    · rcases refers with rfl | k
      · exact e31_unchanged.declared file_version rfl r
      · cases k

def at100 : Store := store declared [malloryMember]

def at102 : Store := store declared [bobViews]

/-- mallory's question about bob. -/
def question : Request := ⟨mallory, ⟨viewers file, bob, none⟩⟩

/-- Both stores give what the history holds. -/
theorem e31_stores :
    (snapshot (log e31) 100).Completes at100.answers.reads ∧
      (snapshot (log e31) 102).Completes at102.answers.reads :=
  ⟨store_agrees e31_unchanged e31_at_100, store_agrees e31_unchanged e31_at_102⟩

/-- E31: at 100 mallory is answered, and bob is not yet a member. -/
theorem e31_answered_at_100 :
    (serve reader 10 (moment 100 at100) question).map (·.result) = some (.notMember 100) := by
  decide

/-- E31: at 102 she is refused, whatever a store that agrees with the history
there gives. -/
theorem e31_refused_at_102 (St : Store)
    (c : (snapshot (log e31) 102).Completes St.answers.reads) :
    serve reader 10 (moment 102 St) question = none := by
  refine not_a_reader_is_refused (R := 102) rfl c fun _ _ _ => not_in_of_this (fun e hr => ?_)
    fun u h => ?_
  · exact (Option.some.inj (e31_unchanged.rules_of_rule (fun _ k => k) hr)).symm
  · have := List.mem_singleton.1 ((e31_at_102 _ _).1 h)
    simp [reader, bobViews, members, viewers, eng, file] at this

/-- E31: membership read at 100 and the question at 102 would tell her of bob,
added after she stopped being a reader. -/
theorem e31_two_revisions_leak :
    (readerCheck reader 10 (moment 100 at100) question 100 0).result = .member 100 ∧
      (evaluate at102 10 question.question 102).result = .member 102 := by
  decide

/-- G13 on the relation that holds the readers: alice is a member of
`team:eng#member` at 15, and by E18's history the namespace `team` is retired and
declared again, so at 35 she is refused. -/
theorem retired_team_membership_is_not_passed_on (St : Store)
    (c : (snapshot (log e18) 35).Completes St.answers.reads) (q : Question) (none_ : q.floor = none) :
    serve reader 10 (moment 35 St) ⟨alice, q⟩ = none :=
  not_a_reader_is_refused (R := 35)
    (by simp [Service.chosen, choose, moment, none_]) c fun _ _ _ isIn =>
    Snapshot.not_in_and_out _ _ _ ⟨isIn, e18_refers_to_the_first_relation.2.2⟩

/-! ## Readers of a retired relation -/

/-- `sungma.relation:file/viewer`, told apart by its epoch. -/
def viewerReaders (p : Nat) : Subjectset :=
  ⟨⟨"sungma.relation", if p = 0 then "file/viewer@0" else "file/viewer@30"⟩, "reader"⟩

def ofViewer : Question → Nat → Subjectset := fun _ p => viewerReaders p

def withReaders : Subjectset → Option Rewrite :=
  fun n => if n.object.ns = "sungma.relation" then some .this else rules n

/-- `file` retires `viewer` at 20 and declares another at 30. The one fact makes
alice a reader of the first, written at 5. -/
def firstReader (R : Nat) : Store :=
  ⟨fun n => .ok (if n = viewers file then
      if R < 20 then some (viewer, 0) else if R < 30 then none else some (viewer, 30)
    else (withReaders n).map (·, 0)),
    fun n => .ok (if n = viewerReaders 0 then [(alice, 5)] else [])⟩

def askedAt (R : Nat) : Moment := moment R (firstReader R)

/-- G12: she is let through at 15, and refused once the relation is retired and
once another of its name is declared. -/
theorem retired_viewer_reader_is_refused :
    (serve ofViewer 10 (askedAt 15) asks).map (·.result) = some (.notMember 15) ∧
      (serve ofViewer 10 (askedAt 25) asks).isNone = true ∧
      (serve ofViewer 10 (askedAt 35) asks).isNone = true ∧
      (event ofViewer 10 (askedAt 35) asks 100 0 0).reasons = [.notReader] := by
  decide

/-- The hypotheses of `retired_readers_are_refused` hold together. -/
theorem retired_readers_instance : serve ofViewer 10 (askedAt 35) asks = none := by
  refine retired_readers_are_refused (p := 0) (k := 30) (x := viewer) (R := 35)
    (S := ⟨withReaders, fun n s => n = viewerReaders 0 ∧ s = alice⟩) rfl ⟨?_, ?_, ?_⟩ rfl
    (by decide) (fun _ _ h => h.1) fun e h => (Option.some.inj h).symm
  · intro n r h
    have : ((askedAt 35).store 35).answers.rule n = some (withReaders n) := by
      change (firstReader 35).answers.rule n = _
      by_cases at_ : n = viewers file
      · subst at_
        decide
      · cases k : withReaders n <;> simp [Store.answers, firstReader, Read.known, at_, k]
    exact Option.some.inj (this.symm.trans h)
  · intro n f h s
    have all : ∀ g ∈ (if n = viewerReaders 0 then [(alice, 5)] else []),
        (firstReader 35).counts n g = true ∧ (firstReader 35).mayCount n g = true := by
      intro g hg
      split at hg
      next eq =>
        cases List.mem_singleton.1 hg
        subst eq
        decide
      next => cases hg
    have listed : ((askedAt 35).store 35).answers.facts n =
        some (if n = viewerReaders 0 then [alice] else []) := by
      change (firstReader 35).answers.facts n = _
      have : (firstReader 35).facts n =
          .ok (if n = viewerReaders 0 then [(alice, 5)] else []) := rfl
      simp only [Store.answers, this, Read.known, Option.map_some]
      rw [List.filter_eq_self.2 fun g hg => (all g hg).2]
      split <;> rfl
    change (((askedAt 35).store 35).answers.facts n).map (fun l s => s ∈ l) = some f at h
    rw [listed] at h
    cases h
    have same : s ∈ (if n = viewerReaders 0 then [alice] else []) ↔
        n = viewerReaders 0 ∧ s = alice := by
      split <;> simp [*]
    exact ⟨same.2, fun k _ => same.1 k⟩
  · intro n m counted
    cases counted.2.2

/-! ## Former readers, and A1 -/

/-- alice is a reader; mallory is one from 50 until 101. -/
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

/-- The hypotheses of `former_reader_is_refused` hold together: the removal of
mallory is acknowledged at instant 101, a check starts at 200, and the floor she
sends, 50, is one at which she was a reader. -/
theorem former_reader_instance :
    serve reader 10 (moment 101 (store declared [(members eng, alice)]))
      ⟨mallory, ⟨viewers file, bob, some 50⟩⟩ = none := by
  refine former_reader_is_refused (acked := fun r t => r = 101 ∧ t = 101)
    (start := 200) (v := 101) (t := 101) (R := 101) (h := log stillAsks)
    (fun l h => ?_) rfl (store_agrees stillAsks_unchanged stillAsks_at_101) ⟨rfl, rfl⟩ (by decide)
    fun _ _ _ R' from_ to_ => ?_
  · cases h
    exact ⟨200, Nat.le_refl _, fun _ _ h _ => Nat.le_of_eq h.1⟩
  · obtain rfl : R' = 101 := Nat.le_antisymm to_ from_
    refine not_in_of_this (fun e hr => ?_) fun u h => ?_
    · exact (Option.some.inj (stillAsks_unchanged.rules_of_rule (fun _ k => k) hr)).symm
    · have := List.mem_singleton.1 ((stillAsks_at_101 _ _).1 h)
      obtain rfl := (Prod.mk.inj this).2
      simp [alice, mallory]

/-- The hypotheses of `retired_fact_is_not_read` hold together. -/
theorem retired_fact_instance :
    ¬ (snapshot (log stillAsks) 101).facts malloryMember.1 malloryMember.2 := by
  refine retired_fact_is_not_read (acked := fun r t => r = 101 ∧ t = 101)
    (start := 200) (x := ⟨101, [.retire malloryMember]⟩) (t := 101)
    (m := moment 101 (store declared [(members eng, alice)])) (r := asks)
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

/-- A reader lost by namespace versions: `team` is retired at 20, which is
acknowledged at instant 20, and alice asks at 200. -/
theorem namespace_former_reader_is_refused :
    serve reader 10 (moment 35 teamAt35) asks = none := by
  refine former_reader_is_refused (acked := fun r t => r = 20 ∧ t = 20)
    (start := 200) (v := 20) (t := 20) (R := 35) (h := log e18)
    (fun l h => ?_) rfl (teamAt35_reflects.completes e18_consistent.oneVersion) ⟨rfl, rfl⟩
    (by decide) fun _ _ _ R' from_ _ => ?_
  · cases h
    exact ⟨200, Nat.le_refl _, fun _ _ h _ => h.1 ▸ by decide⟩
  · refine not_in_of_this (fun e hr => ?_) fun u h => (e18_orphaned R' from_ u h).elim
    exact (Option.some.inj (e18_recreated.rules_of_rule hr)).symm

/-- A1 can be met along with the guarantees, by the piece's calls on a store that
reads one view, one of them a member verdict. -/
theorem one_view_is_met :
    ∃ calls, Meets calls ∧ OneView calls (fun _ => doc facts) ∧
      ∃ c, calls c ∧ c.result = .member 1 := by
  have m := Service.meets
  have through : (evaluate (store rules facts) 10 ⟨members eng, alice, none⟩ 1).result =
      .member 1 := by decide
  let calls : Call → Prop := fun c => Service.Calls c ∧ ∀ R, c.revision = some R → c.reads = doc facts
  have completes : (doc facts).Completes (store rules facts).answers.reads := by
    refine store_completes (fun _ => rfl) (fun _ _ => Iff.rfl) fun n s mem => ?_
    simp [facts] at mem
    rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  let c := checkedCall (store rules facts) 10 ⟨members eng, alice, none⟩ (asks).question 1 true
    (doc facts) (completes_of_reads completes _)
  refine ⟨calls, ⟨fun c h => m.sound c h.1, fun c h => m.complete c h.1,
    fun c h => m.grounded c h.1, fun c h => m.latest c h.1, fun c h => m.noGuesses c h.1,
    fun c h => m.decides c h.1, fun c h => m.saysWhenToRetry c h.1⟩, fun c h => h.2, c,
    ⟨.inl ⟨_, _, _, _, _, _, _, _, through, rfl⟩, fun _ _ => rfl⟩, ?_⟩
  change (combined (store rules facts) (evaluate (store rules facts) 10 ⟨members eng, alice, none⟩ 1)
    (evaluate (store rules facts) 10 (asks).question 1)).result = .member 1
  refine (combined_verdict (.inl rfl)).2 ?_
  decide

end SungmaCheck.ServiceCases
