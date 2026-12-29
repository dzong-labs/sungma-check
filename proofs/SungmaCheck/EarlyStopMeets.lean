import SungmaCheck.EarlyStopWalk

/-!
# The evaluator that stops early meets the guarantees

Its calls over every store with finitely many facts and live relations, with fuel
enough for them, meet `Meets`, and over any store and fuel all of it but G9. A
verdict of its and one of the reference evaluator on the same question are the
same.
-/

namespace SungmaCheck.EarlyStop

open Guarantees Evaluator

/-! ## What the reads made gave -/

/-- `St`, with every read outside `D` giving nothing. -/
def asRead (St : Store) (D : List ReadMade) : Store where
  rule n := if .rule n ∈ D then St.rule n else .failed
  facts n := if .facts n ∈ D then St.facts n else .failed

/-- What the reads made gave, one not made being unknown. -/
def made (St : Store) (D : List ReadMade) : Reads := (asRead St D).answers.reads

/-- `made`, with a skipped read counting as what it would have returned, `S`, as
`Call.got` has it. A fact is unjudged when a relation it refers to was read and
not known. -/
def got (St : Store) (D : List ReadMade) (S : Snapshot) : Reads where
  rule n := if .rule n ∈ D then (made St D).rule n else some (S.rule n)
  facts n := if .facts n ∈ D then
      ((made St D).facts n).map fun f s => f s ∧ (¬ (made St D).unjudged n s ∨ S.facts n s ∨
        ∃ r ∈ refersTo n s, .rule r ∈ D ∧ St.answers.rule r = none)
    else some (S.facts n)
  unjudged n s := ∃ r ∈ refersTo n s, .rule r ∈ D ∧ St.answers.rule r = none

section
variable {St : Store} {D : List ReadMade} {S : Snapshot}

theorem made_rule {n : Subjectset} (read : .rule n ∈ D) : (made St D).rule n = St.answers.rule n := by
  simp [made, Answers.reads, Store.answers, asRead, read]

theorem passes_read {r : Subjectset} {w : Nat} (read : .rule r ∈ D) :
    (asRead St D).passes w r = St.passes w r := by
  simp [Store.passes, asRead, read]

theorem passes_unread {r : Subjectset} {w : Nat} (no : .rule r ∉ D) :
    (asRead St D).passes w r = none := by
  simp [Store.passes, asRead, no, Read.known]

theorem passes_unknown {r : Subjectset} {w : Nat} : St.passes w r = none ↔ St.answers.rule r = none := by
  simp [Store.passes, Store.answers]

theorem may_asRead {n : Subjectset} {f : Subject × Nat} :
    (asRead St D).mayCount n f = true ↔ ¬ Dead St D n f := by
  simp only [Store.mayCount, List.all_eq_true, bne_iff_ne, Dead]
  constructor
  · rintro all ⟨r, refers, read, no⟩
    exact all r refers ((passes_read read).trans no)
  · intro none_ r refers no
    by_cases read : .rule r ∈ D
    · exact none_ ⟨r, refers, read, (passes_read read).symm.trans no⟩
    · rw [passes_unread read] at no
      cases no

theorem counts_asRead {n : Subjectset} {f : Subject × Nat} :
    (asRead St D).counts n f = true ↔ Counts St D n f := by
  simp only [Store.counts, List.all_eq_true, beq_iff_eq, Counts]
  refine forall_congr' fun r => forall_congr' fun _ => ?_
  by_cases read : .rule r ∈ D
  · simp [passes_read read, read]
  · simp [passes_unread read, read]

/-- What a store's answers say of the facts under `n`, by the stored ones. -/
theorem answers_facts {n : Subjectset} {l : List (Subject × Nat)}
    (known : (St.facts n).known = some l) :
    ∃ f, St.answers.reads.facts n = some f ∧
      (∀ s, f s ↔ ∃ w, (s, w) ∈ l ∧ St.mayCount n (s, w) = true) ∧
      ∀ s, St.answers.reads.unjudged n s ↔ f s ∧ ¬ ∃ w, (s, w) ∈ l ∧ St.counts n (s, w) = true := by
  refine ⟨fun s => s ∈ (l.filter (St.mayCount n)).map Prod.fst,
    by simp [Answers.reads, Store.answers, known], fun s => ?_, fun s => ?_⟩
  · simp
  · simp only [Answers.reads, Store.answers, known, Option.getD_some, Bool.and_eq_true,
      List.any_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq, List.mem_map]
    refine and_congr Iff.rfl ⟨?_, ?_⟩
    · rintro none_ ⟨w, mem, counts⟩
      exact none_ (s, w) mem ⟨rfl, counts⟩
    · rintro none_ ⟨_, w⟩ mem ⟨rfl, counts⟩
      exact none_ ⟨w, mem, counts⟩

/-- What `made` says of the facts under `n`, by the stored ones. -/
theorem made_facts {n : Subjectset} {l : List (Subject × Nat)} (read : .facts n ∈ D)
    (known : (St.facts n).known = some l) :
    ∃ f, (made St D).facts n = some f ∧ (∀ s, f s ↔ ∃ w, (s, w) ∈ l ∧ ¬ Dead St D n (s, w)) ∧
      ∀ s, (made St D).unjudged n s ↔ f s ∧ ¬ ∃ w, (s, w) ∈ l ∧ Counts St D n (s, w) := by
  simpa only [made, may_asRead, counts_asRead] using
    answers_facts (St := asRead St D) (by simpa [asRead, read] using known)

theorem made_facts_unknown {n : Subjectset} (read : .facts n ∈ D)
    (unknown : (St.facts n).known = none) : (made St D).facts n = none := by
  have same : ((asRead St D).facts n).known = none := by simpa [asRead, read] using unknown
  simp [made, Answers.reads, Store.answers, same]

theorem got_fits : Fits St D (got St D S) := by
  refine ⟨fun n read => by simp [got, read, made_rule read], fun n read unknown => ?_,
    fun n l read known => ?_⟩
  · simp [got, read, made_facts_unknown read unknown]
  obtain ⟨f, facts, stored, unjudged⟩ := made_facts read known
  refine ⟨fun s => f s ∧ (¬ (made St D).unjudged n s ∨ S.facts n s ∨
      ∃ r ∈ refersTo n s, .rule r ∈ D ∧ St.answers.rule r = none),
    by simp [got, read, facts], fun s w mem counts => ?_, fun s w mem may => ?_, fun s h => ?_,
    fun s h judged all => ?_⟩
  · have alive : ¬ Dead St D n (s, w) := fun ⟨r, refers, _, no⟩ =>
      absurd ((counts r refers).2.symm.trans no) (by simp)
    refine ⟨⟨(stored s).2 ⟨w, mem, alive⟩, .inl fun u => ((unjudged s).1 u).2 ⟨w, mem, counts⟩⟩, ?_⟩
    rintro ⟨r, refers, _, unknown⟩
    cases (counts r refers).2.symm.trans (passes_unknown.2 unknown)
  · have alive : ¬ Dead St D n (s, w) := fun ⟨r, refers, _, no⟩ => (may r refers).2 no
    refine ⟨(stored s).2 ⟨w, mem, alive⟩, ?_⟩
    by_cases lost : ∃ r ∈ refersTo n s, .rule r ∈ D ∧ St.answers.rule r = none
    · exact .inr (.inr lost)
    refine .inl fun u => ((unjudged s).1 u).2 ⟨w, mem, fun r refers => ⟨(may r refers).1, ?_⟩⟩
    cases passes : St.passes w r with
    | none => exact (lost ⟨r, refers, (may r refers).1, passes_unknown.1 passes⟩).elim
    | some b =>
      cases b with
      | false => exact ((may r refers).2 passes).elim
      | true => rfl
  · exact (stored s).1 h.1
  · obtain ⟨w, mem, alive⟩ := (stored s).1 h.1
    have may := (all w mem).resolve_right alive
    refine ⟨w, mem, fun r refers => ⟨(may r refers).1, ?_⟩⟩
    cases passes : St.passes w r with
    | none => exact (judged ⟨r, refers, (may r refers).1, passes_unknown.1 passes⟩).elim
    | some b =>
      cases b with
      | false => exact ((may r refers).2 passes).elim
      | true => rfl

theorem got_judged : (got St D S).Judged := by
  intro n f s _ _ unknown
  obtain ⟨r, refers, none_⟩ := refers_unknown unknown
  simp only [got] at none_ ⊢
  split at none_
  next read => exact ⟨r, refers, read, made_rule (St := St) read ▸ none_⟩
  next => cases none_

/-- A snapshot that holds what counts by the reads made, and nothing they rule
out, completes `got`. -/
theorem completes_got (rules : ∀ n r, (made St D).rule n = some r → S.rule n = r)
    (within : ∀ n f, (made St D).facts n = some f → ∀ s, S.facts n s → f s)
    (counted : ∀ n f, (made St D).facts n = some f → ∀ s, f s → ¬ (made St D).unjudged n s →
      S.facts n s)
    (live : ∀ n m, S.Counted n (.set m) → S.rule m = none → False) :
    S.Completes (got St D S) := by
  refine ⟨fun n r h => ?_, fun n f h s => ?_, fun n m c none_ => (live n m c none_).elim⟩
  · simp only [got] at h
    split at h
    · exact rules n r h
    · exact Option.some.inj h
  · simp only [got] at h ⊢
    split at h
    · obtain ⟨g, facts, rfl⟩ := Option.map_eq_some_iff.1 h
      refine ⟨fun k => ⟨within n g facts s k, .inr (.inl k)⟩, fun k judged => ?_⟩
      rcases k.2 with k' | k' | k'
      · exact counted n g facts s k.1 k'
      · exact k'
      · exact (judged k').elim
    · cases h
      exact ⟨id, fun k _ => k⟩

theorem made_fits : Fits St D (made St D) := by
  refine ⟨fun n r => made_rule r, fun n r u => made_facts_unknown r u, fun n l read known => ?_⟩
  obtain ⟨f, facts, stored, unj⟩ := made_facts read known
  refine ⟨f, facts, fun s w mem c => ?_, fun s w mem may => ?_, fun s h => (stored s).1 h,
    fun s h j _ => Classical.not_not.1 fun no => j ((unj s).2 ⟨h, no⟩)⟩
  · exact ⟨(stored s).2 ⟨w, mem, fun ⟨r, a, _, no⟩ => by cases (c r a).2.symm.trans no⟩,
      fun u => ((unj s).1 u).2 ⟨w, mem, c⟩⟩
  · exact (stored s).2 ⟨w, mem, fun ⟨r, a, _, no⟩ => (may r a).2 no⟩

/-- A completion of what the reads made gave has no orphan among the facts that
count. -/
theorem completion_has_no_orphan (c : S.Completes (made St D)) {n m : Subjectset}
    (counted : S.Counted n (.set m)) : (S.rule m).isSome := by
  refine Option.isSome_iff_ne_none.2 fun none_ => ?_
  obtain ⟨f, h, mem, judged⟩ := c.live n m counted none_
  obtain ⟨l, read, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨e, is⟩ := (judged_live read mem (Bool.eq_false_iff.2 judged)).1 m
    (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  cases none_.symm.trans (c.rule m _ is)

theorem completes_got_of_made (c : S.Completes (made St D)) : S.Completes (got St D S) :=
  completes_got c.rule (fun n f h s => (c.facts n f h s).1) (fun n f h s => (c.facts n f h s).2)
    fun _ _ counted none_ => by simpa [none_] using completion_has_no_orphan c counted

/-- What completes the store's own answers, taken whole, is such a snapshot. -/
theorem completes_got_of_answers (c : S.Completes St.answers.reads) :
    S.Completes (got St D S) := by
  have may : ∀ n f, St.mayCount n f = true → (asRead St D).mayCount n f = true := by
    intro n f h
    refine may_asRead.2 fun ⟨r, refers, _, no⟩ => ?_
    exact bne_iff_ne.1 (List.all_eq_true.1 h r refers) no
  have counts : ∀ n f, Counts St D n f → St.counts n f = true := fun n f h =>
    List.all_eq_true.2 fun r refers => beq_iff_eq.2 (h r refers).2
  have readable : ∀ n f, (made St D).facts n = some f → .facts n ∈ D := by
    intro n f h
    refine Classical.not_not.1 fun no => ?_
    simp [made, Answers.reads, Store.answers, asRead, no, Read.known] at h
  refine completes_got (fun n r h => ?_) (fun n f h s k => ?_) (fun n f h s k judged => ?_)
    fun n m counted none_ => ?_
  · refine c.rule n r ?_
    by_cases read : .rule n ∈ D
    · rwa [made_rule read] at h
    · simp [made, Answers.reads, Store.answers, asRead, read, Read.known] at h
  · have read := readable n f h
    cases known : (St.facts n).known with
    | none => cases h.symm.trans (made_facts_unknown read known)
    | some l =>
      obtain ⟨g, facts, stored, _⟩ := made_facts read known
      cases h.symm.trans facts
      obtain ⟨g, all, mem, _⟩ := answers_facts known
      obtain ⟨w, listed, may'⟩ := (mem s).1 ((c.facts n g all s).1 k)
      exact (stored s).2 ⟨w, listed, may_asRead.1 (may n _ may')⟩
  · have read := readable n f h
    cases known : (St.facts n).known with
    | none => cases h.symm.trans (made_facts_unknown read known)
    | some l =>
      obtain ⟨g, facts, _, unjudged⟩ := made_facts read known
      cases h.symm.trans facts
      obtain ⟨w, listed, counted⟩ := Classical.not_not.1 fun no => judged ((unjudged s).2 ⟨k, no⟩)
      obtain ⟨g, all, mem, unj⟩ := answers_facts known
      have counted := counts n _ counted
      refine (c.facts n g all s).2 ((mem s).2 ⟨w, listed, List.all_eq_true.2 fun r refers => ?_⟩)
        fun u => ((unj s).1 u).2 ⟨w, listed, counted⟩
      exact bne_iff_ne.2 (by rw [beq_iff_eq.1 (List.all_eq_true.1 counted r refers)]; simp)
  · obtain ⟨f, h, mem, judged⟩ := c.live n m counted none_
    obtain ⟨l, read, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨e, is⟩ := (judged_live read mem (Bool.eq_false_iff.2 judged)).1 m
      (List.mem_cons_of_mem _ (List.mem_singleton_self _))
    cases none_.symm.trans (c.rule m _ is)

end

/-! ## The outcome -/

variable (St : Store) (limit fuel : Nat) (q : Question) (R : Nat)

/-- The walk an evaluation makes. -/
def walked_ : Except Stop Ref × State := run (visit St limit q.subject fuel 0 q.set) {}

theorem evaluate_eq (late : ¬ ahead q R = true) :
    evaluate St limit fuel q R =
      let (r, σ) := walked_ St limit fuel q
      let error : Outcome := ⟨.error (failed St σ.reads), [], σ.reads, none, σ.walked⟩
      match r with
      | .ok (.lit (.yes g), _) => ⟨.member R, g, σ.reads, none, σ.walked⟩
      | .ok (.lit .no, _) => ⟨.notMember R, [], σ.reads, none, σ.walked⟩
      | .ok _ => error
      | .error stop => { error with stopped := some stop } := by
  simp only [evaluate, ite_eq_right late]
  rfl

theorem evaluate_late (late : ahead q R = true) :
    evaluate St limit fuel q R = ⟨.error true, [], [], none, []⟩ := by
  simp only [evaluate, ite_eq_left late]

theorem evaluate_reads (late : ¬ ahead q R = true) :
    (evaluate St limit fuel q R).reads = (walked_ St limit fuel q).2.reads ∧
      (evaluate St limit fuel q R).walked = (walked_ St limit fuel q).2.walked := by
  rw [evaluate_eq St limit fuel q R late]
  dsimp only
  split <;> exact ⟨rfl, rfl⟩

theorem safe_empty {W : Subjectset → Prop} : Safe W {} :=
  ⟨List.nodup_nil, List.nodup_nil, fun _ h => (List.not_mem_nil h).elim,
    fun _ h => (List.not_mem_nil h).elim, List.nodup_nil⟩

theorem walk_keeps :
    Safe (Live St q.set) (walked_ St limit fuel q).2 ∧
      match (walked_ St limit fuel q).1 with
      | .ok _ => (walked_ St limit fuel q).2.opened = []
      | .error e => Stops St q.set limit [] fuel q.set e := by
  have kept := keeps_visit St q.set limit q.subject fuel 0 q.set .root [] {} rfl safe_empty
  refine ⟨kept.1, ?_⟩
  have after := kept.2
  unfold walked_
  cases how : (run (visit St limit q.subject fuel 0 q.set) {}).1 <;> simp only [how] at after ⊢ <;>
    exact after

/-- No read is made twice and no subjectset is walked twice. -/
theorem reads_and_walks_once : (evaluate St limit fuel q R).reads.Nodup ∧ (evaluate St limit fuel q R).walked.Nodup := by
  by_cases late : ahead q R = true
  · rw [evaluate_late St limit fuel q R late]
    exact ⟨List.nodup_nil, List.nodup_nil⟩
  have safe := (walk_keeps St limit fuel q).1
  have out := evaluate_reads St limit fuel q R late
  rw [out.1, out.2]
  exact ⟨safe.reads, safe.walked⟩

/-- So the walk is of no more subjectsets than the finite store allows. -/
theorem walked_bounded (fin : Finite St) :
    (evaluate St limit fuel q R).walked.length ≤ fin.bound q.set := by
  by_cases late : ahead q R = true
  · rw [evaluate_late St limit fuel q R late]
    exact Nat.zero_le _
  have safe := (walk_keeps St limit fuel q).1
  rw [(evaluate_reads St limit fuel q R late).2]
  have sub : (walked_ St limit fuel q).2.walked ⊆ fin.subjectsets q.set := by
    intro m hm
    obtain ⟨⟨d, path⟩, e, k, rule⟩ := safe.live m hm
    exact List.mem_flatMap.2 ⟨_, fin.path_object q.set path,
      List.mem_map.2 ⟨_, fin.mem_relations _ _ _ rule, rfl⟩⟩
  have a := safe.walked.length_le_of_subset sub
  have b := fin.length_subjectsets q.set
  omega

/-- The limit is reported only after a path of more than `limit` fact steps from
the question's subjectset. -/
theorem limited_path (limited : (evaluate St limit fuel q R).stopped = some .limit) :
    ∃ m d, limit < d ∧ Path St q.set m d := by
  by_cases late : ahead q R = true
  · rw [evaluate_late St limit fuel q R late] at limited
    cases limited
  have stops := (walk_keeps St limit fuel q).2
  rw [evaluate_eq St limit fuel q R late] at limited
  dsimp only at limited
  split at limited <;> try cases limited
  next h =>
    rw [h] at stops
    exact stops

/-- Over a finite store, fuel enough for it never runs out. -/
theorem never_stuck (fin : Finite St) (enough : fin.bound q.set ≤ fuel) :
    (evaluate St limit fuel q R).stopped ≠ some .fuel := by
  by_cases late : ahead q R = true
  · rw [evaluate_late St limit fuel q R late]
    simp
  have stops := (walk_keeps St limit fuel q).2
  rw [evaluate_eq St limit fuel q R late]
  dsimp only
  intro stuck
  split at stuck <;> cases stuck
  next h =>
    rw [h] at stops
    exact (stops fin ⟨enough, by simp, List.mem_cons_self⟩).elim

/-- The outcome rests only on the reads it reports. -/
theorem only_reads_made (Tt : Store) (same : Same St Tt (evaluate St limit fuel q R).reads) :
    evaluate Tt limit fuel q R = evaluate St limit fuel q R := by
  by_cases late : ahead q R = true
  · rw [evaluate_late St limit fuel q R late, evaluate_late Tt limit fuel q R late]
  have walk : walked_ Tt limit fuel q = walked_ St limit fuel q :=
    follows_visit same limit q.subject fuel 0 q.set {} fun r hr =>
      (evaluate_reads St limit fuel q R late).1 ▸ hr
  have reads : failed Tt (walked_ St limit fuel q).2.reads =
      failed St (walked_ St limit fuel q).2.reads := by
    unfold failed
    rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    refine exists_congr fun r => and_congr_right fun hr => ?_
    have mem : r ∈ (evaluate St limit fuel q R).reads := (evaluate_reads St limit fuel q R late).1 ▸ hr
    cases r with
    | rule n => simp only [same.rule n mem]
    | facts n => simp only [same.facts n mem]
  rw [evaluate_eq St limit fuel q R late, evaluate_eq Tt limit fuel q R late, walk]
  simp only [reads]

/-- That path is one through what the reads made gave. -/
theorem limited_path_read (limited : (evaluate St limit fuel q R).stopped = some .limit) :
    ∃ m d, limit < d ∧ Path (asRead St (evaluate St limit fuel q R).reads) q.set m d := by
  refine limited_path _ limit fuel q R ?_
  rwa [only_reads_made St limit fuel q R (asRead St _)
    ⟨fun _ h => ite_eq_left h, fun _ h => ite_eq_left h⟩]

/-! ## What the result says -/

/-- What a result of `evaluate` says about the reads made, `Q` being any that
give what they did. -/
structure Says (Q : Reads) : Prop where
  member : ∀ T, (evaluate St limit fuel q R).result = .member T →
    T = R ∧ q.Accepts R ∧ (evaluate St limit fuel q R).stopped = none ∧
      Q.DecidedIn q.set q.subject ∧ Q.Cites q.set q.subject (evaluate St limit fuel q R).grounds
  notMember : ∀ T, (evaluate St limit fuel q R).result = .notMember T →
    T = R ∧ q.Accepts R ∧ (evaluate St limit fuel q R).stopped = none ∧
      Q.DecidedOut q.set q.subject
  decides : Q.Decides q.set q.subject → q.Accepts R →
    (evaluate St limit fuel q R).stopped = none →
    (evaluate St limit fuel q R).result.AnswersAt R
  retry : ∀ again, (evaluate St limit fuel q R).result = .error again →
    (again = true ↔ failed St (evaluate St limit fuel q R).reads = true ∨ ¬ q.Accepts R)

theorem cites_of_cert {Q : Reads} {s : Subject} {n : Subjectset} {g : FactList}
    (cert : Cert Q s n g) : Q.Cites n s g := by
  refine ⟨fun f hf => (cert.1 f hf).2, fun S c => ?_⟩
  have own := cert.2 g fun _ h => h
  rcases own with no | ⟨e, hr, holds⟩
  · cases no.1
  refine ⟨fun f hf => Reads.counted_of_least c (cert.1 f hf), e, c.rule _ _ hr, ?_⟩
  refine Snapshot.holds_mono (S := (onlyReads Q g).least) (T := S.restrict g)
    (fun _ _ => Reads.rule_of_least c) (fun m t h => ?_) (Reads.upper_le_upper c) holds
  obtain ⟨_, f, hf, inF⟩ := h
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 hf
  exact ⟨(Reads.counted_of_least c (cert.1 (m, t) inF.1.2)).1, inF.1.2⟩

theorem says (Q : Reads) (fits : Fits St (evaluate St limit fuel q R).reads Q) :
    Says St limit fuel q R Q := by
  have accepts := accepts_iff q R
  by_cases late : ahead q R = true
  · have eq := evaluate_late St limit fuel q R late
    have no : ¬ q.Accepts R := fun h => accepts.1 h late
    refine ⟨fun T h => ?_, fun T h => ?_, fun _ h => (no h).elim, fun again h => ?_⟩
    · rw [eq] at h; cases h
    · rw [eq] at h; cases h
    · rw [eq] at h
      cases h
      exact ⟨fun _ => .inr no, fun _ => rfl⟩
  have yes : q.Accepts R := accepts.2 late
  have reads := (evaluate_reads St limit fuel q R late).1
  have errorRetry : ∀ again, Result.error (failed St (walked_ St limit fuel q).2.reads)
      = .error again →
      (again = true ↔ failed St (walked_ St limit fuel q).2.reads = true ∨ ¬ q.Accepts R) := by
    intro again h
    cases h
    exact ⟨.inl, fun h => h.resolve_right (· yes)⟩
  -- What a walk that ends finds at the question's subjectset.
  have found : ∀ r σ, walked_ St limit fuel q = (.ok r, σ) →
      ∃ v, r.1 = .lit v ∧ Exact Q q.subject q.set v ∧
        ∀ g, v = .yes g → Cert Q q.subject q.set g := by
    intro r σ ran
    have inv : Inv Q q.subject {} := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, List.nodup_nil⟩ <;> intro a <;> intros <;>
        contradiction
    have spec := visit_spec (D := (evaluate St limit fuel q R).reads) fits limit fuel 0 q.set {} r σ
      inv ran fun x hx => by
        rw [reads, ran]
        exact hx
    rcases spec.2.1 with var | ⟨v, lit, mem⟩
    · have := spec.2.2.2 var
      obtain ⟨l, low⟩ := Option.isSome_iff_exists.1 this
      exact absurd (spec.2.2.1 l low) (Nat.not_lt_zero _)
    · exact ⟨v, lit, spec.1.inv.sound _ _ mem⟩
  have eq := evaluate_eq St limit fuel q R late
  cases ran : walked_ St limit fuel q with
  | mk r σ =>
    rw [ran] at eq errorRetry reads
    dsimp only at eq errorRetry reads
    cases r with
    | error stop =>
      have no : (evaluate St limit fuel q R).result = .error (failed St σ.reads) ∧
          (evaluate St limit fuel q R).stopped = some stop := by
        rw [eq]
        exact ⟨rfl, rfl⟩
      refine ⟨fun T h => ?_, fun T h => ?_, fun _ _ a => ?_, fun again h => ?_⟩
      · cases no.1.symm.trans h
      · cases no.1.symm.trans h
      · cases a.symm.trans no.2
      · rw [reads]
        exact errorRetry again (no.1.symm.trans h)
    | ok r =>
      obtain ⟨v, lit, exact_, cert⟩ := found r σ ran
      obtain ⟨t, low⟩ := r
      dsimp only at lit
      subst lit
      have isIn : Q.DecidedIn q.set q.subject ↔ den false v := by
        rw [← exact_ false]
        exact ⟨fun h => .inr h, fun h => h.resolve_left fun no => by cases no.1⟩
      have isUp : Q.Upper q.set q.subject ↔ den true v := by
        rw [← exact_ true]
        exact ⟨fun h => h.imp_left fun k => ⟨rfl, k⟩, fun h => h.imp_left And.right⟩
      cases v with
      | yes g =>
        have eq : evaluate St limit fuel q R =
            ⟨.member R, g, σ.reads, none, σ.walked⟩ := eq
        refine ⟨fun T h => ?_, fun T h => ?_, fun _ _ _ => ?_, fun again h => ?_⟩
        · rw [eq] at h ⊢
          cases h
          exact ⟨rfl, yes, rfl, isIn.2 trivial, cites_of_cert (cert g rfl)⟩
        · rw [eq] at h; cases h
        · rw [eq]; exact .inl rfl
        · rw [eq] at h; cases h
      | no =>
        have eq : evaluate St limit fuel q R =
            ⟨.notMember R, [], σ.reads, none, σ.walked⟩ := eq
        refine ⟨fun T h => ?_, fun T h => ?_, fun _ _ _ => ?_, fun again h => ?_⟩
        · rw [eq] at h; cases h
        · rw [eq] at h ⊢
          cases h
          exact ⟨rfl, yes, rfl, fun up => isUp.1 up⟩
        · rw [eq]; exact .inr rfl
        · rw [eq] at h; cases h
      | unknown =>
        have eq : evaluate St limit fuel q R =
            ⟨.error (failed St σ.reads), [], σ.reads, none, σ.walked⟩ := eq
        refine ⟨fun T h => ?_, fun T h => ?_, fun decides _ _ => ?_, fun again h => ?_⟩
        · rw [eq] at h; cases h
        · rw [eq] at h; cases h
        · rcases decides with h | h
          · exact (Bool.false_ne_true (isIn.1 h)).elim
          · exact (h (isUp.2 rfl)).elim
        · rw [reads]
          rw [eq] at h
          exact errorRetry again h

/-- Member and not member rest on the reads made alone, and so does the
derivation the grounds are cited from. -/
theorem verdicts_from_reads_made :
    let out := evaluate St limit fuel q R
    let Q := made St out.reads
    (∀ T, out.result = .member T → Q.Cites q.set q.subject out.grounds ∧
      ∀ S : Snapshot, S.Completes Q → S.In q.set q.subject) ∧
    (∀ T, out.result = .notMember T → ∀ S : Snapshot, S.Completes Q → S.Out q.set q.subject) := by
  have sound := says St limit fuel q R _ made_fits
  exact ⟨fun T h => ⟨(sound.member T h).2.2.2.2,
      fun _ c => Reads.decidedIn_in c (sound.member T h).2.2.2.1⟩,
    fun T h _ c => Reads.decidedOut_out c (sound.notMember T h).2.2.2⟩

/-! ## Calls -/

theorem got_of_all_known {St : Store} {D : List ReadMade} {S : Snapshot}
    (no_failed : ¬ failed St D = true) (no_bad : ¬ bad St D = true)
    (c : S.Completes (got St D S)) : got St D S = .of S := by
  have known : ∀ {α : Type} (x : Read α), x.isFailed = false → x.isBad = false →
      ∃ v, x.known = some v := by
    intro α x f b
    cases x with
    | ok v => exact ⟨v, rfl⟩
    | failed => cases f
    | bad => cases b
  simp only [failed, bad, Bool.not_eq_true, List.any_eq_false] at no_failed no_bad
  have rules : ∀ n, .rule n ∈ D → ∃ v, St.answers.rule n = some v := by
    intro n read
    obtain ⟨v, h⟩ := known (St.rule n) (no_failed _ read) (no_bad _ read)
    exact ⟨_, by simp [Store.answers, h]; rfl⟩
  have judged : ∀ n s, ¬ (got St D S).unjudged n s := by
    rintro n s ⟨r, _, read, none_⟩
    obtain ⟨v, h⟩ := rules r read
    cases none_.symm.trans h
  unfold Reads.of
  have rule : (got St D S).rule = fun n => some (S.rule n) := by
    funext n
    by_cases read : .rule n ∈ D
    · obtain ⟨v, h⟩ := rules n read
      have is : (got St D S).rule n = some v := by simp [got, read, made_rule read, h]
      rw [is, c.rule n v is]
    · simp [got, read]
  have facts : (got St D S).facts = fun n => some (S.facts n) := by
    funext n
    obtain ⟨f, is⟩ : ∃ f, (got St D S).facts n = some f := by
      by_cases read : .facts n ∈ D
      · obtain ⟨l, h⟩ := known (St.facts n) (no_failed _ read) (no_bad _ read)
        obtain ⟨f, facts, _⟩ := made_facts (D := D) read h
        exact ⟨_, by simp [got, read, facts]; rfl⟩
      · exact ⟨S.facts n, by simp [got, read]⟩
    rw [is, c.facts_eq is (judged n)]
  have unjudged : (got St D S).unjudged = fun _ _ => False := by
    funext n s
    exact propext ⟨judged n s, False.elim⟩
  generalize got St D S = P at rule facts unjudged ⊢
  cases P
  simp_all

/-- The call an evaluation makes. `recorded` says whether the event was, and `S`
fills in what the reads not made, and those that gave no answer, would have
returned. -/
def call (recorded : Bool) (S : Snapshot)
    (completes : S.Completes (made St (evaluate St limit fuel q R).reads)) : Call where
  question := q
  revision := some R
  reads := S
  got := got St (evaluate St limit fuel q R).reads S
  completes := completes_got_of_made completes
  judged := got_judged
  failedRead := failed St (evaluate St limit fuel q R).reads = true
  badData := bad St (evaluate St limit fuel q R).reads = true
  unknown no_failed no_bad := got_of_all_known no_failed no_bad (completes_got_of_made completes)
  limited := (evaluate St limit fuel q R).stopped = some .limit
  recorded := recorded = true
  result := if recorded then (evaluate St limit fuel q R).result else .error true
  grounds := (evaluate St limit fuel q R).grounds

/-- Every call the evaluator can make, over any store and with any fuel. -/
def AnyCalls (c : Call) : Prop :=
  ∃ St limit fuel q R recorded S completes, c = call St limit fuel q R recorded S completes

/-- Those over a finite store, with fuel enough for it. -/
def Calls (c : Call) : Prop :=
  ∃ St limit fuel q R recorded S completes, (∃ fin : Finite St, fin.bound q.set ≤ fuel) ∧
    c = call St limit fuel q R recorded S completes

/-- Whatever the store and the fuel, the calls meet G1, G2, G3, G4, G6 and
G14. -/
theorem meets_but_decides : Guarantees.Sound AnyCalls ∧ Complete AnyCalls ∧ Grounded AnyCalls ∧
    Latest AnyCalls ∧ NoGuesses AnyCalls ∧ SaysWhenToRetry AnyCalls := by
  have facts : ∀ c, AnyCalls c →
      (∀ T, c.result = .member T → (c.revision = some T ∧ c.question.Accepts T) ∧ ¬ c.limited ∧
        c.recorded ∧ c.got.DecidedIn c.question.set c.question.subject ∧ c.Cites) ∧
      (∀ T, c.result = .notMember T → (c.revision = some T ∧ c.question.Accepts T) ∧
        ¬ c.limited ∧ c.recorded ∧ c.got.DecidedOut c.question.set c.question.subject) := by
    rintro _ ⟨St, limit, fuel, q, R, recorded, S, completes, rfl⟩
    have sound := says St limit fuel q R _ (got_fits (S := S))
    refine ⟨fun T h => ?_, fun T h => ?_⟩
    · obtain ⟨rec, h⟩ := verdict_recorded (.inl rfl) h
      obtain ⟨rfl, accepts, limit, isIn, cites⟩ := sound.member T h
      exact ⟨⟨rfl, accepts⟩, by simp [call, limit], rec, isIn, cites⟩
    · obtain ⟨rec, h⟩ := verdict_recorded (.inr rfl) h
      obtain ⟨rfl, accepts, limit, isOut⟩ := sound.notMember T h
      exact ⟨⟨rfl, accepts⟩, by simp [call, limit], rec, isOut⟩
  obtain ⟨g1, g2, g3, g4, g6⟩ := meets_of_verdicts facts
  refine ⟨g1, g2, g3, g4, g6, ?_⟩
  rintro _ ⟨St, limit, fuel, q, R, recorded, S, completes, rfl⟩ again h
  have accepts : (call St limit fuel q R recorded S completes).Accepts ↔ q.Accepts R :=
    ⟨fun ⟨_, at_, accepts⟩ => by cases at_; exact accepts, fun accepts => ⟨R, rfl, accepts⟩⟩
  rw [accepts]
  change (again = true ↔ failed St (evaluate St limit fuel q R).reads = true ∨ ¬ q.Accepts R ∨
    ¬ recorded = true)
  change (if recorded then (evaluate St limit fuel q R).result else .error true) = .error again at h
  cases recorded with
  | true =>
    rw [(says St limit fuel q R _ (got_fits (S := S))).retry again h]
    simp
  | false =>
    cases h
    simp

/-- The evaluator's calls meet G1, G2, G3, G4, G6, G9 and G14, over every finite
store, limit, question and revision. -/
theorem meets : Meets Calls := by
  obtain ⟨g1, g2, g3, g4, g6, g14⟩ := meets_but_decides
  have any : ∀ c, Calls c → AnyCalls c :=
    fun _ ⟨St, limit, fuel, q, R, recorded, S, completes, _, is⟩ =>
      ⟨St, limit, fuel, q, R, recorded, S, completes, is⟩
  refine ⟨fun c h => g1 c (any c h), fun c h => g2 c (any c h), fun c h => g3 c (any c h),
    fun c h => g4 c (any c h), fun c h => g6 c (any c h), ?_, fun c h => g14 c (any c h)⟩
  rintro _ ⟨St, limit, fuel, q, R, recorded, S, completes, ⟨fin, enough⟩, rfl⟩ T decides chosen
    accepts limited recorded_
  cases chosen
  have was : recorded = true := recorded_
  change (if recorded then (evaluate St limit fuel q R).result else .error true).AnswersAt R
  rw [was]
  exact (says St limit fuel q R _ got_fits).decides decides accepts
    (by
      cases h : (evaluate St limit fuel q R).stopped with
      | none => rfl
      | some stop =>
        cases stop with
        | limit => exact (limited h).elim
        | fuel => exact (never_stuck St limit fuel q R fin enough h).elim)

/-- A finite store has calls. -/
theorem has_call (fin : Finite St) (enough : fin.bound q.set ≤ fuel) (recorded : Bool) :
    ∃ S completes, Calls (call St limit fuel q R recorded S completes) :=
  ⟨_, (made St (evaluate St limit fuel q R).reads).least_completes, St, limit, fuel, q, R, recorded,
    _, _, ⟨fin, enough⟩, rfl⟩

/-- Where both give a verdict, it is the reference evaluator's. Its limit is on
subjectsets followed, and needn't be this one's. -/
theorem agrees_with_reference (limit' : Nat) {T U : Nat}
    (ours : (evaluate St limit fuel q R).result.AnswersAt T)
    (theirs : (Evaluator.evaluate St limit' q R).result.AnswersAt U) :
    (evaluate St limit fuel q R).result = (Evaluator.evaluate St limit' q R).result := by
  have whole := St.answers.reads.least_completes
  let S := St.answers.reads.least
  have sound := says St limit fuel q R _ (got_fits (S := S))
  have completes : S.Completes (got St (evaluate St limit fuel q R).reads S) :=
    completes_got_of_answers whole
  have reference : Evaluator.Calls (Evaluator.call St limit' q R true S
      (Evaluator.completes_of_reads whole _)) := ⟨_, _, _, _, _, _, _, rfl⟩
  rcases ours with ours | ours <;> rcases theirs with theirs | theirs
  · obtain ⟨rfl, _⟩ := sound.member T ours
    rw [ours, theirs, (Evaluator.meets.latest _ reference U (.inl theirs)).1 |> Option.some.inj]
  · have isIn := Reads.decidedIn_in completes (sound.member T ours).2.2.2.1
    exact absurd ⟨isIn, Evaluator.meets.complete _ reference U theirs⟩ (S.not_in_and_out _ _)
  · have isOut := Reads.decidedOut_out completes (sound.notMember T ours).2.2.2
    exact absurd ⟨Evaluator.meets.sound _ reference U theirs, isOut⟩ (S.not_in_and_out _ _)
  · obtain ⟨rfl, _⟩ := sound.notMember T ours
    rw [ours, theirs, (Evaluator.meets.latest _ reference U (.inr theirs)).1 |> Option.some.inj]

end SungmaCheck.EarlyStop
