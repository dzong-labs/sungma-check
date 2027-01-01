/-!
# Runs of a process

What one process that records events did, in order. Its steps may interleave, and
it may stop after any of them. What it records and sends back is left open.
-/

namespace SungmaCheck.Runs

/-- One thing a process did. `E` is what it records and `A` what it sends back. -/
inductive Action (E A : Type) where
  /-- An event, with the next number, is sent to the event store. -/
  | attempt (e : E)
  | acked (e : E)
  /-- Recording failed, or the process gave up. The event may be stored all the same. -/
  | gaveUp (e : E)
  | reply (a : A)

/-- What a kind of process may record and send back. -/
structure Process (E A : Type) where
  id : E → Nat
  number : E → Nat
  /-- The events it may send, their ids and numbers aside. -/
  makes : E → Prop
  replies : List (Action E A) → A → Prop

variable {E A : Type}

/-- The event an action sends to the event store, if it does. -/
def Action.attempted : Action E A → Option E
  | .attempt e => some e
  | _ => none

/-- The events the process tried to record, in order. -/
def events (t : List (Action E A)) : List E := t.filterMap Action.attempted

/-- `e` was sent, and neither acknowledged nor given up on. -/
def Pending (t : List (Action E A)) (e : E) : Prop :=
  .attempt e ∈ t ∧ .acked e ∉ t ∧ .gaveUp e ∉ t

/-- What the process may do after `t`. -/
def Process.Enabled (P : Process E A) (t : List (Action E A)) : Action E A → Prop
  | .attempt e => P.makes e ∧ P.number e = (events t).length ∧ ∀ e' ∈ events t, P.id e' ≠ P.id e
  | .acked e => Pending t e
  | .gaveUp e => Pending t e
  | .reply a => P.replies t a

/-- Each action was enabled by those before it. -/
def Process.Run (P : Process E A) (t : List (Action E A)) : Prop :=
  ∀ before a after, t = before ++ a :: after → P.Enabled before a

/-- A4, for the run `t`: `kept`, what the event store holds later, has every event
it acknowledged, unchanged. -/
def Durable (t : List (Action E A)) (kept : E → Prop) : Prop := ∀ e, .acked e ∈ t → kept e

/-! ## Proofs: runs -/

section
variable {P : Process E A} {t u : List (Action E A)} {a : Action E A} {e : E} {k : Nat}

theorem run_nil : P.Run [] := by
  intro before a after h
  simp at h

/-- The process can stop after any action. -/
theorem Process.Run.stopped (run : P.Run (t ++ u)) : P.Run t :=
  fun before a after h => run before a (after ++ u) (by simp [h])

theorem Process.Run.snoc (run : P.Run t) (next : P.Enabled t a) : P.Run (t ++ [a]) := by
  intro before b after h
  rcases List.eq_nil_or_concat after with rfl | ⟨init, last, rfl⟩
  · obtain ⟨rfl, same⟩ := List.append_inj' h rfl
    cases same
    exact next
  · have h : t ++ [a] = (before ++ b :: init) ++ [last] := by simp [h]
    exact run before b init (List.append_inj' h rfl).1

theorem Process.Run.enabled (run : P.Run t) (mem : a ∈ t) :
    ∃ before after, t = before ++ a :: after ∧ P.Enabled before a :=
  let ⟨before, after, h⟩ := List.append_of_mem mem
  ⟨before, after, h, run before a after h⟩

/-- An event acknowledged or given up on was sent before that. -/
theorem Process.Run.sent (run : P.Run t) (mem : .acked e ∈ t ∨ .gaveUp e ∈ t) :
    .attempt e ∈ t := by
  rcases mem with mem | mem <;> obtain ⟨before, after, h, enabled⟩ := run.enabled mem <;>
    exact h ▸ List.mem_append_left _ enabled.1

/-- No event is both acknowledged and given up on. -/
theorem Process.Run.not_both (run : P.Run t) (acked : .acked e ∈ t) (gaveUp : .gaveUp e ∈ t) :
    False := by
  obtain ⟨before, after, rfl, pending⟩ := run.enabled acked
  rcases List.mem_append.1 gaveUp with h | h
  · exact pending.2.2 h
  · obtain ⟨first, rest, rfl⟩ := List.append_of_mem ((List.mem_cons.1 h).resolve_left nofun)
    have := run (before ++ .acked e :: first) (.gaveUp e) rest (by simp)
    exact this.2.1 (by simp)

theorem mem_events : e ∈ events t ↔ .attempt e ∈ t := by
  simp only [events, List.mem_filterMap]
  constructor
  · rintro ⟨a, mem, h⟩
    cases a <;> cases h
    exact mem
  · exact fun mem => ⟨_, mem, rfl⟩

/-- Numbers count the attempts from zero, and no id is used twice. -/
theorem Process.Run.numbered (run : P.Run t) :
    (events t).map P.number = List.range (events t).length ∧ ((events t).map P.id).Nodup := by
  suffices ∀ l : List (Action E A), P.Run l.reverse →
      (events l.reverse).map P.number = List.range (events l.reverse).length ∧
        ((events l.reverse).map P.id).Nodup by
    simpa using this t.reverse (by simpa using run)
  intro l
  induction l with
  | nil => simp [events]
  | cons a l ih =>
    intro run
    rw [List.reverse_cons] at run ⊢
    obtain ⟨numbers, ids⟩ := ih run.stopped
    have last := run l.reverse a [] rfl
    cases a with
    | attempt e =>
      obtain ⟨_, number, fresh⟩ := last
      have more : events (l.reverse ++ [.attempt e]) = events l.reverse ++ [e] := by
        simp [events, Action.attempted]
      rw [more]
      refine ⟨by simp [numbers, number, List.range_succ], ?_⟩
      rw [List.map_append, List.nodup_append]
      refine ⟨ids, by simp, fun x hx y hy same => ?_⟩
      obtain ⟨e', mem, rfl⟩ := List.mem_map.1 hx
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
      exact fresh e' mem (same.trans hy)
    | _ =>
      simp only [events, List.filterMap_append, List.filterMap_cons, Action.attempted,
        List.filterMap_nil, List.append_nil] at numbers ids ⊢
      exact ⟨numbers, ids⟩

theorem Process.Run.number_lt (run : P.Run t) (mem : e ∈ events t) :
    P.number e < (events t).length := by
  have := List.mem_map_of_mem (f := P.number) mem
  rwa [run.numbered.1, List.mem_range] at this

/-- G10: one number belongs to one event. -/
theorem number_names_one_event {e₁ e₂ : E} (run : P.Run t) (h₁ : e₁ ∈ events t)
    (h₂ : e₂ ∈ events t) (same : P.number e₁ = P.number e₂) : e₁ = e₂ := by
  have at_ : ∀ i (hi : i < (events t).length), P.number (events t)[i] = i := fun i hi => by
    have := List.getElem_of_eq run.numbered.1 (i := i) (by simpa using hi)
    rwa [List.getElem_map, List.getElem_range] at this
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h₁
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h₂
  rw [at_ i hi, at_ j hj] at same
  subst same
  rfl

/-- G10 with A4: every number below one the process used was used for an event,
and if the event store doesn't hold that event, recording it was given up on or
hadn't ended. -/
theorem gap_is_unrecorded {kept : E → Prop} (run : P.Run t) (a4 : Durable t kept)
    (later : e ∈ events t) (below : k < P.number e) :
    ∃ e₀, e₀ ∈ events t ∧ P.number e₀ = k ∧ (¬ kept e₀ → .gaveUp e₀ ∈ t ∨ Pending t e₀) := by
  have used : k ∈ (events t).map P.number := by
    have : P.number e ∈ (events t).map P.number := List.mem_map_of_mem later
    rw [run.numbered.1, List.mem_range] at this ⊢
    omega
  obtain ⟨e₀, mem, number⟩ := List.mem_map.1 used
  refine ⟨e₀, mem, number, fun missing => Classical.or_iff_not_imp_left.2 fun trying => ?_⟩
  exact ⟨mem_events.1 mem, fun acked => missing (a4 _ acked), trying⟩

end

end SungmaCheck.Runs
