/-!
# Refusals without a valid caller token

The events of G19 that `docs/check-service-assume-guarantee.md` keeps apart from
the rest. They have numbers of their own, apart from those of `Service.service`, so
no number of them changes what a run may do.
-/

namespace SungmaCheck.Refusals

inductive Fault where
  | missing
  | badSignature
  | expired
  | otherAudience
  /-- The issuer signed it, and it has no `sub`, so it names nobody. -/
  | noSubject
  | noClient
  | pastLimit
  deriving DecidableEq

structure Attempt where
  time : Nat
  /-- As the deployment's own edge saw it. -/
  address : String
  fault : Fault
  /-- The identity in a token the issuer signed. -/
  named : Option String
  signed : named = none ∨ fault ≠ .missing ∧ fault ≠ .badSignature ∧ fault ≠ .noSubject

abbrev Cause := Fault × Option String

inductive Body where
  | one (a : Attempt)
  | counts (causes : List Cause)

inductive Fate where
  | pending
  | acked
  /-- Recording failed, or Check gave up. The event may be stored all the same. -/
  | gaveUp
  deriving DecidableEq

structure Event where
  number : Nat
  body : Body
  fate : Fate

structure Book where
  sent : List Event
  /-- The addresses counted by name since the last counts were given. -/
  addresses : List String
  left : List Cause

def Book.empty : Book := ⟨[], [], []⟩

def Book.send (b : Book) (body : Body) : Book :=
  { b with sent := b.sent ++ [⟨b.sent.length, body, .pending⟩] }

/-- What `a` is counted by if it is left out. At most `cap` addresses are counted
by name. -/
def Book.cause (cap : Nat) (b : Book) (a : Attempt) : Cause :=
  (a.fault, if a.address ∈ b.addresses ∨ b.addresses.length < cap then some a.address else none)

def Book.count (cap : Nat) (b : Book) (a : Attempt) : Book :=
  { b with
    addresses :=
      if a.address ∉ b.addresses ∧ b.addresses.length < cap then a.address :: b.addresses
      else b.addresses
    left := b.left ++ [b.cause cap a] }

def Book.report (b : Book) : Book := { b.send (.counts b.left) with addresses := [], left := [] }

def Event.settle (number : Nat) (fate : Fate) (e : Event) : Event :=
  if e.number = number ∧ e.fate = .pending then { e with fate := fate } else e

def Book.settle (b : Book) (number : Nat) (fate : Fate) : Book :=
  { b with sent := b.sent.map (Event.settle number fate) }

inductive Step where
  | record (a : Attempt)
  | leaveOut (a : Attempt)
  | report
  | ack (number : Nat)
  | giveUp (number : Nat)

def Book.step (cap : Nat) (b : Book) : Step → Book
  | .record a => b.send (.one a)
  | .leaveOut a => b.count cap a
  | .report => b.report
  | .ack n => b.settle n .acked
  | .giveUp n => b.settle n .gaveUp

def after (cap : Nat) (steps : List Step) : Book := steps.foldl (Book.step cap) .empty

def Step.fault : Step → Option Fault
  | .record a => some a.fault
  | .leaveOut a => some a.fault
  | _ => none

def Body.faults : Body → List Fault
  | .one a => [a.fault]
  | .counts causes => causes.map Prod.fst

def Book.faults (b : Book) : List Fault :=
  b.sent.flatMap (·.body.faults) ++ b.left.map Prod.fst

def Book.faultsIn (b : Book) (fate : Fate) : List Fault :=
  (b.sent.filter (·.fate = fate)).flatMap (·.body.faults)

def Named (cap : Nat) (causes : List Cause) : Prop :=
  ∃ addresses : List String, addresses.length ≤ cap ∧ ∀ c ∈ causes, ∀ x, c.2 = some x → x ∈ addresses

structure Sound (cap : Nat) (b : Book) : Prop where
  numbered : b.sent.map Event.number = List.range b.sent.length
  few : b.addresses.length ≤ cap
  tracked : ∀ c ∈ b.left, ∀ x, c.2 = some x → x ∈ b.addresses
  given : ∀ e ∈ b.sent, ∀ causes, e.body = .counts causes → Named cap causes

variable {cap : Nat} {b : Book}

theorem count_keeps (a : Attempt) (f : Fault) :
    (b.count cap a).faults.count f = b.faults.count f + [a.fault].count f := by
  simp [Book.count, Book.faults, Book.cause, List.count_append, Nat.add_assoc]

theorem settle_body (n : Nat) (fate : Fate) (e : Event) :
    (e.settle n fate).body = e.body ∧ (e.settle n fate).number = e.number := by
  unfold Event.settle
  split <;> exact ⟨rfl, rfl⟩

theorem settle_keeps (n : Nat) (fate : Fate) : (b.settle n fate).faults = b.faults := by
  simp [Book.settle, Book.faults, List.flatMap_map, (settle_body n fate _).1]

theorem step_counts (s : Step) (f : Fault) :
    (b.step cap s).faults.count f = b.faults.count f + s.fault.toList.count f := by
  cases s with
  | record a =>
    simp [Book.step, Book.send, Book.faults, Step.fault, Body.faults, List.count_append,
      List.count_cons]
    omega
  | leaveOut a => exact count_keeps a f
  | report => simp [Book.step, Book.report, Book.send, Book.faults, Step.fault, Body.faults,
      List.count_append]
  | ack n => simp [Book.step, settle_keeps, Step.fault]
  | giveUp n => simp [Book.step, settle_keeps, Step.fault]

theorem sound_send (ok : Sound cap b) {body : Body}
    (named : ∀ causes, body = .counts causes → Named cap causes) : Sound cap (b.send body) := by
  refine ⟨by simp [Book.send, ok.numbered, List.range_succ], ok.few, ok.tracked, fun e mem => ?_⟩
  rcases List.mem_append.1 mem with mem | mem
  · exact ok.given e mem
  · rw [List.mem_singleton.1 mem]
    exact named

theorem sound_settle (ok : Sound cap b) (n : Nat) (fate : Fate) :
    Sound cap (b.settle n fate) := by
  refine ⟨?_, ok.few, ok.tracked, fun e mem causes body => ?_⟩
  · simp only [Book.settle, List.map_map, List.length_map]
    rw [← ok.numbered]
    exact List.map_congr_left fun e _ => (settle_body n fate e).2
  · obtain ⟨e', mem', rfl⟩ := List.mem_map.1 mem
    exact ok.given e' mem' causes ((settle_body n fate e').1 ▸ body)

theorem sound_count (ok : Sound cap b) (a : Attempt) : Sound cap (b.count cap a) := by
  refine ⟨ok.numbered, ?_, fun c mem x h => ?_, ok.given⟩
  · unfold Book.count
    dsimp only
    split
    next room => exact room.2
    next => exact ok.few
  · have keeps : ∀ y ∈ b.addresses, y ∈ (b.count cap a).addresses := by
      intro y known
      unfold Book.count
      dsimp only
      split
      next => exact List.mem_cons_of_mem _ known
      next => exact known
    rcases List.mem_append.1 mem with mem | mem
    · exact keeps x (ok.tracked c mem x h)
    · rw [List.mem_singleton.1 mem] at h
      simp only [Book.cause] at h
      split at h
      next tracked =>
        cases h
        unfold Book.count
        dsimp only
        split
        next => exact List.mem_cons_self
        next not => exact tracked.elim id fun room =>
          Classical.byContradiction fun unknown => not ⟨unknown, room⟩
      next => cases h

theorem sound_step (ok : Sound cap b) (s : Step) : Sound cap (b.step cap s) := by
  cases s with
  | record a => exact sound_send ok fun _ h => by cases h
  | leaveOut a => exact sound_count ok a
  | report =>
    have sent := sound_send ok (body := .counts b.left) fun _ h => by
      cases h
      exact ⟨b.addresses, ok.few, ok.tracked⟩
    exact ⟨sent.numbered, Nat.zero_le _, fun _ h => (nomatch h), sent.given⟩
  | ack n => exact sound_settle ok n _
  | giveUp n => exact sound_settle ok n _

theorem fold (steps : List Step) (ok : Sound cap b) :
    Sound cap (steps.foldl (Book.step cap) b) ∧
      ∀ f, (steps.foldl (Book.step cap) b).faults.count f =
        b.faults.count f + (steps.filterMap Step.fault).count f := by
  induction steps generalizing b with
  | nil => exact ⟨ok, fun _ => by simp⟩
  | cons s steps ih =>
    obtain ⟨sound, counts⟩ := ih (sound_step ok s)
    refine ⟨sound, fun f => ?_⟩
    rw [List.foldl_cons, counts, step_counts]
    cases h : s.fault <;> simp [h, List.count_cons] <;> omega

theorem sound_empty : Sound cap .empty :=
  ⟨rfl, Nat.zero_le _, fun _ h => (nomatch h), fun _ h => (nomatch h)⟩

/-- G19: every refused attempt is in an event sent or in a count, cause by
cause. -/
theorem each_attempt_is_recorded_or_counted (cap : Nat) (steps : List Step) (f : Fault) :
    (after cap steps).faults.count f = (steps.filterMap Step.fault).count f := by
  have := (fold steps (sound_empty (cap := cap))).2 f
  simpa [after, Book.empty, Book.faults] using this

/-- G19: an attempt left out is counted under its address when that address is
tracked or there is room for it, and by cause alone otherwise. -/
theorem left_out_is_counted (a : Attempt) :
    (b.count cap a).left = b.left ++ [b.cause cap a] ∧
      (a.address ∈ b.addresses ∨ b.addresses.length < cap →
        b.cause cap a = (a.fault, some a.address) ∧ a.address ∈ (b.count cap a).addresses) ∧
      (a.address ∉ b.addresses → cap ≤ b.addresses.length → b.cause cap a = (a.fault, none)) := by
  refine ⟨rfl, fun tracked => ⟨by simp [Book.cause, tracked], ?_⟩, fun unknown full => ?_⟩
  · unfold Book.count
    dsimp only
    split
    next => exact List.mem_cons_self
    next not => exact tracked.elim id fun room =>
      Classical.byContradiction fun unknown => not ⟨unknown, room⟩
  · simp [Book.cause, unknown, Nat.not_lt.2 full]

theorem count_by_fate (l : List Event) (f : Fault) :
    (l.flatMap (·.body.faults)).count f =
      ((l.filter (·.fate = .acked)).flatMap (·.body.faults)).count f +
        ((l.filter (·.fate = .gaveUp)).flatMap (·.body.faults)).count f +
        ((l.filter (·.fate = .pending)).flatMap (·.body.faults)).count f := by
  induction l with
  | nil => rfl
  | cons e l ih => cases h : e.fate <;> simp [h, List.count_append, ih] <;> omega

/-- G19: what the acknowledged events lack of the attempts is what was given up
on, what is pending, and the counts not yet sent. -/
theorem stored_lacks_only (cap : Nat) (steps : List Step) (f : Fault) :
    (steps.filterMap Step.fault).count f =
      ((after cap steps).faultsIn .acked).count f +
        ((after cap steps).faultsIn .gaveUp).count f +
        ((after cap steps).faultsIn .pending).count f +
        ((after cap steps).left.map Prod.fst).count f := by
  rw [← each_attempt_is_recorded_or_counted cap, Book.faults, List.count_append,
    count_by_fate]
  rfl

/-- G19: these events are numbered from zero, and counts name a limited number of
addresses. -/
theorem sound_after (cap : Nat) (steps : List Step) : Sound cap (after cap steps) :=
  (fold steps sound_empty).1

end SungmaCheck.Refusals
