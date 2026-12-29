import SungmaCheck.EarlyStop

/-!
# What every walk does

Whatever the store: no read is made twice, no subjectset is walked twice, the
depth limit is reported only after a path of more than `limit` fact steps was
followed, the fuel a finite store needs never runs out, and the outcome rests
only on the reads made.
-/

namespace SungmaCheck.EarlyStop

open Evaluator

/-! ## Running -/

def run {α : Type} (x : M α) (σ : State) : Except Stop α × State := Id.run (x.run.run σ)

section
variable {α β : Type}

@[simp] theorem run_pure (a : α) (σ : State) : run (pure a) σ = (.ok a, σ) := rfl

theorem run_bind (x : M α) (f : α → M β) (σ : State) :
    run (x >>= f) σ = match run x σ with
      | (.ok a, σ') => run (f a) σ'
      | (.error e, σ') => (.error e, σ') := by
  unfold run
  simp only [ExceptT.run_bind, StateT.run_bind, Id.run_bind]
  generalize (x.run.run σ).run = out
  obtain ⟨a, σ'⟩ := out
  cases a <;> rfl

theorem run_ok {x : M α} {f : α → M β} {σ σ' : State} {b : β} (h : run (x >>= f) σ = (.ok b, σ')) :
    ∃ a σ₁, run x σ = (.ok a, σ₁) ∧ run (f a) σ₁ = (.ok b, σ') := by
  rw [run_bind] at h
  split at h
  next a σ₁ eq => exact ⟨a, σ₁, eq, h⟩
  next => cases h

@[simp] theorem run_get (σ : State) : run (get : M State) σ = (.ok σ, σ) := rfl

@[simp] theorem run_modify (f : State → State) (σ : State) :
    run (modify f : M Unit) σ = (.ok (), f σ) := rfl

@[simp] theorem run_throw (e : Stop) (σ : State) : run (throw e : M α) σ = (.error e, σ) := rfl

end

def noted (r : ReadMade) (σ : State) : State :=
  if σ.reads.contains r then σ else { σ with reads := σ.reads ++ [r] }

def remembered (n : Subjectset) (v : Value) (σ : State) : State :=
  { σ with memo := (n, v) :: σ.memo }

@[simp] theorem run_note (r : ReadMade) (σ : State) : run (note r) σ = (.ok (), noted r σ) := rfl

@[simp] theorem run_remember (n : Subjectset) (v : Value) (σ : State) :
    run (remember n v) σ = (.ok (), remembered n v σ) := rfl

theorem noted_eq (r : ReadMade) (σ : State) :
    ∃ new, noted r σ = { σ with reads := σ.reads ++ new } ∧ r ∈ σ.reads ++ new ∧
      (σ.reads.Nodup → (σ.reads ++ new).Nodup) := by
  unfold noted
  split
  next h => exact ⟨[], by simp, by simpa using h, by simp⟩
  next h =>
    refine ⟨[r], rfl, by simp, fun once => ?_⟩
    refine List.nodup_append.2 ⟨once, by simp, fun a ha b hb same => h ?_⟩
    rw [List.mem_singleton.1 hb] at same
    exact List.contains_iff_mem.2 (same ▸ ha)

/-! ## Closing, written out -/

/-- `n` no longer being walked, and its term kept. -/
def ended (n : Subjectset) (i : Nat) (t : Term) (σ : State) : State :=
  match t with
  | .lit v => remembered n v { σ with opened := σ.opened.tail }
  | t => { σ with opened := σ.opened.tail, pending := (n, i, t) :: σ.pending }

def loopOf (i : Nat) (σ : State) : List (Subjectset × Term) :=
  (σ.pending.filter (i ≤ ·.2.1)).map fun x => (x.1, x.2.2)

/-- The loop that starts at number `i`, solved. -/
def solved (i : Nat) (σ : State) : State :=
  { σ with
    pending := σ.pending.filter fun x => !decide (i ≤ x.2.1)
    memo := solve σ.memo (loopOf i σ) ++ σ.memo }

def refOf (n : Subjectset) (r : Ref) : Ref :=
  match r.1 with
  | .lit v => (.lit v, r.2)
  | _ => (.var n, r.2)

theorem close_run (n : Subjectset) (i : Nat) (r : Ref) (σ : State) :
    run (close n i r) σ =
      if r.2.any (· < i) then (.ok (refOf n r), ended n i r.1 σ)
      else (.ok (.lit (((solved i (ended n i r.1 σ)).memo.find n).getD .unknown), none),
        solved i (ended n i r.1 σ)) := by
  obtain ⟨t, low⟩ := r
  have part : ∀ l : List (Subjectset × Nat × Term),
      l.partition (i ≤ ·.2.1) = (l.filter (i ≤ ·.2.1), l.filter fun x => !decide (i ≤ x.2.1)) :=
    fun l => by simp [List.partition_eq_filter_filter, Function.comp_def]
  cases h : low.any (· < i) <;> cases t <;>
    simp only [close, h, part, ite_true, ite_false, Bool.false_eq_true] <;> rfl

/-! ## Reads are only added -/

def Mono {α : Type} (x : M α) : Prop := ∀ σ, ∃ new, (run x σ).2.reads = σ.reads ++ new

section
variable {α β : Type}

theorem mono_pure (a : α) : Mono (pure a) := fun _ => ⟨[], by simp⟩

theorem mono_throw (e : Stop) : Mono (throw e : M α) := fun _ => ⟨[], by simp⟩

theorem mono_bind {x : M α} {f : α → M β} (hx : Mono x) (hf : ∀ a, Mono (f a)) : Mono (x >>= f) := by
  intro σ
  obtain ⟨p, hp⟩ := hx σ
  rw [run_bind]
  split
  next a σ₁ eq =>
    obtain ⟨p', hp'⟩ := hf a σ₁
    rw [eq] at hp
    exact ⟨p ++ p', by rw [hp', hp, List.append_assoc]⟩
  next e σ₁ eq =>
    rw [eq] at hp
    exact ⟨p, hp⟩

theorem Mono.sub {x : M α} (mono : Mono x) {σ σ' : State} {a : Except Stop α}
    (ran : run x σ = (a, σ')) {D : List ReadMade} (sub : ∀ r ∈ σ'.reads, r ∈ D) :
    ∀ r ∈ σ.reads, r ∈ D := by
  obtain ⟨p, hp⟩ := mono σ
  rw [ran] at hp
  exact fun r hr => sub r (hp ▸ List.mem_append_left _ hr)

theorem mono_note (r : ReadMade) : Mono (note r) := by
  intro σ
  obtain ⟨new, eq, _⟩ := noted_eq r σ
  exact ⟨new, by rw [run_note, eq]⟩

theorem mono_judge (St : Store) (w : Nat) (rs : List Subjectset) : Mono (judge St w rs) := by
  induction rs with
  | nil => exact mono_pure _
  | cons r rs ih =>
    unfold judge
    refine mono_bind (mono_note _) fun _ => ?_
    split
    · exact mono_pure _
    · exact ih
    · refine mono_bind ih fun j => ?_
      split <;> exact mono_pure _

theorem mono_anyOf {γ : Type} {f : γ → M Ref} {xs : List γ} (h : ∀ x ∈ xs, Mono (f x)) (acc : Ref) :
    Mono (anyOf f xs acc) := by
  induction xs generalizing acc with
  | nil => exact mono_pure _
  | cons x xs ih =>
    unfold anyOf
    split
    · exact mono_pure _
    · exact mono_bind (h x List.mem_cons_self) fun r =>
        ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) _

variable {St : Store} {go : Subjectset → M Ref} {gos : Nat → Subjectset → M Ref}

theorem mono_step (hgo : ∀ m, Mono (go m)) (n : Subjectset) (f : Subject × Nat) (m : Subjectset) :
    Mono (step St go n f m) := by
  unfold step
  refine mono_bind (mono_judge _ _ _) fun j => ?_
  split
  · exact mono_pure _
  · exact mono_bind (hgo m) fun _ => mono_pure _
  · exact mono_bind (hgo m) fun _ => mono_pure _

theorem mono_own (s : Subject) (n : Subjectset) (f : Subject × Nat) : Mono (own St s n f) := by
  refine mono_bind (mono_judge _ _ _) fun j => ?_
  split <;> exact mono_pure _

theorem mono_nested (hgo : ∀ m, Mono (go m)) (n : Subjectset) (f : Subject × Nat) :
    Mono (match f.1 with
      | .set m => step St go n f m
      | _ => pure Ref.no) := by
  split
  · exact mono_step hgo _ _ _
  · exact mono_pure _

theorem mono_led (hgo : ∀ m, Mono (go m)) (n : Subjectset) (q : String) (f : Subject × Nat) :
    Mono (match f.1.names with
      | some p => step St go n f ⟨p, q⟩
      | none => pure Ref.no) := by
  split
  · exact mono_step hgo _ _ _
  · exact mono_pure _

theorem mono_walk (hgo : ∀ d m, Mono (gos d m)) (s : Subject) (n : Subjectset) (depth : Nat)
    (e : Rewrite) : Mono (walk St gos s n depth e) := by
  induction e with
  | this =>
    unfold walk walkThis
    refine mono_bind (mono_note _) fun _ => ?_
    split
    · exact mono_pure _
    exact mono_bind (mono_anyOf (fun f _ => mono_own s n f) _) fun _ =>
      mono_anyOf (fun f _ => mono_nested (hgo _) n f) _
  | computed q => exact hgo _ _
  | via t q =>
    unfold walk walkVia
    refine mono_bind (mono_note _) fun _ => ?_
    split
    · exact mono_pure _
    refine mono_bind (mono_note _) fun _ => ?_
    split
    · exact mono_pure _
    exact mono_anyOf (fun f _ => mono_led (hgo _) _ q f) _
  | union a b iha ihb =>
    unfold walk
    refine mono_bind iha fun x => ?_
    split
    · exact mono_pure _
    · exact mono_bind ihb fun _ => mono_pure _
  | inter a b iha ihb =>
    unfold walk
    refine mono_bind iha fun x => ?_
    split
    · exact mono_pure _
    · exact mono_bind ihb fun _ => mono_pure _
  | excl a b iha ihb =>
    unfold walk
    refine mono_bind iha fun x => ?_
    split
    · exact mono_pure _
    · exact mono_bind ihb fun _ => mono_pure _

theorem mono_close (n : Subjectset) (i : Nat) (r : Ref) : Mono (close n i r) := by
  intro σ
  refine ⟨[], ?_⟩
  rw [close_run, List.append_nil]
  have : (ended n i r.1 σ).reads = σ.reads := by
    unfold ended
    split <;> rfl
  split <;> exact this

/-- What `visit` does once it has read the rule. -/
theorem mono_enter (St : Store) (limit : Nat) (s : Subject) (fuel depth : Nat) (n : Subjectset)
    (inner : ∀ d m, Mono (visit St limit s fuel d m)) :
    Mono (α := Ref) (match (St.rule n).known with
      | none => do remember n .unknown; pure .unknown
      | some none => do remember n .no; pure .no
      | some (some (e, _)) => do
        let i := (← get).walked.length
        modify fun σ => { σ with walked := σ.walked ++ [n], opened := (n, i) :: σ.opened }
        let r ← walk St (visit St limit s fuel) s n depth e
        close n i r) := by
  have kept : ∀ v, Mono (remember n v) := fun v _ => ⟨[], by simp [remembered]⟩
  split
  · exact mono_bind (kept _) fun _ => mono_pure _
  · exact mono_bind (kept _) fun _ => mono_pure _
  · exact mono_bind (fun _ => ⟨[], by simp⟩) fun _ => mono_bind (fun _ => ⟨[], by simp⟩) fun _ =>
      mono_bind (mono_walk inner _ _ _ _) fun _ => mono_close _ _ _

theorem mono_visit (St : Store) (limit : Nat) (s : Subject) (fuel depth : Nat) (n : Subjectset) :
    Mono (visit St limit s fuel depth n) := by
  induction fuel generalizing depth n with
  | zero =>
    unfold visit
    exact mono_throw _
  | succ fuel ih =>
    unfold visit
    refine mono_bind (fun _ => ⟨[], by simp⟩) fun σ => ?_
    split
    · exact mono_pure _
    split
    · exact mono_throw _
    exact mono_bind (mono_note _) fun _ => mono_enter _ _ _ _ _ _ ih

end

/-! ## Paths and finite stores -/

/-- A way from `root` to a subjectset through the rules and facts read, with the
number of facts followed. -/
inductive Path (St : Store) (root : Subjectset) : Subjectset → Nat → Prop where
  | root : Path St root root 0
  | computed {n d e k q} : Path St root n d → St.rule n = .ok (some (e, k)) →
      .computed q ∈ e.parts → Path St root ⟨n.object, q⟩ d
  | this {n d e k l m w} : Path St root n d → St.rule n = .ok (some (e, k)) → .this ∈ e.parts →
      St.facts n = .ok l → (.set m, w) ∈ l → Path St root m (d + 1)
  | via {n d e k t q l u w p} : Path St root n d → St.rule n = .ok (some (e, k)) →
      .via t q ∈ e.parts → St.facts ⟨n.object, t⟩ = .ok l → (u, w) ∈ l → u.names = some p →
      Path St root ⟨p, q⟩ (d + 1)

/-- A1: only finitely many facts and live relations are in what the reads give. -/
structure Finite (St : Store) where
  facts : List (Subjectset × Subject)
  mem_facts : ∀ n l, St.facts n = .ok l → ∀ f ∈ l, (n, f.1) ∈ facts
  relations : List String
  mem_relations : ∀ n e k, St.rule n = .ok (some (e, k)) → n.relation ∈ relations

namespace Finite

variable {St : Store} (fin : Finite St) (root : Subjectset)

def objects : List Resource := root.object :: fin.facts.filterMap (·.2.names)

def subjectsets : List Subjectset :=
  (fin.objects root).flatMap fun o => fin.relations.map (Subjectset.mk o)

/-- Fuel enough for any walk from `root`. -/
def bound : Nat := (fin.objects root).length * fin.relations.length + 1

theorem length_subjectsets : (fin.subjectsets root).length + 1 = fin.bound root := by
  unfold subjectsets bound
  generalize fin.objects root = l
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons,
      Nat.add_mul] at ih ⊢
    omega

theorem named {n : Subjectset} {l : List (Subject × Nat)} (read : St.facts n = .ok l)
    {f : Subject × Nat} (mem : f ∈ l) {p : Resource} (names : f.1.names = some p) :
    p ∈ fin.objects root :=
  List.mem_cons_of_mem _ (List.mem_filterMap.2 ⟨_, fin.mem_facts n l read f mem, names⟩)

theorem path_object {m : Subjectset} {d : Nat} (path : Path St root m d) :
    m.object ∈ fin.objects root := by
  induction path with
  | root => exact List.mem_cons_self
  | computed _ _ _ ih => exact ih
  | this _ _ _ read mem => exact fin.named root read mem rfl
  | via _ _ _ read mem names => exact fin.named root read mem names

/-- What it takes for `fuel` to be enough to walk `n` under `o`. -/
structure Room (o : List (Subjectset × Nat)) (fuel : Nat) (n : Subjectset) : Prop where
  fuel_ : fin.bound root ≤ fuel + o.length
  opened : ∀ x ∈ o, x.1 ∈ fin.subjectsets root
  object : n.object ∈ fin.objects root

end Finite

/-! ## What every walk keeps -/

def Known (σ : State) (m : Subjectset) : Prop :=
  (∃ v, (m, v) ∈ σ.memo) ∨ (∃ i, (m, i) ∈ σ.opened) ∨ ∃ i t, (m, i, t) ∈ σ.pending

/-- A live subjectset that a path leads to. -/
def Live (St : Store) (root m : Subjectset) : Prop :=
  (∃ d, Path St root m d) ∧ ∃ e k, St.rule m = .ok (some (e, k))

/-- `W` holds of every subjectset walked. -/
structure Safe (W : Subjectset → Prop) (σ : State) : Prop where
  reads : σ.reads.Nodup
  walked : σ.walked.Nodup
  known : ∀ m ∈ σ.walked, Known σ m
  live : ∀ m ∈ σ.walked, W m
  opened : (σ.opened.map (·.1)).Nodup

def Keeps {α : Type} (W : Subjectset → Prop) (o : List (Subjectset × Nat)) (E : Stop → Prop)
    (x : M α) : Prop :=
  ∀ σ, σ.opened = o → Safe W σ → Safe W (run x σ).2 ∧
    match (run x σ).1 with
    | .ok _ => (run x σ).2.opened = o
    | .error e => E e

section
variable {α β : Type} {W : Subjectset → Prop} {o : List (Subjectset × Nat)} {E : Stop → Prop}

theorem keeps_pure (a : α) : Keeps W o E (pure a) := fun _ h safe => ⟨safe, h⟩

theorem keeps_bind {x : M α} {f : α → M β} (hx : Keeps W o E x) (hf : ∀ a, Keeps W o E (f a)) :
    Keeps W o E (x >>= f) := by
  intro σ h safe
  have := hx σ h safe
  rw [run_bind]
  split
  next a σ₁ eq =>
    rw [eq] at this
    exact hf a σ₁ this.2 this.1
  next e σ₁ eq =>
    rw [eq] at this
    exact this

theorem keeps_weaken {E' : Stop → Prop} {x : M α} (h : Keeps W o E x) (le : ∀ e, E e → E' e) :
    Keeps W o E' x := by
  intro σ ho safe
  have := h σ ho safe
  refine ⟨this.1, ?_⟩
  cases eq : (run x σ).1 with
  | ok a => simpa only [eq] using this.2
  | error e =>
    have k := this.2
    rw [eq] at k
    exact le e k

theorem keeps_note (r : ReadMade) : Keeps W o E (note r) := by
  intro σ h safe
  obtain ⟨new, eq, _, once⟩ := noted_eq r σ
  rw [run_note, eq]
  exact ⟨⟨once safe.reads, safe.walked, safe.known, safe.live, safe.opened⟩, h⟩

theorem keeps_judge (St : Store) (w : Nat) (rs : List Subjectset) : Keeps W o E (judge St w rs) := by
  induction rs with
  | nil => exact keeps_pure _
  | cons r rs ih =>
    unfold judge
    refine keeps_bind (keeps_note _) fun _ => ?_
    split
    · exact keeps_pure _
    · exact ih
    · refine keeps_bind ih fun j => ?_
      split <;> exact keeps_pure _

theorem keeps_anyOf {γ : Type} {f : γ → M Ref} {xs : List γ} (h : ∀ x ∈ xs, Keeps W o E (f x))
    (acc : Ref) : Keeps W o E (anyOf f xs acc) := by
  induction xs generalizing acc with
  | nil => exact keeps_pure _
  | cons x xs ih =>
    unfold anyOf
    split
    · exact keeps_pure _
    · exact keeps_bind (h x List.mem_cons_self) fun r =>
        ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) _

theorem keeps_step {St : Store} {go : Subjectset → M Ref} {m : Subjectset} (hgo : Keeps W o E (go m))
    (n : Subjectset) (f : Subject × Nat) : Keeps W o E (step St go n f m) := by
  unfold step
  refine keeps_bind (keeps_judge _ _ _) fun j => ?_
  split
  · exact keeps_pure _
  · exact keeps_bind hgo fun _ => keeps_pure _
  · exact keeps_bind hgo fun _ => keeps_pure _

end

/-! ## Stopping -/

section
variable (St : Store) (root : Subjectset) (limit : Nat)

/-- What stopping says: a path longer than `limit` was followed, or there was no
room. -/
def Stops (o : List (Subjectset × Nat)) (fuel : Nat) (n : Subjectset) : Stop → Prop
  | .limit => ∃ m d, limit < d ∧ Path St root m d
  | .fuel => ∀ fin : Finite St, ¬ fin.Room root o fuel n

variable {St root limit} {W : Subjectset → Prop} {o : List (Subjectset × Nat)} {fuel : Nat}

theorem stops_of {n m : Subjectset} (object : ∀ fin : Finite St, n.object ∈ fin.objects root →
    m.object ∈ fin.objects root) (e : Stop) (h : Stops St root limit o fuel m e) :
    Stops St root limit o fuel n e := by
  cases e with
  | limit => exact h
  | fuel => exact fun fin room => h fin ⟨room.fuel_, room.opened, object fin room.object⟩

theorem keeps_walk {gos : Nat → Subjectset → M Ref} {s : Subject} {n : Subjectset} {depth k : Nat}
    {e0 : Rewrite} (hgo : ∀ d m, Path St root m d → Keeps W o (Stops St root limit o fuel m) (gos d m))
    (path : Path St root n depth) (rule : St.rule n = .ok (some (e0, k))) (e : Rewrite)
    (part : e ∈ e0.parts) : Keeps W o (Stops St root limit o fuel n) (walk St gos s n depth e) := by
  induction e with
  | this =>
    unfold walk walkThis
    refine keeps_bind (keeps_note _) fun _ => ?_
    split
    · exact keeps_pure _
    next l known =>
    have read : St.facts n = .ok l := by
      cases h : St.facts n <;> simp_all [Read.known]
    refine keeps_bind (keeps_anyOf (fun f _ => keeps_bind (keeps_judge _ _ _) fun j => ?_) _)
      fun _ => keeps_anyOf (fun f hf => ?_) _
    · split <;> exact keeps_pure _
    · split
      next m is =>
        obtain ⟨u, w⟩ := f
        cases is
        refine keeps_step (keeps_weaken (hgo _ _ (.this path rule part read hf)) fun e h => ?_) _ _
        exact stops_of (fun fin _ => fin.named root read hf rfl) e h
      · exact keeps_pure _
  | computed q =>
    exact keeps_weaken (hgo _ _ (.computed path rule part)) fun e h =>
      stops_of (n := n) (m := ⟨n.object, q⟩) (fun _ k => k) e h
  | via t q =>
    unfold walk walkVia
    refine keeps_bind (keeps_note _) fun _ => ?_
    split
    · exact keeps_pure _
    refine keeps_bind (keeps_note _) fun _ => ?_
    split
    · exact keeps_pure _
    next l known =>
    have read : St.facts ⟨n.object, t⟩ = .ok l := by
      cases h : St.facts ⟨n.object, t⟩ <;> simp_all [Read.known]
    refine keeps_anyOf (fun f hf => ?_) _
    split
    next p names =>
      obtain ⟨u, w⟩ := f
      refine keeps_step (keeps_weaken (hgo _ _ (.via path rule part read hf names)) fun e h => ?_) _ _
      exact stops_of (fun fin _ => fin.named root read hf names) e h
    · exact keeps_pure _
  | union a b iha ihb =>
    have ha : a ∈ e0.parts := parts_trans (by simp [Rewrite.parts, self_mem_parts]) part
    have hb : b ∈ e0.parts := parts_trans (by simp [Rewrite.parts, self_mem_parts]) part
    unfold walk
    refine keeps_bind (iha ha) fun x => ?_
    split
    · exact keeps_pure _
    · exact keeps_bind (ihb hb) fun _ => keeps_pure _
  | inter a b iha ihb =>
    have ha : a ∈ e0.parts := parts_trans (by simp [Rewrite.parts, self_mem_parts]) part
    have hb : b ∈ e0.parts := parts_trans (by simp [Rewrite.parts, self_mem_parts]) part
    unfold walk
    refine keeps_bind (iha ha) fun x => ?_
    split
    · exact keeps_pure _
    · exact keeps_bind (ihb hb) fun _ => keeps_pure _
  | excl a b iha ihb =>
    have ha : a ∈ e0.parts := parts_trans (by simp [Rewrite.parts, self_mem_parts]) part
    have hb : b ∈ e0.parts := parts_trans (by simp [Rewrite.parts, self_mem_parts]) part
    unfold walk
    refine keeps_bind (iha ha) fun x => ?_
    split
    · exact keeps_pure _
    · exact keeps_bind (ihb hb) fun _ => keeps_pure _

end

theorem had_none {σ : State} {n : Subjectset} (h : had σ n = none) :
    (∀ v, (n, v) ∉ σ.memo) ∧ (∀ i, (n, i) ∉ σ.opened) ∧ ∀ i t, (n, i, t) ∉ σ.pending := by
  unfold had at h
  split at h
  · cases h
  next memo =>
  split at h
  · cases h
  next opened =>
  simp only [Memo.find, Option.map_eq_none_iff, List.lookup_eq_none_iff, bne_iff_ne] at memo opened h
  exact ⟨fun v k => memo _ k rfl, fun i k => opened _ k rfl, fun i t k => h _ k rfl⟩

theorem solve_keys {K : Memo} {loop : List (Subjectset × Term)} {m : Subjectset}
    (h : m ∈ loop.map (·.1)) : ∃ v, (m, v) ∈ solve K loop := by
  obtain ⟨⟨_, t⟩, mem, rfl⟩ := List.mem_map.1 h
  unfold solve
  exact ⟨_, List.mem_map.2 ⟨_, mem, rfl⟩⟩

theorem keeps_close {o : List (Subjectset × Nat)} {E : Stop → Prop} {n : Subjectset} {i : Nat}
    {W : Subjectset → Prop} (r : Ref) (σ : State) (opened : σ.opened = (n, i) :: o)
    (safe : Safe W σ) : Safe W (run (close n i r) σ).2 ∧
      match (run (close n i r) σ).1 with
      | .ok _ => (run (close n i r) σ).2.opened = o
      | .error e => E e := by
  have back : σ.opened.tail = o := by rw [opened]; rfl
  have once : (o.map (·.1)).Nodup := by
    have := safe.opened
    rw [opened] at this
    exact (List.nodup_cons.1 this).2
  have ends : Safe W (ended n i r.1 σ) ∧ (ended n i r.1 σ).opened = o := by
    have known : ∀ (memo : Memo) (pending : List (Subjectset × Nat × Term)),
        (∀ x ∈ σ.memo, x ∈ memo) → (∀ x ∈ σ.pending, x ∈ pending) →
        ((∃ v, (n, v) ∈ memo) ∨ ∃ j t, (n, j, t) ∈ pending) →
        ∀ m ∈ σ.walked, Known { σ with opened := o, memo := memo, pending := pending } m := by
      intro memo pending keep keep' here m hm
      rcases safe.known m hm with ⟨v, h⟩ | ⟨j, h⟩ | ⟨j, t, h⟩
      · exact .inl ⟨v, keep _ h⟩
      · rw [opened] at h
        rcases List.mem_cons.1 h with h | h
        · cases h
          exact here.imp id .inr
        · exact .inr (.inl ⟨j, h⟩)
      · exact .inr (.inr ⟨j, t, keep' _ h⟩)
    unfold ended remembered
    split
    · rw [back]
      exact ⟨⟨safe.reads, safe.walked, known _ _ (fun _ h => List.mem_cons_of_mem _ h)
        (fun _ h => h) (.inl ⟨_, List.mem_cons_self⟩), safe.live, once⟩, rfl⟩
    · rw [back]
      exact ⟨⟨safe.reads, safe.walked, known _ _ (fun _ h => h)
        (fun _ h => List.mem_cons_of_mem _ h) (.inr ⟨_, _, List.mem_cons_self⟩), safe.live, once⟩, rfl⟩
  rw [close_run]
  split
  · exact ends
  refine ⟨⟨ends.1.reads, ends.1.walked, fun m hm => ?_, ends.1.live, ends.1.opened⟩, ends.2⟩
  rcases ends.1.known m hm with ⟨v, h⟩ | h | ⟨j, t, h⟩
  · exact .inl ⟨v, List.mem_append_right _ h⟩
  · exact .inr (.inl h)
  by_cases looped : i ≤ j
  · have : m ∈ (loopOf i (ended n i r.1 σ)).map (·.1) :=
      List.mem_map.2 ⟨(m, t), List.mem_map.2 ⟨_, List.mem_filter.2 ⟨h, by simpa using looped⟩, rfl⟩,
        rfl⟩
    obtain ⟨v, k⟩ := solve_keys (K := (ended n i r.1 σ).memo) this
    exact .inl ⟨v, List.mem_append_left _ k⟩
  · exact .inr (.inr ⟨j, t, List.mem_filter.2 ⟨h, by simpa using looped⟩⟩)

theorem keeps_visit (St : Store) (root : Subjectset) (limit : Nat) (s : Subject)
    (fuel depth : Nat) (n : Subjectset) (path : Path St root n depth)
    (o : List (Subjectset × Nat)) :
    Keeps (Live St root) o (Stops St root limit o fuel n) (visit St limit s fuel depth n) := by
  induction fuel generalizing depth n o with
  | zero =>
    intro σ opened safe
    unfold visit
    refine ⟨safe, fun fin room => ?_⟩
    have sub : σ.opened.map (·.1) ⊆ fin.subjectsets root := by
      intro m hm
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm
      exact room.opened x (opened ▸ hx)
    have a := safe.opened.length_le_of_subset sub
    have b := fin.length_subjectsets root
    have c := room.fuel_
    rw [List.length_map, opened] at a
    omega
  | succ fuel ih =>
    intro σ opened safe
    unfold visit
    simp only [run_bind, run_get]
    split
    · exact ⟨safe, opened⟩
    next fresh =>
    split
    next long => exact ⟨safe, _, _, long, path⟩
    obtain ⟨new, eq, _, once⟩ := noted_eq (.rule n) σ
    simp only [run_bind, run_note, eq]
    have safe₁ : Safe (Live St root) { σ with reads := σ.reads ++ new } :=
      ⟨once safe.reads, safe.walked, safe.known, safe.live, safe.opened⟩
    have kept : ∀ v, Safe (Live St root) (remembered n v { σ with reads := σ.reads ++ new }) :=
      fun v => ⟨safe₁.reads, safe₁.walked, fun m hm => (safe₁.known m hm).imp
        (fun ⟨w, h⟩ => ⟨w, List.mem_cons_of_mem _ h⟩) id, safe₁.live, safe₁.opened⟩
    split
    · exact ⟨kept _, opened⟩
    · exact ⟨kept _, opened⟩
    next e k known =>
    have rule : St.rule n = .ok (some (e, k)) := by
      cases h : St.rule n <;> simp_all [Read.known]
    have unknown := had_none fresh
    have unwalked : n ∉ σ.walked := by
      intro h
      rcases safe.known n h with ⟨v, k⟩ | ⟨i, k⟩ | ⟨i, t, k⟩
      · exact unknown.1 v k
      · exact unknown.2.1 i k
      · exact unknown.2.2 i t k
    simp only [run_bind, run_get, run_modify]
    have safe₂ : Safe (Live St root) { σ with
        reads := σ.reads ++ new, walked := σ.walked ++ [n],
        opened := (n, σ.walked.length) :: σ.opened } := by
      refine ⟨safe₁.reads, ?_, fun m hm => ?_, fun m hm => ?_, ?_⟩
      · refine List.nodup_append.2 ⟨safe.walked, by simp, fun a ha b hb same => unwalked ?_⟩
        rw [List.mem_singleton.1 hb] at same
        exact same ▸ ha
      · rcases List.mem_append.1 hm with hm | hm
        · exact (safe.known m hm).imp id fun h =>
            h.imp_left fun ⟨i, k⟩ => ⟨i, List.mem_cons_of_mem _ k⟩
        · rw [List.mem_singleton.1 hm]
          exact .inr (.inl ⟨_, List.mem_cons_self⟩)
      · rcases List.mem_append.1 hm with hm | hm
        · exact safe.live m hm
        · rw [List.mem_singleton.1 hm]
          exact ⟨⟨_, path⟩, e, k, rule⟩
      · refine List.nodup_cons.2 ⟨fun h => ?_, safe.opened⟩
        obtain ⟨⟨m, i⟩, hx, rfl⟩ := List.mem_map.1 h
        exact unknown.2.1 i hx
    have inner : ∀ e' k', St.rule n = .ok (some (e', k')) → ∀ x : Stop,
        Stops St root limit ((n, σ.walked.length) :: o) fuel n x →
        Stops St root limit o (fuel + 1) n x := by
      intro e' k' rule x h
      cases x with
      | limit => exact h
      | fuel =>
        intro fin room
        refine h fin ⟨?_, fun y hy => ?_, room.object⟩
        · have := room.fuel_
          simp only [List.length_cons]
          omega
        · rcases List.mem_cons.1 hy with rfl | hy
          · exact List.mem_flatMap.2 ⟨_, room.object,
              List.mem_map.2 ⟨_, fin.mem_relations _ _ _ rule, rfl⟩⟩
          · exact room.opened y hy
    have walked := keeps_walk (gos := visit St limit s fuel) (s := s)
      (fun d m path => ih d m path _) path rule e (self_mem_parts e)
      { σ with
        reads := σ.reads ++ new, walked := σ.walked ++ [n],
        opened := (n, σ.walked.length) :: σ.opened }
      (by rw [opened]) safe₂
    split
    next r σ₃ ran =>
      rw [ran] at walked
      have closed := keeps_close (E := Stops St root limit o (fuel + 1) n)
        r σ₃ walked.2 walked.1
      refine ⟨closed.1, ?_⟩
      have after := closed.2
      cases how : (run (close n σ.walked.length r) σ₃).1 <;> simp only [how] at after ⊢ <;>
        exact after
    next x σ₃ ran =>
      rw [ran] at walked
      exact ⟨walked.1, inner e k rule x walked.2⟩

/-! ## Only the reads made matter -/

/-- `Tt` gives what `St` does to the reads in `D`. -/
structure Same (St Tt : Store) (D : List ReadMade) : Prop where
  rule : ∀ n, .rule n ∈ D → Tt.rule n = St.rule n
  facts : ∀ n, .facts n ∈ D → Tt.facts n = St.facts n

/-- `y` runs as `x` does when the reads `x` makes are in `D`. -/
def Follows {α : Type} (D : List ReadMade) (x y : M α) : Prop :=
  ∀ σ, (∀ r ∈ (run x σ).2.reads, r ∈ D) → run y σ = run x σ

section
variable {α β : Type} {D : List ReadMade}

theorem follows_refl (x : M α) : Follows D x x := fun _ _ => rfl

theorem follows_bind {x y : M α} {f g : α → M β} (mono : ∀ a, Mono (f a)) (h : Follows D x y)
    (k : ∀ a, Follows D (f a) (g a)) : Follows D (x >>= f) (y >>= g) := by
  intro σ sub
  rw [run_bind] at sub
  have first : ∀ r ∈ (run x σ).2.reads, r ∈ D := by
    intro r hr
    split at sub
    next a σ₁ eq =>
      rw [eq] at hr
      obtain ⟨p, hp⟩ := mono a σ₁
      exact sub r (hp ▸ List.mem_append_left _ hr)
    next e σ₁ eq =>
      rw [eq] at hr
      exact sub r hr
  rw [run_bind, run_bind, h σ first]
  split
  next a σ₁ eq =>
    rw [eq] at sub
    exact k a σ₁ sub
  · rfl

/-- After a read, what follows may take it to be in `D`. -/
theorem follows_note {r : ReadMade} {f g : Unit → M β} (mono : Mono (f ()))
    (k : r ∈ D → Follows D (f ()) (g ())) : Follows D (note r >>= f) (note r >>= g) := by
  intro σ sub
  obtain ⟨new, eq, here, _⟩ := noted_eq r σ
  simp only [run_bind, run_note, eq] at sub ⊢
  refine k (sub r ?_) _ sub
  obtain ⟨p, hp⟩ := mono { σ with reads := σ.reads ++ new }
  exact hp ▸ List.mem_append_left _ here

theorem follows_anyOf {γ : Type} {f g : γ → M Ref} {xs : List γ} (mono : ∀ x ∈ xs, Mono (f x))
    (h : ∀ x ∈ xs, Follows D (f x) (g x)) (acc : Ref) : Follows D (anyOf f xs acc) (anyOf g xs acc) := by
  induction xs generalizing acc with
  | nil => exact follows_refl _
  | cons x xs ih =>
    unfold anyOf
    split
    · exact follows_refl _
    · exact follows_bind (fun r => mono_anyOf (fun y hy => mono y (List.mem_cons_of_mem _ hy)) _)
        (h x List.mem_cons_self) fun r => ih (fun y hy => mono y (List.mem_cons_of_mem _ hy))
          (fun y hy => h y (List.mem_cons_of_mem _ hy)) _

variable {St Tt : Store} (same : Same St Tt D)
include same

theorem follows_judge (w : Nat) (rs : List Subjectset) : Follows D (judge St w rs) (judge Tt w rs) := by
  induction rs with
  | nil => exact follows_refl _
  | cons r rs ih =>
    have after : Mono (α := Judgment) (match St.passes w r with
        | some false => pure .orphaned
        | some true => judge St w rs
        | none => do
          match ← judge St w rs with
          | .orphaned => pure .orphaned
          | _ => pure .unjudged) := by
      split
      · exact mono_pure _
      · exact mono_judge _ _ _
      · refine mono_bind (mono_judge _ _ _) fun j => ?_
        split <;> exact mono_pure _
    unfold judge
    refine follows_note after fun here => ?_
    have eq : Tt.passes w r = St.passes w r := by simp only [Store.passes, same.rule r here]
    rw [eq]
    split
    · exact follows_refl _
    · exact ih
    · refine follows_bind (fun j => ?_) ih fun j => follows_refl _
      split <;> exact mono_pure _

theorem follows_step {go go' : Subjectset → M Ref} (mono : ∀ m, Mono (go m))
    (h : ∀ m, Follows D (go m) (go' m)) (n : Subjectset) (f : Subject × Nat) (m : Subjectset) :
    Follows D (step St go n f m) (step Tt go' n f m) := by
  unfold step
  refine follows_bind (fun j => ?_) (follows_judge same _ _) fun j => ?_
  · split
    · exact mono_pure _
    · exact mono_bind (mono m) fun _ => mono_pure _
    · exact mono_bind (mono m) fun _ => mono_pure _
  · split
    · exact follows_refl _
    · exact follows_bind (fun _ => mono_pure _) (h m) fun _ => follows_refl _
    · exact follows_bind (fun _ => mono_pure _) (h m) fun _ => follows_refl _

theorem follows_walk {go go' : Nat → Subjectset → M Ref} (mono : ∀ d m, Mono (go d m))
    (h : ∀ d m, Follows D (go d m) (go' d m)) (s : Subject) (n : Subjectset) (depth : Nat)
    (e : Rewrite) : Follows D (walk St go s n depth e) (walk Tt go' s n depth e) := by
  induction e with
  | this =>
    unfold walk walkThis
    have led := mono_nested (St := St) (mono (depth + 1)) n
    refine follows_note ?_ fun here => ?_
    · split
      · exact mono_pure _
      · exact mono_bind (mono_anyOf (fun f _ => mono_own s n f) _) fun _ => mono_anyOf (fun f _ => led f) _
    rw [same.facts n here]
    split
    · exact follows_refl _
    refine follows_bind (fun _ => mono_anyOf (fun f _ => led f) _)
      (follows_anyOf (fun f _ => mono_own s n f) (fun f _ => ?_) _)
      fun _ => follows_anyOf (fun f _ => led f) (fun f _ => ?_) _
    · refine follows_bind (fun j => ?_) (follows_judge same _ _) fun _ => follows_refl _
      split <;> exact mono_pure _
    · cases f.1 with
      | set m => exact follows_step same (mono _) (h _) _ _ _
      | _ => exact follows_refl _
  | computed q => exact h _ _
  | via t q =>
    unfold walk walkVia
    have led := mono_led (St := St) (mono (depth + 1)) ⟨n.object, t⟩ q
    have facts : Mono (do
        note (.facts ⟨n.object, t⟩)
        match (St.facts ⟨n.object, t⟩).known with
        | none => pure .unknown
        | some l => anyOf (fun f =>
            match f.1.names with
            | some p => step St (go (depth + 1)) ⟨n.object, t⟩ f ⟨p, q⟩
            | none => pure .no) l .no) := by
      refine mono_bind (mono_note _) fun _ => ?_
      split
      · exact mono_pure _
      · exact mono_anyOf (fun f _ => led f) _
    refine follows_note ?_ fun here => ?_
    · split
      · exact mono_pure _
      · exact facts
    rw [same.rule _ here]
    split
    · exact follows_refl _
    refine follows_note ?_ fun here => ?_
    · split
      · exact mono_pure _
      · exact mono_anyOf (fun f _ => led f) _
    rw [same.facts _ here]
    split
    · exact follows_refl _
    refine follows_anyOf (fun f _ => led f) (fun f _ => ?_) _
    cases f.1.names with
    | some p => exact follows_step same (mono _) (h _) _ _ _
    | none => exact follows_refl _
  | union a b iha ihb =>
    unfold walk
    refine follows_bind (fun x => ?_) iha fun x => ?_
    · split
      · exact mono_pure _
      · exact mono_bind (mono_walk mono _ _ _ _) fun _ => mono_pure _
    · split
      · exact follows_refl _
      · exact follows_bind (fun _ => mono_pure _) ihb fun _ => follows_refl _
  | inter a b iha ihb =>
    unfold walk
    refine follows_bind (fun x => ?_) iha fun x => ?_
    · split
      · exact mono_pure _
      · exact mono_bind (mono_walk mono _ _ _ _) fun _ => mono_pure _
    · split
      · exact follows_refl _
      · exact follows_bind (fun _ => mono_pure _) ihb fun _ => follows_refl _
  | excl a b iha ihb =>
    unfold walk
    refine follows_bind (fun x => ?_) iha fun x => ?_
    · split
      · exact mono_pure _
      · exact mono_bind (mono_walk mono _ _ _ _) fun _ => mono_pure _
    · split
      · exact follows_refl _
      · exact follows_bind (fun _ => mono_pure _) ihb fun _ => follows_refl _

theorem follows_visit (limit : Nat) (s : Subject) (fuel depth : Nat) (n : Subjectset) :
    Follows D (visit St limit s fuel depth n) (visit Tt limit s fuel depth n) := by
  induction fuel generalizing depth n with
  | zero =>
    unfold visit
    exact follows_refl _
  | succ fuel ih =>
    unfold visit
    have after := mono_enter St limit s fuel depth n (mono_visit _ _ _ _)
    refine follows_bind (fun σ => ?_) (follows_refl _) fun σ => ?_
    · split
      · exact mono_pure _
      split
      · exact mono_throw _
      exact mono_bind (mono_note _) fun _ => after
    split
    · exact follows_refl _
    split
    · exact follows_refl _
    refine follows_note after fun here => ?_
    rw [same.rule n here]
    split
    · exact follows_refl _
    · exact follows_refl _
    refine follows_bind (fun _ => mono_bind (fun _ => ⟨[], by simp⟩) fun _ =>
      mono_bind (mono_walk (mono_visit _ _ _ _) _ _ _ _) fun _ => mono_close _ _ _)
      (follows_refl _) fun σ₁ => follows_bind (fun _ =>
        mono_bind (mono_walk (mono_visit _ _ _ _) _ _ _ _) fun _ => mono_close _ _ _)
        (follows_refl _) fun _ => follows_bind (fun _ => mono_close _ _ _)
          (follows_walk same (mono_visit _ _ _ _) ih _ _ _ _) fun _ => follows_refl _

end

end SungmaCheck.EarlyStop
