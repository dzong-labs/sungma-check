import SungmaCheck.EarlyStopRun
import SungmaCheck.EarlyStopSolve

/-!
# What the walk finds

For any answers `Q` that give what the reads made do, every value the walk
remembers is the one the bounds of `Reads.lean` give, and the facts it carries are
grounds.
-/

namespace SungmaCheck.EarlyStop

open Evaluator

/-! ## The reads made -/

section
variable (St : Store) (D : List ReadMade) (n : Subjectset) (f : Subject × Nat)

/-- The reads made show the fact counts. -/
def Counts : Prop := ∀ r ∈ refersTo n f.1, .rule r ∈ D ∧ St.passes f.2 r = some true

/-- Its relations were read, and none shows it orphaned. -/
def May : Prop := ∀ r ∈ refersTo n f.1, .rule r ∈ D ∧ St.passes f.2 r ≠ some false

def Dead : Prop := ∃ r ∈ refersTo n f.1, .rule r ∈ D ∧ St.passes f.2 r = some false

/-- The fact is one of those a bound is taken over. -/
def Alive (up : Bool) : Prop := Counts St D n f ∨ up = true ∧ May St D n f

end

/-- `Q` gives what the reads in `D` do. -/
structure Fits (St : Store) (D : List ReadMade) (Q : Reads) : Prop where
  rule : ∀ n, .rule n ∈ D → Q.rule n = St.answers.rule n
  unread : ∀ n, .facts n ∈ D → (St.facts n).known = none → Q.facts n = none
  facts : ∀ n l, .facts n ∈ D → (St.facts n).known = some l → ∃ g, Q.facts n = some g ∧
    (∀ s w, (s, w) ∈ l → Counts St D n (s, w) → g s ∧ ¬ Q.unjudged n s) ∧
    (∀ s w, (s, w) ∈ l → May St D n (s, w) → g s) ∧
    (∀ s, g s → ∃ w, (s, w) ∈ l ∧ ¬ Dead St D n (s, w)) ∧
    ∀ s, g s → ¬ Q.unjudged n s → (∀ w, (s, w) ∈ l → May St D n (s, w) ∨ Dead St D n (s, w)) →
      ∃ w, (s, w) ∈ l ∧ Counts St D n (s, w)

/-! ## Terms for parts of a rule -/

/-- `t` says `A`, and `B` follows from the facts a lower bound of it was reached
from. No side of a `!` is left in it. -/
structure Item (Q : Reads) (s : Subject) (K : Memo) (A : Bool → (Subjectset → Prop) → Prop)
    (B : FactList → (Subjectset → Prop) → Prop) (t : Term) : Prop where
  under : ∀ up P N, (∀ m v, (m, v) ∈ K → (P m ↔ den up v)) → LitN up N → A up P → t.Sem up P N
  over : ∀ up P N, (∀ m v, (m, v) ∈ K → (P m ↔ den up v)) → LitN up N → t.Sem up P N → A up P
  cert : ∀ (H X : Bound) (P : FactList → Subjectset → Prop) g,
    (∀ m h, H.find (.var m) = some h →
      (∀ f ∈ h, Cnt Q f) ∧ ∀ g', (∀ f ∈ h, f ∈ g') → P g' m) →
    (∀ m h, (m, .yes h) ∈ K → (∀ f ∈ h, Cnt Q f) ∧ ∀ g', (∀ f ∈ h, f ∈ g') → P g' m) →
    t.holds false H X = some g → (∀ f ∈ g, Cnt Q f) ∧ ∀ g', (∀ f ∈ g, f ∈ g') → B g' (P g')
  excluded : t.excluded = []

section
variable {Q : Reads} {s : Subject} {K : Memo} {A A' : Bool → (Subjectset → Prop) → Prop}
  {B : FactList → (Subjectset → Prop) → Prop} {t x y : Term}

theorem Item.weaken {K' : Memo} (h : Item Q s K A B t) (memo : ∀ e ∈ K, e ∈ K') :
    Item Q s K' A B t where
  under up P N known := h.under up P N fun m v k => known m v (memo _ k)
  over up P N known := h.over up P N fun m v k => known m v (memo _ k)
  cert H X P g vars known := h.cert H X P g vars fun m v k => known m v (memo _ k)
  excluded := h.excluded

theorem Item.convert (h : Item Q s K A B t) (over : ∀ up P, A up P → A' up P)
    (under : t.isYes ∨ ∀ up P, A' up P → A up P) : Item Q s K A' B t where
  under up P N known lits a := by
    rcases under with yes | under
    · obtain ⟨g, rfl⟩ := isYes_iff.1 yes
      trivial
    · exact h.under up P N known lits (under up P a)
  over up P N known lits sem := over up P (h.over up P N known lits sem)
  cert := h.cert
  excluded := h.excluded

theorem Item.none (none_ : ∀ up P, ¬ A up P) : Item Q s K A B (.lit .no) where
  under up P _ _ _ a := (none_ up P a).elim
  over _ _ _ _ _ sem := by simp [Term.Sem, den] at sem
  cert _ _ _ _ _ _ holds := by simp [Term.holds] at holds
  excluded := rfl

theorem Item.unknown (is : ∀ up P, A up P ↔ up = true) : Item Q s K A B (.lit .unknown) where
  under up P _ _ _ a := (is up P).1 a
  over up P _ _ _ sem := (is up P).2 sem
  cert _ _ _ _ _ _ holds := by simp [Term.holds] at holds
  excluded := rfl

theorem Item.yes {g : FactList} (holds_ : ∀ up P, A up P) (counted : ∀ f ∈ g, Cnt Q f)
    (cert_ : ∀ g' P, (∀ f ∈ g, f ∈ g') → B g' P) : Item Q s K A B (.lit (.yes g)) where
  under _ _ _ _ _ _ := trivial
  over up P _ _ _ _ := holds_ up P
  cert _ _ P h _ _ holds := by
    cases holds
    exact ⟨counted, fun g' le => cert_ g' (P g') le⟩
  excluded := rfl

theorem excluded_mkOr_nil (a : x.excluded = []) (b : y.excluded = []) : (x.mkOr y).excluded = [] := by
  unfold Term.mkOr
  split <;> simp_all [Term.excluded]

theorem Item.or {A₁ A₂ : Bool → (Subjectset → Prop) → Prop} (hx : Item Q s K A₁ B x)
    (hy : Item Q s K A₂ B y) : Item Q s K (fun up P => A₁ up P ∨ A₂ up P) B (x.mkOr y) where
  under up P N known lits a := (sem_mkOr _ _).2
    (a.imp (hx.under up P N known lits) (hy.under up P N known lits))
  over up P N known lits sem := ((sem_mkOr _ _).1 sem).imp (hx.over up P N known lits)
    (hy.over up P N known lits)
  cert H X P g vars known holds := (holds_mkOr holds).elim (hx.cert H X P g vars known)
    (hy.cert H X P g vars known)
  excluded := excluded_mkOr_nil hx.excluded hy.excluded

/-- A variable, or a remembered value. -/
def Child (K : Memo) (m : Subjectset) (t : Term) : Prop :=
  t = .var m ∨ ∃ v, t = .lit v ∧ (m, v) ∈ K

theorem Child.item {m : Subjectset} (h : Child K m t) :
    Item Q s K (fun _ P => P m) (fun _ P => P m) t := by
  rcases h with rfl | ⟨v, rfl, mem⟩
  · exact ⟨fun _ _ _ _ _ a => a, fun _ _ _ _ _ sem => sem,
      fun _ _ _ g vars _ holds => vars m g holds, rfl⟩
  refine ⟨fun up P N known _ a => (known m v mem).1 a, fun up P N known _ sem => (known m v mem).2 sem,
    fun H X P g _ known holds => ?_, rfl⟩
  cases v with
  | no => simp [Term.holds] at holds
  | unknown => simp [Term.holds] at holds
  | yes h =>
    cases holds
    exact known m _ mem

theorem Item.rep {n : Subjectset} {e : Rewrite} (h : Item Q s K A B t)
    (under : ∀ up P (M : Rewrite → Prop), Row Q s up n P M e → A up P)
    (over : ∀ up P (M : Rewrite → Prop), A up P → Row Q s up n P M e)
    (cert_ : ∀ g P, B g P → Row (onlyReads Q g) s false n P (fun b => Q.upper n b s) e) :
    Rep Q s K n e t := by
  refine ⟨[], ⟨fun up P N M known lits _ row => h.under up P N known lits (under up P M row),
    fun up P N M known lits _ sem => over up P M (h.over up P N known lits sem),
    fun H X N P g vars known _ _ _ holds => ?_⟩, by simp, by simp, by simp [h.excluded], by simp⟩
  have out := h.cert H X P g vars known holds
  exact ⟨out.1, fun g' le => cert_ g' _ (out.2 g' le)⟩

end

/-! ## What a walk leaves behind -/

/-- `m` is being walked or pending, with the number `j`. -/
def Num (σ : State) (m : Subjectset) (j : Nat) : Prop :=
  (m, j) ∈ σ.opened ∨ ∃ t, (m, j, t) ∈ σ.pending

def Low (low : Option Nat) (j : Nat) : Prop := ∃ a, low = some a ∧ a ≤ j

def Memoed (σ : State) (m : Subjectset) : Prop := ∃ v, (m, v) ∈ σ.memo

structure Inv (Q : Reads) (s : Subject) (σ : State) : Prop where
  sound : Sound Q s σ.memo
  opened_num : ∀ x ∈ σ.opened, x.2 < σ.walked.length
  pending_num : ∀ x ∈ σ.pending, x.2.1 < σ.walked.length
  pending_rep : ∀ x ∈ σ.pending, ∃ e, Q.rule x.1 = some (some e) ∧ Rep Q s σ.memo x.1 e x.2.2
  pending_vars : ∀ x ∈ σ.pending, ∀ m ∈ x.2.2.vars, Memoed σ m ∨ ∃ j, Num σ m j
  opened_fresh : ∀ x ∈ σ.opened, ¬ Memoed σ x.1
  pending_fresh : ∀ x ∈ σ.pending, ¬ Memoed σ x.1
  apart : ∀ x ∈ σ.pending, ∀ i, (x.1, i) ∉ σ.opened
  once : (σ.pending.map (·.1)).Nodup

structure Grows (σ σ' : State) : Prop where
  memo : ∀ x ∈ σ.memo, x ∈ σ'.memo
  opened : σ'.opened = σ.opened
  walked : ∃ w, σ'.walked = σ.walked ++ w
  pending : ∃ p, σ'.pending = p ++ σ.pending ∧ ∀ x ∈ p, σ.walked.length ≤ x.2.1

/-- What a term and its low number say about the state. -/
def RefOk (σ : State) (r : Ref) : Prop :=
  ∀ m ∈ r.1.vars, Memoed σ m ∨ ∃ j, Num σ m j ∧ Low r.2 j

structure Post (Q : Reads) (s : Subject) (σ : State) (r : Ref) (σ' : State) : Prop where
  inv : Inv Q s σ'
  grows : Grows σ σ'
  ref : RefOk σ' r
  fresh : ∀ x ∈ σ'.pending, x ∈ σ.pending ∨
    ∀ m ∈ x.2.2.vars, Memoed σ' m ∨ ∃ j, Num σ' m j ∧ (Low r.2 j ∨ σ.walked.length ≤ j)

section
variable {Q : Reads} {s : Subject} {σ σ₁ σ₂ : State} {r r₁ r₂ : Ref}

theorem Grows.refl (σ : State) : Grows σ σ :=
  ⟨fun _ h => h, rfl, ⟨[], by simp⟩, ⟨[], by simp⟩⟩

theorem Grows.memoed (g : Grows σ σ₁) {m : Subjectset} (h : Memoed σ m) : Memoed σ₁ m :=
  h.imp fun _ k => g.memo _ k

theorem Grows.num (g : Grows σ σ₁) {m : Subjectset} {j : Nat} (h : Num σ m j) : Num σ₁ m j := by
  rcases h with h | ⟨t, h⟩
  · exact .inl (g.opened ▸ h)
  · obtain ⟨p, eq, _⟩ := g.pending
    exact .inr ⟨t, eq ▸ List.mem_append_right _ h⟩

theorem Grows.length (g : Grows σ σ₁) : σ.walked.length ≤ σ₁.walked.length := by
  obtain ⟨w, eq⟩ := g.walked
  simp [eq]

theorem Grows.trans (a : Grows σ σ₁) (b : Grows σ₁ σ₂) : Grows σ σ₂ := by
  refine ⟨fun x h => b.memo _ (a.memo _ h), b.opened.trans a.opened, ?_, ?_⟩
  · obtain ⟨w, h⟩ := a.walked
    obtain ⟨w', h'⟩ := b.walked
    exact ⟨w ++ w', by rw [h', h, List.append_assoc]⟩
  · obtain ⟨p, h, new⟩ := a.pending
    obtain ⟨p', h', new'⟩ := b.pending
    refine ⟨p' ++ p, by rw [h', h, List.append_assoc], fun x hx => ?_⟩
    rcases List.mem_append.1 hx with hx | hx
    · exact Nat.le_trans a.length (new' x hx)
    · exact new x hx

theorem Low.lower_left {a b : Option Nat} {j : Nat} (h : Low a j) : Low (lower a b) j := by
  obtain ⟨x, rfl, le⟩ := h
  cases b with
  | none => exact ⟨x, rfl, le⟩
  | some y => exact ⟨min x y, rfl, Nat.le_trans (Nat.min_le_left _ _) le⟩

theorem Low.lower_right {a b : Option Nat} {j : Nat} (h : Low b j) : Low (lower a b) j := by
  obtain ⟨x, rfl, le⟩ := h
  cases a with
  | none => exact ⟨x, rfl, le⟩
  | some y => exact ⟨min y x, rfl, Nat.le_trans (Nat.min_le_right _ _) le⟩

/-- A state that differs only in its reads. -/
theorem Post.reads (inv : Inv Q s σ) (new : List ReadMade) (no : r.1.vars = []) :
    Post Q s σ r { σ with reads := σ.reads ++ new } :=
  ⟨⟨inv.sound, inv.opened_num, inv.pending_num, inv.pending_rep, inv.pending_vars,
    inv.opened_fresh, inv.pending_fresh, inv.apart,
    inv.once⟩, ⟨fun _ h => h, rfl, ⟨[], by simp⟩, ⟨[], by simp⟩⟩,
    by simp [RefOk, no], fun _ h => .inl h⟩

theorem Post.refl (inv : Inv Q s σ) (no : r.1.vars = []) : Post Q s σ r σ :=
  ⟨inv, .refl _, by simp [RefOk, no], fun _ h => .inl h⟩

/-- One walk after another, their terms combined. -/
theorem Post.trans {r : Ref} (a : Post Q s σ r₁ σ₁) (b : Post Q s σ₁ r₂ σ₂)
    (low : r.2 = lower r₁.2 r₂.2) (vars : ∀ m ∈ r.1.vars, m ∈ r₁.1.vars ∨ m ∈ r₂.1.vars) :
    Post Q s σ r σ₂ := by
  have left : ∀ j, Low r₁.2 j → Low r.2 j := fun j h => low ▸ h.lower_left
  have right : ∀ j, Low r₂.2 j → Low r.2 j := fun j h => low ▸ h.lower_right
  refine ⟨b.inv, a.grows.trans b.grows, fun m hm => ?_, fun x hx => ?_⟩
  · rcases vars m hm with h | h
    · rcases a.ref m h with k | ⟨j, num, k⟩
      · exact .inl (b.grows.memoed k)
      · exact .inr ⟨j, b.grows.num num, left j k⟩
    · exact (b.ref m h).imp id fun ⟨j, num, k⟩ => ⟨j, num, right j k⟩
  · rcases b.fresh x hx with old | new
    · rcases a.fresh x old with older | new
      · exact .inl older
      refine .inr fun m hm => ?_
      rcases new m hm with k | ⟨j, num, k⟩
      · exact .inl (b.grows.memoed k)
      · exact .inr ⟨j, b.grows.num num, k.imp_left (left j)⟩
    · refine .inr fun m hm => (new m hm).imp id fun ⟨j, num, k⟩ => ⟨j, num, ?_⟩
      exact k.imp (right j) (Nat.le_trans a.grows.length)

end

/-! ## The walk -/

section
variable {St : Store} {D : List ReadMade} {Q : Reads} {s : Subject}

/-- What `go` does to the states it is run in, when the reads it makes are in
`D`. -/
def Goes (D : List ReadMade) (Q : Reads) (s : Subject) (m : Subjectset) (go : M Ref) : Prop :=
  ∀ σ r σ', Inv Q s σ → run go σ = (.ok r, σ') → (∀ x ∈ σ'.reads, x ∈ D) →
    Post Q s σ r σ' ∧ Child σ'.memo m r.1

theorem judge_spec {w : Nat} {rs : List Subjectset} {σ σ' : State} {j : Judgment}
    (h : run (judge St w rs) σ = (.ok j, σ')) :
    (∃ new, σ' = { σ with reads := σ.reads ++ new }) ∧ ((∀ x ∈ σ'.reads, x ∈ D) →
      match j with
      | .counts => ∀ r ∈ rs, .rule r ∈ D ∧ St.passes w r = some true
      | .orphaned => ∃ r ∈ rs, .rule r ∈ D ∧ St.passes w r = some false
      | .unjudged => (∀ r ∈ rs, .rule r ∈ D ∧ St.passes w r ≠ some false) ∧
          ∃ r ∈ rs, St.passes w r = none) := by
  induction rs generalizing σ σ' j with
  | nil =>
    cases h
    exact ⟨⟨[], by simp⟩, fun _ => by simp⟩
  | cons r rs ih =>
    unfold judge at h
    obtain ⟨_, σ₁, noted_, h⟩ := run_ok h
    rw [run_note] at noted_
    obtain ⟨new, eq, here, _⟩ := noted_eq (.rule r) σ
    cases noted_
    rw [eq] at h
    split at h
    next no =>
      cases h
      exact ⟨⟨new, rfl⟩, fun sub => ⟨r, List.mem_cons_self, sub _ here, no⟩⟩
    next yes =>
      obtain ⟨⟨more, rfl⟩, spec⟩ := ih h
      refine ⟨⟨new ++ more, by simp⟩, fun sub => ?_⟩
      have mine : .rule r ∈ D := sub _ (List.mem_append_left _ here)
      have spec := spec sub
      cases j with
      | counts => exact List.forall_mem_cons.2 ⟨⟨mine, yes⟩, spec⟩
      | orphaned =>
        obtain ⟨x, hx, k⟩ := spec
        exact ⟨x, List.mem_cons_of_mem _ hx, k⟩
      | unjudged =>
        obtain ⟨all, x, hx, k⟩ := spec
        exact ⟨List.forall_mem_cons.2 ⟨⟨mine, by simp [yes]⟩, all⟩, x, List.mem_cons_of_mem _ hx, k⟩
    next unknown =>
      obtain ⟨j', σ₂, ran, h⟩ := run_ok h
      obtain ⟨⟨more, rfl⟩, spec⟩ := ih ran
      cases j' with
      | orphaned =>
        cases h
        refine ⟨⟨new ++ more, by simp⟩, fun sub => ?_⟩
        obtain ⟨x, hx, k⟩ := spec sub
        exact ⟨x, List.mem_cons_of_mem _ hx, k⟩
      | counts =>
        cases h
        refine ⟨⟨new ++ more, by simp⟩, fun sub => ?_⟩
        have mine : .rule r ∈ D := sub _ (List.mem_append_left _ here)
        have spec := spec sub
        exact ⟨List.forall_mem_cons.2 ⟨⟨mine, by simp [unknown]⟩,
          fun x hx => ⟨(spec x hx).1, by simp [(spec x hx).2]⟩⟩, r, List.mem_cons_self, unknown⟩
      | unjudged =>
        cases h
        refine ⟨⟨new ++ more, by simp⟩, fun sub => ?_⟩
        have mine : .rule r ∈ D := sub _ (List.mem_append_left _ here)
        exact ⟨List.forall_mem_cons.2 ⟨⟨mine, by simp [unknown]⟩, (spec sub).1⟩, r,
          List.mem_cons_self, unknown⟩

/-- A read made first, and the run after it. -/
theorem run_note_bind {β : Type} {r : ReadMade} {f : Unit → M β} {σ σ' : State} {b : β}
    (mono : Mono (f ())) (ran : run (note r >>= f) σ = (.ok b, σ'))
    (sub : ∀ x ∈ σ'.reads, x ∈ D) :
    r ∈ D ∧ ∃ new, run (f ()) { σ with reads := σ.reads ++ new } = (.ok b, σ') := by
  obtain ⟨new, eq, here, _⟩ := noted_eq r σ
  simp only [run_bind, run_note, eq] at ran
  exact ⟨mono.sub ran sub r here, new, ran⟩

theorem anyOf_yes {γ : Type} {f : γ → M Ref} {xs : List γ} {acc : Ref} (yes : acc.1.isYes) :
    anyOf f xs acc = pure acc := by
  cases xs <;> simp [anyOf, yes]

theorem not_alive_of_dead {n : Subjectset} {f : Subject × Nat} (h : Dead St D n f) (up : Bool) :
    ¬ Alive St D n f up := by
  obtain ⟨r, refers, _, no⟩ := h
  rintro (k | ⟨_, k⟩)
  · exact absurd ((k r refers).2.symm.trans no) (by simp)
  · exact (k r refers).2 no

theorem alive_of_unjudged {n : Subjectset} {f : Subject × Nat} (may : May St D n f)
    (unknown : ∃ r ∈ refersTo n f.1, St.passes f.2 r = none) (up : Bool) :
    Alive St D n f up ↔ up = true := by
  refine ⟨?_, fun h => .inr ⟨h, may⟩⟩
  rintro (k | ⟨k, _⟩)
  · obtain ⟨r, refers, none_⟩ := unknown
    cases (k r refers).2.symm.trans none_
  · exact k

/-- Kleene's or over `xs`, given what each gives. -/
theorem anyOf_spec {γ : Type} {f : γ → M Ref} {xs : List γ}
    {A : γ → Bool → (Subjectset → Prop) → Prop} {Fact : γ → Prop}
    {B : FactList → (Subjectset → Prop) → Prop} (mono : ∀ x ∈ xs, Mono (f x))
    (each : ∀ x ∈ xs, ∀ σ r σ', Inv Q s σ → run (f x) σ = (.ok r, σ') → (∀ y ∈ σ'.reads, y ∈ D) →
      Post Q s σ r σ' ∧ Item Q s σ'.memo (A x) B r.1 ∧ Fact x)
    (acc : Ref) (done : Bool → (Subjectset → Prop) → Prop) (σ₀ σ σ' : State) (r : Ref)
    (before : Post Q s σ₀ acc σ) (item : Item Q s σ.memo done B acc.1)
    (ran : run (anyOf f xs acc) σ = (.ok r, σ')) (sub : ∀ y ∈ σ'.reads, y ∈ D) :
    Post Q s σ₀ r σ' ∧ Item Q s σ'.memo (fun up P => done up P ∨ ∃ x ∈ xs, A x up P) B r.1 ∧
      (r.1.isYes ∨ ∀ x ∈ xs, Fact x) := by
  induction xs generalizing acc done σ with
  | nil =>
    cases ran
    exact ⟨before, item.convert (fun _ _ => .inl) (.inr fun _ _ h => h.resolve_right (by simp)),
      .inr (by simp)⟩
  | cons x xs ih =>
    unfold anyOf at ran
    split at ran
    next yes =>
      cases ran
      exact ⟨before, item.convert (fun _ _ => .inl) (.inl yes), .inl yes⟩
    next =>
      obtain ⟨rx, σ₁, ranx, rest⟩ := run_ok ran
      have later := (mono_anyOf (fun z hz => mono z (List.mem_cons_of_mem _ hz)) _).sub rest sub
      obtain ⟨post, itemx, fact⟩ := each x List.mem_cons_self σ rx σ₁ before.inv ranx later
      have both : Post Q s σ₀ (acc.or rx) σ₁ :=
        before.trans post rfl vars_mkOr
      have out := ih (fun z hz => mono z (List.mem_cons_of_mem _ hz))
        (fun z hz => each z (List.mem_cons_of_mem _ hz)) (acc.or rx)
        (fun up P => done up P ∨ A x up P) σ₁ both
        ((item.weaken post.grows.memo).or itemx) rest
      refine ⟨out.1, out.2.1.convert (fun up P h => ?_) (.inr fun up P h => ?_), ?_⟩
      · rcases h with (h | h) | ⟨y, hy, h⟩
        · exact .inl h
        · exact .inr ⟨x, List.mem_cons_self, h⟩
        · exact .inr ⟨y, List.mem_cons_of_mem _ hy, h⟩
      · rcases h with h | ⟨y, hy, h⟩
        · exact .inl (.inl h)
        rcases List.mem_cons.1 hy with rfl | hy
        · exact .inl (.inr h)
        · exact .inr ⟨y, hy, h⟩
      · exact out.2.2.imp id fun all => List.forall_mem_cons.2 ⟨fact, all⟩

end

/-! ## Following a fact -/

section
variable {St : Store} {D : List ReadMade} {Q : Reads} {s : Subject} (fits : Fits St D Q)
include fits

theorem counted_of_counts {n : Subjectset} {l : List (Subject × Nat)} {u : Subject} {w : Nat}
    (read : .facts n ∈ D) (known : (St.facts n).known = some l) (mem : (u, w) ∈ l)
    (counts : Counts St D n (u, w)) : Cnt Q (n, u) := by
  obtain ⟨g, facts, sound, _⟩ := fits.facts n l read known
  obtain ⟨gu, judged⟩ := sound u w mem counts
  have own := counts n List.mem_cons_self
  obtain ⟨a, is, passes⟩ : ∃ a, (St.rule n).known = some a ∧ (a.any fun x => decide (x.2 ≤ w)) = true := by
    simpa [Store.passes] using own.2
  cases a with
  | none => cases passes
  | some x =>
    have rule : Q.rule n = some (some x.1) := by
      rw [fits.rule n own.1]
      simp [Store.answers, is]
    exact ⟨by simp [Reads.least, rule], g, facts, gu, judged⟩

/-- The instances of a fact that are alive make it one the bound has. -/
theorem has_of_alive {n : Subjectset} {l : List (Subject × Nat)} {u : Subject} {w : Nat}
    (read : .facts n ∈ D) (known : (St.facts n).known = some l) (mem : (u, w) ∈ l) {up : Bool}
    (alive : Alive St D n (u, w) up) : Has Q up n u := by
  rcases alive with counts | ⟨rfl, may⟩
  · have counted := counted_of_counts fits read known mem counts
    cases up with
    | false => exact counted
    | true =>
      obtain ⟨g, facts, sound, _⟩ := fits.facts n l read known
      refine ⟨fun no => ?_, fun g' h => ?_⟩
      · have := counted.1
        simp [Reads.least, no] at this
      · cases facts.symm.trans h
        exact (sound u w mem counts).1
  · obtain ⟨g, facts, _, keeps, _⟩ := fits.facts n l read known
    refine ⟨fun no => ?_, fun g' h => ?_⟩
    · have own := may n List.mem_cons_self
      rw [fits.rule n own.1] at no
      obtain ⟨a, is, eq⟩ := Option.map_eq_some_iff.1
        (show (St.rule n).known.map (·.map Prod.fst) = some Option.none from no)
      cases a with
      | some x => cases eq
      | none => exact own.2 (by simp [Store.passes, is])
    · cases facts.symm.trans h
      exact keeps u w mem may

/-- A fact the bound has, its instances all judged, has one that is alive. -/
theorem alive_of_has {n : Subjectset} {l : List (Subject × Nat)} {u : Subject}
    (read : .facts n ∈ D) (known : (St.facts n).known = some l) {up : Bool} (has : Has Q up n u)
    (judged : ∀ w, (u, w) ∈ l → May St D n (u, w) ∨ Dead St D n (u, w)) :
    ∃ w, (u, w) ∈ l ∧ Alive St D n (u, w) up := by
  obtain ⟨g, facts, _, _, back, counting⟩ := fits.facts n l read known
  cases up with
  | true =>
    obtain ⟨w, mem, live⟩ := back u (has.2 g facts)
    exact ⟨w, mem, .inr ⟨rfl, (judged w mem).resolve_right live⟩⟩
  | false =>
    obtain ⟨_, g', h, gu, unj⟩ := has
    cases facts.symm.trans h
    obtain ⟨w, mem, counts⟩ := counting u gu unj judged
    exact ⟨w, mem, .inl counts⟩

omit fits in
theorem has_onlyReads {n : Subjectset} {u : Subject} {g : FactList} (counted : Cnt Q (n, u))
    (mem : (n, u) ∈ g) : Has (onlyReads Q g) false n u := by
  obtain ⟨live, f, facts, fu, judged⟩ := counted
  exact ⟨live, fun s => f s ∧ (n, s) ∈ g, by simp [onlyReads] at facts ⊢
                                             exact ⟨f, facts, rfl⟩, ⟨fu, mem⟩, judged⟩

/-- What `step` gives for the instance `(u, w)` under `n`, leading to `m`. -/
theorem step_spec {go : Subjectset → M Ref} {n m : Subjectset} {u : Subject} {w : Nat}
    {l : List (Subject × Nat)} (read : .facts n ∈ D) (known : (St.facts n).known = some l)
    (mem : (u, w) ∈ l) (mono : Mono (go m)) (goes : Goes D Q s m (go m)) (σ : State) (r : Ref)
    (σ' : State) (inv : Inv Q s σ) (ran : run (step St go n (u, w) m) σ = (.ok r, σ'))
    (sub : ∀ x ∈ σ'.reads, x ∈ D) :
    Post Q s σ r σ' ∧
      Item Q s σ'.memo (fun up P => Alive St D n (u, w) up ∧ P m)
        (fun g P => Has (onlyReads Q g) false n u ∧ P m) r.1 ∧
      (May St D n (u, w) ∨ Dead St D n (u, w)) := by
  unfold step at ran
  obtain ⟨j, σ₁, judged, ran⟩ := run_ok ran
  obtain ⟨⟨new, rfl⟩, spec⟩ := judge_spec (D := D) judged
  have before : Post Q s σ Ref.no { σ with reads := σ.reads ++ new } := Post.reads inv new rfl
  have spec := spec (by
    refine Mono.sub ?_ ran sub
    split
    · exact mono_pure _
    · exact mono_bind mono fun _ => mono_pure _
    · exact mono_bind mono fun _ => mono_pure _)
  cases j with
  | orphaned =>
    cases ran
    have dead : Dead St D n (u, w) := spec
    exact ⟨before, Item.none fun up P h => not_alive_of_dead dead up h.1, .inr dead⟩
  | counts =>
    obtain ⟨a, σ₂, went, ran⟩ := run_ok ran
    cases ran
    have counts : Counts St D n (u, w) := spec
    obtain ⟨post, child⟩ := goes _ a σ' before.inv went sub
    have may : May St D n (u, w) := fun x hx => ⟨(counts x hx).1, by simp [(counts x hx).2]⟩
    have counted := counted_of_counts fits read known mem counts
    have inner : Item Q s σ'.memo (fun _ P => P m) (fun _ P => P m) a.1 := child.item
    refine ⟨before.trans post ?_ fun x hx => .inr (vars_mkCite (f := (n, u)) (t := a.1) ▸ hx), ?_, .inl may⟩
    · cases h : a.2 <;> simp [Ref.cite, Ref.no, lower, h]
    refine ⟨fun up P N k lits h => (sem_mkCite _ _).2 (inner.under up P N k lits h.2),
      fun up P N k lits sem => ⟨.inl counts, inner.over up P N k lits ((sem_mkCite _ _).1 sem)⟩,
      fun H X P g vars memo holds => ?_, (excluded_mkCite (f := (n, u)) (t := a.1)).trans inner.excluded⟩
    obtain ⟨x, hx, both⟩ := holds_mkCite holds
    have out := inner.cert H X P x vars memo hx
    refine ⟨fun f hf => ?_, fun g' le => ⟨?_, ?_⟩⟩
    · rcases (both f).1 hf with rfl | hf
      · exact counted
      · exact out.1 f hf
    · exact has_onlyReads counted (le _ ((both _).2 (.inl rfl)))
    · exact out.2 g' fun f hf => le f ((both f).2 (.inr hf))
  | unjudged =>
    obtain ⟨a, σ₂, went, ran⟩ := run_ok ran
    cases ran
    obtain ⟨may, unknown⟩ := spec
    obtain ⟨post, child⟩ := goes _ a σ' before.inv went sub
    have inner : Item Q s σ'.memo (fun _ P => P m) (fun _ P => P m) a.1 := child.item
    have alive := alive_of_unjudged (St := St) (D := D) (f := (u, w)) may unknown
    have sem : ∀ up P N, ((Term.lit .unknown).mkAnd a.1).Sem up P N ↔ up = true ∧ a.1.Sem up P N :=
      fun up P N => sem_mkAnd _ _
    refine ⟨before.trans post ?_ fun x hx => .inr ?_, ?_, .inl may⟩
    · cases h : a.2 <;> simp [Ref.and, Ref.unknown, Ref.no, lower, h]
    · exact (vars_mkAnd _ hx).resolve_left (by simp [Term.vars, Ref.unknown])
    refine ⟨fun up P N k lits h => (sem up P N).2 ⟨(alive up).1 h.1, inner.under up P N k lits h.2⟩,
      fun up P N k lits h => ?_, fun H X P g vars memo holds => ?_, ?_⟩
    · have := (sem up P N).1 h
      exact ⟨(alive up).2 this.1, inner.over up P N k lits this.2⟩
    · obtain ⟨x, y, hx, _⟩ := holds_mkAnd holds
      simp [Ref.unknown, Term.holds] at hx
    · have no := inner.excluded
      change ((Term.lit .unknown).mkAnd a.1).excluded = []
      unfold Term.mkAnd
      split <;> simp_all [Term.excluded]

end

section
variable {St : Store} {D : List ReadMade} {Q : Reads} {s : Subject} (fits : Fits St D Q)
include fits
variable {go : Nat → Subjectset → M Ref} (mono : ∀ d m, Mono (go d m))
  (goes : ∀ d m, Goes D Q s m (go d m))
include mono goes

/-- `this` gives a term for the facts under `n`. -/
theorem walkThis_spec (n : Subjectset) (live : Q.rule n ≠ some Option.none) (depth : Nat)
    (σ : State) (r : Ref) (σ' : State)
    (inv : Inv Q s σ) (ran : run (walkThis St go s n depth) σ = (.ok r, σ'))
    (sub : ∀ x ∈ σ'.reads, x ∈ D) : Post Q s σ r σ' ∧ Rep Q s σ'.memo n .this r.1 := by
  unfold walkThis at ran
  have led := mono_nested (St := St) (mono (depth + 1)) n
  obtain ⟨read, new, ran⟩ := run_note_bind (by
    split
    · exact mono_pure _
    · exact mono_bind (mono_anyOf (fun f _ => mono_own s n f) _) fun _ => mono_anyOf (fun f _ => led f) _)
    ran sub
  have start : Post Q s σ Ref.no { σ with reads := σ.reads ++ new } := Post.reads inv new rfl
  split at ran
  next no =>
    cases ran
    have lost := fits.unread n read no
    refine ⟨Post.reads inv new rfl, ?_⟩
    refine (Item.unknown (B := fun _ _ => False) (s := s) (Q := Q)
      (A := fun up _ => up = true) fun _ _ => Iff.rfl).rep
      (fun up P M row => ?_) (fun up P M is => ?_) (fun _ _ h => h.elim)
    · cases up with
      | true => rfl
      | false =>
        have : ∀ u, ¬ Has Q false n u := by
          rintro u ⟨_, g, h, _⟩
          cases lost.symm.trans h
        rcases row with h | ⟨_, h, _⟩ <;> exact (this _ h).elim
    · subst is
      exact .inl (show Q.Maybe n s from ⟨live, fun g h => by cases lost.symm.trans h⟩)
  next l known =>
    obtain ⟨direct, σ₂, first, second⟩ := run_ok ran
    have mid := (mono_anyOf (fun f _ => led f) _).sub second sub
    let Direct : Subject × Nat → Bool → (Subjectset → Prop) → Prop :=
      fun f up _ => Alive St D n (s, f.2) up
    let Nested : Subject × Nat → Bool → (Subjectset → Prop) → Prop :=
      fun f up P => ∃ m, f.1 = .set m ∧ Alive St D n f up ∧ P m
    let Judged_ : Subject × Nat → Prop := fun f => May St D n f ∨ Dead St D n f
    let B : FactList → (Subjectset → Prop) → Prop := fun g P =>
      Has (onlyReads Q g) false n s ∨ ∃ m, Has (onlyReads Q g) false n (.set m) ∧ P m
    have one := anyOf_spec (D := D) (Q := Q) (s := s) (A := Direct)
      (Fact := Judged_) (B := B)
      (xs := l.filter (·.1 == s)) (fun f _ => mono_own s n f)
      (fun f hf σa ra σb inva rana suba => by
        obtain ⟨u, w⟩ := f
        obtain ⟨mem, is⟩ := List.mem_filter.1 hf
        have same : u = s := beq_iff_eq.1 is
        rw [same] at mem rana ⊢
        obtain ⟨j, σc, judged, rana⟩ := run_ok rana
        obtain ⟨⟨more, rfl⟩, spec⟩ := judge_spec (D := D) judged
        have out : σb = { σa with reads := σa.reads ++ more } := by
          cases j <;> cases rana <;> rfl
        subst out
        have spec := spec suba
        cases j with
        | counts =>
          cases rana
          have counts : Counts St D n (s, w) := spec
          have counted := counted_of_counts fits read known mem counts
          exact ⟨Post.reads inva more rfl, Item.yes (fun _ _ => .inl counts)
            (by simpa using counted) (fun g' P le => .inl (has_onlyReads counted (le _
              (List.mem_singleton_self _)))),
            .inl fun x hx => ⟨(counts x hx).1, by simp [(counts x hx).2]⟩⟩
        | unjudged =>
          cases rana
          obtain ⟨may, unknown⟩ := spec
          exact ⟨Post.reads inva more rfl,
            Item.unknown fun up _ => alive_of_unjudged (f := (s, w)) may unknown up, .inl may⟩
        | orphaned =>
          cases rana
          have dead : Dead St D n (s, w) := spec
          exact ⟨Post.reads inva more rfl, Item.none fun up _ h => not_alive_of_dead dead up h,
            .inr dead⟩)
      Ref.no (fun _ _ => False) σ { σ with reads := σ.reads ++ new } σ₂ direct start
      (Item.none fun _ _ h => h) first mid
    have two := anyOf_spec (D := D) (Q := Q) (s := s) (A := Nested)
      (Fact := fun f => (∃ m, f.1 = .set m) → Judged_ f) (B := B) (xs := l)
      (f := fun f =>
        match f.1 with
        | .set m => step St (go (depth + 1)) n f m
        | _ => pure Ref.no)
      (fun f _ => by
        split
        · exact mono_step (mono _) _ _ _
        · exact mono_pure _)
      (fun f hf σa ra σb inva rana suba => by
        obtain ⟨u, w⟩ := f
        cases u with
        | set m =>
          have out := step_spec fits read known hf (mono _ _) (goes _ _) σa ra σb inva rana suba
          refine ⟨out.1, ?_, fun _ => out.2.2⟩
          have item := out.2.1
          refine ⟨fun up P N k lits ⟨m', is, h⟩ => ?_, fun up P N k lits sem => ?_,
            fun H X P g vars memo holds => ?_, item.excluded⟩
          · cases is
            exact item.under up P N k lits h
          · exact ⟨m, rfl, item.over up P N k lits sem⟩
          · have c := item.cert H X P g vars memo holds
            exact ⟨c.1, fun g' le => .inr ⟨m, c.2 g' le⟩⟩
        | identity name =>
          cases rana
          exact ⟨Post.refl inva rfl, Item.none fun _ _ ⟨_, is, _⟩ => (by cases is),
            fun ⟨_, is⟩ => by cases is⟩
        | resource o =>
          cases rana
          exact ⟨Post.refl inva rfl, Item.none fun _ _ ⟨_, is, _⟩ => (by cases is),
            fun ⟨_, is⟩ => by cases is⟩)
      direct _ σ σ₂ σ' r one.1 one.2.1 second sub
    have complete : r.1.isYes ∨ ∀ up P (M : Rewrite → Prop), Row Q s up n P M .this →
        (False ∨ ∃ f ∈ l.filter (·.1 == s), Direct f up P) ∨ ∃ f ∈ l, Nested f up P := by
      by_cases yes : direct.1.isYes
      · have kept : ∀ g : Subject × Nat → M Ref, run (anyOf g l direct) σ₂ = (.ok direct, σ₂) :=
          fun g => by
            rw [anyOf_yes yes]
            rfl
        rw [kept] at second
        cases second
        exact .inl yes
      have each := one.2.2.resolve_left yes
      refine two.2.2.imp_right fun nested up P M row => ?_
      rcases row with has | ⟨m, has, pm⟩
      · obtain ⟨w, mem, alive⟩ := alive_of_has fits read known has fun w mem =>
          each (s, w) (List.mem_filter.2 ⟨mem, by simp⟩)
        exact .inl (.inr ⟨(s, w), List.mem_filter.2 ⟨mem, by simp⟩, alive⟩)
      · obtain ⟨w, mem, alive⟩ := alive_of_has fits read known has fun w mem =>
          nested (.set m, w) mem ⟨m, rfl⟩
        exact .inr ⟨(.set m, w), mem, m, rfl, alive, pm⟩
    have item : Item Q s σ'.memo (fun up P => Has Q up n s ∨ ∃ m, Has Q up n (.set m) ∧ P m)
        B r.1 := by
      refine two.2.1.convert (fun up P h => ?_) (complete.imp_right fun c up P row => ?_)
      · rcases h with (no | ⟨⟨u, w⟩, hf, h⟩) | ⟨⟨u, w⟩, hf, m, is, alive, pm⟩
        · exact no.elim
        · obtain ⟨mem, is⟩ := List.mem_filter.1 hf
          have same : u = s := beq_iff_eq.1 is
          exact .inl (has_of_alive fits read known (same ▸ mem) h)
        · cases is
          exact .inr ⟨m, has_of_alive fits read known hf alive, pm⟩
      · exact c up P (fun _ => False) row
    exact ⟨two.1, item.rep (fun _ _ _ row => row) (fun _ _ _ a => a) (fun _ _ h => h)⟩

end

section
variable {St : Store} {D : List ReadMade} {Q : Reads} {s : Subject} (fits : Fits St D Q)
include fits
variable {go : Nat → Subjectset → M Ref} (mono : ∀ d m, Mono (go d m))
  (goes : ∀ d m, Goes D Q s m (go d m))
include mono goes

theorem walkVia_spec (n : Subjectset) (t q : String) (depth : Nat) (σ : State) (r : Ref)
    (σ' : State) (inv : Inv Q s σ)
    (ran : run (walkVia St go ⟨n.object, t⟩ q depth) σ = (.ok r, σ'))
    (sub : ∀ x ∈ σ'.reads, x ∈ D) : Post Q s σ r σ' ∧ Rep Q s σ'.memo n (.via t q) r.1 := by
  unfold walkVia at ran
  generalize src : (⟨n.object, t⟩ : Subjectset) = m at ran
  have led := mono_led (St := St) (mono (depth + 1)) m q
  have facts : Mono (note (.facts m) >>= fun _ => match (St.facts m).known with
      | none => pure Ref.unknown
      | some l => anyOf (fun f =>
          match f.1.names with
          | some p => step St (go (depth + 1)) m f ⟨p, q⟩
          | none => pure Ref.no) l Ref.no) := by
    refine mono_bind (mono_note _) fun _ => ?_
    split
    · exact mono_pure _
    · exact mono_anyOf (fun f _ => led f) _
  obtain ⟨readRule, new, ran⟩ := run_note_bind (by
    split
    · exact mono_pure _
    · exact facts) ran sub
  have rule := fits.rule m readRule
  split at ran
  next none_ =>
    cases ran
    have gone : Q.rule m = some none := by
      rw [rule]
      simp [Store.answers, none_]
    refine ⟨Post.reads inv new rfl, ?_⟩
    refine (Item.none (B := fun _ _ => False) (s := s) (Q := Q) (A := fun _ _ => False)
      fun _ _ h => h).rep (fun up P M row => ?_) (fun _ _ _ h => h.elim) (fun _ _ h => h.elim)
    rw [Row, src] at row
    rcases row with ⟨_, live, _⟩ | ⟨u, p, has, _⟩
    · exact live gone
    · cases up with
      | false =>
        have := has.1
        simp [Reads.least, gone] at this
      | true => exact has.1 gone
  next notNone =>
    have live : Q.rule m ≠ some none := by
      rw [rule]
      intro h
      obtain ⟨a, is, eq⟩ := Option.map_eq_some_iff.1
        (show (St.rule m).known.map (·.map Prod.fst) = some none from h)
      cases a with
      | some x => cases eq
      | none => exact notNone is
    obtain ⟨readFacts, more, ran⟩ := run_note_bind (by
      split
      · exact mono_pure _
      · exact mono_anyOf (fun f _ => led f) _) ran sub
    have start : Post Q s σ Ref.no
        { σ with reads := σ.reads ++ new ++ more } := by
      rw [List.append_assoc]
      exact Post.reads inv (new ++ more) rfl
    split at ran
    next no =>
      cases ran
      have lost := fits.unread m readFacts no
      refine ⟨⟨start.inv, start.grows, by simp [RefOk, Ref.unknown, Term.vars], start.fresh⟩, ?_⟩
      refine (Item.unknown (B := fun _ _ => False) (s := s) (Q := Q)
        (A := fun up _ => up = true) fun _ _ => Iff.rfl).rep
        (fun up P M row => ?_) (fun up P M is => ?_) (fun _ _ h => h.elim)
      · cases up with
        | true => rfl
        | false =>
          rw [Row, src] at row
          rcases row with ⟨h, _⟩ | ⟨u, p, ⟨_, g, h, _⟩, _⟩
          · cases h
          · cases lost.symm.trans h
      · rw [Row, src]
        exact .inl ⟨is, live, lost⟩
    next l known =>
      let A : Subject × Nat → Bool → (Subjectset → Prop) → Prop :=
        fun f up P => ∃ p, f.1.names = some p ∧ Alive St D m f up ∧ P ⟨p, q⟩
      let Judged_ : Subject × Nat → Prop :=
        fun f => (∃ p, f.1.names = some p) → May St D m f ∨ Dead St D m f
      let B : FactList → (Subjectset → Prop) → Prop := fun g P =>
        ∃ u p, Has (onlyReads Q g) false m u ∧ u.names = some p ∧ P ⟨p, q⟩
      have all := anyOf_spec (D := D) (Q := Q) (s := s) (A := A) (Fact := Judged_)
        (B := B) (xs := l)
        (f := fun f =>
          match f.1.names with
          | some p => step St (go (depth + 1)) m f ⟨p, q⟩
          | none => pure Ref.no)
        (fun f _ => led f)
        (fun f hf σa ra σb inva rana suba => by
          obtain ⟨u, w⟩ := f
          cases names : u.names with
          | some p =>
            simp only [names] at rana
            have out := step_spec fits readFacts known hf (mono _ _) (goes _ _) σa ra σb inva
              rana suba
            refine ⟨out.1, ?_, fun _ => out.2.2⟩
            have item := out.2.1
            refine ⟨fun up P N k lits ⟨p', is, h⟩ => ?_, fun up P N k lits sem => ?_,
              fun H X P g vars memo holds => ?_, item.excluded⟩
            · cases names.symm.trans is
              exact item.under up P N k lits h
            · exact ⟨p, names, item.over up P N k lits sem⟩
            · have c := item.cert H X P g vars memo holds
              exact ⟨c.1, fun g' le => ⟨u, p, (c.2 g' le).1, names, (c.2 g' le).2⟩⟩
          | none =>
            simp only [names] at rana
            cases rana
            exact ⟨Post.refl inva rfl, Item.none fun _ _ ⟨_, is, _⟩ => by simp [names] at is,
              fun ⟨_, is⟩ => by simp [names] at is⟩)
        Ref.no (fun _ _ => False) σ _ σ' r start (Item.none fun _ _ h => h) ran sub
      refine ⟨all.1, ?_⟩
      have item : Item Q s σ'.memo (fun up P => ∃ u p, Has Q up m u ∧ u.names = some p ∧ P ⟨p, q⟩)
          B r.1 := by
        refine all.2.1.convert (fun up P h => ?_) (all.2.2.imp_right fun judged up P => ?_)
        · rcases h with no | ⟨⟨u, w⟩, hf, p, names, alive, pm⟩
          · exact no.elim
          · exact ⟨u, p, has_of_alive fits readFacts known hf alive, names, pm⟩
        · rintro ⟨u, p, has, names, pm⟩
          obtain ⟨w, mem, alive⟩ := alive_of_has fits readFacts known has fun w mem =>
            judged (u, w) mem ⟨p, names⟩
          exact .inr ⟨(u, w), mem, p, names, alive, pm⟩
      refine item.rep (fun up P M row => ?_) (fun up P M h => ?_) (fun g P h => ?_)
      · rw [Row, src] at row
        rcases row with ⟨_, _, lost⟩ | row
        · obtain ⟨g, facts, _⟩ := fits.facts m l readFacts known
          cases facts.symm.trans lost
        · exact row
      · rw [Row, src]
        exact .inr h
      · rw [Row, src]
        exact .inr h

theorem walk_spec (n : Subjectset) (live : Q.rule n ≠ some none) (depth : Nat)
    (e : Rewrite) (σ : State) (r : Ref) (σ' : State) (inv : Inv Q s σ)
    (ran : run (walk St go s n depth e) σ = (.ok r, σ')) (sub : ∀ x ∈ σ'.reads, x ∈ D) :
    Post Q s σ r σ' ∧ Rep Q s σ'.memo n e r.1 := by
  induction e generalizing σ r σ' with
  | this =>
    unfold walk at ran
    exact walkThis_spec fits mono goes n live depth σ r σ' inv ran sub
  | computed q =>
    unfold walk at ran
    obtain ⟨post, child⟩ := goes _ _ σ r σ' inv ran sub
    have item : Item Q s σ'.memo (fun _ P => P ⟨n.object, q⟩) (fun _ P => P ⟨n.object, q⟩) r.1 :=
      child.item
    exact ⟨post, item.rep (fun _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ h => h)⟩
  | via t q =>
    unfold walk at ran
    exact walkVia_spec fits mono goes n t q depth σ r σ' inv ran sub
  | union a b iha ihb =>
    unfold walk at ran
    obtain ⟨x, σ₁, first, ran⟩ := run_ok ran
    split at ran
    next yes =>
      cases ran
      obtain ⟨post, rep⟩ := iha _ _ _ inv first sub
      exact ⟨post, rep_yes rep yes fun _ _ _ _ => .inl⟩
    next no =>
      obtain ⟨y, σ₂, second, ran⟩ := run_ok ran
      cases ran
      obtain ⟨post, rep⟩ := iha _ _ _ inv first ((mono_walk mono _ _ _ _).sub second sub)
      obtain ⟨post', rep'⟩ := ihb _ _ _ post.inv second sub
      exact ⟨post.trans post' rfl vars_mkOr, rep_union (rep.weaken post'.grows.memo) rep' no⟩
  | inter a b iha ihb =>
    unfold walk at ran
    obtain ⟨x, σ₁, first, ran⟩ := run_ok ran
    split at ran
    next yes =>
      cases ran
      obtain ⟨post, rep⟩ := iha _ _ _ inv first sub
      exact ⟨post, rep_no rep yes fun _ _ _ => And.left⟩
    next no =>
      obtain ⟨y, σ₂, second, ran⟩ := run_ok ran
      cases ran
      obtain ⟨post, rep⟩ := iha _ _ _ inv first ((mono_walk mono _ _ _ _).sub second sub)
      obtain ⟨post', rep'⟩ := ihb _ _ _ post.inv second sub
      exact ⟨post.trans post' rfl vars_mkAnd, rep_inter (rep.weaken post'.grows.memo) rep' no⟩
  | excl a b iha ihb =>
    unfold walk at ran
    obtain ⟨x, σ₁, first, ran⟩ := run_ok ran
    split at ran
    next yes =>
      cases ran
      obtain ⟨post, rep⟩ := iha _ _ _ inv first sub
      exact ⟨post, rep_no rep yes fun _ _ _ => And.left⟩
    next no =>
      obtain ⟨y, σ₂, second, ran⟩ := run_ok ran
      cases ran
      obtain ⟨post, rep⟩ := iha _ _ _ inv first ((mono_walk mono _ _ _ _).sub second sub)
      obtain ⟨post', rep'⟩ := ihb _ _ _ post.inv second sub
      exact ⟨post.trans post' rfl vars_mkDiff,
        rep_excl post'.inv.sound (rep.weaken post'.grows.memo) rep' no⟩

end

/-! ## Finishing a subjectset -/

section
variable {Q : Reads} {s : Subject}

/-- A term left with nothing to solve is the value, and its facts are
grounds. -/
theorem sound_cons {K : Memo} {n : Subjectset} {e : Rewrite} {v : Value} (sound : Sound Q s K)
    (rule : Q.rule n = some (some e)) (rep : Rep Q s K n e (.lit v)) :
    Sound Q s ((n, v) :: K) := by
  intro m w mem
  rcases List.mem_cons.1 mem with is | mem
  case inr => exact sound m w mem
  cases is
  refine ⟨fun up => ?_, fun g is => ?_⟩
  · rw [← rep.exact sound up]
    exact ⟨fun h => h.elim (fun no => by cases rule.symm.trans no.2)
      fun ⟨f, hr, h⟩ => by cases rule.symm.trans hr; exact h, fun h => .inr ⟨e, rule, h⟩⟩
  subst is
  obtain ⟨C, top, _, listed, _, literal⟩ := rep
  have cert := top.cert [] [] (Sides true []) (fun g m => Gr Q s g m) g
    (fun _ _ h => by cases h) (fun m h mem => (sound m _ mem).2 h rfl) (fun _ => Iff.rfl)
    (fun c hc => (List.not_mem_nil hc).elim)
    (fun p hp up => (listed p hp).elim
      (fun ⟨v, is⟩ => by rw [is]; exact (literal p hp v is true).1 up)
      fun h => (List.not_mem_nil h).elim)
    rfl
  refine ⟨cert.1, fun g' le => .inr ⟨e, rule, ?_⟩⟩
  exact side_of_row (Q := onlyReads Q g') (up := false) (X := Q.upper) (cert.2 g' le)

theorem mem_solve {K : Memo} {loop : List (Subjectset × Term)} {m : Subjectset} {v : Value}
    (h : (m, v) ∈ solve K loop) : m ∈ loop.map (·.1) := by
  unfold solve at h
  obtain ⟨x, mem, is⟩ := List.mem_map.1 h
  cases is
  exact List.mem_map.2 ⟨x, mem, rfl⟩

/-- Ending the walk of `n`, started from `σ`. -/
theorem close_spec {n : Subjectset} {e : Rewrite} (rule : Q.rule n = some (some e))
    {σ σ₃ σ' : State} {r r' : Ref} (inv : Inv Q s σ)
    (unopened : ∀ i, (n, i) ∉ σ.opened)
    (walked : Post Q s { σ with
      walked := σ.walked ++ [n], opened := (n, σ.walked.length) :: σ.opened } r σ₃)
    (rep : Rep Q s σ₃.memo n e r.1)
    (ran : run (close n σ.walked.length r) σ₃ = (.ok r', σ')) :
    Post Q s σ r' σ' ∧ Child σ'.memo n r'.1 ∧ (∀ l, r'.2 = some l → l < σ.walked.length) ∧
      (r'.1 = .var n → r'.2.isSome) := by
  generalize size : σ.walked.length = i at *
  have opened : σ₃.opened = (n, i) :: σ.opened := walked.grows.opened
  obtain ⟨w, grown⟩ := walked.grows.walked
  obtain ⟨p, pending, new⟩ := walked.grows.pending
  dsimp only at grown pending new
  have long : i + 1 ≤ σ₃.walked.length := by simp [grown, ← size]
  have new : ∀ x ∈ p, i + 1 ≤ x.2.1 := fun x hx => by simpa [size] using new x hx
  have hereo : (n, i) ∈ σ₃.opened := opened ▸ List.mem_cons_self
  have old : ∀ x ∈ σ.pending, x.2.1 < i := fun x hx => size ▸ inv.pending_num x hx
  have oldOpened : ∀ x ∈ σ.opened, x.2 < i := fun x hx => size ▸ inv.opened_num x hx
  -- The state once `n` is out of what is being walked.
  obtain ⟨σ₄, is⟩ : ∃ σ₄, σ₄ = ended n i r.1 σ₃ := ⟨_, rfl⟩
  have back : σ₃.opened.tail = σ.opened := by rw [opened]; rfl
  have shape : σ₄.opened = σ.opened ∧ σ₄.walked = σ₃.walked ∧ (∀ x ∈ σ₃.memo, x ∈ σ₄.memo) ∧
      ∃ p', σ₄.pending = p' ++ σ.pending ∧ (∀ x ∈ p', i ≤ x.2.1) ∧ (∀ x ∈ p, x ∈ p') ∧
        (∀ x ∈ p', x ∈ p ∨ x = (n, i, r.1)) ∧
        ((∃ v, r.1 = .lit v ∧ (n, v) ∈ σ₄.memo ∧ σ₄.memo = (n, v) :: σ₃.memo ∧ p' = p) ∨
          (σ₄.memo = σ₃.memo ∧ p' = (n, i, r.1) :: p ∧ ∀ v, r.1 ≠ .lit v)) := by
    subst is
    unfold ended remembered
    split
    next v eq =>
      refine ⟨back, rfl, fun _ h => List.mem_cons_of_mem _ h, p, pending,
        fun x hx => Nat.le_of_succ_le (new x hx), fun _ h => h, fun _ h => .inl h,
        .inl ⟨v, eq, List.mem_cons_self, rfl, rfl⟩⟩
    next other =>
      refine ⟨back, rfl, fun _ h => h, (n, i, r.1) :: p, by simp [pending], ?_,
        fun _ h => List.mem_cons_of_mem _ h, fun x h => (List.mem_cons.1 h).symm.imp id id,
        .inr ⟨rfl, rfl, fun v h => other v h⟩⟩
      exact List.forall_mem_cons.2 ⟨Nat.le_refl _, fun x hx => Nat.le_of_succ_le (new x hx)⟩
  obtain ⟨opened₄, walked₄, memo₄, p', pending₄, above, keep, from_, how⟩ := shape
  have memoed : ∀ m, Memoed σ₃ m → Memoed σ₄ m := fun m ⟨v, h⟩ => ⟨v, memo₄ _ h⟩
  have numbered : ∀ m j, Num σ₃ m j → Memoed σ₄ m ∨ Num σ₄ m j := by
    intro m j h
    rcases h with h | ⟨t, h⟩
    · rw [opened] at h
      rcases List.mem_cons.1 h with h | h
      · cases h
        rcases how with ⟨v, _, k, _⟩ | ⟨_, eq, _⟩
        · exact .inl ⟨v, k⟩
        · refine .inr (.inr ⟨r.1, ?_⟩)
          rw [pending₄, eq]
          exact List.mem_append_left _ List.mem_cons_self
      · exact .inr (.inl (opened₄ ▸ h))
    · rw [pending] at h
      refine .inr (.inr ⟨t, ?_⟩)
      rw [pending₄]
      exact (List.mem_append.1 h).elim (fun h => List.mem_append_left _ (keep _ h))
        (List.mem_append_right _)
  have sound₄ : Sound Q s σ₄.memo := by
    rcases how with ⟨v, lit, _, eq, _⟩ | ⟨eq, _⟩
    · rw [eq]
      exact sound_cons walked.inv.sound rule (lit ▸ rep)
    · rw [eq]
      exact walked.inv.sound
  have unpended : ∀ x ∈ σ₃.pending, x.1 ≠ n := fun x hx same =>
    walked.inv.apart x hx i (same ▸ hereo)
  have entry : ∀ x ∈ p', x ∈ σ₃.pending ∨ x = (n, i, r.1) := fun x hx =>
    (from_ x hx).imp_left fun h => pending ▸ List.mem_append_left _ h
  have inv₄ : Inv Q s σ₄ := by
    have split_ : ∀ x ∈ σ₄.pending, x ∈ σ₃.pending ∨ x = (n, i, r.1) := by
      intro x hx
      rw [pending₄] at hx
      rcases List.mem_append.1 hx with hx | hx
      · exact entry x hx
      · exact .inl (pending ▸ List.mem_append_right _ hx)
    have fromLit : ∀ x ∈ σ₄.pending, x = (n, i, r.1) → ∀ v, r.1 ≠ .lit v := by
      intro x hx same v lit
      rcases how with ⟨_, _, _, _, eq⟩ | ⟨_, _, no⟩
      · rw [pending₄, eq, ← pending] at hx
        exact unpended x hx (by rw [same])
      · exact no v lit
    refine ⟨sound₄, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rw [opened₄] at hx
      rw [walked₄]
      exact Nat.lt_of_lt_of_le (oldOpened x hx) (by omega)
    · intro x hx
      rw [walked₄]
      rcases split_ x hx with h | rfl
      · exact walked.inv.pending_num x h
      · exact long
    · intro x hx
      rcases split_ x hx with h | rfl
      · obtain ⟨f, hr, k⟩ := walked.inv.pending_rep x h
        exact ⟨f, hr, k.weaken memo₄⟩
      · exact ⟨e, rule, rep.weaken memo₄⟩
    · intro x hx m hm
      have vars : Memoed σ₃ m ∨ ∃ j, Num σ₃ m j := by
        rcases split_ x hx with h | rfl
        · exact walked.inv.pending_vars x h m hm
        · exact (walked.ref m hm).imp id fun ⟨j, k, _⟩ => ⟨j, k⟩
      rcases vars with h | ⟨j, h⟩
      · exact .inl (memoed _ h)
      · exact (numbered m j h).imp id fun h => ⟨j, h⟩
    · intro x hx k
      rw [opened₄] at hx
      have at₃ : x ∈ σ₃.opened := opened ▸ List.mem_cons_of_mem _ hx
      rcases how with ⟨v, _, _, eq, _⟩ | ⟨eq, _⟩
      · obtain ⟨w', k⟩ := k
        rw [eq] at k
        rcases List.mem_cons.1 k with k | k
        · have same : x.1 = n := (Prod.mk.inj k).1
          exact unopened x.2 (same ▸ hx)
        · exact walked.inv.opened_fresh x at₃ ⟨w', k⟩
      · exact walked.inv.opened_fresh x at₃ (by simpa only [Memoed, eq] using k)
    · intro x hx k
      rcases how with ⟨v, lit, _, eq, same_⟩ | ⟨eq, _⟩
      · rw [pending₄, same_, ← pending] at hx
        obtain ⟨w', k⟩ := k
        rw [eq] at k
        rcases List.mem_cons.1 k with k | k
        · exact unpended x hx (Prod.mk.inj k).1
        · exact walked.inv.pending_fresh x hx ⟨w', k⟩
      · have k : Memoed σ₃ x.1 := by simpa only [Memoed, eq] using k
        rcases split_ x hx with h | rfl
        · exact walked.inv.pending_fresh x h k
        · exact walked.inv.opened_fresh _ hereo k
    · intro x hx j k
      rw [opened₄] at k
      rcases split_ x hx with h | rfl
      · exact walked.inv.apart x h j (opened ▸ List.mem_cons_of_mem _ k)
      · exact unopened j k
    · have three := walked.inv.once
      rcases how with ⟨_, _, _, _, same_⟩ | ⟨_, eq, _⟩
      · rw [pending₄, same_, ← pending]
        exact three
      · rw [pending₄, eq, List.cons_append, ← pending, List.map_cons]
        refine List.nodup_cons.2 ⟨fun h => ?_, three⟩
        obtain ⟨x, hx, same⟩ := List.mem_map.1 h
        exact unpended x hx same
  have grows₄ : Grows σ σ₄ := by
    refine ⟨fun x h => memo₄ x (walked.grows.memo x h), opened₄, ⟨n :: w, ?_⟩, p', pending₄,
      fun x hx => size ▸ above x hx⟩
    rw [walked₄, grown, List.append_assoc]
    rfl
  rw [close_run] at ran
  rw [← is] at ran
  split at ran
  next below =>
    have first : r' = refOf n r := by cases ran; rfl
    have second : σ' = σ₄ := by cases ran; rfl
    rw [first, second]
    obtain ⟨l, low, less⟩ : ∃ l, r.2 = some l ∧ l < i := by
      cases h : r.2 with
      | none => simp [h] at below
      | some l => exact ⟨l, rfl, by simpa [h] using below⟩
    have same : (refOf n r).2 = r.2 := by
      unfold refOf
      split <;> rfl
    have shape : (∃ v, r.1 = .lit v ∧ (refOf n r).1 = .lit v ∧ (n, v) ∈ σ₄.memo) ∨
        ((refOf n r).1 = .var n ∧ (n, i, r.1) ∈ σ₄.pending ∧ ∀ v, r.1 ≠ .lit v) := by
      rcases how with ⟨v, lit, k, _⟩ | ⟨_, eq, no⟩
      · exact .inl ⟨v, lit, by simp [refOf, lit], k⟩
      · refine .inr ⟨?_, by rw [pending₄, eq]; exact List.mem_append_left _ List.mem_cons_self, no⟩
        unfold refOf
        split
        next v h => exact (no v h).elim
        next => rfl
    refine ⟨⟨inv₄, grows₄, fun m hm => ?_, fun x hx => ?_⟩, ?_, fun a h => ?_, fun _ => ?_⟩
    · rcases shape with ⟨v, _, eq, _⟩ | ⟨eq, k, _⟩
      · rw [eq] at hm
        cases hm
      · rw [eq] at hm
        cases List.mem_singleton.1 hm
        exact .inr ⟨i, .inr ⟨_, k⟩, l, same.trans low, Nat.le_of_lt less⟩
    · rw [pending₄] at hx
      rcases List.mem_append.1 hx with hx | hx
      case inr => exact .inl hx
      have vars : ∀ m ∈ x.2.2.vars,
          Memoed σ₃ m ∨ ∃ j, Num σ₃ m j ∧ (Low r.2 j ∨ i ≤ j) := by
        intro m hm
        rcases from_ x hx with h | rfl
        · rcases walked.fresh x (pending ▸ List.mem_append_left _ h) with older | k
          · have := old x older
            have := new x h
            omega
          · refine (k m hm).imp id fun ⟨j, num, k⟩ => ⟨j, num, k.imp id fun k => ?_⟩
            simp only [List.length_append, List.length_singleton, size] at k
            omega
        · exact (walked.ref m hm).imp id fun ⟨j, num, k⟩ => ⟨j, num, .inl k⟩
      refine .inr fun m hm => ?_
      rcases vars m hm with h | ⟨j, num, k⟩
      · exact .inl (memoed _ h)
      · exact (numbered m j num).imp id fun h => ⟨j, h, same ▸ size ▸ k⟩
    · rcases shape with ⟨v, _, eq, k⟩ | ⟨eq, _⟩
      · exact .inr ⟨v, eq, k⟩
      · exact .inl eq
    · cases (same.symm.trans h).symm.trans low
      exact less
    · rw [same, low]
      rfl
  next atLeast =>
    have filtered : σ₄.pending.filter (i ≤ ·.2.1) = p' ∧
        σ₄.pending.filter (fun x => !decide (i ≤ x.2.1)) = σ.pending := by
      have a : p'.filter (i ≤ ·.2.1) = p' := List.filter_eq_self.2 fun x hx => by
        simpa using above x hx
      have b : σ.pending.filter (i ≤ ·.2.1) = [] := List.filter_eq_nil_iff.2 fun x hx => by
        have := old x hx
        simp only [decide_eq_true_eq]
        omega
      have c : p'.filter (fun x => !decide (i ≤ x.2.1)) = [] := List.filter_eq_nil_iff.2
        fun x hx => by simp [above x hx]
      have d : σ.pending.filter (fun x => !decide (i ≤ x.2.1)) = σ.pending :=
        List.filter_eq_self.2 fun x hx => by
          have := old x hx
          simp only [Bool.not_eq_true', decide_eq_false_iff_not]
          omega
      rw [pending₄, List.filter_append, List.filter_append, a, b, c, d]
      simp
    have low : ∀ j, Low r.2 j → i ≤ j := by
      rintro j ⟨a, h, le⟩
      rw [h] at atLeast
      simp only [Option.any_some, decide_eq_true_eq] at atLeast
      omega
    obtain ⟨loop, loop_is⟩ : ∃ loop, loop = p'.map fun x => (x.1, x.2.2) := ⟨_, rfl⟩
    have solved_is : solved i σ₄ = { σ₄ with
        pending := σ.pending, memo := solve σ₄.memo loop ++ σ₄.memo } := by
      unfold solved loopOf
      rw [filtered.1, filtered.2, loop_is]
    have keys : ∀ m, m ∈ loop.map (·.1) ↔ ∃ x ∈ p', x.1 = m := by
      intro m
      simp [loop_is, Function.comp_def]
    have inside : ∀ x ∈ p', x ∈ σ₄.pending := fun x hx =>
      pending₄ ▸ List.mem_append_left _ hx
    have isLoop : Loop (Q := Q) (s := s) σ₄.memo loop := by
      refine ⟨sound₄, fun y hy => ?_, fun y hy m hm => ?_, fun y hy v k => ?_⟩
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (loop_is ▸ hy)
        exact inv₄.pending_rep x (inside x hx)
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (loop_is ▸ hy)
        have vars : Memoed σ₃ m ∨ ∃ j, Num σ₃ m j ∧ i ≤ j := by
          rcases from_ x hx with h | rfl
          · rcases walked.fresh x (pending ▸ List.mem_append_left _ h) with older | k
            · have := old x older
              have := new x h
              omega
            · refine (k m hm).imp id fun ⟨j, num, k⟩ => ⟨j, num, k.elim (low j) fun k => ?_⟩
              simp only [List.length_append, List.length_singleton, size] at k
              omega
          · exact (walked.ref m hm).imp id fun ⟨j, num, k⟩ => ⟨j, num, low j k⟩
        rcases vars with h | ⟨j, num, le⟩
        · exact .inr (memoed _ h)
        rcases num with h | ⟨t, h⟩
        · rw [opened] at h
          rcases List.mem_cons.1 h with h | h
          · cases h
            rcases how with ⟨v, _, k, _⟩ | ⟨_, eq, _⟩
            · exact .inr ⟨v, k⟩
            · exact .inl ((keys _).2 ⟨_, eq ▸ List.mem_cons_self, rfl⟩)
          · have : j < i := oldOpened _ h
            omega
        · rw [pending] at h
          rcases List.mem_append.1 h with h | h
          · exact .inl ((keys _).2 ⟨_, keep _ h, rfl⟩)
          · have : j < i := old _ h
            omega
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (loop_is ▸ hy)
        exact inv₄.pending_fresh x (inside x hx) ⟨v, k⟩
    have solved_sound := solve_sound isLoop
    have found : ∃ v, (n, v) ∈ solve σ₄.memo loop ++ σ₄.memo := by
      rcases how with ⟨v, _, k, _⟩ | ⟨_, eq, _⟩
      · exact ⟨v, List.mem_append_right _ k⟩
      · obtain ⟨v, k⟩ := solve_keys (K := σ₄.memo)
          ((keys n).2 ⟨_, eq ▸ List.mem_cons_self, rfl⟩)
        exact ⟨v, List.mem_append_left _ k⟩
    rw [solved_is] at ran
    cases ran
    have value : (n, ((solve σ₄.memo loop ++ σ₄.memo).find n).getD .unknown) ∈
        solve σ₄.memo loop ++ σ₄.memo := by
      obtain ⟨v, mem⟩ := found
      cases h : (solve σ₄.memo loop ++ σ₄.memo).find n with
      | none => exact absurd (List.lookup_eq_none_iff.1 h _ mem) (by simp)
      | some v => exact mem_of_lookup h
    have fresh : ∀ m, m ∈ loop.map (·.1) → (∀ i, (m, i) ∉ σ.opened) ∧ ∀ x ∈ σ.pending, x.1 ≠ m := by
      intro m hm
      obtain ⟨y, hy, rfl⟩ := (keys m).1 hm
      refine ⟨fun j k => inv₄.apart y (inside y hy) j (opened₄ ▸ k), fun x hx same => ?_⟩
      have once := inv₄.once
      rw [pending₄, List.map_append] at once
      exact (List.nodup_append.1 once).2.2 _ (List.mem_map.2 ⟨y, hy, rfl⟩) _
        (List.mem_map.2 ⟨x, hx, rfl⟩) same.symm
    refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, fun m hm => (by cases hm),
      fun x hx => .inl hx⟩, .inr ⟨_, rfl, value⟩, fun a h => (by cases h), fun h => (by cases h)⟩
    · intro m v mem
      exact (List.mem_append.1 mem).elim (solved_sound m v) (sound₄ m v)
    · exact inv₄.opened_num
    · intro x hx
      exact inv₄.pending_num x (pending₄ ▸ List.mem_append_right _ hx)
    · intro x hx
      obtain ⟨f, hr, k⟩ := inv₄.pending_rep x (pending₄ ▸ List.mem_append_right _ hx)
      exact ⟨f, hr, k.weaken fun _ h => List.mem_append_right _ h⟩
    · intro x hx m hm
      rcases inv.pending_vars x hx m hm with ⟨v, h⟩ | ⟨j, h | ⟨t, h⟩⟩
      · exact .inl ⟨v, List.mem_append_right _ (memo₄ _ (walked.grows.memo _ h))⟩
      · exact .inr ⟨j, .inl (opened₄ ▸ h)⟩
      · exact .inr ⟨j, .inr ⟨t, h⟩⟩
    · rintro x hx ⟨v, k⟩
      rcases List.mem_append.1 k with k | k
      · exact (fresh _ (mem_solve k)).1 x.2 (opened₄ ▸ hx)
      · exact inv₄.opened_fresh x hx ⟨v, k⟩
    · rintro x hx ⟨v, k⟩
      rcases List.mem_append.1 k with k | k
      · exact (fresh _ (mem_solve k)).2 x hx rfl
      · exact inv₄.pending_fresh x (pending₄ ▸ List.mem_append_right _ hx) ⟨v, k⟩
    · intro x hx j k
      exact inv.apart x hx j (opened₄ ▸ k)
    · exact inv.once
    · exact ⟨fun x h => List.mem_append_right _ (memo₄ x (walked.grows.memo x h)), opened₄,
        grows₄.walked, [], rfl, by simp⟩

end

/-! ## The walk of a subjectset -/

theorem had_spec {Q : Reads} {s : Subject} {σ : State} {n : Subjectset} {r : Ref} (inv : Inv Q s σ)
    (h : had σ n = some r) :
    Post Q s σ r σ ∧ Child σ.memo n r.1 ∧ (∀ l, r.2 = some l → l < σ.walked.length) ∧
      (r.1 = .var n → r.2.isSome) := by
  have variable_ : ∀ i, Num σ n i → i < σ.walked.length →
      Post Q s σ (.var n, some i) σ ∧ Child σ.memo n (.var n) ∧
        (∀ l, some i = some l → l < σ.walked.length) ∧
        (Term.var n = .var n → (some i).isSome) := by
    intro i num less
    refine ⟨⟨inv, .refl _, fun m hm => ?_, fun _ h => .inl h⟩, .inl rfl,
      fun l h => by cases h; exact less, fun _ => rfl⟩
    cases List.mem_singleton.1 hm
    exact .inr ⟨i, num, i, rfl, Nat.le_refl _⟩
  unfold had at h
  split at h
  next v found =>
    cases h
    exact ⟨Post.refl inv rfl, .inr ⟨_, rfl, mem_of_lookup found⟩,
      fun _ h => (by cases h), fun h => (by cases h)⟩
  next =>
    split at h
    next i found =>
      cases h
      exact variable_ i (.inl (mem_of_lookup found)) (inv.opened_num _ (mem_of_lookup found))
    next =>
      obtain ⟨⟨i, t⟩, found, rfl⟩ := Option.map_eq_some_iff.1 h
      exact variable_ i (.inr ⟨t, mem_of_lookup found⟩) (inv.pending_num _ (mem_of_lookup found))

section
variable {St : Store} {D : List ReadMade} {Q : Reads} {s : Subject}

theorem visit_spec (fits : Fits St D Q) (limit fuel depth : Nat) (n : Subjectset) (σ : State)
    (r : Ref) (σ' : State) (inv : Inv Q s σ)
    (ran : run (visit St limit s fuel depth n) σ = (.ok r, σ')) (sub : ∀ x ∈ σ'.reads, x ∈ D) :
    Post Q s σ r σ' ∧ Child σ'.memo n r.1 ∧ (∀ l, r.2 = some l → l < σ.walked.length) ∧
      (r.1 = .var n → r.2.isSome) := by
  induction fuel generalizing depth n σ r σ' with
  | zero =>
    unfold visit at ran
    cases ran
  | succ fuel ih =>
    unfold visit at ran
    obtain ⟨σa, σ₁, got_, ran⟩ := run_ok ran
    cases got_
    split at ran
    next had_ =>
      cases ran
      exact had_spec inv had_
    next fresh =>
    split at ran
    · cases ran
    have unknown := had_none fresh
    have unmemoed : ¬ Memoed σ n := fun ⟨v, k⟩ => unknown.1 v k
    have after := mono_enter St limit s fuel depth n (mono_visit _ _ _ _)
    obtain ⟨read, new, ran⟩ := run_note_bind after ran sub
    have rule := fits.rule n read
    have decided : ∀ v, Exact Q s n v → (∀ g, v ≠ .yes g) →
        Post Q s σ (.lit v, none) (remembered n v { σ with reads := σ.reads ++ new }) ∧
          Child (remembered n v { σ with reads := σ.reads ++ new }).memo n (.lit v) := by
      intro v exact_ notYes
      have memo : ∀ x ∈ σ.memo, x ∈ (n, v) :: σ.memo := fun _ h => List.mem_cons_of_mem _ h
      have apart : ∀ m, Memoed (remembered n v { σ with reads := σ.reads ++ new }) m →
          m = n ∨ Memoed σ m := by
        rintro m ⟨w, k⟩
        rcases List.mem_cons.1 k with k | k
        · exact .inl (Prod.mk.inj k).1
        · exact .inr ⟨w, k⟩
      refine ⟨⟨⟨?_, inv.opened_num, inv.pending_num, ?_, ?_, ?_, ?_, inv.apart, inv.once⟩,
        ⟨memo, rfl, ⟨[], by simp [remembered]⟩, [], rfl, by simp⟩, fun m hm => (by cases hm),
        fun x hx => .inl hx⟩, .inr ⟨v, rfl, List.mem_cons_self⟩⟩
      · intro m w mem
        rcases List.mem_cons.1 mem with is | mem
        · cases is
          exact ⟨exact_, fun g h => (notYes g h).elim⟩
        · exact inv.sound m w mem
      · intro x hx
        obtain ⟨f, hr, k⟩ := inv.pending_rep x hx
        exact ⟨f, hr, k.weaken memo⟩
      · intro x hx m hm
        exact (inv.pending_vars x hx m hm).imp_left fun ⟨w, k⟩ => ⟨w, memo _ k⟩
      · intro x hx k
        rcases apart _ k with same | k
        · exact unknown.2.1 x.2 (same ▸ hx)
        · exact inv.opened_fresh x hx k
      · intro x hx k
        rcases apart _ k with same | k
        · exact unknown.2.2 x.2.1 x.2.2 (same ▸ hx)
        · exact inv.pending_fresh x hx k
    split at ran
    next no =>
      cases ran
      have lost : Q.rule n = none := by
        rw [rule]
        simp [Store.answers, no]
      have out := decided .unknown (fun up => by
        cases up <;> simp [Node, lost, den]) (fun _ => Value.noConfusion)
      exact ⟨out.1, out.2, fun _ h => (by cases h), fun h => (by cases h)⟩
    next none_ =>
      cases ran
      have gone : Q.rule n = some none := by
        rw [rule]
        simp [Store.answers, none_]
      have out := decided .no (fun up => by cases up <;> simp [Node, gone, den])
        (fun _ => Value.noConfusion)
      exact ⟨out.1, out.2, fun _ h => (by cases h), fun h => (by cases h)⟩
    next e k known =>
      have isRule : Q.rule n = some (some e) := by
        rw [rule]
        simp [Store.answers, known]
      obtain ⟨σa, σ₃, got_, ran⟩ := run_ok ran
      cases got_
      obtain ⟨_, σ₄, modified, ran⟩ := run_ok ran
      cases modified
      obtain ⟨w, σ₅, walked, ran⟩ := run_ok ran
      have inv₁ : Inv Q s { σ with reads := σ.reads ++ new } :=
        (Post.reads (r := Ref.no) inv new rfl).inv
      have entered : Inv Q s { σ with
          reads := σ.reads ++ new, walked := σ.walked ++ [n],
          opened := (n, σ.walked.length) :: σ.opened } := by
        refine ⟨inv.sound, ?_, ?_, inv.pending_rep, ?_, ?_, inv.pending_fresh, ?_, inv.once⟩
        · refine List.forall_mem_cons.2 ⟨by simp, fun x hx => ?_⟩
          have := inv.opened_num x hx
          simp only [List.length_append, List.length_singleton]
          omega
        · intro x hx
          have := inv.pending_num x hx
          simp only [List.length_append, List.length_singleton]
          omega
        · intro x hx m hm
          exact (inv.pending_vars x hx m hm).imp id fun ⟨j, num⟩ =>
            ⟨j, num.imp (List.mem_cons_of_mem _) id⟩
        · exact List.forall_mem_cons.2 ⟨unmemoed, inv.opened_fresh⟩
        · intro x hx j h
          rcases List.mem_cons.1 h with h | h
          · have same : x.1 = n := (Prod.mk.inj h).1
            exact unknown.2.2 x.2.1 x.2.2 (same ▸ hx)
          · exact inv.apart x hx j h
      have inner := walk_spec (s := s) fits (go := visit St limit s fuel) (mono_visit _ _ _ _)
        (fun d m σa ra σb inva rana suba => by
          have out := ih d m σa ra σb inva rana suba
          exact ⟨out.1, out.2.1⟩)
        n (by rw [isRule]; simp) depth e _ w σ₅ entered walked ((mono_close _ _ _).sub ran sub)
      have out := close_spec (σ := { σ with reads := σ.reads ++ new }) isRule inv₁
        unknown.2.1 inner.1 inner.2 ran
      refine ⟨⟨out.1.inv, ?_, out.1.ref, out.1.fresh⟩, out.2⟩
      exact ⟨out.1.grows.memo, out.1.grows.opened, out.1.grows.walked, out.1.grows.pending⟩

end

end SungmaCheck.EarlyStop
