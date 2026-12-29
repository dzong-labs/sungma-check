import SungmaCheck.EarlyStop
import SungmaCheck.EarlyStopTable

/-!
# What a term stands for

`Represents` says that a term holds exactly when the rewrite it was built from
does, once each excluded side of that rewrite is tied to the term left for it.
-/

namespace SungmaCheck.EarlyStop

open Evaluator

/-- A value in a lower bound, and in an upper one. -/
def den (up : Bool) : Value → Prop
  | .yes _ => True
  | .unknown => up = true
  | .no => False

/-- Whether a term holds, `P` saying which subjectsets do and `N` which excluded
terms do. -/
def Term.Sem (up : Bool) (P : Subjectset → Prop) (N : Term → Prop) : Term → Prop
  | .lit v => den up v
  | .var n => P n
  | .or a b => a.Sem up P N ∨ b.Sem up P N
  | .and a b => a.Sem up P N ∧ b.Sem up P N
  | .diff a b => a.Sem up P N ∧ ¬ N b
  | .cite _ t => t.Sem up P N

def Term.vars : Term → List Subjectset
  | .lit _ => []
  | .var n => [n]
  | .or a b | .and a b | .diff a b => a.vars ++ b.vars
  | .cite _ t => t.vars

/-- A literal under a `!` holds as it does in the other bound. -/
def LitN (up : Bool) (N : Term → Prop) : Prop := ∀ v, N (.lit v) ↔ den (!up) v

theorem excluded_sub {t b : Term} (h : b ∈ t.excluded) :
    (∀ c ∈ b.excluded, c ∈ t.excluded) ∧ ∀ x ∈ b.vars, x ∈ t.vars := by
  induction t with
  | lit _ | var _ => cases h
  | or a c iha ihc | and a c iha ihc =>
    rcases List.mem_append.1 h with h | h
    · exact ⟨fun d hd => List.mem_append_left _ ((iha h).1 d hd),
        fun x hx => List.mem_append_left _ ((iha h).2 x hx)⟩
    · exact ⟨fun d hd => List.mem_append_right _ ((ihc h).1 d hd),
        fun x hx => List.mem_append_right _ ((ihc h).2 x hx)⟩
  | diff a c iha ihc =>
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨fun d hd => List.mem_cons_of_mem _ (List.mem_append_right _ hd),
        fun x hx => List.mem_append_right _ hx⟩
    rcases List.mem_append.1 h with h | h
    · exact ⟨fun d hd => List.mem_cons_of_mem _ (List.mem_append_left _ ((iha h).1 d hd)),
        fun x hx => List.mem_append_left _ ((iha h).2 x hx)⟩
    · exact ⟨fun d hd => List.mem_cons_of_mem _ (List.mem_append_right _ ((ihc h).1 d hd)),
        fun x hx => List.mem_append_right _ ((ihc h).2 x hx)⟩
  | cite f t ih => exact ih h

theorem mem_join {g h : FactList} {f : Subjectset × Subject} :
    f ∈ join g h ↔ f ∈ g ∨ f ∈ h := by
  simp only [join, List.mem_append, List.mem_filter, Bool.not_eq_true']
  constructor
  · exact fun x => x.imp id And.left
  · rintro (x | x)
    · exact .inl x
    by_cases in_ : f ∈ g
    · exact .inl in_
    · exact .inr ⟨x, by simpa using in_⟩

/-! ## The constructors -/

section
variable {up : Bool} {P : Subjectset → Prop} {N : Term → Prop}

theorem sem_mkOr (a b : Term) : (a.mkOr b).Sem up P N ↔ a.Sem up P N ∨ b.Sem up P N := by
  unfold Term.mkOr
  split <;> simp [Term.Sem, den]

theorem sem_mkAnd (a b : Term) : (a.mkAnd b).Sem up P N ↔ a.Sem up P N ∧ b.Sem up P N := by
  unfold Term.mkAnd
  split <;> simp [Term.Sem, den]
  next v w _ _ _ => cases v <;> cases w <;> simp_all

theorem sem_mkDiff (lits : LitN up N) (a b : Term) :
    (a.mkDiff b).Sem up P N ↔ a.Sem up P N ∧ ¬ N b := by
  cases b with
  | lit w =>
    cases w <;> cases a with
      | lit v => cases v <;> cases up <;> simp [Term.mkDiff, Term.Sem, den, lits _]
      | _ => cases up <;> simp [Term.mkDiff, Term.Sem, den, lits _]
  | _ =>
    cases a with
    | lit v => cases v <;> simp [Term.mkDiff, Term.Sem, den]
    | _ => simp [Term.mkDiff, Term.Sem]

theorem sem_mkCite (f : Subjectset × Subject) (t : Term) :
    (t.mkCite f).Sem up P N ↔ t.Sem up P N := by
  unfold Term.mkCite
  split <;> simp [Term.Sem, den]

end

theorem vars_mkOr {a b : Term} : ∀ x ∈ (a.mkOr b).vars, x ∈ a.vars ∨ x ∈ b.vars := by
  intro x
  unfold Term.mkOr
  split <;> simp_all [Term.vars]

theorem vars_mkAnd {a b : Term} : ∀ x ∈ (a.mkAnd b).vars, x ∈ a.vars ∨ x ∈ b.vars := by
  intro x
  unfold Term.mkAnd
  split <;> simp_all [Term.vars]

theorem vars_mkDiff {a b : Term} : ∀ x ∈ (a.mkDiff b).vars, x ∈ a.vars ∨ x ∈ b.vars := by
  intro x
  unfold Term.mkDiff
  split <;> simp_all [Term.vars]

theorem vars_mkCite {f : Subjectset × Subject} {t : Term} : (t.mkCite f).vars = t.vars := by
  unfold Term.mkCite
  split <;> simp [Term.vars]

theorem excluded_mkCite {f : Subjectset × Subject} {t : Term} :
    (t.mkCite f).excluded = t.excluded := by
  unfold Term.mkCite
  split <;> simp [Term.excluded]

theorem isYes_iff {t : Term} : t.isYes = true ↔ ∃ g, t = .lit (.yes g) := by
  unfold Term.isYes
  split <;> simp_all

theorem isNo_iff {t : Term} : t.isNo = true ↔ t = .lit .no := by
  unfold Term.isNo
  split <;> simp_all

theorem excluded_mkOr {a b : Term} (ha : ¬ a.isYes) (hb : ¬ b.isYes) :
    (a.mkOr b).excluded = a.excluded ++ b.excluded := by
  unfold Term.mkOr
  split
  · exact (ha rfl).elim
  · exact (hb rfl).elim
  all_goals simp [Term.excluded]

theorem excluded_mkAnd {a b : Term} (ha : ¬ a.isNo) (hb : ¬ b.isNo) :
    (a.mkAnd b).excluded = a.excluded ++ b.excluded := by
  unfold Term.mkAnd
  split
  · exact (ha rfl).elim
  · exact (hb rfl).elim
  all_goals simp [Term.excluded]

theorem excluded_mkDiff {a b : Term} (ha : ¬ a.isNo) (hb : ¬ b.isYes) :
    (∀ c ∈ (a.mkDiff b).excluded, c = b ∧ b ≠ .lit .no ∨ c ∈ a.excluded ∨ c ∈ b.excluded) ∧
    (∀ c, c ∈ a.excluded ∨ c ∈ b.excluded → c ∈ (a.mkDiff b).excluded) ∧
    ((∃ v, b = .lit v) ∨ b ∈ (a.mkDiff b).excluded) := by
  unfold Term.mkDiff
  split
  · exact (ha rfl).elim
  · exact (hb rfl).elim
  · exact ⟨fun c h => .inr (.inl h), fun c h => h.elim id (by simp [Term.excluded]),
      .inl ⟨_, rfl⟩⟩
  · exact ⟨by simp [Term.excluded], by simp [Term.excluded], .inl ⟨_, rfl⟩⟩
  · have other : b ≠ .lit .no := by
      rintro rfl
      simp_all
    refine ⟨fun c h => ?_, fun c h => ?_, .inr List.mem_cons_self⟩
    · rcases List.mem_cons.1 h with rfl | h
      · exact .inl ⟨rfl, other⟩
      · exact .inr (List.mem_append.1 h)
    · exact List.mem_cons_of_mem _ (List.mem_append.2 h)

/-! ## What a lower bound was reached from -/

section
variable {H X : Bound} {g : FactList}

theorem holds_mkOr {a b : Term} (h : (a.mkOr b).holds false H X = some g) :
    a.holds false H X = some g ∨ b.holds false H X = some g := by
  unfold Term.mkOr at h
  split at h
  · exact .inl h
  · exact .inr h
  · exact .inr h
  · exact .inl h
  · simp [Term.holds] at h
  · simp only [Term.holds, Option.or_eq_some_iff] at h
    exact h.imp id And.right

theorem holds_mkAnd {a b : Term} (h : (a.mkAnd b).holds false H X = some g) :
    ∃ x y, a.holds false H X = some x ∧ b.holds false H X = some y ∧
      ∀ f, f ∈ g ↔ f ∈ x ∨ f ∈ y := by
  unfold Term.mkAnd at h
  split at h
  · simp [Term.holds] at h
  · simp [Term.holds] at h
  · cases h
    exact ⟨_, _, rfl, rfl, fun _ => mem_join⟩
  · simp [Term.holds] at h
  · simp only [Term.holds, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨x, ha, y, hb, rfl⟩ := h
    exact ⟨x, y, ha, hb, fun _ => mem_join⟩

theorem holds_mkDiff {a b : Term} {N : Term → Prop} (lits : LitN false N)
    (sides : ∀ c ∈ (a.mkDiff b).excluded, N c → (X.find c).isSome)
    (h : (a.mkDiff b).holds false H X = some g) : a.holds false H X = some g ∧ ¬ N b := by
  unfold Term.mkDiff at h sides
  split at h
  · simp [Term.holds] at h
  · simp [Term.holds] at h
  · exact ⟨h, by simp [lits _, den]⟩
  · simp [Term.holds] at h
  · simp only [Term.holds] at h
    split at h
    · cases h
    next absent =>
      refine ⟨h, fun no => absent ?_⟩
      exact sides b (by simp_all [Term.excluded]) no

theorem holds_mkCite {f : Subjectset × Subject} {t : Term}
    (h : (t.mkCite f).holds false H X = some g) :
    ∃ x, t.holds false H X = some x ∧ ∀ y, y ∈ g ↔ y = f ∨ y ∈ x := by
  have joined : ∀ x : FactList, ∀ y, y ∈ join [f] x ↔ y = f ∨ y ∈ x := by simp [mem_join]
  unfold Term.mkCite at h
  split at h
  · cases h
    exact ⟨_, rfl, joined _⟩
  · next v no =>
    cases v with
    | yes x => exact (no x rfl).elim
    | no => simp [Term.holds] at h
    | unknown => simp [Term.holds] at h
  · simp only [Term.holds, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, rfl⟩ := h
    exact ⟨x, hx, joined _⟩

end

/-! ## Representing a rewrite -/

variable (Q : Reads) (s : Subject)

/-- The fact counts, whatever is unknown. -/
def Cnt (f : Subjectset × Subject) : Prop := Q.least.Counted f.1 f.2

/-- `n`, `e` and `t` as above, with `C` tying excluded sides to terms and `K`
the values already remembered. `under` and `over` are for either bound, and `cert`
says that what a lower bound was reached from is enough. -/
structure Represents (K : Memo) (n : Subjectset) (C : List (Rewrite × Term)) (e : Rewrite)
    (t : Term) : Prop where
  under : ∀ up P N (M : Rewrite → Prop), (∀ m v, (m, v) ∈ K → (P m ↔ den up v)) → LitN up N →
    (∀ p ∈ C, N p.2 → M p.1) → Row Q s up n P M e → t.Sem up P N
  over : ∀ up P N (M : Rewrite → Prop), (∀ m v, (m, v) ∈ K → (P m ↔ den up v)) → LitN up N →
    (∀ p ∈ C, M p.1 → N p.2) → t.Sem up P N → Row Q s up n P M e
  cert : ∀ (H X : Bound) N (P : FactList → Subjectset → Prop) g,
    (∀ m h, H.find (.var m) = some h →
      (∀ f ∈ h, Cnt Q f) ∧ ∀ g', (∀ f ∈ h, f ∈ g') → P g' m) →
    (∀ m h, (m, .yes h) ∈ K → (∀ f ∈ h, Cnt Q f) ∧ ∀ g', (∀ f ∈ h, f ∈ g') → P g' m) →
    LitN false N → (∀ c ∈ t.excluded, N c → (X.find c).isSome) →
    (∀ p ∈ C, Q.upper n p.1 s → N p.2) → t.holds false H X = some g →
    (∀ f ∈ g, Cnt Q f) ∧ ∀ g', (∀ f ∈ g, f ∈ g') →
      Row (onlyReads Q g') s false n (P g') (fun b => Q.upper n b s) e

/-- `v` is what the bounds give `m`. -/
def Exact (m : Subjectset) (v : Value) : Prop := ∀ up, Node Q s up (bounds Q up) m ↔ den up v

/-- The facts of `g` alone put `s` in `m`. -/
def Gr (g : FactList) (m : Subjectset) : Prop :=
  Node (onlyReads Q g) s false ((onlyReads Q g).low Q.upper) m

def Cert (m : Subjectset) (g : FactList) : Prop :=
  (∀ f ∈ g, Cnt Q f) ∧ ∀ g', (∀ f ∈ g, f ∈ g') → Gr Q s g' m

def Sound (K : Memo) : Prop :=
  ∀ m v, (m, v) ∈ K → Exact Q s m v ∧ ∀ g, v = .yes g → Cert Q s m g

/-- `t` stands for `e` at `n`. An excluded side left as a literal has that value
in the bounds. -/
def Rep (K : Memo) (n : Subjectset) (e : Rewrite) (t : Term) : Prop :=
  ∃ C, Represents Q s K n C e t ∧ (∀ p ∈ C, Represents Q s K n C p.1 p.2) ∧
    (∀ p ∈ C, (∃ v, p.2 = .lit v) ∨ p.2 ∈ t.excluded) ∧
    (∀ v, .lit v ∈ t.excluded → v = .unknown) ∧
    ∀ p ∈ C, ∀ v, p.2 = .lit v → ∀ up, bounds Q up n p.1 s ↔ den up v

variable {Q s}

/-- A literal is what the bounds give. -/
theorem Represents.exact {K : Memo} {n : Subjectset} {C : List (Rewrite × Term)} {e : Rewrite}
    {v : Value} (sound : Sound Q s K) (h : Represents Q s K n C e (.lit v))
    (listed : ∀ p ∈ C, (∃ v, p.2 = .lit v) ∨ p.2 ∈ Term.excluded (.lit v))
    (literal : ∀ p ∈ C, ∀ v, p.2 = .lit v → ∀ up, bounds Q up n p.1 s ↔ den up v) (up : Bool) :
    bounds Q up n e s ↔ den up v := by
  let N : Term → Prop := fun c => match c with | .lit v => den (!up) v | _ => False
  have tied : ∀ p ∈ C, (N p.2 ↔ bounds Q (!up) n p.1 s) := by
    intro p hp
    rcases listed p hp with ⟨w, is⟩ | no
    · rw [is]
      exact (literal p hp w is (!up)).symm
    · cases no
  have known : ∀ m w, (m, w) ∈ K → (Node Q s up (bounds Q up) m ↔ den up w) :=
    fun m w mem => (sound m w mem).1 up
  constructor
  · intro k
    rw [← side_bounds up] at k
    have row := row_of_side (s := s) k
    rw [side_bounds] at row
    exact h.under up _ N _ known (fun _ => Iff.rfl) (fun p hp => (tied p hp).1) row
  · intro k
    exact row_bounds (h.over up _ N _ known (fun _ => Iff.rfl) (fun p hp => (tied p hp).2) k)

theorem Rep.exact {K : Memo} {n : Subjectset} {e : Rewrite} {v : Value} (sound : Sound Q s K)
    (h : Rep Q s K n e (.lit v)) (up : Bool) : bounds Q up n e s ↔ den up v := by
  obtain ⟨C, top, _, listed, _, literal⟩ := h
  exact top.exact sound listed literal up

theorem Represents.weaken {K K' : Memo} {n : Subjectset} {C C' : List (Rewrite × Term)}
    {e : Rewrite} {t : Term} (h : Represents Q s K n C e t) (memo : ∀ x ∈ K, x ∈ K')
    (pairs : ∀ p ∈ C, p ∈ C') : Represents Q s K' n C' e t where
  under up P N M known lits tied row :=
    h.under up P N M (fun m v x => known m v (memo _ x)) lits (fun p x => tied p (pairs p x)) row
  over up P N M known lits tied sem :=
    h.over up P N M (fun m v x => known m v (memo _ x)) lits (fun p x => tied p (pairs p x)) sem
  cert H X N P g vars known lits sides tied holds :=
    h.cert H X N P g vars (fun m v x => known m v (memo _ x)) lits sides
      (fun p x => tied p (pairs p x)) holds

theorem Rep.weaken {K K' : Memo} {n : Subjectset} {e : Rewrite} {t : Term}
    (h : Rep Q s K n e t) (memo : ∀ x ∈ K, x ∈ K') : Rep Q s K' n e t := by
  obtain ⟨C, top, pairs, listed, lits, literal⟩ := h
  exact ⟨C, top.weaken memo fun _ x => x, fun p x => (pairs p x).weaken memo fun _ x => x,
    listed, lits, literal⟩

/-! ## The operators -/

/-- A yes for `a` is one for `e`, when `e` holds whatever `a` does. -/
theorem rep_yes {K : Memo} {n : Subjectset} {a e : Rewrite} {t : Term}
    (h : Rep Q s K n a t) (yes : t.isYes)
    (more : ∀ Q' up P M, Row Q' s up n P M a → Row Q' s up n P M e) : Rep Q s K n e t := by
  obtain ⟨C, top, pairs, listed, lits, literal⟩ := h
  obtain ⟨g, rfl⟩ := isYes_iff.1 yes
  exact ⟨C, ⟨fun _ _ _ _ _ _ _ _ => by simp [Term.Sem, den],
    fun up P N M k l tied sem => more _ _ _ _ (top.over up P N M k l tied sem),
    fun H X N P g k1 k2 l sides tied holds =>
      let r := top.cert H X N P g k1 k2 l sides tied holds
      ⟨r.1, fun g' sub => more _ _ _ _ (r.2 g' sub)⟩⟩, pairs, listed, lits, literal⟩

/-- A no for `a` is one for `e`, when `a` holds whatever `e` does. -/
theorem rep_no {K : Memo} {n : Subjectset} {a e : Rewrite} {t : Term}
    (h : Rep Q s K n a t) (no : t.isNo)
    (less : ∀ up P M, Row Q s up n P M e → Row Q s up n P M a) : Rep Q s K n e t := by
  obtain ⟨C, top, pairs, listed, lits, literal⟩ := h
  obtain rfl := isNo_iff.1 no
  exact ⟨C, ⟨fun up P N M k l tied row => top.under up P N M k l tied (less _ _ _ row),
    fun _ _ _ _ _ _ _ sem => by simp [Term.Sem, den] at sem,
    fun _ _ _ _ _ _ _ _ _ _ holds => by simp [Term.holds] at holds⟩, pairs, listed, lits, literal⟩

/-- Two terms combined into one that excludes what both do. -/
theorem rep_both {K : Memo} {n : Subjectset} {a b e : Rewrite} {x y t : Term}
    (hx : Rep Q s K n a x) (hy : Rep Q s K n b y) (ex : t.excluded = x.excluded ++ y.excluded)
    (whole : ∀ C, Represents Q s K n C a x → Represents Q s K n C b y → Represents Q s K n C e t) :
    Rep Q s K n e t := by
  obtain ⟨Cx, topx, pairsx, listedx, litsx, literalx⟩ := hx
  obtain ⟨Cy, topy, pairsy, listedy, litsy, literaly⟩ := hy
  have left : ∀ p ∈ Cx, p ∈ Cx ++ Cy := fun _ h => List.mem_append_left _ h
  have right : ∀ p ∈ Cy, p ∈ Cx ++ Cy := fun _ h => List.mem_append_right _ h
  refine ⟨Cx ++ Cy, whole _ (topx.weaken (fun _ h => h) left) (topy.weaken (fun _ h => h) right),
    fun p h => ?_, fun p h => ?_, fun v h => ?_,
    fun p h => (List.mem_append.1 h).elim (literalx p) (literaly p)⟩
  · exact (List.mem_append.1 h).elim (fun h => (pairsx p h).weaken (fun _ h => h) left)
      (fun h => (pairsy p h).weaken (fun _ h => h) right)
  · rw [ex]
    exact (List.mem_append.1 h).elim
      (fun h => (listedx p h).imp id (List.mem_append_left _))
      (fun h => (listedy p h).imp id (List.mem_append_right _))
  · rw [ex] at h
    exact (List.mem_append.1 h).elim (litsx v) (litsy v)

theorem rep_union {K : Memo} {n : Subjectset} {a b : Rewrite} {x y : Term}
    (hx : Rep Q s K n a x) (hy : Rep Q s K n b y) (no : ¬ x.isYes) :
    Rep Q s K n (.union a b) (x.mkOr y) := by
  by_cases yes : y.isYes
  · obtain ⟨g, rfl⟩ := isYes_iff.1 yes
    have : x.mkOr (.lit (.yes g)) = .lit (.yes g) := by
      cases x with
      | lit v => cases v <;> first | rfl | exact (no rfl).elim
      | _ => rfl
    rw [this]
    exact rep_yes hy yes fun _ _ _ _ => .inr
  have ex := excluded_mkOr no yes
  refine rep_both hx hy ex fun C wx wy => ⟨?_, ?_, ?_⟩
  · intro up P N M k l tied row
    exact (sem_mkOr _ _).2 (row.imp (wx.under up P N M k l tied) (wy.under up P N M k l tied))
  · intro up P N M k l tied sem
    exact ((sem_mkOr _ _).1 sem).imp (wx.over up P N M k l tied) (wy.over up P N M k l tied)
  · intro H X N P g k1 k2 l sides tied holds
    rw [ex] at sides
    rcases holds_mkOr holds with hx | hy
    · have r := wx.cert H X N P g k1 k2 l (fun c m => sides c (List.mem_append_left _ m)) tied hx
      exact ⟨r.1, fun g' le => .inl (r.2 g' le)⟩
    · have r := wy.cert H X N P g k1 k2 l (fun c m => sides c (List.mem_append_right _ m)) tied hy
      exact ⟨r.1, fun g' le => .inr (r.2 g' le)⟩

theorem rep_inter {K : Memo} {n : Subjectset} {a b : Rewrite} {x y : Term}
    (hx : Rep Q s K n a x) (hy : Rep Q s K n b y) (yes : ¬ x.isNo) :
    Rep Q s K n (.inter a b) (x.mkAnd y) := by
  by_cases no : y.isNo
  · obtain rfl := isNo_iff.1 no
    have : x.mkAnd (.lit .no) = .lit .no := by
      unfold Term.mkAnd
      split <;> simp_all
    rw [this]
    exact rep_no hy no fun _ _ _ => And.right
  have ex := excluded_mkAnd yes no
  refine rep_both hx hy ex fun C wx wy => ⟨?_, ?_, ?_⟩
  · intro up P N M k l tied row
    exact (sem_mkAnd _ _).2 ⟨wx.under up P N M k l tied row.1, wy.under up P N M k l tied row.2⟩
  · intro up P N M k l tied sem
    have sem := (sem_mkAnd _ _).1 sem
    exact ⟨wx.over up P N M k l tied sem.1, wy.over up P N M k l tied sem.2⟩
  · intro H X N P g k1 k2 l sides tied holds
    rw [ex] at sides
    obtain ⟨gx, gy, hx, hy, both⟩ := holds_mkAnd holds
    have rx := wx.cert H X N P gx k1 k2 l (fun c m => sides c (List.mem_append_left _ m)) tied hx
    have ry := wy.cert H X N P gy k1 k2 l (fun c m => sides c (List.mem_append_right _ m)) tied hy
    exact ⟨fun f m => ((both f).1 m).elim (rx.1 f) (ry.1 f), fun g' le =>
      ⟨rx.2 g' fun f m => le f ((both f).2 (.inl m)), ry.2 g' fun f m => le f ((both f).2 (.inr m))⟩⟩

theorem rep_excl {K : Memo} {n : Subjectset} {a b : Rewrite} {x y : Term} (sound : Sound Q s K)
    (hx : Rep Q s K n a x) (hy : Rep Q s K n b y) (yes : ¬ x.isNo) :
    Rep Q s K n (.excl a b) (x.mkDiff y) := by
  have side : ∀ v, y = .lit v → ∀ up, bounds Q up n b s ↔ den up v :=
    fun v is => Rep.exact sound (is ▸ hy)
  obtain ⟨Cy, topy, pairsy, listedy, litsy, literaly⟩ := hy
  have new : ∀ {C : List (Rewrite × Term)}, (∀ p ∈ Cy, p ∈ C) → Represents Q s K n C b y :=
    fun sub => topy.weaken (fun _ h => h) sub
  by_cases is : y.isYes
  · obtain ⟨g, rfl⟩ := isYes_iff.1 is
    have : x.mkDiff (.lit (.yes g)) = .lit .no := by
      unfold Term.mkDiff
      split <;> simp_all
    rw [this]
    have keep : ∀ p ∈ Cy, p ∈ (b, .lit (.yes g)) :: Cy := fun _ h => List.mem_cons_of_mem _ h
    refine ⟨(b, .lit (.yes g)) :: Cy, ⟨?_, fun _ _ _ _ _ _ _ sem => by simp [Term.Sem, den] at sem,
      fun _ _ _ _ _ _ _ _ _ _ holds => by simp [Term.holds] at holds⟩, ?_, ?_, by simp [Term.excluded],
      fun p h v is up => (List.mem_cons.1 h).elim
        (fun k => by subst k; exact side v is up) (fun k => literaly p k v is up)⟩
    · intro up P N M k l tied row
      exact (row.2 (tied _ List.mem_cons_self ((l _).2 trivial))).elim
    · intro p h
      rcases List.mem_cons.1 h with rfl | h
      · exact new keep
      · exact (pairsy p h).weaken (fun _ h => h) keep
    · intro p h
      rcases List.mem_cons.1 h with rfl | h
      · exact .inl ⟨_, rfl⟩
      · exact (listedy p h).imp id (by simp [Term.excluded])
  obtain ⟨Cx, topx, pairsx, listedx, litsx, literalx⟩ := hx
  obtain ⟨from_, into, listed⟩ := excluded_mkDiff yes is
  have left : ∀ p ∈ Cx, p ∈ (b, y) :: (Cx ++ Cy) := fun _ h =>
    List.mem_cons_of_mem _ (List.mem_append_left _ h)
  have right : ∀ p ∈ Cy, p ∈ (b, y) :: (Cx ++ Cy) := fun _ h =>
    List.mem_cons_of_mem _ (List.mem_append_right _ h)
  have wx := topx.weaken (K' := K) (fun _ h => h) left
  have wy := new right
  have literals : ∀ p ∈ (b, y) :: (Cx ++ Cy), ∀ v, p.2 = .lit v → ∀ up,
      bounds Q up n p.1 s ↔ den up v := by
    intro p h v is
    rcases List.mem_cons.1 h with rfl | h
    · exact side v is
    rcases List.mem_append.1 h with h | h
    · exact literalx p h v is
    · exact literaly p h v is
  refine ⟨(b, y) :: (Cx ++ Cy), ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, literals⟩
  · intro up P N M k l tied row
    exact (sem_mkDiff l _ _).2 ⟨wx.under up P N M k l tied row.1,
      fun h => row.2 (tied _ List.mem_cons_self h)⟩
  · intro up P N M k l tied sem
    have sem := (sem_mkDiff l _ _).1 sem
    exact ⟨wx.over up P N M k l tied sem.1, fun h => sem.2 (tied _ List.mem_cons_self h)⟩
  · intro H X N P g k1 k2 l sides tied holds
    obtain ⟨hx, absent⟩ := holds_mkDiff l sides holds
    have rx := wx.cert H X N P g k1 k2 l (fun c m => sides c (into c (.inl m))) tied hx
    exact ⟨rx.1, fun g' le => ⟨rx.2 g' le, fun h => absent (tied _ List.mem_cons_self h)⟩⟩
  · intro p h
    rcases List.mem_cons.1 h with rfl | h
    · exact wy
    rcases List.mem_append.1 h with h | h
    · exact (pairsx p h).weaken (fun _ h => h) left
    · exact (pairsy p h).weaken (fun _ h => h) right
  · intro p h
    rcases List.mem_cons.1 h with rfl | h
    · exact listed
    rcases List.mem_append.1 h with h | h
    · exact (listedx p h).imp id fun m => into _ (.inl m)
    · exact (listedy p h).imp id fun m => into _ (.inr m)
  · intro v h
    rcases from_ _ h with ⟨rfl, not⟩ | h | h
    · cases v with
      | no => exact (not rfl).elim
      | unknown => rfl
      | yes g => exact (is rfl).elim
    · exact litsx v h
    · exact litsy v h

end SungmaCheck.EarlyStop
