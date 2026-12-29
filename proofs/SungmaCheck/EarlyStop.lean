import SungmaCheck.Evaluator

/-!
# The evaluator that stops early

Goes depth first from the question's subjectset, reading as it goes, and stops an
operator once its answer is certain. A subjectset met again before its value is
known is left as a variable. When the first subjectset of a loop finishes, the
loop is solved by the document's bounds over what was found, and every value in
it is remembered.
-/

namespace SungmaCheck.EarlyStop

open Guarantees Evaluator

/-! ## Values -/

/-- `yes` carries the facts it was reached from. -/
inductive Value where
  | no
  | unknown
  | yes (facts : FactList)
  deriving DecidableEq

/-- What is left of a rewrite once all that is certain has been applied.
`diff a b` is `a ! b`, and `cite f t` is `t`, reached through the fact `f`. -/
inductive Term where
  | lit (v : Value)
  | var (n : Subjectset)
  | or (a b : Term)
  | and (a b : Term)
  | diff (a b : Term)
  | cite (f : Subjectset × Subject) (t : Term)
  deriving DecidableEq

/-- The facts of both, each once. -/
def join (g h : FactList) : FactList := g ++ h.filter (!g.contains ·)

def Term.isYes : Term → Bool
  | .lit (.yes _) => true
  | _ => false

def Term.isNo : Term → Bool
  | .lit .no => true
  | _ => false

def Term.mkOr : Term → Term → Term
  | .lit (.yes g), _ => .lit (.yes g)
  | _, .lit (.yes g) => .lit (.yes g)
  | .lit .no, b => b
  | a, .lit .no => a
  | .lit .unknown, .lit .unknown => .lit .unknown
  | a, b => .or a b

def Term.mkAnd : Term → Term → Term
  | .lit .no, _ => .lit .no
  | _, .lit .no => .lit .no
  | .lit (.yes g), .lit (.yes h) => .lit (.yes (join g h))
  | .lit _, .lit _ => .lit .unknown
  | a, b => .and a b

def Term.mkDiff : Term → Term → Term
  | .lit .no, _ => .lit .no
  | _, .lit (.yes _) => .lit .no
  | a, .lit .no => a
  | .lit _, .lit .unknown => .lit .unknown
  | a, b => .diff a b

def Term.mkCite (f : Subjectset × Subject) : Term → Term
  | .lit (.yes g) => .lit (.yes (join [f] g))
  | .lit v => .lit v
  | t => .cite f t

/-! ## Solving a loop -/

/-- The terms under a `!`, each of which the bounds treat as a set of its own. -/
def Term.excluded : Term → List Term
  | .lit _ | .var _ => []
  | .or a b | .and a b => a.excluded ++ b.excluded
  | .diff a b => b :: (a.excluded ++ b.excluded)
  | .cite _ t => t.excluded

/-- The members of a bound, each with the facts it was reached from. -/
abbrev Bound := List (Term × FactList)

def Bound.find (H : Bound) (k : Term) : Option FactList := H.lookup k

/-- Whether `t` holds in the bound `H`, excluded sides read from `X`. An unknown
answer puts everybody in an upper bound and nobody in a lower one. -/
def Term.holds (upper : Bool) (H X : Bound) : Term → Option FactList
  | .lit .no => none
  | .lit .unknown => if upper then some [] else none
  | .lit (.yes g) => some g
  | .var n => H.find (.var n)
  | .or a b => (a.holds upper H X).or (b.holds upper H X)
  | .and a b => (a.holds upper H X).bind fun g => (b.holds upper H X).map (join g)
  | .diff a b => if (X.find b).isSome then none else a.holds upper H X
  | .cite f t => (t.holds upper H X).map (join [f])

/-- One pass over the sets, adding those that now hold. -/
def pass (upper : Bool) (X : Bound) (sets : List (Term × Term)) (H : Bound) : Bound :=
  sets.foldl (fun H (k, body) =>
    if (H.find k).isSome then H
    else match body.holds upper H X with
      | some g => (k, g) :: H
      | none => H) H

def saturate (upper : Bool) (X : Bound) (sets : List (Term × Term)) : Nat → Bound → Bound
  | 0, H => H
  | k + 1, H =>
    let H' := pass upper X sets H
    if H'.length == H.length then H else saturate upper X sets k H'

/-- `saturate`, with passes enough for all of `sets`. -/
def settle (upper : Bool) (sets : List (Term × Term)) (init X : Bound) : Bound :=
  saturate upper X sets (sets.length + 1) init

/-- Upper bounds from the lower ones and lower ones from those, until the lower
ones stop growing. `low` and `high` hold what is already known. -/
def alternate (sets : List (Term × Term)) (low high : Bound) : Nat → Bound → Bound × Bound
  | 0, L => (L, settle true sets high L)
  | k + 1, L =>
    let U := settle true sets high L
    let L' := settle false sets low U
    if L'.length == L.length then (L, U) else alternate sets low high k L'

abbrev Memo := List (Subjectset × Value)

def Memo.find (m : Memo) (n : Subjectset) : Option Value := m.lookup n

def lowInit (memo : Memo) : Bound :=
  memo.filterMap fun
    | (n, .yes g) => some (.var n, g)
    | _ => none

def highInit (memo : Memo) : Bound :=
  memo.filterMap fun
    | (_, .no) => none
    | (n, _) => some (.var n, [])

/-- The subjectsets of a loop, and the terms under a `!` in it. -/
def sets (loop : List (Subjectset × Term)) : List (Term × Term) :=
  loop.map (fun (n, t) => (Term.var n, t)) ++
    (loop.flatMap (·.2.excluded)).eraseDups.map fun b => (b, b)

/-- The values of the subjectsets of a loop, from their terms and the values
remembered. -/
def solve (memo : Memo) (loop : List (Subjectset × Term)) : Memo :=
  let low := lowInit memo
  let (L, U) := alternate (sets loop) low (highInit memo) ((sets loop).length + 1) low
  loop.map fun (n, _) =>
    (n, match L.find (.var n) with
      | some g => .yes g
      | none => if (U.find (.var n)).isSome then .unknown else .no)

/-! ## Walking -/

inductive ReadMade where
  | rule (n : Subjectset)
  | facts (n : Subjectset)
  deriving DecidableEq

structure State where
  /-- The reads made, in order, none twice. -/
  reads : List ReadMade := []
  /-- Values that are final. -/
  memo : Memo := []
  /-- The subjectsets being walked, each with its number. -/
  opened : List (Subjectset × Nat) := []
  /-- Those walked whose loop isn't solved, each with its number and term. -/
  pending : List (Subjectset × Nat × Term) := []
  /-- The subjectsets walked, in order. One's place here is its number. -/
  walked : List Subjectset := []

inductive Stop where
  /-- The depth limit was passed. -/
  | limit
  /-- The fuel ran out, which enough of it never does. -/
  | fuel
  deriving DecidableEq

abbrev M := ExceptT Stop (StateM State)

/-- A term, and the lowest number of an unsolved subjectset met on the way to
it. -/
abbrev Ref := Term × Option Nat

def lower : Option Nat → Option Nat → Option Nat
  | none, b => b
  | a, none => a
  | some a, some b => some (min a b)

def Ref.no : Ref := (.lit .no, none)
def Ref.unknown : Ref := (.lit .unknown, none)
def Ref.or (a b : Ref) : Ref := (a.1.mkOr b.1, lower a.2 b.2)
def Ref.and (a b : Ref) : Ref := (a.1.mkAnd b.1, lower a.2 b.2)
def Ref.diff (a b : Ref) : Ref := (a.1.mkDiff b.1, lower a.2 b.2)
def Ref.cite (f : Subjectset × Subject) (a : Ref) : Ref := (a.1.mkCite f, a.2)

def note (r : ReadMade) : M Unit :=
  modify fun σ => if σ.reads.contains r then σ else { σ with reads := σ.reads ++ [r] }

def remember (n : Subjectset) (v : Value) : M Unit :=
  modify fun σ => { σ with memo := (n, v) :: σ.memo }

inductive Judgment where
  | counts
  | unjudged
  | orphaned

/-- Judges a fact written at `w` by the relations it refers to, reading no more
once one of them shows it orphaned. -/
def judge (St : Store) (w : Nat) : List Subjectset → M Judgment
  | [] => pure .counts
  | r :: rs => do
    note (.rule r)
    match St.passes w r with
    | some false => pure .orphaned
    | some true => judge St w rs
    | none =>
      match ← judge St w rs with
      | .orphaned => pure .orphaned
      | _ => pure .unjudged

/-- Kleene's or over `items`, taken in order until one holds. -/
def anyOf {α : Type} (f : α → M Ref) : List α → Ref → M Ref
  | [], acc => pure acc
  | x :: xs, acc =>
    if acc.1.isYes then pure acc
    else do
      let r ← f x
      anyOf f xs (acc.or r)

/-- What the fact `f` under `n` gives by leading to `m`. An unjudged one is still
followed. -/
def step (St : Store) (go : Subjectset → M Ref) (n : Subjectset) (f : Subject × Nat)
    (m : Subjectset) : M Ref := do
  match ← judge St f.2 (refersTo n f.1) with
  | .orphaned => pure .no
  | .counts => return (← go m).cite (n, f.1)
  | .unjudged => return Ref.unknown.and (← go m)

/-- What the instance `f` of `s` under `n` gives by itself. -/
def own (St : Store) (s : Subject) (n : Subjectset) (f : Subject × Nat) : M Ref := do
  match ← judge St f.2 (refersTo n f.1) with
  | .counts => pure (.lit (.yes [(n, s)]), none)
  | .unjudged => pure .unknown
  | .orphaned => pure .no

/-- `this`: the subject stored under `n` itself, then the members of the
subjectsets stored there. -/
def walkThis (St : Store) (go : Nat → Subjectset → M Ref) (s : Subject) (n : Subjectset)
    (depth : Nat) : M Ref := do
  note (.facts n)
  match (St.facts n).known with
  | none => pure .unknown
  | some l =>
    let direct ← anyOf (own St s n) (l.filter (·.1 == s)) .no
    anyOf (fun f =>
        match f.1 with
        | .set m => step St (go (depth + 1)) n f m
        | _ => pure .no)
      l direct

/-- `(t, q)`, with `src` the subjectset of `t`. -/
def walkVia (St : Store) (go : Nat → Subjectset → M Ref) (src : Subjectset) (q : String)
    (depth : Nat) : M Ref := do
  note (.rule src)
  match (St.rule src).known with
  | some none => pure .no
  | _ =>
    note (.facts src)
    match (St.facts src).known with
    | none => pure .unknown
    | some l =>
      anyOf (fun f =>
          match f.1.names with
          | some p => step St (go (depth + 1)) src f ⟨p, q⟩
          | none => pure .no)
        l .no

/-- `go depth m` evaluates the subjectset `m`, `depth` facts from the
question's. -/
def walk (St : Store) (go : Nat → Subjectset → M Ref) (s : Subject) (n : Subjectset)
    (depth : Nat) : Rewrite → M Ref
  | .this => walkThis St go s n depth
  | .computed q => go depth ⟨n.object, q⟩
  | .via t q => walkVia St go ⟨n.object, t⟩ q depth
  | .union a b => do
    let x ← walk St go s n depth a
    if x.1.isYes then pure x else return x.or (← walk St go s n depth b)
  | .inter a b => do
    let x ← walk St go s n depth a
    if x.1.isNo then pure x else return x.and (← walk St go s n depth b)
  | .excl a b => do
    let x ← walk St go s n depth a
    if x.1.isNo then pure x else return x.diff (← walk St go s n depth b)

/-- What is already had of `n`: its value, or the variable that stands for it. -/
def had (σ : State) (n : Subjectset) : Option Ref :=
  match σ.memo.find n with
  | some v => some (.lit v, none)
  | none =>
    match σ.opened.lookup n with
    | some i => some (.var n, some i)
    | none => (σ.pending.lookup n).map fun x => (.var n, some x.1)

/-- Ends the walk of `n`, numbered `i`. When nothing met has a lower number, `n`
is the first of its loop, and everything unsolved since is solved. -/
def close (n : Subjectset) (i : Nat) (r : Ref) : M Ref := do
  modify fun σ => { σ with opened := σ.opened.tail }
  match r.1 with
  | .lit v => remember n v
  | t => modify fun σ => { σ with pending := (n, i, t) :: σ.pending }
  if r.2.any (· < i) then
    pure (match r.1 with | .lit _ => r | _ => (.var n, r.2))
  else
    modify fun σ =>
      let (loop, rest) := σ.pending.partition (i ≤ ·.2.1)
      { σ with pending := rest, memo := solve σ.memo (loop.map fun x => (x.1, x.2.2)) ++ σ.memo }
    return (.lit (((← get).memo.find n).getD .unknown), none)

def visit (St : Store) (limit : Nat) (s : Subject) : Nat → Nat → Subjectset → M Ref
  | 0, _, _ => throw .fuel
  | fuel + 1, depth, n => do
    match had (← get) n with
    | some r => pure r
    | none =>
      if limit < depth then throw .limit
      else
        note (.rule n)
        match (St.rule n).known with
        | none => remember n .unknown; pure .unknown
        | some none => remember n .no; pure .no
        | some (some (e, _)) =>
          let i := (← get).walked.length
          modify fun σ => { σ with walked := σ.walked ++ [n], opened := (n, i) :: σ.opened }
          let r ← walk St (visit St limit s fuel) s n depth e
          close n i r
termination_by structural fuel => fuel

/-! ## The evaluator -/

structure Outcome where
  result : Result
  /-- For the event of a member verdict. -/
  grounds : FactList
  /-- The reads made, in order. -/
  reads : List ReadMade
  /-- Why there was no walk to the end, if there wasn't. -/
  stopped : Option Stop
  /-- The subjectsets walked, in order. -/
  walked : List Subjectset

def failed (St : Store) (reads : List ReadMade) : Bool :=
  reads.any fun
    | .rule n => (St.rule n).isFailed
    | .facts n => (St.facts n).isFailed

def bad (St : Store) (reads : List ReadMade) : Bool :=
  reads.any fun
    | .rule n => (St.rule n).isBad
    | .facts n => (St.facts n).isBad

/-- The result of `q` at the revision `R`, given that the event can be recorded.
`limit` is on the facts followed from the question's subjectset, and `fuel` on
the subjectsets being walked at once. -/
def evaluate (St : Store) (limit fuel : Nat) (q : Question) (R : Nat) : Outcome :=
  if ahead q R then ⟨.error true, [], [], none, []⟩
  else
    let (r, σ) := Id.run ((visit St limit q.subject fuel 0 q.set).run.run {})
    let error : Outcome := ⟨.error (failed St σ.reads), [], σ.reads, none, σ.walked⟩
    match r with
    | .ok (.lit (.yes g), _) => ⟨.member R, g, σ.reads, none, σ.walked⟩
    | .ok (.lit .no, _) => ⟨.notMember R, [], σ.reads, none, σ.walked⟩
    | .ok _ => error
    | .error stop => { error with stopped := some stop }

end SungmaCheck.EarlyStop
