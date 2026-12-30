import SungmaCheck.EarlyStop

/-!
# The Rust evaluator against the proved one

Reads the cases `examples/lean-cases.rs` wrote, one a line, each with the
outcome the Rust evaluator gave, and runs `EarlyStop.evaluate` on each. What
must agree is stated in `README.md`.
-/

open SungmaCheck Guarantees Evaluator

namespace Compare

/-- `R`. Only a floor is compared with it, and no case has one. -/
def revision : Nat := 1000

/-- A depth and a fuel no case reaches. -/
def unbounded : Nat := 100000

inductive Status where
  | ok
  | failed
  | bad
  deriving DecidableEq

structure Stored where
  written : Status
  subjectsets : Status
  subjects : Status
  facts : List (Subject × Nat)

def Stored.alike (f : Stored) : Bool := f.written == f.subjectsets && f.written == f.subjects

structure Reasons where
  failed : Bool
  bad : Bool
  limit : Bool
  retry : Bool
  contradictory : Bool
  deriving DecidableEq

inductive Got where
  | member (grounds : FactList)
  | notMember
  | error (reasons : Reasons)

structure Case where
  index : Nat
  limit : Nat
  set : Subjectset
  subject : Subject
  /-- By namespace and name. One not listed has no live relation. -/
  rules : List ((String × String) × Read (Option (Rewrite × Nat)))
  facts : List (Subjectset × Stored)
  got : Got

abbrev Parse := Except String

def number (s : String) : Parse Nat :=
  match s.toNat? with
  | some n => if toString n == s then pure n else throw s!"not a number: '{s}'"
  | none => throw s!"not a number: '{s}'"

def word (s : String) : Parse Nat := do
  let n ← number s
  if n < 4294967296 then pure n else throw s!"not a 32-bit word: '{s}'"

/-- The operator and the operands of one rewrite, as `docs/specs/bytecode.md` lays
them out, and the words after it. -/
partial def decode : List Nat → Parse (Rewrite × List Nat)
  | 1 :: rest => pure (.this, rest)
  | 2 :: q :: rest => pure (.computed (toString q), rest)
  | 3 :: t :: q :: rest => pure (.via (toString t) (toString q), rest)
  | 4 :: count :: rest => operands .union count rest
  | 5 :: count :: rest => operands .inter count rest
  | 6 :: rest => do
    let (base, rest) ← decode rest
    let (excluded, rest) ← decode rest
    pure (.excl base excluded, rest)
  | _ => throw "malformed bytecode"
where
  operands (join : Rewrite → Rewrite → Rewrite) (count : Nat) (words : List Nat) :
      Parse (Rewrite × List Nat) := do
    if count == 0 then throw "a count of zero"
    let mut (whole, rest) ← decode words
    for _ in [1:count] do
      let (next, after) ← decode rest
      whole := join whole next
      rest := after
    pure (whole, rest)

def resourceName (s : String) : Parse (Resource × String) :=
  match s.splitOn "#" with
  | [object, name] =>
    match object.splitOn ":" with
    | [ns, id] => do
      let _ ← word ns
      if id.isEmpty then throw s!"no resource id: '{s}'"
      pure (⟨ns, id⟩, name)
    | _ => throw s!"not a resource: '{s}'"
  | _ => throw s!"not a subjectset or a resource member: '{s}'"

def subjectset (s : String) : Parse Subjectset := do
  let (object, name) ← resourceName s
  let _ ← word name
  pure ⟨object, name⟩

def subject (s : String) : Parse Subject :=
  match s.splitOn "@" with
  | ["", name] => if name.isEmpty then throw "an identity with no name" else pure (.identity name)
  | [_] => do
    let (object, name) ← resourceName s
    if name == "..." then pure (.resource object) else .set <$> subjectset s
  | _ => throw s!"not a subject: '{s}'"

def list {α : Type} (item : String → Parse α) (s : String) : Parse (List α) :=
  if s.isEmpty then pure [] else (s.splitOn ",").mapM item

def rule : List String → Parse ((String × String) × Read (Option (Rewrite × Nat)))
  | key :: value => do
    let [ns, name] := key.splitOn "#" | throw s!"not a relation: '{key}'"
    let _ ← word ns
    let _ ← word name
    let read ← match value with
      | ["failed"] => pure .failed
      | ["bad"] => pure .bad
      | [epoch, words] => do
        let words ← (words.splitOn ".").mapM word
        let (rewrite, rest) ← decode words
        unless rest.isEmpty do throw "words left over"
        pure (.ok (some (rewrite, ← number epoch)))
      | _ => throw s!"not a rule for '{key}'"
    pure ((ns, name), read)
  | [] => throw "a rule with no relation"

def status : Char → Parse Status
  | 'o' => pure .ok
  | 'f' => pure .failed
  | 'b' => pure .bad
  | c => throw s!"not a status: '{c}'"

def stored : List String → Parse (Subjectset × Stored)
  | [key, statuses, facts] => do
    let set ← subjectset key
    let [a, b, c] := statuses.toList | throw s!"not three statuses: '{statuses}'"
    let facts ← list (fun f => do
      let [s, written] := f.splitOn "/" | throw s!"not a fact: '{f}'"
      pure (← subject s, ← number written)) facts
    unless (facts.map (·.1)).eraseDups.length == facts.length do
      throw s!"a subject twice under '{key}'"
    pure (set, ⟨← status a, ← status b, ← status c, facts⟩)
  | _ => throw "facts that are not a subjectset, three statuses and a list"

def flag : Char → Parse Bool
  | '0' => pure false
  | '1' => pure true
  | c => throw s!"not a flag: '{c}'"

def got : List String → Parse Got
  | ["not-member"] => pure .notMember
  | ["member", grounds] => do
    let grounds ← list (fun f => do
      let [set, s] := f.splitOn "~" | throw s!"not a ground: '{f}'"
      pure (← subjectset set, ← subject s)) grounds
    pure (.member grounds)
  | ["error", flags] => do
    let [failed, bad, limit, retry, contradictory] := flags.toList
      | throw s!"not an error's five reasons: '{flags}'"
    pure (.error ⟨← flag failed, ← flag bad, ← flag limit, ← flag retry, ← flag contradictory⟩)
  | _ => throw "not an outcome"

def field (name s : String) : Parse String :=
  match s.splitOn "=" with
  | [n, value] => if n == name then pure value else throw s!"expected '{name}', found '{n}'"
  | _ => throw s!"expected '{name}', found '{s}'"

def parse (line : String) : Parse Case := do
  let index :: limit :: set :: asked :: rest := line.splitOn " " | throw "too few fields"
  let "end" :: outcome :: rest := rest.reverse | throw "the line doesn't end with an outcome and 'end'"
  let mut rules := []
  let mut facts := []
  for token in rest.reverse do
    match token.splitOn "=" with
    | "rule" :: parts => rules := rules ++ [← rule parts]
    | "facts" :: parts => facts := facts ++ [← stored parts]
    | _ => throw s!"unknown field: '{token}'"
  let "got" :: outcome := outcome.splitOn "=" | throw s!"not an outcome: '{outcome}'"
  unless (rules.map (·.1)).eraseDups.length == rules.length do throw "a relation twice"
  unless (facts.map (·.1)).eraseDups.length == facts.length do throw "a subjectset twice"
  pure {
    index := ← number (← field "case" index)
    limit := ← number (← field "limit" limit)
    set := ← subjectset (← field "set" set)
    subject := ← subject (← field "subject" asked)
    rules, facts
    got := ← got outcome }

/-- `differing` is what a subjectset gives when its reads ended differently and
`subjects`, which alone gives all its facts, was not one that succeeded. -/
def Case.store (c : Case) (differing : Status) : Store where
  rule n := (c.rules.lookup (n.object.ns, n.relation)).getD (.ok none)
  facts n :=
    match c.facts.lookup n with
    | none => .ok []
    | some f =>
      match if f.alike then f.written else if f.subjects == .ok then .ok else differing with
      | .ok => .ok f.facts
      | .failed => .failed
      | .bad => .bad

def Case.question (c : Case) : Question := ⟨c.set, c.subject, none⟩

def Case.run (c : Case) (St : Store) (limit : Nat) : EarlyStop.Outcome :=
  EarlyStop.evaluate St limit unbounded c.question revision

/-- What a run gave, in the form the Rust's outcome is read into. -/
def outcome (St : Store) (o : EarlyStop.Outcome) : Got :=
  match o.result with
  | .member _ => .member o.grounds
  | .notMember _ => .notMember
  | .error retry =>
    let failed := EarlyStop.failed St o.reads
    let bad := EarlyStop.bad St o.reads
    let limit := decide (o.stopped = some .limit)
    .error ⟨failed, bad, limit, retry, !failed && !bad && !limit⟩

/-- The same verdict, whatever the grounds, or an error with the same reasons. -/
def Got.same : Got → Got → Bool
  | .member _, .member _ => true
  | .notMember, .notMember => true
  | .error a, .error b => decide (a = b)
  | _, _ => false

def Got.has (test : Reasons → Bool) : Got → Bool
  | .error r => test r
  | _ => false

def Got.verdict : Got → Bool
  | .error _ => false
  | _ => true

def Reasons.show (r : Reasons) : String :=
  let names := [(r.failed, "a read failed"), (r.bad, "bad data"), (r.limit, "limit passed"),
    (r.contradictory, "contradictory"), (r.retry, "retry")]
  ", ".intercalate (names.filterMap fun (met, name) => if met then some name else none)

def Got.show : Got → String
  | .member _ => "member"
  | .notMember => "not member"
  | .error r => s!"error ({r.show})"

def require (holds : Bool) (why : Unit → String) : Parse Unit :=
  if holds then pure () else throw (why ())

/-- G3, by the reference evaluator's check of a set of grounds. Each ground must
also be a fact that a read which succeeded could return.

`derives` reads excluded sides negatively and `U` holds the upper bounds, so
passing with `U` for them implies passing with the upper bounds, which are then
not computed. -/
def Case.grounded (c : Case) (St : Store) (grounds : FactList) : Parse Unit := do
  let A := St.answers
  let (followed, limited) := Evaluator.search St unbounded c.question revision
  require (!limited) fun _ => "the grounds check passed its own limit"
  let U := Evaluator.table A followed
  require (!grounds.isEmpty) fun _ => "member with no grounds"
  let back := Evaluator.returned A followed
  for (n, s) in grounds do
    require (back.contains (n, s)) fun _ => "a ground that is not a counted fact the reads give"
    let some f := c.facts.lookup n | throw "a ground that is not stored"
    let asked := s == c.subject
    let isSet := s.asSet.isSome
    require (f.subjects == .ok || (asked && f.written == .ok) || (isSet && f.subjectsets == .ok))
      fun _ => "a ground that no successful read returns"
  require (Evaluator.derives A c.subject U U c.set grounds ||
      Evaluator.derives A c.subject U (Evaluator.uppers A c.subject U) c.set grounds)
    fun _ => "the grounds don't suffice"

def Case.exact (c : Case) : Parse Unit := do
  let St := c.store .failed
  let o := c.run St c.limit
  require (o.stopped != some .fuel) fun _ => "the Lean evaluator ran out of fuel"
  let lean := outcome St o
  require (lean.same c.got) fun _ => s!"Lean: {lean.show}, Rust: {c.got.show}"
  if let .member grounds := c.got then c.grounded St grounds

def Case.between (c : Case) : Parse Unit := do
  let read := c.store .ok
  let all := outcome read (c.run read unbounded)
  let unread := c.store .failed
  let none_ := outcome unread (c.run unread unbounded)
  let against := fun (what : String) (_ : Unit) =>
    s!"{what}. Rust: {c.got.show}, Lean with those facts read: {all.show}, with them failed: {none_.show}"
  match c.got with
  | .member grounds =>
    require (all matches .member _) (against "G6")
    c.grounded read grounds
  | .notMember => require (all matches .notMember) (against "G6")
  | .error r =>
    let statuses := c.facts.flatMap fun (_, f) => [f.written, f.subjectsets, f.subjects]
    require (!r.failed || statuses.contains .failed || c.rules.any (·.2.isFailed))
      (against "a failed read that no read could have given")
    require (!r.bad || statuses.contains .bad || c.rules.any (·.2.isBad))
      (against "bad data that no read could have given")
    require (r.retry == r.failed) (against "G14")
    require (r.contradictory == (!r.failed && !r.bad && !r.limit)) (against "the reasons")
    if r.contradictory then require (!all.verdict) (against "G9")
    if r.limit then
      require (c.limit + 1 < (Evaluator.search read unbounded c.question revision).1.length)
        (against "a limit that nothing is long enough to pass")
  if none_.verdict then
    require (c.got.same none_ || c.got.has (·.limit)) (against "G9")

def Case.alike (c : Case) : Bool := c.facts.all (·.2.alike)

def Case.compare (c : Case) : Parse Unit := if c.alike then c.exact else c.between

def Case.loops (c : Case) : Bool :=
  let A := (c.store .ok).answers
  let followed := (Evaluator.explore A c.set 64 []).1
  -- Drop, again and again, what leads to nothing left.
  !(Evaluator.iterate (fun left => left.filter fun n => (Evaluator.children A n).any left.contains)
    followed.length followed).isEmpty

/-- The relations a stored fact refers to whose rule and the revision it was
written at pass `test`. -/
def Case.referred (c : Case) (test : Option (Rewrite × Nat) → Nat → Bool) : List Subjectset :=
  let St := c.store .ok
  c.facts.flatMap fun (n, f) => f.facts.flatMap fun (s, written) =>
    (refersTo n s).filter fun r =>
      match St.rule r with
      | .ok live => test live written
      | _ => false

def Case.outcomeAtLimit (c : Case) : Got :=
  let St := c.store .failed
  outcome St (c.run St c.limit)

/-- A fact older than the relation of its name decides the case: the outcome is
another when every fact is written after every epoch. -/
def Case.decidedByAge (c : Case) : Bool :=
  !(c.referred fun live written => live.any (written < ·.2)).isEmpty &&
    let rewritten (f : Stored) := { f with facts := f.facts.map fun (s, _) => (s, revision) }
    let later := { c with facts := c.facts.map fun (n, f) => (n, rewritten f) }
    !c.outcomeAtLimit.same later.outcomeAtLimit

/-- A retired relation decides the case: the outcome is another when each that
a fact refers to is live, as `this`, from the start. -/
def Case.decidedByRetirement (c : Case) : Bool :=
  let retired := c.referred fun live _ => live.isNone
  !retired.isEmpty &&
    let back := retired.map fun r =>
      ((r.object.ns, r.relation), Read.ok (some (Rewrite.this, 0)))
    !c.outcomeAtLimit.same (Case.outcomeAtLimit { c with rules := back ++ c.rules })

/-- Reads ending differently decide the case: the Rust has a verdict where the
run with them failed has none. -/
def Case.decidedBySplit (c : Case) : Bool :=
  !c.alike && c.got.verdict &&
    let St := c.store .failed
    !(outcome St (c.run St unbounded)).verdict

inductive Operator where
  | this
  | computed
  | via
  | union
  | inter
  | excl
  deriving DecidableEq

def operators : Rewrite → List Operator
  | .this => [.this]
  | .computed _ => [.computed]
  | .via _ _ => [.via]
  | .union a b => .union :: (operators a ++ operators b)
  | .inter a b => .inter :: (operators a ++ operators b)
  | .excl a b => .excl :: (operators a ++ operators b)

def Case.uses (operator : Operator) (c : Case) : Bool :=
  c.rules.any fun (_, read) =>
    match read with
    | .ok (some (e, _)) => (operators e).contains operator
    | _ => false

def kinds : List (String × (Case → Bool)) :=
  [ ("member", fun c => c.got matches .member _),
    ("not member", fun c => c.got matches .notMember),
    ("error: a read failed", fun c => c.got.has (·.failed)),
    ("error: bad data", fun c => c.got.has (·.bad)),
    ("error: limit passed", fun c => c.got.has (·.limit)),
    ("error: contradictory", fun c => c.got.has (·.contradictory)),
    ("loops", Case.loops),
    ("decided by a retired relation", Case.decidedByRetirement),
    ("decided by a fact older than the relation of its name", Case.decidedByAge),
    ("decided by a subjectset's reads ending differently", Case.decidedBySplit),
    ("operator: this", Case.uses .this),
    ("operator: computed", Case.uses .computed),
    ("operator: fact to subjectset", Case.uses .via),
    ("operator: union", Case.uses .union),
    ("operator: intersection", Case.uses .inter),
    ("operator: exclusion", Case.uses .excl) ]

partial def showRewrite : Rewrite → String
  | .this => "this"
  | .computed q => s!"#{q}"
  | .via t q => s!"({t}, {q})"
  | .union a b => s!"({showRewrite a} | {showRewrite b})"
  | .inter a b => s!"({showRewrite a} & {showRewrite b})"
  | .excl a b => s!"({showRewrite a} ! {showRewrite b})"

def showSet (n : Subjectset) : String := s!"{n.object.ns}:{n.object.id}#{n.relation}"

def showSubject : Subject → String
  | .identity name => s!"@{name}"
  | .set n => showSet n
  | .resource o => s!"{o.ns}:{o.id}#..."

def showStatus : Status → String
  | .ok => "ok"
  | .failed => "failed"
  | .bad => "bad data"

def Case.show (c : Case) : String :=
  let rules := c.rules.map fun ((ns, name), read) =>
    let what := match read with
      | .ok (some (e, epoch)) => s!"epoch {epoch}: {showRewrite e}"
      | .ok none => "no live relation"
      | .failed => "read failed"
      | .bad => "bad data"
    s!"    {ns}#{name}  {what}"
  let facts := c.facts.map fun (n, f) =>
    let listed := ", ".intercalate (f.facts.map fun (s, w) => s!"{showSubject s} at {w}")
    let reads := if f.alike then showStatus f.written
      else s!"written {showStatus f.written}, subjectsets {showStatus f.subjectsets}, subjects {showStatus f.subjects}"
    s!"    {showSet n}  [{reads}]  {listed}"
  let grounds := match c.got with
    | .member g => "\n  grounds: " ++ ", ".intercalate (g.map fun (n, s) => s!"{showSet n}@{showSubject s}")
    | _ => ""
  s!"  is {showSubject c.subject} a member of {showSet c.set}? limit {c.limit}\n" ++
    "  relations (one not listed is not live):\n" ++ "\n".intercalate rules ++
    "\n  facts:\n" ++ "\n".intercalate facts ++ grounds

structure Tally where
  compared : Nat := 0
  counts : List Nat := kinds.map fun _ => 0
  disagreements : Nat := 0
  shortest : Option (String × Case × String) := none

def Tally.add (t : Tally) (line : String) (c : Case) : Tally :=
  let t := { t with
    compared := t.compared + 1
    counts := t.counts.zipWith (fun n (_, is) => if is c then n + 1 else n) kinds }
  match c.compare with
  | .ok () => t
  | .error why =>
    let shorter := t.shortest.all fun (other, _) => line.length < other.length
    { t with
      disagreements := t.disagreements + 1
      shortest := if shorter then some (line, c, why) else t.shortest }

partial def read (file : IO.FS.Handle) (number : Nat) (t : Tally) : IO Tally := do
  let text ← file.getLine
  if text.isEmpty then return t
  let [line, ""] := text.splitOn "\n" | throw (.userError s!"line {number}: cut short")
  match parse line with
  | .error why => throw (.userError s!"line {number}: {why}\n{line}")
  | .ok c => read file (number + 1) (t.add line c)

/-- Compares every case of `path`, which must hold `count`. Every kind of case
must also turn up in at least `count / 1000` of them. -/
def run (path : String) (count : Nat) : IO UInt32 := do
  if count == 0 then throw (.userError "nothing to compare")
  let t ← read (← IO.FS.Handle.mk path .read) 1 {}
  if t.compared != count then
    throw (.userError s!"compared {t.compared} cases, told {count}")
  if let some (line, c, why) := t.shortest then
    IO.println s!"{t.disagreements} of {t.compared} cases disagree. The shortest:\n\ncase {c.index}: {why}\n{c.show}\n\n{line}\n"
    IO.println "To replay it, save that line to a file and run, in proofs/:"
    IO.println "  lake exe compare <file> 1"
    return 1
  IO.println s!"{t.compared} cases agree."
  let mut missing := 0
  for (name, _) in kinds, n in t.counts do
    IO.println s!"  {n}  {name}"
    if n < count / 1000 then missing := missing + 1
  if missing != 0 then
    IO.println s!"{missing} kinds of case are in fewer than one case in a thousand"
    return 1
  return 0

end Compare

def main : List String → IO UInt32
  | [path, count] => do
    Compare.run path (← IO.ofExcept (Compare.number count))
  | _ => do
    IO.eprintln "usage: compare <file> <count>"
    return 2
