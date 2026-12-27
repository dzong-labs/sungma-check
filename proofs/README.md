# Proofs

A Lean 4 model of the closure Check answers about, the statements of its main guarantees, and edge cases from [the assume-guarantee note](../docs/assume-guarantee.md) as checked theorems. There is no evaluator yet, neither in Rust nor here: these proofs are about the definitions, not about code.

| File | Holds |
|------|-------|
| `Model.lean` | A snapshot at one revision (`rule` and `facts`), the six rewrites, `Holds X n e s` (the meaning of a rewrite when each excluded side of a `!` is read from the guess `X`), Γ, the two bounds, in, out and contradictory, and the document's table as `Solves`. |
| `Closure.lean` | Γ is antitone, and in implies the upper bound. When a subject is contradictory nowhere, `In` satisfies the table for that subject. With no `!`, nobody is contradictory and `In` is inside every solution of the table. In a stratified snapshot nobody is contradictory. The document's iteration stays outside the bounds, and where it stops it has reached them. |
| `Reads.lean` | What a check's reads gave, with an answer unknown after a failed read or bad data, the snapshots that complete it, and the two bounds that count an unknown answer as nobody below and everybody above. What they decide in is in, and what they decide out is out, in every completion. With nothing unknown the bounds are `lower` and `upper`, and they decide exactly the subjects that aren't contradictory. |
| `Finite.lean` | With the facts and the relation names that have a rule listed, the document's iteration reaches both bounds within a computed number of rounds, the subjectsets reached from one are in a list, and a walk that repeats none is shorter than it. |
| `FiniteCases.lean` | The document's rules, with any finite facts, can be listed that way. |
| `Grounds.lean` | The grounds of G3: facts that count, and alone put a subject in a closure when excluded sides are read from all of the snapshot's upper bounds. A subject is in exactly when it has grounds, which are never empty. A subject the reads decide in has grounds among the facts they returned, good in every completion. G3 over calls, in `Guarantees.lean`, asks for both: returned facts that are grounds in every completion, what the check read included. They needn't be the fewest. |
| `Guarantees.lean` | Calls, and G1, G2, G3, G4, G6, G9 and G14, the guarantees modelled so far. From those follow G5, G8 and what gets an error: a contradictory subject, a token ahead of the latest revision, a passed limit, an unrecorded event, a subject that is in when no returned facts are grounds in every completion, and one that is contradictory in one completion, or in under one and out under another. `can_be_met` gives calls that meet all seven for any question, latest revision, reads and failures, so the seven aren't vacuous and don't conflict. |
| `Cases.lean` | E2, E3, E4, E5, E7, E8, E10, E12, E14, E15, E16 and E26, mostly with the document's rules and facts, and unnumbered cases for `&`, a part of an excluded subjectset, and a `parent` fact its own rewrite excludes. |
| `GroundsCases.lean` | E6. |
| `ReadsCases.lean` | E20, E23, E24, E25, E27, E35, E36 and E38, and that the reads don't decide alice under E15's facts. |

## The definition and the document's iteration

The document guesses that every excluded side is empty, takes upper bounds under that guess, lower bounds under those, and so on until neither changes. Γ is one such step: it takes a guess to the sets that result, excluded sides included. It is antitone, so Γ∘Γ is monotone and has a least fixpoint. `lower` is that fixpoint, defined as the meet of the pre-fixpoints, and `upper` is Γ of it. `gamma_upper` shows Γ of `upper` is `lower` again.

`lowerStep k` is the iteration after `k` rounds. `lowerStep_le_lower` and `upper_le_gamma_lowerStep` show that each round's lower bounds are inside `lower` and its upper bounds contain `upper`, and `lowerStep_fixed` that a round that changes nothing has reached both.

`Finite.lean` shows that the iteration does stop, given a `Listing`: a list that covers the facts, and one that covers the relation names of the subjectsets with a rule. `lowerStep_settles` says that from round `fuel` on, `lowerStep` is `lower` and Γ of it is `upper`, on every subjectset's rule and its parts, for every subject at once. `answers_at_fuel` says the same of one question, as `In` and `Upper`. Only the guesses at the excluded sides of rules, at resources some fact is about, matter, and `fuel` is one more than the length of a list that covers them. An evaluator needn't count to it: `bounds_of_stable` says that once a round adds the subject to none of the listed sides, both bounds are reached for that subject.

A guess also has a value at every rewrite that no rule holds, and over all of those the iteration never stops: ever deeper exclusions take ever more rounds (`lowerStep_never_stops`). So the hypothesis of `lowerStep_fixed` never holds once a fact counts, and an evaluator has to stop on the rules and their parts, as `bounds_of_stable` does.

## Assumed

- `reads`, on a call, is what the check's reads returned and, for those that failed or were skipped, would have returned, as one snapshot. G1 and G2 are about it. `got` is the same with an answer left unknown where a read failed or returned bad data, so `reads` completes it. `S R` is the snapshot at `R` once `R` is settled, and `settled_verdict` and G5 take `reads = S R` as given. That a revision settles (A2), and that `reads` holds every acknowledged write (A1, P5), aren't modelled. Nothing ties `reads` to a store.
- An unknown answer is a subjectset's whole rule or all its facts. One can be known while the other isn't.
- `facts` stands for the facts whose span covers the revision and that refer only to live relations. It may be infinite in the model. Only `Finite.lean` needs it finite. It takes a `Listing` for that, which also needs finitely many relation names with a rule: finitely many facts aren't enough, since a chain of computed relations could go on forever.
- `grounds`, on a call, is what its event cites. G3 asks that they be facts `got` knows, so none comes from an answer it leaves unknown, and that they be grounds in every completion of `got`, `reads` included. As in G6, that takes in completions Write would refuse. `got` counts a skipped read as known, so a fact only a skipped read would have given passes, though the note's G3 wants one a read returned. No events are modelled, so nothing says the cited grounds are recorded. Nothing is asked of `grounds` without a member verdict.
- `latest`, on a call, is the latest revision the store reported when the check started. It is given, so whether it catches up (A5) is not modelled.
- `failedRead`, `badData`, `limited` and `recorded`, on a call, are given. With neither a failed read nor bad data, no answer is unknown. `limited` says a limit was passed before a verdict: what a limit counts, and the order of evaluation, aren't modelled.
- G6 ranges over every snapshot that completes `got`, including ones Write would refuse, so it may forbid a verdict that the preconditions would settle.

## Not covered

- Spans, retirement and mixed snapshots (E17 to E19, E22, E29, E30 and E32 to E34), and so G13 and the part of G8 about which facts hold after a write. G8 here says only that the verdict is at a revision from the write's on, and true of what the check read.
- Events (G10), what the caller learns (G11) and who may ask (G12, E31).
- Ending (G7) beyond what `Finite.lean` proves. There is no check to show ending: nothing here models reads that end (A3) or a walk that follows no subjectset twice and gives a verdict.
- The edge cases not listed above.
- That only the reads that failed are left unknown. `got` is given too, so after one failed read a call may leave every answer unknown and give an error, even where the note's G9 owes a verdict (E23). Nor that every read that failed or returned bad data is left unknown: `got` may give what a failed read would have returned, and then G6 allows a verdict that hangs on it and G3 lets it be cited, as in E24, E36 and E38, whose theorems take `got` as given. An evaluator's proof has to take `got` from what its reads returned.
- That calls ever report success. The failures are free fields, so `Meets` doesn't rule out calls that always claim one, or an empty set of calls. `can_be_met` shows only that better calls exist.
- The Rust code, and Kani checks that tie it to a model.

## Build

Install [elan](https://github.com/leanprover/elan), which installs the Lean version `lean-toolchain` names, then:

```sh
cd proofs
lake build --wfail
```

`--wfail` turns warnings into errors, so a `sorry` fails the build. CI also fails when `SungmaCheck.lean` doesn't import a file, since the axiom audit sees only what it imports, then audits each declaration's axioms and fails on any beyond `propext`, `Classical.choice` and `Quot.sound`.
