# Proofs

A Lean 4 model of the closure Check answers about, the statements of its main guarantees, and edge cases from [the assume-guarantee note](../docs/assume-guarantee.md) as checked theorems. There is no evaluator yet, neither in Rust nor here: these proofs are about the definitions, not about code.

| File | Holds |
|------|-------|
| `Model.lean` | A snapshot at one revision (`rule` and `facts`), the six rewrites, `Holds X n e s` (the meaning of a rewrite when each excluded side of a `!` is read from the guess `X`), Γ, the two bounds, in, out and contradictory, and the document's table as `Solves`. |
| `Closure.lean` | Γ is antitone, and in implies the upper bound. When a subject is contradictory nowhere, `In` satisfies the table for that subject. With no `!`, nobody is contradictory and `In` is inside every solution of the table. In a stratified snapshot nobody is contradictory. The document's iteration stays outside the bounds, and where it stops it has reached them. |
| `Finite.lean` | With the facts and the relation names that have a rule listed, the document's iteration reaches both bounds within a computed number of rounds, the subjectsets reached from one are in a list, and a walk that repeats none is shorter than it. |
| `FiniteCases.lean` | The document's rules, with any finite facts, can be listed that way. |
| `Guarantees.lean` | Calls, and G1, G2, G4 and G9, the guarantees modelled so far. From those: a contradictory subject gets an error, so does a token ahead of the latest revision, and G5 and G8. `can_be_met` gives calls that meet all four and, at any latest revision and whatever the check read, give a verdict on every question whose subject isn't contradictory when nothing fails and the token isn't ahead, so they aren't vacuous or in conflict. |
| `Cases.lean` | E2, E3, E4, E5, E7, E8, E10, E12, E14, E15, E16 and E26, mostly with the document's rules and facts, and unnumbered cases for `&`, a part of an excluded subjectset, and a `parent` fact its own rewrite excludes. |

## The definition and the document's iteration

The document guesses that every excluded side is empty, takes upper bounds under that guess, lower bounds under those, and so on until neither changes. Γ is one such step: it takes a guess to the sets that result, excluded sides included. It is antitone, so Γ∘Γ is monotone and has a least fixpoint. `lower` is that fixpoint, defined as the meet of the pre-fixpoints, and `upper` is Γ of it. `gamma_upper` shows Γ of `upper` is `lower` again.

`lowerStep k` is the iteration after `k` rounds. `lowerStep_le_lower` and `upper_le_gamma_lowerStep` show that each round's lower bounds are inside `lower` and its upper bounds contain `upper`, and `lowerStep_fixed` that a round that changes nothing has reached both.

`Finite.lean` shows that the iteration does stop, given a `Listing`: a list that covers the facts, and one that covers the relation names of the subjectsets with a rule. `lowerStep_settles` says that from round `fuel` on, `lowerStep` is `lower` and Γ of it is `upper`, on every subjectset's rule and its parts, for every subject at once. `answers_at_fuel` says the same of one question, as `In` and `Upper`. Only the guesses at the excluded sides of rules, at resources some fact is about, matter, and `fuel` is one more than the length of a list that covers them. An evaluator needn't count to it: `bounds_of_stable` says that once a round adds the subject to none of the listed sides, both bounds are reached for that subject.

A guess also has a value at every rewrite that no rule holds, and over all of those the iteration never stops: ever deeper exclusions take ever more rounds (`lowerStep_never_stops`). So the hypothesis of `lowerStep_fixed` never holds once a fact counts, and an evaluator has to stop on the rules and their parts, as `bounds_of_stable` does.

## Assumed

- `reads`, on a call, is what the check's reads returned, as one snapshot. G1 and G2 are about it. `S R` is the snapshot at `R` once `R` is settled, and `settled_verdict` and G5 take `reads = S R` as given. That a revision settles (A2), and that `reads` holds every acknowledged write (A1, P5), aren't modelled. Nor is what a failed or skipped read would have returned: `reads` is taken to hold it, and nothing ties `reads` to a store.
- `facts` stands for the facts whose span covers the revision and that refer only to live relations. It may be infinite in the model. Only `Finite.lean` needs it finite. It takes a `Listing` for that, which also needs finitely many relation names with a rule: finitely many facts aren't enough, since a chain of computed relations could go on forever.
- `latest`, on a call, is the latest revision the store reported when the check started. It is given, so whether it catches up (A5) is not modelled.
- `clear`, on a call, stands for "nothing failed": no read fails, Check detects no bad data, it passes no limit, and the event is recorded. G9 here covers only that case. The note's G9 also requires a verdict when a failed read doesn't matter.

## Not covered

- Spans, retirement and mixed snapshots (E17 to E19, E22, E29, E30 and E32 to E34), and so G13 and the part of G8 about which facts hold after a write. G8 here says only that the verdict is at a revision from the write's on, and true of what the check read.
- Grounds (G3), errors after failed reads or limits (G6), verdicts despite failed reads (the rest of G9), when an error says to retry (G14), events (G10), what the caller learns (G11) and who may ask (G12, E31).
- Ending (G7) beyond what `Finite.lean` proves. There is no check to show ending: nothing here models reads that end (A3) or a walk that follows no subjectset twice and gives a verdict.
- The edge cases not listed above.
- That calls ever report success. `clear` is a free field, so `Meets` doesn't rule out calls that always claim a failure, or an empty set of calls. `can_be_met` shows only that better calls exist.
- The Rust code, and Kani checks that tie it to a model.

## Build

Install [elan](https://github.com/leanprover/elan), which installs the Lean version `lean-toolchain` names, then:

```sh
cd proofs
lake build --wfail
```

`--wfail` turns warnings into errors, so a `sorry` fails the build. CI also fails when `SungmaCheck.lean` doesn't import a file, since the axiom audit sees only what it imports, then audits each declaration's axioms and fails on any beyond `propext`, `Classical.choice` and `Quot.sound`.
