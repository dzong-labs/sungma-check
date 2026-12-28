# Proofs

A Lean 4 model of the closure Check answers about and of the snapshot at a revision, the statements of its main guarantees, a reference evaluator proved to meet them, the piece around the evaluator, and edge cases from [the assume-guarantee note](../docs/check-assume-guarantee.md) as checked theorems. Nothing here is about the Rust code.

| File | Holds |
|------|-------|
| `Model.lean` | A snapshot at one revision (`rule` and `facts`), the six rewrites, `Holds X n e s` (the meaning of a rewrite when each excluded side of a `!` is read from the guess `X`), Γ, the two bounds, in, out and contradictory, and the document's table as `Solves`. |
| `Closure.lean` | Γ is antitone, and in implies the upper bound. When a subject is contradictory nowhere, `In` satisfies the table for that subject. With no `!`, nobody is contradictory and `In` is inside every solution of the table. In a stratified snapshot nobody is contradictory. The document's iteration stays outside the bounds, and where it stops it has reached them. |
| `Reads.lean` | What a check's reads gave, with an answer unknown after a failed read or bad data, the snapshots that complete it, and the two bounds that count an unknown answer as nobody below and everybody above. What they decide in is in, and what they decide out is out, in every completion. With nothing unknown the bounds are `lower` and `upper`, and they decide exactly the subjects that aren't contradictory. |
| `Finite.lean` | With the facts and the relation names that have a rule listed, the document's iteration reaches both bounds within a computed number of rounds, the subjectsets reached from one are in a list, and a walk that repeats none is shorter than it. |
| `FiniteCases.lean` | The document's rules, with any finite facts, can be listed that way. |
| `Grounds.lean` | The grounds of G3: facts that count, and alone put a subject in a closure when excluded sides are read from all of the snapshot's upper bounds. A subject is in exactly when it has grounds, which are never empty. A subject the reads decide in has grounds among the facts they returned, good in every completion. G3 over calls, in `Guarantees.lean`, asks for both: returned facts that are grounds in every completion, what the check read included. They needn't be the fewest. |
| `Evaluator.lean` | The reference evaluator, `evaluate`, and its proofs. It takes a question, the latest revision, a limit and a `Store`, which says what each read gives: a value, a failure or bad data. Its calls meet all seven guarantees, over every store (`meets`). |
| `Guarantees.lean` | Calls, and G1, G2, G3, G4, G6, G9 and G14, the guarantees modelled. From those follow G5, G8 and what gets an error: a contradictory subject, a token ahead of the latest revision, a passed limit, an unrecorded event, a subject that is in when no returned facts are grounds in every completion, and one that is contradictory in one completion, or in under one and out under another. `can_be_met` gives calls that meet all seven for any question, latest revision, reads and failures, so the seven aren't vacuous and don't conflict. |
| `Cases.lean` | E2, E3, E4, E5, E7, E8, E10, E12, E14, E15, E16 and E26, mostly with the document's rules and facts, and unnumbered cases for `&`, a part of an excluded subjectset, and a `parent` fact its own rewrite excludes. |
| `GroundsCases.lean` | E6. |
| `EvaluatorCases.lean` | The evaluator run on E2, E3, E12, E15, E16, E23, E24, E25, E26, E35, E36 and E38, each result checked by `decide`. |
| `ReadsCases.lean` | E20, E23, E24, E25, E27, E35, E36 and E38, and that the reads don't decide alice under E15's facts. |
| `Service.lean` | The piece around the evaluator: the endpoint, which asks who may ask and then evaluates, the event, and runs of one process that records before it returns. G10, G12, what the events say (G14), and that each returned result is one of the evaluator's calls. |
| `ServiceCases.lean` | E9, E15, E20, E21, E27, E28 and E31, with runs that return a verdict, fail to record and stop in between. |
| `Timeline.lean` | Writes of namespace versions, with the epochs they record, and of facts over revisions, and the snapshot at `R` derived from them. A check counts a fact by the epoch test on the versions it read, and over the stored writes, under P1, that is "every relation it refers to was live from its write to `R`". Writes after `R` don't change the snapshot. At most one writing of a fact counts. G13, also for what a check read, and G8. |
| `TimelineCases.lean` | E17, E18, E19, E22, E29, E30, E32, E33, E34, E37 and E39, each on a history that meets `Accepted`, a counterexample to testing only the subjectset's relation, a check that counts a fact for an earlier relation, and E37 without the clause of `Timeline.Reads` on versions. |

## The definition and the document's iteration

The document guesses that every excluded side is empty, takes upper bounds under that guess, lower bounds under those, and so on until neither changes. Γ is one such step: it takes a guess to the sets that result, excluded sides included. It is antitone, so Γ∘Γ is monotone and has a least fixpoint. `lower` is that fixpoint, defined as the meet of the pre-fixpoints, and `upper` is Γ of it. `gamma_upper` shows Γ of `upper` is `lower` again.

`lowerStep k` is the iteration after `k` rounds. `lowerStep_le_lower` and `upper_le_gamma_lowerStep` show that each round's lower bounds are inside `lower` and its upper bounds contain `upper`, and `lowerStep_fixed` that a round that changes nothing has reached both.

`Finite.lean` shows that the iteration does stop, given a `Listing`: a list that covers the facts, and one that covers the relation names of the subjectsets with a rule. `lowerStep_settles` says that from round `fuel` on, `lowerStep` is `lower` and Γ of it is `upper`, on every subjectset's rule and its parts, for every subject at once. `answers_at_fuel` says the same of one question, as `In` and `Upper`. Only the guesses at the excluded sides of rules, at resources some fact is about, matter, and `fuel` is one more than the length of a list that covers them. An evaluator needn't count to it: `bounds_of_stable` says that once a round adds the subject to none of the listed sides, both bounds are reached for that subject.

A guess also has a value at every rewrite that no rule holds, and over all of those the iteration never stops: ever deeper exclusions take ever more rounds (`lowerStep_never_stops`). So the hypothesis of `lowerStep_fixed` never holds once a fact counts, and an evaluator has to stop on the rules and their parts, as `bounds_of_stable` does.

## The reference evaluator

`evaluate` is there to be compared with, so it favours being plainly the note's model over speed. It follows the subjectsets the question's leads to, one at a time and never one twice, up to the limit. Then it takes the note's bounds over their rules and the parts of those rules, guessing the excluded sides from the last bound until nothing changes, with an unknown answer as nobody below and everybody above. A subject in the lower bound gets member, one outside the upper bound not member, and any other an error.

The limit counts the subjectsets followed. Those read only for their facts, as `parent` is by `(parent, viewer)`, don't count. Once the limit is passed the evaluator gives an error, even if what it has read would decide the subject. The note allows that, and another evaluator may answer, so compare verdicts under a limit large enough never to be passed. It cites the returned facts that count, less each one, taken in turn, that `derives` passes without. Another evaluator's grounds needn't match them: `derives` checks a set, and `grounds_of_derives` says what passing means.

Beyond `meets`:

- `verdicts_from_reads_made`: the grounds of a member verdict are facts the reads it made returned, and either verdict holds whatever any other read would have returned (G3, G6).
- `only_reads_made`: a store that gives the same to each read made has the same outcome, whatever it gives to any other. So the reads the evaluator reports, which `failedRead`, `badData` and the retry flag come from, are all that its outcome rests on.
- `reads_bounded`: at most `limit` subjectsets are followed, none twice, and each costs at most a read of its rule and one of its facts, and as many again for each `(t, q)` in its rule (G7).
- `limited_only_when_passed`: the limit is passed only when what has to be followed is larger than it.
- `limit_never_passed`: with finitely many facts and relations, a limit of the length of `Finite.lean`'s reachable list is never passed, so G9 isn't met by always claiming the limit.
- `no_rule_is_not_member`: a name with no rule gets not member (G11). A store says the same of a retired name and of one that never existed, and `Result` has nowhere to put grounds or a reason.

## The piece around the evaluator

A request is a question and who asks it. It finds a `Moment`: the latest revision, a `Store`, which gives the reads at that revision, and the names Sungma has a record of. The endpoint evaluates "may they ask" with the evaluator from that store, and the question only on a member verdict. A refusal is not a result and carries nothing, so it is the same after not member and after an error.

A run lists what one process did, in order, each action enabled by those before it: an event is sent with the next number, it is acknowledged or given up on, and then the result goes to the caller. Requests may interleave, and a run may end after any action. An event is numbered when it is sent, so a later number can be acknowledged before an earlier one, and a gap can close later. A request has no identity but its event's number, so a run doesn't tell one request both refused and answered from two alike, only one of them refused. What is returned under a number does come from one event, and so from one moment, and a refused request's event leads to no result.

- `recorded_before_returned`, `verdict_has_an_event`: a result is returned only after its own event was acknowledged, agreeing with it, or after recording failed, and then it is an error that says to retry (G10, G6, G14).
- `Run.numbered`, `number_names_one_event`, `gap_is_unrecorded`: numbers count the sent events from zero, and where the event store lacks one, recording was given up on or hadn't ended (G10). `gap_is_unrecorded` and `verdict_event_kept` take A4 as `Durable`.
- `serve_eq_some`, `one_snapshot`, `not_in_is_refused`, `settled_serve`: the question is evaluated only after member for "may they ask", a caller who is out or contradictory is refused, and the right and the verdict hold in one snapshot, which at a settled revision is the one of the stored writes (G12).
- `returned_is_a_call`: each result a run returns is that of one of the evaluator's calls, about any snapshot that completes the reads made, with `recorded` true exactly when this request's event was acknowledged, so `meets` applies (G1–G4, G6, G9, G14). That event cites the call's grounds.
- `retry_by_reasons`, `contradictory_reason`: when the evaluator gives an error, the event holds what its retry flag came from, and says `contradictory` only of a subject that is (G14).

G11 holds mostly by construction: a `Reply` is a refusal or a `Result`, and `serve` isn't given the record of names (`reply_ignores_names`). `e9_no_live_relation` has a name never recorded and a retired one get the same reply and different events. A member verdict still shows that the name has a live rule, and an error that says not to retry shows that or bad data (`e15_error_shows_a_rule`).

## Assumed

- `may`, the subjectset that holds those who may ask about a question, is a parameter. The note names it: `sungma.relation:N/r#reader`, for a question about `N:o#r`. That question carries no token and uses the same limit, and it makes no event, which the note leaves open.
- A run may record a refused request or not. The note asks for more: each one has an event (G10).
- An error's reasons are every cause there was: a failed read, bad data, a token ahead and a passed limit, and `contradictory` only when there was none of those. A failed read or bad data is held even when the rest of what was read settled that part, so it needn't be what prevented the verdict.
- The record of names is given, and looking one up doesn't fail. The note leaves open what happens when one does. A read of the latest revision doesn't fail either, so every event has a revision. The note has Check give an error that says to retry when it does (G4), and that isn't modelled.
- Event ids are fresh by the definition of a run, and a process's numbers come from one counter. Restarting makes another process.
- `reads`, on a call, is what the check's reads returned and, for those that failed or were skipped, would have returned, as one snapshot. G1 and G2 are about it. `got` is the same with an answer left unknown where a read failed or returned bad data, so `reads` completes it. `S R` is the snapshot of all the stored writes up to `R`, the note's view at `R`, and `settled_verdict` and G5 take `reads = S R` as given. `Timeline.lean` models which writes it holds, apart from calls; `settled_serve` uses it for the endpoint. In `Meets`, nothing ties `reads` to a store. The evaluator's calls take any `reads` that agrees with what its own reads returned.
- An unknown answer is a subjectset's whole rule or all its facts. One can be known while the other isn't.
- `Timeline.snapshot` derives that snapshot from writes. `Timeline.Reads` asks less than the note's A1, which has a check see every stored write up to `R`. Here the writes a check saw are stored ones, hold every acknowledged write up to `R`, and, for each relation an acknowledged fact refers to, hold a version from which that relation stayed live until the fact was written. The version Write checked the fact against is one (`checked_version_holds`). A settled `R` is one where the check saw every stored write up to it, so under A1 every `R` a check reads at is settled, and what is proved of `Timeline.Reads` holds. E33 and E39 show what a check could answer without A1. That every revision closes in the end (P7) isn't modelled. A write is seen whole or not at all.
- `Accepted` holds what [Write and the store](https://github.com/dzong-labs/sungma-write/blob/main/docs/write-assume-guarantee.md) owe on stored writes: each recorded epoch is where the relation's unbroken run starts (P1), one revision has at most one version of a namespace and doesn't both write and retire a fact (P4), and what a fact refers to was live when it was written (P3). Two of these ask more than the note does. The note lets two writes at one revision add and retire the same fact, and the retirement then holds. It also lets a relation be retired between the version a fact was judged by and the fact's own revision, and such a fact never counts. What rests on `Accepted` isn't proved for those histories. `checked_version_holds` shows when what a fact refers to is live at its revision: when every version up to that revision was stored before the fact was judged. Valid rewrites, the rest of P1, aren't needed. Names are the model's own, so P2 doesn't arise.
- A write that adds a fact ends any earlier span of it.
- The evaluator takes a `Store` as given: that it answers the same however often a subjectset is read, and all at one revision, is A1. A list of facts is finite, so a read that succeeds returns finitely many. `call` takes `recorded` as given; `returned_is_a_call` takes it from the run.
- `facts` stands for the facts whose span covers the revision and that refer only to live relations. It may be infinite in the model. Only `Finite.lean` needs it finite. It takes a `Listing` for that, which also needs finitely many relation names with a rule: finitely many facts aren't enough, since a chain of computed relations could go on forever.
- `grounds`, on a call, is what its event cites. G3 asks that they be facts `got` knows, so none comes from an answer it leaves unknown, and that they be grounds in every completion of `got`, `reads` included. As in G6, that takes in completions Write would refuse. `got` counts a skipped read as known, so in `Meets` a fact only a skipped read would have given passes, though the note's G3 wants one a read returned. `verdicts_from_reads_made` shows the evaluator cites none such. `returned_is_a_call` has the recorded event cite them. Nothing is asked of `grounds` without a member verdict.
- `latest`, on a call and on a `Moment`, is the latest revision the store reported when the check started. It is given, so whether it covers what was acknowledged (A5) is not modelled. Every verdict is at it. The note's G4 also lets a check with a floor be at an older one, by no more than `Δ`, so the proofs are about a stricter Check.
- Who the caller and the subject are is given. How tokens show it (G15, G16) isn't modelled.
- `failedRead`, `badData`, `limited` and `recorded`, on a call, are given. With neither a failed read nor bad data, no answer is unknown. `limited` says a limit was passed before a verdict. The evaluator takes the first three from the reads it made. What a limit should count is an open question of the note.
- G6 ranges over every snapshot that completes `got`, including ones Write would refuse, so it may forbid a verdict that Write's guarantees would settle.

## Not covered

- G13 for reads that miss versions, which A1 rules out. `retired_fact_not_read` gives it once the reads saw any version of the namespace stamped from the retirement through `R`. An orphaned fact can still count in one case: the reads missed every such version, the retiring one and any later one, and so read an older version that records an epoch at or before the revision the fact was written at (`e39_missed_both_versions`). `Timeline.Reads` allows that only while all of those versions are unacknowledged and no acknowledged fact up to `R` was checked against one, and never once `R` is settled. Nor is a fact kept from counting for an earlier relation of the same name: a check that sees an unacknowledged fact, but misses the unacknowledged versions that retired the relation and introduced the one the fact refers to, counts it for the retired one (`counts_for_an_earlier_relation`). Once the fact is acknowledged, `Timeline.Reads` has a check at its revision or later see a version that declares the later relation, and the facts of the retired one no longer count (`retired_before_acknowledged_fact`).
- That a real `Store` gives what `Timeline.snapshot` holds (A1). `settled_serve` takes it as given, and `store_agrees` shows it only for E31's stores. `returned_is_a_call` holds for any `reads` that completes the reads made, and doesn't say that the stored writes' snapshot is one.
- Restoring a retired namespace or relation.
- A question refused for its grammar or length, what a refused request's event holds, and G13 for the right to ask beyond what `facts` gives (`right_is_not_passed_on` is one case).
- That timing or the number of reads tells the caller nothing, which the note doesn't ask.
- Liveness: that a request is ever answered, and G7 for the process.
- Ending (G7) with reads that take time. The evaluator is a total function making a bounded number of reads, so with A3 it ends, but A3 isn't modelled.
- The edge cases not listed above.
- In `Meets` itself, that only the reads that failed are left unknown, and that calls ever report success. Both are free fields of a call there. The evaluator's proofs close this for its own calls.
- The Rust code, and Kani checks that tie it to a model.

## Build

Install [elan](https://github.com/leanprover/elan), which installs the Lean version `lean-toolchain` names, then:

```sh
cd proofs
lake build --wfail
```

`--wfail` turns warnings into errors, so a `sorry` fails the build. CI also fails when `SungmaCheck.lean` doesn't import a file, since the axiom audit sees only what it imports, then audits each declaration's axioms and fails on any beyond `propext`, `Classical.choice` and `Quot.sound`.
