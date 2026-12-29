# Proofs

A Lean 4 model of the closure Check answers about, of the snapshot at a revision and of how Check chooses it, the statements of its main guarantees, a reference evaluator proved to meet them, another that stops early, proved to meet them too, the piece around the evaluator, and edge cases from [the assume-guarantee note](../docs/check-assume-guarantee.md) as checked theorems. Nothing proved here is about the Rust code, which is [compared](#the-rust-evaluator-against-it) with the evaluator that stops early.

| File | Holds |
|------|-------|
| `Model.lean` | A snapshot at one revision (`rule` and `facts`), the six rewrites, `Holds X n e s` (the meaning of a rewrite when each excluded side of a `!` is read from the guess `X`), Γ, the two bounds, in, out and contradictory, and the document's table as `Solves`. |
| `Closure.lean` | Γ is antitone, and in implies the upper bound. When a subject is contradictory nowhere, `In` satisfies the table for that subject. With no `!`, nobody is contradictory and `In` is inside every solution of the table. In a stratified snapshot nobody is contradictory. The document's iteration stays outside the bounds, and where it stops it has reached them. |
| `Reads.lean` | What a check's reads gave, with an answer unknown after a failed read or bad data, or a single fact unjudged, the snapshots that complete it, and the two bounds that count what is unknown as absent below and present above. What they decide in is in, and what they decide out is out, in every completion. With nothing unknown the bounds are `lower` and `upper`, and they decide exactly the subjects that aren't contradictory. |
| `Finite.lean` | With the facts and the relation names that have a rule listed, the document's iteration reaches both bounds within a computed number of rounds, the subjectsets reached from one are in a list, and a walk that repeats none is shorter than it. |
| `FiniteCases.lean` | The document's rules, with any finite facts, can be listed that way. |
| `Grounds.lean` | The grounds of G3: facts that count, and alone put a subject in a closure when excluded sides are read from all of the snapshot's upper bounds. A subject is in exactly when it has grounds, which are never empty. A subject the reads decide in has grounds among the facts they returned, good in every completion. G3 over calls, in `Guarantees.lean`, asks for both: returned facts that are grounds in every completion, what the check read included. They needn't be the fewest. |
| `Evaluator.lean` | The reference evaluator, `evaluate`, and its proofs. It takes a question, the latest revision, a limit and a `Store`, which says what each read gives: a value, a failure or bad data. A value is a relation's rewrite and epoch, or the stored subjects, each with the revision its fact was written at, and the evaluator judges which count. Its calls meet all seven guarantees, over every store (`meets`). |
| `EarlyStop.lean` | The evaluator that stops early, `EarlyStop.evaluate`. It walks depth first from the question's subjectset, reads as it goes, stops an operator once its answer is certain, and solves each loop when its first subjectset finishes. It takes a limit on the facts followed, and fuel. |
| `EarlyStopTable.lean` | The document's bounds as one condition for the lower and the upper one, a row of its table, and when a set of rows holds all of a bound. |
| `EarlyStopTerm.lean` | What is left of a rewrite once the certain part is applied, and that combining two such terms represents their union, intersection or exclusion. |
| `EarlyStopSolve.lean` | Solving a loop gives each of its subjectsets what the bounds do, and facts that are grounds (`solve_sound`). |
| `EarlyStopRun.lean` | What every walk keeps, over every store: no read made twice, no subjectset walked twice, only live subjectsets that a path leads to walked, the limit reported only after a path longer than it, fuel enough for a finite store never running out, and an outcome that rests only on the reads made. |
| `EarlyStopWalk.lean` | Every value the walk remembers is the one the bounds of `Reads.lean` give by the reads made, with grounds for a member one. |
| `EarlyStopMeets.lean` | The calls of the evaluator that stops early meet all seven guarantees over every finite store (`meets`), and all but G9 over any store with any fuel (`meets_but_decides`). |
| `EarlyStopCases.lean` | The evaluator that stops early run on cases, each checked by `decide`. |
| `Guarantees.lean` | Calls, and G1, G2, G3, G4, G6, G9 and G14 on them. From those and A1 (`OneView`) follow G5 and G8, and what gets an error: a contradictory subject, no `R` at or after the floor, a passed limit, an unrecorded event, a subject that is in when no returned facts are grounds in every completion, and one that is contradictory in one completion, or in under one and out under another. `can_be_met` gives calls that meet all seven for any question, revision or none, reads and failures, so the seven aren't vacuous and don't conflict. |
| `Revision.lean` | Choosing `R` (G4): the floor, `Δ`, what a Check process keeps between checks, and when it asks the store for its latest. `R` is never before the floor, and takes in every write acknowledged more than `Δ` before the check started (A5, A9), or with no floor every write acknowledged before it (A5). `R` is a revision the store has reported, given that the newest one the process knows of is. |
| `Cases.lean` | E2, E3, E4, E5, E7, E8, E10, E12, E14, E15, E16 and E26, mostly with the document's rules and facts, and unnumbered cases for `&`, a part of an excluded subjectset, and a `parent` fact its own rewrite excludes. |
| `GroundsCases.lean` | E6. |
| `EvaluatorCases.lean` | The evaluator run on E2, E3, E12, E15, E16, E18, E23, E24, E25, E26, E29, E35, E36 and E38, and on stored facts it has to judge: one whose subject's relation can't be read, on both sides of a `!`, an orphaned one beside a live one, a live one beside an unjudged one, and a `parent` fact whose subject's relation is live, retired or unread. Each result is checked by `decide`. |
| `ReadsCases.lean` | E20, E23, E24, E25, E27, E35, E36 and E38, that the reads don't decide alice under E15's facts, and that no call takes as counting a fact whose subject's relation it couldn't read. |
| `RevisionCases.lean` | E21, E40 and E46, and what goes wrong without A5, without A9, and with the age of an ask counted from too late. |
| `Service.lean` | The piece around the evaluator: the endpoint, which chooses `R`, checks that the caller is a reader of the relation asked about and then evaluates, the event, and runs of one process that records before it returns a result or a refusal. G10, G12, what the events say (G14), and that each returned result is that of a call meeting `Meets`. |
| `Refusals.lean` | The events of G10 for requests without a valid caller token: numbers of their own, and every attempt in an event sent or in a count, with a limited number of addresses counted by name. An event sent can be acknowledged or given up on. |
| `ServiceCases.lean` | E9, E15, E20, E21, E27, E28, E31 and E47, and of E41 the counting of attempts left out, with runs that return a verdict, refuse, fail to record and stop in between. One instance of A1 with the guarantees, former readers refused after a retired fact and after a retired namespace, and the readers of a retired relation refused. |
| `Timeline.lean` | Writes of namespace versions, with the epochs they record, and of facts over revisions, the snapshot at `R` derived from them, and the view a check reads (A1). A check counts a fact by the epoch test on the versions in its view, and with the recorded epochs right that is "every relation it refers to was live from its write to `R`". Writes after `R` don't change the snapshot. At most one writing of a fact counts. A fact written while its relation was retired never counts. G13 and G8. |
| `TimelineCases.lean` | E17, E18, E19, E22, E29, E30, E32, E33, E34, E37 and E39, each on a history that is `Consistent`; a fact added and retired at one revision; an older write stored later; a fact written while its relation was retired, and one written after another was introduced; a counterexample to testing only the subjectset's relation; and what views that break A1 answer. |

## The definition and the document's iteration

The document guesses that every excluded side is empty, takes upper bounds under that guess, lower bounds under those, and so on until neither changes. Γ is one such step: it takes a guess to the sets that result, excluded sides included. It is antitone, so Γ∘Γ is monotone and has a least fixpoint. `lower` is that fixpoint, defined as the meet of the pre-fixpoints, and `upper` is Γ of it. `gamma_upper` shows Γ of `upper` is `lower` again.

`lowerStep k` is the iteration after `k` rounds. `lowerStep_le_lower` and `upper_le_gamma_lowerStep` show that each round's lower bounds are inside `lower` and its upper bounds contain `upper`, and `lowerStep_fixed` that a round that changes nothing has reached both.

`Finite.lean` shows that the iteration does stop, given a `Listing`: a list that covers the facts, and one that covers the relation names of the subjectsets with a rule. `lowerStep_settles` says that from round `fuel` on, `lowerStep` is `lower` and Γ of it is `upper`, on every subjectset's rule and its parts, for every subject at once. `answers_at_fuel` says the same of one question, as `In` and `Upper`. Only the guesses at the excluded sides of rules, at resources some fact is about, matter, and `fuel` is one more than the length of a list that covers them. An evaluator needn't count to it: `bounds_of_stable` says that once a round adds the subject to none of the listed sides, both bounds are reached for that subject.

A guess also has a value at every rewrite that no rule holds, and over all of those the iteration never stops: ever deeper exclusions take ever more rounds (`lowerStep_never_stops`). So the hypothesis of `lowerStep_fixed` never holds once a fact counts, and an evaluator has to stop on the rules and their parts, as `bounds_of_stable` does.

## The reference evaluator

`evaluate` is there to be compared with, so it favours being plainly the note's model over speed. It follows the subjectsets the question's leads to, one at a time and never one twice, up to the limit. Then it takes the note's bounds over their rules and the parts of those rules, guessing the excluded sides from the last bound until nothing changes, with an unknown answer as nobody below and everybody above. A subject in the lower bound gets member, one outside the upper bound not member, and any other an error.

A stored fact refers to its subjectset's relation and, when its subject is a subjectset, to that one's too. It passes on a relation that is live with an epoch at or before the revision the fact was written at (`Store.passes`). One that fails on either is orphaned, and is left out before anything is followed. One that passes on both counts. Any other is unjudged: absent from a lower bound, present in an upper one, never a ground, and still followed. So unknown is per fact, and the other facts of the same answer count. To judge, the evaluator reads the rule of every subjectset stored in the facts it reads (`judgeReads`), also where the fact is already orphaned by its own subjectset's relation.

The limit counts the subjectsets followed. Those read only for their facts, as `parent` is by `(parent, viewer)`, don't count. Once the limit is passed the evaluator gives an error, even if what it has read would decide the subject. The note allows that, and another evaluator may answer, so compare verdicts under a limit large enough never to be passed. It cites the returned facts that are known to count, less each one, taken in turn, that `derives` passes without. Another evaluator's grounds needn't match them: `derives` checks a set, and `grounds_of_derives` says what passing means.

Beyond `meets`:

- `verdicts_from_reads_made`: the grounds of a member verdict are facts the reads it made returned, and either verdict holds whatever any other read would have returned (G3, G6).
- `only_reads_made`: a store that gives the same to each read made has the same outcome, whatever it gives to any other. So the reads the evaluator reports, which `failedRead`, `badData` and the retry flag come from, are all that its outcome rests on.
- `reads_bounded`: at most `limit` subjectsets are followed, none twice, and following each costs at most a read of its rule and one of its facts, and as many again for each `(t, q)` in its rule (G7). Judging adds at most a read of a rule for each subjectset in the facts read (`named_le`). The limit doesn't bound those: the facts read do.
- `limited_only_when_passed`: the limit is passed only when what has to be followed is larger than it.
- `limit_never_passed`: given a finite snapshot with the rules the reads gave and every stored fact they didn't show orphaned, a limit of the length of `Finite.lean`'s reachable list is never passed, so G9 isn't met by always claiming the limit.
- `completion_has_no_orphan`: no completion of the reads made has a counted fact that refers to a relation with no rule in it.
- `no_rule_is_not_member`: a name with no rule gets not member (G11). A store says the same of a retired name and of one that never existed, and `Result` has nowhere to put grounds or a reason.

## The evaluator that stops early

`evaluate` in `EarlyStop.lean` takes a question, the latest revision, a limit, fuel and a `Store`. The limit is on the facts followed from the question's subjectset, and passing it ends the check with an error. Fuel bounds the subjectsets being walked at once and only makes the definition total.

A `Finite` store lists every fact that a read of it gives, orphaned ones included, and the relation name of every subjectset it gives a rule. This is A1, said of the reads. `Finite.bound` is then one more than the length of the list of resources, the question's and one for each fact that names one, times the length of the list of relation names. Repeats count.

Beyond `meets`:

- `meets_but_decides`: G1, G2, G3, G4, G6 and G14 hold over any store with any fuel. Only G9 needs the store finite and the fuel enough.
- `verdicts_from_reads_made`: the grounds of a member verdict are facts the reads it made returned, and either verdict holds whatever any other read would have returned (G3, G6).
- `completion_has_no_orphan`: no completion of the reads made has a counted fact that refers to a relation with no rule in it.
- `has_call`: over a finite store, every evaluation with that much fuel makes a call, so `meets` isn't vacuous.
- `never_stuck`: that much fuel never runs out, so running out is never taken for the limit.
- `only_reads_made`: a store that gives the same to each read made has the same outcome.
- `reads_and_walks_once`: no read is made twice and no subjectset is walked twice.
- `walked_bounded`: over a finite store, no more subjectsets are walked than `Finite.bound`, whatever the number of paths through them.
- `limited_path`, `limited_path_read`: the limit is reported only when there is a path of more than `limit` fact steps from the question's subjectset, through rules and facts that the reads made gave.
- `agrees_with_reference`: where it and the reference evaluator both give a verdict, the verdicts are equal, whatever either limit.

The `reads` of its calls completes what the reads made gave. `got` takes a fact to be unjudged when a relation it refers to was read and not known, and counts a relation left unread as giving what `reads` has.

## The Rust evaluator against it

`Compare.lean` is a program, outside the library, that reads generated cases and runs `EarlyStop.evaluate` on each. `examples/lean-cases.rs` writes them: relations with their epochs and rewrites as [bytecode](../docs/bytecode.md) words, the facts under each subjectset with the revision each was written at, in the order the Rust reads them, which reads fail, the depth limit, the question, and what the Rust answered. `scripts/compare.sh [seed] [count]` runs both.

It fails unless every case agrees, the number compared is the number asked for, and every kind of case is in at least one in a thousand, which a run of fewer than a thousand cases doesn't check. The kinds are each outcome, loops, each operator, and the cases a retired relation, a fact older than the relation of its name, or a subjectset's reads ending differently decides. `Compare.lean` turns the words into a `Rewrite` itself, so the comparison covers what each opcode means.

- **Where each subjectset's three fact reads end alike,** the two must give the same verdict, or an error with the same reasons and the same retry flag.
- **Where they don't,** the Lean, which reads a subjectset's facts once, has no case for it. It is run with those facts read and with them failed, except that a subjectset whose `subjects` read succeeded counts as read in both, since that read alone gives all its facts. A Rust verdict must be that of the run with the facts read (G6). A verdict of the run with them failed must be the Rust's too, unless the Rust passed the limit, having followed what that run couldn't (G9). A Rust error's reasons must be ones the case could give, and one with no failed read, bad data or limit must be over a case that has no verdict with the facts read. What only `written` or `subjectsets` settles is left to `agrees` in [tests/evaluator.rs](../tests/evaluator.rs).
- **Grounds** may differ. The Rust's must be facts a successful read returns, and pass `Evaluator.derives`: with only them, excluded sides read from the upper bounds, the subject is still in. Where the reads ended differently, this is checked with the facts read.

`Meets` takes the judgement of a fact on trust where the rules are known, as under [Assumed](#assumed). Of the Rust, the comparison doesn't: a fact it counts that `Store.passes` leaves out shows as a disagreement.

To replay a failing case, save the line it prints to a file and run `lake exe compare <file> 1` here.

## The piece around the evaluator

A request is a question and who asks it. It finds a `Moment`: what the process's timer reads, its `Memory`, what the store answers if asked for its latest, if it can be asked, what reads at each revision give as a `Store`, and the names Sungma has a record of. The endpoint chooses `R` from the first three and the floor. With no `R` nothing is evaluated: the result is the error of an `unevaluatedCall`. With one, it reads the relation asked about for its epoch, and checks with the evaluator that the caller is in the subjectset that holds that relation's readers. It evaluates the question only on a member verdict. A refusal is not a result and carries nothing. Its event says why: the caller was found not to be a reader, no live relation included, or that couldn't be settled, with each cause.

`Reflects St h R` says that every read of `St` that succeeds gives what the view at `R` of the history `h` holds: the relation's rewrite and epoch, or the facts whose span covers `R`, each with the revision it was written at. `Reflects.completes` shows that the snapshot at `R` then completes the judged answers, whichever reads failed, and `Reflects.judged` that when none failed the judged facts are exactly the snapshot's `facts`, with nothing unjudged.

A run lists what one process did, in order, each action enabled by those before it: an event is sent with the next number, it is acknowledged or given up on, and then the result goes to the caller. Requests may interleave, and a run may end after any action. An event is numbered when it is sent, so a later number can be acknowledged before an earlier one, and a gap can close later. A request has no identity but its event's number, so a run doesn't tell one request both refused and answered from two alike, only one of them refused. What is returned under a number does come from one event, and so from one moment, and a refused request's event leads to no result.

- `recorded_before_returned`, `verdict_has_an_event`: a result is returned only after its own event was acknowledged, agreeing with it, or after recording failed, and then it is an error that says to retry (G10, G6, G14).
- `Run.numbered`, `number_names_one_event`, `gap_is_unrecorded`: numbers count the sent events from zero, and where the event store lacks one, recording was given up on or hadn't ended (G10). `gap_is_unrecorded` and `verdict_event_kept` take A4 as `Durable`.
- `serve_at`, `let_through`, `one_snapshot`: the question is evaluated only for a member of the readers of the relation live at `R`, and the membership and the verdict hold in one snapshot (G12).
- `not_a_reader_is_refused`, `refused_unless_live`, `refused_event`: a caller out of the readers or contradictory is refused, so is every caller when no relation of the name is live or that can't be read, and the event says why (G12, G10).
- `retired_readers_are_refused`: the readers of a retired relation aren't readers of a later one of the same name (G12).
- `former_reader_is_refused`: a caller who stopped being a reader, by any change, in a write acknowledged more than `Δ` before the check started, and wasn't one again up to `R`, is refused whatever floor it sends (A1, A5, A9). `retired_fact_is_not_read` says of a retired fact that the check doesn't read it.
- `returned_is_a_call`: each result a run returns is that of a call, the evaluator's or with no `R` an `unevaluatedCall`, about any snapshot that completes the reads made, with `recorded` true exactly when this request's event was acknowledged, so `meets` applies (G1–G3, G6, G9, G14). That event cites the call's grounds. Of G4, `Meets` holds that a verdict names the call's revision and is at or after the floor. That the revision was reported is `served_verdict_was_reported`, and that it takes in older writes is `takes_in_older_writes` and `takes_in_all_before_start`.
- `retry_by_reasons`, `contradictory_reason`: when the evaluator gives an error, the event holds what its retry flag came from, and says `contradictory` only of a subject that is (G14).

G11 holds mostly by construction: a `Reply` is a refusal or a `Result`, and the record of names reaches only an event's reasons (`reply_ignores_names`). Evaluation gives not member for a name with no live relation whether or not there is a record of it, and only the reasons differ (`e9_no_live_relation`). The endpoint refuses such a request, since nobody is a reader (`e9_endpoint_refuses`), so there `notDefined` can come only of a name in the subject. A member verdict shows that the name has a live rule, and an error that says not to retry shows that or bad data (`e15_error_shows_a_rule`). Only a reader gets either.

## Assumed

- A1, one complete view. `Timeline.View h seen R` says that the view a check at `R` reads is of stored writes and holds every one at or before `R`, where `h` is all that is ever stored. So nothing is added at or before `R` later, and `View.snapshot_eq` makes the view's snapshot that of all the writes. On calls it is `OneView`: every check at `R` has `reads = S R`. On the endpoint it is the hypothesis that the store's reads at `R` agree with that snapshot. That the readers give such a view (FRG1 to FRG9, RRG1 to RRG7, with FRA3 and RRA3) is taken as given: `Reflects` is what that says of a `Store`, with the rewrite of RRG3 as the very one the namespace version records. How a revision closes is proved in [sungma-write](https://github.com/dzong-labs/sungma-write/tree/main/proofs).
- A write is in a view whole or not at all. A view is a set of writes, so the order they were stored in can't matter (`stored_order_changes_nothing`).
- `Consistent` holds what else the proofs take of the stored writes: one revision has at most one version of a namespace (RRG5), and each recorded epoch is where the relation's unbroken run starts (A1, RRG2). A fact may be written when a relation it names isn't live, and two writes at one revision may add and retire one fact.
- A fact's span ends at a retirement, one at its own revision included, and a write that adds a fact ends any earlier span of it.
- The facts a `Store` returns under a subjectset are those whose span covers the revision (FRG1, FRG3). Which of them count is the evaluator's to judge.
- A5 is `Revision.Covers`: the answer to an ask is at or after every write acknowledged before the ask. That the latest reaches every stored write in the end isn't modelled.
- A9 is `Revision.Steady`: over any stretch of actual time the timer advances by at least as much. `Honest` says that what a process keeps of its last ask is a timer reading taken at or before the ask, and an answer that meets A5. `honest_fresh`, `honest_hear` and `honest_answered` keep it.
- That `R` was reported takes that the newest revision the process knows of was, and that what the store answers if asked was. `reported_fresh`, where zero, before the first write, counts as reported, `reported_hear`, for a revision heard of that was reported, and `reported_answered` keep the first.
- `Δ` is a parameter. A process's memory and the store's answer are given to each request. A run doesn't carry one request's memory to the next.
- `reader`, the subjectset that holds the readers of the relation a question asks about, is a parameter of the question and that relation's epoch. It stands for `sungma.relation:N/r#reader`, for a question about `N:o#r`, with `N/r` told apart by its epoch. How a stored fact names the epoch isn't modelled. `retired_readers_are_refused` takes the two relations' subjectsets to differ. The check of membership carries no floor and uses the same limit, and it makes no event, which the note leaves open.
- The epoch of the relation asked about is the one the store's read of it gives. That it is the one in the view at `R` is A1 (`Reflects`).
- Who the caller and the subject are is given. How tokens show it (G15, G16) isn't modelled, nor how the address and the identities in an attempt without a valid caller token are found.
- The one refusal of a run is G12's: the request's event holds who asked, what, and why it was refused.
- An error's reasons are every cause there was: a failed read, bad data, a floor ahead and a passed limit, and `contradictory` only when there was none of those. A failed read or bad data is held even when the rest of what was read settled that part, so it needn't be what prevented the verdict.
- The record of names is given, and looking one up doesn't fail. The note leaves open what happens when one does.
- Event ids are fresh by the definition of a run, and a process's numbers come from one counter. Restarting makes another process.
- `reads`, on a call, is what the check's reads returned and, for those that failed or were skipped, would have returned, as one snapshot. G1 and G2 are about it. `got` is the same with an answer left unknown where a read failed or returned bad data, so `reads` completes it. In `Meets`, nothing ties `reads` to a store. The evaluator's calls take any `reads` that agrees with what its own reads returned.
- `Call.judged` asks that a fact that refers to a relation whose rule `got` leaves unknown be unjudged. `Reads` holds no epochs, so where the rules are known `Meets` takes `got`'s judgement of a fact on trust: it accepts one that takes an orphaned fact as counting. The evaluator's judgement is its own (`Store.passes`), and `Reflects.counts` ties it to the view.
- An unknown answer is a subjectset's whole rule or all its facts. One can be known while the other isn't, and facts that are known can be unjudged one by one.
- The evaluator takes a `Store` as given: that it answers the same however often a subjectset is read is A1, and so is that every subjectset of one relation gives the same rule and epoch. A list of facts is finite, so a read that succeeds returns finitely many. `call` takes `recorded` as given; `returned_is_a_call` takes it from the run.
- A snapshot's `facts` stands for the facts whose span covers the revision and that refer only to live relations. It may be infinite in the model. `Finite.lean` needs it finite, and `EarlyStopMeets.lean` needs what a `Store` gives finite. `Finite.lean` takes a `Listing` for that, which also needs finitely many relation names with a rule: finitely many facts aren't enough, since a chain of computed relations could go on forever.
- `grounds`, on a call, is what its event cites. G3 asks that they be facts `got` knows, so none comes from an answer it leaves unknown, and that they be grounds in every completion of `got`, `reads` included. As in G6, that takes in completions Write would refuse. `got` counts a skipped read as known, its facts unjudged only where a relation they refer to couldn't be read, so in `Meets` a fact only a skipped read would have given passes, though the note's G3 wants one a read returned. `verdicts_from_reads_made` shows the reference evaluator cites none such, and `EarlyStop.verdicts_from_reads_made` shows the same of the one that stops early. `returned_is_a_call` has the recorded event cite them. Nothing is asked of `grounds` without a member verdict.
- `failedRead`, `badData`, `limited` and `recorded`, on a call, are given. With neither a failed read nor bad data, no answer is unknown. `limited` says a limit was passed before a verdict. The evaluator takes the first three from the reads it made. The reference evaluator's limit counts the subjectsets it follows. That of the evaluator that stops early counts the facts followed in a row from the question's subjectset, a depth, however many subjectsets are walked.
- A completion agrees with every known answer, and has no counted fact that refers to a relation it gives no rule, unless the reads say that fact counts (`Snapshot.Completes`). It takes no epochs, so it may count one unjudged fact and not another in ways no epoch would give.
- G6 ranges over every snapshot that completes `got`, including ones Write would refuse, so it may forbid a verdict that Write's guarantees would settle.

## Not covered

- That a real `Store` gives the view at `R` (A1). `Reflects` says what it has to give, and `store_agrees` shows a completion only for the stores of the examples.
- Restoring a retired namespace or relation.
- A request refused for its grammar, its size or its subject token, and what such an event holds.
- What a process hears of while a check waits for the store's answer. `Revision.choose` takes the newest revision known from before the ask. The Rust takes the newest known when the answer comes.
- A latest that reads as bad data. `Revision.choose` has one case for a store that can't be asked, and says to retry. The Rust tells the two apart, and says not to retry for bad data (G14).
- G17 as a guarantee on calls. Of the evaluator that stops early, `limited_path`, `reads_and_walks_once` and `walked_bounded` say what it asks of an evaluation.
- That no key or token appears in a result, a refusal, an event or a log (G18).
- Of the events kept apart: when an attempt is too fast to record, the interval at which counts are given, that a process that stops loses at most one interval's counts, and that the event store has room of their own for them.
- G13 for readers beyond what `facts` gives (`retired_team_membership_is_not_passed_on` is one case).
- That timing or the number of reads tells the caller nothing, which the note doesn't ask.
- Liveness: that a request is ever answered, and G7 for the process.
- Ending (G7) with reads that take time. The evaluator is a total function making a bounded number of reads, so with A3 it ends, but A3 isn't modelled.
- A6 to A8, and the edge cases not listed above.
- In `Meets` itself, that only the reads that failed are left unknown, and that calls ever report success. Both are free fields of a call there. The evaluator's proofs close this for its own calls.
- A proof about the Rust code. The comparison tests it on generated cases, and no Kani check ties it to a model. Bytecode that isn't well formed isn't generated: a `Store` has only a relation that reads as bad data.

## Build

Install [elan](https://github.com/leanprover/elan), which installs the Lean version `lean-toolchain` names, then:

```sh
cd proofs
lake build --wfail
```

`--wfail` turns warnings into errors, so a `sorry` fails the build. CI also fails when `SungmaCheck.lean` doesn't import a file, since the axiom audit sees only what it imports, then audits each declaration's axioms and fails on any beyond `propext`, `Classical.choice` and `Quot.sound`.
