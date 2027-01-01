# Proofs

A Lean 4 model of the closure Check answers about, of the snapshot at a revision and of how Check chooses it, the statements of its main guarantees, a reference evaluator proved to meet them, another that stops early, proved to meet them too, the library's piece around the evaluator, the service in front of the library, and edge cases from the assume-guarantee notes of [the library](../docs/check-assume-guarantee.md) and [the service](../docs/check-service-assume-guarantee.md) as checked theorems. Nothing proved here is about the Rust code, which is [compared](#the-rust-evaluator-against-it) with the evaluator that stops early.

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
| `Guarantees.lean` | Calls, and G1, G2, G3, G4, G6, G9 and G14 on them. From those and A1 (`OneView`) follow G5 and G8, and what gets an error: a contradictory subject, no `R` at or after the floor, a passed limit, a subject that is in when no returned facts are grounds in every completion, and one that is contradictory in one completion, or in under one and out under another. `can_be_met` gives calls that meet all seven for any question, revision, reads and failures, so the seven aren't vacuous and don't conflict. |
| `Revision.lean` | Choosing `R` (G4): what reading the store's latest gave, and the floor. `R` is the latest the store reported, never before the floor, and takes in every write acknowledged before the check started (A5). A floor ahead of the latest, a latest that can't be read and one that reads as bad data give nothing to read at. |
| `Cases.lean` | E2, E3, E4, E5, E7, E8, E10, E12, E14, E15, E16 and E26, mostly with the document's rules and facts, and unnumbered cases for `&`, a part of an excluded subjectset, and a `parent` fact its own rewrite excludes. |
| `GroundsCases.lean` | E6. |
| `EvaluatorCases.lean` | The evaluator run on E2, E3, E12, E15, E16, E18, E23, E24, E25, E26, E29, E35, E36 and E38, and on stored facts it has to judge: one whose subject's relation can't be read, on both sides of a `!`, an orphaned one beside a live one, a live one beside an unjudged one, and a `parent` fact whose subject's relation is live, retired or unread. Each result is checked by `decide`. |
| `ReadsCases.lean` | E20, E23, E24, E25, E35, E36 and E38, that the reads don't decide alice under E15's facts, and that no call takes as counting a fact whose subject's relation it couldn't read. |
| `RevisionCases.lean` | E21 and E40, and what goes wrong without A5. |
| `Library.lean` | The library's piece around the evaluator: it chooses `R`, looks up the question's names, resource ids and identities, evaluates, and returns what it found. What the reasons say (G14), what the record of names can change (G11), and that each result is that of a call meeting `Meets`. |
| `Runs.lean` | Runs of one process that records events: numbers, ids, and what a gap means, whatever the events are. |
| `Service.lean` | The service: the filter, which asks the library whether the caller is a checker of the relation in the question and lets only a member through, the one event of each request, and runs that record it before the caller is told anything. G10, G11, G12, G19 and G20. |
| `Refusals.lean` | The events of G19 for requests without a valid caller token: numbers of their own, and every attempt in an event sent or in a count, with a limited number of addresses counted by name. An event sent can be acknowledged or given up on. |
| `LibraryCases.lean` | E9, E15, E20, E21, E46 and E51, with a retired fact that isn't read, a store that reflects a retired namespace, and one instance of A1 with the guarantees. |
| `ServiceCases.lean` | E27, E28, E31, E42, E47 to E49, E52 and E53, and of E41 the counting of attempts left out, with runs that return a verdict, fail to record, stop in between, refuse, and fail to record a refusal. A failed read in the filter's check, former checkers refused after a retired fact and after a retired namespace, and the checkers of a retired relation refused. |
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

`Compare.lean` is a program, outside the library, that reads generated cases and runs `EarlyStop.evaluate` on each. `examples/lean-cases.rs` writes them: relations with their epochs and rewrites as [bytecode](../docs/specs/bytecode.md) words, the facts under each subjectset with the revision each was written at, in the order the Rust reads them, which reads fail, the depth limit, the question, and what the Rust answered. `scripts/compare.sh [seed] [count]` runs both.

It fails unless every case agrees, the number compared is the number asked for, and every kind of case is in at least one in a thousand, which a run of fewer than a thousand cases doesn't check. The kinds are each outcome, loops, each operator, and the cases a retired relation, a fact older than the relation of its name, or a subjectset's reads ending differently decides. `Compare.lean` turns the words into a `Rewrite` itself, so the comparison covers what each opcode means.

- **Where each subjectset's three fact reads end alike,** the two must give the same verdict, or an error with the same reasons and the same retry flag.
- **Where they don't,** the Lean, which reads a subjectset's facts once, has no case for it. It is run with those facts read and with them failed, except that a subjectset whose `subjects` read succeeded counts as read in both, since that read alone gives all its facts. A Rust verdict must be that of the run with the facts read (G6). A verdict of the run with them failed must be the Rust's too, unless the Rust passed the limit, having followed what that run couldn't (G9). A Rust error's reasons must be ones the case could give, and one with no failed read, bad data or limit must be over a case that has no verdict with the facts read. What only `written` or `subjectsets` settles is left to `agrees` in [tests/evaluator.rs](../tests/evaluator.rs).
- **Grounds** may differ. The Rust's must be facts a successful read returns, and pass `Evaluator.derives`: with only them, excluded sides read from the upper bounds, the subject is still in. Where the reads ended differently, this is checked with the facts read.

`Meets` takes the judgement of a fact on trust where the rules are known, as under [Assumed](#assumed). Of the Rust, the comparison doesn't: a fact it counts that `Store.passes` leaves out shows as a disagreement.

To replay a failing case, save the line it prints to a file and run `lake exe compare <file> 1` here.

## The library's piece around the evaluator

A check is of a question. It finds a `Moment`: what reading the store's latest gave, whether the check or the service read it, what reads at each revision give as a `Store`, and what looking the question's names, resource ids and identities up gave. The record (`Names`) is three tables, of names, of resource ids and of identities: a text has a record in each or not, apart from the others. `Names.lookUp` says what a lookup of a question comes to: `ids`, `notDefined` or `unused`. The library chooses `R` from the first and the floor. With nothing to read at, a floor ahead of the latest included, nothing is evaluated: the result is the error of an `unevaluatedCall`, which says not to retry when the latest read as bad data and to retry otherwise. The error holds the latest when one was read. With one, it looks up all three in one answer (`atRevision`). A lookup that fails is an error that says to retry only for a failed read, it holds that one reason, and nothing is evaluated (`lookup_failed`, `lookup_bad`). A name with no record gives not member with `not_defined` and no grounds, and nothing is evaluated (`unrecorded_is_not_member`). With every name on record, a resource id or identity with none gives not member with no reason and no grounds, and nothing is evaluated (`unused_is_not_member`). Otherwise the question is evaluated at `R` (`looked_up`). What comes back is a `Found`: the result, the revision, the grounds and the reasons.

`Reflects St h R` says that every read of `St` that succeeds gives what the view at `R` of the history `h` holds: the relation's rewrite and epoch, or the facts whose span covers `R`, each with the revision it was written at. `Reflects.completes` shows that the snapshot at `R` then completes the judged answers, whichever reads failed, and `Reflects.judged` that when none failed the judged facts are exactly the snapshot's `facts`, with nothing unjudged.

- `served_verdict_revision`, `served_verdict_at_latest`, `no_revision_evaluates_nothing`: a verdict is at the latest revision read, at or after the floor, and with nothing to read at nothing is evaluated (G4). `verdict_holds` says a verdict holds in any snapshot that agrees with the store's reads at `R`, a not member from the lookup alone in one that A1's lookups hold of (`Names.Records`, `Names.out_of_uncovered`).
- `check_is_a_call`: each result is that of a call, the evaluator's, an `unevaluatedCall` with nothing to read at, an `unlookedCall` when the lookup fails or an `unrecordedCall` when the lookup lacks a record, about any snapshot that completes the reads made and, when it lacks one, that A1's lookups hold of, so `meets` applies (G1–G3, G6, G9, G14). When the lookup lacks a record no read was made, and `got` counts every one as known, so the verdict rests on `Names.Records` and not on G6 over the reads. What is returned cites the call's grounds. Of G4, `Meets` holds that a verdict names the call's revision and is at or after the floor. That the revision is the latest read is `served_verdict_at_latest`, and that it takes in every write acknowledged before the check started is `takes_in_all_before_start`.
- `retry_by_reasons`, `contradictory_reason`: the reasons of an error hold what its retry flag came from, and say `contradictory` only of a subject that is (G14).
- `retired_fact_is_not_read`: a check doesn't read a fact retired by a write acknowledged before it started (A5).

The record reaches what a check returns only through what the lookup of the question comes to (`found_ignores_names`, `atRevision_names`). A question that lacks a record is answered from the lookup alone, whatever the reads would give, and gets the same not member as a verdict on a subject that is out (`answered_by_lookup`). A member verdict shows that the name has a live rule, and an error that says not to retry shows that something is stored under the name or bad data (`e15_error_shows_a_rule`). When the lookup succeeded, an error shows that every name, resource id and identity in the question has a record (`error_shows_every_name`).

## The service

What the service does is in [its document](../docs/check-service-assume-guarantee.md). In the model a request is the caller and its question, without its own id or when it was received. Its `Moment` holds one answer from the store's latest, and for each of the two checks its own reads. `filtered` is what the filter came to, and is none with nothing to read at: what the library returned on the caller (`checked`), or what kept the filter from asking it (`unasked`), which is no live relation, a failed read or bad data, with the `R` that was at. `serve`, the event and the refusals all go by that one value. A refusal has no result for the question. What the caller is told is an `Answer`, which has nowhere to put grounds or reasons (G11).

A run lists what one process did, in order, each action enabled by those before it: an event is sent with the next number, it is acknowledged or given up on, and then the answer goes back. A `Process` says which events it may make and what it may send back, and `service` is one. Requests may interleave, and a run may end after any action. An event is numbered when it is sent, so a later number can be acknowledged before an earlier one, and a gap can close later. A request is known by its event's number, and what is answered under a number comes from one event, and so from one moment.

- `recorded_before_answered`, `verdict_has_an_event`: the caller is told something only after the request's event was acknowledged, agreeing with it, or after recording failed, and then a refusal stays one and anything else is an error that says to retry (G10, G19).
- `Process.Run.numbered`, `number_names_one_event`, `gap_is_unrecorded`: numbers count the sent events from zero, and where the event store lacks one, recording was given up on or hadn't ended (G10). `gap_is_unrecorded` and `verdict_event_kept` take A4 as `Durable`.
- `told_is_a_call`, `filter_is_a_call`: each result told in a run is that of one of the library's calls, or an error that says to retry when the event wasn't recorded, and the filter's is that of a call too. So `Library.meets` applies to both.
- `told_error_says_when_to_retry`, `told_verdict_when_decided`: an error the caller is told says to retry exactly when a read failed, the floor was ahead or the event wasn't recorded, and once the event is recorded the caller gets a verdict whenever the library owes one.
- `served_is_the_librarys`: what a request that isn't refused gets is what the library gives for its question. It carries the library's guarantees over to the service.
- `recorded_before_refused`: a refusal is sent only after its own event was acknowledged, or after recording it failed (G19).
- `refused_event`: a refusal's event holds what the filter came to at a chosen `R`, which didn't let the caller through, and names that `R` (G19).
- `question_only_for_a_checker`, `serve_at`, `let_through`, `let_through_is_a_checker`, `one_snapshot`: the question is answered only for a member of the checkers of the relation live at `R`, and the membership and the verdict hold in one snapshot (G12).
- `not_a_checker_is_refused`, `refused_unless_live`: a caller out of the checkers or contradictory is refused, and so is every caller when no relation of the name is live or that can't be read (G12, G20).
- `retired_checkers_are_refused`: a fact that made a caller a checker of a retired relation doesn't make it one of a later relation of the same name (G12).
- `former_checker_is_refused`: a caller who stopped being a checker, by any change, in a write acknowledged before the first of the two checks started, and wasn't one again up to `R`, is refused whatever floor it sends (A1, A5).

The service refuses a request about a name with no live relation whether or not there is a record of it (`e48_unrecorded_name`), and what it makes of a request takes from the record only whether each of its checks has a record of every name in its question, and of every resource id and identity (`Service.reply_ignores_names`). A lookup that fails in the filter's check refuses (`failed_lookup_refuses`), and so does a filter's check that lacks a record (`unrecorded_name_refuses`). So only a checker learns what a member verdict or an error shows (G20).

## Assumed

- A1, one complete view. `Timeline.View h seen R` says that the view a check at `R` reads is of stored writes and holds every one at or before `R`, where `h` is all that is ever stored. So nothing is added at or before `R` later, and `View.snapshot_eq` makes the view's snapshot that of all the writes. On calls it is `OneView`: every check at `R` has `reads = S R`. On a check and on the service it is the hypothesis that the store's reads at `R` agree with that snapshot, and the service takes it of each of its two checks, with one snapshot. That the readers give such a view (FRG1 to FRG9, RRG1 to RRG7, with FRA3 and RRA3) is taken as given: `Reflects` is what that says of a `Store`, with the rewrite of RRG3 as the very one the namespace version records. How a revision closes is proved in [sungma-write](https://github.com/dzong-labs/sungma-write/tree/main/proofs).
- A write is in a view whole or not at all. A view is a set of writes, so the order they were stored in can't matter (`stored_order_changes_nothing`).
- `Consistent` holds what else the proofs take of the stored writes: one revision has at most one version of a namespace (RRG5), and each recorded epoch is where the relation's unbroken run starts (A1, RRG2). A fact may be written when a relation it names isn't live, and two writes at one revision may add and retire one fact.
- A fact's span ends at a retirement, one at its own revision included, and a write that adds a fact ends any earlier span of it.
- The facts a `Store` returns under a subjectset are those whose span covers the revision (FRG1, FRG3). Which of them count is the evaluator's to judge.
- A5 is `Revision.Covers`: the answer to an ask is at or after every write acknowledged before the ask. That the latest reaches every stored write in the end isn't modelled.
- What reading the latest gave is given to each check. That it was asked once the check had started is the hypothesis on A5's ask.
- G12 has both checks of a request at one `R`. The library reads at a latest it is given, so the service can read it once and give it to both. That it does is taken as given: the service's `Moment` has one `reply`.
- `checker`, the subjectset that holds the checkers of the relation a question asks about, is a parameter of the question and that relation's epoch. It stands for `sungma.check:N/r#checker`, for a question about `N:o#r`, with `N/r` told apart by its epoch. How a stored fact names the epoch isn't modelled. `retired_checkers_are_refused` takes the two relations' subjectsets to differ, and the live one's rewrite to be `this`, so it covers a relation's own facts and not checkers of its whole namespace. `e49_excluded` evaluates `sungma.check`'s own rewrites, with the links of A10 in its facts, at one revision. That exclusions and a namespace's checkers don't pass to a later relation or namespace of the same name isn't proved. The filter's check carries the request's floor and uses the same limit.
- The epoch of the relation asked about is the one the store's read of it gives, a read the filter makes at `R` before its check. How the service knows `R` then isn't modelled. That the epoch is the one in the view at `R` is A1 (`Reflects`).
- Who the caller and the subject are is given. How tokens show it (G15, G16) isn't modelled, nor how the address and the identities in an attempt without a valid caller token are found.
- The one refusal of a run is G12's: its event holds who asked, what, and what the filter came to, with the causes when that couldn't be settled.
- An error's reasons are every cause there was: a failed read, bad data, a floor ahead and a passed limit, and `contradictory` only when there was none of those. A failed read or bad data is held even when the rest of what was read settled that part, so it needn't be what prevented the verdict.
- What looking a question's names, resource ids and identities up gives is given to each check, as one answer: the record, a failed read or bad data. That the record answers for all of them is taken as given. So is that an id found is its text's and no other's: the model keeps the text where Check has the id. A1's part for lookups is `Names.Records`: in the snapshot at `R`, a name with no record is in no subjectset that has a rule, and in no fact's subject, and a resource id or identity with no record is in no fact. A1 says the same of every namespace version and fact at or before `R`. That the snapshot's rules come of the one and its facts of the other isn't tied to `Timeline` here, and neither is what is recorded after `R`: the hypothesis is of the record as the check reads it.
- Event ids are fresh by the definition of a run, and a process's numbers come from one counter. Restarting makes another process.
- `reads`, on a call, is what the check's reads returned and, for those that failed or were skipped, would have returned, as one snapshot. G1 and G2 are about it. `got` is the same with an answer left unknown where a read failed or returned bad data, so `reads` completes it. In `Meets`, nothing ties `reads` to a store. The evaluator's calls take any `reads` that agrees with what its own reads returned.
- `Call.judged` asks that a fact that refers to a relation whose rule `got` leaves unknown be unjudged. `Reads` holds no epochs, so where the rules are known `Meets` takes `got`'s judgement of a fact on trust: it accepts one that takes an orphaned fact as counting. The evaluator's judgement is its own (`Store.passes`), and `Reflects.counts` ties it to the view.
- An unknown answer is a subjectset's whole rule or all its facts. One can be known while the other isn't, and facts that are known can be unjudged one by one.
- The evaluator takes a `Store` as given: that it answers the same however often a subjectset is read is A1, and so is that every subjectset of one relation gives the same rule and epoch. A list of facts is finite, so a read that succeeds returns finitely many.
- A snapshot's `facts` stands for the facts whose span covers the revision and that refer only to live relations. It may be infinite in the model. `Finite.lean` needs it finite, and `EarlyStopMeets.lean` needs what a `Store` gives finite. `Finite.lean` takes a `Listing` for that, which also needs finitely many relation names with a rule: finitely many facts aren't enough, since a chain of computed relations could go on forever.
- `grounds`, on a call, is what the decision cites. G3 asks that they be facts `got` knows, so none comes from an answer it leaves unknown, and that they be grounds in every completion of `got`, `reads` included. As in G6, that takes in completions Write would refuse. `got` counts a skipped read as known, its facts unjudged only where a relation they refer to couldn't be read, so in `Meets` a fact only a skipped read would have given passes, though the note's G3 wants one a read returned. `verdicts_from_reads_made` shows the reference evaluator cites none such, and `EarlyStop.verdicts_from_reads_made` shows the same of the one that stops early. `check_is_a_call` has what the library returns cite them, and `told_is_a_call` the event. Nothing is asked of `grounds` without a member verdict.
- `revision`, on a call, is the latest the check read, and is none only when that read failed or gave bad data (`unread`).
- `failedRead`, `badData` and `limited`, on a call, are given. With neither a failed read nor bad data, no answer is unknown. `limited` says a limit was passed before a verdict. The evaluator takes them from the reads it made. The reference evaluator's limit counts the subjectsets it follows. That of the evaluator that stops early counts the facts followed in a row from the question's subjectset, a depth, however many subjectsets are walked.
- A completion agrees with every known answer, and has no counted fact that refers to a relation it gives no rule, unless the reads say that fact counts (`Snapshot.Completes`). It takes no epochs, so it may count one unjudged fact and not another in ways no epoch would give.
- G6 ranges over every snapshot that completes `got`, including ones Write would refuse, so it may forbid a verdict that Write's guarantees would settle.

## Not covered

- That a request is made into an event only once. A request has no identity of its own in the model.
- That a real `Store` gives the view at `R` (A1). `Reflects` says what it has to give, and `store_agrees` shows a completion only for the stores of the examples.
- Restoring a retired namespace or relation.
- A request refused for its grammar, its size or its subject token, and what such an event holds (G19, G21).
- G17 as a guarantee on calls. Of the evaluator that stops early, `limited_path`, `reads_and_walks_once` and `walked_bounded` say what it asks of an evaluation.
- That no key or token appears in an answer, a refusal, an event or a log (G18).
- Of the events kept apart: when an attempt is too fast to record, the interval at which counts are given, that a process that stops loses at most one interval's counts, and that the event store has room of their own for them.
- G13 for checkers beyond what `facts` gives (`retired_team_membership_is_not_passed_on` is one case).
- That timing or the number of reads tells the caller nothing, which the note doesn't ask.
- Liveness: that a request is ever answered, and that the wait for an event is bounded (G22), and G7 for the process.
- Ending (G7) with reads that take time. The evaluator is a total function making a bounded number of reads, so with A3 it ends, but A3 isn't modelled.
- A6 to A9, that the event store holds only events the service sent (A4), and the edge cases not listed above.
- In `Meets` itself, that only the reads that failed are left unknown, and that calls ever report success. Both are free fields of a call there. The evaluator's proofs close this for its own calls.
- A proof about the Rust code. The comparison tests it on generated cases, and no Kani check ties it to a model. Bytecode that isn't well formed isn't generated: a `Store` has only a relation that reads as bad data.

## Build

Install [elan](https://github.com/leanprover/elan), which installs the Lean version `lean-toolchain` names, then:

```sh
cd proofs
lake build --wfail
```

`--wfail` turns warnings into errors, so a `sorry` fails the build. CI also fails when `SungmaCheck.lean` doesn't import a file, since the axiom audit sees only what it imports, then audits each declaration's axioms and fails on any beyond `propext`, `Classical.choice` and `Quot.sound`.
