---
title: Check library assume-guarantee
type: note
summary: The guarantees the Check library owes its callers, the assumptions each rests on, and the edge cases that test each statement.
status: evolving
---

# Check library assume-guarantee

The Check library answers one question: is this subject a member of the closure of this subjectset? It evaluates the question at the store's latest revision, records an event, and returns member, not member or an error. A relation's name means nothing to it. What membership implies is the caller's conclusion.

The library authorizes nobody. It answers whoever calls it, and records who that was. Authorizing the caller is the job of the Check service, the REST or gRPC service that calls the library, and [the service's document](check-service-assume-guarantee.md) says what that guarantees. The two share one run of G, A and E numbers, and each number is in one of them.

Words follow [Sungma's glossary](https://github.com/dzong-labs/Sungma/tree/main/docs/glossary), and the storage and language rules this rests on are in [Sungma's specs](https://github.com/dzong-labs/Sungma/tree/main/docs/specs).

This says what the library must do. [The proofs](../proofs/README.md) model it in Lean.

## Model

These symbols carry over to the Lean statements.

- A *revision* `R` is a position on the revision clock. Revisions are totally ordered, and writes that overlap may share one. A caller never holds a bare revision: it holds a *revision token*, which names one. The *latest* revision is the newest one the store reports, or zero before the first write. It may lag behind the newest write.
- The *view at `R`* is what the store holds at `R`: every write at or before `R`, each of them whole, and none after. It is complete before a check reads at `R`, and nothing is added to it later (A1).
- A *check* is one call to the library, with one question. It reads one view, the one at its `R`. The view includes what a read that failed, or that the library skipped, would have returned.
- A *resource* `o` is `namespace:id`, such as `file:x`. A *subjectset* `n` is a resource and a relation, `o#r`, such as `file:x#viewer`. It is a name, not a set.
- A *subject* `s` is an identity, a subjectset, or a resource member such as `folder:specs#...`. Its kind is given, never guessed from its text: an identity may contain `:` or `#`, so `team:eng#member` could be the name of either.
- A *namespace version* declares relations, each a name with a *rewrite*. It holds over a *span* of revisions: from the one that wrote it up to, but not including, the one that replaced it or retired the namespace.
- A *relation* is live from the version that introduces it until a version leaves it out or its namespace is retired. Either retires the relation. A relation introduced later under the same name is another relation. Its *epoch*, the revision of the version that introduced it, tells the two apart. Every version records the epoch of each relation it declares. Retiring a namespace retires its relations, so a namespace of the same name created later has new relations. A namespace itself is only part of a resource's name.
- A *fact* binds a subject to a subjectset. It refers to relations, not to their names: to the subjectset's relation and, when the subject is a subjectset, to that one's relation too, as they were live when it was written. An identity or a resource member refers to no relation. It holds over a span, from its write to its retirement, or to the next time it is written. A fact retired and written again holds over two spans, and so does an orphaned fact written again. Writes that overlap can add a fact and retire it at one revision. The retirement holds, so that fact has no span from there.
- `rule R n` is the rewrite that the version of `n`'s namespace holding at `R` gives `n`'s relation. There is none when that relation isn't live at `R`.
- `facts R n` is the set of subjects bound to `n` by a fact that *counts* at `R`: its span covers `R`, and every relation it refers to is live at `R`. That's so exactly when each is declared at `R` with an epoch at or before the revision the fact was written at. A fact that refers to a retired relation is an *orphaned fact*. It never counts for a later one of the same name.
- `C R n` is the *closure* of `n` at `R`, a set of subjects. It is empty when `n` has no rule at `R`. Otherwise it is the meaning of its rewrite at `n = o#r`:

  | Rewrite | Meaning |
  | --- | --- |
  | `this` | every subject in `facts R n`, and `C R m` for every subjectset `m` in `facts R n` |
  | `q`, computed | `C R (o#q)` |
  | `(t, q)`, fact to subjectset | `C R (p#q)` for every resource `p` that a subject in `facts R (o#t)` names |
  | `a \| b` | the subjects in either |
  | `a & b` | the subjects in both |
  | `a ! b` | the subjects in `a` and not in `b` |

  `!` binds tightest, then `&`, then `|`, and each groups from the left. A rewrite reaches the library as [bytecode](specs/bytecode.md).

- A subject is *in* the closure of `n` at `R`, *out* of it, or *contradictory*. Without exclusions, `C R n` is the smallest set that satisfies the table, even when facts form a cycle: a subject in it is in, and any other is out. With exclusions, treat the excluded side of each `!` as a set of its own, and guess what each holds:
  1. Guess that every excluded side is empty. The smallest sets that satisfy the table under that guess leave nobody out who could be in, so they are upper bounds.
  2. Guess that each excluded side holds what its upper bound does. The smallest sets are now lower bounds: they hold nobody who could be out.
  3. Guess each excluded side from its lower bound for new upper bounds, then from those for new lower ones, until neither changes. Only finitely many facts count at `R` and only finitely many relations are live, so this ends.

  A subject in the last lower bound is in, and those subjects are `C R n`. One not in the last upper bound is out. One between the two is contradictory: its membership hangs on a cycle through an exclusion. This is the *well-founded semantics* of logic programs. When no cycle passes through an exclusion, the bounds meet and no subject is contradictory.
- A read that fails leaves what it would have returned unknown, and so does one that returns *bad data*, an item the library can't read as what it should be. To allow for that, take the same bounds, and count an unknown answer as putting nobody in a lower bound and everybody in an upper one. The check's reads *decide* `s` when it ends up in the last lower bound, and so in, or outside the last upper bound, and so out. When every read succeeds, they decide every subject that isn't contradictory.
- A *question* is a subjectset `n`, a subject `s` and, optionally, a *floor*, a revision token `z`: the oldest revision the caller accepts. The library takes the latest revision as `R` (G4), reads at it unless `z` is ahead of it, and produces two things: a *result*, which goes to the caller, and an *event*, which goes to the event store. Watch owns the events and decides who reads them.
- A *caller* is whoever calls the library. Its identity is recorded in the event, and has no part in the result.
- A *result* is a *verdict*, member or not member with the revision token of `R`, or an *error*, which says only whether to retry. An error is not a verdict, and a caller must never take one for not member.
- An *event* holds the caller's identity, the question, the result, `R` when one was read, the grounds of a member verdict, and the *reasons*. For an error they are each kind of trouble the check met, whether or not it was what prevented the verdict: a failed read, bad data, a revision token ahead of the latest, or a limit. When it met none of those, the reason is a contradictory subject. For a verdict there is at most one, `not_defined`, when the question holds a namespace or relation name Sungma has no record of. When every name has a record and a resource id or identity has none, the verdict has no reason. A record made after `R` counts, and A1 says what a record is of. The caller and the question are held as text, and the grounds as ids, which can be turned back into text later because an id never changes (A1). A lookup that fails makes the check an error, with that failure as its reason. Each event has an id, the id of the process that made it, and that process's next number.
- *Evaluating* a question is what most of this document is about.

## Guarantees

These are the same for every implementation. G1 and G2 are what the library exists for. The rest say when a verdict can be relied on and what comes back when there is none.

G1. **Sound.** If the library answers member at `R`, then `s` is in the closure of `n` at `R`. Rests on A1.

G2. **Complete.** If the library answers not member at `R`, then `s` is out of the closure of `n` at `R`. Rests on A1. When `s` is contradictory, G1 and G2 allow neither verdict, so the library gives an error.

G3. **Grounded.** The library reaches a member verdict from at least one fact, its grounds. The caller isn't given them (G11). Every ground is a fact that one of its reads returned, never one it could only suppose. Every ground counts, and given which subjects are out of each excluded side, the grounds alone put `s` in the closure of `n`. Both are so at `R`, and both would be so whatever a read that failed or returned bad data should have returned, with the subjects that would then be out. The event cites the grounds. They needn't be the fewest facts that would. Rests on A1.

G4. **At the latest, never before the floor.** Once a check has started, it asks the store for its latest revision, and that is its `R`. A verdict names it. So a verdict takes in every write acknowledged before the check started. When a floor `z` is ahead of `R`, the library gives an error, before it evaluates anything. Rests on A5.

The service can ask the store for its latest itself and give the library what came back, a failure included, and the check then takes that and doesn't ask. This is for a request that needs more than one check at one `R`. The check started, for this guarantee and for those that follow from it, when the service asked.

The library keeps no answer for the next check. If the latest can't be read, the library gives an error before it evaluates anything. So when the store is down, the library is down.

G6. **No guesses.** The library answers only when what it read settles the verdict: if some reads failed, the verdict is the one it would give whatever they had returned. Otherwise it gives an error. It also gives an error when it passes a limit before reaching a verdict, or when the verdict hangs on a detected violation of an assumption, or when its event can't be recorded. Rests on no assumption.

G7. **Ends.** Every question ends in a verdict or an error, whatever cycles the facts form. Only finitely many facts count at `R` and only finitely many relations are live, so a check that follows no subjectset twice runs out of them. Rests on A1 and A3.

G9. **Decides.** The library gives a verdict when its reads decide `s`, `z` isn't ahead of the latest, it passes no limit, the event is recorded, it could read the latest revision (G4), and it could look up the question's names, resource ids and identities. Any other failed read is not by itself a reason for an error: when one side of a `|`, `&` or `!` settles the whole, it doesn't matter that the other couldn't be read (E23). Nor is meeting a cycle through an exclusion: only a contradictory subject is. Without this, a library that always gave an error would meet every other guarantee. Rests on A1.

G10. **Recorded.** Before a verdict is returned, an event that agrees with it has been recorded. An error has an event too, unless recording is what failed. An event can exist for a result the caller never received, because the library stopped, or gave up on recording, in between. A process's numbers have no gaps except where an event wasn't recorded, or is still being recorded, so a missing event shows, unless every later event of that process is missing too. Rests on A4.

G11. **Tells the caller no more than the result.** The result carries no grounds and no reasons. A verdict on a question with a name, resource id or identity Sungma has no record of is not member, the same as for any subject that is out, so not member never tells the caller which of them exist. Another answer can: member shows that the relation exists, and an error that says not to retry shows that something is stored under the name. Any error from the evaluation, one that says to retry included, shows that every name, resource id and identity in the question has a record, since a question with one that has none is answered from the lookup alone. Rests on no assumption.

G14. **Says when to retry.** An error says to retry exactly when a read made for the check failed, the one for the latest revision included, whoever made it, `z` was ahead of the latest, or the event couldn't be recorded. Each of those can clear by itself. Otherwise the error came from a contradictory subject, bad data or a limit, and it says not to retry. A contradictory subject or bad data stays until somebody writes, and a limit is likely to be passed again (E25). When both kinds happened, it says to retry, since the next try may read what this one couldn't. Rests on no assumption.

G17. **Bounded work.** An evaluation ends in an error when the path it takes reaches a subjectset it hasn't met yet by more facts in a row than a limit, which the deployment sets and no caller can raise. It evaluates no subjectset twice, so its work is bounded by the facts and relations in the view, and not by the number of paths through them. Rests on no assumption.

### Derived

These follow from the guarantees above, so they are proved once, and no implementation proves them again.

G5. **Repeatable.** Any two verdicts on the same `n` and `s` at the same `R` are equal, whichever process answers, whenever it does, and in whatever order or however concurrently it evaluates. One of them may be an error instead. Follows from G1 and G2 for both verdicts, since no subject is both in and out, and from A1, which keeps the view at `R` the same for both.

G8. **Takes a write into account.** Suppose a check's floor is the revision token of a write at `w`. A verdict is then given at some `R ≥ w`, from a view that holds the write: the facts the write added count, those it retired don't, and its namespace versions hold, unless another write, up to `R`, changed them. Follows from G1, G2 and G4, and from A1. This is what a caller uses the library for after a change.

G13. **Retired for good.** A fact never counts for a relation other than the ones it refers to. Once one of them is retired, nothing written under the same name later makes the fact count again, on either side of an exclusion, short of writing the fact itself again. The view holds what this takes: the revision a fact was written at, against each relation's epoch, says which relation it refers to and not only its name. Follows from G1, G2 and A1, and from when a fact counts.

## Assumptions

A1, A3 and A5 are about the store the library reads from, and A3 and A4 about the store it records events in, so each store has to be shown to meet its own. None of them names a product, or says how data gets into the store. Each is either *trusted* (the library cannot see it fail; a failure can break a guarantee silently) or *detectable* (the library can see some failures, and must then give no verdict that hangs on one, per G6). An implementation that needs more, such as one with a cache, adds its own here and says which guarantees rest on it. The library reads through two readers, and what each must do for A1 and A3 to hold is in a document of its own: [`RelationReader`](relation-reader-assume-guarantee.md) and [`FactReader`](fact-reader-assume-guarantee.md). Neither looks up names, resource ids or identities, so whatever does has to meet that part of A1 itself.

A1. **One complete view.** Every read in one check is answered from the view at that check's `R`. A read that succeeds returns exactly what the view holds:
- **All of it.** Every write at or before `R` is in the view before a check reads at `R`, whatever order the writes were stored in, and no write is added to it later. So every check at `R` reads the same view.
- **Whole writes.** The view holds all of a write or none of it.
- **What a write recorded is right.** A relation's epoch is the revision that introduced it, and a fact comes with the revision its span opened at. A fact whose relation had already been retired by then, and wasn't live again, never counts.
- **Finite.** Only finitely many facts and live relations are in it.
- **Names too.** Looking up a name, a resource id or an identity is a read. Names, resource ids and identities are each looked up in a table of their own, so a record of a text in one is not a record of it in another. A text has one id in a table, whatever it names and whatever namespace it is used in. An id it finds is the one that every fact and namespace version at `R` holds for that text from that table, and no other text in the table has it. A text keeps its id in a table for good, and the table never gives the id to another. When it finds none for a name, no namespace version and no fact at or before `R` uses the name. When it finds none for a resource id or identity, no fact at or before `R` uses it. The library looks them up after it has read `R`. It may then find one first used after `R`. No relation of such a name is live at `R`, and no fact at `R` uses such a resource id or identity, so the verdict is the same.

A read that can't give all that the store holds fails. A write that hasn't been stored is another matter: neither the library nor its readers can tell that it's missing. Trusted, except that an item the library can't read as what it should be is bad data.

A3. **Reads and recording end.** Every read, and every attempt to record an event, succeeds or fails in bounded time. Trusted. Used only for G7.

A4. **Durable events.** Once the event store acknowledges an event, the event is never lost or changed. Trusted, but a lost event shows as a gap, as far as G10 says. Standard output doesn't meet this: a crash loses what is buffered, and a collector can lose lines without the library knowing. It is for development only.

A5. **The latest covers what is acknowledged.** When the library asks the store for its latest revision, or the service does (G4), the answer is at or after the revision of every write acknowledged before the asking. In the end it reaches or passes that of every stored write. What the service gives as the store's answer is one the store gave, asked for this request. The library can't tell an old answer from a new one, and only a floor bounds how old a verdict it could give. Trusted. Without the second sentence, a retry might never help E20.

A7 and A8 are about who can reach what. A deployment has to be shown to meet them.

A7. **Only Write writes the facts.** Nobody else can change what the store holds, and the library itself can only read it. Whoever could would decide every verdict, so A1 rests on this. Nobody can change what the event store holds, and only the processes that run the library or the service can add to it in their name. Trusted.

A8. **Private connections.** What passes between the library and its stores can't be read or changed on the way, and each side knows it has reached the right one. Trusted.

A cycle through an exclusion is not assumed away. The library gives an error when the verdict hangs on one, so G1 and G2 hold whatever the facts are.

| Guarantee | Rests on |
| --- | --- |
| G1 | A1 |
| G2 | A1 |
| G3 | A1 |
| G4 | A5 |
| G5 | A1 |
| G6 | none |
| G7 | A1, A3 |
| G8 | A1 |
| G9 | A1 |
| G10 | A4 |
| G11 | none |
| G13 | A1 |
| G14 | none |
| G17 | none |

## Security

What somebody might try against the library, and which statement stops it. When in doubt, the library gives an error, and never answers member.

| Attempt | Stopped by |
| --- | --- |
| Learn from not member which names exist, or why somebody isn't a member | G11 |
| Get an old answer by sending an old revision token | G4: it is only a floor, and every check reads at the latest |
| Make up a revision token | G4: ahead of the latest it gives an error, and otherwise it is only a floor. A token isn't a secret and proves nothing. |
| Wear the library out with a costly question | G17, G7 |
| Get member out of a failure | G6 |
| Get a verdict without leaving a trace | G10 |
| Change facts or events behind the library's back | A7 |
| Listen in, or change what a store sends on the way | A8 |

What the library doesn't stop:

- **A caller that ignores the answer,** or takes an error for a yes. The caller guards its own resource.
- **One question that reaches many facts.** The limit is on the length of a path, so a question can cost as much as all the facts it leads to. Whoever can write facts can make that many, with a wide set of groups for example.
- **Learning from how long an answer takes.**

## Proofs and tests

- **Evaluators and stores are proved apart.** An evaluator is a pure function from a question, `R` and what each read at `R` gave, a failure included, to a result and an event. It is proved to meet G1–G3, G6, G7, G9, G11 and its part of G14 over any store that meets A1 and A3. A store is shown to meet its assumptions on its own. A new cache or database then leaves the evaluator's proof alone, and a new evaluator leaves the stores' alone.
- **The rest is a small piece around the evaluator.** It takes the latest revision (G4), looks up the question's names, resource ids and identities, evaluates the question at that revision unless one has no record (E9, E51), and records the event before it returns the result, or returns an error when it can't (G6, G10, G14).
- **The limits are proved too.** E15 and E19 become theorems: no closure satisfies E15's facts, and mixed views can give a verdict true at no revision.
- **Replay** evaluates a recorded question again at its recorded `R`. It gives the same verdict, or an error (G5). It isn't a check, since a caller can't choose a check's `R`.
- **Property tests** compare the library with a slow reference evaluator that follows the model step by step, on random facts and rewrites, cycles included.
- **Kani** checks the logic that combines member, not member and error across `|`, `&` and `!`, which is small enough to cover in full.

## Edge cases

Unless a case says otherwise, `viewer` is `(this | owner | (parent, viewer)) ! banned`, and `owner`, `banned`, `parent` and `member` are `this`. The names are only names: any relation can be the excluded side of a `!`. Each case assumes constraints that admit the subjects it binds.

### Membership

E1. **Direct and derived.** `file:x#owner@carol` makes carol a member of `file:x#owner` outright and of `file:x#viewer` through the rewrite. The verdict is the same word for both. Tests G1.

E2. **A subjectset and its members.** With `file:x#viewer@team:eng#member` and `team:eng#member@alice`, both alice and `team:eng#member` are members of `file:x#viewer`. Tests G1, G2.

E3. **A subjectset in, one of its members out.** Add `team:eng#member@bob` and `file:x#banned@bob`. Bob is not a member of `file:x#viewer`, and `team:eng#member` still is. A subjectset's membership says nothing about each of its own members. Tests G1, G2.

E4. **A subjectset on the excluded side.** With `file:x#banned@team:eng#member`, neither `team:eng#member` nor any subject in its closure is a member of `file:x#viewer`. Tests G2.

E5. **A set and itself.** `team:eng#member` is not a member of its own closure unless the facts lead back to it, as in E12. Tests G2.

E6. **Several paths.** Alice reaches `file:x#viewer` through two subjectsets. She is a member. She still is after one path is retired, and isn't after both are. Which path the grounds cite isn't promised. Tests G1, G3, G5.

E7. **Parents are read from facts.** `(parent, viewer)` follows the subjects of the facts stored under `parent`, not the closure of `parent`. The fact `file:x#parent@folder:specs#owner` names the resource `folder:specs`, so it leads to `folder:specs#viewer`. An identity under `parent` names no resource and leads nowhere. The fact that names `folder:specs#owner` is orphaned if `folder` retires `owner`, though only the resource is used. Tests G1, G2.

E8. **Nested exclusions.** `a ! b ! c` is `(a ! b) ! c`, so members of `b` and members of `c` are both out. In `a ! (b ! c)`, a subject in all three is in. Tests G1, G2.

### Nothing there

E9. **No live relation.** The closure is empty: not a member. If Sungma has no record of the name at all, the library still gives not member, with the reason `not_defined`. A retired relation or namespace is one Sungma has a record of. Tests G2, G11.

E10. **No live relation on the excluded side.** An excluded side with no live relation is empty, so it takes nothing away. Retiring a relation the excluded side draws on can therefore add members to the whole. Tests G1.

E11. **Before the first write.** Every closure is empty. Tests G2.

E51. **No record of a resource or identity.** Every name in the question has a record, and a resource id or identity in it has none. No fact uses it, so no closure holds such a subject, and every closure of such a resource is empty: not member, from the lookup alone, with no reason. A text may have a record as a resource id and none as an identity, or the other way round. When a name has no record too, the reason is `not_defined` (E9). Tests G2, G11.

### Cycles

E12. **Subjectsets in a ring.** `team:a#member@team:b#member` and `team:b#member@team:a#member`, and nobody else. Write can be told to refuse such a ring, but isn't always. No identity is a member of either, and the check ends. If `team:b#member` also holds alice, she is a member of both. Tests G1, G2, G7.

E13. **Folders in a ring.** Two folders, each the other's parent. The same as E12, through `(parent, viewer)`. Tests G2, G7.

E14. **A ring on the excluded side.** `file:x#banned@team:a#member`, with E12's empty ring. The cycle doesn't pass through the exclusion, so the ring's closure is defined. It holds no identity, so no identity is excluded. Tests G1, G7.

E15. **A cycle through an exclusion.** `file:x#viewer@alice` and `file:x#banned@file:x#viewer`. Alice is in `viewer` exactly when she isn't in `banned`, and in `banned` exactly when she is in `viewer`. No set satisfies the table, she is contradictory in both, and the library gives an error for either. Not member of both would be false: if she isn't in `banned`, the table puts her in `viewer`. Asking again changes nothing, so the error says not to retry. Tests G1, G2, G6, G14.

E16. **The same facts, another subject.** Under E15's facts, bob is bound by no fact. He isn't in the base of `viewer`'s exclusion, so he is out of it however the excluded side comes out: not a member. The cycle doesn't touch his verdict. Tests G2, G6, G9.

E26. **A cycle through an exclusion that a fact settles.** Add `file:x#banned@alice` to E15's facts. She is now in `banned` outright, so she is out of `viewer`, though evaluating either can still meet the cycle. The library must answer both. Tests G1, G2, G9.

### Revisions

E17. **The ends of a span.** A fact written at 10 and retired at 20 counts at 10 and at 19, and not at 9 or 20. One that overlapping writes add and retire at 10 doesn't count at 10. Tests G1, G2.

E18. **A retired relation and a later one of the same name.** A fact is written at 12. Its relation is retired at 20, and another of the same name is introduced at 30. The fact counts at 15, and not at 25 or 35: it refers to the first relation. Tests G13.

E29. **A subject whose relation is retired.** `file:x#viewer@team:eng#member` is written at 12. `team` retires `member` at 20 and introduces another `member` at 30, and `team:eng#member@mallory` is written at 31. At 35 the first fact is orphaned, so neither mallory nor `team:eng#member` is in `file:x#viewer`. `file:x#viewer@team:eng#member` written again at 36 closes the first span and opens another. That one refers to the second `member`, and counts. The same holds when both relations are in one namespace, and on the excluded side of a `!`, where an orphaned fact can add members. Tests G13.

E39. **A retirement stored late.** In E29, say the writes at 20, 30 and 31 are stamped, and not yet stored. No check reads at 35 until they are. One that did would count the first fact, as if `member` had never been retired. Tests G13, A1.

E30. **A parent's namespace is retired.** `file:x#parent@folder:specs#...` is written at 12, `folder` is retired at 20, and `folder` is created again at 30 with a new `viewer`. The fact counts throughout: a resource member is a resource, and refers to no relation of its namespace. At 25 it leads nowhere, because `folder` has no `viewer`. At 35 it leads to the new `viewer`, as it would to any `viewer` live then. Tests G1, G2.

E19. **Two moments in one check.** At 10 alice is removed from `team:eng#member`. At 11 `file:x#viewer@team:eng#member` is written. A check at 11 that reads the new fact but `team:eng#member` as it was at 9 answers member, and alice was never one at any revision. A1 rules it out. Tests A1.

E20. **A revision token ahead of the latest.** An error, never a verdict at an older revision. It can happen to a good token while the latest the store reports is behind, and then a retry clears it, so the error says to retry. Tests G4, G8, G14, A5.

E21. **No floor.** The verdict is at the latest revision the store reports once the check has started. An admin's removal of bob is acknowledged at 5. A check that starts after that finds him gone, though its caller has never seen the admin's token. Tests G4, A5.

E40. **A floor kept with a file.** At 10 bob is a member of `file:x#viewer`, and an application keeps that token with the file. He is removed at 20. A check with floor 10, when the latest is 30, is at 30 and answers not member. Taken as exact, the token would answer member for good. Tests G4.

E46. **The latest can't be read.** Bob is removed at 20. A check with floor 10 can't read the latest. It gives an error that says to retry. When what it reads is bad data, the error says not to retry. Tests G4, G14.

E50. **Two checks at one latest.** The Check service reads the latest, 10, and gives it to two checks, one about the caller and one for the caller's question. A write at 11 lands between them. Both checks are at 10, and neither asks the store again. With a floor of 11, both would be errors. Had the service's read failed, the check it gave that to would be the error of E46, with an event. Tests G4, A5.

E22. **A write during a check.** It is stamped after `R`, since the view at `R` was complete before the check read anything, so it doesn't show in the verdict. Tests A1, G1, G4.

E33. **A write that is stored late.** One write removes bob from `team:eng#member`. It is stamped 5 and stalls on its way to the store. Another, stamped 7, is stored first. No check reads at 7 until the first write is stored too. One that did would answer that bob is a member, and a second check at 7, after the first write was stored, that he isn't. Tests G1, G2, G5, A1.

E37. **A fact stored before its relation.** `team`'s first version, which declares `member`, is stamped 5. `team:eng#member@alice` is stamped 7. A check at 7 finds alice a member. If the view at 7 could lack the version at 5, `member` would have no rule and she would be out. Tests G8, A1.

E34. **Two writes at one revision.** Two writes that overlap are both stamped 7. The view at 7 holds both. Tests A1.

E32. **`this`, removed and brought back.** `viewer` is `this`, and `file:x#viewer@mallory` is written at 12. A version at 20 makes it `owner`, and she is out. One at 30 makes it `this | owner`, and she is in again, because `viewer` was live throughout. Tests G1, G2. Whether it should is an open question.

### Failures

E23. **A failed read that doesn't matter.** One side of a union fails to read and the other holds the subject: member. One side of an intersection fails to read and the other doesn't hold the subject: not member. The excluded side of an exclusion holds the subject and the base fails to read: not member. Tests G6, G9.

E24. **A failed read that does.** The base of an exclusion holds the subject and the excluded side fails to read. An error, not member: an excluded side that couldn't be read is not an empty one. It says to retry. Tests G6, G14.

E35. **A failed read that couldn't matter, though the library can't tell.** `viewer` is `this ! (parent, q)`, no namespace declares `q`, `file:x#viewer@alice` is written, and `parent` fails to read. Whatever its facts are, they lead to nobody, so alice is a member. The reads don't decide her, since an unread `parent` counts as putting everybody in the upper bound of the excluded side. The library may give an error, which says to retry, or answer member. Tests G6, G9, G14.

E36. **A failed read that only seems not to matter.** `viewer` is `editor | (owner ! editor)`, `owner` holds alice, and `editor` fails to read. It looks as if she is a member either way: through the left side if she is in `editor`, and through the right if she isn't. But the unread fact could be `file:x#editor@file:x#viewer`, a cycle through the exclusion, and then she is contradictory. So the library gives an error, which says to retry. Tests G6, G14.

E38. **A member with no grounds to cite.** `viewer` is `(editor ! (parent, q)) | (owner & (parent, q))`, and `editor` and `q` are `this`. Facts put alice in `editor`, in `owner` and in `folder:specs#q`, nothing else is written except perhaps under `parent`, and `parent` fails to read. If `parent` leads to a `q` that holds her, the right side does too, and if not, the left side does, so she is a member either way. But if `file:x#parent@folder:specs#...` is what the read would have returned, her membership rests on that fact, and the library never saw it. No facts it did read are grounds in both cases, so it gives an error, which says to retry. Tests G2, G3, G14.

E25. **A limit passed.** A chain of facts, each leading to the next subjectset, is longer than the library follows. An error, never not member. Another path might have reached a verdict first, so whether this question gives a verdict or an error can depend on the order of evaluation. If it gives a verdict, the verdict is the same one. If it gives an error and no read failed, the error says not to retry. Tests G5, G6, G14.

E27. **The event store is down.** The library reaches a verdict and can't record it. The caller gets an error that says to retry. Tests G6, G10, G14.

E28. **Recorded, not returned.** The library stops after the event is recorded and before the caller has the result, or the acknowledgement comes after the library gave up waiting. The event stays, for a verdict nobody received. A retry makes a second event with its own id. Tests G10.

## Non-guarantees

- Nothing about what membership means. That is the caller's.
- Not that a verdict is current. It is true at `R`, and later writes may already have changed it.
- Not that a resource id still means what it did. Sungma doesn't know when a resource outside it is deleted and its id used again, and facts about the old one count for the new.
- Not that a caller learns nothing from a revision token. It moves with every write, so it shows that something was written somewhere.
- Not that two checks are at the same revision. A caller that needs a check and the work it guards to agree compares the revision tokens.
- Not that the facts are right. The library derives from what the store holds.
- Which grounds the library reaches a member verdict from when several would do.
- Why a subject is not a member. Not member has no grounds.
- What happens to an event after the event store acknowledges it. A consumer, such as an audit tool or a UEBA processor, answers for its own copy, and can check it by the ids and numbers.
- That how long a verdict takes tells the caller nothing. G11 covers what the result says.
- That a question which gave an error once will give one again, or that one which gave a verdict always will.
- How long a verdict takes, or how many reads.
- Nothing holds when a trusted assumption fails undetected. A store that breaks A1 gives wrong verdicts with real grounds.

## Choices

Decisions that could have gone another way, with what each costs, in case we change our minds.

### What the caller's revision means (G4)

**Chosen:** a floor.

| Option | For | Against |
| --- | --- | --- |
| Exactly that revision | The same question always gets the same answer. No need to ask for the latest. | A token kept with a file gives access for good to somebody who has since lost it (E40). |
| **A floor** | An old token is harmless, and a new one makes sure that a write is seen. | The library can't say what held in the past. |
| Either, by a setting | Answers both. | By a wrong setting, a caller guards access with an answer about the past. |

What held at an exact revision is another question, with another use, and isn't the library's to answer. It can use the same evaluator, since that is given `R`.

### Answering despite a failed read (G9)

**Chosen:** the library must answer when one side of a `|`, `&` or `!` settles the whole, even if the other side couldn't be read.

| Option | For | Against |
| --- | --- | --- |
| Give an error on any failed read | Simplest to build and to prove. | One slow or broken part of the store takes down checks that never depended on it. |
| **Answer when one side settles it** | Rides out most failures. It's what evaluating each side once and combining the results gives, so it costs no more reads. | Evaluation has to carry "unknown" as well as in and out. Whether a question gets a verdict can depend on which reads fail. |
| Answer whenever every possible value of the failed read gives the same verdict | Answers the most, E35 included. | Needs reasoning about everything a read might have returned, cycles included, and that is easy to get wrong (E36). In E38 the verdict would have no grounds (G3). |

An evaluator may still answer in a case like E35, since G6 allows it. It just isn't owed. In a case like E38 it may not, since no facts it read would be grounds in every case.

**Reconsider if** real failures often land in cases like E35, or carrying "unknown" proves a source of bugs.

### When an error says to retry (G14)

**Chosen:** retry when a read failed, the revision token was ahead, or the event couldn't be recorded. Otherwise don't.

| Option | For | Against |
| --- | --- | --- |
| Promise nothing | Nothing to prove. | A caller can't rely on it. It either retries what can't succeed or gives up on what would. |
| Always say to retry | Never gives up too early. | A contradictory subject or a passed limit is asked about forever, and a question that passes a limit is among the most costly. |
| **Say it by cause** | A caller can act on it without being told the cause. | The points below. |

- **It tells the caller a little.** An error that says not to retry shows that the subject is contradictory, the data is bad or a limit was passed, though not which. G11 allows it, since it is part of the result.
- **A limit isn't always permanent.** What a check meets first can depend on the order of its reads, so another try might have answered (E25). We accept that, to keep costly questions from being repeated.
- **A token can be ahead for good.** One that names no real write never comes within reach, and the library can't tell it from one that is only early. Callers should cap their retries.
- **Both kinds at once say to retry.** That can cost one more try before the lasting cause shows.

**Reconsider if** callers need to tell the causes apart, or if retries after a failed read add load to a store that is already struggling.

### What the limit counts (G17)

**Chosen:** the facts followed in a row, 100 unless the deployment sets another number.

| Option | For | Against |
| --- | --- | --- |
| Every subjectset passed through | Simple. | A chain of computed relations that Write accepts can be longer than the limit, and then no check that has to walk it gives a verdict. |
| **Facts followed in a row** | Only what the facts can make long is limited. A namespace has only so many relations, so computed ones end by themselves. | Doesn't limit how much one check reads. |
| All subjectsets evaluated | Limits the work of one check. | A member of a large, shallow set of groups gets an error because of its size. |

- **The limit is on the path the check took,** which needn't be the shortest. Among more than a hundred groups that all contain each other, a check can pass the limit though each is one fact from the rest.

**Reconsider if** large sets of groups make single checks too costly.

## Open questions

- **Whether Write warns about a cycle through an exclusion.** The library gives an error when a verdict hangs on one (E15). Write can't refuse every namespace that could form one without refusing models whose facts never do, and because each namespace is written on its own, a later version of one can complete a cycle through another. It could still warn.
- **Restoring a namespace or a relation.** A retired namespace or relation that is restored is the same one, live again, so the facts that refer to it count again, and facts about a later one of the same name don't. The epoch alone can't tell those apart once an old epoch is back, so restoring needs more than this document's rule for when a fact counts. Nothing here covers a relation that is live twice.
- **Facts under a relation that stops reading `this` (E32).** A namespace edit can hide them and a later one bring them back, without anyone writing a fact. A relation that starts to read `this` again could count as another relation.
- **Whether an event names the relations.** An event cites the facts behind a member verdict, and nothing for not member. It could also list each relation the library evaluated, by identifier and epoch. That would show what a not member rested on, and make events larger. `R` is already enough to replay the check.
- **Several questions at once.** A check of many questions at one `R` would let a caller guard one piece of work with answers that agree.
