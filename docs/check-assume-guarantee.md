---
title: Check assume-guarantee
type: note
summary: The guarantees Check owes its callers, the preconditions and assumptions each rests on, and the edge cases that test each statement.
status: evolving
---

# Check assume-guarantee

Check answers one question: is this subject a member of the closure of this subjectset? A relation's name means nothing to Check. What membership implies is the caller's conclusion. Words follow [Sungma's glossary](https://github.com/dzong-labs/Sungma/tree/main/docs/glossary), and the storage and language rules this rests on are in [Sungma's specs](https://github.com/dzong-labs/Sungma/tree/main/docs/specs).

This says what Check must do. [The proofs](../proofs/README.md) model it in Lean.

## Model

These symbols carry over to the Lean statements.

- A *revision* `R` is a position on the revision clock. Revisions are totally ordered, and writes that overlap may share one. A caller never holds a bare revision: it holds a *revision token*, which names one. The *latest* revision is the newest one the store reports, or zero before the first write. It may lag behind the newest write.
- A revision is *settled* once every write stamped at or before it is stored where Check reads. What holds at a settled revision never changes. Below, a guarantee about a settled `R` means one that was settled before the check read anything.
- *What a check read* is one snapshot: that of the writes at or before `R` its reads saw. It includes what a read that failed, or that Check skipped, would have returned. Each relation's epoch is the one recorded in the version the check read, so missing an earlier version doesn't change it.
- A *resource* `o` is `namespace:id`, such as `file:x`. A *subjectset* `n` is a resource and a relation, `o#r`, such as `file:x#viewer`. It is a name, not a set.
- A *subject* `s` is an identity, a subjectset, or a resource member such as `folder:specs#...`. Its kind is given, never guessed from its text: an identity may contain `:` or `#`, so `team:eng#member` could be the name of either.
- A *namespace version* declares relations, each a name with a *rewrite*. It holds over a *span* of revisions: from the one that wrote it up to, but not including, the one that replaced it or retired the namespace.
- A *relation* is live from the version that introduces it until a version leaves it out or its namespace is retired. Either retires the relation. A relation introduced later under the same name is another relation. Its *epoch*, the revision of the version that introduced it, tells the two apart. Every version records the epoch of each relation it declares. Retiring a namespace retires its relations, so a namespace of the same name created later has new relations. A namespace itself is only part of a resource's name.
- A *fact* binds a subject to a subjectset. It refers to relations, not to their names: to the subjectset's relation and, when the subject is a subjectset, to that one's relation too, as they were live when it was written. An identity or a resource member refers to no relation. It holds over a span, from its write to its retirement, or to the next time it is written. A fact retired and written again holds over two spans, and so does an orphaned fact written again.
- `rule R n` is the rewrite that the version of `n`'s namespace holding at `R` gives `n`'s relation. There is none when that relation isn't live at `R`.
- `facts R n` is the set of subjects bound to `n` by a fact that *counts* at `R`: its span covers `R`, and every relation it refers to is live at `R`. That's so exactly when each is declared at `R` with an epoch at or before the revision the fact was written at. A fact that refers to a retired relation is an *orphaned fact*. It never counts for a later one of the same name. A check that missed the retirement, still under way, may count it for the retired one, as G13 says.
- `C R n` is the *closure* of `n` at `R`, a set of subjects. It is empty when `n` has no rule at `R`. Otherwise it is the meaning of its rewrite at `n = o#r`:

  | Rewrite | Meaning |
  | --- | --- |
  | `this` | every subject in `facts R n`, and `C R m` for every subjectset `m` in `facts R n` |
  | `q`, computed | `C R (o#q)` |
  | `(t, q)`, fact to subjectset | `C R (p#q)` for every resource `p` that a subject in `facts R (o#t)` names |
  | `a \| b` | the subjects in either |
  | `a & b` | the subjects in both |
  | `a ! b` | the subjects in `a` and not in `b` |

  `!` binds tightest, then `&`, then `|`, and each groups from the left.

- A subject is *in* the closure of `n` at `R`, *out* of it, or *contradictory*. Without exclusions, `C R n` is the smallest set that satisfies the table, even when facts form a cycle: a subject in it is in, and any other is out. With exclusions, treat the excluded side of each `!` as a set of its own, and guess what each holds:
  1. Guess that every excluded side is empty. The smallest sets that satisfy the table under that guess leave nobody out who could be in, so they are upper bounds.
  2. Guess that each excluded side holds what its upper bound does. The smallest sets are now lower bounds: they hold nobody who could be out.
  3. Guess each excluded side from its lower bound for new upper bounds, then from those for new lower ones, until neither changes. Only finitely many facts count at `R` and only finitely many relations are live, so this ends.

  A subject in the last lower bound is in, and those subjects are `C R n`. One not in the last upper bound is out. One between the two is contradictory: its membership hangs on a cycle through an exclusion. This is the *well-founded semantics* of logic programs. When no cycle passes through an exclusion, the bounds meet and no subject is contradictory.
- A read that fails leaves what it would have returned unknown, and so does one that returns *bad data*, an item Check can't read as what it should be. To allow for that, take the same bounds, and count an unknown answer as putting nobody in a lower bound and everybody in an upper one. The check's reads *decide* `s` when it ends up in the last lower bound, and so in, or outside the last upper bound, and so out. When every read succeeds, they decide every subject that isn't contradictory.
- A *question* is a subjectset `n`, a subject `s` and, optionally, a revision token `z`, the oldest revision the caller accepts. Check takes `R`, the latest revision when it starts, reads at `R`, and produces two things: a *result*, which goes to the caller, and an *event*, which goes to the event store. Watch owns the events and decides who reads them.
- A *result* is a *verdict*, member or not member with the revision token of `R`, or an *error*, which says only whether to retry. An error is not a verdict, and a caller must never take one for not member.
- An *event* holds who asked, the question, the result, `R` when one was read, the grounds of a member verdict, and the *reasons*. For an error they are each kind of trouble the check met, whether or not it was what prevented the verdict: a failed read, bad data, a revision token ahead of the latest, or a limit. When it met none of those, the reason is a contradictory subject. For a verdict there is at most one, `not_defined`, when the question holds a namespace or relation name Sungma has no record of. Sungma keeps no record of resource ids and identities, so it can't say that of them. Each event has an id, the id of the Check process that made it, and that process's next number.
- *Evaluating* a question is what most of this document is about. The endpoint comes first, and can end a request before there is a result (G12).

## Guarantees

These are the same for every implementation. G1 and G2 are what Check exists for. The rest say when a verdict can be relied on and what comes back when there is none.

G1. **Sound.** If Check answers member at `R`, then `s` is in the closure of `n` that follows from what the check read. When `R` is settled, that is the closure of `n` at `R`. Before then, the check may have missed a write that overlapped it (A1). Rests on P1–P4, A1 and A2.

G2. **Complete.** If Check answers not member at `R`, then `s` is out of the closure of `n` that follows from what the check read, which is the closure at `R` when `R` is settled, as in G1. Rests on P1–P4, A1 and A2. When `s` is contradictory, G1 and G2 allow neither verdict, so Check gives an error.

G3. **Grounded.** Check reaches a member verdict from at least one fact, its grounds. The caller isn't given them (G11). Every ground is a fact that one of its reads returned, never one it could only suppose. Every ground counts, and given which subjects are out of each excluded side, the grounds alone put `s` in the closure of `n`. Both are so in what the check read, and so at `R` when `R` is settled, and both would be so whatever a read that failed or returned bad data should have returned, with the subjects that would then be out. The event cites the grounds. They needn't be the fewest facts that would. Rests on P1–P4, A1 and A2.

G4. **Latest.** A verdict is given at `R`, the latest revision the store reported when the check started, whatever `n` and `s` are, and names it. When `z` is ahead of `R`, Check gives an error. A caller that needs a verdict to take a write into account sends that write's token. Without one, `R` may be a little older than the newest write. Rests on no assumption.

G6. **No guesses.** Check answers only when what it read settles the verdict: if some reads failed, the verdict is the one it would give whatever they had returned. Otherwise it gives an error. It also gives an error when it passes a limit before reaching a verdict, or when the verdict hangs on a detected violation of a precondition or an assumption, or when its event can't be recorded. Rests on no assumption.

G7. **Ends.** Every question ends in a verdict or an error, whatever cycles the facts form. Only finitely many facts count at `R` and only finitely many relations are live, so a check that follows no subjectset twice runs out of them. Rests on A3.

G9. **Decides.** Check gives a verdict when its reads decide `s`, `z` isn't ahead of `R`, it passes no limit, and the event is recorded. A failed read is not by itself a reason for an error: when one side of a `|`, `&` or `!` settles the whole, it doesn't matter that the other couldn't be read (E23). Nor is meeting a cycle through an exclusion: only a contradictory subject is. Without this, a Check that always gave an error would meet every other guarantee. Rests on P1–P4, A1 and A2.

G10. **Recorded.** Before a verdict is returned, an event that agrees with it has been recorded. An error has an event too, unless recording is what failed. An event can exist for a result the caller never received, because Check stopped, or gave up on recording, in between. A process's numbers have no gaps except where an event wasn't recorded, or is still being recorded, so a missing event shows, unless every later event of that process is missing too. Rests on A4.

G11. **Tells the caller no more than the result.** The result carries no grounds and no reasons. A verdict on a name Sungma has no record of is not member, the same as for any subject that is out, so not member never tells the caller which names exist. Another answer can: member shows that the relation exists, and an error that says not to retry shows that something is stored under the name. Only a caller who may ask about it gets that far (G12). Rests on no assumption.

G12. **Asks first.** The endpoint evaluates a question only for a caller who may ask it. Whether they may is a question of its own, on Sungma's own relations, evaluated without asking again.
- Both are evaluated at the same `R`, from one snapshot, so nobody gets a verdict once the write that retired their right to ask has been acknowledged and `R` takes it in. A retirement that overlaps the check may be missed, as in E33.
- A right to ask is a right to ask about one relation, not about a name. It doesn't pass from a retired relation to a later one of the same name.
- Only member lets the caller through. Not member and an error both refuse, and the refusal is the same for both and whether or not the names exist.
- A question that breaks the grammar or a length limit is refused before that, and the caller may be told why. A name with no live relation isn't a fault of that kind.

Rests on P1–P4, A1 and A2.

G14. **Says when to retry.** An error says to retry exactly when a read failed, `z` was ahead of `R`, or the event couldn't be recorded. Each of those can clear by itself. Otherwise the error came from a contradictory subject, bad data or a limit, and it says not to retry. A contradictory subject or bad data stays until somebody writes, and a limit is likely to be passed again (E25). When both kinds happened, it says to retry, since the next try may read what this one couldn't. Rests on no assumption.

### Derived

These follow from the guarantees above, so they are proved once, and no implementation proves them again.

G5. **Repeatable.** Any two verdicts on the same `n` and `s` at the same settled `R` are equal, whichever Check answers, and in whatever order or however concurrently it evaluates. One of them may be an error instead. Before `R` is settled they can differ (E33). Follows from G1 and G2 for both verdicts, since no subject is both in and out, and from A2, which keeps the closure at `R` the same for both.

G8. **Takes a write into account.** Suppose a write at `w` has been acknowledged, and a question carries its revision token. A verdict is then given at some `R ≥ w`, from reads that saw the write: the facts the write added count, those it retired don't, and its namespace versions hold, unless a later write, up to `R`, changed them. Follows from G1, G2 and G4, and from P5. This is what a caller uses Check for after a change.

G13. **Retired for good.** At a settled `R`, a fact never counts for a relation other than the ones it refers to. Once one of them is retired, nothing written under the same name later makes the fact count again, on either side of an exclusion, short of writing the fact itself again. Before `R` is settled, that holds for every check that read a version of the relation's namespace from its retirement on. A check that missed all of those, which it can only while they are unacknowledged, may still count the fact (E39). Likewise, a check that sees a fact still under way, but not the versions that retired an earlier relation of the same name and introduced the one the fact refers to, may count it for the earlier one. The stored data holds this: the revision a fact was written at, against each relation's epoch, says which relation it refers to and not only its name (P3). Follows from G1 and G2 and from when a fact counts.

## Preconditions

These are about what Write stores and when it acknowledges, whichever evaluator or store Check uses. They are stated once, like the guarantees. Each is *trusted* or *detectable*, as the assumptions are.

P1. **Valid namespaces.** Every stored namespace version is one Write accepted: its rewrites are finite, every relation a rewrite uses on its own resource is declared, and its epochs are right. Write also refuses a cycle made only of computed relations, such as `"viewer": "owner ! viewer"`, so a cycle through an exclusion always passes through a fact. Detectable in part: a version Check can't read as a namespace is bad data, and so is one where a declared relation has no epoch or an undeclared one has one, or where an epoch is later than the version. Any other wrong epoch is trusted.

P2. **Stable names.** Where Write stores names as ids, each name has one id and each id one name, and neither is ever reassigned. Trusted.

P3. **Valid facts.** Every stored fact is one Write accepted. Everything it refers to was live at the revision it was written at, and its relation's constraints admitted the subject. The store has the revision it was written at, which with the epochs tells which relation of a name it refers to, and has that right. Its spans don't overlap. Detectable in part: an item Check can't read as a fact is bad data, and so is a fact that doesn't say when it was written. The rest is trusted.

P4. **Whole writes.** A write takes one revision, and is stored whole at that revision or not at all. A write that starts after another was acknowledged takes a later revision. A write that touches the same fact or namespace as one already stored at its revision or later is refused, or takes a revision after it, so a write that lands late never undoes a newer one. The same goes for a fact and a version of a namespace whose relation it refers to, whichever is written second, so a retirement that lands late can't leave behind a fact checked against what it retired. One write doesn't both add and retire the same fact, or hold two versions of one namespace. Other writes that overlap may take the same revision, and a snapshot there holds them all. Trusted.

P5. **Acknowledged means readable.** Write acknowledges a write only once every read at its revision or later sees it, along with the namespace versions its facts were checked against. Without those, a reader could see an acknowledged fact and not the relation it's about (E37). The waiting is done by the write, so that reads can be fast. Trusted. Commit-wait gives the order in P4, and doesn't by itself give this: it waits for clocks, not for copies of the data to catch up.

## Assumptions

A1, A2, A3 and A5 are about the store Check reads from, and A3 and A4 about the store it records events in, so each store has to be shown to meet its own. None of them names a product. Each is either *trusted* (Check cannot see it fail; a failure can break a guarantee silently) or *detectable* (Check can see some failures, and must then give no verdict that hangs on one, per G6). An implementation that needs more, such as one with a cache, adds its own here and says which guarantees rest on it. Check reads through two readers, and what each must do for A1 to A3 to hold is in a document of its own: [`RelationReader`](relation-reader-assume-guarantee.md) and [`FactReader`](fact-reader-assume-guarantee.md).

A1. **Exact reads.** Every read in one check is made at that check's `R`, and a read that succeeds returns exactly the facts and the namespace version whose spans cover `R`. It may miss a write that hadn't been acknowledged when the check started, unless `R` was settled by then, or a fact written at or before `R` and acknowledged before the check started was checked against it (P5). It never misses an acknowledged one. All the reads of one check, those for G12 included, see a write whole or not at all: if one read misses it, they all do. Looking up a name is a read too: when it finds no id, no namespace version at or before `R` uses the name, with the same exception. Trusted.

A2. **Revisions settle.** Every revision is settled in the end, and from then on what holds at it is fixed. Trusted.

A3. **Reads and recording end.** Every read, and every attempt to record an event, succeeds or fails in bounded time. Trusted. Used only for G7.

A4. **Durable events.** Once the event store acknowledges an event, the event is never lost or changed. Trusted, but a lost event shows as a gap, as far as G10 says. Standard output doesn't meet this: a crash loses what is buffered, and a collector can lose lines without Check knowing. It is for development only.

A5. **The latest catches up.** The latest revision the store reports reaches or passes that of every stored write in the end. Trusted. No guarantee rests on it, but without it a retry might never help E20.

A cycle through an exclusion is not assumed away. Check gives an error when the verdict hangs on one, so G1 and G2 hold whatever the facts are.

| Guarantee | Rests on |
| --- | --- |
| G1 | P1–P4, A1, A2 |
| G2 | P1–P4, A1, A2 |
| G3 | P1–P4, A1, A2 |
| G4 | none |
| G5 | P1–P4, A1, A2 |
| G6 | none |
| G7 | A3 |
| G8 | P1–P5, A1, A2 |
| G9 | P1–P4, A1, A2 |
| G10 | A4 |
| G11 | none |
| G12 | P1–P4, A1, A2 |
| G13 | P1–P4, A1, A2 |
| G14 | none |

## Proofs and tests

- **Evaluators and stores are proved apart.** An evaluator is a pure function from a question, `R` and what each read at `R` gave, a failure included, to a result and an event. It is proved to meet G1–G3, G6, G7, G9, G11 and its part of G14 over any store that meets A1–A3. A store is shown to meet its assumptions on its own. A new cache or database then leaves the evaluator's proof alone, and a new evaluator leaves the stores' alone.
- **The rest is a small piece around the evaluator.** It takes the latest revision (G4), asks whether the caller may ask (G12), and records the event before it returns the result, or returns an error when it can't (G6, G10, G14).
- **The limits are proved too.** E15 and E19 become theorems: no closure satisfies E15's facts, and mixed snapshots can give a verdict true at no revision.
- **Replay** evaluates a recorded question again at its recorded `R`. If `R` wasn't settled when the check ran, replay can give another verdict (E33). It isn't a check, since a check is always at the latest revision.
- **Property tests** compare Check with a slow reference evaluator that follows the model step by step, on random facts and rewrites, cycles included.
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

E9. **No live relation.** The closure is empty: not a member. If Sungma has no record of the name at all, evaluation still gives not member, and the event says `not_defined`. A retired relation or namespace is one Sungma has a record of. Tests G2, G11.

E10. **No live relation on the excluded side.** An excluded side with no live relation is empty, so it takes nothing away. Retiring a relation the excluded side draws on can therefore add members to the whole. Tests G1.

E11. **Before the first write.** Every closure is empty. Tests G2.

### Cycles

E12. **Subjectsets in a ring.** `team:a#member@team:b#member` and `team:b#member@team:a#member`, and nobody else. Write can be told to refuse such a ring, but isn't always. No identity is a member of either, and the check ends. If `team:b#member` also holds alice, she is a member of both. Tests G1, G2, G7.

E13. **Folders in a ring.** Two folders, each the other's parent. The same as E12, through `(parent, viewer)`. Tests G2, G7.

E14. **A ring on the excluded side.** `file:x#banned@team:a#member`, with E12's empty ring. The cycle doesn't pass through the exclusion, so the ring's closure is defined. It holds no identity, so no identity is excluded. Tests G1, G7.

E15. **A cycle through an exclusion.** `file:x#viewer@alice` and `file:x#banned@file:x#viewer`. Alice is in `viewer` exactly when she isn't in `banned`, and in `banned` exactly when she is in `viewer`. No set satisfies the table, she is contradictory in both, and Check gives an error for either. Not member of both would be false: if she isn't in `banned`, the table puts her in `viewer`. Asking again changes nothing, so the error says not to retry. Tests G1, G2, G6, G14.

E16. **The same facts, another subject.** Under E15's facts, bob is bound by no fact. He isn't in the base of `viewer`'s exclusion, so he is out of it however the excluded side comes out: not a member. The cycle doesn't touch his verdict. Tests G2, G6, G9.

E26. **A cycle through an exclusion that a fact settles.** Add `file:x#banned@alice` to E15's facts. She is now in `banned` outright, so she is out of `viewer`, though evaluating either can still meet the cycle. Check must answer both. Tests G1, G2, G9.

### Revisions

E17. **The ends of a span.** A fact written at 10 and retired at 20 counts at 10 and at 19, and not at 9 or 20. Tests G1, G2.

E18. **A retired relation and a later one of the same name.** A fact is written at 12. Its relation is retired at 20, and another of the same name is introduced at 30. The fact counts at 15, and not at 25 or 35: it refers to the first relation. Tests G13.

E29. **A subject whose relation is retired.** `file:x#viewer@team:eng#member` is written at 12. `team` retires `member` at 20 and introduces another `member` at 30, and `team:eng#member@mallory` is written at 31. At 35 the first fact is orphaned, so neither mallory nor `team:eng#member` is in `file:x#viewer`. `file:x#viewer@team:eng#member` written again at 36 closes the first span and opens another. That one refers to the second `member`, and counts. The same holds when both relations are in one namespace, and on the excluded side of a `!`, where an orphaned fact can add members. Tests G13, P3.

E39. **A retirement still under way.** In E29, say the writes at 20, 30 and 31 are stamped but not yet acknowledged. A check at 35 may miss them all, and then it still counts the first fact, as if `member` had never been retired. If it misses only the one at 20, the version at 30 records `member`'s epoch as 30, and the fact doesn't count. Once the write at 20 or the one at 30 is acknowledged, no later check at its revision or after counts the fact as written at 12. Tests G13, A1.

E30. **A parent's namespace is retired.** `file:x#parent@folder:specs#...` is written at 12, `folder` is retired at 20, and `folder` is created again at 30 with a new `viewer`. The fact counts throughout: a resource member is a resource, and refers to no relation of its namespace. At 25 it leads nowhere, because `folder` has no `viewer`. At 35 it leads to the new `viewer`, as it would to any `viewer` live then. Tests P3.

E19. **Two moments in one check.** At 10 alice is removed from `team:eng#member`, and the write is acknowledged. At 11 `file:x#viewer@team:eng#member` is written. A check at 11 that reads the new fact but `team:eng#member` as it was at 9 answers member, and alice was never one at any revision. A1 rules it out. Had the two writes overlapped, a check could miss the first and see the second, as in E33. Tests A1.

E20. **A revision token ahead of the latest.** An error, never a verdict at an older revision. It can happen to a good token while the latest the store reports is behind, and then a retry clears it, so the error says to retry. Tests G4, G8, G14, A5.

E21. **No revision token.** The verdict is at the latest revision the store reports, as it is with one. A token never makes Check read an older revision. Tests G4.

E22. **A write during a check.** A write stamped after `R` doesn't show in the verdict. One stamped at or before `R` that is stored during the check may or may not, but all of it does or none. Tests A1, G1, G4.

E31. **A right to ask, lost.** Mallory may ask about `file:x#viewer` until 101, when that right is retired. At 102 bob is added. If her right were evaluated at 100 and the question at 102, she would learn something written after she lost the right. Both are evaluated at one `R` from one snapshot, so she is answered at 100 or refused. If the two writes overlapped, a check could miss the first, as in E33. Tests G12.

E33. **A write that is stored late.** One write removes bob from `team:eng#member`. It is stamped 5 and stalls on its way to the store. Another, stamped 7, is stored and acknowledged. A check at 7 answers that bob is a member. The first write is then stored, and a second check at 7 answers that he isn't. The two writes overlapped, so neither verdict missed an acknowledged write. [Sungma's clock spec](https://github.com/dzong-labs/Sungma/blob/main/docs/specs/clock.md#overlapping-writes) accepts this. Tests G1, G2, G5, A1, A2.

E37. **A fact that relies on a write still under way.** `team`'s first version, which declares `member`, is stamped 5 and stored, but not yet acknowledged. `team:eng#member@alice` is checked against it, stamped 7 and acknowledged. A check at 7 with that token must find alice a member. If it could miss the version at 5, as it may miss other writes under way, `member` would have no rule and she would be out. P5 rules that out: the fact isn't acknowledged until the version can be read too. Tests G8, P5.

E34. **Two writes at one revision.** Two writes that overlap are both stamped 7. Once 7 is settled, both hold there. Tests P4.

E32. **`this`, removed and brought back.** `viewer` is `this`, and `file:x#viewer@mallory` is written at 12. A version at 20 makes it `owner`, and she is out. One at 30 makes it `this | owner`, and she is in again, because `viewer` was live throughout. Tests G1, G2. Whether it should is an open question.

### Failures

E23. **A failed read that doesn't matter.** One side of a union fails to read and the other holds the subject: member. One side of an intersection fails to read and the other doesn't hold the subject: not member. The excluded side of an exclusion holds the subject and the base fails to read: not member. Tests G6, G9.

E24. **A failed read that does.** The base of an exclusion holds the subject and the excluded side fails to read. An error, not member: an excluded side that couldn't be read is not an empty one. It says to retry. Tests G6, G14.

E35. **A failed read that couldn't matter, though Check can't tell.** `viewer` is `this ! (parent, q)`, no namespace declares `q`, `file:x#viewer@alice` is written, and `parent` fails to read. Whatever its facts are, they lead to nobody, so alice is a member. The reads don't decide her, since an unread `parent` counts as putting everybody in the upper bound of the excluded side. Check may give an error, which says to retry, or answer member. Tests G6, G9, G14.

E36. **A failed read that only seems not to matter.** `viewer` is `editor | (owner ! editor)`, `owner` holds alice, and `editor` fails to read. It looks as if she is a member either way: through the left side if she is in `editor`, and through the right if she isn't. But the unread fact could be `file:x#editor@file:x#viewer`, a cycle through the exclusion, and then she is contradictory. So Check gives an error, which says to retry. Tests G6, G14.

E38. **A member with no grounds to cite.** `viewer` is `(editor ! (parent, q)) | (owner & (parent, q))`, and `editor` and `q` are `this`. Facts put alice in `editor`, in `owner` and in `folder:specs#q`, nothing else is written except perhaps under `parent`, and `parent` fails to read. If `parent` leads to a `q` that holds her, the right side does too, and if not, the left side does, so she is a member either way. But if `file:x#parent@folder:specs#...` is what the read would have returned, her membership rests on that fact, and Check never saw it. No facts it did read are grounds in both cases, so it gives an error, which says to retry. Tests G2, G3, G14.

E25. **A limit passed.** A chain of subjectsets is longer than Check follows. An error, never not member. Another path might have reached a verdict first, so whether this question gives a verdict or an error can depend on the order of evaluation. If it gives a verdict, the verdict is the same one. If it gives an error and no read failed, the error says not to retry. Tests G5, G6, G14.

E27. **The event store is down.** Check reaches a verdict and can't record it. The caller gets an error that says to retry. Tests G6, G10, G14.

E28. **Recorded, not returned.** Check stops after the event is recorded and before the caller has the result, or the acknowledgement comes after Check gave up waiting. The event stays, for a verdict nobody received. A retry makes a second event with its own id. Tests G10.

## Non-guarantees

- Nothing about what membership means. That is the caller's.
- Not how old `R` is when a question carries no token.
- Not that a verdict is current. It is true of what the check read, and later writes may already have changed it.
- Not that the subject is who the caller says. Check answers about the subject it is given.
- Not that a resource id still means what it did. Sungma doesn't know when a resource outside it is deleted and its id used again, and facts about the old one count for the new.
- Not that a caller learns nothing from a revision token. It moves with every write, so it shows that something was written somewhere.
- Not that two checks are at the same revision. A caller that needs its checks, or a check and the work it guards, to agree compares the revision tokens, which is enough once that revision is settled.
- Not that a verdict's token covers everything that verdict saw. A check may see a write that isn't acknowledged yet, and a later check with its token may miss it.
- Not that the facts are right. Check derives from what was written.
- Which grounds Check reaches a member verdict from when several would do.
- Why a subject is not a member. Not member has no grounds.
- What happens to an event after the event store acknowledges it. A consumer, such as an audit tool or a UEBA processor, answers for its own copy, and can check it by the ids and numbers.
- That how long a verdict takes tells the caller nothing. G11 covers what the result says.
- That a question which gave an error once will give one again, or that one which gave a verdict always will.
- How long a verdict takes, or how many reads.
- Nothing holds when a trusted assumption fails undetected. A store that breaks A1 gives wrong verdicts with real grounds.

## Choices

Decisions that could have gone another way, with what each costs, in case we change our minds.

### Answering despite a failed read (G9)

**Chosen:** Check must answer when one side of a `|`, `&` or `!` settles the whole, even if the other side couldn't be read.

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
- **A token can be ahead for good.** One that names no real write never comes within reach, and Check can't tell it from one that is only early. Callers should cap their retries.
- **Both kinds at once say to retry.** That can cost one more try before the lasting cause shows.

**Reconsider if** callers need to tell the causes apart, or if retries after a failed read add load to a store that is already struggling.

## Open questions

- **Whether Write warns about a cycle through an exclusion.** Check gives an error when a verdict hangs on one (E15). Write can't refuse every namespace that could form one without refusing models whose facts never do, and because each namespace is written on its own, a later version of one can complete a cycle through another. It could still warn.
- **What the limit counts.** A limit on subjectsets passed through, such as 100, can be shorter than a chain of computed relations that Write accepts, such as 500, and then a check that has to walk one can never answer. The proposal is to count only steps that read facts. Work can also grow with the number of paths, so total work may need a limit of its own.
- **Restoring a namespace or a relation.** A retired namespace or relation that is restored is the same one, live again, so the facts that refer to it count again, and facts about a later one of the same name don't. The epoch alone can't tell those apart once an old epoch is back, so restoring needs more than this document's rule for when a fact counts. Nothing here covers a relation that is live twice.
- **Facts under a relation that stops reading `this` (E32).** A namespace edit can hide them and a later one bring them back, without anyone writing a fact. A relation that starts to read `this` again could count as another relation.
- **Protecting new content.** An admin's removal of bob is acknowledged at 5. Alice then saves new content, and her check carries no token, since she never saw the admin's. If the latest the store reports is behind, that check is at 3, and the token she stores with the content is older than the removal. A check with it can be at 4 and answer that bob is a member. The proposal is that the check made when content is saved asks for a current latest, and the rest stay fast.
- **How other services evaluate.** Write, Read and the endpoint itself guard their work with questions on Sungma's own relations, which no caller may ask about through the endpoint. They need a way to evaluate without it, such as a library or a private route.
- **Guarding a read of the past.** A check is always at the latest revision, and Sungma's authorization spec authorizes a read at the snapshot it reads. The proposal is to authorize at the latest, so someone who has lost access can't read history.
- **Events for refused requests.** Whether a malformed question, or a caller who may not ask, leaves an event. Nor is it settled whether evaluating the right to ask leaves an event of its own.
- **When the right to ask can't be settled.** A failed read while evaluating the right refuses the caller, and the refusal doesn't say to retry, though a retry might let them through. The same happens to a right granted after the latest revision the store reports, even if the caller's token is newer, since the right is evaluated before the token is looked at. Saying to retry would help that caller, but would tell apart refusals that G12 keeps the same. Nor is it settled what the caller gets when the latest revision itself can't be read.
- **Looking up names for `not_defined`.** Finding out whether Sungma has a record of a name can take a read that the verdict didn't need. What the event says when that read fails, and whether a record made after `R` counts, aren't settled.
- **Whether an event names the relations.** An event cites the facts behind a member verdict, and nothing for not member. It could also list each relation Check evaluated, by identifier and epoch. That would show what a not member rested on, and make events larger. `R` is already enough to replay the check.
- **Who the subject can be at the endpoint.** Whether a caller may name any subject, or must present the subject's own token. If any, a caller can get round G12: she points a fact of her own at a set she may not ask about, `file:mine#viewer@team:payroll#member`, and asks whether bob is in `file:mine#viewer`. With a token, she can ask only about people who gave her theirs.
- **Whether a check runs only at a closed revision.** A revision is *closed* once every write stamped at or before it has landed or never will. At a closed `R` a check misses nothing and sees nothing arrive, so both readers see the same writes, and every "until `R` is settled" exception in these documents goes away. Writes may still overlap, land in any order and share a revision. It takes one more promise from Write: a write is acknowledged only once its revision is closed. The latest revision then means the newest closed one, not the newest write. An acknowledgement can be held up by a slower write with an earlier stamp. There are three ways to know what is closed:

  | Way | How | Cost |
  | --- | --- | --- |
  | An in-flight table | Each write registers before it is stamped and is removed once it lands. The closed revision is just below the oldest entry. | A writer that crashes leaves its entry behind. Entries have to expire, and an expired write has to be kept from landing. |
  | A floor | One number, raised every so often. Each write's transaction checks that its stamp is above it, so nothing at or before the floor can land. | A write waits for the next raise before it is acknowledged. Many transactions checking one row may contend for it. |
  | A head row | Every write moves one row, on condition that nobody moved it first. | Writes line up for that row. |

- **What the caller's revision means.** G4 takes it as a minimum and answers at the latest. The alternative is to answer at exactly the caller's `R`, and at the latest only when the caller gives none. An `R` past the latest bound of the clock's reading is then invalid, since every acknowledged write is before it. An exact `R` can be checked again with the same answer. But an old one gives an old answer: a caller who saves a revision with a file, and always checks at it, never sees a later retirement. G4, G8, G12, E20, E21 and E31 would change.
- **Which revision the right to ask is evaluated at.** If the caller's `R` is exact, someone who has lost the right could send an `R` from before they lost it. Evaluating the right at the latest revision, and the question at the caller's `R`, prevents that. It takes a read of the latest revision even when the caller gives one.
