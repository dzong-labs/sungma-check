---
title: Assume-guarantee
type: note
summary: The guarantees Check owes its callers, the preconditions and assumptions each rests on, and the edge cases that test each statement.
status: evolving
---

# Assume-guarantee

Check answers one question: is this subject a member of the closure of this subjectset? A relation's name means nothing to Check. What membership implies is the caller's conclusion. Words follow [Sungma's glossary](https://github.com/dzong-labs/Sungma/tree/main/docs/glossary), and the storage and language rules this rests on are in [Sungma's specs](https://github.com/dzong-labs/Sungma/tree/main/docs/specs). The rule on a subject's epoch, below, isn't in those specs yet ([Sungma #168](https://github.com/dzong-labs/Sungma/issues/168)).

This says what Check must do. No code here meets it yet.

## Model

These symbols carry over to the Lean statements.

- A *revision* `R` names one moment in the history of writes. Revisions are totally ordered. The *latest* revision is that of the last committed write, or zero before the first. A caller never holds a bare revision: it holds a *revision token*, which names one.
- A *resource* `o` is `namespace:id`, such as `file:x`. A *subjectset* `n` is a resource and a relation, `o#r`, such as `file:x#viewer`. It is a name, not a set.
- A *subject* `s` is an identity, a subjectset, or a resource member such as `folder:specs#...`. Its kind is given, never guessed from its text: an identity may contain `:` or `#`, so `group:eng#member` could be the name of either.
- A *namespace version* holds over a *span* of revisions: from the one that wrote it up to, but not including, the one that replaced it or retired the namespace. It gives each relation it declares a *rewrite* and an *epoch*, the revision the relation was last introduced at. A version that keeps a relation keeps its epoch. One that adds it, or declares it again after a drop or a retirement, moves the epoch to its own revision. The namespace has an epoch too, the revision it was last created at.
- A *fact* binds a subject to a subjectset. It holds over a span the same way, from its write to its retirement. A fact written again after it was retired holds over a second span, and so does one written again when its open span no longer counts (P3). Each span records the *subject's epoch* as it was when the span opened: for a subjectset, its relation's epoch; for a resource member, its namespace's epoch; for an identity, none.
- `rule R n` is the rewrite that the version of `n`'s namespace holding at `R` gives `n`'s relation. There is none when no version holds at `R`, or the one that does doesn't declare the relation.
- `facts R n` is the set of subjects bound to `n` by a fact that *counts* at `R`. A fact counts when its span covers `R`, `rule R n` exists, the span opened at or after the epoch of `n`'s relation, and the subject's epoch at `R` is still the one the span recorded. A fact stops counting when what it points at is dropped or retired, and doesn't count again when someone introduces the same name anew.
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

- A subject is *in* the closure of `n` at `R`, *out* of it, or *contradictory*. Without exclusions, `C R n` is the smallest set that satisfies the table, even when facts form a cycle: a subject in it is in, and any other is out. With exclusions, treat the right side of each `!` as a set of its own, and guess what each holds:
  1. Guess that every right side is empty. The smallest sets that satisfy the table under that guess leave nobody out who could be in, so they are upper bounds.
  2. Guess that each right side holds what its upper bound does. The smallest sets are now lower bounds: they hold nobody who could be out.
  3. Guess each right side from its lower bound for new upper bounds, then from those for new lower ones, until neither changes. Only finitely many facts count at `R`, so this ends.

  A subject in the last lower bound is in, and those subjects are `C R n`. One not in the last upper bound is out. One between the two is contradictory: its membership hangs on a cycle through an exclusion. This is the *well-founded semantics* of logic programs. When no cycle passes through an exclusion, the bounds meet and no subject is contradictory.
- A *question* is a subjectset `n`, a subject `s` and, optionally, a revision token `z`, the oldest revision the caller accepts. Check takes `R`, the latest revision when it starts, and produces two things: a *result*, which goes to the caller, and an *event*, which goes to the event store. Watch owns the events and decides who reads them.
- A *result* is an *answer*, member or not member with the revision token of `R`, or an *error*, which says only whether to retry. An error is not an answer, and a caller must never take one for not member.
- An *event* holds who asked, the question, the result, `R` when one was read, the grounds of a member answer, and the *reason*. For an error the reason is what prevented an answer: a failed read, a contradictory subject, bad data, a revision token ahead of the latest, or a limit. For an answer it says `not_defined` when the question holds a namespace or relation name Sungma has no record of. Sungma keeps no record of resource ids and identities, so it can't say that of them. Each event has an id, the id of the Check process that made it, and that process's next number.
- *Evaluating* a question is what most of this document is about. The endpoint comes first, and can end a request before there is a result (G12).

## Guarantees

These are the same for every implementation. G1 and G2 are what Check exists for. The rest say when an answer can be relied on and what comes back when there is none.

G1. **Sound.** If Check answers member at `R`, then `s` is in the closure of `n` at `R`. Rests on P1–P4, A1 and A2.

G2. **Complete.** If Check answers not member at `R`, then `s` is out of the closure of `n` at `R`. Rests on P1–P4, A1 and A2. When `s` is contradictory, G1 and G2 allow neither answer, so Check gives an error.

G3. **Grounded.** Check reaches a member answer from at least one fact, its grounds. The caller isn't given them (G11). Every ground counts at `R`, and the event cites them. Given which subjects are out of each right side at `R`, the grounds alone put `s` in the closure of `n`. Rests on P1–P4, A1 and A2.

G4. **Latest.** An answer is given at `R`, the latest revision when the check started, whatever `n` and `s` are, and names it. `R` is no older than any write acknowledged before then. When `z` is ahead of `R`, Check gives an error. Rests on A5 for how recent `R` is, and otherwise on no assumption.

G6. **No guesses.** Check answers only when what it read settles the answer: if some reads failed, the answer is the one it would give whatever they had returned. Otherwise it gives an error. It also gives an error when it passes a limit before reaching an answer, or when the answer hangs on a detected violation of a precondition or an assumption, or when its event can't be recorded. Rests on no assumption.

G7. **Ends.** Every question ends in an answer or an error, whatever cycles the facts form. Rests on A3.

G9. **Decides.** Check gives an answer when `s` is in or out of the closure of `n` at `R`, `z` isn't ahead of `R`, no read fails, it detects no bad data, it passes no limit, and the event is recorded. Meeting a cycle through an exclusion is not by itself a reason for an error: only a contradictory subject is. Without this, a Check that always gave an error would meet every other guarantee. Rests on P1–P4, A1 and A2.

G10. **Recorded.** Before an answer is returned, an event that agrees with it has been recorded. An error has an event too, unless recording is what failed. An event can exist for a result the caller never received, because Check stopped, or gave up on recording, in between. A process's numbers have no gaps except where an event wasn't recorded, so a missing event shows, unless every later event of that process is missing too. Rests on A4.

G11. **Tells the caller no more than the result.** The result carries no grounds and no reason. A name Sungma has no record of gets not member, the same as any other subject that is out, so the caller can't use Check to find out which names exist. Rests on no assumption.

G12. **Asks first.** The endpoint evaluates a question only for a caller who may ask it. Whether they may is a question of its own, on Sungma's own relations, evaluated without asking again.
- Both are evaluated at the same `R`, so nobody gets an answer at a revision where they may not ask.
- The question names the current creation of a namespace or relation at `R`, never only its name, so a right to ask about a retired namespace doesn't pass to a new one of the same name.
- Only member lets the caller through. Not member and an error both refuse, and the refusal is the same for both and whether or not the names exist.
- A question that breaks the grammar or a length limit is refused before that, and the caller may be told why. An undeclared name isn't a fault of that kind.

Rests on P1–P4, A1 and A2.

### Derived

These follow from the guarantees above, so they are proved once, and no implementation proves them again.

G5. **Repeatable.** Any two answers to the same `n` and `s` at the same `R` are equal, whenever they are asked, whichever Check answers, and in whatever order or however concurrently it evaluates. One of them may be an error instead. Follows from G1 and G2 for both answers, since no subject is both in and out, and from A2, which keeps the closure at `R` the same for both.

G8. **Takes a write into account.** Suppose a write commits at `w`, and a question carries its revision token. An answer is then the membership at some `R ≥ w`, where every fact the write added counts, even one that was already stored, those it retired don't, and its namespace versions hold, unless a later write, up to `R`, changed them. Follows from G1, G2 and G4. This is what a caller uses Check for after a change.

## Preconditions

These are about what Write stores, whichever evaluator or store Check uses. They are stated once, like the guarantees. Each is *trusted* or *detectable*, as the assumptions are.

P1. **Valid namespaces.** Every stored namespace version is one Write accepted: its rewrites are finite, every relation a rewrite uses on its own resource is declared, and its epochs are right. Write also refuses a cycle made only of computed relations, such as `"viewer": "owner ! viewer"`, so a cycle through an exclusion always passes through a fact. Detectable in part: a version Check can't read as a namespace is bad data, and so is one that has no epoch of its own, where a declared relation has no epoch or an undeclared one has one, or where an epoch is later than the version. Any other wrong epoch is trusted.

P2. **Stable names.** Where Write stores names as ids, each name has one id and each id one name, and neither is ever reassigned. Trusted.

P3. **Valid facts.** Every stored fact is one Write accepted. When a span opened, its relation was declared, the subject's relation was declared or, for a resource member, its namespace existed, and the relation's constraints admitted the subject. Each span records its subject's epoch rightly, and a fact's spans don't overlap. Writing a fact whose open span no longer counts, by its relation's epoch or its subject's, closes that span and opens a new one, so a fact that was just written counts. Detectable in part: an item Check can't read as a fact is bad data, and so is a span with a subjectset or a resource member and no epoch for it. The rest is trusted.

P4. **Whole writes.** A write takes one revision, later than every revision before it, and is there whole at that revision or not at all. Trusted.

## Assumptions

A1, A2, A3 and A5 are about the store Check reads from, and A3 and A4 about the store it records events in, so each store has to be shown to meet its own. None of them names a product. Each is either *trusted* (Check cannot see it fail; a failure can break a guarantee silently) or *detectable* (Check can see some failures, and must then give an error, per G6). An implementation that needs more, such as one with a cache, adds its own here and says which guarantees rest on it.

A1. **Exact reads.** Every read in one check is made at that check's `R`, and a read that succeeds returns exactly the facts and the namespace version whose spans cover `R`. Looking up a name is a read too: when it finds no id, no namespace version at or before `R` uses the name. A store may be behind, but not by different amounts in different reads: missing a write from at or before `R` breaks this, whether the read came from a replica, a cache or the primary. A store whose reads can lag has to know when one is complete up to `R`, and fail it otherwise. Trusted.

A2. **Settled past.** Once the store has reported `R` as the latest revision, no later write commits at or before `R`. What holds at `R` is then fixed, during a check at `R` and after it. Trusted.

A3. **Reads and recording end.** Every read, and every attempt to record an event, succeeds or fails in bounded time. Trusted. Used only for G7.

A4. **Durable events.** Once the event store acknowledges an event, the event is never lost or changed. Trusted, but a lost event shows as a gap, as far as G10 says. Standard output doesn't meet this: a crash loses what is buffered, and a collector can lose lines without Check knowing. It is for development only.

A5. **Current latest.** The latest revision the store reports is no older than any write acknowledged before it was asked, or any revision a check has already answered at. Trusted.

A cycle through an exclusion is not assumed away. Check gives an error when the answer hangs on one, so G1 and G2 hold whatever the facts are.

| Guarantee | Rests on |
| --- | --- |
| G1 | P1–P4, A1, A2 |
| G2 | P1–P4, A1, A2 |
| G3 | P1–P4, A1, A2 |
| G4 | A5 |
| G5 | P1–P4, A1, A2 |
| G6 | none |
| G7 | A3 |
| G8 | P1–P4, A1, A2 |
| G9 | P1–P4, A1, A2 |
| G10 | A4 |
| G11 | none |
| G12 | P1–P4, A1, A2 |

## Proofs and tests

- **Evaluators and stores are proved apart.** An evaluator is a pure function from a question, `R` and what each read at `R` gave, a failure included, to a result and an event. It is proved to meet G1–G3, G6, G7, G9 and G11 over any store that meets A1–A3. A store is shown to meet its assumptions on its own. A new cache or database then leaves the evaluator's proof alone, and a new evaluator leaves the stores' alone.
- **The rest is a small piece around the evaluator.** It takes the latest revision (G4), asks whether the caller may ask (G12), and records the event before it returns the result, or returns an error when it can't (G6, G10).
- **The limits are proved too.** E15 and E19 become theorems: no closure satisfies E15's facts, and mixed snapshots can give an answer true at no revision.
- **Replay** evaluates a recorded question again at its recorded `R`. It isn't a check, since a check is always at the latest revision.
- **Property tests** compare Check with a slow reference evaluator that follows the model step by step, on random facts and rewrites, cycles included.
- **Kani** checks the logic that combines member, not member and error across `|`, `&` and `!`, which is small enough to cover in full.

## Edge cases

Unless a case says otherwise, `viewer` is `(this | owner | (parent, viewer)) ! banned`, and `owner`, `banned`, `parent` and `member` are `this`. The names are only names: any relation can be the right side of a `!`. Each case assumes constraints that admit the subjects it binds.

### Membership

E1. **Direct and derived.** `file:x#owner@carol` makes carol a member of `file:x#owner` outright and of `file:x#viewer` through the rewrite. The answer is the same word for both. Tests G1.

E2. **A group and its members.** With `file:x#viewer@group:eng#member` and `group:eng#member@alice`, both alice and `group:eng#member` are members of `file:x#viewer`. Tests G1, G2.

E3. **A group in, one of its members out.** Add `group:eng#member@bob` and `file:x#banned@bob`. Bob is not a member of `file:x#viewer`, and `group:eng#member` still is. A subjectset's membership says nothing about each of its own members. Tests G1, G2.

E4. **A group on the excluded side.** With `file:x#banned@group:eng#member`, neither the group nor any subject in its closure is a member of `file:x#viewer`. Tests G2.

E5. **A set and itself.** `group:eng#member` is not a member of its own closure unless the facts lead back to it, as in E12. Tests G2.

E6. **Several paths.** Alice reaches `file:x#viewer` through two groups. She is a member. She still is after one path is retired, and isn't after both are. Which path the grounds cite isn't promised. Tests G1, G3, G5.

E7. **Parents are read from facts.** `(parent, viewer)` follows the subjects of the facts stored under `parent`, not the closure of `parent`. The fact `file:x#parent@folder:specs#owner` names the resource `folder:specs`, so it leads to `folder:specs#viewer`. An identity under `parent` names no resource and leads nowhere. The fact that names `folder:specs#owner` stops counting if `folder` drops `owner`, though only the resource is used. Tests G1, G2.

E8. **Nested exclusions.** `a ! b ! c` is `(a ! b) ! c`, so members of `b` and members of `c` are both out. In `a ! (b ! c)`, a subject in all three is in. Tests G1, G2.

### Nothing there

E9. **Undeclared relation or namespace.** The closure is empty: not a member. If Sungma has no record of the name at all, evaluation still gives not member, and the event says `not_defined`. A retired namespace or a dropped relation is a name Sungma has a record of. Tests G2, G11.

E10. **Undeclared on the excluded side.** An undeclared set on the right of a `!` is empty, so it takes nothing away. Dropping a relation the right side draws on can therefore add members to the whole. Tests G1.

E11. **Before the first write.** Every closure is empty. Tests G2.

### Cycles

E12. **Groups in a ring.** `group:a#member@group:b#member` and `group:b#member@group:a#member`, and nobody else. Write can be told to refuse such a ring, but isn't always. No identity is a member of either, and the check ends. If `group:b` also holds alice, she is a member of both. Tests G1, G2, G7.

E13. **Folders in a ring.** Two folders, each the other's parent. The same as E12, through `(parent, viewer)`. Tests G2, G7.

E14. **A ring on the excluded side.** `file:x#banned@group:a#member`, with E12's empty ring. The cycle doesn't pass through the exclusion, so the ring's closure is defined. It holds no identity, so no identity is excluded. Tests G1, G7.

E15. **A cycle through an exclusion.** `file:x#viewer@alice` and `file:x#banned@file:x#viewer`. Alice is in `viewer` exactly when she isn't in `banned`, and in `banned` exactly when she is in `viewer`. No set satisfies the table, she is contradictory in both, and Check gives an error for either. Not member of both would be false: if she isn't in `banned`, the table puts her in `viewer`. Tests G1, G2, G6.

E16. **The same facts, another subject.** Under E15's facts, bob is bound by no fact. He isn't in the left side of `viewer`'s exclusion, so he is out of it however the right side comes out: not a member. The cycle doesn't touch his answer. Tests G2, G6, G9.

E26. **A cycle through an exclusion that a fact settles.** Add `file:x#banned@alice` to E15's facts. She is now in `banned` outright, so she is out of `viewer`, though evaluating either can still meet the cycle. Check must answer both. Tests G1, G2, G9.

### Revisions

E17. **The ends of a span.** A fact written at 10 and retired at 20 counts at 10 and at 19, and not at 9 or 20. Tests G1, G2.

E18. **A relation dropped and introduced again.** A fact written at 12 under a relation dropped at 20 and introduced again at 30 counts at 15, and not at 25 or 35, because the epoch is now 30. Tests G1, G2.

E29. **What a fact points at, dropped and introduced again.** `file:x#viewer@group:eng#member` is written at 12. `group` drops `member` at 20 and introduces it again at 30, and `group:eng#member@mallory` is written at 31. At 35 the first fact doesn't count, so neither mallory nor `group:eng#member` is in `file:x#viewer`. Otherwise whoever introduced the relation again would inherit every fact that named it. Written again, the fact counts: its span from 12 is still open but dead, so the write closes it and opens another. The same holds when both are in one namespace, and when the fact is on the right side of a `!`, where it can add members. Tests G1, G2, P3.

E30. **A parent's namespace created again.** `file:x#parent@folder:specs#...` is written at 12, and `folder` is retired at 20 and created again at 30. At 35 the fact doesn't count, and leads nowhere. When `folder` only adds a relation, its epoch stays, and the fact leads to the new relation too. It also leads to a relation `folder` drops and introduces again, because it names the resource and not the relation. Tests G1, G2, P3.

E19. **Two snapshots in one check.** At 10 alice is removed from `group:eng`. At 11 `file:x#viewer@group:eng#member` is written. A check at 11 that reads the new fact but the group as it was at 9 answers member, and alice was never one at any revision. Tests A1.

E20. **A revision token ahead of the latest.** An error, never an answer at an older revision. By A5 it can't happen to a token from an acknowledged write or an earlier check. Tests G4, G8.

E21. **No revision token.** The answer is at the latest revision, as it is with one. A token never makes Check read an older revision. Tests G4.

E22. **A write during a check.** The write is after `R`, so nothing it did shows in the answer. Tests A1, A2, G4.

E31. **A right to ask, lost.** Mallory may ask about `file:x#viewer` until 101, when that right is retired. At 102 bob is added. If her right were evaluated at 100 and the question at 102, she would learn something written after she lost the right. Both are evaluated at one `R`, so she is answered at 100 or refused. Tests G12.

E32. **`this`, removed and brought back.** `viewer` is `this`, and `file:x#viewer@mallory` is written at 12. A version at 20 makes it `owner`, and she is out. One at 30 makes it `this | owner`, and she is in again, because the relation was declared throughout and kept its epoch. Tests G1, G2. Whether it should is an open question.

### Failures

E23. **A failed read that doesn't matter.** One side of a union fails to read and the other holds the subject: member. One side of an intersection fails to read and the other doesn't hold the subject: not member. The right side of an exclusion holds the subject and the left fails to read: not member. Tests G6.

E24. **A failed read that does.** The left side of an exclusion holds the subject and the right fails to read. An error, not member: a right side that couldn't be read is not an empty one. Tests G6.

E25. **A limit passed.** A chain of groups is longer than Check follows. An error, never not member. Another path might have reached an answer first, so whether this question gives an answer or an error can depend on the order of evaluation. If it gives an answer, the answer is the same one. Tests G5, G6.

E27. **The event store is down.** Check reaches an answer and can't record it. The caller gets an error that says to retry. Tests G6, G10.

E28. **Recorded, not returned.** Check stops after the event is recorded and before the caller has the result, or the acknowledgement comes after Check gave up waiting. The event stays, for an answer nobody received. A retry makes a second event with its own id. Tests G10.

## Non-guarantees

- Nothing about what membership means. That is the caller's.
- Not that an answer is current. It is true at `R`, and later writes may already have changed it.
- Not that the subject is who the caller says. Check answers about the subject it is given.
- Not that a resource id still means what it did. Sungma doesn't know when a resource outside it is deleted and its id used again, and facts about the old one count for the new.
- Not that a caller learns nothing from a revision token. It moves with every write, so it shows that something was written somewhere.
- Not that two checks are at the same revision. A caller that needs its checks, or a check and the work it guards, to agree compares the revision tokens.
- Not that the facts are right. Check derives from what was written.
- Which grounds Check reaches a member answer from when several would do.
- Why a subject is not a member. Not member has no grounds.
- What happens to an event after the event store acknowledges it. A consumer, such as an audit tool or a UEBA processor, answers for its own copy, and can check it by the ids and numbers.
- That how long an answer takes tells the caller nothing. G11 covers what the result says.
- That a question which gave an error once will give one again, or that one which gave an answer always will.
- How long an answer takes, or how many reads.
- Nothing holds when a trusted assumption fails undetected. A store that breaks A1 gives wrong answers with real grounds.

## Open questions

- **Whether Write warns about a cycle through an exclusion.** Check gives an error when an answer hangs on one (E15). Write can't refuse every namespace that could form one without refusing models whose facts never do, and because each namespace is written on its own, a later version of one can complete a cycle through another. It could still warn.
- **What the limit counts.** Sungma's current limit is 100 subjectsets passed through without repeating one. Write accepts a chain of 500 computed relations, so a check that has to walk one can never answer. The proposal is to count only steps that read facts. Work can also grow with the number of paths, so total work may need a limit of its own.
- **Restoring a namespace or a relation.** Sungma plans to restore a retired namespace, or a relation a version dropped, with its old epochs. That is an exception to how an epoch moves here. A fact written under a later creation of the same name would also have opened after the old epoch, and would count. A fact could record its own relation's epoch too, and count only when both match exactly.
- **Facts under a relation that stops reading `this` (E32).** A namespace edit can hide them and a later one bring them back, without anyone writing a fact. The epoch could move when a relation starts to read `this` again.
- **How other services evaluate.** Write, Read and the endpoint itself guard their work with questions on Sungma's own relations, which no caller may ask about through the endpoint. They need a way to evaluate without it, such as a library or a private route.
- **Guarding a read of the past.** A check is always at the latest revision, and Sungma's authorization spec authorizes a read at the snapshot it reads. The proposal is to authorize at the latest, so someone who has lost access can't read history.
- **Events for refused requests.** Whether a malformed question, or a caller who may not ask, leaves an event.
- **Who the subject can be at the endpoint.** Whether a caller may name any subject, or must present the subject's own token. If any, a caller can get round G12: she points a fact of her own at a set she may not ask about, `file:mine#viewer@group:payroll#member`, and asks whether bob is in `file:mine#viewer`. With a token, she can ask only about people who gave her theirs.
