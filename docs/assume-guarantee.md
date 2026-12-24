---
title: Assume-guarantee
type: note
summary: The guarantees Check owes its callers, the preconditions and assumptions each rests on, and the edge cases that test each statement.
status: evolving
---

# Assume-guarantee

Check answers one question: is this subject a member of the closure of this subjectset? A relation's name means nothing to Check. What membership implies is the caller's conclusion.

This says what Check must do. No code here meets it yet.

## Model

These symbols carry over to the Lean statements.

- A *revision* `R` names one moment in the history of writes. Revisions are totally ordered.
- A *resource* `o` is `namespace:id`, such as `file:x`. A *subjectset* `n` is a resource and a relation, `o#r`, such as `file:x#viewer`. It is a name, not a set.
- A *subject* `s` is an identity, a subjectset, or a resource member such as `folder:specs#...`.
- A *fact* binds a subject to a subjectset. It holds over a span of revisions: from the one that wrote it up to, but not including, the one that retired it. A *namespace version* holds over a span the same way, and gives each relation it declares a *rewrite* and an *epoch*, the revision it was last declared at.
- `rule R n` is the rewrite that the version of `n`'s namespace holding at `R` gives `n`'s relation. There is none when no version holds at `R`, or the one that does doesn't declare the relation.
- `facts R n` is the set of subjects bound to `n` by a fact that *counts* at `R`: its span covers `R`, `rule R n` exists, and the fact was written at or after the relation's epoch.
- `C R n` is the *closure* of `n` at `R`, a set of subjects. It is empty when `n` has no rule at `R`. Otherwise it is the meaning of its rewrite at `n = o#r`:

  | Rewrite | Meaning |
  | --- | --- |
  | `this` | every subject in `facts R n`, and `C R m` for every subjectset `m` in `facts R n` |
  | `q`, computed | `C R (o#q)` |
  | `(t, q)`, fact to subjectset | `C R (p#q)` for every resource `p` that a subject in `facts R (o#t)` names |
  | `a \| b` | the subjects in either |
  | `a & b` | the subjects in both |
  | `a ! b` | the subjects in `a` and not in `b` |

- A subject is *in* the closure of `n` at `R`, *out* of it, or *undefined*. Without exclusions, `C R n` is the smallest set that satisfies the table, even when facts form a cycle: a subject in it is in, and any other is out. With exclusions, treat the right side of each `!` as a set of its own, and guess what each holds:
  1. Guess that every right side is empty. The smallest sets that satisfy the table under that guess leave nobody out who could be in, so they are upper bounds.
  2. Guess that each right side holds what its upper bound does. The smallest sets are now lower bounds: they hold nobody who could be out.
  3. Guess each right side from its lower bound for new upper bounds, then from those for new lower ones, until neither changes. Only finitely many facts count at `R`, so this ends.

  A subject in the last lower bound is in, and those subjects are `C R n`. One not in the last upper bound is out. One between the two is undefined: its membership hangs on a cycle through an exclusion, and the table can't settle it. This is the *well-founded semantics* of logic programs. When no cycle passes through an exclusion, the bounds meet and no subject is undefined.
- A *question* is a subjectset `n`, a subject `s` and, optionally, a zookie `z`, the oldest revision the caller accepts. Check chooses a revision `R` and gives an *answer*, member or not member, or it gives an *error*. An error is not an answer.

## Guarantees

These are the same for every implementation. G1 and G2 are what Check exists for. The rest say when an answer can be relied on and what comes back when there is none.

G1. **Sound.** If Check answers member at `R`, then `s` is in the closure of `n` at `R`. Rests on P1, P2 and A1.

G2. **Complete.** If Check answers not member at `R`, then `s` is out of the closure of `n` at `R`. Rests on P1, P2 and A1. When `s` is undefined, G1 and G2 allow neither answer, so Check gives an error.

G3. **Grounded.** A member answer cites at least one fact, its grounds. Every ground counts at `R`. Given which subjects are out of each right side at `R`, the grounds alone put `s` in the closure of `n`. Rests on P1, P2 and A1.

G4. **Fresh.** An answer names the `R` it was given at, and `R ≥ z`. Rests on no assumption.

G6. **No guesses.** Check answers only when what it read settles the answer: if some reads failed, the answer is the one it would give whatever they had returned. Otherwise it gives an error. It also gives an error when it passes a limit before reaching an answer, or when the answer hangs on a detected violation of a precondition or an assumption. Rests on no assumption.

G7. **Ends.** Every question ends in an answer or an error, whatever cycles the facts form. Rests on A3.

### Derived

These follow from the guarantees above, so they are proved once, and no implementation proves them again.

G5. **Repeatable.** Any two answers to the same `n` and `s` at the same `R` are equal, whenever they are asked, whichever Check answers, and in whatever order or however concurrently it evaluates. One of them may be an error instead. Follows from G1 and G2 for both answers, since no subject is both in and out, and from A2, which keeps the closure at `R` the same for both.

G8. **Takes a write into account.** Suppose a write commits at `w`, and a question carries `w` as its zookie. An answer is then the membership at some `R ≥ w`, where the facts and namespace versions the write added hold and those it retired don't, unless a later write, up to `R`, changed them. Follows from G1, G2 and G4. This is what a caller uses Check for after a change.

## Preconditions

These are about what Write stores, whichever evaluator or store Check uses. They are stated once, like the guarantees. Each is *trusted* or *detectable*, as the assumptions are.

P1. **Valid namespaces.** Every stored namespace version is one Write accepted: its rewrites are finite, every relation a rewrite uses on its own resource is declared, and its epochs are right. Detectable in part: a version Check can't read as a namespace is an error. A wrong epoch is trusted.

P2. **Stable names.** Where Write stores names as ids, each name has one id and each id one name, and neither is ever reassigned. Trusted.

## Assumptions

These are about the store Check reads from, so each store has to be shown to meet them. None of them names a database. Each is either *trusted* (Check cannot see it fail; a failure can break a guarantee silently) or *detectable* (Check can see some failures, and must then give an error, per G6). An implementation that needs more, such as one with a cache, adds its own here and says which guarantees rest on it.

A1. **Exact reads.** Every read in one check is made at that check's `R`, and a read that succeeds returns exactly the facts and the namespace version whose spans cover `R`. Being old is fine. Missing a write from before `R` is not, whether the read came from a replica, a cache or the primary. Trusted.

A2. **Settled past.** Once Check has answered at `R`, no later write changes which facts and namespace versions hold at `R`. Trusted.

A3. **Reads end.** Every read returns or fails in bounded time. Trusted. Used only for G7.

A cycle through an exclusion is not assumed away. Check gives an error when the answer hangs on one, so G1 and G2 hold whatever the facts are.

| Guarantee | Rests on |
| --- | --- |
| G1 | P1, P2, A1 |
| G2 | P1, P2, A1 |
| G3 | P1, P2, A1 |
| G4 | none |
| G5 | P1, P2, A1, A2 |
| G6 | none |
| G7 | A3 |
| G8 | P1, P2, A1 |

## Proofs and tests

- **Evaluators and stores are proved apart.** An evaluator is proved to meet G1–G4, G6 and G7 over any store that meets A1–A3. A store is shown to meet A1–A3 on its own. A new cache or database then leaves the evaluator's proof alone, and a new evaluator leaves the stores' alone.
- **The limits are proved too.** E15 and E19 become theorems: no closure satisfies E15's facts, and mixed snapshots can give an answer true at no revision.
- **Property tests** compare Check with a slow reference evaluator that follows the model step by step, on random facts and rewrites, cycles included.
- **Kani** checks the logic that combines member, not member and error across `|`, `&` and `!`, which is small enough to cover in full.

## Edge cases

Unless a case says otherwise, `viewer` is `(this | owner | (parent, viewer)) ! banned`, and `owner`, `banned`, `parent` and `member` are `this`. The names are only names: any relation can be the right side of a `!`.

### Membership

E1. **Direct and derived.** `file:x#owner@carol` makes carol a member of `file:x#owner` outright and of `file:x#viewer` through the rewrite. The answer is the same word for both. Tests G1.

E2. **A group and its members.** With `file:x#viewer@group:eng#member` and `group:eng#member@alice`, both alice and `group:eng#member` are members of `file:x#viewer`. Tests G1, G2.

E3. **A group in, one of its members out.** Add `group:eng#member@bob` and `file:x#banned@bob`. Bob is not a member of `file:x#viewer`, and `group:eng#member` still is. A subjectset's membership says nothing about each of its own members. Tests G1, G2.

E4. **A group on the excluded side.** With `file:x#banned@group:eng#member`, neither the group nor any subject in its closure is a member of `file:x#viewer`. Tests G2.

E5. **A set and itself.** `group:eng#member` is not a member of its own closure unless the facts lead back to it, as in E12. Tests G2.

E6. **Several paths.** Alice reaches `file:x#viewer` through two groups. She is a member. She still is after one path is retired, and isn't after both are. Which path the grounds cite isn't promised. Tests G1, G3, G5.

E7. **Parents are read from facts.** `(parent, viewer)` follows the subjects of the facts stored under `parent`, not the closure of `parent`. The fact `file:x#parent@folder:specs#owner` names the resource `folder:specs`, so it leads to `folder:specs#viewer`. An identity under `parent` names no resource and leads nowhere. Tests G1, G2.

E8. **Nested exclusions.** `a ! b ! c` is `(a ! b) ! c`, so members of `b` and members of `c` are both out. In `a ! (b ! c)`, a subject in all three is in. Tests G1, G2.

### Nothing there

E9. **Undeclared relation or namespace.** The closure is empty: not a member. Tests G2. What to answer for a name Sungma has never seen is an open question.

E10. **Undeclared on the excluded side.** An undeclared set on the right of a `!` is empty, so it takes nothing away. Dropping a relation the right side draws on can therefore add members to the whole. Tests G1.

E11. **Before the first write.** Every closure is empty. Tests G2.

### Cycles

E12. **Groups in a ring.** `group:a#member@group:b#member` and `group:b#member@group:a#member`, and nobody else. No identity is a member of either, and the check ends. If `group:b` also holds alice, she is a member of both. Tests G1, G2, G7.

E13. **Folders in a ring.** Two folders, each the other's parent. The same as E12, through `(parent, viewer)`. Tests G2, G7.

E14. **A ring on the excluded side.** `file:x#banned@group:a#member`, with E12's empty ring. The cycle doesn't pass through the exclusion, so the ring's closure is defined. It holds no identity, so no identity is excluded. Tests G1, G7.

E15. **A cycle through an exclusion.** `file:x#viewer@alice` and `file:x#banned@file:x#viewer`. Alice is in `viewer` exactly when she isn't in `banned`, and in `banned` exactly when she is in `viewer`. No set satisfies the table, she is undefined in both, and Check gives an error for either. Tests G1, G2, G6.

E16. **The same facts, another subject.** Under E15's facts, bob is bound by no fact. He isn't in the left side of `viewer`'s exclusion, so he is out of it however the right side comes out: not a member. The cycle doesn't touch his answer. Tests G2, G6.

### Revisions

E17. **The ends of a span.** A fact written at 10 and retired at 20 counts at 10 and at 19, and not at 9 or 20. Tests G1, G2.

E18. **A relation dropped and declared again.** A fact written at 12 under a relation dropped at 20 and declared again at 30 counts at 15, and not at 25 or 35, because the epoch is now 30. Tests G1, G2.

E19. **Two snapshots in one check.** At 10 alice is removed from `group:eng`. At 11 `file:x#viewer@group:eng#member` is written. A check at 11 that reads the new fact but the group as it was at 9 answers member, and alice was never one at any revision. Tests A1.

E20. **A zookie ahead of Check.** `z` is later than the latest revision Check can read at. An error, or a wait until it can; never an answer at an older revision. Tests G4, G8.

E21. **No zookie.** Any `R` satisfies G4, even an old one. Tests G4. Whether to promise more is an open question.

E22. **A write during a check.** The write is after `R`, so nothing it did shows in the answer. Tests A1, A2.

### Failures

E23. **A failed read that doesn't matter.** One side of a union fails to read and the other holds the subject: member. One side of an intersection fails to read and the other doesn't hold the subject: not member. The right side of an exclusion holds the subject and the left fails to read: not member. Tests G6.

E24. **A failed read that does.** The left side of an exclusion holds the subject and the right fails to read. An error, not member: a right side that couldn't be read is not an empty one. Tests G6.

E25. **A limit passed.** A chain of groups is longer than Check follows. An error, never not member. Another path might have reached an answer first, so whether this question gives an answer or an error can depend on the order of evaluation. If it gives an answer, the answer is the same one. Tests G5, G6.

## Non-guarantees

- Nothing about what membership means. That is the caller's.
- Not that an answer is current. It is true at `R`, and later writes may already have changed it.
- Not that the subject is who the caller says. Check answers about the subject it is given.
- Not that the facts are right. Check derives from what was written.
- Which grounds are cited when several would do.
- Why a subject is not a member. Not member cites nothing.
- That a question which gave an error once will give one again, or that one which gave an answer always will.
- How long an answer takes, or how many reads.
- Nothing holds when a trusted assumption fails undetected. A store that breaks A1 gives wrong answers with real grounds.

## Open questions

- **When Check must answer.** Nothing here makes it: a Check that always gave an error would meet every guarantee. The candidate is that a question whose subject is in or out gets an answer when no read fails and no limit is passed. That rules out giving an error for every cycle through an exclusion that evaluation meets, when the subject isn't undefined.
- **Whether Write warns about a cycle through an exclusion.** Check gives an error when an answer hangs on one (E15). Write can't refuse every namespace that could form one without refusing models whose facts never do, and because each namespace is written on its own, a later version of one can complete a cycle through another. It could still warn.
- **A name Sungma has never seen (E9).** The current Check answers a third thing, unknown. By the model, the closure is empty and the answer is not member. Unknown catches a caller's typo, and it also tells a prober which names exist.
- **How fresh an answer without a zookie is (E21).** G4 promises nothing. Sungma's one-timeline spec says such a check reads the latest snapshot, which is more than a cached or replicated store may be able to give.
- **A limit on total work.** The current limit is on how deep a check goes, 100 subjectsets. Work can still grow with the number of paths. G7 says a check ends, not that it ends soon.
