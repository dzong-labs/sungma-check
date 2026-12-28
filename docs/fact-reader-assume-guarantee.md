---
title: FactReader assume-guarantee
type: note
summary: What FactReader owes Check when it is asked for the facts under a subjectset, what it may assume, and the edge cases that test each statement.
status: evolving
---

# FactReader assume-guarantee

Check asks `FactReader` which facts are stored under one subjectset at one revision. This says what every implementation must give back, whether it reads a table, a file or a cache. The model, the symbols and P1 to P5 are those of [Check's own document](check-assume-guarantee.md), and [`RelationReader`](relation-reader-assume-guarantee.md) is the other half of what Check reads.

No code meets this yet.

## Model

A fact binds a subject to a subjectset. The facts *stored under* `n` at `R` are those bound to `n` whose span covers `R`. Each comes with the revision it was *written* at, where that span opened.

There are three questions, each about one subjectset at one revision `R`:

```ebnf
⟨question⟩    ::= 'written' ⟨subjectset⟩ ⟨subject⟩ ⟨revision⟩
                | 'subjectsets' ⟨subjectset⟩ ⟨revision⟩
                | 'subjects' ⟨subjectset⟩ ⟨revision⟩

⟨written⟩     ::= ⟨revision⟩ | 'none' | ⟨error⟩
⟨subjectsets⟩ ::= { ⟨subjectset⟩ ⟨revision⟩ } | ⟨error⟩
⟨subjects⟩    ::= { ⟨subject⟩ ⟨revision⟩ } | ⟨error⟩

⟨subject⟩     ::= ⟨identity⟩ | ⟨subjectset⟩ | ⟨resource member⟩
⟨error⟩       ::= 'failed read' | 'bad data'
```

Each question has an answer of the same name. The revision in an answer is the one a fact was written at.

- `written`: when was this subject's fact written? The answer is *none* when it isn't stored. It finds one subject without listing the rest.
- `subjectsets`: which of the subjects are themselves subjectsets? It says where to look next.
- `subjects`: what are all the subjects? It serves `(t, q)`.

Stored isn't the same as counting. A fact counts when it is stored and every relation it refers to is live, with an epoch at or before the revision the fact was written at. **The reader says what is stored, and Check judges what counts.** The reader needs no relations to do its part.

## Guarantees

FR1. **Exactly what is stored.** `subjects` gives every fact stored under `n` at `R`, each once, and no other. Rests on P2, P3 and P4.

FR2. **Three views of one set.** `subjectsets` gives those of `subjects` whose subject is a subjectset. `written` gives a revision exactly when `subjects` holds that subject, and it is the same one. Rests on nothing.

FR3. **When it was written.** The revision given with a fact is the one its span opened at, never later than `R`. Not when the fact was first written, if it was retired in between. Rests on P3.

FR4. **Orphaned facts too.** A fact that refers to a retired relation is given like any other. The reader leaves nothing out on the grounds that it won't count. Rests on nothing.

FR5. **The right kind.** Each subject is given as what it is: an identity, a subjectset or a resource member. An identity spelled `team:eng#member` is an identity. Two subjects are equal only when they are the same subject. Rests on P2 and P3.

FR6. **All of it or an error.** A list is whole. If any part of it couldn't be read, or any item in it is bad data, the answer is an error and not the rest of the list. An empty list means nothing is stored. Rests on nothing.

FR7. **One snapshot.** Every answer given to one check comes from the same writes, and so do `RelationReader`'s answers to it. If one answer takes a write into account, they all do. Rests on P4.

FR8. **No acknowledged write missed.** The answer takes into account every write at or before `R` that was acknowledged before the check started. When `R` was settled by then, it includes every write at or before `R`. It may miss any other write still under way. Rests on P4 and P5.

FR9. **Settled answers don't change.** Checks that start once `R` is settled all get the same answer to the same question at `R`, or an error. Lists may come in another order. Follows from FR1, FR3 and FR8.

FR10. **Says what went wrong.** A read that didn't finish is a failed read. A stored item that can't be read as a fact is bad data, and so is one that doesn't say when it was written, or says a revision later than `R`. Rests on nothing.

FR11. **Ends.** Every read gives an answer or an error in bounded time. Every list is finite. Rests on the store the implementation reads.

## Preconditions

What Check owes the reader is the same as for `RelationReader`: RP1, one revision for one check, and RP2, a revision the store has reported. What Write owes both readers is P1 to P5.

## Assumptions

What an implementation assumes about its own store belongs with the implementation, along with how that gives FR1 to FR11. One that keeps a cache or a copy has to show that it never lags behind an acknowledged write (FR8), retirements included.

## What Check rests on this

| Check assumes | Given by |
| --- | --- |
| A1, exact reads | FR1 to FR8 |
| A2, revisions settle | FR9, and that every write is stored in the end |
| A3, reads end | FR11 |
| Bad data is noticed, where P3 says it can be | FR6, FR10 |
| G3, every ground was read | FR1, since the event cites these facts |

Check can't see FR1 to FR5, FR7 or FR8 fail. If one does, a verdict can be wrong with nothing to show it.

## Edge cases

FE1. **The ends of a span.** A fact written at 10 and retired at 20 is stored at 10 and at 19, and not at 9 or 20. Tests FR1.

FE2. **Retired and written again.** The fact in FE1 is written again at 30. At 35 it is given once, as written at 30. Say its relation was retired and another of the same name introduced at 25. Given as written at 10, the fact would seem to refer to the first one, and wouldn't count. Tests FR1, FR3.

FE3. **An orphaned fact.** `file:x#viewer@team:eng#member` is written at 12, and `team` retires `member` at 20. At 25 the fact is given, as written at 12. Check finds no live `member`, and doesn't count it. Tests FR4.

FE4. **An orphaned fact and a later relation.** `team` introduces another `member` at 30. At 35 the fact is still given as written at 12, which is before the new epoch, so it doesn't count. The reader's part is the 12. Tests FR3, FR4.

FE5. **An identity that looks like a subjectset.** `file:x#viewer` holds the identity `team:eng#member`. `subjectsets` doesn't give it, and `written` for the subjectset `team:eng#member` is none. Tests FR2, FR5.

FE6. **A long list read in pages.** Three pages are read, and the fourth fails. A failed read, not three pages. On the excluded side of a `!`, the missing page could hold the subject who is excluded. Tests FR6.

FE7. **One bad item in a long list.** Bad data, for the whole list. Tests FR6, FR10.

FE8. **Nothing stored.** An empty list and none, not an error. The same for a resource Sungma has never seen, and for a relation that isn't live and never had a fact. Tests FR1, FR6.

FE9. **Two writes that overlap a check.** One write retires `file:x#banned@bob` and adds `file:x#viewer@bob`. A check that sees the added fact also sees the retirement. Tests FR7.

FE10. **A retirement a copy hasn't seen.** `file:x#viewer@bob` is retired at 20, and the write is acknowledged. A check at 20 that reads a copy from before the retirement would find bob a member. This is [Sungma #331](https://github.com/dzong-labs/Sungma/issues/331). Tests FR8.

## Non-guarantees

- Whether a fact counts. Check judges that.
- Whether the subjectset's relation is live. A retired one can still have facts stored under it.
- The order of a list.
- Whether a resource exists.
- What the latest revision is. Whoever starts the check asks for that.

## Choices

### One bad item spoils its list (FR6)

**Chosen:** the whole list is bad data.

| Option | For | Against |
| --- | --- | --- |
| Leave the item out | Everybody else still gets an answer. | A wrong verdict with nothing to show it. On an excluded side it lets somebody in. |
| Give the good items, and say one is missing | A member found among the good ones could still be answered. | Every caller has to carry a half-known list. The proofs treat a list as known or unknown. |
| **The whole list is bad data** | Simple, and what the proofs assume. | One bad item stops the checks that need its list, until somebody fixes it. |

**Reconsider if** bad items turn up in practice.

## Open questions

- **How the two readers share a snapshot (FR7).** The same question as in `RelationReader`'s document.
- **Very long lists.** `subjects` gives a whole list at once. If one grows too large for that, Check would need it in parts, and FR6 would have to say when a part may be used.
