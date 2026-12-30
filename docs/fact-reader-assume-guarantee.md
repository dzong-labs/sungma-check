---
title: FactReader assume-guarantee
type: note
summary: What FactReader owes Check when it is asked for the facts under a subjectset, what it may assume, and the edge cases that test each statement.
status: evolving
---

# FactReader assume-guarantee

*Check* here is the Check library. It creates a `FactReader` at one revision, and asks it which facts are stored under one subjectset at a time. This says what every implementation must give back, whether it reads a table, a file or a cache. [Fact rows](specs/fact-rows.md) is the form a store of integers keeps the facts in. The model and the symbols are those of [the Check library's document](check-assume-guarantee.md), and [`RelationReader`](relation-reader-assume-guarantee.md) is the other half of what Check reads.

## Model

A fact binds a subject to a subjectset. The facts *stored under* `n` at `R` are those bound to `n` whose span covers `R`, each with the revision `w` it was *written* at, where that span opened:

```
stored(n, R)      = { (s, w) | a fact binding s to n was written at w, and its span covers R }
```

A reader is created at a revision `R` and answers only at `R`, so `R` isn't part of any question. It is asked three, each about one subjectset `n`:

```
subjects(n, R)    = stored(n, R)
subjectsets(n, R) = { (s, w) ∈ stored(n, R) | s is a subjectset }
written(n, s, R)  = w      when (s, w) ∈ stored(n, R)
                    none   when there is no such w
```

`written` finds one subject without listing the rest, `subjectsets` says where to look next, and `subjects` serves `(t, q)`. Spans of one fact don't overlap, so a subject has at most one `w`.

`stored(n, R)` is part of the *view at `R`*: every write at or before `R`, each of them whole, and none after.

An error can take the place of any answer. It is a *failed read* or *bad data*, and says which.

Stored isn't the same as counting. A fact in `stored(n, R)` counts when every relation it refers to is live at `R`, with an epoch at or before `w`. **The reader says what is stored, and Check judges what counts.** The reader needs no relations to do its part.

## Guarantees

FRG stands for fact reader guarantee, FRA for fact reader assumption and FRE for fact reader edge case.

FRG1. **Exactly what is stored.** `subjects` gives `stored(n, R)`, each fact once, and no other.

FRG2. **Three views of one set.** `subjectsets` and `written` answer from the same `stored(n, R)` as `subjects`, so they never disagree with it.

FRG3. **When it was written.** `w` is where the span that covers `R` opened, never later than `R`. Not when the fact was first written, if it was retired in between.

FRG4. **Orphaned facts too.** A fact that refers to a retired relation is given like any other. The reader leaves nothing out on the grounds that it won't count.

FRG5. **The right kind.** Each subject is given as what it is: an identity, a subjectset or a resource member. An identity spelled `team:eng#member` is an identity. Two subjects are equal only when they are the same subject.

FRG6. **All of it or an error.** A list is whole. If any part of it couldn't be read, or any item in it is bad data, the answer is an error and not the rest of the list. An empty list means nothing is stored.

FRG7. **One view.** Every answer the reader gives comes from the view at `R`, and so does every answer of the `RelationReader` created with it.

FRG8. **Nothing stored is left out.** The answer takes in every write at or before `R` that the store holds. With FRA3, that is every write at or before `R`. A reader over a cache or a copy that is behind the store waits for it to catch up, or gives a failed read.

FRG9. **The same every time.** The same question at the same `R` always gets the same answer, or an error, whichever reader gives it and whenever. Lists may come in another order. Follows from FRG1, FRG3, FRG8 and FRA3.

FRG10. **Says what went wrong.** A read that didn't finish is a failed read. A stored item that can't be read as a fact is bad data, and so is one that doesn't say when it was written. So is an item given as stored at `R` that says a later revision. A fact written after `R` isn't stored at `R`, and is no part of the answer.

FRG11. **Ends.** Every read gives an answer or an error in bounded time. Every list is finite.

## Assumptions

FRA1. **One revision for one check.** A check creates both readers at the same `R`, and makes every read through them. The same as RRA1.

FRA2. **A reported revision.** The reader is created at or before a revision the store has reported as its latest, and never at one still to come. The same as RRA2.

FRA3. **`R` is closed.** Before a reader is created at `R`, every write at or before `R` that ever will be stored has been, in whatever order. None is stored later, whether it was already under way or not yet made. So the view at `R` is complete and never changes. A reader can't check this: a write that hasn't been stored looks the same as one nobody made. Trusted. It is what lets FRG1, FRG7, FRG8 and FRG9 hold for every write at or before `R`, and not only for those stored so far.

What an implementation assumes about its own store belongs with the implementation, along with how that gives FRG1 to FRG11. One that keeps a cache or a copy has to show that it has every write at or before `R` that the store holds, retirements included, before it answers at `R` (FRG8).

## What Check rests on this

| Check assumes | Given by |
| --- | --- |
| A1, one complete view, apart from looking up names | FRG1 to FRG9 with FRA3, and FRG11 for finite lists |
| A3, reads end | FRG11 |
| Bad data is noticed | FRG6, FRG10 |
| G3, every ground was read | FRG1, since the event cites these facts |

Check can't see FRG1 to FRG5, FRG7, FRG8 or FRA3 fail. If one does, a verdict can be wrong with nothing to show it.

## Edge cases

FRE1. **The ends of a span.** A fact written at 10 and retired at 20 is stored at 10 and at 19, and not at 9 or 20. One added and retired at 10 isn't stored at 10. Tests FRG1.

FRE2. **Retired and written again.** The fact in FRE1 is written again at 30. At 35 it is given once, as written at 30. Say its relation was retired and another of the same name introduced at 25. Given as written at 10, the fact would seem to refer to the first one, and wouldn't count. Tests FRG1, FRG3.

FRE3. **An orphaned fact.** `file:x#viewer@team:eng#member` is written at 12, and `team` retires `member` at 20. At 25 the fact is given, as written at 12. Check finds no live `member`, and doesn't count it. Tests FRG4.

FRE4. **An orphaned fact and a later relation.** `team` introduces another `member` at 30. At 35 the fact is still given as written at 12, which is before the new epoch, so it doesn't count. The reader's part is the 12. Tests FRG3, FRG4.

FRE5. **An identity that looks like a subjectset.** `file:x#viewer` holds the identity `team:eng#member`. `subjectsets` doesn't give it, and `written` for the subjectset `team:eng#member` is none. Tests FRG2, FRG5.

FRE6. **A long list read in pages.** Three pages are read, and the fourth fails. A failed read, not three pages. On the excluded side of a `!`, the missing page could hold the subject who is excluded. Tests FRG6.

FRE7. **One bad item in a long list.** Bad data, for the whole list. Tests FRG6, FRG10.

FRE8. **Nothing stored.** An empty list and none, not an error. The same for a resource Sungma has never seen, and for a relation that isn't live and never had a fact. Tests FRG1, FRG6.

FRE9. **One write, two facts.** One write retires `file:x#banned@bob` and adds `file:x#viewer@bob`. A check that sees the added fact also sees the retirement. Tests FRG7.

FRE10. **A retirement a copy hasn't seen.** `file:x#viewer@bob` is retired at 20. A check at 20 that reads a copy from before the retirement would find bob a member, so a reader over that copy gives a failed read, or waits for it to catch up. Tests FRG8.

FRE11. **Writes stored out of order.** Writes stamped 5, 6 and 7 are stored in the order 7, 5, 6. After 7 and 5, only 5 is closed, so a reader may be created at 5 and not at 6 or 7. One created at 7 would answer without the write at 6, and couldn't know. Tests FRA3.

## Non-guarantees

- Whether the caller is authorized to know the answer. The reader doesn't evaluate that, so only the Check library's own code may reach it.
- Whether a fact counts. Check judges that.
- Whether the subjectset's relation is live. A retired one can still have facts stored under it.
- The order of a list.
- Whether a resource exists.
- What the latest revision is. Whoever starts the check asks for that.

## Choices

### One bad item spoils its list (FRG6)

**Chosen:** the whole list is bad data.

| Option | For | Against |
| --- | --- | --- |
| Leave the item out | Everybody else still gets an answer. | A wrong verdict with nothing to show it. On an excluded side it lets somebody in. |
| Give the good items, and say one is missing | A member found among the good ones could still be answered. | Every caller has to carry a half-known list. The proofs treat a list as known or unknown. |
| **The whole list is bad data** | Simple, and what the proofs assume. | One bad item stops the checks that need its list, until somebody fixes it. |

**Reconsider if** bad items turn up in practice.

## Open questions

- **Very long lists.** `subjects` gives a whole list at once. If one grows too large for that, Check would need it in parts, and FRG6 would have to say when a part may be used.
