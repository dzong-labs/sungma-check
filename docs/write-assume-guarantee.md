---
title: Write and store assume-guarantee
type: note
summary: What Write and the store owe the readers Check reads through, so that the view at a revision is complete and right.
status: draft
---

# Write and store assume-guarantee

Check promises a right verdict for the view at `R`. Its readers promise to give all that the store holds at `R`, and assume that nothing is still to come (FRA3, RRA3), since they can't see a write that hasn't been stored. This says what Write and the store guarantee so that the assumption holds and what the store holds is right. It rests on the contracts of [`RelationReader`](relation-reader-assume-guarantee.md) and [`FactReader`](fact-reader-assume-guarantee.md), and they don't rest on it. The model and the symbols are those of [Check's document](check-assume-guarantee.md).

## Model

- A write is *stamped* with its revision before it is stored, so writes can be stored in another order than their revisions.
- A write is *stored* when the store holds it, so that a current read finds it. Whether a cache or a copy has it too is the reader's concern (FRG8, RRG6).
- A write is *acknowledged* when its caller is told it is done.
- A revision is *closed* when no write will be stored at or before it from then on. That covers writes still under way and writes nobody has made yet. The view at a closed revision is complete and never changes. When a revision is closed, so is every earlier one.

Say writes are stamped 5, 6 and 7, with no others under way, and are stored in the order 7, 5, 6:

| Stored | Newest closed revision |
| --- | --- |
| 7 | 4 |
| 7, 5 | 5 |
| 7, 5, 6 | 7 |

Nothing waits to be stored. Only the newest closed revision waits.

## Guarantees

P1. **Valid namespaces.** Every stored namespace version is one Write accepted: its rewrites are finite, it declares finitely many relations, every relation a rewrite uses on its own resource is declared, and its epochs are right. Write also refuses a cycle made only of computed relations, such as `"viewer": "owner ! viewer"`, so a cycle through an exclusion always passes through a fact.

P2. **Stable names.** Where Write stores names as ids, each name has one id and each id one name, and neither is ever reassigned.

P3. **Valid facts.** Every stored fact is one Write accepted. Everything it refers to was live at the revision it was written at, and its relation's constraints admitted the subject. The store has the revision it was written at, which with the epochs tells which relation of a name it refers to, and has that right. Its spans don't overlap.

P4. **Whole writes.** A write takes one revision, and is stored whole at that revision or not at all. A write that starts after another was acknowledged takes a later revision. A write that touches the same fact or namespace as one already stored at its revision or later is refused, or takes a revision after it, so a write that lands late never undoes a newer one. The same goes for a fact and a version of a namespace whose relation it refers to, whichever is written second, so a retirement that lands late can't leave behind a fact checked against what it retired. One write doesn't both add and retire the same fact, or hold two versions of one namespace. Other writes that overlap may take the same revision, and the view there holds them all.

P5. **Acknowledged means readable.** A write is acknowledged only once the latest revision the store reports has reached its own, which is then closed (P6). A check that carries its token, and reads the latest from the store, never finds the token ahead. One that keeps a copy of the latest may, until the copy catches up (E20). The waiting is done by the write, so that reads can be fast. Commit-wait gives the order in P4, and doesn't by itself give this: it waits for clocks, not for other writes to be stored.

P6. **The latest is closed.** The latest revision the store reports is closed, and so is every earlier one. So the store refuses a write at or before a revision it has reported, however long ago that write was stamped, and a new write is stamped after it. Readers are created only at revisions the store has reported, or earlier ones (FRA2, RRA2). This is what they assume in FRA3 and RRA3.

P7. **Every revision closes.** Every revision is closed in the end, a write whose writer stopped halfway included, and the latest the store reports reaches or passes that of every stored write.

Writes needn't be stored in the order of their revisions. Only those that touch the same fact or namespace, or a fact and a relation it refers to, are ordered (P4).

## What the readers and Check rest on

| Reader or Check statement | Given by |
| --- | --- |
| FRG1, exactly what is stored | P2, P3, P4 |
| FRG3, when it was written | P3 |
| FRG5, the right kind | P2, P3 |
| RRG1, live or none | P1, P2, P4 |
| RRG2, its own identifier and epoch | P1 |
| RRG3, the same meaning | P1 |
| RRG9, finitely many relations | P1 |
| FRA3 and RRA3, `R` is closed | P6 |
| FRG7 and RRG5, one view | P4, P6 |
| A5 of Check, the latest catches up | P7 |

The rest of each reader's contract is the reader's own work.

## End to end

These take Check's guarantees and Write's together.

- **A check after a write sees it.** Once a write is acknowledged, a check that carries its token gives a verdict from a view that holds it (G8). By P5 the latest the store reports has reached the token by then, so only a check that uses an older copy of the latest gives an error, and that one says to retry (E20).
- **Writes in sequence are seen in sequence.** If one write was acknowledged before another started, a view that holds the second holds the first. Follows from P4 and P6.

## Edge cases

PE1. **A write that stalls.** One write is stamped 5 and stalls. Another, stamped 7, is stored. The newest closed revision is 4 until the first is stored or can never be, and the second isn't acknowledged before then. Tests P5, P6.

PE2. **A writer that stops halfway.** It stamps a write 5 and crashes before storing it. 5 closes once nothing can store that write any more. Tests P6, P7.

PE3. **A write given up on that is stored after all.** The write in PE2 was only slow, and reaches the store after 5 closed. The store must refuse it, or a check at 5 before and one after could differ. Tests P6.

PE4. **A stamp taken late.** The latest is reported as 7. A write that is stamped after that must get 8 or later. One stamped 6 before it, and not stored, is refused. Tests P6.

PE5. **A copy that is behind.** A write stamped 5 is stored, and 5 is closed. A reader at 5 reads a copy that doesn't have the write. P6 holds, and the reader must wait or give a failed read. Tests FRG8, RRG6.

## Open questions

- **How a reader knows a copy is current.** Some stores can say how far a copy has got, and some can only be asked for a current read each time.
