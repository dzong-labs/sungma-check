---
title: Write and store assume-guarantee
type: note
summary: What Write and the store owe the readers Check reads through, so that the view at a revision is complete and right.
status: draft
---

# Write and store assume-guarantee

Check promises a right verdict for the view at `R`, and its readers promise that the view is complete and never changes. This says what Write and the store must do for a reader to keep that promise. It rests on the contracts of [`RelationReader`](relation-reader-assume-guarantee.md) and [`FactReader`](fact-reader-assume-guarantee.md), and they don't rest on it. The model and the symbols are those of [Check's document](check-assume-guarantee.md).

## Model

- A write is *stamped* with its revision before it is stored, so writes can be stored in another order than their revisions.
- A write is *stored* when every read a reader makes finds it. A copy that hasn't caught up doesn't count.
- A write is *acknowledged* when its caller is told it is done.
- A revision is *closed* once every write stamped at or before it is stored, or never will be. The view at a closed revision is complete and never changes. When a revision is closed, so is every earlier one.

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

P5. **Acknowledged means readable.** A write is acknowledged only once its revision is closed, so a check that carries its token needn't wait. The waiting is done by the write, so that reads can be fast. Commit-wait gives the order in P4, and doesn't by itself give this: it waits for clocks, not for other writes to be stored.

P6. **The latest is closed.** The latest revision the store reports is closed. A reader is created only at a revision the store has reported, or an earlier one, so its view is complete.

P7. **Every revision closes.** Every revision is closed in the end, a write whose writer stopped halfway included, and the latest the store reports reaches or passes that of every stored write.

Writes needn't be stored in the order of their revisions. Only those that touch the same fact or namespace, or a fact and a relation it refers to, are ordered (P4).

## What the readers and Check rest on

| Contract | Given by |
| --- | --- |
| FRG1, exactly what is stored | P2, P3, P4 |
| FRG3, when it was written | P3 |
| FRG5, the right kind | P2, P3 |
| RRG1, live or none | P1, P2, P4 |
| RRG2, its own identifier and epoch | P1 |
| RRG3, the same meaning | P1 |
| RRG9, finitely many relations | P1 |
| FRG7 and RRG5, one view | P4, P6 |
| FRG8 and RRG6, complete | P6 |
| A5 of Check, the latest catches up | P7 |

The rest of each reader's contract is the reader's own work.

## End to end

These take Check's guarantees and Write's together.

- **A check after a write sees it.** Once a write is acknowledged, a check that carries its token gives a verdict from a view that holds it (G8). P5 is what keeps that from failing for want of a closed revision, as long as the latest the store reports has caught up.
- **Writes in sequence are seen in sequence.** If one write was acknowledged before another started, a view that holds the second holds the first. Follows from P4 and P6.

## Edge cases

PE1. **A write that stalls.** One write is stamped 5 and stalls. Another, stamped 7, is stored. The newest closed revision is 4 until the first is stored or can never be, and the second isn't acknowledged before then. Tests P5, P6.

PE2. **A writer that stops halfway.** It stamps a write 5 and crashes before storing it. 5 closes once nothing can store that write any more. Tests P6, P7.

PE3. **A write given up on that is stored after all.** The write in PE2 was only slow, and reaches the store after 5 closed. The store must refuse it, or a check at 5 before and one after could differ. Tests P6.

PE4. **A stamp taken late.** The latest is reported as 7. A write that is stamped after that must get 8 or later. Tests P6.

PE5. **A copy that is behind.** A write is stored on one copy, and a reader reads another that doesn't have it. The write doesn't count as stored for that reader, so its revision isn't closed there. Tests P6.

## Open questions

- **How the store knows what is closed.** An acknowledgement can be held up by a slower write with an earlier stamp, whichever way is chosen:

  | Way | How | Cost |
  | --- | --- | --- |
  | An in-flight table | Each write registers before it is stamped and is removed once it is stored. The newest closed revision is just below the oldest entry. | A writer that crashes leaves its entry behind. Entries have to expire, and an expired write has to be kept from being stored (PE3). |
  | A floor | One number, raised every so often. Each write's transaction checks that its stamp is above it, so nothing at or before the floor can be stored. | A write waits for the next raise before it is acknowledged. Many transactions checking one row may contend for it. |
  | A head row | Every write moves one row, on condition that nobody moved it first. | Writes line up for that row. |

- **How a reader knows a copy is current.** Some stores can say how far a copy has got, and some can only be asked for a current read each time.
