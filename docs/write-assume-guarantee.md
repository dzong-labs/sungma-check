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

P3. **Valid facts.** Every stored fact is one Write accepted. Write judged it by the newest namespace versions it could read: everything the fact refers to was live in them, and its relation's constraints admitted the subject. A write that overlaps may have replaced one of those versions at or before the revision the fact was written at. If that retired a relation the fact names, and none of that name is live at the fact's revision, the fact never counts, since a later relation of the same name has a later epoch. If another of that name had been introduced by then, the fact refers to that one, and counts, though its constraints weren't asked (PE8). The store has the revision the fact was written at, and has that right. The spans of one fact don't overlap.

P4. **Whole writes, ordered by revision.** A write takes one revision, and is stored whole at that revision or not at all. A write that starts after another was acknowledged takes a later revision.
- What holds at a revision depends on the revisions of the writes, and never on the order they were stored in. So a write that is stored late never undoes one with a later revision.
- Writes that overlap may take the same revision, and the view there holds them all. If one adds a fact and another retires it, the fact is retired. One write never does both to the same fact.
- A version of a namespace is stored only if the one it was based on is still the newest, and only at a later revision than that one.

P5. **Acknowledged means readable.** A write is acknowledged only once the latest revision the store reports has reached its own, which is then closed (P6). A check that carries its token, and reads the latest from the store, never finds the token ahead. One that keeps a copy of the latest may, until the copy catches up (E20). The waiting is done by the write, so that reads can be fast. Commit-wait gives the order in P4, and doesn't by itself give this: it waits for clocks, not for other writes to be stored.

P6. **The latest is closed.** The latest revision the store reports is closed, and so is every earlier one. It never goes back to an earlier one. So Write never stores a write at or before a revision that has been reported, however long ago that write was stamped, and stamps new ones after it. Whether a write is still in time has to be a condition of the transaction that stores it: a check made any earlier can be out of date by the time the write is stored. Readers are created only at revisions the store has reported, or earlier ones (FRA2, RRA2). This is what they assume in FRA3 and RRA3.

P7. **Every revision closes.** Every revision is closed in the end, a write whose writer stopped halfway included, and the latest the store reports reaches or passes that of every stored write. No writer can hold this up for longer than a set time, whether it stopped, hangs, or goes on running with a write it can't get stored.

Writes needn't be stored in the order of their revisions. Only the versions of one namespace are, each after the one it's based on (P4).

## Assumptions

WA stands for Write assumption. None names a product.

WA1. **The clock bounds actual time.** Actual time is between the earliest and the latest bound of every reading, on every machine that stamps writes. P4, P5 and P6 rest on it.

WA2. **Conditional transactions.** The database stores all of a transaction's items or none, and only if the transaction's conditions hold at that moment, those on items kept elsewhere in it included. P4 and P6 rest on it.

WA3. **Current reads.** A read that asks for it finds everything stored before the read began. P3 to P6 rest on it.

WA4. **Something keeps running.** The database answers in the end, clocks go on, and there is always one process that works, to find that another has fallen behind. Only P7 rests on it.

WA5. **Nobody else writes.** Only Write can change the facts, the namespaces and what it keeps beside them, the latest revision and whatever that is worked out from included. Which processes are part of Write is a right like any other, given by a subjectset. The one exception is setup, whose right comes from the host it runs on. P1 to P6 rest on it.

Who may write, and how Write knows them, isn't said here. That is about Write as a service, and this is only about what it owes the readers.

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
| A5 of Check, the latest covers what is acknowledged | P5, P7, WA3 |

The rest of each reader's contract is the reader's own work.

## End to end

These take Check's guarantees and Write's together.

- **A check after a write sees it.** Once a write is acknowledged, a check that carries its token gives a verdict from a view that holds it (G8). By P5 the latest the store reports has reached the token by then, so only a check that uses an older copy of the latest gives an error, and that one says to retry (E20).
- **Writes in sequence are seen in sequence.** If one write was acknowledged before another started, a view that holds the second holds the first. Follows from P4 and P6.

## Edge cases

PE1. **A write that stalls.** One write is stamped 5 and stalls. Another, stamped 7, is stored. The newest closed revision is 4 until the first is stored or can never be, and the second isn't acknowledged before then. Tests P5, P6.

PE2. **A writer that stops halfway.** It stamps a write 5 and crashes before storing it. 5 closes once nothing can store that write any more. Tests P6, P7.

PE3. **A write given up on that is stored after all.** The write in PE2 was only slow, and reaches the store after 5 closed. It must not be stored, or a check at 5 before and one after could differ. The writer can't tell that it is late, so the condition in its transaction has to fail (WA2). Tests P6.

PE4. **A stamp taken late.** The latest is reported as 7. A write that is stamped after that must get 8 or later. One stamped 6 before it, and not stored by then, never is. Tests P6.

PE5. **A copy that is behind.** A write stamped 5 is stored, and 5 is closed. A reader at 5 reads a copy that doesn't have the write. P6 holds, and the reader must wait or give a failed read. Tests FRG8, RRG6.

PE6. **A relation retired while a fact is written.** `team:eng#member@alice` is stamped 7 and judged by a version that declares `member`. Another write, stamped 6, retires `member`, and is stored first. The fact is stored at 7, where no `member` is live, and never counts. If `team` introduces `member` again at 9, the fact is still older than the new epoch. Tests P3.

PE7. **An older write stored later.** Bob has been a member since 50. A write stamped 100 adds him again, and is stored before one stamped 95 that retires him. At 95 he isn't a member, and at 100 he is, the same as if they had been stored in the other order. Tests P4.

PE8. **A relation replaced while a fact is written.** `viewer` admits anybody. It is retired at 5, and another `viewer`, which admits only teams, is introduced at 6. `file:x#viewer@alice` is stamped 7 and was judged by the first version. It refers to the second `viewer`, and counts, though that one wouldn't have admitted it. It takes a fact stamped before the retirement was stored, on a clock whose latest bound was already past the whole of the retirement, its acknowledgement and the new version's stamp. Tests P3.

PE9. **A writer that stops before its first write.** It starts, and crashes before it has stamped anything or told the others anything. The others' writes go on being acknowledged, after a set time at the most. Tests P7.

PE10. **A writer that runs and can't finish.** It goes on telling the others that it is well, with a write it never gets stored. After the set time it no longer counts, and its write can never be stored. Tests P6, P7.

## Open questions

- **How a reader knows a copy is current.** Some stores can say how far a copy has got, and some can only be asked for a current read each time.
