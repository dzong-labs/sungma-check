---
title: RelationReader assume-guarantee
type: note
summary: What RelationReader owes Check when it is asked for a relation, what it may assume, and the edge cases that test each statement.
status: evolving
---

# RelationReader assume-guarantee

Check opens one snapshot at a revision, and asks its `RelationReader` for one relation at a time. This says what every implementation must give back, whether it reads a table, a file or a cache. The model, the symbols and P1 to P5 are those of [Check's own document](check-assume-guarantee.md), and [`FactReader`](fact-reader-assume-guarantee.md) is the other half of what Check reads.

## Model

A *namespace* is a scope that holds relations, and a *relation* is a named rewrite rule in one. Check needs three things about a relation:

- its *identifier*, the namespace and the name. A retired relation and a later one of the same name share it.
- its *epoch*, which tells those two apart. The identifier and the epoch together name one relation.
- its *rewrite*, as bytecode.

A *snapshot* at `R` is a fixed set of writes, all at or before `R`. A check opens one and takes both its readers from it, so `R` is the snapshot's and isn't part of any question. The reader is asked for the relation with identifier `i`:

```
relation(i, R) = (i, e, b)   when a relation with identifier i is live at R,
                             e is its epoch, and b is its rewrite at R as bytecode
                 none        when no such relation is live at R
```

What is live at `R` is judged by the writes in the snapshot. Those are every write at or before `R` once `R` is settled, and until then may leave out some still under way (RR6).

An error can take the place of either. It is a *failed read* or *bad data*, and says which, because only a failed read is worth retrying (G14).

### Bytecode

A rewrite is a list of 32-bit integers, with each operator before its operands:

```ebnf
⟨rewrite⟩      ::= ⟨this⟩ | ⟨computed⟩ | ⟨fact-to⟩ | ⟨union⟩ | ⟨intersection⟩ | ⟨exclusion⟩
⟨this⟩         ::= 1
⟨computed⟩     ::= 2 ⟨name⟩
⟨fact-to⟩      ::= 3 ⟨factset⟩ ⟨name⟩
⟨union⟩        ::= 4 ⟨count⟩ ⟨rewrite⟩ { ⟨rewrite⟩ }     with exactly ⟨count⟩ rewrites
⟨intersection⟩ ::= 5 ⟨count⟩ ⟨rewrite⟩ { ⟨rewrite⟩ }     with exactly ⟨count⟩ rewrites
⟨exclusion⟩    ::= 6 ⟨base⟩ ⟨excluded⟩
⟨base⟩         ::= ⟨rewrite⟩
⟨excluded⟩     ::= ⟨rewrite⟩
⟨factset⟩      ::= ⟨name⟩
```

The order says how the parts nest, so no parentheses are needed. `(this | editor) ! banned`, with `editor` 5 and `banned` 9, is `6, 4, 2, 1, 2, 5, 2, 9`.

A name in bytecode has no namespace. The name in ⟨computed⟩ and the ⟨factset⟩ belong to the relation's own namespace. The other name in ⟨fact-to⟩ belongs to the namespace of whichever resource a fact leads to.

Bytecode is *well formed* when the whole list is one ⟨rewrite⟩, with nothing left over.

## Guarantees

RR1. **Live or none.** The answer is `relation(i, R)`, or an error. It is never none because it couldn't tell: that is an error. Rests on P1, P2 and P4.

RR2. **Its own identifier and epoch.** The relation carries the `i` that was asked for, and the epoch recorded for it in the namespace version that holds at `R`. The epoch is never later than `R`. Rests on P1.

RR3. **The same meaning.** The bytecode means what the rewrite in that namespace version means: for any facts, the table in Check's document gives both the same closure. It needn't have the same shape, so `a | b | c` may be one union of three or two of two. Rests on P1.

RR4. **Well formed.** The bytecode is well formed. Bytecode that isn't is bad data, and never reaches the evaluator. Rests on nothing.

RR5. **One snapshot.** Every answer comes from the snapshot the reader was taken from, and so do the answers of the `FactReader` taken from it. A write is in the snapshot whole or not at all, so if one answer takes it into account, they all do. In particular, two relations of one namespace come from one version of it (RE5). Rests on P4.

RR6. **No acknowledged write missed.** The answer takes into account every write at or before `R` that was acknowledged before the check started. When a fact at or before `R` was acknowledged by then, that includes the namespace versions it was checked against. When `R` was settled by then, it includes every write at or before `R`. It may miss any other write still under way. Rests on P4 and P5.

RR7. **Settled answers don't change.** Checks that start once `R` is settled all get the same answer for `i` at `R`, or an error. Follows from RR1, RR2, RR3 and RR6. The bytecode may differ in shape.

RR8. **Says what went wrong.** A read that didn't finish is a failed read. A stored item that can't be read as a relation is bad data: bytecode that isn't well formed, a missing epoch, or one later than `R`. Rests on nothing.

RR9. **Ends.** Every read gives an answer or an error in bounded time. Rests on the store the implementation reads.

## Preconditions

What Check owes the reader:

RP1. **One snapshot for one check.** Every read in one check, the one for the right to ask included, goes through readers taken from one snapshot.

RP2. **A reported revision.** A snapshot is opened at a revision the store has reported as its latest, then or earlier, and never at one still to come.

What Write owes both readers is P1 to P5.

## Assumptions

What an implementation assumes about its own store belongs with the implementation, along with how that gives RR1 to RR9. One that keeps a cache or a copy has two things to show: that an entry is never used at a revision it doesn't hold at (RE3), and that it never lags behind an acknowledged write (RR6).

## What Check rests on this

| Check assumes | Given by |
| --- | --- |
| A1, exact reads, apart from looking up names | RR1, RR2, RR3, RR5, RR6 |
| A2, revisions settle | RR7, and that every write is stored in the end |
| A3, reads end | RR9 |
| Bad data is noticed, where P1 says it can be | RR4, RR8 |

Check can't see RR1, RR2, RR3, RR5 or RR6 fail. If one does, a verdict can be wrong with nothing to show it. RR4 is checked when the bytecode is built.

## Edge cases

Take `viewer` in namespace `file`.

RE1. **Never introduced, retired, or no namespace.** All three are none. The reader doesn't say which. Tests RR1.

RE2. **Before it was introduced.** `viewer` is introduced at 10. At 9 it is none, and at 10 it is live. Tests RR1.

RE3. **Retired, then another of the same name.** `viewer` is introduced at 10 and retired at 20, and another is introduced at 30. At 15 the epoch is 10, at 25 there is none, and at 35 the epoch is 30. The identifier is the same throughout, so a cache keyed by the identifier alone would give the first `viewer` at 35. Tests RR1, RR2.

RE4. **A new rewrite for the same relation.** `viewer` is introduced at 10 as `this`, and a version at 20 makes it `this | owner`. At 25 the rewrite is the new one, and the epoch is still 10. If the epoch moved to 20, facts written between 10 and 20 would stop counting. Tests RR2, RR3.

RE5. **Two relations of one namespace, read apart.** Until 20, `viewer` is `this` and `editor` is `viewer`. A version at 20 swaps them: `editor` is `this` and `viewer` is `editor`. A check that got `viewer` from the new version and `editor` from the old would find each defined as the other, and nobody in either. Both must come from one version, though they are read apart. Tests RR5.

RE6. **A fact seen, and not its relation.** `team`'s first version is stamped 5, and `team:eng#member@alice` is stamped 7 and acknowledged. At 7 the reader must find `member`, or alice would be out. This is E37 of Check's document. Tests RR6.

RE7. **A store that is down.** An error, never none. A relation read as none on the excluded side of a `!` would let in everybody it excludes. Tests RR1, RR8.

RE8. **Bytecode cut short.** `4, 3, 1, 2, 5` says a union of three and holds two. Bad data. Tests RR4, RR8.

RE9. **Bytecode with something left over.** `1, 2, 5` is `this`, and then more. Bad data, since reading only the first part could give a wrong rewrite that looks right. Tests RR4.

RE10. **A rewrite that names a relation that isn't live.** `(parent, viewer)` leads to a namespace with no `viewer`. The reader answers none for that one when asked, and nothing is wrong with the relation that named it. Tests RR1.

## Non-guarantees

- Why there is none. The `not_defined` in Check's event comes from looking the name up, which isn't this reader's job.
- The rewrite as somebody wrote it. Read keeps that.
- Which subjects a relation's constraints admit. Write has judged them by the time a fact is stored (P3).
- That the rewrite's cycles are harmless. Check deals with those.
- What the latest revision is. Whoever starts the check asks for that.

## Choices

### One snapshot, or the revision on every read (RR5)

**Chosen:** a check opens one snapshot at `R`, and takes both readers from it.

| Option | For | Against |
| --- | --- | --- |
| Pass `R` with every read | Nothing to open. | Until `R` is settled, two reads at `R` can see different writes, and neither reader can tell. |
| **Open one snapshot** | A check can't mix revisions, or writes, by mistake. | The store has to be able to hold a snapshot still for as long as a check runs. |

**Reconsider if** a store can't hold one still, and its revisions are always settled when a check starts.

## Open questions

- **Whether operands carry their length.** A check that stops early in one operand has to scan past the rest of it to reach the next. A length would let it jump, and would be one more thing to get wrong.
- **How deep bytecode may nest.** Nothing here limits it. An evaluator that calls itself for each operator needs a limit, and Write would have to refuse what passes it.
