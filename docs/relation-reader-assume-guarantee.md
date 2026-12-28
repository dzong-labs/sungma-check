---
title: RelationReader assume-guarantee
type: note
summary: What RelationReader owes Check when it is asked for a relation, what it may assume, and the edge cases that test each statement.
status: evolving
---

# RelationReader assume-guarantee

Check creates a `RelationReader` at one revision, and asks it for one relation at a time. This says what every implementation must give back, whether it reads a table, a file or a cache. The model and the symbols are those of [Check's own document](check-assume-guarantee.md), and [`FactReader`](fact-reader-assume-guarantee.md) is the other half of what Check reads.

## Model

A *namespace* is a scope that holds relations, and a *relation* is a named rewrite rule in one. Check needs three things about a relation:

- its *identifier*, the namespace and the name. A retired relation and a later one of the same name share it.
- its *epoch*, which tells those two apart. The identifier and the epoch together name one relation.
- its *rewrite*, as bytecode.

A reader is created at a revision `R` and answers only at `R`, so `R` isn't part of any question. A check creates both its readers at the same `R`. This one is asked for the relation with identifier `i`:

```
relation(i, R) = (i, e, b)   when a relation with identifier i is live at R,
                             e is its epoch, and b is its rewrite at R as bytecode
                 none        when no such relation is live at R
```

What is live at `R` is judged by the *view at `R`*: every write at or before `R`, each of them whole, and none after.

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

RRG stands for relation reader guarantee, RRA for relation reader assumption and RRE for relation reader edge case.

RRG1. **Live or none.** The answer is `relation(i, R)`, or an error. It is never none because it couldn't tell: that is an error.

RRG2. **Its own identifier and epoch.** The relation carries the `i` that was asked for, and its epoch, the revision of the version that introduced it. The epoch is never later than `R`.

RRG3. **The same meaning.** The bytecode means what the rewrite in that namespace version means: for any facts, the table in Check's document gives both the same closure. It needn't have the same shape, so `a | b | c` may be one union of three or two of two.

RRG4. **Well formed.** The bytecode is well formed. Bytecode that isn't is bad data, and never reaches the evaluator.

RRG5. **One view.** Every answer the reader gives comes from the view at `R`, and so does every answer of the `FactReader` created with it. In particular, two relations of one namespace come from one version of it (RRE5).

RRG6. **Nothing stored is left out.** The answer takes in every write at or before `R` that the store holds. With RRA3, that is every write at or before `R`. A reader over a cache or a copy that is behind the store waits for it to catch up, or gives a failed read.

RRG7. **The same every time.** The same `i` at the same `R` always gets the same answer, or an error, whichever reader gives it and whenever. The bytecode may differ in shape. Follows from RRG1, RRG2, RRG3, RRG6 and RRA3.

RRG8. **Says what went wrong.** A read that didn't finish is a failed read. A stored item that can't be read as a relation is bad data: bytecode that isn't well formed, a missing epoch, or one later than `R`.

RRG9. **Ends.** Every read gives an answer or an error in bounded time. Only finitely many relations are live at `R`.

## Assumptions

RRA1. **One revision for one check.** A check creates both readers at the same `R`, and makes every read through them, those for whether the caller may ask included.

RRA2. **A reported revision.** Readers are created at or before a revision the store has reported as its latest, and never at one still to come.

RRA3. **`R` is closed.** Before a reader is created at `R`, every write at or before `R` that ever will be stored has been, in whatever order. None is stored later, whether it was already under way or not yet made. So the view at `R` is complete and never changes. A reader can't check this: a write that hasn't been stored looks the same as one nobody made. Trusted. It is what lets RRG1, RRG5, RRG6 and RRG7 hold for every write at or before `R`, and not only for those stored so far.

What an implementation assumes about its own store belongs with the implementation, along with how that gives RRG1 to RRG9. One that keeps a cache or a copy has two things to show: that an entry is never used at a revision it doesn't hold at (RRE3), and that it has every write at or before `R` that the store holds before it answers at `R` (RRG6).

## What Check rests on this

| Check assumes | Given by |
| --- | --- |
| A1, one complete view, apart from looking up names | RRG1, RRG2, RRG3, RRG5, RRG6 and RRG7 with RRA3, and RRG9 for finitely many relations |
| A3, reads end | RRG9 |
| Bad data is noticed | RRG4, RRG8 |

Check can't see RRG1, RRG2, RRG3, RRG5, RRG6 or RRA3 fail. If one does, a verdict can be wrong with nothing to show it. RRG4 is checked when the bytecode is built.

## Edge cases

Take `viewer` in namespace `file`.

RRE1. **Never introduced, retired, or no namespace.** All three are none. The reader doesn't say which. Tests RRG1.

RRE2. **Before it was introduced.** `viewer` is introduced at 10. At 9 it is none, and at 10 it is live. Tests RRG1.

RRE3. **Retired, then another of the same name.** `viewer` is introduced at 10 and retired at 20, and another is introduced at 30. At 15 the epoch is 10, at 25 there is none, and at 35 the epoch is 30. The identifier is the same throughout, so a cache keyed by the identifier alone would give the first `viewer` at 35. Tests RRG1, RRG2.

RRE4. **A new rewrite for the same relation.** `viewer` is introduced at 10 as `this`, and a version at 20 makes it `this | owner`. At 25 the rewrite is the new one, and the epoch is still 10. If the epoch moved to 20, facts written between 10 and 20 would stop counting. Tests RRG2, RRG3.

RRE5. **Two relations of one namespace, read apart.** Until 20, `viewer` is `this` and `editor` is `viewer`. A version at 20 swaps them: `editor` is `this` and `viewer` is `editor`. A check that got `viewer` from the new version and `editor` from the old would find each defined as the other, and nobody in either. Both must come from one version, though they are read apart. Tests RRG5.

RRE6. **A fact seen, and not its relation.** `team`'s first version is stamped 5, and `team:eng#member@alice` is stamped 7. At 7 the reader must find `member`, or alice would be out. This is E37 of Check's document. Tests RRG6, RRA3.

RRE7. **A store that is down.** An error, never none. A relation read as none on the excluded side of a `!` would let in everybody it excludes. Tests RRG1, RRG8.

RRE8. **Bytecode cut short.** `4, 3, 1, 2, 5` says a union of three and holds two. Bad data. Tests RRG4, RRG8.

RRE9. **Bytecode with something left over.** `1, 2, 5` is `this`, and then more. Bad data, since reading only the first part could give a wrong rewrite that looks right. Tests RRG4.

RRE10. **A rewrite that names a relation that isn't live.** `(parent, viewer)` leads to a namespace with no `viewer`. The reader answers none for that one when asked, and nothing is wrong with the relation that named it. Tests RRG1.

## Non-guarantees

- Whether whoever asked may know the answer. The reader doesn't evaluate that, so only Check's own code may reach it.
- Why there is none. The `not_defined` in Check's event comes from looking the name up, which isn't this reader's job.
- The rewrite as somebody wrote it. Read keeps that.
- Which subjects a relation's constraints admit. They are judged before a fact is stored.
- That the rewrite's cycles are harmless. Check deals with those.
- What the latest revision is. Whoever starts the check asks for that.

## Choices

### A reader created at `R`, or `R` with every read (RRA1)

**Chosen:** a check creates each reader at its `R`.

| Option | For | Against |
| --- | --- | --- |
| Pass `R` with every read | One reader serves every check. | One wrong `R` mixes two revisions in a check, and nothing shows it. |
| **Create the reader at `R`** | A reader can't answer at another revision. An implementation has somewhere to keep what one check needs. | A reader is made for every check. |

The same `R` doesn't by itself give RRG5. Two reads at `R` can differ if a write at or before `R` is stored between them, which RRA3 rules out.

## Open questions

- **Whether operands carry their length.** A check that stops early in one operand has to scan past the rest of it to reach the next. A length would let it jump, and would be one more thing to get wrong.
- **How deep bytecode may nest.** Nothing here limits it. An evaluator that calls itself for each operator needs a limit, and a rewrite that passes it would have to be refused before it is stored.
