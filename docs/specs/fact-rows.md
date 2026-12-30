---
title: Fact rows
type: specification
summary: The form a stored fact takes for Check, the order the rows sort in, how a read at a revision uses them, and what makes a row well formed.
status: evolving
---

# Fact rows

A stored fact reaches Check as a *row*, a short string of bytes that holds only integers. *Check* here is the Check library. Whatever fills the store writes the rows, and a [`FactReader`](../fact-reader-assume-guarantee.md) reads them. [Bytecode](bytecode.md) is the same thing for a relation's rewrite.

This says what one row holds and how rows sort. How a store keeps them in files or in memory, packs them or copies them is its own concern.

## Format

A row is a *key*, followed by an end when the fact's span has one:

```ebnf
⟨row⟩         ::= ⟨key⟩ [ ⟨ended⟩ ]
⟨key⟩         ::= ⟨subjectset⟩ ⟨subject⟩ ⟨written⟩
⟨subjectset⟩  ::= ⟨namespace⟩ ⟨relation⟩ ⟨resource⟩
⟨subject⟩     ::= 1 ⟨identity⟩
                | 2 ⟨namespace⟩ ⟨resource⟩
                | 3 ⟨subjectset⟩
⟨written⟩     ::= ⟨revision⟩
⟨ended⟩       ::= ⟨revision⟩
```

- The first ⟨subjectset⟩ is the one the fact is stored under, the one it binds its subject to.
- The number that starts a ⟨subject⟩ is its *kind*: 1 is an identity, 2 is a resource member such as `folder:specs#...`, and 3 is a subjectset.
- ⟨namespace⟩ and ⟨relation⟩ are the ids of names. One table gives both their ids, and they are the ids bytecode uses.
- ⟨resource⟩ and ⟨identity⟩ are the ids of a resource id and of an identity. One pool gives both, so the same number can stand for either. The place it has in the row, and the kind, say which.
- ⟨written⟩ is the revision the fact's span opened at.
- ⟨ended⟩ is the first revision the span doesn't cover: where the fact was retired, or written again. A row without one has a span that is still open.

A fact retired and written again has a row for each span.

## Layout

Each integer is unsigned, with the most significant byte first (big-endian):

| Part | Bytes |
| --- | --- |
| Namespace, relation | 4 each |
| Resource, identity | 8 each |
| Kind | 1 |
| Written, ended | 8 each |

So the kind settles how long a row is:

| Kind | Subject | Row with an open span | Row with an end |
| --- | --- | --- | --- |
| 1, identity | 8 | 33 | 41 |
| 2, resource member | 12 | 37 | 45 |
| 3, subjectset | 16 | 41 | 49 |

There is no header and no padding, and a row doesn't hold its own length: whatever stores or sends it keeps that. A store of keys and values can hold the key as one and the end as the other, with no value for an open span.

A kind never changes its meaning, and the number of a retired one isn't used again, since a stored row outlives the program that wrote it. A new kind gets a new number, and a reader that doesn't know it refuses the row as bad data. `subjectsets` and `written` look only at some kinds, so they can pass by a row whose kind they don't know. So no row of a new kind is written until every reader knows it.

## Order

Rows sort by the bytes of their keys. Each integer starts with its most significant byte, so that is also the order of the numbers:

1. By subjectset, so all that is stored under one is a single run, which starts with the same 16 bytes.
2. By kind, so a run has its identities first, then its resource members, then its subjectsets.
3. By subject, so the spans of one fact are next to each other.
4. By when they were written, oldest first.

No two rows have the same key. They would be one fact, written twice at one revision, and that is one span.

## Reading at a revision

A row *covers* `R` when its fact was written at or before `R`, and it has no end or one after `R`. The rows that cover `R` are what [`FactReader`](../fact-reader-assume-guarantee.md#model) calls `stored(n, R)`, with ⟨written⟩ as `w`. A row that doesn't cover `R` is passed over. It isn't bad data, whether its span ended by `R` or opened after it.

Each question a reader is asked is a run of rows:

| Question | Rows whose key starts with |
| --- | --- |
| `subjects(n, R)` | `n` |
| `subjectsets(n, R)` | `n`, then the kind 3 |
| `written(n, s, R)` | `n`, then `s` with its kind |

The spans of one fact don't overlap, so at most one row answers `written`: the last one written at or before `R`, if it covers `R`.

A row says what is stored, and not whether the fact counts. Check judges that, from ⟨written⟩ and the epochs of the relations the fact refers to. No row holds an epoch.

## Writing

Writes can reach the store in any order. The rows for a revision have to be complete before the store reports it as its latest, and they are the ones that this gives:

- Apply every write in order of revision and, at one revision, what it adds before what it retires.
- Adding a fact opens a span, with a row of its own. If the fact has a span still open, that one ends there.
- Retiring a fact ends its open span. If it has none, nothing changes.

So a row is never removed, and an end is never lost. A write stored late, or stored twice, must not put a row with an open span in place of one that has ended. A retirement stored before the fact it retires has to be kept until the fact is.

Then the spans of one fact never overlap. A reader relies on that, and doesn't check it.

## Well formed

A row is *well formed* when all of these hold:

- It is long enough to have a kind, and the kind is 1, 2 or 3.
- Its length is one of the two for its kind.
- Its end, if it has one, isn't before the revision it was written at.

Any other row is bad data. A read that comes to one is an error, and never the rest of the run.

This finds a row that was written wrong, not one that was damaged later: a row with one number changed is a well-formed row for another fact. The store has to notice damage itself, such as with a checksum, and give a failed read.

A row may end at the revision it was written at. Writes that overlap can add a fact and retire it at one revision, and then its span covers nothing.

An id that no name or text has doesn't make a row malformed, and a reader can't tell.

## Examples

With the names `file` 1, `folder` 2, `parent` 3, `viewer` 4, `team` 6 and `member` 7, the resource ids `x` 10, `specs` 11 and `eng` 12, and the identity `alice` 100:

| Fact | Row, in hex |
| --- | --- |
| `file:x#viewer@alice`, written at 15 | `00000001 00000004 000000000000000a 01 0000000000000064 000000000000000f` |
| `file:x#viewer@team:eng#member`, written at 16 | `00000001 00000004 000000000000000a 03 00000006 00000007 000000000000000c 0000000000000010` |
| `file:x#parent@folder:specs#...`, written at 17 | `00000001 00000003 000000000000000a 02 00000002 000000000000000b 0000000000000011` |
| `file:x#viewer@alice`, written at 15 and ended at 20 | `00000001 00000004 000000000000000a 01 0000000000000064 000000000000000f 0000000000000014` |

The last is the first with its span ended. It covers 15 to 19.

None of these is well formed:

| Row | Why |
| --- | --- |
| nothing | There is no kind. |
| the first example, with 4 for its kind | No kind is 4. |
| the first example, with 3 for its kind | A row of kind 3 has 41 bytes or 49, and this has 33. |
| the first example, without its last byte | A row of kind 1 has 33 bytes or 41, and this has 32. |
| the first example, ended at 14 | It ends before it was written. |

## Choices

### Where a span's end is kept

**Chosen:** in the fact's own row, outside the key.

| Option | For | Against |
| --- | --- | --- |
| A row of its own for each retirement | Nothing stored is ever written over. | Every read has to match retirements with the facts they end, and one that is missed makes a retired fact hold. |
| **In the fact's row** | Each row says by itself whether it covers `R`. | The row is written once more when the span ends, and a late write must not undo that. |

**Reconsider if** the store chosen can only add.

### Whether ended spans stay in the run

**Chosen:** they do.

| Option | For | Against |
| --- | --- | --- |
| Moved elsewhere when they end | A read at the latest revision passes over nothing. | A check that has started at `R` can lose a row that covers `R`, and a read at an older revision has two places to look. |
| **Left where they are** | One run answers at every revision. | A fact retired and written again many times makes its run longer. |

**Reconsider if** runs hold enough ended spans for reads to show it.

### Whether kinds have rows of one width

**Chosen:** each kind has its own.

| Option | For | Against |
| --- | --- | --- |
| One width for all | A row's place can be worked out from its number. | A row for an identity, likely the most common, grows by 8 bytes that mean nothing and have to be checked. |
| **A width for each kind** | No byte is wasted. | Rows have to be found by their key or an index. |

**Reconsider if** a store keeps rows in files of its own. It can keep a file for each kind, and for spans with and without an end, with one width in each.

### How wide an identity is

**Chosen:** 64 bits.

| Option | For | Against |
| --- | --- | --- |
| 32 bits | Four bytes less in each row for an identity. | Identities need a pool of their own, with room for four billion. |
| **64 bits** | One pool gives the ids of resource ids and identities, and it won't run out. | Four bytes more. |
