---
title: Fact rows
type: specification
summary: The bytes of a stored fact, the order its rows sort in, and what makes a row well formed.
status: evolving
---

# Fact rows

A stored fact reaches Check as a *row*, a short string of bytes that holds only integers. *Check* here is the Check library. Each span of a fact has a row of its own. [Bytecode](bytecode.md) is the form a relation's rewrite takes.

## Format

```ebnf
⟨row⟩         ::= ⟨subjectset⟩ ⟨subject⟩ ⟨written⟩ [ ⟨closed⟩ ]
⟨subjectset⟩  ::= ⟨namespace⟩ ⟨relation⟩ ⟨resource⟩
⟨subject⟩     ::= 1 ⟨identity⟩
                | 2 ⟨subjectset⟩
                | 3 ⟨namespace⟩ ⟨resource⟩
⟨written⟩     ::= ⟨revision⟩
⟨closed⟩      ::= ⟨revision⟩
```

- The first ⟨subjectset⟩ is the one the fact is stored under.
- The number that starts a ⟨subject⟩ is its *kind*: 1 is an identity, 2 is a subjectset, and 3 is a resource member such as `folder:specs#...`.
- ⟨namespace⟩ and ⟨relation⟩ are the ids of names, the same ids that bytecode uses.
- ⟨resource⟩ and ⟨identity⟩ are the ids of a resource id and of an identity. One pool gives both, so the same number can stand for either, and its place in the row says which.
- ⟨written⟩ and ⟨closed⟩ are the revisions the span opened and closed at. A row with no ⟨closed⟩ has a span that is still open. [One timeline](https://github.com/dzong-labs/Sungma/blob/main/docs/specs/one-timeline.md#spans) says when a span opens and closes, and which revisions it covers.

## Layout

Each integer is unsigned, with the most significant byte first (big-endian):

| Part | Bytes |
| --- | --- |
| Namespace, relation | 4 each |
| Resource, identity | 8 each |
| Kind | 1 |
| Written, closed | 8 each |

So the kind settles how long a row is:

| Kind | Subject | Open span | Closed span |
| --- | --- | --- | --- |
| 1, identity | 8 | 33 | 41 |
| 2, subjectset | 16 | 41 | 49 |
| 3, resource member | 12 | 37 | 45 |

There is no header and no padding, and a row doesn't hold its own length: whatever stores or sends it keeps that. In a store of keys and values, everything up to ⟨written⟩ is the key, and ⟨closed⟩ is the value.

A kind never changes its meaning, and the number of a retired one isn't used again, since a stored row outlives the program that wrote it. A new kind gets a new number, and a Check that doesn't know it refuses the row as bad data.

## Order

Rows sort by their bytes. Each integer starts with its most significant byte, so that is also the order of the numbers: by subjectset, then by kind, then by subject, then by the revision written at.

So everything stored under one subjectset is a single run, with its identities first, then its subjectsets, then its resource members. Each question a [`FactReader`](../fact-reader-assume-guarantee.md#model) is asked is about the rows that start with the same bytes:

| Question | Rows that start with |
| --- | --- |
| `subjects(n, R)` | `n` |
| `subjectsets(n, R)` | `n`, then the kind 2 |
| `written(n, s, R)` | `n`, then `s` with its kind |

## Well formed

A row is *well formed* when its kind is 1, 2 or 3, its length is one of the two for that kind, and its span doesn't close before it opens. Any other row is bad data.

An id that nothing has doesn't make a row malformed.

## Examples

With the names `file` 1, `folder` 2, `parent` 3, `viewer` 4, `team` 6 and `member` 7, the resource ids `x` 10, `specs` 11 and `eng` 12, and the identity `alice` 100:

| Fact | Row, in hex |
| --- | --- |
| `file:x#viewer@alice`, written at 15 | `00000001 00000004 000000000000000a 01 0000000000000064 000000000000000f` |
| `file:x#viewer@team:eng#member`, written at 16 | `00000001 00000004 000000000000000a 02 00000006 00000007 000000000000000c 0000000000000010` |
| `file:x#parent@folder:specs#...`, written at 17 | `00000001 00000003 000000000000000a 03 00000002 000000000000000b 0000000000000011` |
| `file:x#viewer@alice`, written at 15 and closed at 20 | `00000001 00000004 000000000000000a 01 0000000000000064 000000000000000f 0000000000000014` |

None of these is well formed:

| Row | Why |
| --- | --- |
| nothing | There is no kind. |
| the first example, with 4 for its kind | No kind is 4. |
| the first example, with 2 for its kind | A row of kind 2 has 41 bytes or 49, and this has 33. |
| the first example, without its last byte | A row of kind 1 has 33 bytes or 41, and this has 32. |
| the first example, closed at 14 | It closes before it opens. |

## Choices

### Whether kinds have rows of one width

**Chosen:** each kind has its own.

| Option | For | Against |
| --- | --- | --- |
| One width for all | A row's place can be worked out from its number. | A row for an identity, likely the most common, grows by 8 bytes that mean nothing. |
| **A width for each kind** | No byte is wasted. | Rows have to be found by their bytes or an index. |

**Reconsider if** Check gets a file format of its own, where rows of one width can be searched faster.

### How wide an identity is

**Chosen:** 64 bits.

| Option | For | Against |
| --- | --- | --- |
| 32 bits | Four bytes less in each row for an identity. | Identities need a pool of their own, with room for four billion. |
| **64 bits** | One pool gives the ids of resource ids and identities, and it won't run out. | Four bytes more. |
