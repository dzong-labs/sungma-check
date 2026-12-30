---
title: Fact rows
type: specification
summary: The bytes of a fact, the order its rows sort in, and what makes a row well formed.
status: evolving
---

# Fact rows

A stored fact reaches Check as a *row*, a short string of bytes that holds only integers. *Check* here is the Check library. A row says what the fact is, and not when it holds: a store keeps the revisions of the fact's spans beside the row. [Bytecode](bytecode.md) is the form a relation's rewrite takes.

## Format

```ebnf
⟨row⟩         ::= ⟨subjectset⟩ ⟨subject⟩
⟨subjectset⟩  ::= ⟨namespace⟩ ⟨relation⟩ ⟨resource⟩
⟨subject⟩     ::= 1 ⟨identity⟩
                | 2 ⟨subjectset⟩
                | 3 ⟨namespace⟩ ⟨resource⟩
```

- The first ⟨subjectset⟩ is the one the fact is stored under.
- The number that starts a ⟨subject⟩ is its *kind*: 1 is an identity, 2 is a subjectset, and 3 is a resource member such as `folder:specs#...`.
- ⟨namespace⟩ and ⟨relation⟩ are the ids of names, the same ids that bytecode uses.
- ⟨resource⟩ is the id of a resource id, and ⟨identity⟩ is the id of an identity. Names, resource ids and identities each have ids of their own, so the same number can stand for one of each, and its place in the row says which.

## Layout

Each integer is unsigned, with the most significant byte first (big-endian):

| Part | Bytes |
| --- | --- |
| Namespace, relation, identity | 4 each |
| Resource | 8 |
| Kind | 1 |

So the kind settles how long a row is. It is always the 17th byte:

| Kind | Subject | Row |
| --- | --- | --- |
| 1, identity | 4 | 21 |
| 2, subjectset | 16 | 33 |
| 3, resource member | 12 | 29 |

There is no header and no padding.

A kind never changes its meaning, and the number of a retired one isn't used again, since a stored row outlives the program that wrote it. A new kind gets a new number, and a Check that doesn't know it refuses the row as bad data.

## Order

Rows sort by their bytes. Each integer starts with its most significant byte, so that is also the order of the numbers: by subjectset, then by kind, then by subject.

So everything stored under one subjectset is a single run, with its identities first, then its subjectsets, then its resource members. Each question a [`FactReader`](../fact-reader-assume-guarantee.md#model) is asked is about the rows that start with the same bytes:

| Question | Rows that start with |
| --- | --- |
| `subjects(n, R)` | `n` |
| `subjectsets(n, R)` | `n`, then the kind 2 |
| `written(n, s, R)` | `n`, then `s` with its kind |

## Well formed

A row is *well formed* when its kind is 1, 2 or 3 and its length is the one for that kind. Any other row is bad data.

An id that nothing has doesn't make a row malformed.

## Examples

With the names `file` 1, `folder` 2, `parent` 3, `viewer` 4, `team` 6 and `member` 7, the resource ids `x` 10, `specs` 11 and `eng` 12, and the identity `alice` 100:

| Fact | Row, in hex |
| --- | --- |
| `file:x#viewer@alice` | `00000001 00000004 000000000000000a 01 00000064` |
| `file:x#viewer@team:eng#member` | `00000001 00000004 000000000000000a 02 00000006 00000007 000000000000000c` |
| `file:x#parent@folder:specs#...` | `00000001 00000003 000000000000000a 03 00000002 000000000000000b` |

None of these is well formed:

| Row | Why |
| --- | --- |
| nothing | There is no kind. |
| the first example, with 4 for its kind | No kind is 4. |
| the first example, with 2 for its kind | A row of kind 2 has 33 bytes, and this has 21. |
| the first example, without its last byte | A row of kind 1 has 21 bytes, and this has 20. |

## Choices

### Which comes first, the subjectset or the kind

**Chosen:** the subjectset.

| Option | For | Against |
| --- | --- | --- |
| The kind | The first byte says how long the row is. | Rows sort by kind first, so the facts under one subjectset are in three places. |
| **The subjectset** | All that is stored under one subjectset is a single run. | The kind has to be read from the middle of the row, though always at the same place. |

**Reconsider if** a store keeps each kind in a table of its own. The kind then belongs to the table.

### Whether kinds have rows of one width

**Chosen:** each kind has its own.

| Option | For | Against |
| --- | --- | --- |
| One width for all | A row's place can be worked out from its number. | A row for an identity, likely the most common, grows by 12 bytes that mean nothing. |
| **A width for each kind** | No byte is wasted. | Rows have to be found by their bytes or an index. |

**Reconsider if** Check gets a file format of its own, where rows of one width can be searched faster.

### How wide an identity is

**Chosen:** 32 bits.

| Option | For | Against |
| --- | --- | --- |
| 64 bits, as a resource id has | Resource ids and identities can share one table of ids. | Four more bytes in each row for an identity, for ids that will never be used. |
| **32 bits** | Shorter rows, and room for four billion identities. | Identities need a table of ids of their own. |
