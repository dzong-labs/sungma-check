---
title: Bytecode
type: specification
summary: The form a relation's rewrite takes for Check, what each opcode means, and what makes bytecode well formed.
status: evolving
---

# Bytecode

A relation's rewrite reaches Check as *bytecode*, a list of unsigned 32-bit integers. *Check* here is the Check library. A compiler writes it, and Check interprets it. Check never sees the language the rewrite was written in.

## Format

Each operator comes before its operands:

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

The order says how the parts nest, so no parentheses are needed.

- A ⟨name⟩ is any 32-bit integer. It stands for a relation name, and has no namespace: a name has the same id in every namespace. The name in ⟨computed⟩ and the ⟨factset⟩ belong to the relation's own namespace. The other name in ⟨fact-to⟩ belongs to the namespace of whichever resource a fact leads to.
- A ⟨count⟩ is from 1 up.
- Nothing limits how deep rewrites nest, so whatever reads bytecode can't rely on it being shallow.

## Layout

As bytes, bytecode is its integers in order, four bytes each, with the most significant byte first (big-endian). There is no header and no padding, and the integers aren't counted: whatever stores or sends the bytes keeps their length. So `2, 5` is these eight bytes, in hex:

```
00000002 00000005
```

Bytes whose number isn't a multiple of four are bad data.

An opcode never changes its meaning, and the number of a retired one isn't used again, since bytecode that is stored outlives the compiler that wrote it. A new opcode gets a new number, and a Check that doesn't know it refuses the bytecode as bad data.

## Meaning

[The Check library's model](../check-assume-guarantee.md#model) defines what each rewrite means. This says which rewrite each opcode is:

| Opcode | Rewrite | In the model |
| --- | --- | --- |
| 1 | this | `this` |
| 2 | computed | `q` |
| 3 | fact to subjectset | `(t, q)`, with the ⟨factset⟩ as `t` and the ⟨name⟩ as `q` |
| 4 | union | `a \| b`, over every operand |
| 5 | intersection | `a & b`, over every operand |
| 6 | exclusion | `a ! b`, with the ⟨base⟩ as `a` and the ⟨excluded⟩ as `b` |

Two lists can mean the same. `a | b | c` may be one union of three or two of two.

## Well formed

Bytecode is *well formed* when the whole list is one ⟨rewrite⟩, with nothing left over. Any other list is bad data, and Check never evaluates it.

A name that no live relation has doesn't make bytecode malformed. It has no rule, so its closure is empty.

## Examples

With `editor` 5, `banned` 9, `parent` 3 and `viewer` 4:

| Rewrite | Bytecode | Bytes, in hex |
| --- | --- | --- |
| `this` | `1` | `00000001` |
| `this \| editor` | `4, 2, 1, 2, 5` | `00000004 00000002 00000001 00000002 00000005` |
| `(this \| editor) ! banned` | `6, 4, 2, 1, 2, 5, 2, 9` | `00000006 00000004 00000002 00000001 00000002 00000005 00000002 00000009` |
| `this \| (parent, viewer)` | `4, 2, 1, 3, 3, 4` | `00000004 00000002 00000001 00000003 00000003 00000004` |

None of these is well formed:

| List | Why |
| --- | --- |
| nothing | There is no rewrite. |
| `7` | No operator is 7. |
| `4, 0` | A count is at least 1. |
| `4, 3, 1, 2, 5` | A union of three holds two. |
| `1, 2, 5` | `this`, and then more. |

## Choices

### Whether operands carry their length

**Chosen:** they don't.

| Option | For | Against |
| --- | --- | --- |
| With a length | A check that stops early in one operand can jump to the next. | One more number that can be wrong, and that has to be checked. |
| **Without** | Every list has one reading, and nothing in it can disagree with the rest. | A check that stops early scans past the rest of the operand. |

A rewrite is a short list, and scanning it costs next to nothing beside a read.

**Reconsider if** rewrites get long enough for the scan to show.

### Which byte comes first

**Chosen:** the most significant.

| Option | For | Against |
| --- | --- | --- |
| Least significant first | The order of the processors Check runs on, so no bytes are swapped. | A number in a dump reads backwards, and Sungma's stored keys use the other order. |
| **Most significant first** | Sungma's stored keys use it, so there is one order to remember. A number in a dump reads as it is written. | Bytes are swapped on reading, which costs next to nothing. |
